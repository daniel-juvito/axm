(* The checker. It runs before the program and has three answers:

   - Rejected: running the program certainly fails.
   - Warned: some code would fail if it were reached, or fails for some of the
     values it may get. The program still runs.
   - Passed: nothing to report. Division, head, tail and get are then proven
     safe wherever the run reaches them, dynamic imports aside. Other errors
     are still possible.

   It works by evaluating the program on descriptions of values instead of
   values. A description may be exact (the number 3) or not (some Number).
   The order of evaluation is the one in Eval, so the first error found here
   is the first error of a real run. Two things keep `Rejected` honest: code
   that is not certain to run can only give a warning, and once something may
   run forever, nothing after it can be rejected. *)
open Value

type v =
  | Any  (* nothing is known *)
  | Kind of string  (* some value of this Value.kind *)
  | Num of Range.t
  | Char of int option
  | Bool of bool option
  | Wild
  | Sym of string  (* a text as the key of a map, as in Value *)
  | Tuple of v list
  | List of v list * tail  (* the known elements *)
  | Map of map
  | Theory of map
  | Fn of closure
  | Builtin of { name : string; arg : v option }  (* arg: split(2), List(a) *)
  | Op of string
  | Composite of v list
  | Deferred of thunk
  | Io of io
  | Seq of v * v
  | Union of { soft : bool; members : v list }
      (* one of these; soft when it only splits up an unknown value *)

and tail =
  | End
  | More of { elt : v; ends : bool }  (* any number of further elements *)
  | Later of thunk

and io =
  | Perform of v  (* what it gives, if it does not fail *)
  | Bind of v * next

(* A function for the result, and where it is called from. *)
and next = { fn : v; from : Ast.pos }

and map = { entries : (v * thunk) list; default : thunk option; universe : bool }
and closure = {
  params : string list;
  body : Ast.t;
  env : env;
  mutable folds : claim list;  (* as in Value *)
}

(* Semigroup(T, f) = true. [on] says which part of the structure T is, and
   [proven_for] is T, once this is proven. *)
and claim = {
  at : Ast.pos;
  operation : string;
  on : string;
  relation : bool;
  type_ : thunk;  (* what T is *)
  neutral : thunk option;
  mutable proven_for : v option;
}
and thunk = {
  mutable state : state;
  label : string;
  mutable unheard : (unit -> v) option;
      (* evaluated while warnings were off; do it again when they are on *)
  code : code option;
}

(* What a thunk evaluates, so that two of them can be compared. [part] is the
   expression, [scope] what it is evaluated in, and [again] makes the same thunk
   for another environment. *)
and code = { part : part; scope : env; again : env -> thunk }
and part = Expr of Ast.t | Step of string  (* a builtin that goes on later *)

and state =
  | Pending of (unit -> v)
  | Running of int
  | Done of v
  | Failed of exn

and env = {
  modul : modul;
  vars : (string * v) list;
  known : (Ast.t * v) list;  (* what conditions say about a call, as len(xs) *)
}

and modul = {
  dir : string;
  binds : (string, thunk) Hashtbl.t;
  mutable names : string list;
  mutable operations : string list;  (* as in Value *)
  mutable claims : claim list;
  inside : (Ast.block * env) option;  (* for the names of a let: what is around it *)
}

(* [stem] is the message up to the first part that depends on an unknown
   value; the interpreter's message for the same error starts with it. *)
(* [inside]: see Ast.blame. *)
type issue = { pos : Ast.pos; inside : Ast.pos option; text : string; stem : string; exact : bool }

exception Fail of issue

(* This path never produces a value. *)
exception Diverges

(* The checker has done enough work. *)
exception Tired

type call = {
  fn : closure;
  arg : (string * v) list;
  frame : (string * v) list;  (* the variables its body starts with *)
  level : int;
  mutable guess : v option;
  mutable used : bool;
  mutable looped : bool;  (* its result was needed for its result *)
}

(* [relation] says how the arguments compare to those of the caller. *)
type edge = { caller : Ast.t; callee : Ast.t; relation : Descent.arc list Lazy.t }

(* This [call] with the body of the function in its place, see [open_fn], or
   as calls of two arguments, if [opened_body] is None. *)
type inlined = {
  call : Ast.t;
  opened_body : Ast.t option;
  values : string list;  (* the parameters that stand for a value, and not for an expression *)
  instead : Ast.t option;
  marked : (string * string) list;  (* the other names in the body, and their new names *)
}

type state_ = {
  ctx : Value.ctx;  (* for running builtins on exact numbers *)
  modules : (string, v option) Hashtbl.t;  (* as in Value.ctx *)
  mutable pos : Ast.pos;
  mutable own : string;  (* as in Value.ctx *)
  mutable site : Ast.pos;
  mutable steps : int;
  mutable spare : int;  (* steps left for questions about types *)
  mutable for_proofs : int;  (* the same for what `proof` asks *)
  mutable level : int;
  mutable lowest : int;  (* the outermost unfinished work consulted *)
  mutable stack : thunk list;
  mutable active : call list;
  mutable edges : edge list;  (* calls from one function to another, newest first *)
  mutable finished : (closure * Ast.pos option * (string * v) list * (v, exn) result * Ast.pos) list;
      (* a library function is checked again for another call to the library, so
         that each of them gets its own messages *)
  mutable finished_size : int;
  mutable may_fail : bool;  (* an earlier error is possible *)
  mutable may_escape : bool;  (* the program may run forever, or end early *)
  mutable quiet : int;
  mutable asking : bool;  (* whether a map is a set, see is_set *)
  mutable assumed : bool;  (* looking at code the run did not reach *)
  mutable warnings : issue list;
  mutable folded : (Ast.pos * Ast.pos * [ `Call | `Sum ] * claim list * v list) list;
      (* f(x, y, z) and sum(f, [x, ...]) for a user's f, to be judged when all
         claims are checked *)
  mutable fns : closure list;  (* created, to be checked for any argument *)
  mutable thunks : thunk list;  (* created, perhaps never forced *)
  suspended : (Ast.pos, int) Hashtbl.t;
  mutable laws : (v * v * v list) list;  (* proven by `proof`, see Subtype.with_law *)
  mutable theorems : (v * v) list;  (* everything that `proof` has proven, without assumptions *)
  mutable used : v list;  (* as in Value *)
  mutable members : (v * v) list;  (* structures that are proven, see restrict *)
  generic : (Ast.pos, unit) Hashtbl.t;  (* bodies checked for any argument *)
  inlined : (Ast.pos, inlined) Hashtbl.t;
  mutable opened : int;  (* functions that are open at once, see [open_fn] *)
  effects_may_err : bool;  (* a failing effect is not a failing program *)
}

let max_steps = 300_000
let max_spare = 3_000_000
let max_for_proofs = 30_000_000
let max_search = 1_000_000  (* to find a value that shows that a claim is false *)
let max_unroll = 40  (* nested calls of one function followed exactly *)
let max_walk = 2_000  (* cells of one list *)
let max_edges = 5_000  (* calls looked at to see that recursion ends *)
let max_opened = 60  (* calls opened inside each other, see open_fn *)
let max_effects = 300  (* steps of one effect *)

(* A program that takes much work is followed less far. *)
let walk st = if st.steps > max_steps / 3 then 50 else max_walk
let effects st = if st.steps > max_steps / 3 then 30 else max_effects
let unroll st = if st.steps > max_steps / 3 then 5 else max_unroll

let tick st =
  st.steps <- st.steps + 1;
  if st.steps > max_steps then raise Tired

(* A question about types may ask about thousands of values. Those steps have
   their own limit, so that the rest of the program is still checked. *)
let aside st f =
  let spare = st.spare in
  st.spare <- 0;
  st.steps <- st.steps - spare;
  let before = st.steps in
  let r = f () in
  let used = min spare (st.steps - before) in
  st.spare <- spare - used;
  st.steps <- st.steps + spare - used;
  r

(* Each proof may take as many steps as all other questions of a program together,
   so that a library with many proofs leaves enough for the programs that use it. *)
let for_a_proof st f =
  let before = st.spare in
  let limit = min max_spare st.for_proofs in
  st.spare <- limit;
  Fun.protect (fun () -> aside st f) ~finally:(fun () ->
      st.for_proofs <- st.for_proofs - (limit - st.spare);
      st.spare <- before)

(* What the tests ask about a proof, see Subtype.trying. It has the steps of a
   program of its own, and leaves nothing behind. *)
let apart st f =
  let before = { st with pos = st.pos } in
  st.steps <- 0;
  st.spare <- 0;
  st.quiet <- st.quiet + 1;
  Fun.protect
    (fun () -> try f before.pos with Tired | Stack_overflow -> ())
    ~finally:(fun () ->
      st.pos <- before.pos; st.own <- before.own; st.site <- before.site;
      st.steps <- before.steps; st.spare <- before.spare; st.for_proofs <- before.for_proofs;
      st.level <- before.level; st.lowest <- before.lowest;
      st.stack <- before.stack; st.active <- before.active; st.edges <- before.edges;
      st.finished <- before.finished; st.finished_size <- before.finished_size;
      st.may_fail <- before.may_fail; st.may_escape <- before.may_escape;
      st.quiet <- before.quiet; st.asking <- before.asking; st.assumed <- before.assumed;
      st.warnings <- before.warnings; st.folded <- before.folded;
      st.fns <- before.fns; st.thunks <- before.thunks;
      st.laws <- before.laws; st.theorems <- before.theorems; st.used <- before.used; st.members <- before.members)

(* Something here is not known, so an earlier error is possible... *)
let unsure st = st.may_fail <- true

(* ...or the program may not get past this point. *)
let give_up st = st.may_fail <- true; st.may_escape <- true

let nil = List ([], End)
let some_list ?(ends = false) elt = List ([], More { elt; ends })
let number_ = Num Range.any

let code_range = function Some c -> Range.Is (Q.of_int c) | None -> Range.codes

let text_value s = List (List.map (fun c -> Char (Some c)) (Option.value (Lexer.decode s) ~default:[]), End)
let of_key = function Sym s -> text_value s | v -> v

let is_plain_set = function
  | _ :: _ :: _ as entries ->
    List.for_all (function _, { state = Done (Bool (Some true)); _ } -> true | _ -> false) entries
  | _ -> false

(* As Value.key_of: a text that is known, in one piece. *)
let key_of v =
  let rec go acc = function
    | List (cells, tail) -> (
      let char = function Char (Some c) -> Lexer.encode c | _ -> raise Exit in
      let acc = List.rev_append (List.map char cells) acc in
      match tail with
      | End -> Sym (String.concat "" (List.rev acc))
      | Later { state = Done v; _ } -> go acc v
      | _ -> raise Exit)
    | _ -> raise Exit
  in
  match v with
  | List (_ :: _, _) -> (try go [] v with Exit -> v)
  | v -> v

(* Text from outside. *)
let string_ = some_list ~ends:true (Char None)
let ready v = { state = Done v; label = ""; unheard = None; code = None }
let unit = Tuple []

let of_string s =
  let cs = Option.value (Lexer.decode s) ~default:[] in
  List (List.map (fun c -> Char (Some c)) cs, End)

let tagged t v =
  Map { entries = [ (Sym t, ready v) ]; default = None; universe = false }

let ok v = tagged "ok" v
let err v = tagged "err" v
let empty_map = { entries = []; default = None; universe = false }

let new_module ?inside dir =
  { inside; dir; binds = Hashtbl.create 16; names = []; operations = []; claims = [] }

let rec find_binding m x =
  match Hashtbl.find_opt m.binds x, m.inside with
  | None, Some (_, outer) -> find_binding outer.modul x
  | t, _ -> t

let suspend ?code f = { state = Pending f; label = ""; unheard = None; code }

let no_module = new_module ""

(* As in Value. Here the program goes on after an error, if it is only a
   possible one, so the site is always restored. *)
let from_site st site f x =
  let now = st.site in
  st.site <- site;
  match f x with
  | v -> st.site <- now; v
  | exception e -> st.site <- now; raise e

let placed st f = from_site st st.site f

let call_from st (pos : Ast.pos) =
  st.pos <- pos;
  if pos.file = st.own then st.site <- pos

(* Suspended code from the program itself, as opposed to the inside of a
   builtin, is looked at even if nothing asks for it. A few times each:
   infinite lists keep producing more. *)
let suspend_code st pos ?code f =
  let t = suspend ?code (placed st f) in
  let seen = Option.value (Hashtbl.find_opt st.suspended pos) ~default:0 in
  if st.quiet = 0 && seen < 5 then begin
    Hashtbl.replace st.suspended pos (seen + 1);
    st.thunks <- t :: st.thunks
  end;
  t

(* ---- messages ---- *)

let kind = function
  | Any -> "value"
  | Kind k -> k
  | Num _ -> "Number"
  | Char _ -> "Char"
  | Bool _ -> "Boolean"
  | Wild -> "wildcard"
  | Tuple _ -> "tuple"
  | List _ | Sym _ -> "List"
  | Map _ -> "Map"
  | Theory _ -> "Theory"
  | Fn _ | Builtin _ | Composite _ -> "function"
  | Op "=" -> "relation"
  | Op _ -> "operator"
  | Deferred _ | Io _ | Seq _ -> "deferred"
  | Union _ -> "value"

(* A description of an unknown value is put between \000 and \001. *)
let hole s = "\000" ^ s ^ "\001"

(* The same text without the marks. *)
let plain s =
  String.concat "" (String.split_on_char '\000' s)
  |> String.split_on_char '\001' |> String.concat ""

let builtin_name name show = function
  | Some (Tuple [ _; _; Bool assumed; List (rests_on, _); _ ]) when name = "theorem" ->
    Structure.theorem_name ~assumed:(assumed = Some true) (List.length rests_on)
  | Some _ when name = "theorem" -> "Theorem"
  | None -> name
  | Some (Tuple _ as ts) when List.mem name [ "product"; "functions"; "on" ] -> name ^ show ts
  | Some (Tuple _ as ts) when name = "inverse" || name = "lift" -> name ^ show ts
  | Some (Tuple [ set; rel; _ ]) when name = "quotient" -> name ^ show (Tuple [ set; rel ])
  | Some (Tuple [ q; x ]) when name = "class" -> name ^ "(" ^ show q ^ ")(" ^ show x ^ ")"
  | Some a -> name ^ "(" ^ show a ^ ")"

(* The characters, if this is all there is and each is known. *)
let known_chars vs =
  let char = function Char c -> c | _ -> None in
  let cs = List.filter_map char vs in
  if List.compare_lengths cs vs = 0 then Some cs else None

(* [see] is what to show of map values: all of them, the evaluated ones, or
   none. The interpreter does the same in the same places. *)
let rec show see v =
  let show = show see in
  let commas vs = String.concat ", " (List.map show vs) in
  match v with
  | Any -> hole "unknown"
  | Kind k -> hole k
  | Num (In _) -> hole "Number"
  | Bool None -> hole "Boolean"
  | Char None -> hole "Char"
  | Char (Some c) -> show_char c
  | Num (Is q) -> Q.to_string q
  | Bool (Some b) -> string_of_bool b
  | Wild -> "_"
  | Sym s -> Value.show_string (Option.value (Lexer.decode s) ~default:[])
  | Tuple vs -> "(" ^ commas vs ^ ")"
  | List (cells, tail) -> (
    let rec go acc cells tail =
      let acc = List.rev_append cells acc in
      match tail with
      | End -> (List.rev acc, `Whole)
      | More { elt; _ } -> (List.rev acc, `Unknown elt)
      | Later { state = Done (List (c, t)); _ } -> go acc c t
      | Later _ -> (List.rev acc, `Part)
    in
    match go [] cells tail with
    | [], `Whole -> "[]"
    | _, `Unknown elt ->
      hole ("List(" ^ plain (show elt) ^ ")")
    | cells, `Whole when known_chars cells <> None -> show_string (Option.get (known_chars cells))
    | cells, whole ->
      "[" ^ commas cells
      ^ if whole = `Whole then "]" else ", ...]")
  | Map { universe = true; _ } -> "U"
  | Theory { entries; _ } ->
    "export(" ^ String.concat ", " (List.map (function Sym s, _ -> s | k, _ -> show k) entries) ^ ")"
  | Map m ->
    let entry (k, t) =
      "(" ^ show k ^ ", "
      ^ (match t.state with
         | Done v when see <> `None -> show v
         | _ -> if see = `All then hole "unknown" else "...")
      ^ ")"
    in
    let default = Option.map (fun t -> (Wild, t)) m.default in
    "map(" ^ String.concat ", " (List.map entry (m.entries @ Option.to_list default)) ^ ")"
  | Fn { params = [ x ]; body; _ } -> "fn(" ^ Ast.show_params [ x ] body ^ ", ...)"
  | Fn c -> "fn((" ^ Ast.show_params c.params c.body ^ "), ...)"
  | Builtin { name = "on"; arg = Some (Tuple [ _; (Builtin { name = "inverse" | "class" | "lift"; arg = Some _ } as f) ]) } ->
    show f
  | Builtin b -> builtin_name b.name show b.arg
  | Op o -> o
  | Composite fs -> "..(" ^ commas fs ^ ")"
  | Deferred _ | Io _ | Seq _ -> "defer(...)"
  | Union { members; _ } ->
    hole (String.concat " or " (List.sort_uniq compare (List.map (fun v -> plain (show v)) members)))

let cut s =
  match Lexer.decode s with
  | Some cs when List.length cs > 60 ->
    String.concat "" (List.map Lexer.encode (List.filteri (fun i _ -> i < 57) cs))
    ^ if List.mem 0 (List.filteri (fun i _ -> i < 57) cs) then "" else "..."
  | _ -> s

(* A class is class(q)(x), and class(q) gives one. *)
let is_theorem = function Builtin { name = "theorem"; arg = Some _ } -> true | _ -> false

(* As in Value. If it needs no assumption, only the first two are there. *)
let theorem ?(assumed = false) ?(rests_on = []) ?(parts = []) set statement =
  let more =
    if (not assumed) && rests_on = [] then []
    else [ Bool (Some assumed); List (rests_on, End); List (List.map (fun (t, law) -> Tuple [ t; law ]) parts, End) ]
  in
  Builtin { name = "theorem"; arg = Some (Tuple (set :: statement :: more)) }

(* As in Builtins *)
let assumptions = function
  | Builtin { name = "theorem"; arg = Some (Tuple [ _; _; Bool assumed; List (rests_on, _); _ ]) } as thm ->
    if assumed = Some true then [ thm ] else rests_on
  | _ -> []

let says = function
  | Builtin { name = "theorem"; arg = Some (Tuple (set :: statement :: _)) } -> Some (set, statement)
  | _ -> None

let as_laws = function
  | Builtin { name = "theorem"; arg = Some (Tuple [ set; statement; _; _; List (parts, _) ]) } ->
    (set, statement) :: List.filter_map (function Tuple [ t; law ] -> Some (t, law) | _ -> None) parts
  | thm -> Option.to_list (says thm)

let uses_apart st f =
  let before = st.used in
  Fun.protect f ~finally:(fun () -> st.used <- before)

let distinct_values vs =
  List.fold_left (fun all v -> if List.memq v all then all else all @ [ v ]) [] vs

(* Where an assumption is, for a message *)
let assumed_at st thm =
  match says thm with
  | Some (_, Fn { body; _ }) ->
    Printf.sprintf " on line %d%s" body.pos.line (if body.pos.file = st.own then "" else " of " ^ body.pos.file)
  | _ -> ""

let assumed_in st = function
  | [ thm ] -> "the assumption" ^ assumed_at st thm
  | thms -> "the assumptions" ^ String.concat " and" (List.map (assumed_at st) thms)

let is_class = function Builtin { name = "class"; arg = Some (Tuple _) } -> true | _ -> false

let describe v =
  match v with
  | v when is_class v -> cut (show `Done v)
  | Any | Union _ -> hole (plain (show `Done v))
  | Num (In _) | Char None | Bool None -> kind v ^ hole ""
  | Kind k -> k ^ hole ""
  | _ -> kind v ^ " " ^ cut (show `Done v)

let issue st pos s =
  let stem = match String.index_opt s '\000' with Some i -> String.sub s 0 i | None -> s in
  let pos, inside = Ast.blame ~own:st.own ~site:st.site pos in
  { pos; inside; text = plain s; stem; exact = not st.may_fail }

let fail_at st pos fmt = Printf.ksprintf (fun s -> raise (Fail (issue st pos s))) fmt
let fail st fmt = fail_at st st.pos fmt

let warn st (i : issue) =
  if st.quiet = 0 && not (List.exists (fun (w : issue) -> w.pos = i.pos && w.inside = i.inside && w.text = i.text) st.warnings)
  then st.warnings <- i :: st.warnings

(* This operation is only safe if something holds that does not follow from
   what is known here. Said only about code that the run reaches: a function
   on its own may count on its callers. *)
let unproven st fmt =
  Printf.ksprintf
    (fun s ->
      unsure st;
      if not st.assumed then warn st (issue st st.pos ("not proven safe: " ^ s ^ " is possible")))
    fmt

let too_long = "the program is too long to follow; the rest of it is not checked"

(* A limit is reached, so some code that runs is not looked at. *)
let lost st =
  give_up st;
  if not (st.assumed || List.exists (fun (w : issue) -> w.text = too_long) st.warnings) then
    warn st (issue st st.pos too_long)

(* ---- comparing and joining descriptions ---- *)

(* Whether the mark of a claim, that a function folds, counts. *)
let marks = ref true

let rec same a b =
  a == b
  ||
  match a, b with
  | Any, Any | Wild, Wild -> true
  | Kind x, Kind y | Sym x, Sym y | Op x, Op y -> x = y
  | Num x, Num y -> Range.equal x y
  | Char x, Char y -> x = y
  | Bool x, Bool y -> x = y
  | Tuple x, Tuple y | Composite x, Composite y -> same_all x y
  | List (x, t), List (y, u) ->
    same_all x y
    && (match t, u with
        | End, End -> true
        | More x, More y -> x.ends = y.ends && same x.elt y.elt
        | Later t, Later u -> same_thunk t u
        | _ -> false)
  | Map x, Map y | Theory x, Theory y ->
    x.universe = y.universe
    && List.compare_lengths x.entries y.entries = 0
    && List.for_all2 (fun (k, t) (l, u) -> same k l && same_thunk t u) x.entries y.entries
    && Option.equal same_thunk x.default y.default
  | Fn x, Fn y -> same_fn x y
  | Builtin x, Builtin y -> x.name = y.name && Option.equal same x.arg y.arg
  | Seq (a, b), Seq (c, d) -> same a c && same b d
  | Deferred t, Deferred u -> same_thunk t u
  | Io x, Io y -> x == y
  | Union x, Union y -> x.soft = y.soft && same_all x.members y.members
  | _ -> false

and same_all x y = List.compare_lengths x y = 0 && List.for_all2 same x y

and same_thunk t u =
  t == u || match t.state, u.state with Done a, Done b -> same a b | _ -> false

and same_fn x y =
  x == y
  || x.body == y.body && same_module x.env.modul y.env.modul && same_vars x.env.vars y.env.vars
     && List.equal (fun (e, v) (f, w) -> e == f && same v w) x.env.known y.env.known
     && same_folds x.folds y.folds

and same_folds x y =
  x == y || not !marks
  || List.equal
       (fun a b ->
         a.at = b.at && a.operation = b.operation && a.on = b.on
         && same_thunk a.type_ b.type_
         && Option.equal same_thunk a.neutral b.neutral
         && Option.equal same a.proven_for b.proven_for)
       x y

(* The names of one let have the same values if everything around it is the
   same. *)
and same_module a b =
  a == b
  ||
  match a.inside, b.inside with
  | Some (x, a), Some (y, b) -> x == y && same_module a.modul b.modul && same_vars a.vars b.vars
  | _ -> false

and same_vars x y =
  x == y
  || List.compare_lengths x y = 0
     && List.for_all2 (fun (n, a) (m, b) -> n = m && same a b) x y

(* For `=`, a function and the same one with the mark of a claim are equal. *)
let same_unmarked a b =
  marks := false;
  Fun.protect ~finally:(fun () -> marks := true) (fun () -> same a b)

(* Forget exact numbers and lengths, so that recursion reaches an end. *)
let rec widen depth v =
  if depth = 0 then Any
  else
    let go = widen (depth - 1) in
    match v with
    | Num n -> Num (Range.widen n)
    | Char _ -> Char None
    | List ([], End) -> v
    | List (cells, tail) ->
      let elts = List.map go cells in
      let elts, ends =
        match tail with
        | End -> (elts, true)
        | More m -> (go m.elt :: elts, m.ends)
        | Later _ -> (Any :: elts, false)
      in
      let elt = join_all elts in
      (* Whether it is empty matters more than how long it is. *)
      List ((if cells = [] then [] else [ elt ]), More { elt; ends })
    | Tuple vs -> Tuple (List.map go vs)
    | Builtin { name = "class"; arg = Some (Tuple [ q; x ]) } -> Builtin { name = "class"; arg = Some (Tuple [ q; go x ]) }
    | Map { entries = [ ((Sym _ as k), { state = Done p; _ }) ]; default = None; universe } ->
      Map { entries = [ (k, ready (go p)) ]; default = None; universe }
    | Union u -> join_all ~soft:u.soft (List.map go u.members)
    | v -> v

and join_all ?(soft = false) vs =
  let rec flat v = match v with Union u -> List.concat_map flat u.members | v -> [ v ] in
  let soft = soft || List.exists (function Union { soft; _ } -> soft | _ -> false) vs in
  let add acc v = if List.exists (same v) acc then acc else acc @ [ v ] in
  let vs = List.fold_left add [] (List.concat_map flat vs) in
  (* One range for all inexact numbers, and for the exact ones inside it. *)
  let vs =
    match List.filter_map (function Num (In _ as n) -> Some n | _ -> None) vs with
    | [] -> vs
    | n :: ns ->
      let all = List.fold_left Range.join n ns in
      let inside = function
        | Num (Is q) -> Range.mem q all
        | Num (In _) -> true
        | _ -> false
      in
      Num all :: List.filter (fun v -> not (inside v)) vs
  in
  let vs =
    if List.mem (Char None) (List.filter (function Char _ -> true | _ -> false) vs) then
      List.filter (function Char _ -> false | _ -> true) vs @ [ Char None ]
    else vs
  in
  if List.mem Any (List.filter (function Any -> true | _ -> false) vs) then Any
  else
    (* Keep a few exact alternatives; merge the rest by shape. *)
    let vs =
      if List.length vs <= 4 || soft then vs
      else
        let lists, rest = List.partition (function List _ -> true | _ -> false) vs in
        let nums, rest = List.partition (function Num _ -> true | _ -> false) rest in
        let chars, rest = List.partition (function Char _ -> true | _ -> false) rest in
        let chars = match chars with [] | [ _ ] -> chars | _ -> [ Char None ] in
        let list =
          match lists with
          | [] | [ _ ] -> lists
          | _ ->
            let part = function
              | List (cells, tail) -> (
                match tail with
                | End -> (cells, true)
                | More m -> (m.elt :: cells, m.ends)
                | Later _ -> (Any :: cells, false))
              | _ -> ([], true)
            in
            let ps = List.map part lists in
            [ some_list ~ends:(List.for_all snd ps) (join_all (List.concat_map fst ps)) ]
        in
        (match List.filter_map (function Num n -> Some n | _ -> None) nums with
         | [] -> []
         | n :: ns -> [ Num (List.fold_left Range.join n ns) ])
        @ chars @ list @ rest
    in
    match vs with
    | [] -> Any
    | [ v ] -> v
    | [ Bool _; Bool _ ] -> Bool None
    | _ when List.length vs > 16 -> Any
    | members -> Union { soft; members }

(* ---- loops that are too long to follow ---- *)

(* Only what kind of value it is. There are few of these, so a loop comes back
   to the same one. *)
let rec coarse = function
  | Num _ -> number_
  | Char _ -> Char None
  | Bool _ -> Bool None
  | List _ -> some_list Any
  | Tuple vs -> Tuple (List.map (function Num _ -> number_ | _ -> Any) vs)
  | Builtin { name = "class"; arg = Some (Tuple [ q; x ]) } -> Builtin { name = "class"; arg = Some (Tuple [ q; coarse x ]) }
  | Fn _ | Builtin _ | Op _ | Composite _ | Kind "function" -> Kind "function"
  | Union { members; soft } -> join_all ~soft (List.map coarse members)
  | _ -> Any

(* What a and b have in common: a description of both, where what differs is
   widened. It is a itself if a already describes b, so a loop is done when its
   state does not change any more. Code that waits is compared by what it
   evaluates and in which environment. *)
let rec general depth a b =
  if a == b || same a b then a
  else if depth = 0 then Any
  else
    let go = general (depth - 1) in
    let merged () =
      let w = widen 4 (join_all [ a; b ]) in
      if same w a then a else w
    in
    match a, b with
    | Any, _ -> a
    | Num x, Num y ->
      let all = Range.join x y in
      if Range.equal all x then a else Num (Range.widen all)
    | Tuple x, Tuple y when List.compare_lengths x y = 0 ->
      let vs = List.map2 go x y in
      if List.for_all2 ( == ) vs x then a else Tuple vs
    | Seq (x, o), Seq (y, p) ->
      let x' = go x y and o' = go o p in
      if x' == x && o' == o then a else Seq (x', o')
    | Builtin { name = "class"; arg = Some (Tuple [ q; x ]) }, Builtin { name = "class"; arg = Some (Tuple [ r; y ]) }
      when same q r ->
      let x' = go x y in
      if x' == x then a else Builtin { name = "class"; arg = Some (Tuple [ q; x' ]) }
    | Fn x, Fn y when x.body == y.body -> (
      match general_env (depth - 1) x.env y.env with
      | Some env when same_folds x.folds y.folds -> if env == x.env then a else Fn { x with env }
      | _ -> Kind "function")
    | Deferred t, Deferred u -> (
      match general_thunk (depth - 1) t u with
      | Some t' -> if t' == t then a else Deferred t'
      | None -> Kind "deferred")
    | Io (Perform x), Io (Perform y) ->
      let x' = go x y in
      if x' == x then a else Io (Perform x')
    | Io (Bind (x, k)), Io (Bind (y, l)) ->
      let x' = go x y and fn = go k.fn l.fn in
      if x' == x && fn == k.fn then a else Io (Bind (x', { k with fn }))
    | List (x, Later t), List (y, Later u) when List.compare_lengths x y = 0 -> (
      match general_thunk (depth - 1) t u with
      | Some t' ->
        let vs = List.map2 go x y in
        if t' == t && List.for_all2 ( == ) vs x then a else List (vs, Later t')
      | None -> merged ())
    | Map x, Map y | Theory x, Theory y
      when x.universe = y.universe
           && List.compare_lengths x.entries y.entries = 0
           && List.for_all2 (fun (k, _) (l, _) -> same k l) x.entries y.entries
           && Option.is_none x.default = Option.is_none y.default ->
      let value t u =
        match general_thunk (depth - 1) t u with Some t' -> t' | None -> ready Any
      in
      let entries =
        List.map2
          (fun ((k, t) as e) (_, u) -> let t' = value t u in if t' == t then e else (k, t'))
          x.entries y.entries
      in
      let default =
        match x.default, y.default with
        | Some t, Some u -> let t' = value t u in if t' == t then x.default else Some t'
        | d, _ -> d
      in
      if default == x.default && List.for_all2 ( == ) entries x.entries then a
      else (match a with Theory _ -> Theory { x with entries } | _ -> Map { x with entries; default })
    | _ -> merged ()

and general_thunk depth t u =
  if t == u then Some t
  else
    match t.code, u.code with
    | Some c, Some d when same_part c d -> (
      match general_env depth c.scope d.scope with
      | Some env -> Some (if env == c.scope then t else c.again env)
      | None -> None)
    | _ -> (
      match t.state, u.state with
      | Done a, Done b -> (
        let v = general depth a b in
        Some (if v == a then t else ready v))
      | _ -> None)

and same_part c d =
  match c.part, d.part with
  | Expr e, Expr f -> e == f
  | Step a, Step b -> a = b
  | _ -> false

and general_env depth x y =
  if x == y then Some x
  else if not (same_module x.modul y.modul) then None
  else
    let go ((n, a) as v) (_, b) =
      let a' = general depth a b in
      if a' == a then v else (n, a')
    in
    (* The same code has the same local names. A condition may have added a name
       again, with what it says about it, and then the newest one counts. *)
    let rec own seen = function
      | [] -> []
      | ((n, _) as v) :: vars ->
        if List.mem n seen || not (List.mem_assoc n y.vars) then own seen vars
        else v :: own (n :: seen) vars
    in
    let vars = List.map (fun (n, a) -> go (n, a) (n, List.assoc n y.vars)) (own [] x.vars) in
    let vars =
      if List.compare_lengths vars x.vars = 0 && List.for_all2 (fun (_, a) (_, b) -> a == b) vars x.vars
      then x.vars
      else vars
    in
    (* What conditions say is kept only if it was said each time. *)
    let known =
      if x.known = [] then []
      else if List.equal (fun (e, _) (f, _) -> e == f) x.known y.known then
        let known = List.map2 go x.known y.known in
        if List.for_all2 ( == ) known x.known then x.known else known
      else []
    in
    if vars == x.vars && known == x.known then Some x else Some { x with vars; known }

let general a b = general 12 a b

(* The cases an incomplete description stands for. *)
let rec split_up v =
  match v with
  | Any ->
    [ number_; Char None; Bool (Some true); Bool (Some false); Wild; unit;
      Kind "tuple"; nil; List ([ Any ], More { elt = Any; ends = false });
      Kind "Map"; Kind "Theory"; Kind "function"; Kind "deferred" ]
  | Bool None -> [ Bool (Some true); Bool (Some false) ]
  | List ([], (More m as t)) -> [ nil; List ([ m.elt ], t) ]
  | Union u -> List.concat_map split_up u.members
  | v -> [ v ]

(* The same, without taking apart what is entirely unknown. *)
let alternatives v =
  let one = function
    | Bool None as b -> split_up b
    | Num (In _ as n) as v -> (
      match Range.few n with
      | Some qs -> List.map (fun q -> Num (Is q)) qs
      | None -> [ v ])
    | v -> [ v ]
  in
  match v with
  | Union u ->
    List.concat_map one u.members
  | v -> one v

let is_soft = function Any | Union { soft = true; _ } -> true | _ -> false

(* Exactly one of these will happen, but not which one. An error in one of
   them is only a possible error, unless all of them fail. *)
let branches ?(soft = false) st fs =
  match fs with
  | [ f ] -> f ()
  | _ ->
    let failed = ref [] and stuck = ref false in
    let run f =
      match f () with
      | v -> Some v
      | exception Fail i -> failed := i :: !failed; None
      | exception Diverges -> stuck := true; None
    in
    let vs = List.filter_map run fs in
    if !failed <> [] then unsure st;
    match vs, List.rev !failed with
    | [], failed when !stuck ->
      if not soft then List.iter (warn st) failed;
      raise Diverges
    | [], i :: others ->
      if not soft then List.iter (warn st) others;
      raise (Fail { i with exact = false })
    | [], [] -> raise Diverges
    | vs, failed ->
      if not soft then List.iter (warn st) failed;
      join_all vs

(* Apply f to each alternative of v. *)
let each st v f =
  match v with
  | Union u -> branches ~soft:u.soft st (List.map (fun m () -> f m) u.members)
  | v -> f v

(* ---- forcing ---- *)

(* Run one unit of work that may refer back to itself. [keep] tells whether
   the result can be reused: it cannot if it relied on unfinished work. *)
let scoped st f =
  let level = st.level + 1 and saved = st.lowest and stack = st.stack in
  st.level <- level;
  st.lowest <- max_int;
  let r = match f level with v -> Ok v | exception ((Fail _ | Diverges) as e) -> Error e in
  st.level <- level - 1;
  st.stack <- stack;
  let keep = st.lowest >= level in
  st.lowest <- min saved (if keep then max_int else st.lowest);
  (r, keep)

let cycle st t =
  let rec upto acc = function
    | [] -> acc
    | s :: rest ->
      let acc = if s.label = "" then acc else s.label :: acc in
      if s == t then acc else upto acc rest
  in
  let base = "circular dependency without a base case" in
  match upto [] st.stack with
  | [] -> base
  | first :: _ as names -> base ^ ": " ^ String.concat " -> " (names @ [ first ])

let get = function Ok v -> v | Error e -> raise e

let force st t =
  (match t.unheard with
   | Some f when st.quiet = 0 -> t.unheard <- None; t.state <- Pending f
   | _ -> ());
  match t.state with
  | Done v -> v
  | Failed e -> raise e
  | Running level ->
    st.lowest <- min st.lowest level;
    fail st "%s" (cycle st t)
  | Pending f ->
    tick st;
    let r, keep =
      scoped st (fun level ->
          t.state <- Running level;
          st.stack <- t :: st.stack;
          match f () with
          | v -> v
          | exception Tired -> t.state <- Pending f; raise Tired)
    in
    t.state <-
      (if not keep then Pending f
       else begin
         if st.quiet > 0 then t.unheard <- Some f;
         match r with Ok v -> Done v | Error e -> Failed e
       end);
    get r

(* The tag of an effect: known, none, or unknown. *)
let tag = function
  | Deferred _ | Io _ | Seq _ | Kind "deferred" -> `Tag "deferred"
  | Map { entries = [ (Sym (("ok" | "err" | "deferred") as t), _) ]; _ } -> `Tag t
  | Any | Kind "Map" | Union _ -> `Unknown
  | _ -> `None

let entry m name =
  List.find_map (function Sym s, t when s = name -> Some t | _ -> None) m.entries

let payload st v name =
  match v with
  | Map m -> force st (Option.get (entry m name))
  | _ -> assert false

let not_effect st v = fail st "expected ok, err or deferred, got %s" (describe v)

(* Is this ok(())? None when it is not known. *)
let is_unit st v =
  let rec unit = function
    | Tuple [] -> Some true
    | Deferred t -> unit (force st t)
    | Any | Kind "tuple" | Kind "deferred" | Union _ -> None
    | _ -> Some false
  in
  if tag v = `Tag "ok" then unit (payload st v "ok") else Some false

let resume st t =
  match t.state with
  | Pending f ->
    let v = force st t in
    if tag v = `Tag "deferred" then t.state <- Pending f;
    v
  | _ -> force st t

(* ---- the effect machine, as in Effects ---- *)

type frame = After of v | Keep of v | Then of next

let apply_hook : (state_ -> v -> v -> v) ref = ref (fun _ _ _ -> assert false)

let continue st k x = from_site st k.from (fun x -> !apply_hook st k.fn x) x

let enter st = function
  | Fn { params = []; _ } as f -> !apply_hook st f unit
  | v -> v

let open_literal st v =
  match payload st v "deferred" with
  | Map m as body -> (
    match entry m "compute", entry m "continue" with
    | Some f, Some k ->
      let k = force st k in
      Io (Bind (force st f, { fn = k; from = st.site }))
    | _ -> body)
  | body -> enter st body

let rec go st ~io n v frames =
  tick st;
  if n > effects st then repeat st ~io v frames
  else step st ~io (go st ~io) n v frames

(* The loop goes on, but it is not followed step by step any more. At each
   place where it may come around, its state is made more general until it
   covers all the states that come there. *)
and repeat st ~io v frames =
  give_up st;
  let seen = ref [] and count = ref 0 in
  let place = function
    | Deferred { code = Some c; _ } -> Some (match c.part with Expr e -> `Expr e | Step s -> `Step s)
    | Io (Bind (_, { fn = Fn c; _ })) -> Some (`Expr c.body)
    | _ -> None
  in
  let same_place a b =
    match a, b with `Expr e, `Expr f -> e == f | `Step a, `Step b -> a = b | _ -> false
  in
  let rec go n v frames =
    tick st;
    match place v with
    | None -> step st ~io go n v frames
    | Some p -> (
      match
        List.find_opt (fun (q, _, old) -> same_place p q && alike !old frames) !seen
      with
      | None when List.length !seen >= 20 -> lost st; Any
      | None ->
        seen := (p, ref v, ref frames) :: !seen;
        step st ~io go n v frames
      | Some (_, w, old) ->
        incr count;
        let v' = if !count > 100 then Any else general !w v in
        let frames' = general_frames !old frames in
        if v' == !w && frames' == !old then raise Diverges
        else begin
          w := v';
          old := frames';
          step st ~io go n v' frames'
        end)
  in
  match go 0 v frames with
  | v -> v
  | exception Fail i -> warn st i; raise Diverges

and alike a b =
  List.compare_lengths a b = 0
  && List.for_all2
       (fun a b ->
         match a, b with After _, After _ | Keep _, Keep _ | Then _, Then _ -> true | _ -> false)
       a b

and general_frames a b =
  let one f g =
    let v, w = match f, g with
      | (After v | Keep v | Then { fn = v; _ }), (After w | Keep w | Then { fn = w; _ }) -> (v, w)
    in
    let v' = general v w in
    if v' == v then f
    else match f with After _ -> After v' | Keep _ -> Keep v' | Then k -> Then { k with fn = v' }
  in
  let fs = List.map2 one a b in
  if List.for_all2 ( == ) fs a then a else fs

(* One step; [go] does the others. *)
and step st ~io go n v frames =
  let finish = finish st ~io go and go = go (n + 1) in
  match v with
  | Any | Kind ("deferred" | "Map") -> give_up st; Any
  | Union u -> branches ~soft:u.soft st (List.map (fun m () -> go m frames) u.members)
  | Deferred t ->
    let v = resume st t in
    go (if io || frames <> [] then enter st v else v) frames
  | Seq (a, b) -> go a (After b :: frames)
  | Io _ when not io -> remaining v frames
  | Io (Perform f) -> (
    (* It may give err, which skips the rest. *)
    unsure st;
    if st.effects_may_err then st.may_escape <- true;
    match go f frames with
    | v -> join_all [ v; err string_ ]
    | exception Diverges -> give_up st; Any)
  | Io (Bind (f, k)) -> go f (Then k :: frames)
  | Map _ when (io || frames <> []) && tag v = `Tag "deferred" ->
    go (open_literal st v) frames
  | _ -> finish n v frames

and finish st ~io go n v frames =
  match frames, tag v with
  | [], _ -> v
  | _ :: rest, `Tag "err" -> finish st ~io go n v rest
  | _, `Unknown -> give_up st; Any
  | After e :: rest, `Tag _ -> (
    let unit () = go (n + 1) e rest
    and value () = go (n + 1) e (keep v rest) in
    match is_unit st v with
    | Some true -> unit ()
    | Some false -> value ()
    | None -> branches st [ unit; value ])
  | Keep w :: rest, `Tag _ -> (
    let old () = finish st ~io go n w rest and value () = finish st ~io go n v rest in
    match is_unit st v with
    | Some true -> old ()
    | Some false -> value ()
    | None -> branches st [ old; value ])
  | Then k :: rest, `Tag _ -> go (n + 1) (continue st k (payload st v "ok")) rest
  | Then k :: rest, `None -> go (n + 1) (continue st k v) rest
  | (After _ | Keep _) :: _, `None -> not_effect st v

and keep v = function Keep _ :: rest -> Keep v :: rest | rest -> Keep v :: rest

and remaining v = function
  | [] -> v
  | After e :: rest -> remaining (Seq (v, e)) rest
  | Keep w :: rest -> remaining (Seq (w, v)) rest
  | Then k :: rest -> remaining (Io (Bind (v, k))) rest

let rec pure st v =
  match v with
  | Deferred _ | Seq _ -> go st ~io:false 0 v []
  | Kind "deferred" -> give_up st; Any
  | Union u when List.exists (function Deferred _ | Seq _ | Kind "deferred" -> true | _ -> false) u.members ->
    each st v (pure st)
  | v -> v

let misuse st =
  fail st
    "an I/O effect is only a description; pass its result on with `async` or \
     sequence it with `effect`"

let strict st v =
  match pure st v with
  | Io _ | Seq _ -> misuse st
  | Union u as v when List.exists (function Io _ | Seq _ -> true | _ -> false) u.members ->
    each st v (function Io _ | Seq _ -> misuse st | v -> v)
  | Any -> give_up st; Any
  | v -> v

let force_effect st v =
  match v with
  | Io _ -> strict st v
  | Deferred t -> enter st (resume st t)
  | Seq _ -> pure st v
  | Map _ when tag v = `Tag "deferred" -> open_literal st v
  | v when tag v = `Unknown || v = Kind "deferred" -> give_up st; Any
  | v -> v

let rec sequence st e1 e2 =
  match tag e1, tag e2 with
  | _ when (match e1, e2 with Union _, _ | _, Union _ -> true | _ -> false) ->
    each st e1 (fun a -> each st e2 (fun b -> sequence st a b))
  | `None, _ -> not_effect st e1
  | _, `None -> not_effect st e2
  | `Tag "err", _ -> e1
  | `Unknown, _ | _, `Unknown -> unsure st; Any
  | `Tag "ok", _ when is_unit st e1 = Some true -> e2
  | `Tag "ok", `Tag (("ok" | "err") as t) -> (
    match (if t = "ok" then is_unit st e2 else Some false), is_unit st e1 with
    | Some true, Some false -> e1
    | Some false, _ -> e2
    | _ -> join_all [ e1; e2 ])
  | `Tag "ok", _ when is_unit st e1 = None -> join_all [ e2; Seq (e1, e2) ]
  | _ -> Seq (e1, e2)

(* ---- lists ---- *)

let is_function = function
  | Fn _ | Builtin _ | Op _ | Composite _ | Kind "function" -> true
  | _ -> false

(* As in Value: neither a function, a map nor an effect. *)
let rec is_plain = function
  | Num _ | Char _ | Bool _ | Wild | Sym _ | Tuple _ | List _ -> true
  | Kind k -> not (List.mem k [ "function"; "Map"; "Theory"; "deferred"; "value" ])
  | Union u -> List.for_all is_plain u.members
  | _ -> false

let not_list st who v = fail st "`%s` expects a List, got %s" who (describe v)

(* What remains after the first cells. A suspended rest stays suspended. *)
let rest cells tail =
  match cells, tail with [], Later t -> Deferred t | _ -> List (cells, tail)

(* Take a list apart. `Maybe: it is either empty or this cell. *)
let rec uncons st who v =
  match strict st v with
  | List (h :: cells, tail) -> `Cell (h, rest cells tail)
  | List ([], End) -> `Nil
  | List ([], Later t) -> uncons st who (Deferred t)
  | List ([], More m) as l ->
    if not m.ends then st.may_escape <- true;
    `Maybe (m.elt, l)
  | Any | Kind "List" -> unsure st; `Maybe (Any, some_list Any)
  | Union _ as v -> (
    (* Merge the alternatives; the ones that are no lists are errors. *)
    let empty = ref false and only_empty = ref true and ends = ref true in
    let look m =
      (match uncons st who m with
       | `Nil -> empty := true
       | `Cell _ -> only_empty := false
       | `Maybe _ -> empty := true; only_empty := false);
      let m = match m with List (_, Later _) -> summary st who m | m -> m in
      match m with
      | Any | Kind _ | Deferred _ -> ends := false; some_list Any
      | List (_, More { ends = false; _ }) -> ends := false; widen 4 m
      | m -> widen 4 m
    in
    let merged = each st v look in
    if !only_empty then `Nil
    else
      let rec elts = function
        | List (c, t) ->
          c @ (match t with More m -> [ m.elt ] | Later _ -> [ Any ] | End -> [])
        | Union u -> List.concat_map elts u.members
        | _ -> [ Any ]
      in
      let e = join_all (elts merged) in
      let l = some_list ~ends:!ends e in
      unsure st;
      if not !ends then st.may_escape <- true;
      if !empty then `Maybe (e, l) else `Cell (e, l))
  | v -> not_list st who v

(* All of a list in one description, for one that is too long to follow. Where
   the list goes on later, what makes it go on is made more general until it
   covers all that come there, as in [repeat]. *)
and summary st who l =
  let elt = ref None and ends = ref true and seen = ref [] and count = ref 0 in
  let add v =
    match !elt with
    | Some e when same e v -> ()
    | Some e -> elt := Some (join_all [ e; v ])
    | None -> elt := Some v
  in
  let unknown () = add Any; ends := false in
  let rec look v =
    match strict st v with
    | List (cells, tail) -> (
      List.iter add cells;
      match tail with
      | End -> ()
      | More m -> add m.elt; if not m.ends then ends := false
      | Later t -> later t)
    | Any | Kind _ -> unknown ()
    | Union u -> ignore (branches ~soft:u.soft st (List.map (fun v () -> look v; unit) u.members))
    | v -> not_list st who v
  and later t =
    tick st;
    match t.code with
    | None -> look (Deferred t)
    | Some c -> (
      match List.find_opt (fun u -> same_part c (Option.get !u.code)) !seen with
      | None -> seen := ref t :: !seen; look (Deferred t)
      | Some u -> (
        ends := false;
        incr count;
        match if !count > 100 then None else general_thunk 12 !u t with
        | None -> unknown ()
        | Some t' when t' == !u -> ()
        | Some t' -> u := t'; look (Deferred t')))
  in
  let stopped () = ends := false in
  (match look l with
   | () -> ()
   | exception Fail i -> stopped (); warn st i
   | exception Diverges -> stopped ());
  unsure st;
  if not !ends then st.may_escape <- true;
  some_list ~ends:!ends (Option.value !elt ~default:Any)

let check_list st who v = ignore (uncons st who v)

let max_cells = 1_000  (* that a proof can ask for *)

(* All elements in order, and what is left if the end is not known. *)
let elements ?limit st who v =
  let rec go n acc v =
    tick st;
    if n > Option.value limit ~default:(walk st) then
      match summary st who v with
      | List (_, More m) -> (List.rev acc, Some m.elt)
      | _ -> assert false
    else
      match uncons st who v with
      | `Nil -> (List.rev acc, None)
      | `Cell (c, rest) -> go (n + 1) (c :: acc) rest
      | `Maybe (e, _) -> (List.rev acc, Some e)
  in
  go 0 [] v

(* A thunk of a builtin that goes on with these arguments later. *)
let step_later st name args f =
  let site = st.site in
  let rec again scope = suspend ~code:(code scope) (from_site st site (run scope))
  and code scope = { part = Step name; scope; again }
  and run scope () = f (List.map snd scope.vars) in
  again { modul = no_module; vars = List.mapi (fun i v -> (string_of_int i, v)) args; known = [] }

let rec append st l stop =
  let attach cells =
    match cells, stop with
    | [], _ -> stop
    | _, Deferred t -> List (List.rev cells, Later t)
    | _, List (c, t) -> List (List.rev_append cells c, t)
    | _, Union _ | _, Any | _, Kind _ -> List (List.rev cells, More { elt = Any; ends = false })
    | _ -> List (List.rev cells, Later (ready stop))
  in
  let rec go n acc l =
    tick st;
    match l with
    | Deferred { state = Pending _ | Running _; _ } when acc <> [] ->
      List (List.rev acc, Later (append_later st l stop))
    | _ when n > walk st -> go 0 acc (summary st "cat" l)
    | _ -> (
      match uncons st "cat" l with
      | `Nil -> attach acc
      | `Cell (c, rest) -> go (n + 1) (c :: acc) rest
      | `Maybe (e, _) ->
        let e, ends =
          match stop with
          | List (c, End) -> (join_all (e :: c), true)
          | List (c, More m) -> (join_all (e :: m.elt :: c), m.ends)
          | _ -> (Any, false)
        in
        let last = match stop with List (_ :: _, _) -> [ e ] | _ -> [] in
        List (List.rev_append acc last, More { elt = e; ends }))
  in
  go 0 [] l

and append_later st l stop =
  step_later st "cat" [ l; stop ] (function
    | [ l; stop ] -> append st l stop
    | _ -> assert false)

let is_char = function
  | Char _ -> Some true
  | Any | Union _ -> None
  | _ -> Some false

(* Is it a String? None when it is not known. *)
let is_text st v =
  match strict st v with
  | List _ as l -> (
    let cells, more = elements st "text" l in
    let cs = List.map (fun c -> is_char (strict st c)) cells in
    if List.mem (Some false) cs then Some false
    else if more <> None || List.mem None cs then None
    else Some true)
  | Any | Kind "List" | Union _ -> None
  | _ -> Some false

let text st who v =
  match is_text st v with
  | Some true -> ()
  | None -> unsure st
  | Some false -> fail st "`%s` expects a String, got %s" who (describe v)

(* What `log` evaluates to see whether it has a String: the elements up to the
   first that is no Char. *)
let rec log_elements ?(n = 0) st v =
  tick st;
  if n > max_walk then give_up st
  else
    match pure st v with
    | List _ as l -> (
      match uncons st "log" l with
      | `Nil | `Maybe _ -> ()
      | `Cell (c, rest) -> (
        let more () = log_elements ~n:(n + 1) st rest in
        match is_char (pure st c) with
        | Some true -> more ()
        | Some false -> ()
        | None -> ignore (branches st [ (fun () -> unit); (fun () -> more (); unit) ])))
    | _ -> ()

(* The text that `show` gives. None when it is not known. *)
let rec text_of st who v =
  let all vs =
    let texts = List.map (text_of st who) vs in
    if List.mem None texts then None
    else Some (String.concat ", " (List.map Option.get texts))
  in
  match strict st v with
  | Num (Is q) -> Some (Q.to_string q)
  | Char (Some c) -> Some (show_char c)
  | Num (In _) | Char None | Bool None -> None
  | Bool (Some b) -> Some (string_of_bool b)
  | Tuple vs -> Option.map (fun s -> "(" ^ s ^ ")") (all vs)
  | List _ as l -> (
    let cells, more = elements st who l in
    let cells = List.map (pure st) cells in
    let known = all cells in
    match more with
    | None -> (
      match known_chars cells with
      | Some (_ :: _ as cs) -> Some (show_string cs)
      | _ -> Option.map (fun s -> "[" ^ s ^ "]") known)
    | Some elt ->
      ignore (branches st [ (fun () -> unit); (fun () -> ignore (text_of st who elt); unit) ]);
      None)
  | Any | Kind ("tuple" | "List" | "value") -> unsure st; None
  | Union _ as v ->
    ignore (each st v (fun v -> ignore (text_of st who v); unit));
    None
  | v ->
    fail st "`%s` expects a number, a Char, a Boolean, or a tuple or list of these, got %s" who
      (describe v)

(* ---- equality and maps ---- *)

let is_open = function Fn { body; _ } -> body == Value.table_body | _ -> false

let possible_kinds k v =
  match v with Any | Union _ -> true | v -> kind v = k || (k = "Map" && is_open v)

(* Filled in below, where `sub` is. *)
let same_type : (state_ -> v -> v -> [ `Answer of bool | `Not_types | `Undecided ]) ref =
  ref (fun _ _ _ -> assert false)
let same_quotient : (state_ -> v -> v -> bool option) ref = ref (fun _ _ _ -> assert false)

(* Some b, or None when it is not known. *)
let rec equal st a b =
  tick st;
  let a = pure st a in
  let b = pure st b in
  let ( &&& ) x f = match x with Some false -> x | Some true -> f () | None -> (
    (* the rest is only compared if this part is equal *)
    match f () with Some false -> Some false | _ -> None | exception Fail _ -> unsure st; None)
  in
  let rec all = function [] -> Some true | f :: fs -> f () &&& fun () -> all fs in
  match a, b with
  | (Any | Union _), _ | _, (Any | Union _) -> unsure st; None
  | _ when is_function a && is_function b -> equal_types st a b
  | (Io _ | Seq _), (Io _ | Seq _) ->
    if same a b then (unsure st; None)
    else fail st "cannot decide whether two effects are equal"
  | Kind k, v | v, Kind k -> if possible_kinds k v then (unsure st; None) else Some false
  | Num (Is x), Num (Is y) -> Some (Q.equal x y)
  | Bool (Some x), Bool (Some y) -> Some (x = y)
  | Num x, Num y -> Range.same x y
  | Bool _, Bool _ -> None
  | Char x, Char y -> if x = None || y = None then None else Some (x = y)
  | Sym x, Sym y -> Some (x = y)
  | Wild, Wild -> Some true
  | Tuple x, Tuple y ->
    if List.compare_lengths x y <> 0 then Some false
    else all (List.map2 (fun a b () -> equal st a b) x y)
  | List _, List _ -> equal_lists st 0 a b
  | Sym s, (List _ as l) | (List _ as l), Sym s -> equal_lists st 0 (text_value s) l
  | Map x, Map y | Theory x, Theory y ->
    if x == y then Some true
    else if List.compare_lengths x.entries y.entries <> 0 then Some false
    else
      let same_value t u () =
        let a = force st t in
        equal st a (force st u)
      in
      all
        (List.map
           (fun (k, t) () ->
             match find st y k with
             | [ `Hit u ] -> same_value t u ()
             | [ `Miss ] -> Some false
             | _ -> unsure st; None)
           x.entries
         @ [ (fun () ->
               match x.default, y.default with
               | None, None -> Some true
               | Some t, Some u -> same_value t u ()
               | _ -> Some false) ])
  | f, Map _ | Map _, f when is_open f -> unsure st; None
  | _ -> Some false

(* As in Eval *)
and waits = function Fn c -> Ast.defers c.body | _ -> false

and equal_types st a b =
  match a, b with
  | Fn x, Fn y when x == y || (x.body == y.body && x.env == y.env) -> Some true
  | Builtin x, Builtin y when x.name = y.name && x.arg = None && y.arg = None -> Some true
  | Op x, Op y when x = y -> Some true
  | Kind _, _ | _, Kind _ -> unsure st; None
  | Builtin { name = "class"; arg = Some (Tuple [ p; x ]) }, Builtin { name = "class"; arg = Some (Tuple [ q; y ]) } -> (
    match !same_quotient st p q, p with
    | Some false, _ -> Some false
    | known, Builtin { name = "quotient"; arg = Some (Tuple [ _; rel; _ ]) } -> (
      let pos = st.pos in
      let r = strict st (!apply_hook st rel (Tuple [ x; y ])) in
      st.pos <- pos;
      match r with
      | Bool r when known <> None || r = Some false -> r
      | Bool _ | Any | Union _ -> unsure st; None
      | v -> fail st "`=` expects Boolean, got %s" (describe v))
    | _ -> assert false)
  | Builtin { name = "quotient"; arg = Some _ }, Builtin { name = "quotient"; arg = Some _ } ->
    !same_quotient st a b
  | c, f when is_class c || is_class f ->
    if is_open c || is_open f then (unsure st; None) else Some false
  | _ when waits a || waits b ->
    if same_unmarked a b then (unsure st; None) else fail st "cannot decide whether two functions are equal"
  | _ -> (
    match !same_type st a b with
    | `Answer r -> Some r
    (* The same function described twice cannot be told apart here. *)
    | `Not_types when not (same_unmarked a b) -> fail st "cannot decide whether two functions are equal"
    | `Not_types | `Undecided -> unsure st; None)

and equal_lists st n a b =
  tick st;
  let known = function `Maybe _ -> false | _ -> true in
  if n > walk st then equal_lists st 0 (summary st "=" a) (summary st "=" b)
  else
    match uncons st "=" a, uncons st "=" b with
    | `Nil, `Nil -> Some true
    | `Cell (x, r), `Cell (y, s) -> (
      match equal st x y with
      | Some false -> Some false
      | e -> (
        let r = pure st r in
        let s = pure st s in
        match r, s with
        | List _, List _ -> (
          match e, equal_lists st (n + 1) r s with
          | _, Some false -> Some false
          | Some true, r -> r
          | _ -> None)
        | _ -> unsure st; None))
    | x, y when known x && known y -> Some false
    | _ -> unsure st; None

(* The entries a key may lead to, without falling back to `_`. *)
and find st m k =
  match key_of k with
  | Union _ | Bool None | Num (In _) when (match alternatives k with [ _ ] -> false | _ -> true) ->
    let found = List.concat_map (find st m) (alternatives k) in
    List.fold_left
      (fun acc r ->
        let dup = function
          | `Hit t, `Hit u -> t == u
          | `Miss, `Miss -> true
          | _ -> false
        in
        if List.exists (fun a -> dup (a, r)) acc then acc else acc @ [ r ])
      [] found
  | _ when is_function k && not (is_open k || is_class k || k = Kind "function") -> [ `Miss ]
  | _ ->
    let rec go acc = function
      | [] -> List.rev (`Miss :: acc)
      | (k', t) :: rest ->
        if not (possible_kinds (kind k') k) then go acc rest
        else (
          match equal st k' k with
          | Some true -> List.rev (`Hit t :: acc)
          | Some false -> go acc rest
          | None -> go (`Hit t :: acc) rest)
    in
    go [] m.entries

let missing st pos k = fail_at st pos "key %s is not in the domain of the map" (show `None k)

(* if(c, x, y) is get(map((true, x), (false, y)), c), so both are an `if`. *)
let is_if (m : Ast.map) =
  match m with
  | { pairs = [ ({ node = Bool a; _ }, _); ({ node = Bool b; _ }, _) ]; default = None } -> a <> b
  | _ -> false

(* An unknown value that may be a key or not. Nothing is said about a map
   with both Booleans: it is meant for a Boolean. For an `if`, see select. *)
let unproven_key st keys =
  let has b = List.exists (function Bool (Some c) -> b = c | _ -> false) keys in
  if has true && has false then unsure st
  else unproven st "a key that is not in the domain of the map"

(* ---- environments ---- *)


let of_builtin name =
  match Hashtbl.find_opt Eval.builtins name with
  | None -> None
  | Some (Value.Operator o) -> Some (Op o.op)
  | Some (Value.Builtin b) -> Some (Builtin { name = b.name; arg = None })
  | Some (Value.Tuple _) ->
    (* Axm *)
    let part (e : Ast.t) =
      match e.node with
      | Fn (params, body) ->
        Fn { params; body; env = { modul = no_module; vars = []; known = [] }; folds = [] }
      | Op o -> Op o
      | _ -> assert false
    in
    Some (Tuple (Builtin { name = Symbolic.objects; arg = None } :: List.map part Structure.axm))
  | Some _ -> Some (tagged "nothing" unit)

let lookup env name =
  match List.assoc_opt name env.vars with
  | Some v -> Some (ready v)
  | None -> (
    match find_binding env.modul name with
    | Some t -> Some t
    | None -> Option.map ready (of_builtin name))

let named_key f (arg : Ast.t) =
  match f, arg.node with (Map m | Theory m), Str x -> entry m x | _ -> None

let pack = function [ v ] -> v | vs -> Tuple vs
(* The names of a let, and what they stand for. Filled in below. *)
let enter_let : (state_ -> env -> Ast.block -> env) ref = ref (fun _ _ _ -> assert false)
let static_import : (state_ -> modul -> string -> v) ref = ref (fun _ _ _ -> assert false)

(* ---- calls ---- *)

let arity_error st who want got = fail st "%s takes %d argument(s), got %d" who want got

(* Split an argument into [want] parts. *)
let unpack st who want arg =
  if want = 1 then [ arg ]
  else
    match pure st arg with
    | Tuple vs when List.length vs = want -> vs
    | Tuple vs -> arity_error st (who ()) want (List.length vs)
    | Any | Kind "tuple" -> unsure st; List.init want (fun _ -> Any)
    | _ -> arity_error st (who ()) want 1

(* A value, as the checker describes it. *)
let rec describe_value whole =
  match whole with
  | Value.Num q -> Num (Is q)
  | Char c -> Char (Some c)
  | Bool b -> Bool (Some b)
  | Sym s -> Sym s
  | Tuple vs -> Tuple (List.map describe_value vs)
  | Nil -> nil
  | Cons c -> (
    match describe_value c.rest with
    | List (cells, t) -> List (describe_value c.head :: cells, t)
    | _ -> Any)
  | Map m | Theory m ->
    let entry (k, (t : Value.thunk)) =
      let result =
        match t.state with
        | Done v -> ready (describe_value v)
        | Failed (Ast.Error (pos, text), _) ->
          { (ready Any) with state = Failed (Fail { pos; inside = None; text; stem = text; exact = false }) }
        | _ -> ready Any
      in
      (describe_value k, result)
    in
    let default = Option.map (fun t -> snd (entry (Value.Wild, t))) m.default in
    let m = { empty_map with entries = List.map entry m.entries; default } in
    (match whole with Value.Theory _ -> Theory m | _ -> Map m)
  | Closure { params; body; env; _ }
    when body == Value.table_body || body == Value.constant_body
         || (env.modul == Subtype.no_module && env.vars = []) ->
    let vars = List.map (fun (x, v) -> (x, describe_value v)) env.vars in
    Fn { params; body; env = { modul = no_module; vars; known = [] }; folds = [] }
  | _ -> Any

let rec free (e : Ast.t) =
  match e.node with
  | Name x -> [ x ]
  | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Import _ | Fn _ | Let _ -> []
  | Paren e | Infix (_, e) | Defer e | Defers (_, e) | Open e | From (e, _) -> free e
  | Call (f, es) -> List.concat_map free (f :: es)
  | Tuple es | List es | Export es -> List.concat_map free es
  | Get (a, b) -> free a @ free b
  | Map { pairs; default } ->
    List.concat_map (fun (k, v) -> free k @ free v) pairs
    @ (match default with Some e -> free e | None -> [])

(* The calls in e, and the numbers written in it. *)
let rec parts_of (e : Ast.t) =
  let many es =
    let ps = List.map parts_of es in
    (List.concat_map fst ps, List.concat_map snd ps)
  in
  match e.node with
  | Num q -> ([], [ q ])
  | Paren e | Infix (_, e) | Defers (_, e) -> parts_of e
  | Call (f, es) -> let calls, qs = many (f :: es) in (e :: calls, qs)
  | Tuple es | List es -> many es
  | Get (a, b) -> many [ a; b ]
  | _ -> ([], [])

let keys_of m = List.filter_map (function Num (Range.Is q), _ -> Some q | _ -> None) m.entries

(* The numbers written in a function, and in the types that it combines. *)
let rec numbers_of depth c =
  if depth = 0 then []
  else
    let inner = function
      | x, Fn d when Subtype.mentions x c.body -> numbers_of (depth - 1) d
      | x, Map m when Subtype.mentions x c.body -> keys_of m
      | _ -> []
    in
    snd (parts_of c.body) @ List.concat_map inner c.env.vars

(* ---- the sizes of arguments ---- *)

(* Is this call part of the body itself, and not of a function inside it? *)
let rec calls_in (body : Ast.t) e =
  body == e
  ||
  let any = List.exists (fun b -> calls_in b e) in
  match body.node with
  | Paren b | Infix (_, b) | Defer b | Defers (_, b) | Open b -> calls_in b e
  | Call (f, es) -> any (f :: es)
  | Tuple es | List es -> any es
  | Get (a, b) -> any [ a; b ]
  | Map { pairs; default } ->
    any (List.concat_map (fun (k, v) -> [ k; v ]) pairs @ Option.to_list default)
  | _ -> false

(* How the arguments [es] of the call e compare to the parameters of the
   function that makes it. Nothing is evaluated: only names and numbers
   count, and the operations below. *)
let compare_sizes (caller : call) e env es : Descent.arc list =
  let known (e : Ast.t) =
    match (Subtype.strip e).node with
    | Name x -> (match lookup env x with Some { state = Done v; _ } -> Some v | _ -> None)
    | Num q -> Some (Num (Is q))
    | _ -> None
  in
  let number e = match known e with Some (Num n) -> Some n | _ -> None in
  let op (f : Ast.t) =
    match (Subtype.strip f).node with
    | Op o -> Some o
    | _ -> (
      match known f with
      | Some (Op o | Builtin { name = o; arg = None }) -> Some o
      | _ -> None)
  in
  let is_value (a : Ast.t) =
    op a = None && match known a with Some (Fn _ | Builtin _ | Op _ | Composite _ | Map _ | Theory _) -> false | _ -> true
  in
  (* f(a), f(a, b) and a(f, b) *)
  let operation (e : Ast.t) =
    match (Subtype.strip e).node with
    | Call (a, [ f; b ]) when op f <> None && is_value a -> Some (Option.get (op f), [ a; b ])
    | Call (f, ([ { node = Tuple args; _ } ] | args)) -> Option.map (fun f -> (f, args)) (op f)
    | _ -> None
  in
  let is x (a : Ast.t) = match (Subtype.strip a).node with Name y -> x = y | _ -> false in
  let low n = (Range.range n).lo and high n = (Range.range n).hi in
  let at_least q n = match low n with Some (l, _) -> Q.geq l q | None -> false in
  (* e - x, when x is the number n *)
  let rec offset x n e =
    let plus a b = match a, b with Some a, Some b -> Some (Range.add a b) | _ -> None in
    let below q = Some (Range.between None (Some (q, false))) in
    if is x e then Some (Range.Is Q.zero)
    else
      match operation e with
      | Some ("+", [ a; b ]) -> (
        match plus (offset x n a) (number b) with
        | None -> plus (offset x n b) (number a)
        | r -> r)
      | Some ("-", [ a; b ]) -> plus (offset x n a) (Option.map Range.neg (number b))
      | Some ("pred", [ a ]) -> plus (offset x n a) (Some (Range.Is Q.minus_one))
      | Some ("succ", [ a ]) -> plus (offset x n a) (Some (Range.Is Q.one))
      | Some (("/" | "div"), [ a; b ]) when is x a && at_least Q.zero n -> (
        (* At least a share of the lowest x is lost. *)
        match Option.map low (number b), low n with
        | Some (Some (k, _)), Some (l, _) when Q.geq k Q.one ->
          below (Q.sub (Q.div l k) l)
        | _ -> None)
      | Some ("mod", [ a; b ]) when is x b && Range.whole n && at_least Q.one n -> (
        match number a with Some a when Range.whole a -> below Q.minus_one | _ -> None)
      | _ -> None
  in
  let rec dropped x e =
    if is x e then Some 0
    else
      match operation e with
      | Some ("tail", [ a ]) -> Option.map succ (dropped x a)
      | _ -> None
  in
  let arcs j e (i, x) =
    let arc kind strict = { Descent.from = (kind, i); into = (kind, j); strict } in
    match lookup env x with
    | Some { state = Done (Num n); _ } -> (
      match offset x n e with
      | None -> []
      | Some d ->
        let down =
          match high d with
          | Some (h, _) when Q.sign h < 0 -> [ arc Descent.Down (low n <> None) ]
          | Some (h, _) when Q.sign h = 0 -> [ arc Down false ]
          | _ -> []
        and up =
          match low d with
          | Some (l, _) when Q.sign l > 0 -> [ arc Descent.Up (high n <> None) ]
          | Some (l, _) when Q.sign l = 0 -> [ arc Up false ]
          | _ -> []
        in
        down @ up)
    | Some { state = Done (List (_, (End | More { ends = true; _ }))); _ } -> (
      match dropped x e with
      | Some n -> [ arc Length (n > 0) ]
      | None -> [])
    | _ -> []
  in
  let rec own vars = vars == caller.frame || match vars with [] -> false | _ :: vars -> own vars in
  if own env.vars && calls_in caller.fn.body e then
    let once (_, x) = List.length (List.filter (( = ) x) caller.fn.params) = 1 in
    let params = List.filter once (List.mapi (fun i x -> (i, x)) caller.fn.params) in
    List.concat (List.mapi (fun j e -> List.concat_map (arcs j e) params) es)
  else []

let rec eval st env e = from_site st st.site (eval_here st env) e

and eval_here st env (e : Ast.t) =
  tick st;
  st.pos <- e.pos;
  match e.node with
  | Num q -> Num (Is q)
  | Chr c -> Char (Some c)
  | Str s -> of_string s
  | Bool b -> Bool (Some b)
  | Wild -> Wild
  | Op o -> (
    match Hashtbl.find Eval.symbols o with
    | Value.Operator _ -> Op o
    | Value.Builtin b -> Builtin { name = b.name; arg = None }
    | _ -> assert false)
  | Name x -> (
    match lookup env x with
    | Some t -> force st t
    | None -> fail st "`%s` is not bound" x)
  | Paren e | Defers (_, e) -> eval st env e
  | Infix (2, e) -> eval st env e
  | Infix (_, e) ->
    each st (eval st env e) (fun v ->
        st.pos <- e.pos;
        match pure st v with
        | Op _ -> v
        | Builtin { name; arg = None } when Ast.chains name -> v
        | Builtin { name = "foldl" | "foldr"; arg = Some _ } -> v
        | Fn { folds = _ :: _; _ } -> v
        | Any | Kind "function" -> unsure st; v
        | w ->
          let x = match e.node with Name x -> x | _ -> assert false in
          fail st "%s" (Ast.no_chain (Ast.written x) ~claim:(match w with Fn _ -> true | _ -> false)))
  | Tuple es -> Tuple (eval_all st env es)
  | List es -> List (eval_all st env es, End)
  | Fn (params, body) ->
    let c = { params; body; env; folds = [] } in
    if st.quiet = 0 && not (Hashtbl.mem st.generic body.pos) then st.fns <- c :: st.fns;
    Fn c
  | Defer e -> Deferred (later st env e)
  | Map m -> build_map st env m
  | Export names ->
    let entry (e : Ast.t) = match e.node with Name x -> (Sym x, later st env e) | _ -> assert false in
    Theory { empty_map with entries = List.map entry names }
  | Let b -> eval st (!enter_let st env b) b.body
  | Import path -> !static_import st env.modul path
  | Open e ->
    text st "open" (eval st env e);
    (* The file is read when the effect runs, so its content is not known. *)
    Io (Perform (ok Any))
  | From (m, x) ->
    each st (strict st (eval st env m)) (fun v ->
        st.pos <- e.pos;
        match v with
        | Theory _ | Any | Kind "Theory" -> apply st v (Sym x)
        | v -> fail st "names in brackets need a Theory, the value of export(...), got %s" (describe v))
  | Get ({ node = Map m; _ }, k) -> select st env e.pos m k
  | Get (m, k) ->
    each st (strict st (eval st env m)) (fun m ->
        match named_key m k with
        | Some t -> force st t
        | None ->
          let k = eval st env k in
          call_from st e.pos;
          apply st m k)
  | Call (f, args) -> (
    let v = each st (eval st env f) (fun f -> call st env e f args) in
    match List.find_opt (fun (t, _) -> Ast.same t e) env.known with
    | None -> v
    | Some (_, w) -> (
      match v, w with
      | Num a, Num b -> (match Range.meet a b with Some n -> Num n | None -> v)
      | List (a, More _), List (b, _) when List.compare_lengths a b < 0 -> w
      | _ -> v))

and eval_all st env es = List.map (eval st env) es

and call st env (e : Ast.t) f args =
  let pos = e.pos in
  let es = match args with [ { Ast.node = Tuple es; _ } ] -> es | es -> es in
  let many = List.length es > 1 in
  let f = match f with Deferred _ when many -> pure st f | _ -> f in
  match f, args with
  | Fn c, _ when folds_late c es -> eval st env (nested st e es)
  | Fn c, _ when opens st c es -> open_fn st env e c es
  | Op (("and" | "or") as o), _ when many -> decide_exprs st env o es
  (* x(op, a, b), as in Eval: op comes first. *)
  | x, _ when many && is_plain x -> (
    match es with
    | op :: next -> (
      match pure st (eval st env op) with
      | Op (("and" | "or") as o) -> (
        call_from st pos;
        match truth st o x with
        | Some b when b = (o = "or") -> Bool (Some b)
        | Some _ -> decide_exprs st env o next
        | None -> branches st [ (fun () -> Bool (Some (o = "or"))); (fun () -> decide_exprs st env o next) ])
      | opv ->
        let later (e : Ast.t) = { e with node = Ast.Defer e } in
        let next =
          match opv with
          | Fn { params = [ _; _ ] as params; body; _ }
            when Ast.defers body && List.nth (Ast.deferred params body) 1 -> List.map later next
          | _ -> next
        in
        let vs = eval_all st env next in
        call_from st pos;
        apply st x (Tuple (opv :: vs)))
    | [] -> assert false)
  | _ -> (
    match by_name st f args with
    | Some v -> v
    | None -> (
      let arg = pack (eval_all st env (arguments f args es)) in
      call_from st pos;
      match f, arg with
      | (Deferred _ | Io _ | Seq _), List _ when equal st (Sym "deferred") arg <> Some false -> apply st f arg
      | _ ->
        let rec go f arg =
          match pure st f with
          | Fn c when es <> [] && List.length c.params = List.length es -> (
            match if many then pure st arg else Tuple [ arg ] with
            | Tuple args when List.compare_lengths args es = 0 -> enter_fn ~site:(e, env, es) st c args
            | _ -> apply st f arg)
          | Builtin { name = "on"; arg = Some (Tuple [ a; f ]) } -> go f (restrict st a arg)
          | f -> apply st f arg
        in
        go f arg))

(* As in Eval *)
and folds_late c es =
  List.length es > 2 && List.length c.params = 2 && Ast.defers c.body && c.folds <> []
  && not (List.exists (fun (a : claim) -> a.relation) c.folds)

(* As in Eval, but a value that waits is a deferred one. *)
and arguments f args es =
  let later (e : Ast.t) = { e with node = Ast.Defer e } in
  match f with
  | Fn { params; body; _ } when Ast.defers body && List.compare_lengths params es = 0 ->
    List.map2 (fun e d -> if d then later e else e) es (Ast.deferred params body)
  | _ -> args

(* What was made for this call before. The same code has to be the same tree. *)
and remembered st (e : Ast.t) body values make =
  let is r = r.call == e && Option.equal ( == ) r.opened_body body && r.values = values in
  match List.find_opt is (Hashtbl.find_all st.inlined e.pos) with
  | Some r -> r
  | None ->
    let r = make (Hashtbl.length st.inlined) in
    Hashtbl.add st.inlined e.pos r;
    r

and nested st (e : Ast.t) es =
  let f = match e.node with Call (f, _) -> f | _ -> assert false in
  let make _ =
    { call = e; opened_body = None; values = []; instead = Some (Ast.nested { e with node = Call (f, es) }); marked = [] } in
  Option.get (remembered st e None [] make).instead

(* A function with a parameter written defer(x) is followed in the place of its
   call, with the arguments as they are written. So what it asks about one of
   them is known in the others, as x is not 0 in if(x = 0, 0, 1/x). Not if it
   may call itself: then it is followed as any other function. *)
and opens st c es =
  Ast.defers c.body && List.compare_lengths c.params es = 0 && st.opened < max_opened && not (may_recur st c)

and may_recur st c =
  let seen = ref [] in
  let rec from (d : closure) =
    let value x =
      if List.mem x d.params then None
      else
        match lookup d.env x with
        | Some { state = Done v; _ } -> Some v
        | Some { state = Running _; _ } -> Some Any
        | Some t -> (try Some (quietly st (fun () -> force st t)) with Fail _ | Diverges -> Some Any)
        | None -> None
    in
    let reaches x =
      match value x with
      | Some (Fn d) when d.body == c.body -> true
      | Some (Fn d) when List.memq d.body !seen -> false
      | Some (Fn d) -> seen := d.body :: !seen; List.length !seen > 100 || from d
      | Some (Any | Union _ | Deferred _ | Kind _) -> true
      | _ -> false
    in
    List.exists reaches (Ast.free_names d.body)
  in
  from c

and quietly : 'a. state_ -> (unit -> 'a) -> 'a =
 fun st f ->
  st.quiet <- st.quiet + 1;
  Fun.protect ~finally:(fun () -> st.quiet <- st.quiet - 1) f

and open_fn st env (e : Ast.t) c es =
  let is_known = function
    | Num (Is _) | Char (Some _) | Bool (Some _) | Fn _ | Builtin _ | Op _ -> true
    | _ -> false
  in
  (* The arguments that do not wait come first, as in Eval. One that is fully
     known is not followed again. *)
  let args =
    List.map2
      (fun e later -> if later then (e, None) else (e, Some (eval st env e)))
      es (Ast.deferred c.params c.body)
  in
  call_from st e.pos;
  let values = List.concat (List.map2 (fun x -> function _, Some v when is_known v -> [ (x, v) ] | _ -> []) c.params args) in
  let make n =
    let mark = Printf.sprintf "%%%d" n in
    let written = List.filter (fun (x, _) -> not (List.mem_assoc x values)) (List.combine c.params es) in
    let free = List.filter (fun x -> not (List.mem x c.params)) (Ast.free_names c.body) in
    { call = e; opened_body = Some c.body; values = List.map fst values;
      instead = Ast.inline mark written c.body;
      marked = List.map (fun x -> (x, x ^ mark)) (free @ List.map fst values) }
  in
  match remembered st e (Some c.body) (List.map fst values) make with
  | { instead = None; _ } ->
    let value ((e : Ast.t), v) = match v with Some v -> v | None -> eval st env { e with node = Defer e } in
    enter_fn ~site:(e, env, es) st c (List.map value args)
  | { instead = Some code; marked; _ } ->
    let bind vars (x, y) =
      match List.assoc_opt x values, lookup c.env x with
      | Some v, _ -> (y, v) :: vars
      | None, Some t -> (y, force st t) :: vars
      | None, None -> fail st "`%s` is not bound" x
    in
    let env = { env with vars = List.fold_left bind env.vars marked } in
    st.opened <- st.opened + 1;
    Fun.protect ~finally:(fun () -> st.opened <- st.opened - 1) (fun () -> eval st env code)

and by_name st f args =
  match args with [ a ] -> Option.map (force st) (named_key f a) | _ -> None

(* ---- and, or ---- *)

and truth st o v =
  let v = strict st v in
  match v with
  | Bool b -> b
  | Any -> None
  | Union _ -> (
    match each st v (function
      | Bool _ as b -> b
      | Any -> Bool None
      | v -> fail st "`%s` expects Boolean, got %s" o (describe v))
    with Bool b -> b | _ -> None)
  | v -> fail st "`%s` expects Boolean, got %s" o (describe v)

and decide_values st o vs =
  let stop = o = "or" in
  match vs with
  | [] -> Bool (Some (not stop))
  | v :: vs -> (
    match truth st o v with
    | Some b when b = stop -> Bool (Some stop)
    | Some _ -> decide_values st o vs
    | None -> branches st [ (fun () -> Bool (Some stop)); (fun () -> decide_values st o vs) ])

and decide_exprs st env o es =
  let stop = o = "or" in
  match es with
  | [] -> Bool (Some (not stop))
  | e :: es -> (
    match truth st o (eval st env e) with
    | Some b when b = stop -> Bool (Some stop)
    | Some _ -> decide_exprs st env o es
    | None when es = [] -> Bool None
    | None -> (
      match narrow st env e (function Bool (Some b) -> b <> stop | _ -> true) with
      | None -> Bool (Some stop)
      | Some env ->
        branches st
          [ (fun () -> Bool (Some stop)); (fun () -> decide_exprs st env o es) ]))

(* What is known about the variables of e, and about the calls in it, once its
   value passes [test]. None when it never does. Each unknown value is taken
   apart, numbers at [points] and at the numbers e compares with, and the
   parts for which e cannot pass are dropped. *)
and narrow ?(points = []) st env (e : Ast.t) test =
  let quietly f =
    st.quiet <- st.quiet + 1;
    Fun.protect ~finally:(fun () -> st.quiet <- st.quiet - 1) f
  in
  let try_ env e =
    match quietly (fun () -> eval st env e) with
    | v -> Some v
    | exception (Fail _ | Diverges) -> None
  in
  let names = List.sort_uniq compare (free e) in
  let calls, numbers = parts_of e in
  let value env (t : Ast.t) =
    match t.node with
    | Name x -> (match lookup env x with Some { state = Done v; _ } -> v | _ -> Wild)
    | _ -> Option.value (try_ env t) ~default:Wild
  in
  let set env (t : Ast.t) v =
    match t.node with
    | Name x -> { env with vars = (x, v) :: env.vars }
    | _ -> { env with known = (t, v) :: env.known }
  in
  let named = List.map (fun x -> { e with node = Ast.Name x }) names in
  let points =
    let of_value = function
      | Num (Is q) -> [ q ]
      | Map m -> keys_of m
      | Fn c -> numbers_of 3 c
      | _ -> []
    in
    let qs = points @ numbers @ List.concat_map (fun t -> of_value (value env t)) named in
    List.filteri (fun i _ -> i < 12) (List.concat_map (fun q -> [ q; Q.neg q ]) qs)
  in
  let longest =
    let small q = if Q.leq q (Q.of_int 6) && Q.geq q Q.zero then 1 + Q.to_int q else 1 in
    List.fold_left (fun n q -> max n (small q)) 1 points
  in
  let passes env t alt =
    match try_ (set env t alt) e with
    | Some v -> List.exists test (match v with Union u -> u.members | v -> split_up v)
    | None -> false
  in
  (* What is left of one alternative. *)
  let reduce env t = function
    | Num (In _ as n) ->
      let pieces = Range.cut points n in
      let kept = List.filter (fun p -> passes env t (Num p)) pieces in
      if List.compare_lengths kept pieces = 0 then [ Num n ]
      else List.map (fun n -> Num n) (Range.glue pieces kept)
    | List (cells, More m) as l -> (
      (* By length: each short one, and all that are longer. *)
      let more n = cells @ List.init n (fun _ -> m.elt) in
      let pieces =
        List.init longest (fun n -> List (more n, End)) @ [ List (more longest, More m) ]
      in
      let kept = List.filter (passes env t) pieces in
      let dropped = List.length pieces - List.length kept in
      let suffix = List.filteri (fun i _ -> i >= dropped) pieces in
      if dropped = 0 then [ l ]
      else if kept <> [] && List.for_all2 ( == ) kept suffix then [ List (more dropped, More m) ]
      else kept)
    | v -> List.filter (passes env t) (split_up v)
  in
  let rec refine env = function
    | [] -> Some env
    | t :: ts -> (
      let old = value env t in
      match old with
      | Any | Bool None | Num (In _) | Union _ | List (_, More _) -> (
        let whole = match old with Union u -> u.members | v -> [ v ] in
        match List.concat_map (reduce env t) whole with
        | [] -> None
        | kept ->
          let v =
            match old, kept with
            | (Any | Bool None), _ when List.compare_lengths kept (split_up old) = 0 -> old
            | _, [ v ] -> v
            | _, members -> join_all ~soft:(is_soft old) members
          in
          refine (if same v old then env else set env t v) ts)
      | _ -> refine env ts)
  in
  let first n l = List.filteri (fun i _ -> i < n) l in
  let pos = st.pos in
  let r =
    match refine env (first 4 named) with
    | None -> None
    | Some env' ->
      (* Once more for what turned out to be a number or a list. *)
      let env' =
        if env'.vars == env.vars then Some env' else refine env' (first 4 named)
      in
      let inner = List.filter (fun c -> c != e) calls in
      Option.bind env' (fun env -> refine env (first 4 inner))
  in
  st.pos <- pos;
  r

(* ---- maps ---- *)

and key st env (e : Ast.t) =
  (* All of a text is evaluated here, as in Eval. *)
  let rec spine n = function
    | List (_, Later t) when n < walk st -> spine (n + 1) (strict st (force st t))
    | _ -> ()
  in
  match strict st (eval st env e) with
  (* It may be a class. *)
  | Kind "function" as k -> unsure st; k
  | k when is_class k -> k
  | (Wild | Fn _ | Builtin _ | Op _ | Composite _) as k ->
    fail_at st e.pos "%s cannot be a map key" (describe k)
  | List (Char _ :: _, _) as k -> spine 0 k; key_of k
  | k -> k

and keyed st env (m : Ast.map) =
  let add acc ((k : Ast.t), v) =
    let kv = key st env k in
    List.iter
      (fun (k', _) ->
        if possible_kinds (kind k') kv then
          match equal st k' kv with
          | Some true ->
            fail_at st k.pos "key %s is bound twice in one map" (show `None kv)
          | Some false -> ()
          | None -> unsure st)
      (List.rev acc);
    (kv, v) :: acc
  in
  List.rev (List.fold_left add [] m.pairs)

and build_map st env m =
  let entries = List.map (fun (k, v) -> (k, later st env v)) (keyed st env m) in
  Map { entries; default = Option.map (later st env) m.default; universe = false }

and later st env (e : Ast.t) =
  let f env () = eval st env e in
  let site = st.site in
  let rec again env = suspend ~code:(code env) (from_site st site (f env))
  and code env = { part = Expr e; scope = env; again } in
  suspend_code st e.pos ~code:(code env) (f env)

(* get(map(...), k) picks a branch without building the map. When k is not
   known exactly, every branch it may pick is evaluated, with what the choice
   says about the variables in k. *)
and select st env pos m (k : Ast.t) =
  let pairs = keyed st env m in
  let by_name =
    match k.node with
    | Str x -> List.find_opt (function Sym s, _ -> s = x | _ -> false) pairs
    | _ -> None
  in
  match by_name with
  | Some (_, v) -> eval st env v
  | None -> (
    let kv = pure st (eval st env k) in
    (* The branches one alternative of the key may take. *)
    let choices alt =
      let rec go acc = function
        | [] ->
          List.rev ((match m.default with Some e -> `Default e | None -> `Missing alt) :: acc)
        | ((k', _) as pair) :: rest ->
          if not (possible_kinds (kind k') alt) then go acc rest
          else (
            match equal st k' alt with
            | Some true -> List.rev (`Pair pair :: acc)
            | Some false -> go acc rest
            | None -> go (`Pair pair :: acc) rest)
      in
      go [] pairs
    in
    let values () = List.map (fun (k, v) -> (k, suspend (placed st (fun () -> eval st env v)))) pairs in
    let points = List.filter_map (function Num (Is q), _ -> Some q | _ -> None) pairs in
    let alts = alternatives kv in
    let same_choice a b =
      match a, b with
      | `Pair p, `Pair q -> p == q
      | `Default _, `Default _ | `Missing _, `Missing _ -> true
      | _ -> false
    in
    let all =
      List.fold_left
        (fun acc c -> if List.exists (same_choice c) acc then acc else acc @ [ c ])
        [] (List.concat_map choices alts)
    in
    (* The key is not there, or may not be, and that need not be an error. For
       an `if` that is hardly ever meant, so the warning is about its condition. *)
    let absent () =
      st.pos <- pos;
      if is_if m then begin
        st.pos <- k.pos;
        unproven st "an `if` condition that is not a Boolean";
        st.pos <- pos
      end
      else unproven_key st (List.map fst pairs)
    in
    match all with
    | [ `Pair (_, v) ] | [ `Default v ] -> eval st env v
    | [ `Missing k ] -> (
      match is_set st (values ()) with
      | `Yes -> if is_if m then absent (); Bool (Some false)
      | `No -> missing st pos k
      | `Unknown -> absent (); Bool (Some false))
    | all ->
      let soft = is_soft kv in
      let run c =
        let test alt = List.exists (same_choice c) (choices alt) in
        let env =
          match c, k.node with
          | `Pair (k', _), Name x when kind k' <> "Map" && kind k' <> "tuple" ->
            Some { env with vars = (x, of_key k') :: env.vars }
          | _ -> narrow ~points st env k test
        in
        match env, c with
        | None, _ -> None
        | Some env, (`Pair (_, v) | `Default v) -> Some (fun () -> eval st env v)
        | Some _, `Missing k -> (
          match is_set st (values ()) with
          | `Yes -> if is_if m then absent (); Some (fun () -> Bool (Some false))
          | `No when not soft -> Some (fun () -> missing st pos k)
          | `No -> absent (); None
          | `Unknown -> absent (); Some (fun () -> Bool (Some false)))
      in
      match List.filter_map run all with
      | [] -> raise Diverges
      | fs -> branches st fs)

(* Is this map a set, as in Eval? The values are evaluated without warnings,
   because the run may not need them. To answer this for a map inside such a
   value could take very long, so there it is not known. *)
and is_set st entries =
  let pos = st.pos in
  let rec all sure = function
    | [] -> if sure then `Yes else `Unknown
    | (_, t) :: rest -> (
      match strict st (force st t) with
      | Bool (Some true) -> all sure rest
      | Any | Bool None | Kind "deferred" -> all false rest
      | Union u
        when List.exists (function Any | Bool (Some true | None) | Kind "deferred" -> true | _ -> false)
            u.members -> all false rest
      | _ | (exception Fail _) -> `No
      | exception Diverges -> (
        (* As in a recursive call. One value that is not true is still enough. *)
        match all false rest with
        | `No -> `No
        | _ -> give_up st; `Unknown))
  in
  let unknown = function Any | Union _ | Kind _ -> true | _ -> false in
  if entries = [] then `Yes
  else if st.asking then `Unknown
  else begin
    st.asking <- true;
    st.quiet <- st.quiet + 1;
    let r = all (not (List.exists (fun (k, _) -> unknown k) entries)) entries in
    st.quiet <- st.quiet - 1;
    st.asking <- false;
    st.pos <- pos;
    r
  end

(* The key is not there, and it is not known whether the map is a set. *)
and maybe_missing st pos =
  st.pos <- pos;
  unproven st "a key that is not in the domain of the map";
  Bool (Some false)

(* ---- applying values ---- *)

and apply st f arg =
  match f, arg with
  | (Deferred _ | Io _ | Seq _), List _ when equal st (Sym "deferred") arg <> Some false ->
    if equal st (Sym "deferred") arg = Some true then f else (give_up st; Any)
  | _ -> (
    match pure st f with
    | Union _ as f -> each st f (fun f -> apply st f arg)
    | Any | Kind ("function" | "Map" | "Theory" | "deferred") -> give_up st; Any
    | Fn c -> (
      if List.length c.params = 1 then enter_fn st c [ arg ]
      else
        each st (pure st arg) (function
          | Tuple [] when has_identity c -> claimed_identity st c
          | Tuple (x :: (_ :: _ :: _ as rest) as args) when c.folds <> [] ->
            let relations, operations = List.partition (fun (a : claim) -> a.relation) c.folds in
            if relations <> [] && operations <> [] then
              fail st "%s %s" (describe (Fn c)) Ast.two_meanings;
            in_claim st (if relations <> [] then `Chain else `Fold) c.folds args;
            judge_later st `Call c.folds args;
            if relations <> [] then chain st (Fn c) args
            else List.fold_left (fun acc a -> enter_fn st c [ acc; a ]) x rest
          | arg ->
            enter_fn st c
              (unpack st (fun () -> describe (Fn c)) (List.length c.params) arg)))
    | Builtin b -> apply_builtin st b.name b.arg arg
    | Op o -> (
      match (if o = "cat" || o = "effect" || o = "=" then arg else pure st arg) with
      | Tuple vs -> apply_operator st o vs
      | (Any | Kind "tuple") as v -> unknown_args st o v
      | Union _ as v ->
        each st v (function
          | Tuple vs -> apply_operator st o vs
          | (Any | Kind "tuple") as v -> unknown_args st o v
          | v -> apply_operator st o [ v ])
      | v -> apply_operator st o [ v ])
    | Composite fs -> List.fold_left (fun v g -> apply st g v) arg fs
    | Map m -> apply_map st m arg
    | Theory m -> apply_theory st m arg
    | Io _ | Seq _ ->
      let pos = st.pos in
      each st (pure st arg) (function
        | Any -> unproven_key st []; Any
        | k -> missing st pos k)
    | v -> seed_call st v arg)

(* As in Eval: x(op) is op(x), and x(op, a, b) is op(x, a, b). *)
and seed_call st x arg =
  let not_callable () =
    fail st "%s is a value; to combine it, pass an operator first, as in 1(+, 2)" (describe x)
  in
  let pos = st.pos in
  let pure v = let v = pure st v in st.pos <- pos; v in
  each st (pure arg) (function
    | op when is_function op -> apply st op x
    (* x(m) is m(x) for a set or a map m too *)
    | Map _ as m -> apply st m x
    | Kind "Map" -> unsure st; Any
    | Tuple (op :: (_ :: _ as args)) ->
      each st (pure op) (function
        | op when is_function op -> seed_from st x op args
        | Any -> unsure st; Any
        | _ -> not_callable ())
    | Any | Kind "tuple" -> unsure st; Any
    | _ -> not_callable ())

(* As in Eval. *)
and chain st r args =
  let pos = st.pos in
  let rec go = function
    | a :: (b :: rest as next) -> (
      st.pos <- pos;
      let v =
        each st (strict st (apply st r (Tuple [ a; b ]))) (fun v ->
            match v with
            | Bool _ -> v
            | Any -> unsure st; Bool None
            | v ->
              st.pos <- pos;
              fail st "%s is claimed to be a relation, but it gives %s" (describe r) (describe v))
      in
      if rest = [] then v
      else
        match v with
        | Bool (Some false) -> v
        | Bool (Some true) -> go next
        | _ -> branches st [ (fun () -> Bool (Some false)); (fun () -> go next) ])
    | _ -> assert false
  in
  go args

(* As in Builtins, for what is certain. *)
and in_claim st how claims args =
  let pos = st.pos in
  let has a =
    let answer =
      each st (strict st (force st a.type_)) (fun t ->
          match as_type st a.operation t with
          | None -> unsure st; Bool None
          | Some t ->
            let all = List.map (fun v -> boolean st a.operation (strict st (apply st t v))) args in
            Bool (if List.mem (Some false) all then Some false else if List.mem None all then None else Some true))
    in
    match answer with Bool b -> b | _ -> None
  in
  let found = List.map has claims in
  st.pos <- pos;
  if List.for_all (( = ) (Some false)) found then fail st "%s" (Structure.outside_claim how (List.length args))
  else if not (List.mem (Some true) found) then unsure st

(* A fold is only as good as the claims about its operation. *)
and judge_later st how claims args =
  if st.quiet = 0 && not st.assumed then
    st.folded <- (st.pos, st.site, how, claims, args) :: st.folded

and has_identity c = List.exists (fun a -> a.neutral <> None) c.folds

(* As in Eval. *)
and claimed_identity st c =
  let pos = st.pos in
  let e = List.map (force st) (List.filter_map (fun a -> a.neutral) c.folds) in
  st.pos <- pos;
  match e with
  | [] -> assert false
  | e :: rest ->
    let same = List.map (equal st e) rest in
    if List.mem (Some false) same then
      fail st "%s has more than one identity" (describe (Fn c));
    if List.mem None same then unproven st "a function with more than one identity";
    e

(* An operator applied to an argument list of unknown length. *)
and unknown_args st o _ =
  unsure st;
  match o with
  | "+" | "*" -> number_
  | "and" | "or" -> Bool None
  | "cat" -> give_up st; some_list Any
  | "." | ".." -> Kind "function"
  | "union" | "inter" -> Kind "Map"
  | _ -> Any

and apply_map st m arg =
  let k = pure st arg in
  let soft = is_soft k in
  let pos = st.pos in
  let hit = function
    | `Hit t -> Some (fun () -> force st t)
    | `Miss -> (
      match m.default with
      | Some t -> Some (fun () -> force st t)
      | None -> (
        match is_set st m.entries, k with
        | `Yes, k when is_function k && List.for_all (fun (key, _) -> is_plain key) m.entries ->
          (* A set of values never has a function as a member: whatever the
             values are, this is false. It is no error, so it is said once. *)
          warn st (issue st pos "this is always false: a function is never a member of a set of values");
          Some (fun () -> Bool (Some false))
        | `Yes, _ -> Some (fun () -> Bool (Some false))
        | _, Any -> unproven_key st (List.map fst m.entries); Some (fun () -> Any)
        | `No, _ when soft -> unproven_key st (List.map fst m.entries); None
        | `No, k -> Some (fun () -> missing st pos k)
        | `Unknown, _ -> Some (fun () -> maybe_missing st pos)))
  in
  match List.filter_map hit (find st m k) with
  | [] -> unsure st; Any
  | fs -> branches ~soft st fs

and apply_theory st m arg =
  let k = pure st arg in
  let soft = is_soft k and pos = st.pos in
  let hit = function
    | `Hit t -> Some (fun () -> force st t)
    | `Miss when soft -> unproven st "a name that the Theory does not export"; None
    | `Miss -> Some (fun () -> fail_at st pos "the Theory does not export %s" (show `None k))
  in
  match List.filter_map hit (find st m k) with
  | [] -> unsure st; Any
  | fs -> branches ~soft st fs

(* Call a function. Its body is evaluated for each argument it gets; deep
   recursion is followed exactly for a while, and then with less and less
   detail until the result no longer changes. *)
and enter_fn ?site st c args =
  tick st;
  (match st.active with
   | [] -> st.edges <- []
   | caller :: _ ->
     let relation =
       match site with
       | Some (e, env, es) -> lazy (compare_sizes caller e env es)
       | None -> lazy []
     in
     st.edges <- { caller = caller.fn.body; callee = c.body; relation } :: st.edges);
  let nested = List.length (List.filter (fun a -> a.fn.body == c.body) st.active) in
  let unroll = unroll st in
  if nested > max_unroll + 40 then (lost st; Any)
  else
    let args =
      if nested < unroll then args
      else if nested < unroll + 10 then List.map (widen 4) args
      else List.map coarse args
    in
    let vars = List.combine c.params args in
    let matches fn arg = same_fn fn c && same_vars arg vars in
    match List.find_opt (fun a -> matches a.fn a.arg) st.active with
    | Some a -> (
      a.used <- true;
      a.looped <- true;
      st.lowest <- min st.lowest a.level;
      unsure st;
      match a.guess with None -> raise Diverges | Some v -> v)
    | None -> (
      let site = if c.body.pos.file = st.own then None else Some st.site in
      match List.find_opt (fun (fn, s, arg, _, _) -> s = site && matches fn arg) st.finished with
      | Some (_, _, _, r, pos) -> st.pos <- pos; get r
      | None ->
        let shadowed (e, _) = List.exists (fun x -> Subtype.mentions x e) c.params in
        let env =
          { c.env with
            vars = List.rev_append vars c.env.vars;
            known = List.filter (fun k -> not (shadowed k)) c.env.known }
        in
        let active = st.active and edges = st.edges and opened = st.opened in
        st.opened <- 0;
        let looped = ref false in
        let r, keep =
          scoped st (fun level ->
              let a =
                { fn = c; arg = vars; frame = env.vars; level; guess = None; used = false;
                  looped = false }
              in
              st.active <- a :: active;
              let rec settle n =
                a.used <- false;
                let r = eval st env c.body in
                if not a.used then r
                else
                  let next =
                    match a.guess with
                    | None -> widen 4 r
                    | Some g -> widen 4 (join_all [ g; r ])
                  in
                  let next = if n > 6 then Any else next in
                  if a.guess <> None && same next (Option.get a.guess) then next
                  else (a.guess <- Some next; settle (n + 1))
              in
              Fun.protect ~finally:(fun () -> looped := a.looped; st.opened <- opened) (fun () -> settle 0))
        in
        st.active <- active;
        if !looped && not (ends st c ~since:edges) then give_up st;
        if keep && st.quiet = 0 && not st.assumed then begin
          st.finished_size <- st.finished_size + 1;
          if st.finished_size > 60 then begin
            st.finished <- List.filteri (fun i _ -> i < 30) st.finished;
            st.finished_size <- 31
          end;
          st.finished <- (c, site, vars, r, st.pos) :: st.finished
        end;
        get r)

(* Does the recursion through c end? [since] is what was called before it. *)
and ends st c ~since =
  let rec recent n acc = function
    | l when l == since -> Some acc
    | [] -> None
    | e :: l -> if n = 0 then None else recent (n - 1) (e :: acc) l
  in
  match recent max_edges [] st.edges with
  | None -> false
  | Some edges ->
    let bodies = ref [] in
    let number (b : Ast.t) =
      match List.assq_opt b !bodies with
      | Some n -> n
      | None ->
        let n = List.length !bodies in
        bodies := (b, n) :: !bodies;
        n
    in
    Descent.ends
      (List.map
         (fun e ->
           { Descent.caller = number e.caller; callee = number e.callee; arcs = Lazy.force e.relation })
         edges)
      (number c.body)

(* Each argument may have alternatives; try the combinations. *)
and spread st vs f =
  let size = List.fold_left (fun n v -> match v with Union u -> n * List.length u.members | _ -> n) 1 vs in
  let vs = if size > 24 then List.map (function Union _ -> Any | v -> v) vs else vs in
  let rec go acc = function
    | [] -> f (List.rev acc)
    | v :: vs -> each st v (fun v -> go (v :: acc) vs)
  in
  go [] vs

and number st who = function
  | Num n -> n
  | Any -> unsure st; Range.any
  | v -> fail st "`%s` expects Number, got %s" who (describe v)

and finite_map st who = function
  | Map m -> Some m
  | Any | Kind "Map" -> unsure st; None
  | v -> fail st "`%s` expects a finite Set or Map, got %s" who (describe v)

and apply_operator st o args =
  match o with
  | "and" | "or" -> decide_values st o args
  | "+" | "*" ->
    spread st (List.map (strict st) args) (fun args ->
        let ns = List.map (number st o) args in
        let unit, f = if o = "+" then (Q.zero, Range.add) else (Q.one, Range.mul) in
        Num (List.fold_left f (Is unit) ns))
  | "=" -> (
    match List.map (pure st) args with
    | [] -> Bool (Some true)
    | [ Any ] -> unsure st; Bool (Some true)
    | vs when List.exists (function Any -> true | _ -> false) vs ->
      unsure st;
      Bool None
    | x :: rest ->
      let rec all = function
        | [] -> Some true
        | y :: ys -> (
          match equal st x y with
          | Some false -> Some false
          | Some true -> all ys
          | None -> (
            match all ys with
            | Some false -> Some false
            | _ -> None
            | exception Fail _ -> unsure st; None))
      in
      Bool (all rest))
  | "." | ".." -> (
    let args = List.map (strict st) args in
    spread st args (fun args ->
        List.iter
          (function
            | Map _ -> ()
            | v when is_function v -> ()
            | Any | Kind "Map" -> unsure st
            | v -> fail st "composition expects functions, got %s" (describe v))
          args;
        let id = function Builtin { name = "id"; arg = None } -> true | _ -> false in
        match args with
        | [] -> Builtin { name = "id"; arg = None }
        | [ f ] -> f
        | _ -> (
          let flat = function Composite fs -> fs | f -> [ f ] in
          let fs = List.filter (fun f -> not (id f)) (if o = "." then List.rev args else args) in
          match List.concat_map flat fs with
          | [] -> Builtin { name = "id"; arg = None }
          | [ f ] -> f
          | fs -> Composite fs)))
  | "cat" -> (
    List.iter (function Deferred _ -> () | v -> check_list st "cat" v) args;
    match List.rev args with
    | [] -> nil
    | [ x ] -> x
    | last :: before -> (
      let v = List.fold_left (fun rest l -> append st l rest) last before in
      match v with
      | Deferred _ | Seq _ -> (
        let v = strict st v in
        check_list st "cat" v;
        v)
      | v -> v))
  | "union" | "inter" ->
    let ms = List.map (strict st) args in
    spread st ms (fun ms ->
        let types = List.exists is_function ms in
        if types then
          List.iter (fun v -> if is_type v = Some false then ignore (finite_map st o v)) ms;
        let ms' =
          List.map (fun v -> if types || is_type v = Some true then None else finite_map st o v) ms
        in
        match ms' with
        | [] ->
          Map (if o = "union" then empty_map
               else { entries = []; default = Some (ready (Bool (Some true))); universe = true })
        | [ _ ] -> List.hd ms
        | _ when types -> algebra st o ms
        | _ when o = "inter" && List.for_all (function Map _ -> true | _ -> false) ms -> (
          let everything = function Map m -> m.universe | _ -> false in
          match List.filter (fun v -> not (everything v)) ms with
          | [] -> List.hd ms
          | [ v ] -> v
          | ms when List.exists (fun v -> is_type v = Some true) ms -> algebra st o ms
          | ms -> combine st o (List.filter_map (function Map m -> Some m | _ -> None) ms))
        | _ when List.for_all (function Map _ -> true | _ -> false) ms ->
          combine st o (List.filter_map (function Map m -> Some m | _ -> None) ms)
        | _ when List.mem true (List.map Option.is_none ms') -> unsure st; Any
        | _ -> combine st o (List.map Option.get ms'))
  | "effect" -> (
    List.iter (fun v -> each st v (fun v -> match tag v with
      | `None -> not_effect st v
      | `Unknown -> unsure st; v
      | `Tag _ -> v) |> ignore) args;
    match args with
    | [ x ] -> x
    | _ -> List.fold_left (sequence st) (ok unit) args)
  | _ -> assert false

(* Some b, or None when it is not known. *)
and is_type = function
  | Map m -> Some (m.default <> None)
  | v when is_function v -> Some true
  | Any | Kind "Map" -> None
  | _ -> Some false

(* Evaluate what is inside a key. *)
and settle st = function
  | Tuple vs -> List.iter (settle st) vs
  | List (cells, tail) ->
    List.iter (settle st) cells;
    (match tail with Later t -> settle st (strict st (force st t)) | _ -> ())
  | Map m | Theory m -> List.iter (fun (_, t) -> settle st (force st t)) m.entries
  | _ -> ()

(* A set read as a type, as in Builtins. None when it is not known. *)
and as_type st who v =
  let rec has_class = function
    | Tuple vs -> List.exists has_class vs
    | List (cells, _) -> List.exists has_class cells
    | v -> is_class v
  in
  match v with
  | Map ({ default = None; _ } as m) when List.exists (fun (k, _) -> has_class k) m.entries ->
    let known = ref true in
    let is_in (k, t) =
      settle st k;
      match strict st (force st t) with
      | Bool (Some yes) -> if yes then Some k else None
      | Bool None | Any | Union _ -> unsure st; known := false; None
      | v -> fail st "`%s` expects a type or a set, got a map to %s" who (describe v)
    in
    let ks = List.filter_map is_in m.entries in
    let at = Map { m with entries = List.mapi (fun i k -> (Num (Is (Q.of_int i)), ready k)) ks } in
    if not !known then None
    else if ks = [] then Some (Map { empty_map with default = Some (ready (Bool (Some false))) })
    else (
      match (Structure.one_of (List.length ks)).node with
      | Fn (params, body) ->
        Some (Fn { params; body; env = { modul = no_module; vars = [ ("k", at) ]; known = [] }; folds = [] })
      | _ -> assert false)
  | Map ({ default = None; _ } as m) ->
    let rec has_function = function
      | Tuple vs -> List.exists has_function vs
      | List (cells, _) -> List.exists has_function cells
      | Map { entries; default = None; _ } ->
        List.exists
          (function _, { state = Done v; _ } -> has_function v | _ -> false) entries
      | Kind _ -> false  (* it may be a class *)
      | v -> is_function v
    in
    let known = ref true in
    let lose () = unsure st; known := false in
    let member (k, _) =
      settle st k;
      if has_function k then
        fail st "`%s` cannot use this set as a type: `=` cannot decide about %s" who (describe k);
      if exact st k = None then lose ()
    in
    let answer (_, t) =
      match strict st (force st t) with
      | Bool (Some _) -> ()
      | Bool None | Any | Union _ -> lose ()
      | v -> fail st "`%s` expects a type or a set, got a map to %s" who (describe v)
    in
    List.iter member m.entries;
    List.iter answer m.entries;
    if !known then Some (Map { m with default = Some (ready (Bool (Some false))) }) else None
  | Any | Kind "Map" -> unsure st; None
  | v when is_type v = Some true -> Some v
  | v -> fail st "`%s` expects a type or a set, got %s" who (describe v)

and algebra st who args =
  let args = List.map (as_type st who) args in
  if List.mem None args then Kind "function"
  else
    let args = List.filter_map Fun.id args in
    let logic =
      [ ("and", Op "and"); ("or", Op "or"); ("not", Builtin { name = "not"; arg = None }) ]
    in
    let vars = List.mapi (fun i v -> (Subtype.part (i + 1), v)) args @ logic in
    Fn { params = [ "x" ]; body = Subtype.algebra who st.pos (List.length args);
         env = { modul = no_module; vars; known = [] }; folds = [] }

and combine st o ms =
  let exception Unknown in
  (* As in Builtins. *)
  let joined open_ k t u =
    let other () =
      each st (force st u) (function
        | Bool b -> Bool b
        | Any -> unsure st; Bool None
        | _ -> Bool (Some open_))
    in
    let closed () = Bool (Some (not open_)) in
    match k with
    | Any | Union _ -> raise Unknown
    | _ ->
      suspend (fun () ->
          each st (force st t) (function
            | Bool (Some b) when b = open_ -> other ()
            | Bool None -> branches st [ closed; other ]
            | Any -> unsure st; branches ~soft:true st [ (fun () -> Any); other ]
            | v -> v))
  in
  let lookup m k =
    match find st m k with
    | [ `Hit u ] -> Some u
    | [ `Miss ] -> None
    | _ -> raise Unknown
  in
  let union a b =
    if a.universe then a
    else if b.universe then b
    else
      let also other (k, t) =
        (k, match other with Some u -> joined false k t u | None -> t)
      in
      let left (k, t) = also (match lookup b k with None -> b.default | u -> u) (k, t) in
      let fresh = List.filter (fun (k, _) -> lookup a k = None) b.entries in
      { entries = List.map left a.entries @ List.map (also a.default) fresh;
        default =
          (match a.default, b.default with
           | Some t, Some u -> Some (joined false Wild t u)
           | None, d | d, None -> d);
        universe = false }
  in
  let inter a b =
    let shared (k, t) = Option.map (fun u -> (k, joined true k t u)) (lookup b k) in
    { empty_map with entries = List.filter_map shared a.entries }
  in
  match ms with
  | [] -> Kind "Map"
  | m :: ms -> (
    let diff a b =
      let stays (k, _) =
        match k, lookup b k with
        | _, None -> true
        | (Any | Union _), _ -> raise Unknown
        | _, Some u -> (
          match force st u with
          | Bool (Some b) -> not b
          | Bool None | Any | Union _ -> raise Unknown
          | _ -> false)
      in
      { empty_map with entries = List.filter stays a.entries }
    in
    let op = match o with "union" -> union | "inter" -> inter | _ -> diff in
    match List.fold_left op m ms with
    | m -> Map m
    | exception Unknown -> unsure st; Kind "Map")

(* x(op, a, b) = op(x, a, b), as in Eval *)
and seed_from st x op args =
  match op with
  | Op o -> apply_operator st o (x :: args)
  | _ -> apply st op (Tuple (x :: args))

(* ---- builtins ---- *)

and apply_builtin st name partial arg =
  match name, partial with
  | "duplicate", Some n -> run_builtin st name [ n; strict st arg ]
  | "split", Some n -> run_builtin st name [ strict st arg; n ]
  | "List", Some a -> is_list_of st a arg
  | "product", Some (Tuple ts) -> is_tuple_of st ts arg
  | _, None when name = Symbolic.objects -> fail st "%s are not a type" name
  | _, Some _ when name = Symbolic.objects ->
    each st (pure st arg) (fun v ->
        match attempt st (fun () -> as_type st "has" v) with
        | Some (Some _) -> Bool (Some true)
        | Some None -> Bool None
        | None -> Bool (Some false))
  | "functions", Some (Tuple [ a; b ]) -> is_function_of st a b arg
  | ("foldl" | "foldr"), None -> Builtin { name; arg = Some arg }
  | ("foldl" | "foldr"), Some op ->
    let pos = st.pos in
    let call a b = st.pos <- pos; apply st op (Tuple [ a; b ]) in
    each st (pure st arg) (function
      | Tuple [] -> fail st "a function made by `%s` needs at least one argument" name
      | Tuple (x :: rest) when name = "foldl" -> List.fold_left call x rest
      | Tuple xs ->
        let rec go = function [ x ] -> x | x :: rest -> let r = go rest in call x r | [] -> assert false in
        go xs
      | Any | Kind "tuple" -> unsure st; Any
      | v -> v)
  | "theorem", Some (Tuple (set :: statement :: _)) ->
    (match strict st (apply st set arg) with
     | Bool (Some false) -> fail st "this theorem is not about %s" (describe arg)
     | _ -> ());
    apply st statement arg
  | "on", Some (Tuple [ a; f ]) -> apply st f (restrict st a arg)
  | "inverse", Some (Tuple [ set; op; e ]) -> inverse st set op e (strict st arg)
  | "quotient", (Some (Tuple [ _; _; _ ]) as q) ->
    each st (pure st arg) (function
      | Builtin { name = "class"; arg = Some (Tuple [ p; _ ]) } ->
        Bool (!same_quotient st (Builtin { name; arg = q }) p)
      | Any | Kind "function" -> unsure st; Bool None
      | v when is_open v -> unsure st; Bool None
      | _ -> Bool (Some false))
  | "class", Some (Tuple [ Builtin { arg = Some (Tuple [ set; rel; _ ]); _ }; x ]) ->
    apply st (in_class set rel x) arg
  | "class", Some q -> Builtin { name; arg = Some (Tuple [ q; arg ]) }
  | "lift", Some (Tuple [ a; f ]) -> each st (representative st (shape st a) arg) (apply st f)
  | _ -> (
    let b =
      match Hashtbl.find_opt Eval.builtins name with
      | Some (Value.Builtin b) -> b
      | _ -> (
        match Hashtbl.find Eval.symbols name with
        | Value.Builtin b -> b
        | _ -> assert false)
    in
    let arg = if b.arity > 1 then pure st arg else arg in
    each st (if b.arity > 1 then arg else Tuple [ arg ]) (fun arg ->
        match name, arg with
        | ("duplicate" | "split"), Num _ -> Builtin { name; arg = Some arg }
        | _, Tuple (_ :: _ :: _ :: _ as args) when Ast.is_relation name -> chain st (Builtin { name; arg = None }) args
        (* As in Eval: - and / fold from the left, → from the right. *)
        | ("-" | "/"), Tuple (x :: (_ :: _ :: _ as args)) ->
          let pos = st.pos in
          List.fold_left (fun acc a -> st.pos <- pos; apply st (Builtin { name; arg = None }) (Tuple [ acc; a ])) x args
        | "≠", Tuple (_ :: _ :: _ :: _ as args) ->
          let pos = st.pos in
          let one (x, y) =
            st.pos <- pos;
            match strict st (apply st (Builtin { name; arg = None }) (Tuple [ x; y ])) with
            | Bool b -> b
            | _ -> unsure st; None
          in
          (* As in Eval: from the left, and the first pair that is equal decides *)
          let rec go sure = function
            | [] -> Bool (if sure then Some true else None)
            | p :: rest -> (
              match one p with
              | Some false -> Bool (Some false)
              | Some true -> go sure rest
              | None -> go false rest)
          in
          go true (Ast.ordered_pairs args)
        | "functions", Tuple (a :: (_ :: _ :: _ as rest)) ->
          let pos = st.pos in
          let tail = apply st (Builtin { name; arg = None }) (Tuple rest) in
          st.pos <- pos;
          apply st (Builtin { name; arg = None }) (Tuple [ a; tail ])
        | _ ->
          let args =
            match b.arity, arg with
            | 1, Tuple a -> a
            | n, arg -> unpack st (fun () -> "`" ^ name ^ "`") n arg
          in
          if b.strict then
            spread st (List.map (strict st) args) (run_builtin st name)
          else run_builtin st name args))

(* The members of the class of x. *)
and in_class set rel x =
  match Structure.in_class.node with
  | Fn (params, body) ->
    let env = { modul = no_module; vars = [ ("S", set); ("r", rel); ("x", x) ]; known = [] } in
    Fn { params; body; env; folds = [] }
  | _ -> assert false

and shape st t : v Structure.shape =
  match (match t with Deferred _ -> pure st t | t -> t) with
  | Builtin { name = "quotient"; arg = Some (Tuple [ set; rel; _ ]) } -> Quotient { set; rel }
  | Builtin { name = "product"; arg = Some (Tuple ts) } -> Parts (List.map (shape st) ts)
  | t -> Plain t

and representative st (shape : v Structure.shape) v =
  match shape with
  | Plain _ -> v
  | Quotient _ ->
    each st (pure st v) (function
      | Builtin { name = "class"; arg = Some (Tuple [ _; x ]) } -> x
      | _ -> unsure st; Any)
  | Parts ps ->
    each st (pure st v) (function
      | Tuple vs when List.compare_lengths ps vs = 0 -> Tuple (List.map2 (representative st) ps vs)
      | _ -> unsure st; Any)

(* s / r, as in Builtins. *)
and quotient st set rel =
  let set = as_type st "quotient" set in
  match set, rel with
  | _, (Any | Kind "function") -> unsure st; Kind "function"
  | _ when not (is_function rel) -> fail st "`quotient` expects a relation, got %s" (describe rel)
  | None, _ -> unsure st; Kind "function"
  | Some set, _ ->
    let _, proven = restricted st (Builtin { name = "Equivalence"; arg = None }) (Tuple [ set; rel ]) in
    Builtin { name = "quotient"; arg = Some (Tuple [ set; rel; Bool (Some proven) ]) }

and lift st a f =
  let known = as_type st "lift" a in
  (match f with
   | Any | Map _ | Kind "Map" -> ()
   | f when is_function f -> ()
   | f -> fail st "`lift` expects a function, got %s" (describe f));
  match known with
  | None | Some (Kind _) -> unsure st; Kind "function"
  | Some a ->
    let shape = shape st a in
    let rec unknown : v Structure.shape -> bool = function
      | Plain (Any | Kind _ | Union _) -> true
      | Parts ps -> List.exists unknown ps
      | _ -> false
    in
    if unknown shape then (unsure st; Kind "function")
    else begin
      if not (Structure.has_quotient shape) then
        fail st "%s, got %s" Structure.no_quotient (describe a);
      let types, law, rels = Structure.lift_law shape in
      let law =
        match law.node with
        | Fn (params, body) ->
          let env = { modul = no_module; vars = ("f", f) :: rels; known = [] } in
          Fn { params; body; env; folds = [] }
        | _ -> assert false
      in
      let domain = match types with [ t ] -> t | ts -> Builtin { name = "product"; arg = Some (Tuple ts) } in
      let duty = (Builtin { name = "lift"; arg = None }, Tuple [ a; f ]) in
      let pos = st.pos in
      if not (List.exists (fun (b, w) -> same (fst duty) b && same (snd duty) w) st.members) then begin
        let escape = st.may_escape in
        let w = { (predicates st) with laws = st.laws } in
        match aside st (fun () -> Subtype.by_proven w (lazy st.theorems) [] domain law (fun w -> Subtype.decide w domain law)) with
        | `Proven -> st.members <- duty :: List.filteri (fun i _ -> i < 30) st.members
        | `Not v -> fail_at st pos "%s" (hole (Structure.not_lifted shape v))
        | `Undecided ->
          if !Value.asking then (give_up st; raise Diverges);
          not_shown st pos ~escape ~known:true [ domain; law ] Structure.lift_not_proven
      end;
      st.pos <- pos;
      let f = Builtin { name = "lift"; arg = Some (Tuple [ a; f ]) } in
      Builtin { name = "on"; arg = Some (Tuple [ a; f ]) }
    end

(* The y with op(x, y) = e, in a group. *)
and inverse st set op e x =
  let covered = (predicates st).cover set <> None in
  (* Is all of it known, also inside classes? *)
  let rec is_exact = function
    | Builtin { name = "class"; arg = Some (Tuple [ _; x ]) } -> is_exact x
    | Tuple vs -> List.for_all is_exact vs
    | v -> exact st v <> None
  in
  each st x (fun x ->
      match exact st x, op, x with
      | v, _, _ when covered && is_exact x || v <> None -> (
        let env = { modul = no_module; vars = [ ("op", op); ("e", e); ("x", x) ]; known = [] } in
        let is =
          match Structure.inverts.node with
          | Fn (params, body) -> Fn { params; body; env; folds = [] }
          | _ -> assert false
        in
        let f = Builtin { name = "inverse"; arg = Some (Tuple [ set; op; e ]) } in
        let answer () =
          if covered then Subtype.inverse_class (predicates st) (set, op, e) f ~is x
          else Option.map describe_value (Subtype.inverse (predicates st) (set, op, e) f ~is (Option.get v))
        in
        match aside st answer with
        | Some y -> y
        | None -> unproven st "an inverse that is not found"; Any)
      | None, Op "+", Num n -> Num (Range.neg n)
      | None, Op "*", Num n when not (Range.mem Q.zero n) -> Num (Range.div (Is Q.one) n)
      | _ ->
        unsure st;
        match set with
        | Builtin { name = "quotient"; _ } -> Builtin { name = "class"; arg = Some (Tuple [ set; Any ]) }
        | _ -> Any)

(* The argument of on(a, f), as in Builtins, with what is known about it because
   it is in a. *)
and restrict st a v = fst (restricted st a v)

(* Also whether it is certain to be in a. *)
and restricted st a v =
  let pos = st.pos and why = ref "" and open_ = ref "" and escape = st.may_escape in
  let undecided () = unsure st; Bool None in
  let is_in () =
    match a with
    | Builtin { name; arg = None } when List.mem_assoc name Structure.all ->
      each st (pure st v) (fun v ->
          let args = unpack st (fun () -> "`" ^ name ^ "`") (Structure.arity name) v in
          named st name (List.map (strict st) args) (fun parts ->
              match structure ~laws:(fun () -> st.laws) ~proven:(lazy st.theorems) st name parts with
              | `Proven -> Bool (Some true)
              | `Broken text -> why := ": " ^ text; Bool (Some false)
              | `Open laws -> open_ := ": " ^ laws; undecided ()))
    | _ -> (
      match as_type st "on" a with
      | Some a -> Bool (boolean st "on" (strict st (apply st a v)))
      | None -> undecided ())
  in
  if List.exists (fun (b, w) -> same a b && same v w) st.members then (v, true)
  else
    let answer =
      match is_in () with
      | r -> r
      | exception Fail i when Value.is_undecided i.text -> undecided ()
    in
    st.pos <- pos;
    match answer with
    | Bool (Some true) ->
      (match a with
       | Builtin { arg = None; _ } ->
         st.members <- (a, v) :: List.filteri (fun i _ -> i < 30) st.members
       | _ -> ());
      (v, true)
    | Bool (Some false) ->
      fail st "%s is not in the domain %s%s" (describe v) (show `Done a) (hole !why)
    | _ -> (
      if !Value.asking then (give_up st; raise Diverges);
      let text = Structure.not_in_domain (describe v) (show `Done a) !open_ in
      (match a with
       | Builtin { name; arg = None } when List.mem_assoc name Structure.all ->
         not_shown st pos ~escape ~known:true (match v with Tuple vs -> vs | v -> [ v ]) text
       | _ ->
         unsure st;
         if not st.assumed then warn st (issue st pos text));
      match a with
      | Builtin { name; arg = None } when List.mem_assoc name Structure.all -> (v, false)
      | _ -> (
        (* In f it is. Its parts are looked at one by one. *)
        let e node = { Ast.pos; node } in
        let vs = match v with Tuple (_ :: _ as vs) -> vs | v -> [ v ] in
        let xs = List.mapi (fun i _ -> Subtype.part (i + 1)) vs in
        let env = { modul = no_module; vars = ("on", a) :: List.combine xs vs; known = [] } in
        let call = e (Ast.Call (e (Ast.Name "on"), List.map (fun x -> e (Ast.Name x)) xs)) in
        match narrow st env call (function Bool (Some b) -> b | Bool None | Any -> true | _ -> false) with
        | None -> (v, false)
        | Some env -> (pack (List.map (fun x -> List.assoc x env.vars) xs), false)))

(* A builtin on exact numbers: ask the real one. *)
and really st name args =
  let b =
    match Hashtbl.find_opt Eval.symbols name with
    | Some (Value.Builtin b) -> b
    | _ -> ( match Hashtbl.find Eval.builtins name with Value.Builtin b -> b | _ -> assert false)
  in
  st.ctx.pos <- st.pos;
  let rec back = function
    | Value.Num q -> Num (Is q)
    | Value.Bool b -> Bool (Some b)
    | Value.Tuple vs -> Tuple (List.map back vs)
    | _ -> Any
  in
  match b.run st.ctx (List.map (fun q -> Value.Num q) args) with
  | v -> back v
  | exception Ast.Error (pos, text) ->
    raise (Fail (issue st pos text))

and arithmetic st name args =
  (* The interpreter looks at the right side of - and / first. *)
  let turn = if name = "-" || name = "/" then List.rev else Fun.id in
  let ns = turn (List.map (number st name) (turn args)) in
  let exact = List.filter_map (function Range.Is q -> Some q | In _ -> None) ns in
  if List.compare_lengths exact ns = 0 then really st name exact
  else
    match name, ns with
    | "neg", [ a ] -> Num (Range.neg a)
    | "abs", [ a ] -> Num (Range.abs a)
    | "succ", [ a ] -> Num (Range.add a (Is Q.one))
    | "pred", [ a ] -> Num (Range.sub a (Is Q.one))
    | "-", [ a; b ] -> Num (Range.sub a b)
    | ("/" | "div" | "mod" | "divmod"), [ a; b ] -> (
      if Range.equal b (Is Q.zero) then fail st "division by zero";
      if Range.mem Q.zero b then unproven st "division by zero";
      match name with
      | "/" -> Num (Range.div a b)
      | "div" -> Num (Range.quotient a b)
      | "mod" -> Num (Range.modulo a b)
      | _ -> Tuple [ Num (Range.quotient a b); Num (Range.modulo a b) ])
    | _ -> assert false

and count st who v =
  match number st who v with
  | In _ -> unsure st; None
  | Is q ->
    if Z.equal (Q.den q) Z.one && Q.sign q >= 0 && Q.leq q (Q.of_int 0x3fffffff) then
      Some (Z.to_int (Q.num q))
    else fail st "`%s` expects a whole number of elements, got %s" who (Q.to_string q)

and boolean st who v =
  match v with
  | Bool b -> b
  | Any -> unsure st; None
  | Union _ -> (
    match each st v (fun v -> Bool (boolean st who v)) with Bool b -> b | _ -> None)
  | v -> fail st "`%s` expects Boolean, got %s" who (describe v)

and is_list_of st a v =
  let rec go n l =
    tick st;
    if n > walk st then go 0 (summary st "List" l)
    else
      match pure st l with
      | List ([], End) -> Some true
      | List ([], Later t) -> go n (Deferred t)
      | List ([], More m) -> (
        if not m.ends then st.may_escape <- true;
        match branches st [ (fun () -> Bool (Some true)); (fun () -> Bool (holds m.elt)) ] with
        | Bool b -> b
        | _ -> None)
      | List (h :: cells, tail) -> (
        match holds h with
        | Some false -> Some false
        | Some true -> go (n + 1) (rest cells tail)
        | None -> (
          match go (n + 1) (rest cells tail) with
          | Some false -> Some false
          | _ -> None
          | exception (Fail _ | Diverges) -> give_up st; None))
      | Any | Kind ("List" | "deferred") -> unsure st; None
      | Union _ as v -> (
        match each st v (fun v -> Bool (go n v)) with Bool b -> b | _ -> None)
      | _ -> Some false
  and holds h = boolean st "List" (strict st (apply st a h)) in
  Bool (go 0 v)

(* As in Builtins. *)
and is_function_of st a b v =
  each st (pure st v) (function
    | Any | Kind ("function" | "Map" | "deferred") -> unsure st; Bool None
    | f when is_function f || match f with Map _ -> true | _ -> false -> (
      let env = { modul = no_module; vars = [ ("f", f); ("b", b) ]; known = [] } in
      let ask (e : Ast.t) =
        match e.node with
        | Fn (params, body) -> Fn { params; body; env; folds = [] }
        | _ -> assert false
      in
      let gives = ask Structure.gives and defined = ask Structure.defined in
      match aside st (fun () -> Subtype.maps_into (predicates st) a ~gives ~defined) with
      | Some r -> Bool (Some r)
      | None -> unsure st; Bool None)
    | _ -> Bool (Some false))

and same_in st t =
  match (match t with Deferred _ -> pure st t | t -> t) with
  | Builtin { name = "functions"; arg = Some (Tuple [ a; b ]) } -> (
    let env = { modul = no_module; vars = [ ("a", a); ("same", same_in st b) ]; known = [] } in
    match Structure.pointwise.node with
    | Fn (params, body) -> Fn { params; body; env; folds = [] }
    | _ -> assert false)
  | _ -> Op "="

and is_tuple_of st ts v =
  let has t v = boolean st "product" (strict st (apply st t v)) in
  let rec all = function
    | [] -> Some true
    | (t, v) :: rest -> (
      match has t v with
      | Some false -> Some false
      | Some true -> all rest
      | None -> (
        match all rest with
        | Some false -> Some false
        | _ -> None
        | exception (Fail _ | Diverges) -> give_up st; None))
  in
  each st (pure st v) (function
    | Tuple vs when List.compare_lengths ts vs = 0 -> Bool (all (List.combine ts vs))
    | Any | Kind ("tuple" | "deferred") -> unsure st; Bool None
    | _ -> Bool (Some false))

and take st n l =
  let rec go acc n l =
    tick st;
    if n = 0 then (List (List.rev acc, End), l)
    else if List.length acc > walk st then
      match summary st "take" l with
      | List (_, More m) as l -> (List (List.rev acc, More { m with ends = true }), l)
      | _ -> assert false
    else
      match uncons st "take" l with
      | `Cell (c, rest) -> go (c :: acc) (n - 1) rest
      | `Nil -> (List (List.rev acc, End), nil)
      | `Maybe (e, l) -> (List (List.rev acc, More { elt = e; ends = true }), l)
  in
  go [] n l

and lmap st f l =
  match uncons st "lmap" l with
  | `Nil -> nil
  | `Cell (h, rest) ->
    let head = apply st f h in
    List ([ head ], Later (lmap_later st f rest))
  | `Maybe (e, l) ->
    let ends = match l with List (_, More m) -> m.ends | _ -> false in
    let some () =
      let elt = apply st f e in
      List ([ elt ], More { elt; ends })
    in
    branches st [ (fun () -> nil); some ]

and lmap_later st f l =
  step_later st "lmap" [ f; l ] (function [ f; l ] -> lmap st f l | _ -> assert false)

and filter_later st f l =
  step_later st "filter" [ f; l ] (function [ f; l ] -> filter st f l | _ -> assert false)

and filter st f l =
  let rec go n l =
    tick st;
    if n > walk st then go 0 (summary st "filter" l)
    else
      match uncons st "filter" l with
      | `Nil -> nil
      | `Cell (h, rest) -> (
        match boolean st "filter" (strict st (apply st f h)) with
        | Some true -> List ([ h ], Later (filter_later st f rest))
        | Some false -> go (n + 1) rest
        | None ->
          (* Which elements stay is not known, but f gets all of them. *)
          let cells, more = elements ~limit:100 st "filter" rest in
          let test v =
            let f () = ignore (boolean st "filter" (strict st (apply st f v))); nil in
            ignore (branches st [ (fun () -> nil); f ])
          in
          let others = cells @ Option.to_list more in
          List.iter test others;
          give_up st;
          some_list (join_all (h :: others)))
      | `Maybe (e, l) ->
        let ends = match l with List (_, More m) -> m.ends | _ -> false in
        let test () = ignore (boolean st "filter" (strict st (apply st f e))); nil in
        ignore (branches st [ (fun () -> nil); test ]);
        some_list ~ends e
  in
  go 0 l

(* [see] gets every element, or what is known about several of them. *)
and fold ?(see = ignore) st op acc xs =
  let rec go n acc l =
    tick st;
    if n > walk st then go 0 acc (summary st "fold" l)
    else
      match uncons st "fold" l with
      | `Nil -> acc
      | `Cell (h, rest) -> see h; go (n + 1) (apply st op (Tuple [ acc; h ])) rest
      | `Maybe (e, _) ->
        see e;
        let rec settle n acc =
          let next =
            branches st [ (fun () -> acc); (fun () -> apply st op (Tuple [ acc; e ])) ]
          in
          let next = widen 4 (join_all [ acc; next ]) in
          let next = if n > 6 then Any else next in
          if same next acc then acc else settle (n + 1) next
        in
        settle 0 (widen 4 acc)
  in
  go 0 acc xs

and tag_of st v =
  match v with
  | Deferred _ | Io _ | Seq _ | Kind "deferred" -> Some "deferred"
  | Map { entries = [ (Sym t, _) ]; default = None; _ } -> Some t
  | Any | Kind "Map" -> unsure st; None
  | v -> fail st "expected a tagged value such as ok(x), got %s" (describe v)

(* Maps compared as sets. *)
and subset st a b =
  let member t =
    match force st t with Bool b -> b | Any | Union _ -> None | _ -> Some true
  in
  let rec go = function
    | [] -> Some true
    | (k, t) :: rest -> (
      let here =
        match member t with
        | Some false -> Some true
        | m -> (
          let other =
            match find st b k with
            | [ `Hit u ] -> member u
            | [ `Miss ] -> Some false
            | _ -> None
          in
          match m, other with Some true, o -> o | _, Some true -> Some true | _ -> None)
      in
      match here with
      | Some false -> Some false
      | Some true -> go rest
      | None -> unsure st; None)
  in
  go a.entries

and not3 = Option.map not

and strict_subset st a b =
  match subset st a b with
  | Some true -> not3 (subset st b a)
  | r -> r

(* A comparable value that is known exactly. *)
and exact st v : Value.t option =
  let all vs =
    let vs = List.map (exact st) vs in
    if List.mem None vs then None else Some (List.filter_map Fun.id vs)
  in
  match v with
  | Num (Is q) -> Some (Num q)
  | Char (Some c) -> Some (Char c)
  | Bool (Some b) -> Some (Bool b)
  | Sym s -> Some (Sym s)
  | Tuple vs -> Option.map (fun vs -> Value.Tuple vs) (all vs)
  | List (cells, End) -> Option.map Value.of_list (all cells)
  | List (cells, Later { state = Done (List (more, tail)); _ }) ->
    exact st (List (cells @ more, tail))
  | Map { entries; default = None; _ } | Theory { entries; _ } ->
    let keys = all (List.map fst entries) in
    let done_ = function _, { state = Done v; _ } -> v | _ -> Any in
    let values = all (List.map done_ entries) in
    (match keys, values with
     | Some ks, Some vs ->
       let m = Value.make_map (List.map2 (fun k v -> (k, Value.ready v)) ks vs) in
       Some (match v with Theory _ -> Value.Theory m | _ -> Value.Map m)
     | _ -> None)
  | _ -> None

(* Try this without saying anything about it. *)
and attempt : 'a. state_ -> (unit -> 'a) -> 'a option = fun st f ->
  let pos = st.pos in
  st.quiet <- st.quiet + 1;
  let r = match f () with v -> Some v | exception (Fail _ | Diverges) -> None in
  st.quiet <- st.quiet - 1;
  st.pos <- pos;
  r

(* Types compared by Subtype, seen through descriptions. *)
and predicates st : v Subtype.world =
  let quietly f = attempt st (fun () -> Subtype.ask f) in
  let char = Builtin { name = "Char"; arg = None } in
  let opened = function
    | Deferred _ as v -> Option.value (quietly (fun () -> pure st v)) ~default:v
    | v -> v
  in
  (* As in Builtins. Values that are not known exactly may differ. *)
  let rec same n a b =
    match opened a, opened b with
    | Builtin { name = x; arg = None }, Builtin { name = y; arg = None } -> x = y
    | Builtin { name = "List"; arg = Some a }, Builtin { name = "List"; arg = Some b } ->
      n > 0 && same (n - 1) a b
    | ( Builtin { name = "product"; arg = Some (Tuple a) },
        Builtin { name = "product"; arg = Some (Tuple b) } )
    | ( Builtin { name = "functions"; arg = Some (Tuple a) },
        Builtin { name = "functions"; arg = Some (Tuple b) } )
    | Builtin { name = "on"; arg = Some (Tuple a) }, Builtin { name = "on"; arg = Some (Tuple b) }
    | ( Builtin { name = "inverse"; arg = Some (Tuple a) },
        Builtin { name = "inverse"; arg = Some (Tuple b) } )
    | Builtin { name = "class"; arg = Some (Tuple a) }, Builtin { name = "class"; arg = Some (Tuple b) }
    | Builtin { name = "lift"; arg = Some (Tuple a) }, Builtin { name = "lift"; arg = Some (Tuple b) } ->
      n > 0 && List.compare_lengths a b = 0 && List.for_all2 (same (n - 1)) a b
    | ( Builtin { name = "quotient"; arg = Some (Tuple [ s; r; _ ]) },
        Builtin { name = "quotient"; arg = Some (Tuple [ t; q; _ ]) } ) ->
      n > 0 && same (n - 1) s t && same (n - 1) r q
    | Builtin { name = "class"; arg = Some a }, Builtin { name = "class"; arg = Some b } ->
      n > 0 && same (n - 1) a b
    | Fn x, Fn y ->
      x == y
      || n > 0 && x.body == y.body && same_module x.env.modul y.env.modul
         && List.compare_lengths x.env.vars y.env.vars = 0
         && List.for_all2 (fun (k, v) (l, w) -> k = l && same (n - 1) v w) x.env.vars y.env.vars
    | Num (Is x), Num (Is y) -> Q.equal x y
    | Char (Some x), Char (Some y) -> x = y
    | Bool (Some x), Bool (Some y) -> x = y
    | List ([], End), List ([], End) -> true
    | Op x, Op y -> x = y
    | Map x, Map y -> (
      x == y
      ||
      (* As in Subtype.same_set. *)
      let default m = Option.map (fun t -> t.state) m.default in
      let entries m = exact st (Map { m with default = None }) in
      (match default x, default y with
       | None, None -> true
       | Some (Done (Bool (Some a))), Some (Done (Bool (Some b))) -> a = b
       | _ -> false)
      && match entries x, entries y with Some a, Some b -> Subtype.equal a b | _ -> false)
    | _ -> false
  in
  let inside env e = Option.map opened (quietly (fun () -> eval st env e)) in
  let members_of = function
    | Builtin { arg = Some (Tuple [ Builtin { arg = Some (Tuple [ s; r; _ ]); _ }; x ]); _ } -> (
      match in_class s r x with
      | Fn { params; body; env; _ } -> (params, body, inside env)
      | _ -> assert false)
    | _ -> assert false
  in
  let rec covered t : v Structure.covered =
    match opened t with
    | Builtin { name = "quotient"; arg = Some (Tuple [ set; _; _ ]) } as q ->
      Classes { of_ = Builtin { name = "class"; arg = Some q }; members = covered set }
    | Builtin { name = "product"; arg = Some (Tuple ts) } -> Tuples (List.map covered ts)
    | Fn { env = { modul; vars; _ }; _ } when modul == no_module && List.mem_assoc "k" vars -> (
      match List.assoc "k" vars with
      | Map m as at ->
        let places = List.map (fun (k, _) -> (k, ready (Bool (Some true)))) m.entries in
        Listed { places = Map { m with entries = places; default = Some (ready (Bool (Some false))) }; at }
      | _ -> Itself t)
    | Fn { params = [ "x" ]; body; env = { modul; vars; _ }; _ } when modul == no_module -> (
      match Subtype.asks body with
      | None -> Itself t
      | Some tests -> (
        let tests = List.map (fun (x, yes) -> (List.assoc_opt x vars, yes)) tests in
        if List.exists (fun (t, _) -> t = None) tests then Itself t
        else
          let tests = List.map (fun (t, yes) -> (Option.get t, yes)) tests in
          let is_quotient (t, yes) = yes && Structure.is_covered (covered t) in
          match List.partition is_quotient tests with
          | (all, _) :: more, others -> Some_of { all = covered all; tests = more @ others }
          | [], _ -> Itself t))
    | _ -> Itself t
  in
  let cover t =
    match covered t with
    | c when not (Structure.is_covered c) -> None
    | c ->
      let types, test, law, vars = Structure.cover c in
      let function_ (e : Ast.t) vars =
        match e.node with
        | Fn (params, body) -> Fn { params; body; env = { modul = no_module; vars; known = [] }; folds = [] }
        | _ -> assert false
      in
      let base = match types with [ t ] -> t | ts -> Builtin { name = "product"; arg = Some (Tuple ts) } in
      let base =
        match test with
        | None -> base
        | Some test ->
          let logic = [ ("and", Op "and"); ("or", Op "or"); ("not", Builtin { name = "not"; arg = None }) ] in
          Fn
            { params = [ "x" ]; body = Subtype.algebra "inter" Ast.no_pos 2; folds = [];
              env =
                { modul = no_module; known = [];
                  vars = (Subtype.part 1, base) :: (Subtype.part 2, function_ test vars) :: logic } }
      in
      let onto f = function_ law (("law", f) :: vars) in
      let member v =
        let id = Builtin { name = "id"; arg = None } in
        Option.value (quietly (fun () -> pure st (apply st (onto id) (describe_value v)))) ~default:Any
      in
      let rec text v =
        match v with
        | v when is_class v -> Value.class_text (show `Done v)
        | Tuple vs -> Value.Tuple (List.map text vs)
        | v -> Option.value (exact st v) ~default:Value.Wild
      in
      Some { Subtype.base; onto; member; written = (fun v -> text (member v)) }
  in
  let given p q =
    match Structure.given.node with
    | Fn (params, body) -> Fn { params; body; env = { modul = no_module; vars = [ ("p", p); ("q", q) ]; known = [] }; folds = [] }
    | _ -> assert false
  in
  { cover; given; assumed = []; pending = []; laws = []; steps = Subtype.no_steps;
    apart = apart st;
    same = same 4;
    name = (function
        | Op o -> Some o
        | Builtin { name; arg } when arg = None || name = Symbolic.objects -> Some name
        | _ -> None);
    constant = (function
        | Num (Is q) -> Some (`Num q)
        | Char (Some c) -> Some (`Char c)
        | Bool (Some b) -> Some (`Bool b)
        | Tuple vs -> Some (`Tuple vs)
        | Composite fs -> Some (`Chain fs)
        | Builtin { name = ("foldl" | "foldr") as name; arg = Some op } -> Some (`Fold (op, name = "foldr"))
        | Builtin { name = "on"; arg = Some (Tuple [ a; f ]) } -> Some (`On (a, f))
        | Builtin { name = "inverse"; arg = Some (Tuple [ s; op; e ]) } -> Some (`Inverse (s, op, e))
        | Builtin { name = "quotient"; arg = Some (Tuple [ s; r; Bool (Some proven) ]) } ->
          Some (`Quotient (s, r, proven))
        | Builtin { name = "class"; arg = Some (Tuple [ q; x ]) } -> Some (`Class (q, x))
        | Builtin { name = "theorem"; arg = Some (Tuple (set :: statement :: _)) } as thm ->
          Some (`Theorem (set, statement, match assumptions thm with [] -> None | thms -> Some (fun () -> st.used <- thms @ st.used)))
        | Builtin { name = "class"; arg = Some q } -> Some (`Class_of q)
        | Builtin { name = "lift"; arg = Some (Tuple [ a; f ]) } -> Some (`Lift (a, f))
        | List ([], End) -> Some `Empty
        | List (cells, End) -> Some (`Cells cells)
        | Map ({ entries = _ :: _ as entries; _ } as m)
          when List.for_all (function Sym _, _ -> true | _ -> false) entries && not (is_plain_set entries) ->
          let get t () = quietly (fun () -> force st t) in
          let entry = function Sym s, t -> (s, get t) | _ -> assert false in
          Some (`Record (List.map entry entries, Option.map get m.default))
        | _ -> None);
    derive = (fun f params body binds ->
        match f with
        | Fn { env; _ } -> Some (Fn { params; body; env = { env with vars = binds @ env.vars }; folds = [] })
        | _ -> None);
    product = (function [ t ] -> t | ts -> Builtin { name = "product"; arg = Some (Tuple ts) });
    code = (function
        | Fn { params; body; env; _ } -> Some (params, body, inside env)
        | c when is_class c -> Some (members_of c)
        | _ -> None);
    view = (function
        | Builtin { name = "String"; arg = None } -> Elem char
        | Builtin { name = "List"; arg = Some a } -> Elem (opened a)
        | Builtin { name = "product"; arg = Some (Tuple ts) } -> Product (List.map opened ts)
        | Builtin { name = "functions"; arg = Some (Tuple [ a; b ]) } -> Arrow (opened a, opened b)
        | Builtin { name = ("Number" | "Integer" | "Char" | "Tagged" | "Theory") as n; _ } -> Prim n
        | Fn { params = [ x ]; body; env; _ } -> Rule (x, body, inside env)
        | c when is_class c ->
          let ys, body, inside = members_of c in
          Rule (List.hd ys, body, inside)
        | Map { entries; default; _ } -> (
          let answer t =
            match quietly (fun () -> strict st (force st t)) with
            | Some (Bool (Some b)) -> b
            | _ -> raise Exit
          in
          let entry (k, t) =
            ignore (quietly (fun () -> settle st k));
            match exact st k with Some k -> (Value.of_key k, answer t) | None -> raise Exit
          in
          match (List.map entry entries, Option.map answer default) with
          | entries, Some d -> Table (entries, d)
          | entries, None when List.for_all snd entries -> Table (entries, false)
          | _ -> Other
          | exception Exit -> Other)
        | _ -> Other);
    cells = (function
        | List _ as l -> (
          match quietly (fun () -> elements ~limit:max_cells st "list" l) with
          | Some (cells, None) -> Some cells
          | _ -> None)
        | _ -> None);
    entries = (function
        | Map { entries; default; _ } ->
          let get t () = quietly (fun () -> force st t) in
          let entry (k, t) =
            ignore (quietly (fun () -> settle st k));
            match exact st k with Some k -> (Value.of_key k, get t) | None -> raise Exit
          in
          (match (List.map entry entries, Option.map get default) with r -> Some r | exception Exit -> None)
        | _ -> None);
    answer = (fun f v ->
        let run () =
          match strict st (apply st f (describe_value v)) with
          | Bool (Some b) -> `Bool b
          | Bool None | Any | Union _ | Kind _ -> `Unknown
          | _ -> `Other
          | exception Fail i -> Subtype.failure i.pos i.text
        in
        Subtype.about v (fun () -> Option.value (quietly run) ~default:`Unknown)) }

and compare_types st decide a b =
  match aside st (fun () -> decide (predicates st) a b) with
  | Some b -> Some b
  | None -> unsure st; None

and comparison st name a b =
  match a, b with
  | Num x, Num y -> Bool (if name = "<" then Range.less x y else Range.less y x)
  | Char x, Char y ->
    let x = code_range x and y = code_range y in
    Bool (if name = "<" then Range.less x y else Range.less y x)
  | (Num _ | Any), (Num _ | Any) | Char _, Any | Any, Char _ ->
    unsure st;
    Bool None
  | _ when (let possible = function Map _ -> true | v -> is_type v = Some true in
            is_type a = Some true && possible b || is_type b = Some true && possible a) -> (
    let a = as_type st name a in
    let b = as_type st name b in
    match if name = "<" then (a, b) else (b, a) with
    | Some a, Some b -> Bool (compare_types st Subtype.strict a b)
    | _ -> unsure st; Bool None)
  | Map x, Map y -> Bool (if name = "<" then strict_subset st x y else strict_subset st y x)
  | (Any | Kind "Map"), (Map _ | Kind "Map" | Any) | Map _, (Any | Kind "Map") ->
    unsure st; Bool None
  | Any, f when is_function f -> unsure st; Bool None
  | f, Any when is_function f -> unsure st; Bool None
  | _ -> no_operation st name a b

and no_operation : 'a. state_ -> string -> v -> v -> 'a = fun st name a b ->
  fail st "`%s` is not defined for %s and %s" name (describe a) (describe b)

and run_builtin st name args =
  match name, args with
  | "id", [ v ] -> v
  | ("neg" | "abs" | "succ" | "pred"), _ -> arithmetic st name args
  | "-", [ (Char _ | Any) as a; (Char _ | Any) as b ] when a <> Any || b <> Any ->
    let range = function
      | Char c -> code_range c
      | _ -> unsure st; Range.codes
    in
    Num (Range.sub (range a) (range b))
  | "-", ([ Char _; _ ] | [ _; Char _ ]) -> no_operation st name (List.hd args) (List.nth args 1)
  | ("quotient" | "/"), [ (Map _ | Kind "Map") as a; b ] -> quotient st a b
  | ("quotient" | "/"), [ a; b ] when is_function a -> quotient st a b
  | "quotient", [ a; b ] -> quotient st a b
  | "/", [ Any; b ] when is_function b -> unsure st; Kind "function"
  | "/", [ Any; Any ] -> join_all ~soft:true [ arithmetic st name args; Kind "function" ]
  | "class", [ q ] -> (
    match q with
    | Builtin { name = "quotient"; arg = Some (Tuple [ set; _; _ ]) } ->
      Builtin { name = "on"; arg = Some (Tuple [ set; Builtin { name; arg = Some q } ]) }
    | Any | Kind "function" -> unsure st; Kind "function"
    | q -> fail st "`class` expects a quotient, got %s" (describe q))
  | "lift", [ a; f ] -> lift st a f
  | ("-" | "/" | "div" | "mod"), _ -> arithmetic st name args
  | "divmod", _ -> arithmetic st name args
  | ("<" | ">"), [ a; b ] -> comparison st name a b
  | "≠", [ a; b ] -> Bool (not3 (equal st a b))
  | "not", [ v ] -> Bool (not3 (boolean st "not" v))
  | "fst", [ a; _ ] -> a
  | "snd", [ _; b ] -> b
  | "swap", [ a; b ] -> Tuple [ b; a ]
  | "duplicate", [ n; x ] -> (
    match count st "duplicate" n with
    | Some 1 -> x
    | Some n when n <= max_walk -> Tuple (List.init n (fun _ -> x))
    | _ -> unsure st; Any)
  | (("head" | "tail") as who), [ l ] -> (
    let pick h rest =
      if who = "head" then h
      else
        let v = strict st rest in
        (match v with List _ | Any | Union _ | Kind "List" -> () | v -> not_list st "tail" v);
        v
    in
    match uncons st who l with
    | `Nil -> fail st "`%s` of an empty list" who
    | `Cell (h, rest) -> pick h rest
    | `Maybe (h, rest) ->
      unproven st "`%s` of an empty list" who;
      pick h rest)
  | "show", [ v ] -> (
    match text_of st "show" v with
    | Some s -> of_string s
    | None ->
      List ([ Char None ], More { elt = Char None; ends = true }))
  | "code", [ v ] ->
    each st v (function
      | Char (Some c) -> Num (Is (Q.of_int c))
      | Char None -> Num Range.codes
      | Any -> unsure st; Num Range.codes
      | v -> fail st "`code` expects Char, got %s" (describe v))
  | "char", [ v ] ->
    each st v (function
      | Num (Is q) -> (
        match scalar_value (Value.Num q) with
        | Some c -> Char (Some c)
        | None -> fail st "%s" (no_char (Value.Num q)))
      | Num n when List.for_all (fun r -> Range.meet r n = None) Range.scalar_values ->
        fail st "no character has the code %s" (hole "Number")
      | Num n ->
        if not (Range.code n) then
          unproven st "%s" "a number that is the code of no character";
        Char None
      | Any -> unsure st; Char None
      | v -> fail st "`char` expects Number, got %s" (describe v))
  | "len", [ l ] -> (
    match elements st "len" l with
    | cells, None -> Num (Is (Q.of_int (List.length cells)))
    | cells, Some _ -> Num (Range.at_least (List.length cells)))
  | "take", [ n; l ] -> (
    check_list st "take" l;
    let n = count st "take" n in
    match n with
    | Some n -> fst (take st n l)
    | None -> some_list ~ends:true Any)
  | "split", [ l; n ] -> (
    check_list st "split" l;
    let n = count st "split" n in
    match n with
    | None -> Tuple [ some_list ~ends:true Any; some_list Any ]
    | Some n ->
      let a, b = take st n l in
      let b = strict st b in
      if b <> Any then check_list st "split" b;
      Tuple [ a; b ])
  | "lmap", [ f; l ] -> lmap st f l
  | "filter", [ f; l ] -> filter st f l
  | "fold", [ op; acc; xs ] -> fold st op acc xs
  | "sum", [ op; xs ] -> (
    match op with
    | Op o when o <> "=" -> fold st op (apply_operator st o []) xs
    | Any -> give_up st; Any
    | Fn c when has_identity c ->
      let e = claimed_identity st c and seen = ref [] in
      let pos = st.pos in
      let r = fold ~see:(fun v -> seen := v :: !seen) st op e xs in
      let after = st.pos in
      st.pos <- pos;
      let claims = List.filter (fun a -> a.neutral <> None) c.folds and args = List.rev !seen in
      in_claim st `Sum claims args;
      judge_later st `Sum claims (e :: args);
      st.pos <- after;
      r
    | _ -> fail st "`sum` needs a monoid, and %s is not one" (describe op))
  | "domain", [ v ] -> (
    match v with
    | Map ({ default = None; _ } as m) ->
      Map { m with entries = List.map (fun (k, _) -> (k, ready (Bool (Some true)))) m.entries }
    | Theory m -> Map { m with entries = List.map (fun (k, _) -> (k, ready (Bool (Some true)))) m.entries }
    | Any | Kind ("Map" | "Theory") -> unsure st; Kind "Map"
    | v -> fail st "`domain` expects a finite Map or a Theory, got %s" (describe v))
  | "has", [ s; x ] -> (
    each st (strict st s) @@ fun s ->
    match as_type st "has" s with
    | Some t -> Bool (boolean st "has" (strict st (apply st t x)))
    | None -> unsure st; Bool None)
  | "comp", [ a ] -> algebra st "comp" [ a ]
  | "diff", [ a; b ] -> (
    if is_type a = Some true || is_type b = Some true then algebra st "diff" [ a; b ]
    else
      let x = finite_map st "diff" a in
      let y = finite_map st "diff" b in
      match x, y with
      | Some x, Some y -> combine st "diff" [ x; y ]
      | _ -> unsure st; Any)
  | "sub", [ a; b ] ->
    if is_type a = Some true || is_type b = Some true then begin
      let a = as_type st "sub" a in
      let b = as_type st "sub" b in
      match a, b with
      | Some a, Some b -> Bool (compare_types st Subtype.sub a b)
      | _ -> unsure st; Bool None
    end
    else begin
      let y = finite_map st "sub" b in
      let x = finite_map st "sub" a in
      match x, y with
      | Some a, Some b -> Bool (subset st a b)
      | _ -> unsure st; Bool None
    end
  | "force", [ v ] -> each st v (force_effect st)
  | "fix", [ f ] ->
    let rec t = { label = ""; unheard = None; code = None; state = Pending (fun () -> apply st f self) }
    and self = Deferred t in
    force st t
  | "tag", [ v ] ->
    each st v (fun v -> match tag_of st v with Some t -> text_value t | None -> string_)
  | "match", [ m; r ] ->
    each st r (fun r ->
        match tag_of st r with
        | None -> give_up st; Any
        | Some t ->
          let h = apply st m (text_value t) in
          let x =
            match r with
            | Kind _ -> r
            | r -> apply st r (text_value t)
          in
          apply st h x)
  | "read", [ p ] -> text st "read" p; Io (Perform (ok string_))
  | "write", [ p; x ] ->
    text st "write" p;
    text st "write" x;
    Io (Perform (ok unit))
  | "log", [ v ] ->
    ignore (each st v (fun v -> log_elements st v; unit));
    ignore (text_of st "log" v);
    Io (Perform (ok unit))
  | "async", [ f; k ] -> Io (Bind (f, { fn = k; from = st.site }))
  | "theorem", [ set; law; statement; about; facts ] -> prove st set law statement about facts
  | "assumption", [ set; law; statement; about; _ ] -> assume st set law statement about
  | "assumptions", [ v ] ->
    each st (pure st v) (function
      | v when is_theorem v -> List (assumptions v, End)
      | Any | Kind _ -> unsure st; Any
      | v -> fail st "%s" (Structure.not_a_theorem (describe v)))
  | "Theorem", [ v ] -> has_kind st is_theorem v
  | _ when List.mem_assoc name Structure.all -> (
    named st name args @@ fun parts ->
    match structure st name parts with
    | `Proven -> Bool (Some true)
    | `Broken _ -> Bool (Some false)
    | `Open _ -> unsure st; Bool None)
  | "product", [ arg ] ->
    each st (pure st arg) (function
      | Any | Kind "tuple" -> unsure st; Kind "function"
      | arg ->
        spread st (match arg with Tuple ts -> ts | t -> [ t ]) (fun ts ->
            let part = function
              | Deferred _ as t -> Some t
              | t -> as_type st "product" t
            in
            let parts = List.map part ts in
            if List.exists Option.is_none parts then Kind "function"
            else
              match List.map Option.get parts with
              | [ t ] -> t
              | ts -> Builtin { name; arg = Some (Tuple ts) }))
  | "functions", [ a; b ] ->
    spread st [ a; b ] (fun ts ->
        let part = function
          | Deferred _ as t -> Some t
          | t -> as_type st "functions" t
        in
        match List.map part ts with
        | [ Some a; Some b ] -> Builtin { name; arg = Some (Tuple [ a; b ]) }
        | _ -> Kind "function")
  | "on", [ a; f ] -> (
    let known = as_type st "on" a in
    match f with
    | Any -> unsure st; Any
    | f when is_function f || (match f with Map _ | Kind ("Map" | "function") -> true | _ -> false) -> (
      match known with
      | Some _ -> Builtin { name; arg = Some (Tuple [ a; f ]) }
      | None -> Kind "function")
    | f -> fail st "`on` expects a function, got %s" (describe f))
  | "inverse", [ set; op; e ] -> (
    let group = Builtin { name = "Group"; arg = None } in
    let _, proven = restricted st group (Tuple [ set; op; e ]) in
    match as_type st "inverse" set with
    | Some set when proven ->
      Builtin { name = "on"; arg = Some (Tuple [ set; Builtin { name; arg = Some (Tuple [ set; op; e ]) } ]) }
    | Some set -> Builtin { name = "on"; arg = Some (Tuple [ set; Kind "function" ]) }
    | None -> Kind "function")
  | "size", [ s ] -> (
    let pos = st.pos in
    let set_of ks =
      as_type st "size" (Map { empty_map with entries = List.map (fun k -> (k, ready (Bool (Some true)))) ks })
    in
    let n =
      Option.bind (as_type st "size" s) (fun set ->
          aside st (fun () -> Subtype.size (predicates st) ~equal:(equal st) ~set_of set))
    in
    st.pos <- pos;
    match n with
    | Some n -> Num (Is (Q.of_int n))
    | None -> unproven st "%s" "a set that is not seen to be finite"; Num (Range.at_least 0))
  | "same", [ t ] -> each st t (same_in st)
  | "Number", [ v ] -> has_kind st (function Num _ -> true | _ -> false) v
  | "Integer", [ v ] ->
    each st (pure st v) (function
      | Any -> Bool None
      | Num n when Range.whole n -> Bool (Some true)
      | Num n when Range.(meet n (between ~whole:true None None)) <> None -> Bool None
      | _ -> Bool (Some false))
  | "Theory", [ v ] ->
    has_kind st (function Theory _ | Kind "Theory" -> true | _ -> false) v
  | "Tagged", [ v ] ->
    each st v (function
      | Deferred _ | Io _ | Seq _ | Kind "deferred" -> Bool (Some true)
      | Map { entries = [ (Sym _, _) ]; default = None; _ } -> Bool (Some true)
      | Any | Kind "Map" -> Bool None
      | v when is_open v -> Bool None
      | _ -> Bool (Some false))
  | "Char", [ v ] ->
    each st (pure st v) (function
      | Any -> Bool None
      | v -> Bool (is_char v))
  | "String", [ v ] -> is_list_of st (Builtin { name = "Char"; arg = None }) v
  | "List", [ (Map { default = None; _ } as a) ] ->
    Builtin { name; arg = Some (Option.value (as_type st "List" a) ~default:(Kind "function")) }
  | "List", [ a ] -> Builtin { name; arg = Some a }
  | ("ok" | "err" | "just" | "left" | "right"), [ v ] -> tagged name v
  | _ -> unsure st; Any

(* As in Builtins. *)
and is_elements st = function
  | "S", t -> (
    match Option.map (predicates st).view (as_type st "has" t) with
    | Some (Elem _) -> true
    | _ -> false)
  | "op", Op "cat" | "e", List ([], End) -> true
  | _ -> false

and learn st w t law = st.laws <- Subtype.with_theorem w (t, law, law) st.laws

(* As in Builtins, but the parts have their names already: see [named]. *)
and structure ?(each = fun _ _ -> ()) ?(laws = fun () -> []) ?(learn = fun _ _ _ -> ()) ?(theorems = []) ?(proven = lazy []) st name parts =
  let types =
    List.filter_map
      (fun (x, v) -> if Structure.is_set x then Some (x, as_type st name v) else None)
      parts
  in
  List.iter
    (function
      | _, (Map _ | Any | Kind "Map") -> ()
      | x, op when Structure.is_function_part x && not (is_function op) ->
        fail st "`%s` expects a function, got %s" name (describe op)
      | _ -> ())
    parts;
  let is_objects = function
    | Builtin { name; _ } -> name = Symbolic.objects
    | _ -> false
  in
  (* As in Builtins: only the laws may ask what is a type. *)
  let asks (x, v) = (x, if is_objects v then Builtin { name = Symbolic.objects; arg = Some unit } else v) in
  let types = List.map (fun (x, t) -> (x, Option.map (fun t -> snd (asks (x, t))) t)) types in
  let parts = List.map asks parts in
  let env =
    let known (x, t) = Option.map (fun t -> (x, t)) t in
    { modul = new_module ""; vars = (("same", Builtin { name = "same"; arg = None }) :: List.filter_map known types) @ parts;
      known = [] }
  in
  let rec decide (law : Structure.law) =
    if List.exists (fun (_, t) -> t = None) types then `Undecided
    else
      let sets = List.map (fun x -> List.assoc x env.vars) law.sets in
      let t =
        match sets with
        | [ t ] -> t
        | ts -> Builtin { name = "product"; arg = Some (Tuple ts) }
      in
      match law.test.node with
      | Fn (params, body) ->
        let test = Fn { params; body; env; folds = [] } in
        each t test;
        if List.exists is_objects sets then
          let w = predicates st in
          let try_types () =
            let fails v =
              attempt st (fun () -> Subtype.ask (fun () -> apply st test (describe_value v)))
              = Some (Bool (Some false))
            in
            Structure.try_types law ~fails
              ~inside:(fun e v ->
                Option.value (attempt st (fun () -> inside e v)) ~default:`Undecided)
          in
          if aside st (fun () -> Symbolic.proven w sets test) then begin
            Subtype.trying w (fun trial ->
                trial.about_types w (name ^ law.about) (List.map snd parts) t test (fun () -> try_types () <> `Undecided));
            `Proven
          end
          else try_types ()
        else if Structure.is_free law ~elements:(is_elements st) parts then begin
          let w = predicates st in
          Subtype.trying w (fun trial -> trial.law w t test);
          `Proven
        end
        else
          aside st (fun () ->
              let w = { (predicates st) with laws = laws () } in
              let answer = Subtype.by_proven w proven theorems t test (fun w -> Subtype.decide w t test) in
              if answer = `Proven then learn w t test;
              answer)
      | _ -> assert false
  and inside e v =
    aside st (fun () ->
        match apply st (eval st env e) (describe_value v) with
        | Tuple [ homs; test ] -> (
          match as_type st name homs with
          | Some homs -> Subtype.decide (predicates st) homs test
          | None -> `Undecided)
        | _ -> `Undecided)
  in
  Structure.check name ~inside decide

(* Take the arguments of a structure apart, and go on with each case. *)
and named st name args f =
  let case args =
    let split what n v = List.map (strict st) (unpack st (fun () -> what) n v) in
    let parts = Structure.named name ~split args in
    spread st (List.map snd parts) (fun vs -> f (List.map2 (fun (x, _) v -> (x, v)) parts vs))
  in
  spread st args case

(* Something had to be proven about these values, and is not. That is an error,
   but only a warning if something in it is not known before the program runs. *)
and not_shown st pos ~escape ~known fs text =
  let rec is_known = function
    | Fn _ | Op _ | Builtin _ | Composite _ | Deferred _ -> true
    | Tuple vs | List (vs, End) -> List.for_all is_known vs
    | Map m | Theory m ->
      List.for_all
        (function (k, { state = Done v; _ }) -> is_known k && is_known v | k, _ -> is_known k)
        (m.entries @ match m.default with Some t -> [ (unit, t) ] | None -> [])
    | v -> exact st v <> None
  in
  let certain = known && not st.assumed && aside st (fun () -> Subtype.all_known (predicates st) ~is_known fs) in
  st.may_escape <- escape;
  unsure st;
  if certain then fail_at st pos "%s" text
  else if not st.assumed then warn st (issue st pos text)

(* As in Builtins *)
and structure_by st ~theorems ~proven based name values =
  let assumed = List.concat_map as_laws based in
  let parts = ref [] in
  let answer =
    let each set law = parts := (set, law) :: !parts in
    if based = [] then
      structure ~each ~laws:(fun () -> st.laws) ~learn:(learn st) ~theorems ~proven st name values
    else begin
      let w = predicates st and theorems = theorems @ assumed in
      let laws = ref (List.fold_left (fun laws law -> Subtype.with_law w law laws) st.laws assumed) in
      let learn w set law = laws := Subtype.with_theorem ~steps:theorems w (set, law, law) !laws in
      structure ~each ~laws:(fun () -> !laws) ~learn ~theorems ~proven st name values
    end
  in
  (answer, List.rev !parts)

(* The structure that a claim is about: [f] gets its name and its parts, for
   each case. *)
and about_structure st about =
  match about with
  | Tuple [ f; parts ] -> (
    match pure st f with
    | Builtin { name; arg = None } when List.mem_assoc name Structure.all ->
      let args = unpack st (fun () -> "`" ^ name ^ "`") (Structure.arity name) (apply st parts unit) in
      let args = List.map (strict st) args in
      Some (name, fun f -> ignore (named st name args (fun values -> f values; unit)))
    | _ -> None)
  | _ -> None

(* Follow Builtins.prove. A gap in the proof is an error, but only a warning if
   something in it is not known before the program runs. *)
and prove st set law statement about facts =
  uses_apart st @@ fun () ->
  let pos = st.pos in
  let known = ref true in
  let set = as_type st "proof" set in
  let facts = match strict st facts with List (cells, End) -> cells | _ -> known := false; [] in
  let find_theorems () =
    let found =
      List.filter_map
        (fun v ->
          match strict st v with
          | v when is_theorem v -> Some v
          | Bool (Some true) -> None
          | Bool (Some false) -> fail_at st pos "%s" Structure.false_step
          | Bool None | Any | Union _ | Kind "function" -> known := false; None
          | v -> fail_at st pos "%s" (Structure.no_step (describe v)))
        facts
    in
    st.pos <- pos;
    List.partition (fun thm -> assumptions thm <> []) found
  in
  let world based =
    let w = predicates st in
    { w with laws = List.fold_left (fun laws law -> Subtype.with_law w law laws) st.laws (List.concat_map as_laws based) }
  in
  (* What the prover computes on the way may have no end. The proof does. *)
  let escape = st.may_escape in
  let gap fs what =
    not_shown st pos ~escape ~known:!known fs (Structure.not_proven what)
  in
  match set with
  | None -> ignore (find_theorems ()); Subtype.progress := None; known := false; gap [] ""; Kind "function"
  | Some set ->
    let used = ref [] and parts = ref [] and spare = ref [] in
    let left_out based kept = spare := List.filter (fun thm -> not (List.memq thm kept)) based @ !spare in
    let plain () =
      let based, others = find_theorems () in
      let ask law based =
        st.used <- [];
        let answer =
          for_a_proof st (fun () ->
              Subtype.by_theorems (world based) (List.filter_map says others @ List.concat_map as_laws based) set statement (fun w ->
                  Subtype.prove w set law))
        in
        used := st.used;
        match answer with
        | `Proven -> `Proven
        | `Not (Value.Tuple [], None) -> `False "the claim is false"
        | `Not (v, claim) -> `False (Subtype.false_law (hole (Structure.describe v)) claim)
        | `Undecided -> `Open
      in
      let kept, answer = Structure.least (ask law) based in
      let needed = !used in
      let progress = !Subtype.progress in
      let answer =
        match answer with
        | `False _ -> answer
        | _ when needed = [] -> answer
        | _ -> (match ask statement kept with `Proven -> spare := needed; `Proven | _ -> used := needed; answer)
      in
      Subtype.progress := progress;
      match answer with
      | `False why -> fail_at st pos "%s" why
      | `Open -> gap [ set; statement ] ""; (kept, false)
      | `Proven ->
        left_out based kept;
        (kept, true)
    in
    let is_differ =
      match about with
      | Tuple [ f; _ ] -> (
        match pure st f with
        | Builtin { name = "≠"; _ } -> Structure.is_value (fun v -> is_theorem (strict st v)) facts
        | _ -> false)
      | _ -> false
    in
    let kept, proven =
      match about with
      | Tuple [ _; values ] when is_differ -> (
        match List.map (strict st) (unpack st (fun () -> "`≠`") 2 (apply st values unit)) with
        | [ a; b ] when is_function a && is_function b -> (
          let x = match facts with [ x ] -> x | xs -> Tuple xs in
          let result f = strict st (apply st f x) in
          let r = result a in
          match equal st r (result b) with
          | Some false -> ([], true)
          | Some true ->
            fail_at st pos "%s" (Structure.no_difference ~at:(hole (describe x)) ~result:(hole (describe r)))
          | None -> known := false; gap [] ""; ([], false))
        | args when List.exists (function Any | Union _ -> true | _ -> false) args ->
          known := false; gap [] ""; ([], false)
        | _ -> plain ())
      | _ -> (
        match about_structure st about with
        | None -> plain ()
        | Some (name, each_case) ->
          let based, others = find_theorems () in
          let proven = ref true and all_kept = ref [] and cases = ref 0 in
          each_case (fun values ->
              incr cases;
              let ask based =
                let answer, laws =
                  structure_by st ~theorems:(List.filter_map says others) ~proven:(lazy []) based name values
                in
                parts := laws;
                answer
              in
              let kept, answer = Structure.least ask based in
              all_kept := !all_kept @ List.filter (fun thm -> not (List.memq thm !all_kept)) kept;
              match answer with
              | `Proven -> ()
              | `Broken why -> fail_at st pos "the claim %s is false: %s" name (hole why)
              | `Open laws -> proven := false; gap (List.map snd values) laws);
          (* What holds in one case may not be about the real values. *)
          if !cases > 1 then parts := [];
          if !proven then left_out based !all_kept;
          (!all_kept, !proven))
    in
    let rests_on = distinct_values (List.concat_map assumptions kept @ List.rev !used) in
    st.pos <- pos;
    if proven then begin
      let steps = List.filter_map (fun v -> says (strict st v)) facts @ List.concat_map as_laws kept in
      let w = world kept in
      let laws = aside st (fun () -> Subtype.with_theorem ~steps w (set, law, statement) st.laws) in
      if rests_on = [] then begin
        st.laws <- laws;
        if not (List.exists (fun (a, thm) -> same a set && same thm statement) st.theorems) then
          st.theorems <- (set, statement) :: st.theorems
      end;
      (* A theorem should not look as if it needs more than it does. *)
      let spare = distinct_values (List.concat_map assumptions !spare) in
      let spare = List.filter (fun thm -> not (List.memq thm rests_on)) spare in
      if spare <> [] then warn st (issue st pos ("this proof does not need " ^ assumed_in st spare))
    end;
    st.pos <- pos;
    (* What is to say about these functions is said by now. The claims in them
       hold for what is assumed, and not for any value, as `unreached` asks. *)
    List.iter (function Fn c -> Hashtbl.replace st.generic c.body.pos () | _ -> ()) [ law; statement ];
    theorem ~rests_on ~parts:!parts set statement

(* Follow Builtins.assume. Each assumption gives a warning. *)
and assume st set law statement about =
  uses_apart st @@ fun () ->
  let pos = st.pos in
  let say text = warn st (issue st pos text) in
  match as_type st "assumption" set with
  | None -> say Structure.assumed; Kind "function"
  | Some set ->
    let wrong why = fail_at st pos "%s" (Structure.false_assumption why) in
    let proven = ref true and parts = ref [] and cases = ref 0 in
    let may_escape = st.may_escape in
    (match about_structure st about with
     | Some (name, each_case) ->
       each_case (fun values ->
           incr cases;
           let answer, laws = structure_by st ~theorems:[] ~proven:(lazy st.theorems) [] name values in
           parts := laws;
           match answer with
           | `Broken why -> wrong (hole why)
           | `Proven -> ()
           | `Open _ -> proven := false);
       if !cases > 1 then parts := []
     | None -> (
       let w = { (predicates st) with laws = st.laws } in
       match aside st (fun () -> Subtype.prove w set law) with
       | `Not (Value.Tuple [], None) -> wrong ""
       | `Not (v, claim) -> wrong (Subtype.false_law (hole (Structure.describe v)) claim)
       | `Proven -> ()
       | `Undecided -> proven := false));
    st.may_escape <- may_escape;
    st.pos <- pos;
    if !proven then prove st set law statement about (List ([], End))
    else begin
      say Structure.assumed;
      let w = predicates st in
      aside st (fun () -> List.iter (Subtype.assuming w) ((set, statement) :: !parts));
      st.pos <- pos;
      List.iter (function Fn c -> Hashtbl.replace st.generic c.body.pos () | _ -> ()) [ law; statement ];
      theorem ~assumed:true ~parts:!parts set statement
    end

and has_kind st test v =
  each st (pure st v) (function Any -> Bool None | v -> Bool (Some (test v)))

(* Everything that printing a value evaluates. *)
and force_all st v =
  tick st;
  match v with
  | Tuple vs | Composite vs -> List.iter (force_all st) vs
  | List (cells, tail) ->
    let rec go budget acc = function
      | List (c, t) -> (
        let acc = List.rev_append c acc in
        match t with
        | Later { state = Done v; _ } -> go budget acc v
        | Later t when budget > 0 -> go (budget - 1) acc (force st t)
        | _ -> acc)
      | Deferred { state = Done v; _ } -> go budget acc v
      | Deferred t when budget > 0 -> go (budget - 1) acc (force st t)
      | _ -> acc
    in
    List.iter (force_all st)
      (List.rev (go Value.print_limit [] (List (cells, tail))))
  | Map { universe = true; _ } -> ()
  | Map m | Theory m ->
    List.iter (fun (_, t) -> force_all st (force st t)) m.entries;
    Option.iter (fun t -> force_all st (force st t)) m.default
  | Any | Kind _ | Union _ -> unsure st
  | _ -> ()

let () = apply_hook := apply

let () =
  same_type := (fun st a b ->
      match a, b with
      | _ when is_theorem a && is_theorem b ->
        let same a b =
          match says a, says b with
          | Some s, Some t -> aside st (fun () -> Subtype.same_theorem (predicates st) s t)
          | _ -> false
        in
        let is_in vs v = List.exists (same v) vs in
        let xs = assumptions a and ys = assumptions b in
        `Answer (same a b && List.for_all (is_in ys) xs && List.for_all (is_in xs) ys)
      | _ when is_theorem a || is_theorem b -> `Answer false
      | _ -> aside st (fun () -> Subtype.same_type (predicates st) a b));
  (* As in Builtins. *)
  same_quotient := fun st a b ->
    if (predicates st).same a b then Some true
    else
      match a, b with
      | ( Builtin { name = "quotient"; arg = Some (Tuple [ s; r; _ ]) },
          Builtin { name = "quotient"; arg = Some (Tuple [ t; q; _ ]) } ) -> (
        let undecided () = unsure st; None in
        match !same_type st s t with
        | `Answer false -> Some false
        | `Not_types | `Undecided -> undecided ()
        | `Answer true -> (
          match Structure.same_relation.node with
          | Fn (params, body) -> (
            let env = { modul = no_module; vars = [ ("r", r); ("s", q) ]; known = [] } in
            let law = Fn { params; body; env; folds = [] } in
            let pairs = Builtin { name = "product"; arg = Some (Tuple [ s; s ]) } in
            match aside st (fun () -> Subtype.decide (predicates st) pairs law) with
            | `Proven -> Some true
            | `Not _ -> Some false
            | `Undecided -> undecided ())
          | _ -> assert false))
      | _ -> unsure st; None

(* ---- modules ---- *)

type todo = { claims : (Ast.pos * Ast.t * Ast.t * string) list; exprs : Ast.t list; parts : thunk list }

let mark m x =
  match (Hashtbl.find m.binds x).state with
  | Done (Fn c) -> c.folds <- List.filter (fun a -> a.operation = x) m.claims
  | _ -> ()

let is_bound env x = List.mem_assoc x env.vars || find_binding env.modul x <> None

let claim_of st env (at, { Structure.operation; on; type_; relation; identity }) =
  let suspended (e : Ast.t) = suspend_code st e.pos (fun () -> eval st env e) in
  { at; operation; on; type_ = suspended type_; relation; neutral = Option.map suspended identity; proven_for = None }

let bind_names st env ~site stmts =
  let m = env.modul in
  let operations, claims =
    Interp.read_claims ~known:(Hashtbl.mem m.binds) ~bound:(is_bound env) ~operations:m.operations
      stmts
  in
  m.operations <- operations;
  let claims = List.map (claim_of st env) claims in
  m.claims <- claims @ m.claims;
  let add acc (s : Ast.stmt) =
    match s with
    | Expr e -> { acc with exprs = e :: acc.exprs }
    | Claim (p, l, r) -> { acc with claims = (p, l, r, "") :: acc.claims }
    | Bind (p, x, r) when Hashtbl.mem m.binds x ->
      let l = { Ast.pos = p; node = Name x } in
      { acc with claims = (p, l, r, "`" ^ x ^ "` is bound twice: ") :: acc.claims }
    | Bind (_, x, r) ->
      let f = from_site st site @@ fun () ->
        let v = eval st env r in
        match v, List.filter (fun a -> a.operation = x) m.claims with
        | Fn c, (_ :: _ as claims) -> c.folds <- claims; v
        | _ -> v
      in
      Hashtbl.replace m.binds x { (suspend f) with label = x };
      m.names <- m.names @ [ x ];
      acc
    | Unpack (pos, xs, r) ->
      List.iter
        (fun x -> if Hashtbl.mem m.binds x then fail_at st pos "`%s` is bound already, and a name in a tuple can be bound only once" x)
        xs;
      let name = Ast.pattern xs in
      let value =
        from_site st site (fun () ->
            let v = eval st env r in
            each st (strict st v) (fun v ->
                st.pos <- pos;
                Tuple (unpack st (fun () -> name) (List.length xs) v)))
      in
      let parts = { (suspend value) with label = name } in
      let part i () =
        each st (force st parts) (function Tuple vs -> List.nth vs i | _ -> Any)
      in
      List.iteri
        (fun i x -> if x <> "_" then Hashtbl.replace m.binds x { (suspend (part i)) with label = x })
        xs;
      m.names <- m.names @ List.filter (( <> ) "_") xs;
      { acc with parts = parts :: acc.parts }
  in
  let todo = List.fold_left add { claims = []; exprs = []; parts = [] } stmts in
  List.iter (fun a -> mark m a.operation) claims;
  { claims = List.rev todo.claims; exprs = List.rev todo.exprs; parts = List.rev todo.parts }

let env_of modul = { modul; vars = []; known = [] }

let load_import st m pos path =
  st.pos <- pos;
  ignore (!static_import st m path)

let declare st m stmts =
  let todo = bind_names st (env_of m) ~site:Ast.no_pos stmts in
  Interp.resolving ~bound:(Hashtbl.mem m.binds) ~import:(load_import st m)
    (fun resolve -> List.iter (Interp.resolve_stmt resolve) stmts) ();
  todo

(* [assumed]: the claim is an assumption, which says by itself what it is. What
   it is about is known from here on, as for a claim that is proven. *)
let check_claim ?(assumed = false) st env pos name args =
  let arity = Structure.arity name in
  let arg = pack (eval_all st env args) in
  st.pos <- pos;
  let args = List.map (strict st) (unpack st (fun () -> "`" ^ name ^ "`") arity arg) in
  let mine f = List.iter (fun a -> if a.at = pos then f a) env.modul.claims in
  let cases = ref 0 in
  let escape = st.may_escape in
  let judge parts =
    incr cases;
    let mark () = mine (fun a -> a.proven_for <- as_type st name (List.assoc a.on parts)) in
    if assumed then mark ()
    else
    (match structure ~laws:(fun () -> st.laws) ~learn:(learn st) ~proven:(lazy st.theorems) st name parts with
     | `Broken why -> fail_at st pos "the claim %s is false: %s" name (hole why)
     | `Open laws ->
       not_shown st pos ~escape ~known:true (List.map snd parts) (Structure.open_claim name laws)
     | `Proven -> mark ());
    unit
  in
  ignore (named st name args judge);
  (* What is proven for each of several types may not be about the real one. *)
  if !cases > 1 then mine (fun a -> a.proven_for <- None)

(* A fold gives the same result in any order if the function is associative on
   a type that has all the arguments. *)
let check_folds st =
  let has t v =
    match strict st (apply st t v) with
    | Bool (Some true) -> true
    | _ | (exception (Fail _ | Diverges)) -> false
  in
  List.iter
    (fun (pos, site, how, claims, args) ->
      st.site <- site;
      let proven = List.filter_map (fun a -> a.proven_for) claims in
      st.quiet <- 1;
      let ok = List.exists (fun t -> List.for_all (has t) args) proven in
      st.quiet <- 0;
      if not ok then
        warn st
          (issue st pos
             (match how, proven with
              | `Call, [] when (List.hd claims : claim).relation ->
                Printf.sprintf "%d arguments are in a chain, but `%s` is not proven to be transitive"
                  (List.length args) (List.hd claims).operation
              | `Call, _ when (List.hd claims : claim).relation ->
                Printf.sprintf
                  "%d arguments are in a chain, but they are not proven to be in the type of the claim"
                  (List.length args)
              | `Call, [] ->
                Printf.sprintf "%d arguments are folded, but `%s` is not proven to be associative"
                  (List.length args) (List.hd claims).operation
              | `Call, _ ->
                Printf.sprintf
                  "%d arguments are folded, but they are not proven to be in the type of the claim"
                  (List.length args)
              | `Sum, [] ->
                Printf.sprintf "`sum` needs a monoid, but `%s` is not proven to be one"
                  (List.hd claims).operation
              | `Sum, _ ->
                "`sum` needs a monoid, but the elements are not proven to be in the type of the claim")))
    (List.rev st.folded)

(* As Interp.beside and Interp.line. *)
let beside st env todo f =
  let rec plain v =
    let all vs =
      let vs = List.map plain vs in
      if List.for_all Option.is_some vs then Some (List.map Option.get vs) else None
    in
    match v with
    | Num (Is q) -> Some (Value.Num q)
    | Char (Some c) -> Some (Value.Char c)
    | Bool (Some b) -> Some (Value.Bool b)
    | Tuple vs -> Option.map (fun vs -> Value.Tuple vs) (all vs)
    | List (vs, End) -> Option.map Value.of_list (all vs)
    | _ -> None
  in
  let value x = match lookup env x with Some { state = Done v; _ } -> plain v | _ -> None in
  let values = lazy (Interp.values_in ~value (Interp.claimed todo.claims todo.exprs)) in
  (* This search is a question on its own: its steps do not count, so what comes
     after is still checked, and it leaves no trace if it takes too long. *)
  let search find =
    let { steps; spare; pos; site; level; lowest; stack; active; edges; quiet; asking; may_fail; may_escape; _ } = st in
    st.spare <- 0;
    st.steps <- max_steps - max_search;
    Fun.protect
      (fun () -> try find () with Tired -> None)
      ~finally:(fun () ->
        st.steps <- steps;
        st.spare <- spare;
        st.pos <- pos;
        st.site <- site;
        st.level <- level;
        st.lowest <- lowest;
        st.stack <- stack;
        st.active <- active;
        st.edges <- edges;
        st.quiet <- quiet;
        st.asking <- asking;
        st.may_fail <- may_fail;
        st.may_escape <- may_escape)
  in
  Subtype.mentioning { values; search } f

let line st m todo e =
  let run () = eval st (env_of m) e in
  if Interp.proofs [ e ] = [] then run ()
  else beside st (env_of m) todo run

(* Claims of one claim(...) that are not decided, because they are about
   values that are not known, as the parameters of a function. If no value
   makes them all true, every run that gets here fails: a warning, since the
   function may never be called. Narrowing only drops values for which a claim
   cannot be true, so this is never said of claims that can be true together. *)
let together st env claims =
  (* Only claims about the variables: the others are as decided as they can be. *)
  let claims = List.filter (fun (_, e) -> List.exists (fun x -> List.mem_assoc x env.vars) (free e)) claims in
  (* A pure deferred value is forced, once, wherever these operations need it,
     so in claims made of them it stands for one value. Other code may look at
     it without forcing it, so then it stays. *)
  let rec built_in (f : Ast.t) =
    match f.node with
    | Op x | Name x ->
      List.mem x [ "="; "≠"; "<"; ">"; "+"; "-"; "*"; "/"; "mod"; "and"; "or"; "not" ] && not (is_bound env x)
    | Paren f | Infix (_, f) -> built_in f
    | _ -> false
  in
  let rec forcing (e : Ast.t) =
    match e.node with
    | Num _ | Chr _ | Str _ | Bool _ | Name _ -> true
    | Paren e -> forcing e
    | Tuple es | List es -> List.for_all forcing es
    | Call (f, es) -> built_in f && List.for_all forcing es
    | _ -> false
  in
  let forced = List.for_all (fun (_, e) -> forcing e) claims in
  let start =
    if not forced then env
    else
      let drop v =
        match List.filter (function Kind "deferred" -> false | _ -> true) (split_up v) with
        | [ v ] -> v
        | vs -> join_all ~soft:(is_soft v) vs
      in
      { env with vars = List.map (fun (x, v) -> match v with Any | Union _ -> (x, drop v) | _ -> (x, v)) env.vars }
  in
  let possible = function Bool (Some true) | Bool None | Any -> true | _ -> false in
  let can_be env e =
    st.quiet <- st.quiet + 1;
    let v = try Some (eval st env e) with Fail _ | Diverges -> None in
    st.quiet <- st.quiet - 1;
    match v with
    | Some (Union u) -> List.exists possible u.members
    | Some v -> possible v
    | None -> true
  in
  (* x = v for a value written out, such as a text: then x is v, which
     narrowing does not find for texts and lists. Not for a deferred x, which
     is v only once it is forced. *)
  let rec literal (e : Ast.t) =
    match e.node with
    | Num _ | Chr _ | Str _ | Bool _ -> true
    | Paren e -> literal e
    | Tuple es | List es -> List.for_all literal es
    | _ -> false
  in
  let rec bare (e : Ast.t) = match e.node with Paren e -> bare e | _ -> e in
  let known env (e : Ast.t) =
    let is (x : Ast.t) v =
      match (bare x).node with
      | Name x when forced && List.mem_assoc x env.vars && literal v -> (
        match eval st env v with
        | v -> Some { env with vars = (x, v) :: env.vars }
        | exception (Fail _ | Diverges) -> None)
      | _ -> None
    in
    match (bare e).node with
    | Call (f, [ a; b ]) when built_in f && (match (bare f).node with Op "=" | Name "=" -> true | _ -> false) -> (
      match is a b with Some env -> env | None -> Option.value (is b a) ~default:env)
    | _ -> env
  in
  (* What is known once these claims are true; None if they cannot be. *)
  let rec through env = function
    | [] -> Some env
    | (_, e) :: rest -> (
      match narrow st env e possible with
      | Some env when can_be env e -> through (known env e) rest
      | _ -> None)
  in
  let at (p : Ast.pos) = Printf.sprintf "%d:%d" p.line p.col in
  let say (pos, _) text = warn st (issue st pos (text ^ ", so this fails whenever it runs")) in
  (* The first claim that cannot be true with those before it, and the one
     before it that it contradicts, if one alone does. *)
  let blame c before =
    if through start [ c ] = None then say c "this claim is never true"
    else
      match List.find_opt (fun b -> through start [ b; c ] = None) before with
      | Some (p, _) -> say c (Printf.sprintf "this claim and the one at %s cannot both be true" (at p))
      | None -> say c "these claims cannot all be true"
  in
  let rec go env before = function
    | [] -> (
      (* Once more, now that all of them are known. *)
      match List.find_opt (fun (_, e) -> not (can_be env e)) claims with
      | Some c -> blame c (List.filter (fun b -> b != c) claims)
      | None -> ())
    | c :: rest -> (
      match through env [ c ] with
      | Some env -> go env (c :: before) rest
      | None -> blame c (List.rev before))
  in
  if claims <> [] then go start [] claims

(* The claims of a claim(...) that is the body of this one, and so on: they
   are about the same values, and are checked together with these. Only
   claim(...) that binds no names, so that they mean the same here. *)
let rec nested_claims env (e : Ast.t) =
  match e.node with
  | Paren e -> nested_claims env e
  | Let { items; body } when List.for_all (function Ast.Claim _ -> true | _ -> false) items ->
    List.filter_map
      (function
        | Ast.Claim (pos, l, r) when Structure.claimed ~bound:(is_bound env) l r = None ->
          Some (pos, match r.node with Bool true -> l | _ -> { l with node = Call ({ l with node = Op "=" }, [ l; r ]) })
        | _ -> None)
      items
    @ nested_claims env body
  | _ -> []

let evaluate ?(nested = []) st env todo =
  let m = env.modul in
  List.iter (fun t -> ignore (force st t)) todo.parts;
  List.iter (fun n -> ignore (force st (Hashtbl.find m.binds n))) m.names;
  beside st env todo @@ fun () ->
  let open_claims = ref [] in
  List.iter
    (fun (pos, (l : Ast.t), (r : Ast.t), what) ->
      match Structure.claimed ~bound:(is_bound env) l r with
      | Some (name, args) -> check_claim st env l.pos name args
      | None -> (
        let assumed = Structure.assumed_claim ~bound:(is_bound env) l r and at = l.pos in
        let lv = strict st (eval st env l) in
        let rv = strict st (eval st env r) in
        st.pos <- pos;
        let same =
          try equal st lv rv
          with Fail i when what <> "" ->
            raise (Fail { i with text = what ^ i.text; stem = what ^ i.stem })
        in
        match same with
        | Some true -> Option.iter (fun (name, args) -> check_claim ~assumed:true st env at name args) assumed
        | None ->
          unsure st;
          if what = "" then begin
            let e = match r.node with Bool true -> l | _ -> { l with node = Call ({ l with node = Op "=" }, [ l; r ]) } in
            open_claims := (pos, e) :: !open_claims
          end
        | Some false ->
          force_all st rv;
          force_all st lv;
          fail_at st pos "%sunification of %s and %s fails" what (show `All lv)
            (show `All rv)))
    todo.claims;
  together st env (List.rev !open_claims @ nested)

let open_let st outer (b : Ast.block) =
  let names = Ast.names_of_let b.items in
  let m = new_module ~inside:(b, outer) outer.modul.dir in
  let mark claims x () =
    each st (strict st (eval st outer { Ast.pos = st.pos; node = Name x })) (function
      | Fn c ->
        let old = List.filter (fun a -> not (List.exists (fun b -> a.at = b.at) claims)) c.folds in
        Fn { c with folds = claims @ old }
      | v -> v)
  in
  let claims, ops = Interp.marked ~bound:(is_bound outer) ~claim:(claim_of st outer) ~mark b.items in
  m.claims <- claims;
  let hidden (e, _) = List.exists (fun x -> Ast.mentions x e) names in
  let env =
    { modul = m; vars = List.filter (fun (x, _) -> not (List.mem x names || List.mem_assoc x ops)) outer.vars;
      known = List.filter (fun k -> not (hidden k)) outer.known }
  in
  let todo = bind_names st env ~site:st.site b.items in
  List.iter
    (fun (x, op) ->
      Hashtbl.replace m.binds x { (suspend op) with label = x };
      m.names <- m.names @ [ x ])
    ops;
  (env, todo)

let () =
  enter_let := fun st outer b ->
    let env, todo = open_let st outer b in
    evaluate ~nested:(nested_claims env b.body) st env todo;
    env

(* Follow Interp.load. *)
let load st path =
  let id = Interp.normalize path in
  match Hashtbl.find_opt st.modules id with
  | Some (Some v) -> v
  | Some None -> fail st "%s" (Interp.circular path)
  | None -> (
    match Interp.read_file id with
    | Error msg -> fail st "cannot load module: %s" msg
    | Ok src -> (
      let m = new_module (Filename.dirname id) in
      Hashtbl.replace st.modules id None;
      let run () =
        let e = Parser.file (Interp.shown path) src in
        let load_files =
          Interp.resolving ~bound:(fun _ -> false) ~import:(load_import st m) (fun resolve -> resolve e)
        in
        let blocks, value = Interp.around e in
        let enter (env, todo) b =
          let env, checks = open_let st env b in
          (env, (env, checks) :: todo)
        in
        let env, todo = List.fold_left enter (env_of m, []) blocks in
        let finish () =
          let v = eval st env value in
          Hashtbl.replace st.modules id (Some v);
          v
        in
        if Interp.is_early value then ignore (finish ());
        load_files ();
        List.iter (fun (env, checks) -> evaluate st env checks) (List.rev todo);
        match Hashtbl.find st.modules id with Some v -> v | None -> finish ()
      in
      match from_site st Ast.no_pos run () with
      | v -> v
      | exception e -> Hashtbl.remove st.modules id; raise e))

let () = static_import := fun st m name -> load st (Interp.module_path m.dir name)

(* ---- entry points ---- *)

type verdict = Rejected of issue | Warned of issue list | Passed

let message (i : issue) = Ast.blame_message i.pos i.inside i.text

let nothing : Value.runtime =
  { read = (fun _ -> Error ""); write = (fun _ _ -> Error ""); log = (fun _ -> Error "") }

let create ~effects_may_err =
  { ctx = Interp.create nothing; modules = Hashtbl.create 8; pos = Ast.no_pos;
    own = ""; site = Ast.no_pos;
    steps = 0; spare = max_spare; for_proofs = max_for_proofs; level = 0; lowest = max_int; stack = []; active = []; edges = []; finished = [];
    finished_size = 0; may_fail = false; may_escape = false; quiet = 0; asking = false; assumed = false;
    warnings = []; folded = []; fns = []; thunks = []; laws = []; theorems = []; used = []; members = []; inlined = Hashtbl.create 16; opened = 0; generic = Hashtbl.create 64; suspended = Hashtbl.create 64;
    effects_may_err }

(* Start on new work with a clean slate, whatever interrupted the last. *)
let reset st =
  st.site <- Ast.no_pos;
  st.steps <- 0;
  st.spare <- max_spare;
  st.for_proofs <- max_for_proofs;
  st.level <- 0;
  st.lowest <- max_int;
  st.stack <- [];
  st.active <- [];
  st.edges <- [];
  st.quiet <- 0;
  st.asking <- false;
  st.assumed <- false

(* Code that the run did not reach: map values and deferred values that are
   never needed, and functions, once more, for an argument nothing is known
   about. *)
let unreached st =
  let try_ f =
    match f () with
    | _ -> ()
    | exception Fail i -> warn st i
    | exception Diverges -> ()
  in
  let rec go () =
    let thunks = List.rev st.thunks and fns = List.rev st.fns in
    st.thunks <- [];
    st.fns <- [];
    if thunks <> [] || fns <> [] then begin
      List.iter
        (fun t -> match t.state with Pending _ -> try_ (fun () -> force st t) | _ -> ())
        thunks;
      List.iter
        (fun c ->
          if not (Hashtbl.mem st.generic c.body.pos) then begin
            Hashtbl.replace st.generic c.body.pos ();
            try_ (fun () -> enter_fn st c (List.map (fun _ -> Any) c.params))
          end)
        fns;
      go ()
    end
  in
  go ()

let check st f =
  reset st;
  st.warnings <- [];
  st.folded <- [];
  st.may_fail <- false;
  st.may_escape <- false;
  st.fns <- [];
  st.thunks <- [];
  match
    match f () with
    | () -> None
    | exception Diverges -> None
    | exception (Tired | Stack_overflow) ->
      let i = issue st st.pos too_long in
      reset st;
      warn st i;
      None
    | exception Fail i ->
      if st.may_escape then (reset st; warn st i; None) else Some i
    | exception Ast.Error (pos, text) ->
      let i = { pos; inside = None; text; stem = text; exact = not st.may_fail } in
      if st.may_escape then (reset st; warn st i; None) else Some i
  with
  | Some i -> Rejected i
  | None -> (
    reset st;
    (match check_folds st with
     | () -> ()
     | exception (Tired | Stack_overflow) -> warn st (issue st st.pos too_long));
    reset st;
    st.assumed <- true;
    (match unreached st with
     | () -> ()
     | exception (Tired | Stack_overflow) -> reset st);
    match List.sort (fun (a : issue) (b : issue) -> compare a.pos b.pos) st.warnings with
    | [] -> Passed
    | ws -> Warned ws)

(* Run an effect that ends the program if it gives an err. *)
let run_program st v =
  let v = go st ~io:true 0 v [] in
  (* Every possible outcome is an err: report the one that is known. *)
  let is_err v = tag v = `Tag "err" in
  let v =
    match v with
    | Union { members = v :: _ as vs; _ } when List.for_all is_err vs -> v
    | v -> v
  in
  match tag v with
  | `None -> not_effect st v
  | `Tag "err" ->
    let msg = payload st v "err" in
    st.pos <- Ast.no_pos;
    let known = is_text st msg = Some true in
    let s = show `All msg in
    fail st "err: %s"
      (if known && String.length s >= 2 && s.[0] = '"' then hole (String.sub s 1 (String.length s - 2))
       else hole s)
  | _ -> ()

let not_followed_text = "this is proven, but the kernel cannot follow the proof yet"

(* Give everything that counts as proven to the kernel as well. What it does not
   follow is a warning. *)
let checked_again st f =
  let found = ref [] in
  let report pos why =
    (* That it may be false says no more than that the kernel does not follow. *)
    let why = if String.starts_with ~prefix:"it may be" why then "" else ": " ^ why in
    let i = issue st pos (not_followed_text ^ why) in
    if not (List.exists (fun (j : issue) -> j.pos = i.pos) !found) then found := i :: !found
  in
  let all more = Warned (List.stable_sort (fun (a : issue) (b : issue) -> compare a.pos b.pos) (more @ List.rev !found)) in
  match Proven.checked report f with
  | Passed when !found <> [] -> all []
  | Warned issues when !found <> [] -> all issues
  | v -> v

(* Follow Interp.takes. *)
let rec takes st v args =
  match v with
  | Fn c -> List.length c.params = 1
  | Builtin { name = "on"; arg = Some (Tuple [ a; _ ]) } ->
    takes st a args && strict st (apply st a args) <> Bool (Some false)
  | Builtin { name; arg = None } -> (
    match Hashtbl.find_opt Eval.builtins name with Some (Value.Builtin b) -> b.arity = 1 | _ -> true)
  | _ -> true

(* Follow Interp.run_file. Without [args] the file is only checked, and it may
   be a library, so a function is not called. *)
(* How many proofs the kernel does not follow, for `axm check --strict`, where
   each of them is an error *)
let not_followed = function
  | Warned is -> List.length (List.filter (fun (i : issue) -> String.starts_with ~prefix:not_followed_text i.text) is)
  | Passed | Rejected _ -> 0

let file ?args ?(kernel = false) path =
  let st = create ~effects_may_err:false in
  st.own <- Interp.shown path;
  (if kernel then checked_again st else fun f -> f ()) @@ fun () ->
  check st (fun () ->
      let v = load st path in
      st.pos <- Ast.no_pos;
      let given args = List (List.map of_string args, End) in
      let v =
        match v, args with
        | v, Some args when is_function v && not (is_class v || is_theorem v) ->
          let fits = takes st v (given args) in
          st.pos <- Ast.no_pos;
          if fits then apply st v (given args) else fail st "%s" Interp.not_a_program
        | v, _ -> v
      in
      let is_effect v = match tag v with `Tag ("ok" | "err" | "deferred") -> true | _ -> false in
      let finish = function
        | Any | Kind _ -> give_up st
        | v when is_effect v -> run_program st v
        | v -> force_all st v
      in
      match pure st v with
      | Union { members; _ } as v ->
        if List.for_all is_effect members then run_program st v
        else ignore (each st v (fun v -> finish v; unit))
      | v -> finish v)

(* Follow Interp.eval_source: a REPL session, one input at a time. *)
type session = { st : state_; m : modul }

let session () =
  { st = { (create ~effects_may_err:true) with own = Interp.repl };
    m = new_module (Sys.getcwd ()) }

(* Drop what an input that did not make it has added. *)
let save { m; _ } = (m.names, m.operations, m.claims)

let restore { m; _ } (names, operations, claims) =
  List.iter (fun n -> if not (List.mem n names) then Hashtbl.remove m.binds n) m.names;
  m.names <- names;
  m.operations <- operations;
  m.claims <- claims;
  List.iter (mark m) operations

let source ({ st; m } as s) src =
  let before = save s in
  let v =
    check st (fun () ->
        let todo = declare st m (Parser.session Interp.repl src) in
        evaluate st (env_of m) todo;
        List.iter
          (fun e ->
            match line st m todo e with
            | (Io _ | Seq _) as v -> (
              let v = go st ~io:true 0 v [] in
              match tag v with `None -> not_effect st v | _ -> force_all st v)
            | Union _ | Any -> give_up st
            | v -> force_all st v)
          todo.exprs)
  in
  (match v with Rejected _ -> restore s before | _ -> ());
  v

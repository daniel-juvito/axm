(* Is every value of one type also a value of another?

   A type is a total predicate, so in general this is undecidable. The answer
   is `true` when it follows from the definitions, `false` when there is a
   witness: a value of the first type that is not in the second. Otherwise
   there is no answer. A type whose definition is not known is taken to be
   total, as the spec asks: for one that fails instead of answering, `true` may
   be wrong. Where the definition is known, [asked] looks at it.

   If the first type is finite, its members are listed and asked one by one.

   The interpreter and the checker represent functions differently, so this
   file works on any representation that can describe itself as a [world]. *)

type 'f shape =
  | Prim of string  (* Number, Integer, Char, Tagged or Theory *)
  | Elem of 'f  (* List(a), and String = List(Char) *)
  | Product of 'f list  (* product(a, b, ...): tuples, not of one part *)
  | Arrow of 'f * 'f  (* functions(a, b) *)
  | Rule of string * Ast.t * (Ast.t -> 'f option)
      (* fn(x, body), and how to evaluate a part of body without x *)
  | Table of (Value.t * bool) list * bool
      (* map((1, true), ..., (_, false)): the answers, and the one for the rest *)
  | Other

(* `Empty is [], `Cells is a finite list with nothing left to evaluate, and `Chain applies the functions in order.
   `Record is a map with texts as keys, such as just(x). `On (a, f) is f for
   the members of a, and `Inverse gives the inverse in a group. `Quotient (s, r,
   proven) is s / r, `Class_of q gives the class in q, `Class (q, x) is one, and
   `Theorem (a, p, assumed) says p about every a. If it rests on assumptions,
   [assumed] has a function to call if a step thm(x) needs it. `Lift (a, f) is f on the members of the classes in a. *)
type 'f constant =
  [ `Num of Q.t | `Char of int | `Bool of bool | `Empty | `Cells of 'f list | `Tuple of 'f list | `Chain of 'f list
  | `Fold of 'f * bool  (* foldl(op), or foldr(op) if true *)
  | `Record of (string * (unit -> 'f option)) list * (unit -> 'f option) option
  | `On of 'f * 'f | `Inverse of 'f * 'f * 'f
  | `Quotient of 'f * 'f * bool | `Class_of of 'f | `Theorem of 'f * 'f * (unit -> unit) option | `Class of 'f * 'f | `Lift of 'f * 'f ]

(* A type with quotients in it, seen through what its classes are made of. Every
   member of [base] stands for a member of the type, and every member of the type
   has one that stands for it. *)
type 'f cover = {
  base : 'f;
  onto : 'f -> 'f;  (* a function on the type, as one on [base] *)
  member : Value.t -> 'f;  (* what a member of [base] stands for *)
  written : Value.t -> Value.t;  (* the same, to write it in a message *)
}

(* The claims that a law has as steps of its own proof, from the first to the
   last. Each is proven alone, with those before it, and then used. *)
type steps = {
  shown : Ast.t list;  (* what is claimed, for the steps that are proven *)
  next : Ast.t option;  (* the step to be proven now, instead of the law *)
}

type 'f world = {
  cover : 'f -> 'f cover option;  (* None if there is no quotient in this type *)
  view : 'f -> 'f shape;
  same : 'f -> 'f -> bool;
  name : 'f -> string option;  (* of a builtin function or an operator *)
  constant : 'f -> 'f constant option;
  code : 'f -> (string list * Ast.t * (Ast.t -> 'f option)) option;
      (* fn((x, ...), body), and how to evaluate what does not mention x, ... *)
  derive : 'f -> string list -> Ast.t -> (string * 'f) list -> 'f option;
      (* the function of these names with this body, in the same place as a function
         with code, where more names have a value *)
  product : 'f list -> 'f;  (* the type of the tuples of these types *)
  entries : 'f -> ((Value.t * (unit -> 'f option)) list * (unit -> 'f option) option) option;
      (* of a map: its keys, which can be compared, and what it gives for them and for all
         others, or None where it has no value *)
  cells : 'f -> 'f list option;  (* all elements of a list, also if they are not computed yet *)
  answer : 'f -> Value.t -> [ `Bool of bool | `Other | `Fails | `Unknown ];
      (* what calling it with this value gives; Unknown is for the checker *)
  assumed : ('f * 'f) list;  (* see [proves] *)
  pending : ('f * 'f) list;
  laws : ('f * 'f * 'f list) list;
      (* proven before this question: types, what holds for all their values, and
         the recursive functions in it, see with_law *)
  steps : steps;
  given : 'f -> 'f -> 'f;  (* fn(x, if(p(x), q(x), true)) *)
  apart : (Ast.pos -> unit) -> unit;
      (* for [trying]: run this without a trace and with limits of its own. It gets the place in the program *)
}

let no_steps = { shown = []; next = None }

(* A question can ask others, which have their own limits. This is the limit for
   all of them together. *)
let total = ref 0
let max_total = 100_000
let nested = ref false

let altogether f =
  let inner = !nested in
  if not inner then total := 0;
  nested := true;
  Fun.protect f ~finally:(fun () -> nested := inner)

let holds w f v =
  incr total;
  if !total > max_total then None
  else match w.answer f v with `Bool b -> Some b | _ -> None

(* Can `=` compare this with any value? Functions and effects cannot be
   compared. What is inside a map must have been evaluated. *)
let rec comparable = function
  | Value.Num _ | Char _ | Bool _ | Sym _ | Nil -> true
  | Tuple vs -> List.for_all comparable vs
  | Cons { head; rest; _ } -> comparable head && comparable rest
  | Map { entries; default = None; _ } | Theory { entries; _ } ->
    List.for_all
      (fun (k, (t : Value.thunk)) ->
        comparable k && match t.state with Done v -> comparable v | _ -> false)
      entries
  | _ -> false

(* The same comparable value. *)
let rec equal (a : Value.t) (b : Value.t) =
  match a, b with
  | Num x, Num y -> Q.equal x y
  | Char x, Char y -> x = y
  | Bool x, Bool y -> x = y
  | Sym x, Sym y -> x = y
  | Nil, Nil -> true
  | Cons x, Cons y -> equal x.head y.head && equal x.rest y.rest
  | Tuple x, Tuple y -> List.compare_lengths x y = 0 && List.for_all2 equal x y
  | Map x, Map y | Theory x, Theory y ->
    let value (t : Value.thunk) = match t.state with Done v -> v | _ -> assert false in
    List.compare_lengths x.entries y.entries = 0
    && List.for_all
         (fun (k, t) ->
           List.exists (fun (l, u) -> equal k l && equal (value t) (value u)) y.entries)
         x.entries
  | _ -> false

(* Two finite sets, also when they are read as types, with nothing left to
   evaluate. *)
let same_set (a : Value.map) (b : Value.map) =
  let default (m : Value.map) = Option.map (fun (t : Value.thunk) -> t.state) m.default in
  let entries (m : Value.map) = Value.Map { m with default = None } in
  (match default a, default b with
   | None, None -> true
   | Some (Done (Value.Bool x)), Some (Done (Value.Bool y)) -> x = y
   | _ -> false)
  && comparable (entries a) && comparable (entries b) && equal (entries a) (entries b)

(* As part of a question. *)
let ask f =
  let before = !Value.asking in
  Value.asking := true;
  Fun.protect f ~finally:(fun () -> Value.asking := before)

let failed_at = ref Ast.no_pos

(* Run f without disturbing the interpreter if it fails. [real]: the program
   itself would do the same here. *)
let attempt ?(real = false) (ctx : Value.ctx) f =
  let pos = ctx.pos and depth = ctx.depth and waiting = ctx.waiting in
  let stack = ctx.stack and site = ctx.site in
  (* A question gets the same answer however deep the program is. *)
  if not (real || !Value.asking) then ctx.waiting <- 0;
  let r =
    match if real then f () else ask f with
    | v -> Ok v
    | exception Ast.Error (at, text) -> failed_at := at; Error text
  in
  ctx.pos <- pos;
  ctx.site <- site;
  ctx.depth <- depth;
  ctx.waiting <- waiting;
  ctx.stack <- stack;
  r

let quietly ctx f = Result.to_option (attempt ctx f)

(* Is a function in play that stands for many others, see Value.is_open? *)
let opened = ref false

let rec mentions_open = function
  | Value.Tuple vs -> List.exists mentions_open vs
  | Map m | Theory m ->
    List.exists
      (fun (_, (t : Value.thunk)) -> match t.state with Done v -> mentions_open v | _ -> false)
      m.entries
  | v -> Value.is_open v

(* Ask something about v. *)
let about v f =
  let before = !opened in
  if mentions_open v then opened := true;
  Fun.protect f ~finally:(fun () -> opened := before)

(* An error is no answer, unless it says that nothing is known. What fails for
   an open function may not fail for a map with the same results. *)
let false_claim = "unification of "
let broken = ref None  (* the place of the last claim that was false *)

let failure (pos : Ast.pos) text =
  let n = String.length false_claim in
  if String.length text > n && String.sub text 0 n = false_claim then broken := Some pos;
  if !opened || Value.is_undecided text then `Unknown else `Fails

let rec strip (e : Ast.t) = match e.node with Paren e | Infix (_, e) | Defers (_, e) -> strip e | _ -> e

let mentions = Ast.mentions

(* ---- type algebra ---- *)

(* inter, union, comp and diff on types give an ordinary function, as if it
   were written out: inter(A, B) is fn(x, and(A(x), B(x))). The parts are the
   variables t1, t2, ... of its environment, next to `and`, `or` and `not`.
   The body is shared, so that equal types keep the same code. *)
let bodies : (string * int * Ast.pos, Ast.t) Hashtbl.t = Hashtbl.create 16
let part n = "t" ^ string_of_int n

let algebra op pos count =
  match Hashtbl.find_opt bodies (op, count, pos) with
  | Some body -> body
  | None ->
    let node node = { Ast.pos; node } in
    let call f args = node (Ast.Call (node (Name f), args)) in
    let test n = call (part n) [ node (Name "x") ] in
    let body =
      match op with
      | "comp" -> call "not" [ test 1 ]
      | "diff" -> call "and" [ test 1; call "not" [ test 2 ] ]
      | _ -> call (if op = "inter" then "and" else "or") (List.init count (fun i -> test (i + 1)))
    in
    Hashtbl.replace bodies (op, count, pos) body;
    body

(* What is asked in inter(A, B) and diff(A, B): the names of the parts, and
   whether the answer has to be true. *)
let asks (body : Ast.t) =
  let test (e : Ast.t) =
    match e.node with
    | Call ({ node = Name "not"; _ }, [ { node = Call ({ node = Name t; _ }, [ { node = Name "x"; _ } ]); _ } ]) -> (t, false)
    | Call ({ node = Name t; _ }, [ { node = Name "x"; _ } ]) -> (t, true)
    | _ -> raise Exit
  in
  match body.node with
  | Call ({ node = Name "and"; _ }, tests) -> (match List.map test tests with ts -> Some ts | exception Exit -> None)
  | _ -> None

(* ---- reading definitions ---- *)

(* What a rule fn(x, and(...)) asks of x, one part at a time. All parts hold
   when the rule is true. *)
type 'f part =
  | Type of 'f  (* T(x) *)
  | Not of 'f  (* T(x) is false *)
  | Self of bool * Range.t option
      (* x is in the range, or in none if the range is empty. The flag: only a
         number can pass. ≠(x, 0) lets everything else through. *)
  | Length of bool * Range.t option  (* the same for len(x) and lists *)
  | Either of 'f part list list  (* all parts of at least one of these *)
  | Needs of [ `Number | `List ]  (* the next part fails for other values *)
  | Never
  | Computed  (* it compares numbers made from x: any number has an answer *)
  | Opaque  (* anything else *)

(* The parts of a rule, or of its opposite if [yes] is false. *)
let parts ?(yes = true) w x body eval =
  let named e = if mentions x e then None else Option.bind (eval e) w.name in
  let constant e = if mentions x e then None else Option.bind (eval e) w.constant in
  (* x itself, its length, or mod(x, 1) *)
  let subject (e : Ast.t) =
    match (strip e).node with
    | Name y when y = x -> Some `Self
    | Call (f, [ a ]) when (strip a).node = Name x && named f = Some "len" -> Some `Length
    | Call (f, [ a; b ])
      when (strip a).node = Name x && named f = Some "mod" && constant b = Some (`Num Q.one) ->
      Some `Rest
    | _ -> None
  in
  let on what ~only r =
    match what with
    | `Self -> Self (only, r)
    | `Length -> Length (true, Option.bind r (Range.meet (Range.at_least 0)))
  in
  (* Only `=` and `≠` have an answer for every x. *)
  let needs op = function
    | `Length -> [ Needs `List ]
    | `Rest -> [ Needs `Number ]
    | `Self -> if op = "=" || op = "≠" then [] else [ Needs `Number ]
  in
  (* Is it a number for every number x? *)
  let rec number (e : Ast.t) =
    let e = strip e in
    let on op args =
      match named op, args with
      | Some ("+" | "*" | "-"), _ :: _ -> List.for_all number args
      | Some ("/" | "mod" | "div"), [ a; b ] ->
        number a && (match constant b with Some (`Num q) -> Q.sign q <> 0 | _ -> false)
      | _ -> false
    in
    match e.node with
    | Name y when y = x -> true
    | _ when not (mentions x e) -> (match constant e with Some (`Num _) -> true | _ -> false)
    | Call (a, [ op; b ]) when not (mentions x op) && named a = None && named op <> None -> on op [ a; b ]
    | Call (op, args) when not (mentions x op) -> on op args
    | _ -> false
  in
  let rec compare yes op a b =
    match subject a, constant b with
    | Some `Self, Some `Empty -> (
      match op, yes with
      | "=", true | "≠", false -> [ Length (true, Some (Range.Is Q.zero)) ]
      | "=", false | "≠", true -> [ Length (false, Some (Range.at_least 1)) ]
      | _ -> [ Opaque ])
    | Some `Rest, Some (`Num q) when Q.sign q = 0 && op = (if yes then "=" else "≠") ->
      needs op `Rest @ [ Self (true, Some (Range.between ~whole:true None None)) ]
    | Some ((`Self | `Length) as s), Some (`Num q) -> (
      let at strict = Some (q, strict) in
      let is = Some (Range.Is q) and is_not = Range.make { Range.full with except = [ q ] } in
      needs op s
      @
      match op, yes with
      | "=", true | "≠", false -> [ on s ~only:true is ]
      | "=", false | "≠", true -> [ on s ~only:false is_not ]
      | "<", true -> [ on s ~only:true (Some (Range.between None (at true))) ]
      | "<", false -> [ on s ~only:true (Some (Range.between (at false) None)) ]
      | ">", true -> [ on s ~only:true (Some (Range.between (at true) None)) ]
      | ">", false -> [ on s ~only:true (Some (Range.between None (at false))) ]
      | _ -> [ Opaque ])
    | _ when subject b <> None && constant a <> None ->
      compare yes (match op with "<" -> ">" | ">" -> "<" | op -> op) b a
    | _ when number a && number b -> [ Computed ]
    | _ -> [ Opaque ]
  in
  let is_comparison = function Some ("<" | ">" | "=" | "≠") -> true | _ -> false in
  let rec go yes (e : Ast.t) =
    let e = strip e in
    match e.node with
    | Bool b -> if b = yes then [] else [ Never ]
    | Call (f, [ a ]) when named f = Some "not" -> go (not yes) a
    | Call (a, [ op; b ]) when is_comparison (named op) && named a = None ->
      compare yes (Option.get (named op)) a b
    | Call (f, [ a ]) when (strip a).node = Name x && not (mentions x f) -> (
      match eval f with
      | Some t -> [ (if yes then Type t else Not t) ]
      | None -> [ Opaque ])
    | Call (f, (_ :: _ :: _ as es)) -> (
      match named f, es with
      | Some (("and" | "or") as op), _ ->
        if (op = "and") = yes then List.concat_map (go yes) es
        else [ Either (List.map (go yes) es) ]
      | Some op, [ a; b ] when is_comparison (Some op) -> compare yes op a b
      | Some (("<" | ">" | "=") as op), _ ->
        (* a < b < c is a < b and b < c. *)
        let rec pairs = function a :: (b :: _ as rest) -> compare yes op a b :: pairs rest | _ -> [] in
        if yes then List.concat (pairs es) else [ Either (pairs es) ]
      | _ -> [ Opaque ])
    | _ -> [ Opaque ]
  in
  go yes body

(* ---- proofs ---- *)

(* What is certain about a value. *)
type 'f facts = {
  is : 'f list;  (* types it has *)
  is_not : 'f list;  (* and does not have *)
  is_number : bool;
  range : Range.t;  (* if it is a number *)
  is_list : bool;
  length : Range.t;  (* if it is a list *)
  is_tagged : bool;
  is_theory : bool;
  is_char : bool;
  size : int option;  (* if it is a tuple: the number of parts *)
  value : Value.t option;  (* the value itself, if it is comparable *)
  impossible : bool;  (* there is no such value *)
}

let nothing =
  { is = []; is_not = []; is_number = false; range = Range.any; is_list = false;
    length = Range.at_least 0; is_tagged = false; is_theory = false; is_char = false; size = None; value = None; impossible = false }

let both a b =
  let range = Range.meet a.range b.range and length = Range.meet a.length b.length in
  let is_number = a.is_number || b.is_number
  and is_list = a.is_list || b.is_list
  and is_tagged = a.is_tagged || b.is_tagged
  and is_theory = a.is_theory || b.is_theory
  and is_char = a.is_char || b.is_char
  and size = if a.size = None then b.size else a.size in
  let kinds = List.filter Fun.id [ is_number; is_list; is_tagged; is_theory; is_char; size <> None ] in
  { is = a.is @ b.is; is_not = a.is_not @ b.is_not; is_number; is_list; is_tagged; is_theory; is_char; size;
    value = (if a.value = None then b.value else a.value);
    range = Option.value range ~default:Range.any;
    length = Option.value length ~default:(Range.at_least 0);
    impossible =
      a.impossible || b.impossible
      || (match a.value, b.value with Some v, Some w -> not (equal v w) | _ -> false)
      || List.length kinds > 1
      || (b.size <> None && b.size <> size)
      || (is_number && range = None) || (is_list && length = None) }

let not_number f = f.is_list || f.is_tagged || f.is_theory || f.is_char || f.size <> None
let not_list f = f.is_number || f.is_tagged || f.is_theory || f.is_char || f.size <> None

let exactly (v : Value.t) =
  let f = { nothing with value = Some v } in
  let rec length = function Value.Cons c -> 1 + length c.rest | _ -> 0 in
  match v with
  | Num q -> { f with is_number = true; range = Is q }
  | Char _ -> { f with is_char = true }
  | Nil | Cons _ -> { f with is_list = true; length = Is (Q.of_int (length v)) }
  | Map { entries = [ (Sym _, _) ]; _ } -> { f with is_tagged = true }
  | Theory _ -> { f with is_theory = true }
  | Tuple vs -> { f with size = Some (List.length vs) }
  | _ -> f

(* What a table says about the values that give [yes]. *)
let table entries default yes =
  let having b = List.filter_map (fun (v, c) -> if b = c then Some v else None) entries in
  if default <> yes then List.map exactly (having yes)
  else
    let out = having (not yes) in
    let except = List.filter_map (function Value.Num q -> Some q | _ -> None) out in
    let range = Option.value (Range.make { Range.full with except }) ~default:Range.any in
    let length = Range.at_least (if List.exists (equal Value.Nil) out then 1 else 0) in
    [ { nothing with range; length } ]

let max_cases = 16

(* A search that takes too long ends without a proof. *)
let work = ref 0
let max_work = 5_000
let spend () =
  incr work;
  incr total;
  !work <= max_work && !total <= max_total

(* A proof by cases runs a law again for each case, up to the choice that is
   different. Near the limit a run can see fewer cases than the one before it.
   Then a case may be left out, so nothing is proven. *)
let in_time () = !work <= max_work && !total <= max_total

let depth = 12  (* how deep to look into definitions *)

(* The cases a list of parts allows. A value that has all the parts is in at
   least one of them. *)
let rec cases w fuel ps =
  let one p =
    if fuel = 0 || not (spend ()) then [ nothing ]
    else
      match p with
      | Type t ->
        let own = { nothing with is = [ t ] } in
        let inner =
          match w.view t with
          | Prim "Number" -> [ { nothing with is_number = true } ]
          | Prim "Integer" ->
            [ { nothing with is_number = true; range = Range.between ~whole:true None None } ]
          | Prim "Char" -> [ { nothing with is_char = true } ]
          | Prim "Theory" -> [ { nothing with is_theory = true } ]
          | Prim _ -> [ { nothing with is_tagged = true } ]
          | Elem _ -> [ { nothing with is_list = true } ]
          | Product ts ->
            (* None if one of the parts can have no value. *)
            let empty t = match cases w (fuel / 2) [ Type t ] with [] -> true | _ -> false in
            if List.exists empty ts then []
            else [ { nothing with size = Some (List.length ts) } ]
          | Rule (x, body, eval) -> cases w (fuel - 1) (parts w x body eval)
          | Table (entries, default) -> table entries default true
          | Arrow _ | Other -> [ nothing ]
        in
        List.map (both own) inner
      | Not t ->
        let own = { nothing with is_not = [ t ] } in
        let inner =
          match w.view t with
          | Rule (x, body, eval) -> cases w (fuel - 1) (parts ~yes:false w x body eval)
          | Table (entries, default) -> table entries default false
          | _ -> [ nothing ]
        in
        List.map (both own) inner
      | Self (is_number, Some range) -> [ { nothing with is_number; range } ]
      | Length (is_list, Some length) -> [ { nothing with is_list; length } ]
      | Either alternatives -> List.concat_map (cases w (fuel - 1)) alternatives
      | Self (_, None) | Length (_, None) | Never -> []
      | Needs `Number -> [ { nothing with is_number = true } ]
      | Needs `List -> [ { nothing with is_list = true } ]
      | Computed | Opaque -> [ nothing ]
  in
  let combine acc p =
    let next = List.concat_map (fun a -> List.map (both a) (one p)) acc in
    let next = List.filter (fun f -> not f.impossible) next in
    if List.length next > max_cases then acc else next
  in
  List.fold_left combine [ nothing ] ps

(* Recursive types never stop unfolding, so [proves] is coinductive: while it
   checks that every a is a b, it may use that fact itself, but only about the
   elements of a list or the parts of a tuple. They are smaller than the whole,
   so this is an induction on the size of the value. Used about the same value it would be circular.
   [pending] holds the pairs being checked, [assumed] those that may be used. *)
let inside w = { w with assumed = w.pending @ w.assumed; pending = [] }

(* Does every value that fits f have type b, or this part? *)
let rec has w fuel f b =
  fuel > 0 && spend ()
  && (f.impossible
      || answers w f b = Some true
      || List.exists
           (fun a ->
             w.same a b
             ||
             match w.view a, w.view b with
             | Prim x, Prim y -> x = y || (x, y) = ("Integer", "Number")
             | Elem x, Elem y -> proves (inside w) (fuel - 1) x y
             | Arrow (x, y), Arrow (x', y') ->
               (* A function is not larger than its results, so what is being
                  proven may not be used. *)
               let w = { w with assumed = []; pending = [] } in
               proves w (fuel - 1) x' x && proves w (fuel - 1) y y'
             | _ -> false)
           f.is
      ||
      (match w.view b with
       | Prim "Number" -> f.is_number
       | Prim "Integer" -> f.is_number && Range.whole f.range
       | Prim "Char" -> f.is_char
       | Prim "Theory" -> f.is_theory
       | Product ts -> has_parts w (fuel - 1) f ts
       | Rule (x, body, eval) -> List.for_all (fits w (fuel - 1) f) (parts w x body eval)
       | Table (entries, default) -> in_table w f entries default true
       | _ -> false)
      (* This takes the most work, so it comes last. *)
      || contradicts w fuel f)

(* Is it a tuple with these types? What is known about a part comes from every
   product that the tuple is in. *)
and has_parts w fuel f ts =
  let count = List.length ts in
  let products =
    List.filter_map
      (fun a ->
        match w.view a with Product us when List.length us = count -> Some us | _ -> None)
      f.is
  in
  let w = inside w in
  let part i t =
    match List.map (fun us -> List.nth us i) products with
    | [ u ] -> proves w fuel u t
    | us ->
      List.exists (fun u -> proves w fuel u t) us
      || List.for_all (fun g -> has w fuel g t) (cases w fuel (List.map (fun u -> Type u) us))
  in
  f.size = Some count && List.for_all Fun.id (List.mapi part ts)

(* What b says about a known value. *)
and answers w f b = Option.bind f.value (holds w b)

(* Does every value that fits f get the answer [yes]? *)
and in_table w f entries default yes =
  let given v = List.find_map (fun (k, b) -> if equal k v then Some b else None) entries in
  let is_yes v = Option.value (given v) ~default = yes in
  match f.value, Range.few f.range, f.length with
  | Some v, _, _ -> is_yes v
  | None, Some qs, _ when f.is_number -> List.for_all (fun q -> is_yes (Value.Num q)) qs
  | None, _, Is n when f.is_list && Q.sign n = 0 -> is_yes Nil
  | _ ->
    (* It must be none of the entries with the other answer. *)
    let excluded (v : Value.t) =
      List.exists (fun t -> holds w t v = Some false) f.is
      || List.exists (fun t -> holds w t v = Some true) f.is_not
      ||
      match v with
      | Num q -> not_number f || not (Range.mem q f.range)
      | Nil -> not_list f || not (Range.mem Q.zero f.length)
      | Tuple vs ->
        f.is_number || f.is_list || f.is_tagged || f.is_theory || f.is_char
        || (f.size <> None && f.size <> Some (List.length vs))
      | Char _ -> f.is_number || f.is_list || f.is_tagged || f.is_theory || f.size <> None
      | Theory _ -> not_number f || f.is_number
      | _ -> f.is_number || f.is_theory || f.is_char || f.size <> None
    in
    default = yes && List.for_all (fun (v, b) -> b = yes || excluded v) entries

and fits w fuel f = function
  | Type t -> has w fuel f t
  | Not t -> lacks w fuel f t
  | Self (only, Some r) ->
    if only then f.is_number && Range.covers r f.range
    else not_number f || Range.covers r f.range
  | Length (only, Some r) ->
    if only then f.is_list && Range.covers r f.length
    else not_list f || Range.covers r f.length
  | Either [] -> false
  | Either (one :: rest) -> (
    fuel > 0 && spend ()
    && (List.for_all (fits w (fuel - 1) f) one
        || (rest <> [] && answered w ~sure:false (fuel - 1) f one
            &&
            let others opposite =
              List.for_all
                (fun g ->
                  let g = both f g in
                  g.impossible || fits w (fuel - 1) g (Either rest))
                (cases w (fuel - 1) [ opposite ])
            in
            fits w (fuel - 1) f (Either rest)
            ||
            (* What is not in the first must be in the others. *)
            match one with
            | [ Type t ] -> others (Not t)
            | [ Not t ] -> others (Type t)
            | _ -> false)))
  | Needs `Number -> f.is_number
  | Needs `List -> f.is_list
  | Self (_, None) | Length (_, None) | Never | Computed | Opaque -> false

(* Do these parts have an answer for every value that fits f? They are looked at
   in this order, until one is false. A type whose definition is not known is
   taken to be total, unless the answer must be [sure]. *)
and answered w ~sure fuel f parts =
  let rec go fs = function
    | [] | Never :: _ -> true
    | Opaque :: _ -> false
    | p :: rest ->
      (match p with
       | Needs _ -> List.for_all (fun f -> fits w fuel f p) fs
       | Computed -> List.for_all (fun f -> f.is_number) fs
       | Type t | Not t -> List.for_all (fun f -> asked w ~sure (fuel - 1) f t) fs
       | Either alternatives -> List.for_all (fun f -> in_turn f alternatives) fs
       | _ -> true)
      && go (List.filter (fun f -> not f.impossible)
               (List.concat_map (fun f -> List.map (both f) (cases w fuel [ p ])) fs)) rest
  (* An alternative is only looked at if those before it are false. *)
  and in_turn f = function
    | [] -> true
    | one :: rest ->
      answered w ~sure (fuel - 1) f one
      &&
      let fs =
        match one with
        | [ Type t ] -> cases w fuel [ Not t ]
        | [ Not t ] -> cases w fuel [ Type t ]
        | _ -> [ nothing ]
      in
      List.for_all (fun g -> let g = both f g in g.impossible || in_turn g rest) fs
  in
  fuel > 0 && spend () && go [ f ] parts

(* Does this type have an answer for every value that fits f? A recursive type
   may use that about the elements of a list or the parts of a tuple, see
   [inside]. *)
and asked w ~sure fuel f t =
  let part w t = asked w ~sure (fuel - 1) nothing t in
  fuel > 0 && spend ()
  && (List.exists (w.same t) (f.is @ f.is_not)
      || List.exists (fun (a, b) -> w.same a t && w.same b t) w.assumed
      ||
      let w = { w with pending = (t, t) :: w.pending } in
      match w.view t with
      | Prim _ | Table _ -> true
      | Elem e -> not_list f || part (inside w) e
      | Product ts -> List.for_all (part (inside w)) ts
      | Arrow (a, b) ->
        let w = { w with assumed = []; pending = [] } in
        part w a && part w b
      | Rule (x, body, eval) -> answered w ~sure (fuel - 1) f (parts w x body eval)
      | Other -> not sure)

(* No value that fits f has type t. *)
and lacks w fuel f t =
  fuel > 0 && spend ()
  && (answers w f t = Some false
      || List.exists (w.same t) f.is_not
      || (match w.view t with
          | Table (entries, default) -> in_table w f entries default false
          | _ -> false)
      || List.exists (proves w (fuel - 1) t) f.is_not
      || List.for_all
           (fun g ->
             (both f g).impossible
             || List.exists (fun n -> List.exists (w.same n) f.is) g.is_not
             || List.exists (fun a -> List.exists (w.same a) f.is_not) g.is)
           (cases w (fuel - 1) [ Type t ]))

(* It has a type that it does not have. *)
and contradicts w fuel f =
  f.impossible
  || List.exists (fun t -> answers w f t = Some false) f.is
  || List.exists (fun t -> answers w f t = Some true) f.is_not
  || List.exists (fun n -> List.exists (fun a -> w.same a n || proves w (fuel - 1) a n) f.is) f.is_not

and proves w fuel a b =
  fuel > 0
  && (w.same a b
      || List.exists (fun (x, y) -> w.same a x && w.same b y) w.assumed
      ||
      let w = { w with pending = (a, b) :: w.pending } in
      List.for_all (fun f -> has w (fuel - 1) f b) (cases w fuel [ Type a ]))

(* ---- witnesses ---- *)

(* Values to try, one or more of every kind. *)
let candidates =
  let open Value in
  let half = Num (Q.of_ints 1 2) in
  let tag name v = Map (make_map [ (Sym name, ready v) ]) in
  [ of_list [ int 0 ]; int 0; int 1; int 2; int 3; int (-1); int (-2); half; int 97; int 0xd800; int 0x110000;
    Char 97; Char 98; Bool true; Bool false; Nil; of_string "a"; of_string "ab";
    of_list [ int 1; int 2 ]; of_list [ int (-1) ]; of_list [ half ];
    of_list [ Bool true ]; of_list [ Nil ]; of_list [ of_string "a" ];
    of_list [ unit ]; unit; Tuple [ int 1; int 2 ]; ok (int 1); ok (int 2);
    ok unit; err "a"; tag "just" (int 1); tag "just" (int 2);
    tag "nothing" unit; tag "left" (int 1); tag "right" (int 1);
    Map empty_map; Theory empty_map; Theory (make_map [ (Sym "a", ready (int 1)) ]) ]

(* Every value once, the first time it occurs. *)
let distinct vs =
  List.rev
    (List.fold_left (fun seen v -> if List.exists (equal v) seen then seen else v :: seen) [] vs)

(* Values to try before all others, see [refuted]. *)
let preferred : Value.t list ref = ref []

let rec first n = function x :: xs when n > 0 -> x :: first (n - 1) xs | _ -> []

(* Numbers on both sides of every bound. *)
let near r =
  let r = Range.range r in
  let half = Q.of_ints 1 2 in
  let around q = [ q; Q.add q half; Q.sub q half; Q.add q Q.one; Q.sub q Q.one ] in
  let bounds = List.filter_map (Option.map fst) [ r.lo; r.hi ] in
  let middle = match bounds with [ a; b ] -> [ Q.div (Q.add a b) (Q.of_int 2) ] | _ -> [] in
  middle @ List.concat_map around (bounds @ r.except)

let max_members = 10_000  (* of a finite type; more are not listed *)

(* Every tuple with one of these for each part, unless there are too many. *)
let tuples parts =
  let times n vs = if n > max_members then n else n * List.length vs in
  if List.exists (function [] -> true | _ -> false) parts then Some []
  else if List.fold_left times 1 parts > max_members then None
  else
    let extend rest vs = List.concat_map (fun v -> List.map (fun t -> v :: t) rest) vs in
    Some (List.map (fun vs -> Value.Tuple vs) (List.fold_left extend [ [] ] (List.rev parts)))

let no_module = Value.new_module ""

let closure x body c v =
  Value.Closure
    { params = [ x ]; body; env = { modul = no_module; vars = [ (c, v) ] }; folds = [] }

let constant v = closure "_" Value.constant_body "c" v

(* The function with these results. Nothing is known about other values. *)
let table_function entries =
  let m = Value.make_map (List.map (fun (k, v) -> (k, Value.ready v)) entries) in
  let unknown = Ast.Error (Ast.no_pos, "cannot decide what the function gives") in
  let default = Some { (Value.ready Value.unit) with state = Failed (unknown, Ast.no_pos) } in
  closure "x" Value.table_body "m" (Map { m with default })

(* Every way to give each of [xs] one of [ys], unless there are too many. *)
let functions xs ys =
  if List.for_all comparable xs then
    Option.map
      (List.map (function Value.Tuple vs -> List.combine xs vs | _ -> assert false))
      (tuples (List.map (fun _ -> ys) xs))
  else None

(* Values that are likely to tell this type from others. *)
let rec samples w fuel t =
  (match w.view t with
   | Table (entries, _) ->
     (* The entries, and numbers that are none of them. *)
     let next = function Value.Num q -> [ Value.Num (Q.add q Q.one) ] | _ -> [] in
     List.concat_map (fun (v, _) -> v :: next v) entries
   | Arrow (_, b) when fuel > 0 ->
     let has_type v = holds w b v = Some true in
     let results = distinct (List.filter has_type (!preferred @ samples w (fuel - 1) b @ candidates)) in
     List.map constant (first 4 results)
   | _ -> [])
  @ List.concat_map (samples_of w fuel t) (first 4 (cases w depth [ Type t ]))

and samples_of w fuel t f =
  let numbers = List.map (fun q -> Value.Num q) (near f.range) in
  let lengths =
    List.filter_map
      (fun q ->
        if Range.is_whole q && Q.sign q >= 0 && Q.leq q (Q.of_int 100) then Some (Q.to_int q)
        else None)
      (near f.length)
  in
  let element =
    if fuel = 0 then None
    else
      match elem w depth t with
      | None -> None
      | Some e ->
        let has_type v = holds w e v = Some true in
        Some (first 6 (distinct (List.filter has_type (!preferred @ samples w (fuel - 1) e @ candidates))))
  in
  let elements = Option.value element ~default:Value.[ int 1; Bool true; Nil ] in
  let lists =
    List.concat_map
      (fun n -> List.map (fun v -> Value.of_list (List.init n (fun _ -> v))) elements)
      (List.sort_uniq compare (1 :: lengths))
    (* One that is not the same backwards. *)
    @ (match elements with a :: b :: _ -> [ Value.of_list [ a; b ] ] | _ -> [])
  in
  if f.is_number then numbers
  else if f.value <> None then Option.to_list f.value
  else if f.is_char then List.map (fun c -> Value.Char c) [ 97; 98; 48; 32; 0; 0x10ffff ]
  else if f.is_list then lists
  else if f.size <> None then
    match List.find_map (fun a -> match w.view a with Product ts -> Some ts | _ -> None) f.is with
    | Some ts when fuel > 0 ->
      (* Every combination of a few values for each part. *)
      let count = List.length ts in
      let rec power b n = if n = 0 then 1 else b * power b (n - 1) in
      let few = Option.value (List.find_opt (fun b -> power b count <= 1_000) [ 8; 5; 3; 2 ]) ~default:1 in
      let part t =
        let has_type v = holds w t v = Some true in
        first few (distinct (List.filter has_type (!preferred @ samples w (fuel - 1) t @ candidates)))
      in
      Option.value (tuples (List.map part ts)) ~default:[]
    | _ -> []
  else numbers @ lists

(* The a of a type inside List(a). *)
and elem w fuel t =
  if fuel = 0 then None
  else
    match w.view t with
    | Elem e -> Some e
    | Rule (x, body, eval) ->
      List.find_map (function Type t -> elem w (fuel - 1) t | _ -> None) (parts w x body eval)
    | _ -> None

(* Every search has its own limit, also when a type it asks calls `sub`. *)
let limited ?(more = 0) f =
  let before = !work in
  work := -more;
  altogether (fun () -> Fun.protect f ~finally:(fun () -> work := before))

let nesting = 5  (* how deep the lists to try go *)

(* A value of type a that is not of type b. *)
let rec witness ?(fuel = nesting) w a b =
  let tells v = holds w a v = Some true && holds w b v = Some false in
  let first_of values = List.find_opt tells (values ()) in
  (* A result that the other type does not allow. *)
  let results () =
    match w.view a, w.view b with
    | Arrow (_, y), Arrow (_, y') when fuel > 0 ->
      List.map constant (Option.to_list (witness ~fuel:(fuel - 1) w y y'))
    | _ -> []
  in
  limited (fun () ->
      List.find_map first_of
        [ (fun () -> candidates); (fun () -> samples w nesting a); (fun () -> samples w nesting b);
          results ])

(* The same, with these values and what can be made of them. *)
let refuted w a b values =
  let tells v = holds w a v = Some true && holds w b v = Some false in
  let made () =
    preferred := values;
    Fun.protect (fun () -> samples w nesting a) ~finally:(fun () -> preferred := [])
  in
  limited (fun () ->
      match List.find_opt tells values with Some v -> Some v | None -> List.find_opt tells (made ()))

let proven w a b = limited (fun () -> proves w depth a b)

(* ---- finite types ---- *)

(* All members of a type, if it can be seen to have finitely many. A condition
   next to a finite type takes members away, so it is asked about each. *)
let each_once = ref false  (* every function once, to count them *)

let rec members w fuel t =
  if fuel = 0 || not (spend ()) then None
  else
    match w.view t with
    | Table (entries, false) ->
      Some (List.filter_map (fun (v, yes) -> if yes then Some v else None) entries)
    | Product ts ->
      let parts = List.map (members w (fuel - 1)) ts in
      if List.exists (function Some [] -> true | _ -> false) parts then Some []
      else if List.exists Option.is_none parts then None
      else tuples (List.map Option.get parts)
    | Arrow (a, b) -> (
      match members w (fuel - 1) a, members w (fuel - 1) b with
      | Some xs, Some ys ->
        (* The open function is for the proof. A map can be used in more ways,
           so it can be a counterexample where nothing is known about the other. *)
        let map f = Value.Map (Value.make_map (List.map (fun (k, v) -> (k, Value.ready v)) f)) in
        let both f = if !each_once then [ map f ] else [ table_function f; map f ] in
        Option.map (List.concat_map both) (functions xs ys)
      | _ -> None)
    | Elem e -> (
      match members w (fuel - 1) e with Some [] -> Some [ Value.Nil ] | _ -> None)
    | Rule (x, body, eval) -> (
      let one =
        match any_finite w (fuel - 1) (parts w x body eval) with
        | None -> between w (fuel - 1) t
        | r -> r
      in
      match one with
      | None -> None
      | Some vs ->
        let answers = List.map (fun v -> (v, holds w t v)) vs in
        if List.exists (fun (_, yes) -> yes = None) answers then None
        else Some (List.filter_map (fun (v, yes) -> if yes = Some true then Some v else None) answers))
    | _ -> None

(* The whole numbers between two bounds. *)
and between w fuel t =
  let numbers f =
    if f.impossible then Some [] else if f.is_number then Range.few f.range else None
  in
  let each = List.map numbers (cases w fuel [ Type t ]) in
  if List.mem None each then None
  else Some (distinct (List.map (fun q -> Value.Num q) (List.concat_map Option.get each)))

(* A value with all these parts is in this list. *)
and any_finite w fuel ps =
  let finite = function
    | Type t -> members w fuel t
    | Self (true, Some r) -> Option.map (List.map (fun q -> Value.Num q)) (Range.few r)
    | Length (true, Some (Is n)) when Q.sign n = 0 -> Some [ Value.Nil ]
    | Either alternatives ->
      let each = List.map (any_finite w fuel) alternatives in
      if List.exists Option.is_none each then None
      else Some (List.concat_map Option.get each)
    | Self (_, None) | Length (_, None) | Never -> Some []
    | _ -> None
  in
  List.find_map finite ps

(* Ask b about every member of a, if a is finite. No answer if b does not
   answer for one of them. *)
let ask_all w a b =
  match limited (fun () -> members w depth a) with
  | None -> `Undecided
  | Some vs when List.compare_length_with vs max_members > 0 -> `Undecided
  | Some vs ->
    let rec go sure = function
      | [] -> if sure then `Proven else `Undecided
      | v :: vs -> (
        match holds w b v with
        | Some false -> `Not v
        | Some true -> go sure vs
        | None -> go false vs)
    in
    go true vs

(* ---- laws about numbers ---- *)

(* A law such as fn((x, y), =(x(+, y), y(+, x))) is run once, with variables in
   place of the numbers. Then every number is a polynomial, and two of them are
   equal for all values only if they are the same polynomial. What the run
   cannot do exactly ends it without an answer, so what it says is true for
   every value. Arguments are evaluated even if they are not needed; that can
   only end it too early. *)
type 'f kind =
  | Nothing  (* there are no such values *)
  | Count  (* 0, 1, 2, ... *)
  | Whole
  | Fraction
  | Character
  | Boolean
  | Each of 'f kind  (* the lists of these *)
  | Both of 'f kind list  (* the tuples *)
  | Of of 'f  (* the values of this type *)

type 'f term =
  | Poly of Poly.t
  | Letter of Poly.t  (* the character with this code *)
  | Truth of bool option  (* None: it depends on the values, or may *)
  | Parts of 'f term list
  | Thing of 'f  (* some value of this type *)
  | Unknown of 'f unknown
  | Known of 'f
  | Lambda of string list * Ast.t * 'f scope
  | Later of Ast.t * 'f scope  (* the argument for a parameter written defer(x); only in [vars] *)
  | Meet of 'f term list  (* inter(A, B, ...) *)
  | Chain of 'f term list
  | Fold of 'f term * bool  (* foldl(op), or foldr(op) if true *)
  | Tag of string * 'f term  (* just(x), ... *)
  | Items of 'f item list  (* a finite list *)
  | Class of 'f * 'f term  (* the class of this value in this quotient *)
  | Data of Value.t  (* any other value without variables *)

(* A list is a word: elements, with unknown lists between them. So [cat] joins
   words, and that it is associative and [] is neutral needs no proof here. *)
and 'f item = One of 'f term | Rest of 'f rest
and 'f rest = {
  id : int;
  elements : 'f kind;  (* what its elements are *)
  whole : 'f option;  (* the type of the list itself, if it is more than List(elements) *)
}

(* A function that nothing is known about, but its type. For the same argument it
   gives the same result. *)
and 'f unknown = { number : int; its_type : 'f; from : 'f; into : 'f }

and 'f scope = { vars : (string * 'f term) list; outside : Ast.t -> 'f option }

exception No_answer
exception Ruled_out  (* no values are like this *)
(* Is only something followed that has one possible answer to every question? *)
let certain = ref false
let ahead = ref true  (* are calls followed in this way? *)
exception Uncertain
let further = ref false  (* are the calls that are left looked into, case by case? *)
let max_looks = 6  (* results of calls that are looked into, one call further *)
let max_certain = 40  (* calls that are followed in this way, inside each other *)

exception Step_holds  (* the step that is to be proven, see [steps] *)

let same_value = equal

(* What running a law needs to know about the variables. *)
type 'f questions = {
  type_of : int -> 'f option;  (* the type, if it stands for a number *)
  letter_of : int -> 'f option;  (* the type, if it is the code of a character *)
  integer : int -> bool;
  ask : [ `Zero | `Negative ] -> Poly.t -> bool option;
      (* about a polynomial that is not a constant: is it zero, or is it
         negative? None if that depends on the values *)
  surely_negative : Poly.t -> bool;  (* without looking at more than one case *)
  quotient : Poly.t -> Q.t -> Poly.t option;
      (* the whole number q such that p - q * n is at least 0 and less than n *)
  inverse : Poly.t -> Poly.t option;  (* 1/p, if p is known not to be 0 *)
  unknown : unit -> int option;  (* a new variable *)
  member : [ `Number of 'f | `Character of 'f | `Count ] -> Range.t list -> int option;
      (* a new variable for a number of this type, or for the code of a
         character, in one of these ranges. `Count: how many of something *)
  either : Linear.condition list list -> int option;
  substitute : int -> Poly.t -> unit;  (* this variable has this value *)
      (* which of these is the case? One of them has to be *)
}

(* ---- induction ----

   A law about a whole number n with a lower bound is proven for n, from the law
   for all smaller numbers of the same type. There is no base case of its own:
   for the lowest n there is nothing smaller, so nothing can be used. A law about
   a list is proven in the same way, where n is the length of the list.

   A function that calls itself is not followed for an argument below n. Its
   result is a value about which only the smaller cases of the law say
   something. That it has a result at all, and of which kind, is a [lemma],
   proven by induction too: for every whole m >= low, f gives this kind of value
   if it does for the arguments below m. This also shows that the recursion
   ends.

   `lmap`, `filter` and `fold` are treated as such functions, for the part of a
   list that is not known. They end if the function they are given does, which
   is what [gives] is for. *)

(* Of an argument: a value of this kind, or always this value. *)
type 'f given =
  | Any_of of 'f kind
  | Always of 'f term
  | Function of string list * Ast.t * (string * 'f given) list * (Ast.t -> 'f option)
      (* fn((x, ...), body), that uses these variables of the law *)
  | Composed of 'f given list

(* A law that is proven already. It is used for the arguments that make one of
   its calls the same as a call that the law to be proven makes. *)
type 'f fact = {
  about : 'f;  (* a type *)
  holds_for_all : 'f;
  variables : 'f term;  (* a value of this type *)
  calls : ('f * 'f term list) list;
}

type 'f induction = {
  below : int;  (* the variable n *)
  smaller_cases : bool;  (* false: only the facts are used, without induction *)
  facts : 'f fact list;
  list : 'f rest option;  (* the list with this length *)
  proving : 'f proving option;
  lemma : 'f -> int -> 'f given list -> (Q.t * 'f kind) option;
  gives : 'f given -> 'f kind list -> 'f kind option;
      (* what a function gives for all arguments of these kinds *)
}

(* A lemma instead of a law. *)
and 'f proving =
  | Result of 'f * int * 'f given list * Q.t * 'f kind
      (* f, the position of m, the arguments, low, and the result *)
  | Example of 'f * int * 'f given list * ('f kind -> unit)  (* tell what f gives for this m *)
  | Image of 'f given * 'f kind list * ('f kind -> unit)
  | Calls of ('f * 'f term list -> unit)  (* tell which calls the law makes *)

(* How often a run follows a recursive function without getting below n. *)
let max_unfolds = 12
let max_instances = 12
let not_asked = ref false  (* did an unknown function get something that may not be in its domain? *)
let used_up = ref false  (* was there another use of a proven law, after that many? *)

let last_rest = ref 0

let new_rest ?whole elements =
  incr last_rest;
  { id = !last_rest; elements; whole }

(* What the values of a type look like. *)
type 'f form =
  | Number of 'f * 'f facts list  (* a number of this type, that fits one of these *)
  | Character of 'f * 'f facts list  (* the same for a character *)
  | Exactly of Value.t
  | All of 'f form list  (* a tuple *)
  | Listed of 'f * 'f  (* a list of this type, and the type of its elements *)
  | Maps of 'f * 'f * 'f  (* a function of this type, from the second type to the third *)
  | Some_ of 'f  (* any value of this type *)

let product_in w f =
  List.find_map (fun a -> match w.view a with Product ts -> Some ts | _ -> None) f.is

(* The type of the elements, if everything that fits f is a list. *)
let elements_in w f =
  if f.is_list then
    List.find_map (fun a -> match w.view a with Elem e -> Some e | _ -> None) f.is
  else None

(* What a function that fits f takes and gives, if everything that fits it is a function *)
let arrow_in w f = List.find_map (fun a -> match w.view a with Arrow (a, b) -> Some (a, b) | _ -> None) f.is

(* A value of type t that is no number, character, tuple or list *)
let other_form w t f = match arrow_in w f with Some (a, b) -> Maps (t, a, b) | None -> Some_ t

(* One form for all values of type t. *)
let rec form w t =
  let found = cases w depth [ Type t ] in
  if List.for_all (fun f -> f.is_number) found then Number (t, found)
  else if List.for_all (fun f -> f.is_char) found then Character (t, found)
  else
    match List.map (product_in w) found, List.map (elements_in w) found with
    | [ Some ts ], _ -> All (List.map (form w) ts)
    | _, [ Some e ] -> Listed (t, e)
    | _ -> (match found with [ f ] -> other_form w t f | _ -> Some_ t)

let max_forms = 100

(* The forms of the values of type t, so that each has one of them. The type
   union(Number, {(Inf)}) has two: a number, and Inf. None if there are too
   many. *)
let rec forms w t =
  let numbers, others = List.partition (fun f -> f.is_number) (cases w depth [ Type t ]) in
  let of_case f =
    match f.value, product_in w f with
    | Some v, _ -> Some [ Exactly v ]
    | None, Some ts ->
      let extend part rest =
        match part, rest with
        | Some part, Some rest when List.length part * List.length rest <= max_forms ->
          Some (List.concat_map (fun p -> List.map (fun r -> p :: r) rest) part)
        | _ -> None
      in
      Option.map (List.map (fun fs -> All fs))
        (List.fold_right (fun t rest -> extend (forms w t) rest) ts (Some [ [] ]))
    | None, None ->
      let one =
        if f.is_char then Character (t, [ f ])
        else match elements_in w f with Some e -> Listed (t, e) | None -> other_form w t f
      in
      Some [ one ]
  in
  let others = List.map of_case others in
  if List.mem None others then None
  else
    let all = List.concat_map Option.get others in
    let all = if numbers = [] && all <> [] then all else Number (t, numbers) :: all in
    if List.compare_length_with all max_forms > 0 then None else Some all

let rec term_of_value = function
  | Value.Num q -> Poly (Poly.constant q)
  | Char c -> Letter (Poly.constant (Q.of_int c))
  | Bool b -> Truth (Some b)
  | Tuple vs -> Parts (List.map term_of_value vs)
  | Map { entries = [ (Sym s, { state = Done v; _ }) ]; default = None; _ } -> Tag (s, term_of_value v)
  | (Nil | Cons _) as v ->
    if not (comparable v) then raise No_answer;
    let rec cells = function
      | Value.Cons { head; rest; _ } -> One (term_of_value head) :: cells rest
      | _ -> []
    in
    Items (cells v)
  | v -> if comparable v then Data v else raise No_answer

(* The value of a term, with these numbers for the variables. *)
let rec value_of_term number = function
  | Poly p -> Value.Num (number p)
  | Letter p -> (
    match Value.scalar_value (Num (number p)) with Some c -> Char c | None -> raise No_answer)
  | Truth (Some b) -> Bool b
  | Parts ts -> Tuple (List.map (value_of_term number) ts)
  | Tag (s, t) -> Map (Value.make_map [ (Sym s, Value.ready (value_of_term number t)) ])
  | Items items ->
    let cell = function One t -> value_of_term number t | Rest _ -> raise No_answer in
    Value.of_list (List.map cell items)
  | Data v -> v
  | _ -> raise No_answer

(* The value of a term without variables. *)
let closed t =
  let number p = match Poly.to_constant p with Some q -> q | None -> raise No_answer in
  match value_of_term number t with v -> Some v | exception No_answer -> None

(* A form as a term. [number] makes a variable for a number of a type, or for
   the code of a character of a type, in one of these ranges. *)
let rec term_of_form number = function
  | Number (t, found) -> Poly (number (`Number t, List.map (fun f -> f.range) found))
  | Character (t, found) ->
    let codes f =
      match f.value with Some (Value.Char c) -> [ Range.Is (Q.of_int c) ] | _ -> Range.scalar_values
    in
    Letter (number (`Character t, List.concat_map codes found))
  | Exactly v -> term_of_value v
  | All fs -> Parts (List.map (term_of_form number) fs)
  | Listed (t, e) -> Items [ Rest (new_rest ~whole:t (Of e)) ]
  | Maps (t, from, into) ->
    incr last_rest;
    Unknown { number = !last_rest; its_type = t; from; into }
  | Some_ t -> Thing t

(* How often a run looks whether an unknown list is empty. Recursion over such a
   list would never stop asking. *)
let max_splits = 12

(* For how many values a law inside a law is used. *)
let max_asked = 8

(* The code of a function, also if it is restricted to a type. *)
let rec inner w f = match w.constant f with Some (`On (_, f)) -> inner w f | _ -> f

let names_in (e : Ast.t) =
  let found = ref [] in
  let rec go (e : Ast.t) =
    match e.node with
    | Name x -> if not (List.mem x !found) then found := x :: !found
    | Let { items; body } when Ast.names_of_let items = [] ->
      List.iter (function Ast.Claim (_, l, r) -> go l; go r | _ -> ()) items;
      go body
    | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Import _ | Let _ -> ()
    | Paren e | Infix (_, e) | Defer e | Defers (_, e) | Open e | From (e, _) | Fn (_, e) -> go e
    | Call (f, es) -> List.iter go (f :: es)
    | Tuple es | List es | Export es -> List.iter go es
    | Get (a, b) -> go a; go b
    | Map { pairs; default } ->
      List.iter (fun (k, v) -> go k; go v) pairs;
      Option.iter go default
  in
  go e;
  !found

(* The functions with code that are named in the code of f. *)
let called w f =
  match w.code f with
  | None -> []
  | Some (ps, body, outside) ->
    List.filter (fun x -> not (List.mem x ps)) (names_in body)
    |> List.filter_map (fun x -> outside { Ast.pos = body.pos; node = Name x })
    |> List.map (inner w)
    |> List.filter (fun g -> w.code g <> None)

(* Certainly the same function: also if it is written twice, as fn(x, x + 1) in
   both sides of a law. *)
let rec same_function ?(fuel = 2) w f g =
  let value outside (e : Ast.t) x = outside { Ast.pos = e.pos; node = Name x } in
  w.same f g
  ||
  fuel > 0
  &&
  match w.code f, w.code g with
  | Some (ps, a, out_a), Some (qs, b, out_b) ->
    ps = qs && Ast.same a b
    && List.for_all
         (fun x ->
           List.mem x ps || (not (mentions x a))
           ||
           match value out_a a x, value out_b b x with
           | Some v, Some v' -> same_function ~fuel:(fuel - 1) w v v'
           | _ -> false)
         (names_in a)
  | _ -> false

(* Is f what g gives, as fmap(f) for fmap: fn(f, fn(xs, ...))? *)
let given_by w g f =
  match w.code g, w.code f with
  | Some (_, body, _), Some (_, inside, _) ->
    let rec go (e : Ast.t) = match (strip e).node with Fn (_, e) -> e == inside || go e | _ -> false in
    go body
  | _ -> false

(* All functions that a call of f can lead to. *)
let reached w f =
  let rec go fuel seen = function
    | g :: rest when fuel > 0 ->
      if List.exists (w.same g) seen then go fuel seen rest else go (fuel - 1) (g :: seen) (called w g @ rest)
    | _ -> seen
  in
  go 32 [] (called w f)

(* Is one of these f, or a function that gives f? *)
let leads_to w f = List.exists (fun g -> w.same f g || given_by w g f)

(* Can a call of f lead to another one? *)
let recursive w f = leads_to w f (reached w f)

(* The functions that this law needs and that call themselves, or go through a
   list. *)
let recursive_in w law =
  let through_list f =
    match w.code f with
    | None -> []
    | Some (ps, body, outside) ->
      List.filter (fun x -> not (List.mem x ps)) (names_in body)
      |> List.filter_map (fun x -> outside { Ast.pos = body.pos; node = Name x })
      |> List.filter (fun g -> List.mem (w.name g) [ Some "lmap"; Some "filter"; Some "fold" ])
  in
  let all = reached w law in
  List.filter (recursive w) all @ List.concat_map through_list (law :: all)

(* The laws that are proven, with this one as the last. Only those about recursion
   are kept: the others are proven again where they are needed. *)
let max_laws = 1000

let with_law w (a, law) laws =
  match List.partition (fun (b, other, _) -> w.same a b && w.same law other) laws with
  | known :: _, others -> known :: others
  | [], _ -> (
    match recursive_in w law with
    | [] -> laws
    | uses -> (a, law, uses) :: List.filteri (fun i _ -> i < max_laws - 1) laws)

(* The laws of w that can help with this one: they are about functions that it
   uses. Laws about nothing else come first, and then the last ones. *)
let max_facts = 20

let relevant w law =
  if w.laws = [] then []
  else
    let used = recursive_in w law in
    let is_used f = List.exists (same_function w f) used in
    let first, others =
      List.filter (fun (_, _, uses) -> List.exists is_used uses) w.laws
      |> List.partition (fun (_, _, uses) -> List.for_all is_used uses)
    in
    List.filteri (fun i _ -> i < max_facts) (first @ others) |> List.map (fun (a, law, _) -> (a, law))

(* Those of these laws that say nothing about a function that is not here either.
   For rev(rev(xs)) = xs, a law about len(rev(xs)) only leads away from it. *)
let nearest w law facts =
  let named f =
    match w.code f with
    | None -> []
    | Some (ps, body, outside) ->
      List.filter (fun x -> not (List.mem x ps)) (names_in body)
      |> List.filter_map (fun x -> outside { Ast.pos = body.pos; node = Name x })
  in
  let here = List.concat_map named (law :: reached w law) in
  let is_here f = List.exists (fun g -> w.same f g || same_function w f g) here in
  List.filter (fun (_, fact) -> List.for_all is_here (named fact)) facts

(* ---- kinds ---- *)

(* The same without types, as far as there is a kind for it. *)
let rec plain w : _ kind -> _ kind = function
  | Of t as k ->
    let rec of_form : _ form -> _ kind = function
      | Number (_, found) ->
        if List.for_all (fun f -> Range.whole f.range) found then Whole else Fraction
      | Character _ -> Character
      | All fs -> Both (List.map of_form fs)
      | Listed (_, e) -> Each (plain w (Of e))
      | Exactly (Bool _) -> Boolean
      | Exactly _ | Maps _ | Some_ _ -> raise No_answer
    in
    (match of_form (form w t) with k -> k | exception No_answer -> k)
  | Each k -> Each (plain w k)
  | Both ks -> Both (List.map (plain w) ks)
  | (Nothing | Count | Whole | Fraction | Character | Boolean) as k -> k

let rec wider w k =
  match plain w k with
  | Count | Whole -> Fraction
  | Each k -> Each (wider w k)
  | Both ks -> Both (List.map (wider w) ks)
  | k -> k

(* Is every value of the first kind also one of the second? *)
let rec within w a b =
  match a, b with
  | Nothing, _ -> true
  | Of a, Of b -> w.same a b || proves w depth a b
  | Count, (Count | Whole | Fraction) | Whole, (Whole | Fraction) | Fraction, Fraction | Character, Character | Boolean, Boolean -> true
  | Each a, Each b -> within w a b
  | Both a, Both b -> List.compare_lengths a b = 0 && List.for_all2 (within w) a b
  | Of _, _ -> (match plain w a with Of _ -> false | a -> within w a b)
  | _ -> false

let same_kind w a b = within w a b && within w b a

(* A kind for the values of both. *)
let rec join w a b =
  if within w a b then b
  else if within w b a then a
  else
    match plain w a, plain w b with
    | Each a, Each b -> Each (join w a b)
    | Both a, Both b when List.compare_lengths a b = 0 -> Both (List.map2 (join w) a b)
    | a, b -> if within w a b then b else if within w b a then a else raise No_answer

(* Certainly the same term. [poly] compares two polynomials, and [word] gives all
   that is known of a list. *)
let rec same_term w ~poly ~word a b =
  let same = same_term w ~poly ~word in
  let all xs ys = List.compare_lengths xs ys = 0 && List.for_all2 same xs ys in
  match a, b with
  | Poly p, Poly q | Letter p, Letter q -> poly p q
  | Truth (Some a), Truth (Some b) -> a = b
  | Parts a, Parts b | Chain a, Chain b -> all a b
  | Tag (s, a), Tag (t, b) -> s = t && same a b
  | Items a, Items b ->
    let item x y =
      match x, y with One x, One y -> same x y | Rest r, Rest s -> r.id = s.id | _ -> false
    in
    let a = word a and b = word b in
    List.compare_lengths a b = 0 && List.for_all2 item a b
  | Data a, Data b -> same_value a b
  | Known f, Known g -> same_function w f g
  | Unknown f, Unknown g -> f.number = g.number
  | Class (p, a), Class (q, b) -> w.same p q && same a b
  | Lambda (ps, body, s), Lambda (qs, body', s') ->
    (* Every name in it has the same value. *)
    let value s x =
      match List.assoc_opt x s.vars with
      | Some t -> Some t
      | None -> Option.map (fun f -> Known f) (s.outside { Ast.pos = body.pos; node = Name x })
    in
    ps = qs && Ast.same body body'
    && List.for_all
         (fun x ->
           List.mem x ps || (not (mentions x body))
           || match value s x, value s' x with Some a, Some b -> same a b | _ -> false)
         (names_in body)
  | _ -> false

let same_poly p q = Poly.is_zero (Poly.sub p q)

(* The same, apart from the variables of the law that they use. *)
let same_code w vars (ps, body, outside) (qs, body', outside') =
  let vars = List.map (fun x -> (x, Truth (Some true))) vars in
  let code ps body outside = Lambda (ps, body, { vars; outside }) in
  same_term w ~poly:same_poly ~word:Fun.id (code ps body outside) (code qs body' outside')

let rec same_given w a b =
  let all xs ys = List.compare_lengths xs ys = 0 && List.for_all2 (same_given w) xs ys in
  match a, b with
  | Any_of a, Any_of b -> same_kind w a b
  | Always a, Always b -> same_term w ~poly:same_poly ~word:Fun.id a b
  | Function (ps, body, vars, outside), Function (qs, body', vars', outside') ->
    same_code w (List.map fst vars) (ps, body, outside) (qs, body', outside')
    && List.map fst vars = List.map fst vars'
    && all (List.map snd vars) (List.map snd vars')
  | Composed a, Composed b -> all a b
  | _ -> false

(* The operations with a neutral element: fold(op, a, xs) is op(a, fold(op, e, xs)). *)
let neutral = function
  | "+" -> Some (Poly Poly.zero)
  | "*" -> Some (Poly (Poly.constant Q.one))
  | "and" -> Some (Truth (Some true))
  | "or" -> Some (Truth (Some false))
  | "cat" -> Some (Items [])
  | _ -> None

(* What stands for one value, when the law is used for a smaller one. *)
type variable = Of_number of int | Of_list of int | Of_function of int

(* If [assume] is true, the argument is known to have type a. [result] gets what
   the law gives. *)
let run_law ?(assume = false) ?(result = ignore) ?induction w { type_of; letter_of; integer; ask; surely_negative; quotient; inverse; unknown; member; either; substitute } a law arg =
  let assuming = ref assume in
  (* What is known by now about unknown lists: what they are, and how long. *)
  let shapes = Hashtbl.create 8 and lengths = Hashtbl.create 8 in
  let apart = ref [] in
  let splits = ref 0 in
  (* For induction: the results that are not computed, with their variables,
     the calls that were followed, and what equations say about variables. *)
  let results = ref [] and followed = ref [] and unfolds = ref 0 and surely = ref 0 in
  (* What the calls that were followed gave, and those that have not ended. *)
  let given = ref [] and active = ref [] in
  (* What functions that nothing is known about gave: which one, for what *)
  let answers = ref [] in
  (* Which of them may be asked now, for what *)
  let may_ask = ref (fun _ _ -> true) in
  (* Laws in the law, sub(t, p) for a function p that is made there: is p true for
     every t? Each is taken to be true in one case. In the other there is a
     value for which p is false. The last part says if it can say something new. *)
  let inner_laws = ref [] and examples = ref [] and supposed = ref [] in
  (* Parts of how much something is less than 0. What only says that a value has
     its type does not count. *)
  let gaps = ref [] and about_types = ref false in
  let below_zero = ref [] in  (* all that is less than 0 in this case *)
  let for_type ?(yes = true) f =
    let before = !about_types in
    about_types := yes;
    Fun.protect ~finally:(fun () -> about_types := before) f
  in
  let rewrites = ref [] and learning = ref false in
  (* Is this a law that is proven already? *)
  let trusted = ref false in
  let is_recursive = ref [] in
  let rewritten p = List.fold_left (fun p (i, e) -> Poly.substitute i e p) p (List.rev !rewrites) in
  (* p = 0 can give the value of a variable. From a smaller case of the law, that
     is one of the results that are not computed. *)
  let learn p =
    let solved i =
      match Poly.linear_in i p with
      | Some (a, b) -> (
        match Poly.to_constant a with
        | Some q when Q.sign q <> 0 -> Some (i, Poly.scale (Q.neg (Q.inv q)) b)
        | _ -> None)
      | None -> None
    in
    let result (_, _, t) = match t with Poly v -> Poly.to_variable v | _ -> None in
    let found =
      if !learning then List.find_map solved (List.filter_map result !results)
      else
        match Poly.terms p with
        | [ (_, _); ([ (i, 1) ], _) ] | [ ([ (i, 1) ], _) ]
          when induction <> None && Option.bind (solved i) (fun (_, b) -> Poly.to_constant b) <> None ->
          solved i
        | _ ->
          (* n = 2 * k + 1 is used for n, and not for k. *)
          let is_below i = match induction with Some { below; _ } -> i = below | None -> false in
          let suits i =
            (not (is_below i))
            && match solved i with
               | Some (_, b) -> (not (integer i)) || List.for_all (fun (_, q) -> Range.is_whole q) (Poly.terms b)
               | None -> false
          in
          Option.bind (List.find_opt suits (Poly.variables p)) solved
    in
    Option.iter
      (fun (i, e) ->
        rewrites := (i, e) :: !rewrites;
        if not !learning then substitute i e)
      found
  in
  (* The variables to solve for, and what must be zero. See [solution]. *)
  let solving = ref None in
  (* Are equal classes solved through equal members, or through the relation?
     Then a solution can be taken with the other sign too. *)
  let solve_by = ref `Members in
  let solves p =
    match !solving with
    | Some (unknowns, _) -> List.exists (fun i -> Poly.mentions i p) unknowns
    | None -> false
  in
  let rec known f =
    match w.constant f with
    | Some (`Num q) -> Poly (Poly.constant q)
    | Some (`Char c) -> Letter (Poly.constant (Q.of_int c))
    | Some (`Bool b) -> Truth (Some b)
    | Some (`Tuple fs) -> Parts (List.map known fs)
    | Some (`Chain fs) -> Chain (List.map known fs)
    | Some (`Fold (op, right)) -> Fold (known op, right)
    | Some `Empty -> Items []
    | Some (`Cells fs) -> Items (List.map (fun f -> One (known f)) fs)
    | Some (`Record ([ (s, get) ], None)) -> (
      match get () with Some g -> Tag (s, known g) | None -> Known f)
    | Some (`Class (q, x)) -> Class (q, known x)
    | _ -> Known f
  in
  let items = function Parts ts -> ts | t -> [ t ] in
  let pack = function [ t ] -> t | ts -> Parts ts in
  let poly = function Poly p -> p | _ -> raise No_answer in
  let difference a b =
    match a, b with
    | Letter a, Letter b -> Poly.sub a b
    | _ -> Poly.sub (poly a) (poly b)
  in
  let truth = function Truth b -> b | _ -> raise No_answer in
  let is_function = function
    | Lambda _ | Chain _ | Fold _ | Unknown _ -> true
    | Known f -> w.name f <> None || w.code f <> None || (match w.constant f with Some (`Fold _) -> true | _ -> false)
    | _ -> false
  in
  let some = function Some x -> x | None -> raise No_answer in
  (* The list with everything that is known by now. *)
  let rec word items =
    List.concat_map
      (function
        | Rest r as item -> (
          match Hashtbl.find_opt shapes r.id with Some items -> word items | None -> [ item ])
        | item -> [ item ])
      items
  in
  let list = function Items items -> word items | _ -> raise No_answer in
  (* The number of elements of an unknown list. *)
  let length r =
    match Hashtbl.find_opt lengths r.id with
    | Some n -> n
    | None ->
      let n = Poly.variable (some (member `Count [ Range.at_least 0 ])) in
      Hashtbl.replace lengths r.id n;
      n
  in
  let rec equal a b =
    match a, b with
    | Items a, Items b -> same_word (word a) (word b)
    | Poly p, Poly q | Letter p, Letter q -> zero (Poly.sub p q)
    | Truth (Some a), Truth (Some b) -> Some (a = b)
    | Truth _, Truth _ -> None
    | Parts a, Parts b ->
      if List.compare_lengths a b <> 0 then Some false
      else all (List.map2 (fun a b () -> equal a b) a b)
    | Tag (s, a), Tag (t, b) -> if s = t then equal a b else Some false
    | Data a, Data b -> Some (same_value a b)
    (* Equal members give equal classes. The value that this finds is tried. *)
    | Class (p, a), Class (q, b) when !solving <> None && !solve_by = `Members && w.same p q -> equal a b
    | Class (p, a), Class (q, b) when w.same p q -> (
      match w.constant p with
      | Some (`Quotient (_, r, true)) -> truth (apply (Known r) (Parts [ a; b ]))
      | _ -> raise No_answer)
    | Class _, (Poly _ | Letter _ | Truth _ | Parts _ | Tag _ | Items _ | Data _)
    | (Poly _ | Letter _ | Truth _ | Parts _ | Tag _ | Items _ | Data _), Class _ -> Some false
    (* Two kinds of values *)
    | ( (Poly _ | Letter _ | Truth _ | Parts _ | Tag _ | Items _ | Data _),
        (Poly _ | Letter _ | Truth _ | Parts _ | Tag _ | Items _ | Data _) ) ->
      Some false
    | _ -> raise No_answer
  and same_word a b =
    if not (spend ()) then raise No_answer;
    let is_one = function One _ -> true | Rest _ -> false in
    match a, b with
    | [], [] -> Some true
    | [], rest | rest, [] ->
      if List.exists is_one rest then Some false
      else
        let empty = function
          | Rest r -> if Hashtbl.mem shapes r.id then word [ Rest r ] = [] else split r = None
          | One _ -> false
        in
        Some (List.for_all empty rest)
    | One x :: a, One y :: b -> all [ (fun () -> equal x y); (fun () -> same_word (word a) (word b)) ]
    | Rest r :: a, Rest s :: b when r.id = s.id -> can_compare r; same_word a b
    | _ -> (
      match List.rev a, List.rev b, a, b with
      | One x :: a, One y :: b, _, _ ->
        all [ (fun () -> equal x y); (fun () -> same_word (word (List.rev a)) (word (List.rev b))) ]
      | Rest r :: a, Rest s :: b, _, _ when r.id = s.id ->
        can_compare r;
        same_word (List.rev a) (List.rev b)
      | _, _, Rest r :: _, One _ :: _ | _, _, One _ :: _, Rest r :: _ ->
        ignore (split r);
        same_word (word a) (word b)
      | _ ->
        List.iter (function Rest r -> can_compare r | One _ -> ()) (a @ b);
        learn_list a b)
  (* An unknown list is equal to another or it is not, and it stays so. *)
  and learn_list a b =
    let is_result r =
      List.exists (function _, _, Items [ Rest s ] -> r.id = s.id | _ -> false) !results
    in
    let same_items xs ys =
      List.equal
        (fun x y ->
          match x, y with
          | Rest r, Rest s -> r.id = s.id
          | One x, One y -> same_arg x y
          | _ -> false)
        (word xs) (word ys)
    in
    let known_apart (c, d) = (same_items a c && same_items b d) || (same_items a d && same_items b c) in
    let within r = List.exists (function Rest s -> r.id = s.id | One _ -> false) in
    let is r items =
      let same_length =
        match Hashtbl.find_opt lengths r.id with
        | Some n -> [ (Linear.Zero, Poly.sub n (length_of items)) ]
        | None -> []
      in
      Option.map
        (fun n ->
          if n = 0 then Hashtbl.replace shapes r.id items else apart := (a, b) :: !apart;
          n = 0)
        (either [ same_length; [] ])
    in
    match a, b with
    | _ when List.exists known_apart !apart -> Some false
    | [ Rest r ], items when is_result r && not (within r items) -> is r items
    | items, [ Rest r ] when is_result r && not (within r items) -> is r items
    | [ Rest r ], items when not (within r items) -> is r items
    | items, [ Rest r ] when not (within r items) -> is r items
    | _ -> None
  and length_of items =
    let count = function One _ -> Poly.constant Q.one | Rest r -> length r in
    List.fold_left (fun n item -> Poly.add n (count item)) Poly.zero items
  (* No answer if `=` may fail for the elements of this list. *)
  and can_compare r =
    let rec check fuel k =
      let rec simple : _ form -> unit = function
        | Number _ | Character _ | Exactly _ -> ()
        | All fs -> List.iter simple fs
        | Listed (_, e) when fuel > 0 -> check (fuel - 1) (Of e)
        | Listed _ | Maps _ | Some_ _ -> raise No_answer
      in
      match k with
      | Of e -> List.iter simple (some (forms w e))
      | Each k -> check fuel k
      | Both ks -> List.iter (check fuel) ks
      | Nothing | Count | Whole | Fraction | Character | Boolean -> ()
    in
    check 4 r.elements
  (* Is this unknown list empty, or what are its first element and the rest? *)
  and split r =
    incr splits;
    if !splits > max_splits || !solving <> None then raise No_answer;
    let one = Poly.constant Q.one in
    let empty, longer =
      match Hashtbl.find_opt lengths r.id with
      | Some n -> ([ (Linear.Zero, n) ], [ (Linear.Not_positive, Poly.sub one n) ])
      | None -> ([], [])
    in
    if some (either [ empty; longer ]) = 0 then begin
      Hashtbl.replace shapes r.id [];
      None
    end
    else begin
      let x = some_of r.elements and rest = new_rest r.elements in
      Option.iter
        (fun n -> Hashtbl.replace lengths rest.id (Poly.sub n one)) (Hashtbl.find_opt lengths r.id);
      Hashtbl.replace shapes r.id [ One x; Rest rest ];
      Some (x, [ Rest rest ])
    end
  (* Some value of this kind. *)
  and some_of = function
    | Nothing -> raise Ruled_out
    | Count -> Poly (Poly.variable (some (member `Count [ Range.at_least 0 ])))
    | Whole -> Poly (Poly.variable (some (member `Count [ Range.between ~whole:true None None ])))
    | Fraction -> Poly (Poly.variable (some (unknown ())))
    | Character -> Letter (Poly.variable (some (member `Count Range.scalar_values)))
    | Boolean -> Truth (Some (some (either [ []; [] ]) = 0))
    | Each k -> Items [ Rest (new_rest k) ]
    | Both ks -> Parts (List.map some_of ks)
    | Of t ->
      let number (kind, ranges) =
        Poly.variable (some (member (kind :> [ `Number of _ | `Character of _ | `Count ]) ranges))
      in
      let form =
        match some (forms w t) with
        | [] -> raise Ruled_out
        | [ f ] -> f
        | fs -> List.nth fs (some (either (List.map (fun _ -> []) fs)))
      in
      let x = term_of_form number form in
      let before = !assuming in
      assuming := true;
      Fun.protect ~finally:(fun () -> assuming := before) (fun () -> know t x);
      x
  (* The first element and the rest of a list. *)
  and uncons items =
    match word items with
    | [] -> None
    | One x :: rest -> Some (x, rest)
    | Rest r :: rest -> (
      match split r with Some (x, more) -> Some (x, more @ rest) | None -> uncons rest)
  and zero p =
    let p = rewritten p in
    match Poly.to_constant p, !solving with
    | Some q, _ -> Some (Q.sign q = 0)
    | None, Some (unknowns, equations) when solves p ->
      solving := Some (unknowns, p :: equations);
      Some true
    | None, _ ->
      let answer = ask `Zero p in
      if answer = Some true then learn p;
      answer
  and negative p =
    let p = rewritten p in
    match Poly.to_constant p with
    | Some q -> Some (Q.sign q < 0)
    | None ->
      if solves p then raise No_answer;
      let answer = ask `Negative p in
      if answer = Some true then below_zero := p :: !below_zero;
      if answer = Some true && not (!about_types || !assuming) then gaps := Poly.scale (Q.of_ints (-1) 4) p :: !gaps;
      answer
  (* No question is asked after the first that is false. *)
  and all = function
    | [] -> Some true
    | answer :: rest -> (
      match answer () with
      | Some false -> Some false
      | Some true -> all rest
      | None -> if all rest = Some false then Some false else None)
  and whole p =
    List.for_all
      (fun (m, q) -> Range.is_whole q && List.for_all (fun (i, _) -> integer i) m) (Poly.terms p)
  (* As in Builtins: the quotient and the rest, for a constant that is not 0. *)
  and divide p n =
    let p = rewritten p in
    let size = Q.abs n in
    let exact = Poly.scale (Q.inv size) p in
    let q =
      match Poly.to_constant exact with
      | Some q -> Poly.constant (Range.floor q)
      | None when whole exact -> exact
      | None -> (match quotient p size with Some q -> q | None -> raise No_answer)
    in
    ((if Q.sign n < 0 then Poly.neg q else q), Poly.sub p (Poly.scale size q))
  and eval scope (e : Ast.t) =
    if not (spend ()) then raise No_answer;
    if not (List.exists (fun (x, _) -> mentions x e) scope.vars) then
      match scope.outside e with Some f -> known f | None -> raise No_answer
    else
      match e.node with
      | Name x -> (match List.assoc x scope.vars with Later (e, scope) -> eval scope e | t -> t)
      | Defers (_, e) | Paren e | Infix (_, e) -> eval scope e
      | Tuple es -> pack (List.map (eval scope) es)
      | List es -> Items (List.map (fun e -> One (eval scope e)) es)
      | Fn (ps, body) -> Lambda (ps, body, scope)
      | Get ({ node = Map { pairs; default = None }; _ }, k) -> (
        (* An `if` whose condition is the same for all values. *)
        let branch b =
          List.find_map
            (fun ((k : Ast.t), v) -> if k.node = Ast.Bool b then Some v else None) pairs
        in
        let condition () =
          if not (List.memq k w.steps.shown) then eval scope k
          else begin
            suppose_true scope k;
            Truth (Some true)
          end
        in
        match pairs, condition () with
        | [ ({ node = Bool _; _ }, _); ({ node = Bool _; _ }, _) ], Truth (Some b) -> (
          match branch b with Some v -> eval scope v | None -> raise No_answer)
        | _ -> raise No_answer)
      | Get ({ node = Map { pairs; default }; _ }, k) ->
        let literal (k : Ast.t) =
          match (strip k).node with
          | (Num _ | Chr _ | Bool _ | Str _ | List []) as n -> (match n with Str "" -> Ast.List [] | n -> n)
          | _ -> raise No_answer
        in
        let keys = List.map (fun (k, _) -> literal k) pairs in
        if List.length (List.sort_uniq compare keys) < List.length keys then raise No_answer;
        let given = eval scope k in
        let rec look = function
          | [] -> eval scope (some default)
          | (k, v) :: rest -> (
            match scope.outside k with
            | None -> raise No_answer
            | Some k -> (
              match equal given (known k) with
              | Some true -> eval scope v
              | Some false -> look rest
              | None -> raise No_answer))
        in
        look pairs
      | Call (f, es) -> (
        let f = eval scope f in
        match f with
        | Known g when w.name g = Some "and" -> logic true (List.map (fun e () -> eval scope e) es)
        | Known g when w.name g = Some "or" -> logic false (List.map (fun e () -> eval scope e) es)
        | Known g when w.name g = Some "cat" ->
          (* What is left for later is done now. That can only end the run. *)
          let now (e : Ast.t) = match (strip e).node with Defer e -> eval scope e | _ -> eval scope e in
          apply f (pack (List.map now es))
        | _ -> apply f (pack (arguments scope f es)))
      | Let { items; body } when Ast.names_of_let items = [] ->
        List.iter
          (function
            | Ast.Claim (_, l, r) ->
              if (match w.steps.next with Some s -> s == l && not !learning | None -> false) then by_theorem scope l;
              claimed scope l (fun () -> equal (eval scope l) (eval scope r))
            | _ -> raise No_answer)
          items;
        eval scope body
      | _ -> raise No_answer
  (* An argument for a parameter written defer(x) may fail if x is not used. *)
  and arguments scope f es =
    let code =
      match f with
      | Lambda (ps, body, _) -> Some (ps, body)
      | Known g when not (calls_itself g) -> Option.map (fun (ps, body, _) -> (ps, body)) (w.code g)
      | _ -> None
    in
    match code with
    | Some (ps, body) when Ast.defers body && List.compare_lengths ps es = 0 ->
      List.map2 (fun e later -> if later then Later (e, scope) else eval scope e) es (Ast.deferred ps body)
    | _ -> List.map (eval scope) es
  (* A step thm(x, ...) needs no other proof than that (x, ...) is something the
     theorem is about. *)
  and by_theorem scope (e : Ast.t) =
    match theorem_called scope e with
    | Some (a, assumed) -> (
      match apply (Known a) (pack (List.map (eval scope) (match (strip e).node with Call (_, es) -> es | _ -> []))) with
      | Truth (Some true) -> Option.iter (fun used -> used ()) assumed; raise Step_holds
      | _ -> raise No_answer)
    | None -> ()
  and theorem_called scope (e : Ast.t) =
    match (strip e).node with
    | Call (f, _) -> (
      match (match eval scope f with Known f -> w.constant f | _ | (exception No_answer) -> None) with
      | Some (`Theorem (a, _, assumed)) -> Some (a, assumed)
      | _ -> None)
    | _ -> None
  (* A claim that is false is an error, so a law with it is only true where the
     claim is. What is known to be true, because it is proven, is used. *)
  and claimed scope step holds =
    let use () =
      match holds () with
      | Some false -> raise Ruled_out
      | _ | (exception (No_answer | Poly.Too_large)) -> ()
    in
    let learn () =
      let before = !assuming in
      assuming := true;
      Fun.protect ~finally:(fun () -> assuming := before) use
    in
    match w.steps.next with
    | _ when !trusted -> use ()
    | _ when List.memq step w.steps.shown -> learn ()
    | Some next when next == step ->
      if !learning then use () else if holds () <> Some true then raise No_answer;
      raise Step_holds
    | None when !learning -> use ()
    | _ ->
      if holds () <> Some true then raise No_answer;
      if theorem_called scope step <> None then suppose_true scope step
  (* `and` if [unit], and `or` if not. It stops at the first other answer. *)
  and logic unit = function
    | [] -> Truth (Some unit)
    | e :: rest -> (
      match truth (e ()) with
      | Some b when b <> unit -> Truth (Some b)
      | Some _ -> logic unit rest
      | None -> (
        match logic unit rest with Truth (Some b) when b <> unit -> Truth (Some b) | _ -> Truth None))
  and apply f arg =
    if not (spend ()) then raise No_answer;
    match f with
    | Lambda (ps, body, scope) -> enter ps body scope arg
    | Chain fs -> List.fold_left (fun x f -> apply f x) arg fs
    | Fold (op, right) -> (
      match arg with
      | Parts [] -> raise No_answer
      | Parts (x :: rest) when not right -> List.fold_left (fun acc a -> apply op (Parts [ acc; a ])) x rest
      | Parts xs ->
        let rec go = function [ x ] -> x | x :: rest -> let r = go rest in apply op (Parts [ x; r ]) | [] -> assert false in
        go xs
      | (Poly _ | Letter _ | Truth _) as x -> x
      | _ -> raise No_answer)
    (* x(op) is op(x), and x(op, a, b) is op(x, a, b), for a plain value x. *)
    | (Poly _ | Letter _ | Truth _ | Parts _) when is_function arg -> apply arg f
    | (Poly _ | Letter _ | Truth _ | Parts _) as x
      when (match arg with Parts (op :: _ :: _) -> is_function op | _ -> false) -> (
      match arg with
      | Parts (op :: args) -> apply op (pack (x :: args))
      | _ -> assert false)
    | Unknown f -> (
      (try is_member f.from arg with No_answer -> not_asked := true; raise No_answer);
      match List.find_opt (fun (n, x, _) -> n = f.number && same_arg x arg) !answers with
      | Some (_, _, y) -> y
      | None ->
        if not (!may_ask f.number arg) then raise No_answer;
        (* If the arguments are equal and that is not known, then more results
           are possible here than there are. *)
        let y = some_of (Of f.into) in
        answers := (f.number, arg, y) :: !answers;
        y)
    | Known f -> (
      let member a = is_member a arg in
      match w.constant f with
      | Some (`On (a, f)) -> member a; apply (Known f) arg
      | Some (`Inverse (s, op, e)) ->
        member s;
        let is y = Truth (equal (apply (Known op) (Parts [ arg; y ])) (known e)) in
        solution s [ is ]
      | Some (`Quotient _) -> (
        match arg with
        | Class (q, _) when w.same f q -> Truth (Some true)
        | Poly _ | Letter _ | Truth _ | Parts _ | Tag _ | Items _ | Data _ -> Truth (Some false)
        | _ -> raise No_answer)
      | Some (`Theorem (a, statement, assumed)) ->
        (* What is proven is true, and has no errors in it. What rests on an
           assumption is only used by a step thm(x), which lists it. *)
        if not !assuming then begin
          member a;
          if Option.is_none assumed then Truth (Some true) else apply (Known statement) arg
        end
        else begin
          (match apply (Known a) arg with
           | Truth (Some false) -> raise Ruled_out
           | _ | (exception (No_answer | Poly.Too_large)) -> ());
          apply (Known statement) arg
        end
      | Some (`Class_of q) -> Class (q, arg)
      | Some (`Lift (a, f)) -> apply (Known f) (representative a arg)
      | _ ->
      match belongs f arg with
      | Some b -> Truth (Some b)
      | None -> (
        match w.code f with
        | Some (ps, body, outside) -> (
          let follow () = enter ps body { vars = []; outside } arg in
          let remember args =
            let before = !active in
            active := f :: before;
            let t = Fun.protect ~finally:(fun () -> active := before) follow in
            given := (f, args, t) :: !given;
            t
          in
          match induction with
          | Some { proving = Some (Example _); _ } when calls_itself f ->
            incr unfolds;
            if !unfolds > max_unfolds then raise No_answer;
            follow ()
          | Some i when calls_itself f -> (
            let args = match ps with [ _ ] -> [ arg ] | _ -> items arg in
            if List.compare_lengths ps args <> 0 then raise No_answer;
            match without_following i f args follow with Some result -> result | None -> remember args)
          | _ -> follow ())
        | None -> (
          match w.name f, induction, items arg with
          | Some "lmap", Some i, [ g; l ] ->
            follows f [ g; l ];
            let item = function
              | One x -> One (apply g x)
              | Rest r ->
                let result () =
                  let more = new_rest (some (i.gives (given_of g) [ r.elements ])) in
                  Hashtbl.replace lengths more.id (length r);
                  Items [ Rest more ]
                in
                rest_of f [ g; Items [ Rest r ] ] result
            in
            Items (List.map item (list l))
          | Some "filter", Some i, [ g; l ] ->
            follows f [ g; l ];
            let item = function
              | One x -> if some (truth (apply g x)) then [ One x ] else []
              | Rest r ->
                let result () =
                  if i.gives (given_of g) [ r.elements ] <> Some Boolean then raise No_answer;
                  Items [ Rest (new_rest r.elements) ]
                in
                [ rest_of f [ g; Items [ Rest r ] ] result ]
            in
            Items (List.concat_map item (list l))
          | Some "fold", Some i, [ op; first; l ] ->
            follows f [ op; first; l ];
            let step acc = function
              | One x -> apply op (Parts [ acc; x ])
              | Rest r -> fold_rest i f op acc r
            in
            List.fold_left step first (list l)
          | Some name, _, args -> builtin name args
          | None, _, _ -> raise No_answer)))
    | Class (q, x) -> (
      match w.constant q with
      | Some (`Quotient (s, r, _)) ->
        logic true [ (fun () -> apply (Known s) arg); (fun () -> apply (Known r) (Parts [ x; arg ])) ]
      | _ -> raise No_answer)
    | _ -> raise No_answer
  (* This is known to be true, so there are no cases in which it is false. *)
  and suppose_true scope e =
    let before = !assuming and others = !supposed in
    assuming := true;
    supposed := [];
    Fun.protect ~finally:(fun () -> assuming := before; supposed := others) (fun () ->
        try_suppose true scope e;
        List.iter (fun fact -> ignore (either [ [ fact ] ])) (List.rev !supposed))
  and try_suppose yes scope e = try suppose yes scope e with No_answer | Poly.Too_large -> ()
  (* f(arg) is known to be [yes]. Inequalities in it are taken as they are, so
     that there are no cases in which they are false. They are kept in [supposed]. *)
  and suppose_call yes f arg =
    match f with
    | Lambda (ps, body, scope) -> suppose_body yes ps body scope arg
    | Known g -> (
      match w.constant g, w.code g with
      | Some (`Theorem (_, statement, _)), _ -> suppose_call yes (Known statement) arg
      | _, Some (ps, body, outside) when not (calls_itself g) -> suppose_body yes ps body { vars = []; outside } arg
      | _ -> suppose_value yes (apply f arg))
    | _ -> suppose_value yes (apply f arg)
  and suppose_body yes ps body scope arg =
    let args = match ps with [ _ ] -> [ arg ] | _ -> items arg in
    if List.compare_lengths ps args <> 0 then raise No_answer;
    suppose yes { scope with vars = List.combine ps args @ scope.vars } body
  and suppose_value yes = function
    | Truth (Some b) -> if b <> yes then raise Ruled_out
    | _ -> ()
  and suppose yes scope (e : Ast.t) =
    let e = strip e in
    match e.node with
    | Call (f, es) -> (
      let f = eval scope f in
      let args () = List.map (eval scope) es in
      let less a b =
        let p = rewritten (difference a b) in
        supposed := (if yes then (Linear.Negative, p) else (Not_positive, Poly.neg p)) :: !supposed
      in
      match (match f with Known g -> w.name g | _ -> None), es with
      | Some "not", [ e ] -> suppose (not yes) scope e
      | Some (("and" | "or") as op), _ when (op = "and") = yes -> List.iter (try_suppose yes scope) es
      | Some "<", [ _; _ ] -> (match args () with [ a; b ] -> less a b | _ -> ())
      | Some ">", [ _; _ ] -> (match args () with [ a; b ] -> less b a | _ -> ())
      (* There is no case in which it is false. *)
      | Some "sub", [ _; _ ] when yes -> (
        match args () with
        | [ t; Lambda _ as p ] -> law_holds t p
        | args -> suppose_value yes (apply f (pack args)))
      | None, _ -> suppose_call yes f (pack (args ()))
      | _ -> suppose_value yes (eval scope e))
    | _ -> suppose_value yes (eval scope e)
  and law_holds t p =
    match List.find_opt (fun (t', p', _, _) -> same_arg t t' && same_arg p p') !inner_laws with
    | Some (_, _, yes, _) -> if not yes then raise Ruled_out
    | None -> inner_laws := (t, p, true, not !about_types) :: !inner_laws
  (* Is p true for every value of type t? *)
  and for_all t p =
    match List.find_opt (fun (t', p', _, _) -> same_arg t t' && same_arg p p') !inner_laws with
    | Some (_, _, yes, _) -> yes
    | None ->
      let yes = some (either [ []; [] ]) = 0 in
      (* That an argument is in the domain follows from the rest. *)
      inner_laws := (t, p, yes, yes && not !about_types) :: !inner_laws;
      if not yes then begin
        let kind = match t with Known t -> Of t | _ -> raise No_answer in
        let example = some_of kind in
        examples := !examples @ [ example ];
        let holds =
          match for_type ~yes:false (fun () -> apply p example) with
          | Truth b -> b
          | _ | (exception (No_answer | Poly.Too_large)) -> None
        in
        if holds = Some true then raise Ruled_out
      end;
      yes
  (* No answer if this may be no value of type a. *)
  and is_member a arg =
    let equations = !solving in
    match for_type (fun () -> apply (Known a) arg) with
    | Truth (Some true) -> solving := equations
    | (exception No_answer) when equations <> None ->
      (* It is asked again when there is a solution. *)
      solving := equations
    (* The same if it was false because something was taken to be zero. *)
    | _ when equations <> None && !solving != equations -> solving := equations
    | _ -> raise No_answer
  (* What the function in lift(a, f) gets. *)
  and representative a arg =
    match w.constant a, w.view a, arg with
    | Some (`Quotient _), _, Class (_, x) -> x
    | Some (`Quotient _), _, _ -> raise No_answer
    | _, Product ts, Parts args when List.compare_lengths ts args = 0 ->
      Parts (List.map2 representative ts args)
    | _, Product _, _ -> raise No_answer
    | _ -> arg
  and follows f args = if not !learning then followed := (f, args) :: !followed
  (* What this function gives, if that was asked before. If not, it is [result]. *)
  and remembered f args result =
    let is (g, given, _) =
      same_function w f g && List.compare_lengths args given = 0 && List.for_all2 same_arg args given
    in
    match List.find_opt is !results with
    | Some (_, _, t) -> t
    | None ->
      let t = result () in
      results := (f, args, t) :: !results;
      t
  and rest_of f args result =
    match remembered f args result with Items [ item ] -> item | _ -> raise No_answer
  (* fold(op, acc, r) for an unknown list: a value of a kind that op does not
     lead out of. *)
  and fold_rest i f op acc r =
    let result first () =
      let rec closed_under tries k =
        let next = join w k (some (i.gives (given_of op) [ k; r.elements ])) in
        if within w next k then k
        else if tries = 0 then raise No_answer
        else closed_under (tries - 1) next
      in
      some_of (closed_under 3 (kind_of first))
    in
    let fold first = remembered f [ op; first; Items [ Rest r ] ] (result first) in
    match op with
    | Known g -> (
      match Option.bind (w.name g) neutral with
      | Some e -> apply op (Parts [ acc; fold e ])
      | None -> fold acc)
    | _ -> fold acc
  and same_arg a b = same_term w ~poly:(fun p q -> Poly.is_zero (rewritten (Poly.sub p q))) ~word a b
  and kind_of = function
    | Poly p -> if whole p then Whole else Fraction
    | Letter _ -> Character
    | Truth _ -> Boolean
    | Parts ts -> Both (List.map kind_of ts)
    | Thing t -> Of t
    | Unknown f -> Of f.its_type
    | Items items -> (
      let items = word items in
      let kind = function One t -> kind_of t | Rest r -> r.elements in
      let fits_in k = List.for_all (function One t -> fits t k | Rest r -> within w r.elements k) items in
      match List.find_map (function Rest r when fits_in r.elements -> Some r.elements | _ -> None) items with
      | Some k -> Each k
      | None -> Each (List.fold_left (fun k item -> join w k (kind item)) Nothing items))
    | _ -> raise No_answer
  (* [count]: say of a number that it is one of 0, 1, 2, ... if that is so *)
  and given_of ?(count = false) t =
    let given_of t = given_of ~count t in
    match t with
    | Known _ -> Always t
    | Lambda (ps, body, scope) ->
      let used = List.filter (fun (x, _) -> mentions x body) scope.vars in
      Function (ps, body, List.map (fun (x, t) -> (x, given_of t)) used, scope.outside)
    | Chain ts -> Composed (List.map given_of ts)
    | Poly _ when count && closed t = None && fits t Count -> Any_of Count
    | t -> if closed t <> None then Always t else Any_of (kind_of t)
  and generic = function
    | Any_of k -> some_of k
    | Always t -> t
    | Function (ps, body, vars, outside) ->
      Lambda (ps, body, { vars = List.map (fun (x, g) -> (x, generic g)) vars; outside })
    | Composed gs -> Chain (List.map generic gs)
  (* Is it certainly a value of this kind? *)
  and fits t k =
    match t, k with
    | Poly p, Count -> whole p && surely_negative (rewritten (Poly.sub (Poly.neg p) (Poly.constant Q.one)))
    | Poly p, Whole -> whole p
    | Poly _, Fraction | Letter _, Character | Truth _, Boolean -> true
    | Parts ts, Both ks -> List.compare_lengths ts ks = 0 && List.for_all2 fits ts ks
    | Items items, Each k ->
      List.for_all (function One t -> fits t k | Rest r -> within w r.elements k) (word items)
    | Thing t, k -> within w (Of t) k
    | Unknown f, k -> within w (Of f.its_type) k
    | t, Of a -> (
      match apply (Known a) t with
      | Truth (Some true) -> true
      | _ | (exception No_answer) -> false)
    | _ -> false
  and fits_given t g =
    match t, g with
    | t, Any_of k -> fits t k
    | t, Always t' -> same_arg t t'
    | Lambda (ps, body, s), Function (qs, body', vars, outside) ->
      same_code w (List.map fst vars) (ps, body, s.outside) (qs, body', outside)
      && List.for_all (fun (x, _) -> List.mem_assoc x vars || not (mentions x body)) s.vars
      && List.for_all
           (fun (x, g) -> match List.assoc_opt x s.vars with Some t -> fits_given t g | None -> false) vars
    | Chain ts, Composed gs -> List.compare_lengths ts gs = 0 && List.for_all2 fits_given ts gs
    | _ -> false
  and calls_itself f =
    match List.find_opt (fun (g, _) -> w.same f g) !is_recursive with
    | Some (_, yes) -> yes
    | None ->
      let yes = recursive w f in
      is_recursive := (f, yes) :: !is_recursive;
      yes
  (* What a recursive function gives, if its result is known already or need not
     be: for arguments below n, and inside a call of the same function. *)
  and without_following i f args follow =
    let known (g, given, _) =
      same_function w f g && List.compare_lengths args given = 0 && List.for_all2 same_arg args given
    in
    let lemma j givens =
      match i.proving with
      | Some (Result (g, k, expected, low, kind)) when same_function w f g ->
        if j = k && List.for_all2 fits_given args expected && is_below i (List.nth args j) then Some (low, kind)
        else None
      | _ -> i.lemma f j givens
    in
    (* What is known already is about calls, not about what they lead to. *)
    let all_opaque = !learning || (i.proving = None && not i.smaller_cases) in
    (* Even that calls odd, which calls even, is followed until it calls even. *)
    let alone = i.proving <> None || all_opaque || leads_to w f (called w f) || leads_to w f (called w law) in
    let within = i.proving <> None || all_opaque || List.exists (w.same f) !active in
    let can_shrink = function
      | Poly p as arg ->
        Poly.to_constant p = None && surely_whole p && (within || (i.list = None && is_below i arg))
      | Items items as arg ->
        List.exists (function Rest _ -> true | One _ -> false) (word items)
        && (within || (i.list <> None && is_below i arg))
      | _ -> false
    in
    let at givens j arg =
      if not (can_shrink arg) then None
      else
        match lemma j givens with
        | Some (low, kind)
          when negative (Poly.sub (size arg) (Poly.constant low)) = Some false -> Some kind
        | _ -> None
    in
    match List.find_opt known (!results @ !given) with
    | Some (_, _, t) -> Some t
    | None -> (
      let found =
        if (not alone) || List.for_all (fun a -> closed a <> None) args then None
        else
          match List.map given_of args with
          | givens ->
            (* That the others are never below 0 can be needed for a function that is
               only about 0, 1, 2, ... To ask that is work too, so not before. *)
            let with_counts j =
              List.mapi (fun k (arg, given) -> if j = k then given else given_of ~count:true arg) (List.combine args givens)
            in
            let rec look j = function
              | [] -> None
              | a :: rest -> (
                match at givens j a with
                | None when !not_asked -> (
                  let counts = with_counts j in
                  match if List.for_all2 (same_given w) givens counts then None else at counts j a with
                  | None -> look (j + 1) rest
                  | r -> r)
                | None -> look (j + 1) rest
                | r -> r)
            in
            look 0 args
          | exception No_answer -> None
      in
      match found with
      | Some kind ->
        let t =
          match if i.proving = None then followed_surely f args follow else None with
          | Some t -> t
          | None -> some_of kind
        in
        results := (f, args, t) :: !results;
        Some t
      | None ->
        incr unfolds;
        if !unfolds > max_unfolds then raise No_answer;
        follows f args;
        None)
  (* What this call gives if there is only one way that it can go, as for
     v2((4 * n) + 2). [follow] goes one call further, which ends in the same way,
     or in a call with a result that is not known. *)
  and followed_surely f args follow =
    if (not !ahead) || !surely >= max_certain then None
    else begin
      let before = !certain in
      certain := true;
      incr surely;
      let t =
        Fun.protect ~finally:(fun () -> certain := before; decr surely)
          (fun () -> try Some (follow ()) with Uncertain | No_answer -> None)
      in
      if t <> None then follows f args;
      t
    end
  (* What gets smaller: a number, or the length of a list. *)
  and size = function
    | Poly p -> p
    | Items items -> length_of (word items)
    | _ -> raise No_answer
  and is_below i = function
    | (Poly _ | Items _) as t -> surely_negative (rewritten (Poly.sub (size t) (Poly.variable i.below)))
    | _ -> false
  and enter ps body scope arg =
    let args = match ps with [ _ ] -> [ arg ] | _ -> items arg in
    if List.compare_lengths ps args <> 0 then raise No_answer;
    eval { scope with vars = List.combine ps args @ scope.vars } body
  (* Is it a value of this type? No answer if f is not a type, or if it is not
     clear from the types of the variables. *)
  and belongs t arg =
    match w.view t, arg with
    | Prim "Number", Poly _ -> Some true
    | Arrow (a, b), Unknown f when w.same a f.from && w.same b f.into -> Some true
    | Arrow (a, b), Lambda (ps, body, scope) ->
      (* f gives a b for every a. *)
      let x = "result" in
      let member = Ast.{ pos = body.pos; node = Call ({ pos = body.pos; node = Name x }, [ body ]) } in
      if List.mem x (names_in body) then raise No_answer;
      Some (for_all (Known a) (Lambda (ps, member, { scope with vars = (x, Known b) :: scope.vars })))
    | Arrow _, Known f when w.constant f = None && not (calls_itself f) -> (
      match w.code f with
      | Some (ps, body, outside) -> belongs t (Lambda (ps, body, { vars = []; outside }))
      | None -> None)
    | Elem e, Items items ->
      let one = function
        | One x -> fun () -> (match apply (Known e) x with Truth b -> b | _ -> raise No_answer)
        | Rest r -> (
          fun () ->
            match r.elements with
            | Of t -> if proves w depth t e then Some true else raise No_answer
            | Nothing -> Some true
            | k -> (
              match apply (Known e) (some_of k) with
              | Truth (Some true) | (exception Ruled_out) -> Some true
              | _ -> raise No_answer))
      in
      all (List.map one (word items))
    | (Prim _ | Product _), Items _ -> Some false
    | Elem _, (Parts _ | Truth _) -> Some false
    | Prim "Number", (Parts _ | Truth _) -> Some false
    | Prim "Integer", Poly p -> is_whole p
    | Prim "Integer", (Parts _ | Truth _) -> Some false
    | Prim "Char", (Poly _ | Parts _ | Truth _) -> Some false
    | Prim p, Letter _ -> Some (p = "Char")
    | (Elem _ | Product _), Letter _ -> Some false
    | (Prim ("Number" | "Integer" | "Char" | "Theory") | Elem _ | Product _), Tag _ -> Some false
    | Prim "Tagged", Tag _ -> Some true
    | (Prim ("Tagged" | "Theory") | Elem _ | Product _), Poly _ -> Some false
    | Table (entries, default), _ when List.compare_length_with entries max_cases <= 0 -> (
      match belongs_by_type t arg with
      | Some b -> Some b
      | None ->
        let rec look = function
          | [] -> Some default
          | (v, b) :: rest -> (
            match is_value arg v with
            | Some true -> Some b
            | Some false -> look rest
            | None -> None)
        in
        look entries)
    | Product ts, Parts args ->
      if List.compare_lengths ts args <> 0 then Some false
      else
        let one t arg () = match apply (Known t) arg with Truth b -> b | _ -> raise No_answer in
        all (List.map2 one ts args)
    | _ -> belongs_by_type t arg
  and is_value arg (v : Value.t) =
    match arg, v with
    | Poly p, Num q -> zero (Poly.sub p (Poly.constant q))
    | Truth b, Bool c -> Option.map (( = ) c) b
    | Parts args, Tuple vs when List.compare_lengths args vs = 0 ->
      all (List.map2 (fun a v () -> is_value a v) args vs)
    | (Poly _ | Truth _ | Parts _), _ -> Some false
    | (Letter _ | Tag _ | Items _ | Data _), _ -> equal arg (term_of_value v)
    | _ -> raise No_answer
  and belongs_by_type t arg =
    let by_variable type_of p =
      match Poly.to_variable p, Poly.to_constant p with
      | Some i, _
        when (not !assuming)
             && (match type_of i with Some u -> proves w depth u t | None -> false) -> Some true
      | _, Some _ when w.name t = None -> Option.bind (closed arg) (holds w t)
      | _ -> None
    in
    match arg with
    | Poly p -> by_variable type_of p
    | Letter p -> by_variable letter_of p
    | Thing u when proves w depth u t -> Some true
    | Unknown f when (not !assuming) && proves w depth f.its_type t -> Some true
    | Items items -> (
      match word items with
      | [ Rest { whole = Some u; _ } ] when (not !assuming) && proves w depth u t -> Some true
      | items -> if w.name t = None then None else Option.bind (closed (Items items)) (holds w t))
    | Tag _ | Data _ -> Option.bind (closed arg) (holds w t)
    | _ -> None
  (* A value of type t that meets the conditions, and is in [also]. The
     conditions that are equations are solved, as in x + y = 0, which gives
     y = -x. Then the value is tried. No answer if this finds none. Two classes
     are equal if their members are, or else if these are related. *)
  and solution ?also t conditions =
    if !solving <> None then raise No_answer;
    let rec first = function
      | [] -> raise No_answer
      | way :: more -> (
        solve_by := way;
        match Fun.protect ~finally:(fun () -> solve_by := `Members) (fun () -> solution_with ?also t conditions) with
        | y -> y
        | exception No_answer -> first more)
    in
    first (if w.cover t = None then [ `Members ] else [ `Members; `Relation; `Other_sign ])
  and solution_with ?(also = []) t conditions =
    let new_ () = match unknown () with Some i -> i | None -> raise No_answer in
    let unknowns = ref [] in
    let number _ = let i = new_ () in unknowns := i :: !unknowns; Poly.variable i in
    (* The set with quotients that a type such as diff(S / r, {c}) is a part of *)
    let quotient_in t =
      match w.code t with
      | Some (_, body, outside) ->
        List.find_map
          (fun (x, yes) ->
            match outside { Ast.pos = body.pos; node = Name x } with
            | Some u when yes && w.cover u <> None -> Some u
            | _ -> None)
          (Option.value (asks body) ~default:[])
      | None -> None
    in
    let rec some_value t =
      match w.constant t, w.view t with
      | Some (`Quotient (s, _, _)), _ -> Class (t, some_value s)
      | _, Product ts when w.cover t <> None -> Parts (List.map some_value ts)
      | _ when w.cover t <> None -> some_value (some (quotient_in t))
      | _ -> term_of_form number (form w t)
    in
    let y = some_value t in
    let is_true = function Truth (Some true) -> true | _ -> false in
    (* A class that was made here is one only if its member is in the set. *)
    let rec is_member t y = are_classes y && is_true (apply (Known t) y)
    and are_classes = function
      | Class (q, x) -> (match w.constant q with Some (`Quotient (s, _, _)) -> is_member s x | _ -> false)
      | Parts ys -> List.for_all are_classes ys
      | _ -> true
    in
    let equations =
      solving := Some (!unknowns, []);
      Fun.protect ~finally:(fun () -> solving := None) (fun () ->
          if not (List.for_all (fun holds -> is_true (holds y)) conditions) then raise No_answer;
          match !solving with Some (_, equations) -> List.rev equations | None -> [])
    in
    let rec put i e = function
      | Poly p -> Poly (Poly.substitute i e p)
      | Letter p -> Letter (Poly.substitute i e p)
      | Parts ts -> Parts (List.map (put i e) ts)
      | Tag (s, t) -> Tag (s, put i e t)
      | Class (q, t) -> Class (q, put i e t)
      | Items items ->
        Items (List.map (function One t -> One (put i e t) | rest -> rest) (word items))
      | t -> t
    in
    let rec solve y left = function
      | [] ->
        (* Any value will do. A pair such as (0, 1) can stand for 0 / 1, and (0, 0) not. *)
        let free = if !solve_by = `Members then Poly.zero else Poly.constant Q.one in
        List.fold_left (fun y i -> put i free y) y left
      | p :: rest -> (
        let candidates =
          List.filter_map
            (fun i ->
              match Poly.linear_in i p with
              | Some (a, b)
                when not (Poly.is_zero a || List.exists (fun j -> Poly.mentions j a) left) ->
                Some (i, a, b)
              | _ -> None)
            left
        in
        let constant (_, a, _) = Poly.to_constant a <> None in
        (* a * i + b * j = 0 has the solution i = b, j = -a, without a division. *)
        let pair =
          match candidates with
          | [ (i, a, _); (j, b, _) ]
            when !solve_by <> `Members
                 && Poly.is_zero (Poly.sub p (Poly.add (Poly.mul a (Poly.variable i)) (Poly.mul b (Poly.variable j)))) ->
            (* Of the two signs, the one that suits a denominator, which comes last *)
            if Q.sign (snd (Ideal.leading b)) > 0 = (!solve_by = `Relation) then Some [ (i, b); (j, Poly.neg a) ]
            else Some [ (i, Poly.neg b); (j, a) ]
          | _ -> None
        in
        match pair, List.find_opt constant candidates, candidates with
        | Some values, _, _ ->
          solve
            (List.fold_left (fun y (i, e) -> put i e y) y values)
            (List.filter (fun i -> not (List.mem_assoc i values)) left)
            (List.map (fun p -> List.fold_left (fun p (i, e) -> Poly.substitute i e p) p values) rest)
        | None, Some c, _ | None, None, c :: _ -> (
          let i, a, b = c in
          match zero a with
          | Some true -> solve y left (b :: rest)
          | Some false ->
            let e = Poly.neg (over b a) in
            solve (put i e y)
              (List.filter (( <> ) i) left)
              (List.map (Poly.substitute i e) rest)
          | None -> raise No_answer)
        | None, None, [] ->
          if List.exists (fun i -> Poly.mentions i p) left || zero p <> Some true then
            raise No_answer;
          solve y left rest)
    in
    let y = solve y !unknowns equations in
    let rec characters = function
      | Letter p -> is_code p
      | Parts ts -> List.iter characters ts
      | Tag (_, t) | Class (_, t) -> characters t
      | Items items -> List.iter (function One t -> characters t | Rest _ -> ()) items
      | _ -> ()
    in
    characters y;
    if not (is_member t y && List.for_all (fun holds -> is_true (holds y)) (List.map apply also @ conditions)) then
      raise No_answer;
    y
  (* a / b, for a b that is known not to be 0. *)
  and over a b =
    match Poly.to_constant b with
    | Some q -> Poly.scale (Q.inv q) a
    | None -> (match inverse b with Some v -> Poly.mul a v | None -> raise No_answer)
  (* No answer if p may be the code of no character. *)
  and is_code p =
    let at_least n = negative (Poly.sub p (Poly.constant (Q.of_int n))) = Some false in
    let at_most n = negative (Poly.sub (Poly.constant (Q.of_int n)) p) = Some false in
    let inside = function
      | Range.In { lo = Some (l, _); hi = Some (h, _); _ } -> at_least (Q.to_int l) && at_most (Q.to_int h)
      | _ -> false
    in
    if not (is_whole p = Some true && List.exists inside Range.scalar_values) then raise No_answer
  and is_whole p = if whole p then Some true else zero (snd (divide p Q.one))
  (* Also n / 2, where n is known to be even. Nothing is asked about a variable
     that may be a fraction. *)
  and surely_whole p = whole p || (List.for_all integer (Poly.variables p) && is_whole p = Some true)
  and builtin name args =
    match name, args with
    | "+", _ -> Poly (List.fold_left (fun a t -> Poly.add a (poly t)) Poly.zero args)
    | "*", _ -> Poly (List.fold_left (fun a t -> Poly.mul a (poly t)) (Poly.constant Q.one) args)
    | "-", [ a; b ] -> Poly (difference a b)
    (* -(x, a, b) is -(-(x, a), b), and the same for / *)
    | ("-" | "/"), x :: (_ :: _ :: _ as rest) -> List.fold_left (fun acc y -> builtin name [ acc; y ]) x rest
    | "/", [ a; b ] -> (
      match zero (poly b) with
      | Some false -> Poly (over (poly a) (poly b))
      | _ -> raise No_answer)
    | "inter", _ :: _ -> Meet args
    | "foldl", [ op ] -> Fold (op, false)
    | "foldr", [ op ] -> Fold (op, true)
    | "sub", [ a; Known b ] when w.view b = Table ([], false) ->
      let types, conditions =
        List.partition (function Known _ -> true | _ -> false) (match a with Meet ts -> ts | t -> [ t ])
      in
      (match types with
       | Known t :: more -> ignore (solution ~also:more t (List.map apply conditions))
       | _ -> raise No_answer);
      Truth (Some false)
    | "sub", [ t; Lambda _ as p ] -> Truth (Some (for_all t p))
    | ("div" | "mod" | "divmod"), [ a; b ] -> (
      match Poly.to_constant (poly b) with
      | Some n when Q.sign n <> 0 ->
        let q, r = divide (poly a) n in
        if name = "div" then Poly q else if name = "mod" then Poly r else Parts [ Poly q; Poly r ]
      | _ -> raise No_answer)
    | "neg", [ a ] -> Poly (Poly.neg (poly a))
    | "abs", [ a ] -> (
      match negative (poly a) with
      | Some b -> if b then Poly (Poly.neg (poly a)) else a
      | None -> raise No_answer)
    | "code", [ Letter p ] -> Poly p
    | "char", [ a ] -> is_code (poly a); Letter (poly a)
    | "succ", [ a ] -> Poly (Poly.add (poly a) (Poly.constant Q.one))
    | "pred", [ a ] -> Poly (Poly.sub (poly a) (Poly.constant Q.one))
    | "=", a :: (_ :: _ as rest) -> Truth (all (List.map (fun b () -> equal a b) rest))
    | "≠", [ a; b ] -> Truth (Option.map not (equal a b))
    | "≠", (_ :: _ :: _ :: _ as vs) ->
      let rs = List.map (fun (x, y) -> Option.map not (equal x y)) (Ast.ordered_pairs vs) in
      Truth (if List.mem (Some false) rs then Some false else if List.for_all (( = ) (Some true)) rs then Some true else None)
    | "<", [ a; b ] -> Truth (negative (difference a b))
    | ">", [ a; b ] -> Truth (negative (difference b a))
    | ("<" | ">"), a :: (b :: _ :: _ as rest) ->
      logic true [ (fun () -> builtin name [ a; b ]); (fun () -> builtin name rest) ]
    | "and", _ -> logic true (List.map (fun t () -> t) args)
    | "or", _ -> logic false (List.map (fun t () -> t) args)
    | "not", [ a ] -> Truth (Option.map not (truth a))
    | "has", [ t; a ] -> Truth (truth (apply t a))
    | "id", _ -> pack args
    | "fst", [ a; _ ] -> a
    | "snd", [ _; b ] -> b
    | "swap", [ a; b ] -> Parts [ b; a ]
    | "cat", _ -> Items (List.concat_map list args)
    | "head", [ l ] -> fst (some (uncons (list l)))
    | "tail", [ l ] -> Items (snd (some (uncons (list l))))
    | "len", [ l ] -> Poly (length_of (list l))
    | "lmap", [ f; l ] -> Items (List.map (fun x -> One (apply f x)) (cells l))
    | "filter", [ f; l ] ->
      Items (List.filter_map (fun x -> if some (truth (apply f x)) then Some (One x) else None) (cells l))
    | "fold", [ op; first; l ] -> List.fold_left (fun acc x -> apply op (Parts [ acc; x ])) first (cells l)
    | "take", [ n; l ] -> Items (fst (first (poly n) l))
    | "split", [ l; n ] ->
      let before, after = first (poly n) l in
      Parts [ Items before; Items after ]
    | _ -> raise No_answer
  (* The elements of a list. No answer if some of them are not known. *)
  and cells l = List.map (function One x -> x | Rest _ -> raise No_answer) (list l)
  (* The first n elements, and the rest. *)
  and first n l =
    let n = some (Poly.to_constant n) in
    if not (Range.is_whole n) || Q.sign n < 0 then raise No_answer;
    let rec go n items =
      if Q.sign n = 0 then ([], items)
      else
        match uncons items with
        | Some (x, rest) -> let some_, rest = go (Q.sub n Q.one) rest in (One x :: some_, rest)
        | None -> ([], [])
    in
    go n (list l)
  (* What is not clear about the argument is left out. *)
  and know t arg =
    match w.view t, arg with
    | Product ts, Parts args when List.compare_lengths ts args = 0 -> List.iter2 know ts args
    | _, Thing _ -> ()
    | _ -> (
      match apply (Known t) arg with
      | Truth (Some false) -> raise Ruled_out
      | _ | (exception (No_answer | Poly.Too_large)) -> ())
  in
  let start r =
    Option.iter (fun i -> Hashtbl.replace lengths r.id (Poly.variable i.below)) induction
  in
  (match induction with Some { list = Some r; _ } -> start r | _ -> ());
  if assume then know a arg;
  assuming := false;
  let is_true t arg =
    match apply (Known t) arg with
    | Truth (Some true) -> true
    | _ | (exception (No_answer | Poly.Too_large)) -> false
  in
  let answer_once () =
    unfolds := 0;
    match apply (Known law) arg with
    | Truth b as t -> result t; b
    | t -> result t; None
    | exception Step_holds -> Some true
    | exception (No_answer | Poly.Too_large) -> None
  in
  (* The laws in the law that are true, for the values that functions were asked
     for. If that says too little, also for how much an example fails by: if
     |a - b| > d, then something nearer to both than a part of the difference
     shows that they are apart. *)
  let use_inner_laws () =
    let asked = List.rev_map (fun (_, x, _) -> x) !answers in
    let add xs x = if List.exists (same_arg x) xs then xs else xs @ [ x ] in
    let asked = List.fold_left add [] (List.concat_map items (!examples @ asked)) in
    let gaps = List.fold_left add [] (List.filteri (fun i _ -> i < 2) !gaps |> List.map (fun p -> Poly p)) in
    let is_gap x = List.exists (same_arg x) gaps in
    let values = List.filteri (fun i _ -> i < max_asked) asked in
    let first = List.concat_map items !examples in
    let is_first x = List.exists (same_arg x) first in
    let use used values (t, p, _, is_useful) =
      let rec choices = function
        | [] -> [ [] ]
        | t :: ts ->
          let rest = choices ts in
          let is_one x = for_type (fun () -> is_true t x) in
          List.concat_map (fun x -> if is_one x then List.map (List.cons x) rest else []) values
      in
      match t with
      | Known t when is_useful ->
        let use_for xs = try suppose_call true p (pack xs) with No_answer | Poly.Too_large -> () in
        let parts = match w.view t with Product ts -> ts | _ -> [ t ] in
        List.iter use_for (List.filter (fun xs -> not (used xs)) (choices parts))
      | _ -> ()
    in
    (* First what is about the same numbers as something that is known already,
       and what is short: with fewer conditions it is easier to see that they
       cannot hold together. Many of the long ones follow from these. *)
    let learn () =
      let known = List.map Poly.variables !below_zero in
      let without xs ys = List.length (List.filter (fun i -> not (List.mem i ys)) xs) in
      let far (_, p) =
        let here = Poly.variables p in
        let from vars = without here vars + without vars here in
        (List.fold_left (fun n vars -> min n (from vars)) max_int known, List.length (Poly.terms p))
      in
      let same (r, p) (r', q) = r = r' && Poly.is_zero (Poly.sub p q) in
      let once = List.fold_left (fun all fact -> if List.exists (same fact) all then all else fact :: all) [] (List.rev !supposed) in
      supposed := [];
      let is_new (r, p) =
        let lead q = snd (Poly.leading q) in
        let follows q =
          let c = Q.div (lead p) (lead q) in
          Q.sign c > 0 && Poly.is_zero (Poly.sub p (Poly.scale c q))
        in
        match Poly.to_constant p with
        | Some q -> Q.sign q > 0 || (r = Linear.Negative && Q.sign q = 0)
        | None -> not (List.exists follows !below_zero)
      in
      List.rev_map (fun fact -> (far fact, fact)) (List.filter (fun fact -> is_new fact) once)
      |> List.stable_sort (fun (a, _) (b, _) -> compare a b)
      |> List.iter (fun (_, fact) -> ignore (either [ [ fact ] ]))
    in
    (* Results that are not known yet would only make the question larger. *)
    let known f x = List.exists (fun (n, y, _) -> n = f && same_arg x y) !answers in
    Fun.protect ~finally:(fun () -> may_ask := (fun _ _ -> true)) (fun () ->
        may_ask := known;
        (* The examples alone are often enough. *)
        List.iter (use (fun _ -> false) (List.filter is_first values)) !inner_laws;
        learn ();
        List.iter (use (List.for_all is_first) values) !inner_laws;
        learn ();
        if gaps <> [] then begin
          may_ask := (fun f x -> is_gap x || known f x);
          List.iter
            (use (fun xs -> (values <> [] && List.for_all is_gap xs) || not (List.exists is_gap xs)) (values @ gaps))
            !inner_laws;
          learn ()
        end)
  in
  let answer () =
    match answer_once () with
    | Some true -> Some true
    | r when not (List.exists (fun (_, _, _, is_useful) -> is_useful) !inner_laws) -> r
    | _ -> use_inner_laws (); answer_once ()
  in
  (* The law for something smaller: a call that was followed has variables of
     the law as arguments, and a smaller call has these values in their place. *)
  let variable = function
    | Poly p | Letter p -> Option.map (fun v -> Of_number v) (Poly.to_variable p)
    | Items [ Rest r ] -> Some (Of_list r.id)
    | Unknown f -> Some (Of_function f.number)
    | _ -> None
  in
  let rec replace values t =
    match t with
    | Parts ts -> Parts (List.map (replace values) ts)
    | t -> (
      match Option.bind (variable t) (fun v -> List.assoc_opt v values), t with
      | Some (Poly _ as t'), Poly _ | Some (Letter _ as t'), Letter _ | Some (Items _ as t'), Items _ | Some t', Unknown _ -> t'
      | _ -> t)
  in
  let rec variables = function
    | Parts ts -> List.concat_map variables ts
    | t -> Option.to_list (variable t)
  in
  let smaller ?(complete = false) i =
    let below = match i.list with Some r -> Of_list r.id | None -> Of_number i.below in
    let instance args given =
      let rec put values a b =
        match values, a, b with
        | Some _, Parts xs, Parts ys when List.compare_lengths xs ys = 0 -> List.fold_left2 put values xs ys
        | Some vs, (Poly _ | Letter _ | Items _), (Poly _ | Letter _ | Items _) -> (
          match variable a with
          | Some v when not (List.mem_assoc v vs) -> Some ((v, b) :: vs)
          | Some v when same_arg (List.assoc v vs) b -> values
          | Some _ -> None
          | None -> values)
        | _ -> values
      in
      Option.map (fun values -> (values, replace values arg)) (List.fold_left2 put (Some []) args given)
    in
    let next =
      match i.list with
      | None -> Some (Poly (Poly.sub (Poly.variable i.below) (Poly.constant Q.one)))
      | Some r -> (match word [ Rest r ] with One _ :: rest -> Some (Items rest) | _ -> None)
    in
    let first =
      match next with Some t -> [ ([ (below, t) ], replace [ (below, t) ] arg) ] | None -> []
    in
    let one =
      List.concat_map
        (fun (f, given, _) ->
          List.filter_map (fun (g, args) -> if same_function w f g then instance args given else None) !followed)
        (List.rev !results)
    in
    (* If no call has all variables, as in d(x, z) ≤ d(x, y) + d(y, z), two of
       them say together what the values are. *)
    let is_function = function Of_function _ -> true | _ -> false in
    let all = List.filter (fun v -> not (is_function v)) (List.sort_uniq compare (variables arg)) in
    let has_all (values, _) = List.for_all (fun v -> List.mem_assoc v values) all in
    let together (a, _) (b, _) =
      let agrees (v, t) = match List.assoc_opt v a with Some t' -> same_arg t t' | None -> true in
      let more = List.filter (fun (v, _) -> not (List.mem_assoc v a)) b in
      let values = more @ a in
      if more <> [] && List.for_all agrees b && has_all (values, ()) then Some (values, replace values arg) else None
    in
    let two =
      if List.exists has_all one then [] else List.concat_map (fun a -> List.filter_map (together a) one) one
    in
    (* First those that make most of the calls in the law one that is known. *)
    let known_calls (values, _) =
      let is_known (g, args) =
        let args = List.map (replace values) args in
        List.exists
          (fun (f, given, _) ->
            same_function w f g && List.compare_lengths args given = 0 && List.for_all2 same_arg args given)
          !results
      in
      List.length (List.filter is_known !followed)
    in
    (if complete then
       let counted = List.map (fun v -> (known_calls v, v)) in
       let all = counted (List.filter has_all (two @ one)) in
       (* With only n smaller: if that is as good, the others stay as they are. *)
       let better (n, _) = List.for_all (fun (m, _) -> n >= m) all in
       List.filter better (counted first) @ all
       |> List.stable_sort (fun (a, _) (b, _) -> compare (b : int) a)
       |> List.map snd
     else first @ two @ one)
    |> List.filter_map (fun (values, arg) ->
           Option.map (fun t -> (values, t, arg)) (List.assoc_opt below values))
  in
  let same_values a b =
    List.compare_lengths a b = 0
    && List.for_all
         (fun (v, t) -> match List.assoc_opt v b with Some t' -> same_arg t t' | None -> false) a
  in
  (* The values of the variables in [pattern] for which it is this term. There can
     be more than one way: xs ++ ys can be split in every place. *)
  let rec matches values pattern t =
    let bind v t =
      match List.assoc_opt v values with
      | None -> [ (v, t) :: values ]
      | Some t' -> if same_arg t t' then [ values ] else []
    in
    let all ps ts =
      if List.compare_lengths ps ts <> 0 then []
      else List.fold_left2 (fun found p t -> List.concat_map (fun values -> matches values p t) found) [ values ] ps ts
    in
    match pattern, t with
    | Poly p, Poly q -> (
      match Poly.to_variable p with
      | Some v -> bind (Of_number v) t
      | None -> (
        (* All variables but one are known, as m in x^(n + m). *)
        let known = List.filter_map (function Of_number v, Poly e -> Some (v, e) | _ -> None) values in
        let left = List.filter (fun v -> not (List.mem_assoc v known)) (Poly.variables p) in
        let linear v =
          match Poly.linear_in v p with
          | Some (a, b) -> Option.map (fun a -> (a, b)) (Poly.to_constant a)
          | None -> None
        in
        match left with
        | [] -> if same_arg (Poly (Poly.at_once known p)) t then [ values ] else []
        | [ v ] -> (
          match linear v with
          | Some (a, b) when Q.sign a <> 0 ->
            [ (Of_number v, Poly (Poly.scale (Q.inv a) (Poly.sub q (Poly.at_once known b)))) :: values ]
          | _ -> [])
        | _ -> []))
    | Letter p, Letter _ -> (
      match Poly.to_variable p with
      | Some v -> bind (Of_number v) t
      | None -> if same_arg pattern t then [ values ] else [])
    | Parts ps, Parts ts -> all ps ts
    | Items ps, Items ts -> matches_word values ps (word ts)
    | (Poly _ | Letter _ | Parts _ | Items _), _ -> []
    | Unknown f, (Unknown _ | Known _ | Lambda _ | Chain _) -> bind (Of_function f.number) t
    | _ -> if same_arg pattern t then [ values ] else []
  and matches_word values ps ts =
    match ps, ts with
    | [], [] -> [ values ]
    | [ Rest v ], _ -> matches_rest values v ts
    | Rest v :: ps, _ ->
      let rec splits before after =
        let here =
          List.concat_map (fun values -> matches_word values ps after) (matches_rest values v (List.rev before))
        in
        here @ match after with [] -> [] | x :: after -> splits (x :: before) after
      in
      splits [] ts
    | One p :: ps, One t :: ts -> List.concat_map (fun values -> matches_word values ps ts) (matches values p t)
    | _ -> []
  and matches_rest values v ts =
    match List.assoc_opt (Of_list v.id) values with
    | None -> [ (Of_list v.id, Items ts) :: values ]
    | Some t -> if same_arg t (Items ts) then [ values ] else []
  in
  let occurs_in args v =
    let rec occurs t =
      match t, v with
      | (Poly p | Letter p), Of_number i -> Poly.mentions i p
      | Unknown f, Of_function i -> f.number = i
      | Parts ts, _ | Chain ts, _ -> List.exists occurs ts
      | (Tag (_, t) | Class (_, t)), _ -> occurs t
      | Items items, _ ->
        List.exists (function One t -> occurs t | Rest r -> v = Of_list r.id) items
      | _ -> false
    in
    List.exists occurs args
  in
  (* The facts, for the values that make one of their calls the same as one here.
     That has to be a call with all variables of the fact, if there is one: with
     f(xs) from f(xs ++ ys) = f(xs) + f(ys) there would be no end to it. For
     x^(n + m), another call says first what n is. *)
  let instances facts =
    let calls = List.rev_map (fun (f, args, _) -> (f, args)) !results @ List.rev !followed in
    let instances_of n fact =
      let all = variables fact.variables in
      let complete values = List.for_all (fun v -> List.mem_assoc v values) all in
      let same_call (g, pattern) values =
        List.concat_map
          (fun (f, args) ->
            if List.compare_lengths args pattern = 0 && same_function w f g then
              List.fold_left2
                (fun found p t -> List.concat_map (fun values -> matches values p t) found) [ values ] pattern args
            else [])
          calls
      in
      let whole, others = List.partition (fun (_, args) -> List.for_all (occurs_in args) all) fact.calls in
      let found =
        if whole = [] then List.concat_map (fun call -> same_call call []) others
        else
          let is_sum = function Poly p -> List.compare_length_with (Poly.variables p) 1 > 0 | _ -> false in
          List.concat_map
            (fun ((_, args) as call) ->
              let first = if List.exists is_sum args then List.concat_map (fun call -> same_call call []) others else [] in
              List.concat_map (same_call call) ([] :: first))
            whole
      in
      List.filter complete found |> List.map (fun values -> (n, fact, values))
    in
    List.concat (List.mapi instances_of facts)
  in
  (* This law is true for this argument. *)
  let assume_law law arg =
    learning := true;
    unfolds := 0;
    (match apply (Known law) arg with
     | Truth (Some false) -> raise Ruled_out
     | _ | (exception (No_answer | Poly.Too_large | Step_holds)) -> ());
    learning := false
  in
  let use ?complete i =
    let rec go used =
      let is_new (values, _, _) = not (List.exists (same_values values) used) in
      match List.find_opt is_new (smaller ?complete i) with
      | Some (values, t, smaller_arg) when List.length used < max_instances ->
        let is_smaller = (match t with Poly p -> surely_whole p | _ -> true) && is_below i t in
        if is_smaller && is_true a smaller_arg then assume_law law smaller_arg;
        go (values :: used)
      | _ -> ()
    in
    let rec go_facts used =
      let is_new (n, _, values) = not (List.exists (fun (m, v) -> n = m && same_values values v) used) in
      (* The laws take turns, so that none uses up what there is for the others. *)
      let uses n = List.length (List.filter (fun (m, _) -> n = m) used) in
      let least found ((n, _, _) as x) =
        match found with Some (m, _, _) when uses m <= uses n -> found | _ -> Some x
      in
      match List.fold_left least None (List.filter is_new (instances i.facts)) with
      | Some (n, fact, values) when List.length used < max_instances ->
        let arg = replace values fact.variables in
        if is_true fact.about arg then begin
          trusted := true;
          assume_law fact.holds_for_all arg;
          trusted := false
        end;
        go_facts ((n, values) :: used)
      | Some _ -> used_up := true
      | None -> ()
    in
    if i.smaller_cases then go [];
    if i.facts <> [] then go_facts []
  in
  let looked_into = ref [] in
  let look_further () =
    let is_open (f, args, t) =
      (match t with Poly p -> Poly.to_variable p <> None | _ -> false)
      && not (List.exists (fun (g, given) -> w.same f g && List.for_all2 same_arg args given) !looked_into)
    in
    let look (f, args, t) =
      looked_into := (f, args) :: !looked_into;
      match w.code f with
      | Some (ps, body, outside) -> (
        let before = !active in
        active := f :: before;
        match
          Fun.protect ~finally:(fun () -> active := before) (fun () ->
              equal t (enter ps body { vars = []; outside } (pack args)))
        with
        | Some false -> raise Ruled_out
        | _ | (exception No_answer) -> ())
      | None -> ()
    in
    (* Two calls with arguments that have to be equal, such as div(3 * n, 2) and
       3 * div(n, 2) for an even n, give the same. *)
    let equal_now p q =
      let d = rewritten (Poly.sub p q) in
      Poly.is_zero d
      || Poly.to_constant d = None && whole d
         && surely_negative (Poly.sub d (Poly.constant Q.one))
         && surely_negative (Poly.sub (Poly.neg d) (Poly.constant Q.one))
    in
    let rec same_calls = function
      | [] -> ()
      | (f, args, t) :: rest ->
        List.iter
          (fun (g, given, t') ->
            if same_function w f g && List.compare_lengths args given = 0
               && (not (List.for_all2 same_arg args given))
               && List.for_all2 (same_term w ~poly:equal_now ~word) args given
            then match equal t t' with Some false -> raise Ruled_out | _ | (exception No_answer) -> ())
          rest;
        same_calls rest
    in
    same_calls !results;
    List.rev !results |> List.filter is_open |> List.filteri (fun i _ -> i < max_looks) |> List.iter look
  in
  match induction with
  | None -> answer ()
  | Some ({ proving = Some goal; _ } as i) -> (
    let args position givens =
      List.mapi
        (fun j g ->
          match g with
          | Any_of (Each k) when j = position ->
            let r = new_rest k in
            start r;
            Items [ Rest r ]
          | Any_of _ when j = position -> Poly (Poly.variable i.below)
          | g -> generic g)
        givens
    in
    let tell seen t = seen (kind_of t); Some true in
    match
      match goal with
      | Result (f, j, givens, _, kind) ->
        if fits (apply (Known f) (pack (args j givens))) kind then Some true else None
      | Example (f, j, givens, seen) -> tell seen (apply (Known f) (pack (args j givens)))
      | Image (f, kinds, seen) -> tell seen (apply (generic f) (pack (List.map some_of kinds)))
      | Calls tell ->
        (* No call is followed. *)
        learning := true;
        trusted := true;
        ignore (try apply (Known law) arg with No_answer -> Truth None);
        List.iter (fun (f, args, _) -> tell (f, args)) !results;
        Some true
    with
    | r -> r
    | exception (No_answer | Poly.Too_large) -> None)
  | Some i -> (
    (* A step takes one element off the list. *)
    let step r =
      match word [ Rest r ] with [ Rest _ ] -> ignore (split r) | _ -> ()
    in
    Option.iter (fun r -> try step r with No_answer -> ()) i.list;
    match answer () with
    | Some true -> Some true
    | r when !results = [] && i.facts = [] -> r
    | _ -> (
      (* Each smaller case has its own questions, so those for all variables are
         tried alone first. *)
      let first = i.smaller_cases && smaller ~complete:true i <> [] in
      use ~complete:first i;
      let answered =
        match answer () with
        | Some true -> Some true
        | None when not i.smaller_cases -> use i; answer ()
        | _ when first -> use i; answer ()
        | r -> r
      in
      if answered = Some true || not !further then answered
      else begin
        (* The last thing to try is to look one call further, case by case. *)
        look_further ();
        match answer () with
        | Some true -> Some true
        | _ -> look_further (); answer ()
      end))

(* What a range says about variable i: all conditions of one of these. *)
let conditions i r =
  let r = Range.range r and x = Poly.variable i in
  let bound sign = function
    | None -> []
    | Some (q, strict) ->
      let p = Poly.sub x (Poly.constant q) in
      [ ((if strict then Linear.Negative else Not_positive), if sign > 0 then Poly.neg p else p) ]
  in
  let bounds =
    match r.lo, r.hi with
    | Some (l, _), Some (h, _) when Q.equal l h -> [ (Linear.Zero, Poly.sub x (Poly.constant l)) ]
    | _ -> bound 1 r.lo @ bound (-1) r.hi
  in
  let split all q =
    let out = Some (q, true) in
    List.concat_map (fun cs -> [ bound 1 out @ cs; bound (-1) out @ cs ]) all
  in
  List.fold_left split [ bounds ] r.except

let whole_numbers = 0 :: List.concat_map (fun n -> [ n; -n ]) (List.init Poly.max_degree succ)

(* The law is run for every order that its comparisons can find the numbers
   in. A run that asks something new goes on with the first answer that is
   possible; the others are left for later runs, which start with the same
   answers. [start] has the ranges each variable can be in, and [pick] is as in
   Linear.solve. If the law can be false, [found] is told for which numbers,
   and it says whether that is enough. The result is whether the law is true in
   all runs. *)
let max_runs = 500
let max_cancelling = 1_000

(* A run starts with the choices of an earlier one, so it has to be asked the same
   questions. It is not if something is known by now that was not known then, as
   what a function gives. The answers belong to other questions then, and cases
   could be left out. So all runs start again, a few times at most. *)
exception Asked_otherwise
let max_restarts = 3

let same_question options options' =
  let same (r, p) (r', p') = r = r' && Poly.is_zero (Poly.sub p p') in
  List.compare_lengths options options' = 0
  && List.for_all2 (fun cs cs' -> List.compare_lengths cs cs' = 0 && List.for_all2 same cs cs') options options'

(* The codes of characters have a gap, so each character would be two cases. For
   most laws the gap does not matter: [simpler] leaves it out, and says so. *)
let hull ranges =
  let within r =
    match Range.range r with { lo = Some (l, false); hi = Some (h, false); except = []; _ } -> Some (l, h) | _ -> None
  in
  match List.map within ranges with
  | Some (l, h) :: (_ :: _ as more) when not (List.mem None more) ->
    let low, high =
      List.fold_left (fun (l, h) r -> match r with Some (a, b) -> (Q.min l a, Q.max h b) | None -> (l, h)) (l, h) more
    in
    Some (low, high)
  | _ -> None

let by_cases ?result ?(assume = true) ?simpler ?induction w ?(letter_of = fun _ -> None) type_of integer start pick found a law arg =
  let spend () = if not (spend ()) then raise Poly.Too_large in
  let count = List.length start in
  (* The answers to come back to: each is a list of choices, the last first. *)
  let left = ref [ [] ] and runs = ref 0 and restarts = ref 0 and proven = ref true and stop = ref false in
  (* To multiply equations takes long, so it is only done if the law is not
     decided without it, and there was a question that it could answer. *)
  let cancelling = ref false and could_cancel = ref false in
  let run choices =
    let given = ref (List.rev choices) and made = ref [] and known = ref [] in
    (* New variables, whether they are whole numbers, and their types. *)
    let added = ref [] in
    let add ?kind whole =
      added := !added @ [ (whole, kind) ];
      count + List.length !added - 1
    in
    let integer i = if i < count then integer i else fst (List.nth !added (i - count)) in
    let kind i = snd (List.nth !added (i - count)) in
    let type_of i =
      if i < count then type_of i else match kind i with Some (`Number t) -> Some t | _ -> None
    and letter_of i =
      if i < count then letter_of i else match kind i with Some (`Character t) -> Some t | _ -> None
    in
    let solve conditions = Linear.solve ~spend ~integer count pick conditions in
    let possible conditions =
      match solve conditions with r -> r <> None | exception Poly.Too_large -> true
    in
    let choose options =
      let question = List.map fst options in
      if !certain then
        (* This is no choice, so it does not have to be told to later runs. *)
        match List.filter (fun (conditions, _) -> possible (conditions @ !known)) options with
        | [ (conditions, answer) ] -> known := conditions @ !known; answer
        | [] -> raise Ruled_out
        | _ -> raise Uncertain
      else
      let take n =
        made := (n, question) :: !made;
        let conditions, answer = List.nth options n in
        known := conditions @ !known;
        answer
      in
      match !given with
      | (n, before) :: rest ->
        if not (same_question question before) then raise Asked_otherwise;
        given := rest;
        take n
      | [] -> (
        let fits n = possible (fst (List.nth options n) @ !known) in
        match List.filter fits (List.init (List.length options) Fun.id) with
        | [] -> raise Ruled_out
        | n :: others ->
          left := List.map (fun n -> (n, question) :: !made) others @ !left;
          take n)
    in
    (* Each inverse is a new variable too. The last one comes first. *)
    let inverses = ref [] in
    (* p without inverses: p * d for a product d of what they are the inverses
       of. Of these, the ones with an odd exponent in d come with it, because
       they can change the sign. None if p has no inverses. *)
    let cleared p =
      let clear (p, odd) (e, i) =
        let p, n = Poly.clear i e p in
        (p, if n mod 2 = 1 then e :: odd else odd)
      in
      if not (List.exists (fun (_, i) -> Poly.mentions i p) !inverses) then None
      else match List.fold_left clear (p, []) !inverses with
        | r -> Some r
        | exception Poly.Too_large -> None
    in
    (* Do the equations that are known say that p = 0? If it is not, then it has
       an inverse. What follows from that is compared with all that is known. *)
    let surely_zero p =
      let is_usable q = not (List.exists (fun (_, i) -> Poly.mentions i q) !inverses) in
      (* That p has an inverse is the first premise. *)
      let given = Linear.given ~first:1 !known in
      let equations =
        List.filter_map (function Linear.Zero, q, why when is_usable q -> Some (q, why) | _ -> None) given
      in
      (* Only those that say something about p, maybe through others *)
      let rec about variables left =
        let near, far = List.partition (fun (q, _) -> List.exists (fun i -> Poly.mentions i q) variables) left in
        if near = [] then [] else near @ about (List.concat_map (fun (q, _) -> Poly.variables q) near) far
      in
      let equations = if is_usable p then about (Poly.variables p) equations else [] in
      let has_product (q, _) = List.exists (fun (m, _) -> Ideal.degree m > 1) (Poly.terms q) in
      (* A search that is not short is given up, so that it takes little from the
         steps that there are for the law itself. *)
      let steps = ref 0 and all_steps = spend in
      let spend () =
        incr steps;
        if !steps mod 10 = 0 then spend ();
        if !steps > max_cancelling then raise Poly.Too_large
      in
      List.exists has_product equations
      && (could_cancel := true; !cancelling)
      &&
      match
        let inverse = Poly.sub (Poly.mul p (Poly.variable Ideal.last)) (Poly.constant Q.one) in
        let found =
          Ideal.consequences ~spend ((inverse, Reason.make (Given 0)) :: equations)
          |> List.filter (fun (q, _) -> not (Poly.mentions Ideal.last q))
          |> List.map (fun (q, why) -> (Linear.Zero, q, why))
        in
        found <> []
        && Linear.solve_from ~premises:((Zero, inverse) :: !known) ~spend:all_steps ~integer count pick (found @ given) = None
      with
      | answer -> answer
      | exception Poly.Too_large -> false
    in
    let options p =
      Linear.[ ([ (Zero, p) ], 0); ([ (Negative, p) ], -1); ([ (Negative, Poly.neg p) ], 1) ]
    in
    let rec sign p =
      match cleared p with
      | None when surely_zero p -> known := (Zero, p) :: !known; 0
      | None -> choose (options p)
      | Some (q, odd) ->
        let s = product ((fun () -> sign_by_factors q) :: List.map (fun e () -> sign e) odd) in
        (* What this says about the inverses themselves counts too. *)
        learn p s;
        s
    and learn p s =
      known := fst (List.find (fun (_, s') -> s' = s) (options p)) @ !known;
      if not (possible !known) then raise Ruled_out
    (* The sign of a product follows from the signs of its factors. *)
    and product = function
      | [] -> 1
      | s :: more -> (match s () with 0 -> 0 | s -> s * product more)
    and sign_by_factors p =
      let variables, rest = Poly.factors p in
      let factor (i, n) () =
        let s = sign (Poly.variable i) in
        if n mod 2 = 0 then s * s else s
      in
      let last () = match Poly.to_constant rest with Some q -> Q.sign q | None -> sign rest in
      product (List.map factor variables @ [ last ])
    in
    let ask question p =
      match question, Poly.factors p with
      | _ when cleared p <> None -> (
        let s = sign p in
        match question with `Negative -> Some (s < 0) | `Zero -> Some (s = 0))
      | `Negative, (variables, rest)
        when variables = []
             || (match variables with [ (_, 1) ] -> Poly.to_constant rest <> None | _ -> false) ->
        if surely_zero p then Some false
        else Some (choose Linear.[ ([ (Negative, p) ], true); ([ (Not_positive, Poly.neg p) ], false) ])
      (* The sign of p itself, together with other products, can say more than
         the signs of its factors. *)
      | `Negative, _ ->
        let s = sign_by_factors p in
        learn p s;
        Some (s < 0)
      (* A product is zero if one of its factors is. *)
      | `Zero, ([], _) -> Some (sign p = 0)
      | `Zero, (variables, rest) ->
        Some
          (List.exists (fun (i, _) -> sign (Poly.variable i) = 0) variables
           || (Poly.to_constant rest = None && sign rest = 0))
    in
    let surely_negative p = not (possible ((Linear.Not_positive, Poly.neg p) :: !known)) in
    (* Every quotient is a new variable. *)
    let quotients = ref [] in
    let quotient p n =
      let same (p', n', _) = Q.equal n n' && Poly.is_zero (Poly.sub p p') in
      (* p is p' + k for a constant k *)
      let near (p', n', q) =
        if not (Q.equal n n') then None
        else Option.map (fun k -> (p', q, k)) (Poly.to_constant (Poly.sub p p'))
      in
      match List.find_opt same !quotients, List.find_map near !quotients with
      | Some (_, _, q), _ -> Some q
      | None, Some (p', q, k) ->
        (* The quotient of k is added, and 1 more if the two rests make n. *)
        let whole = Range.floor (Q.div k n) in
        let sum = Poly.add (Poly.sub p' (Poly.scale n q)) (Poly.constant (Q.sub k (Q.mul n whole))) in
        let over = Poly.sub sum (Poly.constant n) in
        let more =
          choose Linear.[ ([ (Negative, over) ], Q.zero); ([ (Not_positive, Poly.neg over) ], Q.one) ]
        in
        let q = Poly.add q (Poly.constant (Q.add whole more)) in
        quotients := (p, n, q) :: !quotients;
        Some q
      | None, None ->
        let q = Poly.variable (add true) in
        let rest = Poly.sub p (Poly.scale n q) in
        quotients := (p, n, q) :: !quotients;
        known :=
          (Linear.Not_positive, Poly.neg rest)
          :: (Negative, Poly.sub rest (Poly.constant n)) :: !known;
        Some q
    in
    let inverse p =
      match List.find_opt (fun (p', _) -> Poly.is_zero (Poly.sub p p')) !inverses with
      | Some (_, i) -> Some (Poly.variable i)
      | None ->
        let i = add false in
        let v = Poly.variable i in
        inverses := (p, i) :: !inverses;
        known := (Linear.Zero, Poly.sub (Poly.mul p v) (Poly.constant Q.one)) :: !known;
        Some v
    in
    let unknown () = Some (add false) in
    let member kind ranges =
      let whole = List.for_all Range.whole ranges in
      let i =
        match kind with
        | `Count -> add true
        | (`Number _ | `Character _) as kind -> add ~kind whole
      in
      (match simpler, kind, hull ranges with
       | Some left_out, `Character _, Some (low, high) ->
         left_out := true;
         let x = Poly.variable i in
         known :=
           (Linear.Not_positive, Poly.sub (Poly.constant low) x)
           :: (Not_positive, Poly.sub x (Poly.constant high)) :: !known
       | _ -> choose (List.map (fun cs -> (cs, ())) (List.concat_map (conditions i) ranges)));
      Some i
    in
    let either options = Some (choose (List.mapi (fun i cs -> (cs, i)) options)) in
    (* What is known says something else with the value of a variable in it. *)
    let substitute i e =
      let more =
        List.filter_map
          (fun (kind, p) ->
            if not (Poly.mentions i p) then None
            else match Poly.substitute i e p with
              | p' when Poly.is_zero p' && kind <> Linear.Negative -> None
              | p' -> Some (kind, p')
              | exception Poly.Too_large -> None)
          !known
      in
      if more <> [] then begin
        known := more @ !known;
        if not (possible !known) then raise Ruled_out
      end
    in
    let try_ () =
      match solve !known with
      | Some numbers -> stop := found numbers
      | None | (exception Poly.Too_large) -> ()
    in
    match
      List.iter choose start;
      run_law ~assume ?result ?induction w
        { type_of; letter_of; integer; ask; surely_negative; quotient; inverse; unknown; member; either; substitute }
        a law arg
    with
    | Some true -> ()
    | None ->
      (* The law may still be false here. *)
      if !proven then try_ ();
      proven := false
    | Some false -> proven := false; try_ ()
    | exception Ruled_out -> ()
    | exception Poly.Too_large -> proven := false
  in
  let rec go () =
    match !left with
    | [] -> !proven && in_time ()
    | choices :: rest ->
      incr runs;
      (* That makes many cases, so then one that fails is enough. *)
      if !stop || (!further && not !proven) || !runs > max_runs || !work > max_work then false
      else begin
        left := rest;
        match run choices with
        | () -> go ()
        | exception Asked_otherwise ->
          incr restarts;
          left := [ [] ];
          proven := true;
          !restarts <= max_restarts && go ()
      end
  in
  let before = !work in
  go ()
  || (not !stop) && !could_cancel
     && begin
       cancelling := true;
       work := before;
       left := [ [] ];
       runs := 0;
       restarts := 0;
       proven := true;
       go ()
     end

(* The number between two bounds that is easiest to read. *)
let simplest lo hi =
  let fits q = Range.above lo q && Range.below hi q in
  let near = function
    | Some (q, _) -> Range.[ floor q; ceil q; Q.add (floor q) Q.one; Q.sub (ceil q) Q.one ]
    | None -> []
  in
  match List.find_opt fits ((Q.zero :: near lo) @ near hi) with
  | Some q -> q
  | None -> (
    match lo, hi with
    | Some (l, _), Some (h, _) -> Q.div (Q.add l h) (Q.of_int 2)
    | _ -> Q.zero)

(* The lowest number in these ranges, if all of them have whole numbers only. *)
let lowest ranges =
  let low r =
    match (Range.range r).lo with
    | Some (q, strict) when Range.whole r ->
      Some (if strict then Q.add (Range.floor q) Q.one else Range.ceil q)
    | _ -> None
  in
  match List.map low ranges with
  | [] -> None
  | lows when List.mem None lows -> None
  | lows -> Some (List.fold_left (fun a b -> Q.min a (Option.get b)) (Option.get (List.hd lows)) lows)

(* See [induction]. The arguments of f that are not always the same are the
   variables. [low] is where the law starts; a function may start later. *)
let lemmas w law low =
  let found = ref [] and images = ref [] in
  let whole_number = Range.between ~whole:true None None in
  let rec run busy range goal =
    let induction =
      { below = 0; smaller_cases = false; facts = []; list = None; proving = Some goal; lemma = look busy; gives = gives busy }
    in
    let cases ?simpler () =
      by_cases w ~assume:false ?simpler ~induction (fun _ -> None) (fun _ -> true)
        [ List.map (fun cs -> (cs, ())) (conditions 0 range) ]
        (fun _ lo hi -> simplest lo hi) (fun _ -> true) law law (Parts [])
    in
    let left_out = ref false in
    cases ~simpler:left_out () || (!left_out && cases ())
  (* The kinds that f may give, from what it gives for the first few m. *)
  and guesses low busy f j givens =
    let seen = ref Nothing in
    let see k = seen := join w !seen k in
    let at m =
      let is = Q.add low (Q.of_int m) in
      try run (f :: busy) (Range.Is is) (Example (f, j, givens, see)) with No_answer -> false
    in
    let first = at 0 in
    let second = at 1 in
    let ends = (first || second) && at 2 in
    match !seen with Nothing -> [] | _ when not ends -> [] | k -> [ k; plain w k; wider w k ]
  and look busy f j givens =
    let is (g, k, others, _) =
      j = k && same_function w f g && List.compare_lengths givens others = 0
      && List.for_all2 (same_given w) givens others
    in
    if List.exists (w.same f) busy then None
    else
      match List.find_opt is !found with
      | Some (_, _, _, r) -> r
      | None ->
        let is_list = match List.nth givens j with Any_of (Each _) -> true | _ -> false in
        let more =
          List.mapi (fun k g -> match g with Any_of kind when k <> j -> Any_of (wider w kind) | g -> g) givens
        in
        let choices = if List.for_all2 (same_given w) more givens then [ givens ] else [ givens; more ] in
        let low = if is_list then Q.zero else low in
        let lows = if Q.equal low Q.one then [ low ] else [ low; Q.one ] in
        let simple = [ Count; Whole; Fraction; Boolean ] in
        let prove givens low kind =
          let from = Range.between ~whole:true (Some (low, false)) None in
          run (f :: busy) from (Result (f, j, givens, low, kind))
        in
        let first_of kinds =
          List.find_map
            (fun givens ->
              List.find_map
                (fun low ->
                  List.find_map
                    (fun kind -> if prove givens low kind then Some (low, kind) else None)
                    (kinds givens))
                lows)
            choices
        in
        let r =
          if is_list then first_of (guesses low busy f j)
          else match first_of (fun _ -> simple) with None -> first_of (guesses low busy f j) | r -> r
        in
        (* What is not proven inside another lemma may be proven later. *)
        if r <> None || busy = [] then found := (f, j, givens, r) :: !found;
        r
  (* What a function gives for all arguments of these kinds. *)
  and gives busy f kinds =
    let is (g, others, _) =
      same_given w f g && List.compare_lengths kinds others = 0 && List.for_all2 (same_kind w) kinds others
    in
    match List.find_opt is !images with
    | Some (_, _, r) -> r
    | None ->
      let seen = ref Nothing in
      let r =
        match run busy whole_number (Image (f, kinds, fun k -> seen := join w !seen k)) with
        | true -> Some !seen
        | false | (exception No_answer) -> None
      in
      if r <> None || busy = [] then images := (f, kinds, r) :: !images;
      r
  in
  (look [], gives [])

(* Is b true for every a of this form, seen as a law about numbers? First with polynomials
   only. If two of them are not the same, there are numbers for which they
   differ. Then with the comparisons, case by case. *)
let law_for w a b form =
  let types = ref [] and differences = ref [] in
  let number found =
    types := !types @ [ found ];
    Poly.variable (List.length !types - 1)
  in
  let type_of i = match List.nth_opt !types i with Some (`Number t, _) -> Some t | _ -> None in
  let letter_of i = match List.nth_opt !types i with Some (`Character t, _) -> Some t | _ -> None in
  let integer i =
    match List.nth_opt !types i with
    | Some (_, ranges) -> List.for_all Range.whole ranges
    | None -> false
  in
  let differ question p =
    if question = `Zero && List.length !differences < max_cases then differences := p :: !differences;
    None
  in
  let questions =
    { type_of; letter_of; integer; ask = differ; surely_negative = (fun _ -> false); quotient = (fun _ _ -> None); inverse = (fun _ -> None);
      unknown = (fun () -> None); member = (fun _ _ -> None); either = (fun _ -> None);
      substitute = (fun _ _ -> ()) }
  in
  let arg, answer =
    limited (fun () ->
        let arg = term_of_form number form in
        (arg, run_law w questions a b arg))
  in
  if answer = Some true then `Proven
  else
    let members t =
      let has_type v = holds w t v = Some true in
      let sampled = limited (fun () -> samples w nesting t) in
      List.filter has_type (List.map Value.int whole_numbers @ sampled @ candidates)
    in
    let count = List.length !types in
    let pools =
      List.map
        (fun ((`Number t | `Character t), _) ->
          let number = function Value.Num q -> Some q | Char c -> Some (Q.of_int c) | _ -> None in
          lazy (List.filter_map number (members t)))
        !types
    in
    let pool i = Lazy.force (List.nth pools i) in
    let rec value numbers = function
      | Parts ts -> Value.Tuple (List.map (value numbers) ts)
      | Thing t | Unknown { its_type = t; _ } | Items [ Rest { whole = Some t; _ } ] -> (
        match members t with v :: _ -> v | [] -> raise No_answer)
      | t ->
        let number p =
          match Poly.to_variable p, Poly.to_constant p with
          | Some i, _ -> List.nth numbers i
          | None, Some q -> q
          | None, None -> raise No_answer
        in
        value_of_term number t
    in
    let shows numbers =
      match value numbers arg with
      | v when holds w a v = Some true && holds w b v = Some false -> Some v
      | _ | (exception No_answer) -> None
    in
    let apart p = Option.bind (Poly.apart p count pool) shows in
    match List.find_map apart (List.rev !differences) with
    | Some v -> `Not v
    | None ->
      let shown = ref None in
      let found numbers = shown := shows numbers; !shown <> None in
      let pick i lo hi =
        match List.find_opt (fun q -> Range.above lo q && Range.below hi q) (pool i) with
        | Some q -> q
        | None -> simplest lo hi
      in
      let start =
        let ranges i (_, ranges) =
          List.concat_map (conditions i) ranges
          |> List.map (fun cs -> (cs, ()))
        in
        List.mapi ranges !types
      in
      let proven =
        limited ~more:(9 * max_work) (fun () ->
            let known = List.mapi (fun i _ -> integer i) !types in
            by_cases w ~letter_of type_of (List.nth known) start pick found a b arg)
      in
      if proven then `Proven
      else match !shown with Some v -> `Not v | None -> `Undecided

(* What the last law that was not decided got as far as, if it is known. *)
let progress = ref None

(* The values of a form as a term, and what is known of the numbers in it: their
   types, whether they are whole, and their ranges. *)
let numbered form =
  let types = ref [] in
  let number (kind, ranges) =
    types := !types @ [ (kind, ranges) ];
    Poly.variable (List.length !types - 1)
  in
  let arg = term_of_form number form in
  (arg, !types)

let about_numbers types =
  let kind i = Option.map fst (List.nth_opt types i) in
  let type_of i = match kind i with Some (`Number t) -> Some t | _ -> None in
  let letter_of i = match kind i with Some (`Character t) -> Some t | _ -> None in
  let integer = List.map (fun (_, ranges) -> List.for_all Range.whole ranges) types in
  let start =
    List.mapi (fun i (_, ranges) -> List.map (fun cs -> (cs, ())) (List.concat_map (conditions i) ranges)) types
  in
  (type_of, letter_of, integer, start)

let not_negative i = [ ([ (Linear.Not_positive, Poly.neg (Poly.variable i)) ], ()) ]

(* This law, which is proven, with the calls that it makes. *)
let fact w about holds_for_all =
  match limited (fun () -> numbered (form w about)) with
  | exception No_answer -> None
  | variables, types ->
    let type_of, letter_of, integer, start = about_numbers types in
    let count = List.length types in
    let lemma, gives = lemmas w holds_for_all Q.zero in
    let calls = ref [] in
    let rec own = function
      | Poly p | Letter p -> List.for_all (fun i -> i < count) (Poly.variables p)
      | Parts ts | Chain ts -> List.for_all own ts
      | Tag (_, t) | Class (_, t) -> own t
      | Items items ->
        List.for_all (function One t -> own t | Rest r -> mentions_list r variables) items
      | _ -> true
    and mentions_list r = function
      | Parts ts -> List.exists (mentions_list r) ts
      | Items [ Rest s ] -> r.id = s.id
      | _ -> false
    in
    let same_call (f, args) (g, given) =
      same_function w f g && List.compare_lengths args given = 0
      && List.for_all2 (same_term w ~poly:same_poly ~word:Fun.id) args given
    in
    let tell ((_, args) as call) =
      if List.for_all own args && not (List.exists (same_call call) !calls) then calls := call :: !calls
    in
    let induction =
      { below = count; smaller_cases = false; facts = []; list = None; proving = Some (Calls tell); lemma; gives }
    in
    let (_ : bool) =
      limited ~more:(9 * max_work) (fun () ->
          by_cases w ~induction ~letter_of type_of (List.nth (integer @ [ true ])) (start @ [ not_negative count ])
            (fun _ lo hi -> simplest lo hi) (fun _ -> true) about holds_for_all variables)
    in
    if !calls = [] then None else Some { about; holds_for_all; variables; calls = List.rev !calls }

let facts_of w laws = List.filter_map (fun (about, law) -> fact w about law) laws

(* The same by induction on one of the numbers, or on the length of a list. *)
let induction_for w a b form =
  not_asked := false;
  match limited (fun () -> numbered form) with
  | exception No_answer -> `Undecided
  | arg, types ->
    let laws = relevant w b in
    let facts, near =
      let near = nearest w b laws in
      (facts_of w laws, if List.compare_lengths near laws = 0 then None else Some near)
    in
    let type_of, letter_of, integer, start = about_numbers types in
    (* For a list its length is one more variable. *)
    let length = List.length types in
    let cases ?induction ?(at = []) list =
      let start = if list then start @ [ not_negative length ] else start in
      let start =
        List.mapi
          (fun i options ->
            match List.assoc_opt i at with
            | Some is -> List.map (fun (conditions, ()) -> (is :: conditions, ())) options
            | None -> options)
          start
      in
      let run ?simpler () =
        limited ~more:(9 * max_work) (fun () ->
            by_cases w ?simpler ?induction ~letter_of type_of (List.nth (integer @ [ true ])) start
              (fun _ lo hi -> simplest lo hi) (fun _ -> true) a b arg)
      in
      let left_out = ref false in
      run ~simpler:left_out () || (!left_out && run ())
    in
    let numbers =
      List.mapi (fun i t -> match t with `Number _, ranges -> (i, lowest ranges) | _ -> (i, None)) types
      |> List.filter_map (fun (i, low) -> Option.map (fun low -> `Number (i, low)) low)
    in
    let rec lists = function
      | Items [ Rest r ] -> [ `List r ]
      | Parts ts -> List.concat_map lists ts
      | _ -> []
    in
    let starts = lists arg @ numbers in
    let induction facts = function
      | `Number (below, low) ->
        let lemma, gives = lemmas w b low in
        { below; smaller_cases = true; facts; list = None; proving = None; lemma; gives }
      | `List r ->
        let lemma, gives = lemmas w b Q.zero in
        { below = length; smaller_cases = true; facts; list = Some r; proving = None; lemma; gives }
      | `None ->
        let lemma, gives = lemmas w b Q.zero in
        { below = length; smaller_cases = false; facts; list = None; proving = None; lemma; gives }
    in
    let is_list = function `List _ | `None -> true | `Number _ -> false in
    let on facts v = cases ~induction:(induction facts v) (is_list v) in
    let proven_with facts = List.exists (on facts) (if facts = [] then starts else `None :: starts) in
    let before = !used_up in
    used_up := false;
    (* What does not help can also be in the way. *)
    let near = Option.map (fun laws -> lazy (facts_of w laws)) near in
    let proven_by () = proven_with facts || (match near with Some facts -> proven_with (Lazy.force facts) | None -> false) in
    (* Another way gets its own work. What it takes does not count for what comes
       after it, such as the search for a value for which the law is false. *)
    let again way =
      let spent = !total in
      total := min spent (max_total / 10);
      Fun.protect ~finally:(fun () -> total := spent) way
    in
    let with_flag flag value way =
      let before = !flag in
      flag := value;
      Fun.protect ~finally:(fun () -> flag := before) way
    in
    let all_ways () =
      proven_by ()
      || again (fun () ->
             with_flag further true (fun () -> (facts <> [] && proven_with []) || proven_by ()))
      (* To follow calls ahead says more about them, but hides the call that a law
         is about, so without it there may be a proof too. *)
      || (facts <> [] && !ahead && again (fun () -> with_flag ahead false proven_by))
    in
    let proven = with_flag further false all_ways in
    let no_more = !used_up in
    used_up := before;
    if proven then `Proven
    else begin
      (* Say how far it came. *)
      let name v =
        let is t =
          match t, v with
          | Poly p, `Number (i, _) -> Poly.to_variable p = Some i
          | Items [ Rest r ], `List s -> r.id = s.id
          | _ -> false
        in
        match w.code b, arg with
        | Some ([ x ], _, _), t when is t -> Some x
        | Some (ps, _, _), Parts ts when List.compare_lengths ps ts = 0 ->
          List.find_map (fun (x, t) -> if is t then Some x else None) (List.combine ps ts)
        | _ -> None
      in
      let first v =
        let is i q = (i, (Linear.Zero, Poly.sub (Poly.variable i) (Poly.constant q))) in
        match name v, v with
        | Some x, `Number (i, low) when cases ~at:[ is i low ] false ->
          let low = Q.to_string low in
          Some (Printf.sprintf "induction on %s: proven for %s = %s, but not the step from %s - 1 to %s" x x low x x)
        | Some x, `List _ when cases ~induction:(induction facts v) ~at:[ is length Q.zero ] true ->
          Some (Printf.sprintf "induction on %s: proven for %s = [], but not the step to one more element" x x)
        | _ -> None
      in
      let got_to = List.find_map first starts in
      used_up := before;
      let limit =
        if no_more then
          [ Printf.sprintf "all %d uses of the laws before it were taken; a Theorem as a step, such as thm(n), is used without that limit" max_instances ]
        else []
      in
      progress := (match Option.to_list got_to @ limit with [] -> None | parts -> Some (String.concat "; " parts));
      `Undecided
    end

(* Is b true for every a? If that takes more than one form of its values, the
   law is looked at for each of them, as in min(x, Inf) = x for a number x and
   for Inf. *)
let numeric_law ?(law_for = law_for) w a b =
  let one, more =
    limited (fun () -> (form w a, Option.value (forms w a) ~default:[]))
  in
  let rec each sure = function
    | [] -> if sure then `Proven else `Undecided
    | f :: rest -> (
      let term = term_of_form (fun _ -> Poly.variable 0) f in
      match closed term with
      | Some v when holds w b v = Some true || holds w a v = Some false -> each sure rest
      | _ -> (
        match law_for w a b f with
        | `Proven -> each sure rest
        | `Undecided -> each false rest
        | `Not _ as r -> r))
  in
  match law_for w a b one, more with
  | `Undecided, _ :: _ :: _ -> each true more
  | r, _ -> r

(* ---- for all, inside for all ---- *)

(* A law such as fn(n, sub(×(Word(Char, n), Word(Char, n)), fn((x, y), ...))) is
   about n, x and y at once. It is written here as one law about all of them,
   where what the types say is a condition: if len(x) = n, and len(y) = n, then
   the law. A number that one of these equations gives is left out: with n = len(x)
   what is left is len(y) = len(x). That is a law about lists only, for which
   there is induction.

   A constant such as 3 in Word(Char, 3) becomes such a number, so that shorter
   lists are in the type too. The law then says more than was asked, so only a
   proof of it is an answer.

   All names here have a % in front, which a program cannot write, and each is
   used once. *)
exception Not_flat

type 'f flat = {
  mutable values : (string * 'f) list;  (* what the new names mean *)
  mutable count : int;
  mutable inlined : int;
}

(* One law: its variables with their types, the conditions, and what must hold.
   [place] is a function in the place where [body] is evaluated. *)
type 'f flat_law = {
  about_ : (string * 'f) list;
  conditions : Ast.t list;
  equations : (Ast.t * Ast.t) list;
  place : 'f;
  goal : Ast.t;
}

let node node : Ast.t = { pos = Ast.no_pos; node }
let name_of x = node (Ast.Name x)

(* e with other code for these names. The new code has only names with a %. *)
let rec replace_names values (e : Ast.t) : Ast.t =
  let go = replace_names values in
  let without names = List.filter (fun (x, _) -> not (List.mem x names)) values in
  let is node = { e with node } in
  if values = [] then e
  else
    match e.node with
    | Name x -> (match List.assoc_opt x values with Some v -> v | None -> e)
    | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Import _ -> e
    | Paren e -> is (Paren (go e))
    | Infix (n, e) -> is (Infix (n, go e))
    | Defer e -> is (Defer (go e))
    (* Once the names have other code, there are no such parameters any more. *)
    | Defers (xs, e) ->
      if List.exists (fun x -> List.mem_assoc x values) xs then go e else is (Defers (xs, go e))
    | Call (f, es) -> is (Call (go f, List.map go es))
    | Tuple es -> is (Tuple (List.map go es))
    | List es -> is (List (List.map go es))
    | Get (a, b) -> is (Get (go a, go b))
    | Fn (ps, body) -> is (Fn (ps, replace_names (without ps) body))
    | Map { pairs; default } ->
      is (Map { pairs = List.map (fun (k, v) -> (go k, go v)) pairs; default = Option.map go default })
    | Let { items; body } ->
      let values = without (Ast.names_of_let items) in
      let go = replace_names values in
      let item : Ast.stmt -> Ast.stmt = function
        | Bind (p, x, e) -> Bind (p, x, go e)
        | Claim (p, l, r) -> Claim (p, go l, go r)
        | Expr e -> Expr (go e)
        | Unpack (p, xs, e) -> Unpack (p, xs, go e)
      in
      is (Let { items = List.map item items; body = go body })
    | Export _ | Open _ | From _ -> if List.exists (fun (x, _) -> mentions x e) values then raise Not_flat else e

let max_inlined = 40

let flat w a law =
  let s = { values = []; count = 0; inlined = 0 } in
  let some = function Some x -> x | None -> raise Not_flat in
  let fresh prefix = s.count <- s.count + 1; Printf.sprintf "%%%s%d" prefix s.count in
  let define prefix f =
    let is_same g =
      w.same f g || match w.constant f, w.constant g with Some (`Num p), Some (`Num q) -> Q.equal p q | _ -> false
    in
    match List.find_opt (fun (_, g) -> is_same g) s.values with
    | Some (x, _) -> x
    | None ->
      let x = fresh prefix in
      s.values <- (x, f) :: s.values;
      x
  in
  let used vars e = List.filter (fun x -> mentions x e) vars in
  let value place e =
    let f = some (w.derive place [ "%" ] e s.values) in
    match w.code f with Some (_, _, outside) -> outside e | None -> None
  in
  (* The same code, for any place. *)
  let portable place vars (e : Ast.t) =
    match (strip e).node with
    | Name x when List.mem x vars -> e
    | _ -> (
      match used vars e with
      | [] -> name_of (define "c" (some (value place e)))
      | vars ->
        let x = fresh "f" in
        s.values <- (x, some (w.derive place vars e s.values)) :: s.values;
        node (Call (name_of x, List.map name_of vars)))
  in
  let constant place vars e = if used vars e = [] then value place e else None in
  let operation place vars f = Option.bind (constant place vars f) w.name in
  (* The body of a function for these arguments. *)
  let inlined place vars f args =
    s.inlined <- s.inlined + 1;
    if s.inlined > max_inlined then raise Not_flat;
    match w.code f with
    | Some (ps, body, _) when List.compare_lengths ps args = 0 && not (recursive w f) ->
      Some (f, replace_names (List.combine ps (List.map (portable place vars) args)) body)
    | _ -> None
  in
  (* What a type says about x: the type that it is a part of, if there is one,
     with conditions and equations. *)
  let rec says place vars t x =
    let call (e : Ast.t) = match (strip e).node with Call (f, es) -> Some (f, es) | _ -> None in
    let is_x e = match (strip e).node with Ast.Name y -> x = y | _ -> false in
    let rec part place (e : Ast.t) =
      match call e with
      | Some (f, es) when operation place vars f = Some "and" ->
        List.fold_left
          (fun (base, conditions, equations) e ->
            let base', more, equal = part place e in
            match base, base' with
            | Some _, Some t ->
              (base, conditions @ more @ [ node (Ast.Call (name_of (define "t" t), [ name_of x ])) ], equations @ equal)
            | _ -> ((if base = None then base' else base), conditions @ more, equations @ equal))
          (None, [], []) es
      | Some (f, [ l; r ]) when operation place vars f = Some "=" ->
        let l = portable place (x :: vars) l and r = portable place (x :: vars) r in
        (None, [], [ (l, r) ])
      | Some (f, [ y ]) when is_x y && constant place (x :: vars) f <> None ->
        (Some (some (constant place vars f)), [], [])
      | _ -> (None, [ portable place (x :: vars) e ], [])
    in
    match (strip t).node with
    | Fn ([ y ], body) -> part place (replace_names [ (y, name_of x) ] body)
    | _ -> (
      let through f args =
        match inlined place vars f args with Some (place, body) -> says place vars body x | None -> raise Not_flat
      in
      match constant place vars t with
      | Some f -> (
        match w.code f with
        | Some ([ y ], body, _) when not (recursive w f) -> (
          match part f (replace_names [ (y, name_of x) ] body) with
          | Some _, _, _ :: _ as r -> r
          | _ -> (Some f, [], []))
        | _ -> (Some f, [], []))
      | None -> (
        match call t with
        | Some (f, args) -> through (some (constant place vars f)) args
        | None -> raise Not_flat))
  in
  let add law place t x =
    let vars = List.map fst law.about_ in
    let base, conditions, equations = says place vars t x in
    { law with
      about_ = law.about_ @ [ (x, some base) ];
      conditions = law.conditions @ conditions;
      equations = law.equations @ equations }
  in
  let nested = ref false in
  let rec laws law =
    let vars = List.map fst law.about_ and place = law.place in
    let e = strip law.goal in
    match e.node with
    | Call (f, es) -> (
      match operation place vars f, es with
      | Some "and", es -> List.concat_map (fun goal -> laws { law with goal }) es
      | Some "sub", [ t; l ] ->
        nested := true;
        let l = strip l in
        let ps, body =
          match l.node with
          | Fn (ps, body) -> (ps, body)
          | _ -> ([ "%x" ], node (Call (l, [ name_of "%x" ])))
        in
        let types =
          match ps, (strip t).node with
          | [ _ ], _ -> [ t ]
          | _, Call (f, ts)
            when List.mem (operation place vars f) [ Some "product"; Some "×" ] && List.compare_lengths ps ts = 0 -> ts
          | _ -> raise Not_flat
        in
        let xs = List.map (fun _ -> fresh "x") ps in
        let law = List.fold_left2 (fun law t x -> add law place t x) law types xs in
        laws { law with goal = replace_names (List.combine ps (List.map name_of xs)) body }
      | _ -> (
        match constant place vars f with
        | Some g when w.code g <> None -> (
          (* Only for what is inside. *)
          let before = !nested in
          nested := false;
          let found =
            match inlined place vars g es with
            | Some (place, goal) -> laws { law with place; goal }
            | None -> []
          in
          if !nested then found else begin nested := before; [ law ] end)
        | _ -> [ law ]))
    | _ -> [ law ]
  in
  (* Leave out the numbers that an equation gives. *)
  let simple law =
    let variable (e : Ast.t) = match e.node with Name x when List.mem_assoc x law.about_ -> Some x | _ -> None in
    let is_constant (e : Ast.t) =
      match e.node with
      | Name x -> (match List.assoc_opt x s.values with
          | Some f -> (match w.constant f with Some (`Num _) -> true | _ -> false)
          | None -> false)
      | _ -> false
    in
    let rec go law = function
      | [] -> law
      | (l, r) :: rest -> (
        let l, r = if variable l <> None || is_constant l then (r, l) else (l, r) in
        let instead x value =
          let put = replace_names [ (x, value) ] in
          let t = List.assoc x law.about_ in
          go
            { law with
              about_ = List.remove_assoc x law.about_;
              conditions = List.map put law.conditions @ [ node (Call (name_of (define "t" t), [ value ])) ];
              goal = put law.goal }
            (List.map (fun (l, r) -> (put l, put r)) rest)
        in
        match variable r with
        | Some x when not (mentions x l) -> instead x l
        | _ ->
          if is_constant r then begin
            let same_side (_, r') = Ast.same r r' in
            let same, others = List.partition same_side rest in
            let equal = if same = [] then [ (l, r) ] else List.map (fun (l', _) -> (l', l)) same in
            go { law with equations = law.equations @ equal } others
          end
          else go { law with equations = law.equations @ [ (l, r) ] } rest)
    in
    go { law with equations = [] } law.equations
  in
  let whole law =
    let law = simple law in
    let equal (l, r) = node (Ast.Call (node (Op "="), [ l; r ])) in
    let given = law.conditions @ List.map equal law.equations in
    let body =
      List.fold_right
        (fun c body ->
          node (Get (node (Map { pairs = [ (node (Bool true), body); (node (Bool false), node (Bool true)) ]; default = None }), c)))
        given law.goal
    in
    let xs, ts = List.split law.about_ in
    (w.product ts, some (w.derive law.place xs body s.values))
  in
  match w.code law with
  | None -> None
  | Some (ps, body, _) -> (
    match
      let types =
        match ps, w.view a with
        | [ _ ], _ -> [ a ]
        | _, Product ts when List.compare_lengths ps ts = 0 -> ts
        | _ -> raise Not_flat
      in
      let xs = List.map (fun _ -> fresh "x") ps in
      let start = { about_ = []; conditions = []; equations = []; place = law; goal = body } in
      let start =
        List.fold_left2 (fun l t x -> add l law (name_of (define "t" t)) x) start types xs
      in
      let refined = start.equations <> [] in
      let all = laws { start with goal = replace_names (List.combine ps (List.map name_of xs)) body } in
      if (!nested || refined) then Some (List.map whole all) else None
    with
    | r -> r
    | exception Not_flat -> None)

(* ---- answers ---- *)

(* Is every a also a b? If not, `Not has a value that shows it. *)
(* Laws about all structures of a kind, see Symbolic. *)
type structures = {
  decide : 'f. 'f world -> 'f -> 'f -> [ `Proven | `Not of Value.t | `Undecided ];
}

let structures = ref { decide = (fun _ _ _ -> `Undecided) }

(* How many questions this one is inside of, and itself. *)
let asked_inside = ref 0

let inside_question f =
  incr asked_inside;
  Fun.protect f ~finally:(fun () -> decr asked_inside)

let rec decide_alone w a b =
  progress := None;
  match ask_all w a b with
  | (`Proven | `Not _) as r -> r
  | `Undecided -> (
    if proven w a b then `Proven
    else if recursive_in w b <> [] && numeric_law ~law_for:induction_for w a b = `Proven then `Proven
    else
      let got_to = !progress in
      let r =
        (* To try values takes long if there are many variables, so a proof comes
           first. A value from [witness] is the simplest to show. *)
        match numeric_law w a b with
        | `Proven -> `Proven
        | r -> (
          match witness w a b, r with
          | Some v, _ -> `Not v
          | None, `Undecided when proven_flat w a b -> `Proven
          | None, `Undecided -> !structures.decide w a b
          | None, r -> r)
      in
      (* The questions in between may have asked others. *)
      progress := if r = `Undecided then got_to else None;
      r)

(* Not for a question inside another one: that is asked for many values. Each law
   has its own limit. *)
and proven_flat w a b =
  !asked_inside = 1 && w.steps.next = None && w.steps.shown = []
  &&
  match flat w a b with
  | None | Some [] -> false
  | Some laws ->
    let before = !total in
    let holds (a, b) =
      total := 0;
      match inside_question (fun () -> decide_alone w a b) with `Proven -> true | _ -> false
    in
    Fun.protect ~finally:(fun () -> total := before) (fun () -> List.for_all holds laws)

(* The values that the claims next to the one that is being checked are about.
   One of them may show that this one is false. [search] runs the search with
   them, and can end it. *)
type mentioned = {
  values : Value.t list Lazy.t;
  search : (unit -> Value.t option) -> Value.t option;
}

let none = { values = lazy []; search = (fun f -> f ()) }
let mentioned = ref none

let mentioning m f =
  let before = !mentioned in
  mentioned := m;
  Fun.protect f ~finally:(fun () -> mentioned := before)

(* The tests look for mistakes in the proofs: they try values for every law that
   counts as proven, see test/trial.ml. Nothing else sets this. *)
type trial = {
  at : Ast.pos -> unit;  (* where the program is; it is called before the others *)
  law : 'f. 'f world -> 'f -> 'f -> unit;  (* every a is a b *)
  theorem : 'f. 'f world -> ('f * 'f) list -> 'f -> 'f -> 'f -> unit;
      (* a theorem is made: the steps that are theorems about the same type, its
         type, the law with its steps, and what it says *)
  assume : 'f. 'f world -> 'f -> 'f -> unit;  (* this is assumed for every a *)
  answers : 'f. 'f world -> 'f -> unit;  (* it answers every value, see [is_type] *)
  refuted : 'f. 'f world -> 'f -> 'f -> Value.t -> unit;
      (* not every a is a b: the value is an a for which b is false *)
  about_types : 'f. 'f world -> string -> 'f list -> 'f -> 'f -> (unit -> bool) -> unit;
      (* a law about all types: what it is about, its type and the law itself, and
         whether there is a type for which it is false *)
}

let trial : trial option ref = ref None

(* Run this next to the program: afterwards everything is as it was. *)
let trying ?(at = true) w f =
  match !trial with
  | None -> ()
  | Some t ->
    let before = (!total, !work, !nested, !progress, !preferred, !mentioned, !asked_inside) in
    trial := None;
    total := 0;
    nested := true;  (* it sets [total] itself *)
    mentioned := none;
    asked_inside := 1;  (* what is asked now is inside this question *)
    Fun.protect
      (fun () -> w.apart (fun pos -> if at then t.at pos; f t))
      ~finally:(fun () ->
        let a, b, c, d, e, g, h = before in
        total := a; work := b; nested := c; progress := d; preferred := e; mentioned := g; asked_inside := h;
        trial := Some t)

(* An assumption needs no proof, but only what names it may use it. *)
let assuming w (a, statement) = trying ~at:false w (fun t -> t.assume w a statement)

(* What is proven, with this theorem. *)
let with_theorem ?(steps = []) w (a, law, statement) laws =
  let base = match w.cover a with Some c -> c.base | None -> a in
  let steps = List.filter (fun (b, _) -> w.same a b || w.same base b) steps in
  trying ~at:false w (fun t -> t.theorem w steps a law statement);
  with_law w (a, statement) laws

let decide_plain w a b =
  let { values; search } = !mentioned in
  altogether @@ fun () ->
  inside_question @@ fun () ->
  mentioning none @@ fun () ->
  let shown v = trying w (fun t -> t.refuted w a b v); `Not v in
  match decide_alone w a b with
  | `Proven ->
    (* A step of a law is tried with the law itself. *)
    if w.steps.next = None then trying w (fun t -> t.law w a b);
    `Proven
  | `Undecided -> (
    let values = Lazy.force values in
    let tried v = List.exists (equal v) candidates in
    if List.for_all tried values then `Undecided
    else match search (fun () -> refuted w a b values) with Some v -> shown v | None -> `Undecided)
  | `Not v -> shown v

(* A law about classes is one about what they are made of. *)
let decide w a b =
  match w.cover a with
  | None -> decide_plain w a b
  | Some c -> (match decide_plain w c.base (c.onto b) with `Not v -> `Not (c.written v) | r -> r)

(* The claims in a law, from the first to the last. Those in a function that the
   law makes are not for all values of the law, so they are no steps. *)
let steps_of w law =
  let rec go (e : Ast.t) =
    match e.node with
    | Let { items; body } when Ast.names_of_let items = [] ->
      List.concat_map (function Ast.Claim (pos, l, r) -> go l @ go r @ [ (pos, l) ] | _ -> []) items @ go body
    | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Name _ | Import _ | Export _ | Open _ | From _ | Fn _ | Let _ -> []
    | Paren e | Infix (_, e) | Defer e | Defers (_, e) -> go e
    | Call (f, es) -> List.concat_map go (f :: es)
    | Tuple es | List es -> List.concat_map go es
    | Get (a, b) -> go b @ go a
    | Map { pairs; default } ->
      List.concat_map (fun (k, v) -> go k @ go v) pairs @ List.concat_map go (Option.to_list default)
  in
  match w.code law with
  (* A law that uses itself may do so for values that it is not proven for. *)
  | Some (_, body, _) when not (List.exists (w.same law) (reached w law)) -> go body
  | _ -> []

let place (pos : Ast.pos) = Printf.sprintf "%d:%d" pos.line pos.col

(* ---- the same words ----

   A claim as it is written, where each variable stands for what is written for
   it, and a function can be replaced by its body. If two of these are the same,
   the values are, whatever they are. Nothing is computed, so nothing has to be
   known about a function that calls itself. *)
type 'f text =
  | Var of string
  | Is of 'f
  | Word of Ast.node  (* a number, a character, a string or a Boolean *)
  | App of 'f text * 'f text list
  | Row of 'f text list
  | Line of 'f text list
  | Function_of of int * ('f text list -> 'f text)
  | Choice of 'f text * ('f text * 'f text) list * 'f text option
  | Class_with of 'f * 'f text  (* what is in this quotient the class of this *)
  | If_all of 'f text list * 'f text  (* what a theorem says, under conditions *)
  | Claimed of 'f text list * 'f text  (* claim(a, b, x) *)
  | Other

let vars_made = ref 0
let new_var () = incr vars_made; Var (Printf.sprintf "%%%d" !vars_made)

(* How often a function is replaced by its body, and how many theorems one after
   another can show a condition. *)
let max_opened = 8
let max_shown = 4

let rec read ((vars, outside) as scope) (e : Ast.t) =
  let e = strip e in
  match e.node with
  | Name x when List.mem_assoc x vars -> List.assoc x vars
  | Name _ | Op _ -> (match outside e with Some f -> Is f | None -> Other)
  | Num _ | Bool _ | Str _ | Chr _ -> Word e.node
  | Call (f, es) -> App (read scope f, List.map (read scope) es)
  | Tuple es -> Row (List.map (read scope) es)
  | List es -> Line (List.map (read scope) es)
  (* All parameters have to be used, so that no argument gets lost: it could be an error. *)
  | Fn (ps, body) when List.for_all (fun p -> mentions p body) ps ->
    Function_of (List.length ps, fun ts -> read (List.combine ps ts @ vars, outside) body)
  | Get ({ node = Map { pairs; default }; _ }, k) ->
    Choice (read scope k, List.map (fun (k, v) -> (read scope k, read scope v)) pairs, Option.map (read scope) default)
  | Let { items; body } ->
    let claim = function Ast.Claim (_, e, { node = Bool true; _ }) -> Some (read scope e) | _ -> None in
    let claims = List.map claim items in
    if List.exists Option.is_none claims then Other else Claimed (List.map Option.get claims, read scope body)
  | _ -> Other

(* What a call gives, one function further *)
let rec opened_once w = function
  | App (Function_of (n, f), ts) when List.length ts = n -> Some (f ts)
  | App (Is f, ts) -> (
    match w.code f, w.constant f, ts with
    | Some (ps, body, outside), _, _ when List.compare_lengths ps ts = 0 && List.for_all (fun p -> mentions p body) ps ->
      Some (read (List.combine ps ts, outside) body)
    | _, Some (`Class_of q), [ t ] -> Some (Class_with (q, t))
    | _, Some (`On (_, g)), _ when (match w.constant g with Some (`Class_of _) -> true | _ -> false) -> opened_once w (App (Is g, ts))
    | _, Some (`Lift (_, f) | `On (_, f)), _ -> lifted w f ts
    | _ -> None)
  | App ((App _ as f), ts) -> Option.map (fun f -> App (f, ts)) (opened_once w f)
  | _ -> None

(* A lifted function takes the members of the classes. It is proven to give the
   same for all of them, and so are the claims in it. *)
and lifted w f ts =
  let rec member fuel t =
    match t with
    | Class_with (_, t) -> Some t
    | _ when fuel = 0 -> None
    | _ -> Option.bind (opened_once w t) (member (fuel - 1))
  in
  match w.constant f with
  | Some (`Lift (_, f)) -> lifted w f ts
  | _ -> (
    let members = List.map (member max_opened) ts in
    match w.code f with
    | Some (ps, body, outside) when List.compare_lengths ps ts = 0 && List.for_all Option.is_some members ->
      let rec without_claims = function Claimed (_, t) -> without_claims t | t -> t in
      if List.for_all (fun p -> mentions p body) ps then
        Some (without_claims (read (List.combine ps (List.map Option.get members), outside) body))
      else None
    | _ -> None)

let same_text w a b =
  let rec same fuel a b =
    let all xs ys = List.compare_lengths xs ys = 0 && List.for_all2 (same fuel) xs ys in
    match a, b with
    | Var x, Var y -> x = y
    | Is f, Is g -> w.same f g
    | Word (Num p), Word (Num q) -> Q.equal p q
    | Word a, Word b -> a = b
    | Row xs, Row ys | Line xs, Line ys -> all xs ys
    | Class_with (q, a), Class_with (r, b) when w.same q r && same fuel a b -> true
    | Function_of (n, f), Function_of (m, g) ->
      let xs = List.init n (fun _ -> new_var ()) in
      n = m && same fuel (f xs) (g xs)
    | Choice (k, pairs, default), Choice (k', pairs', default') ->
      same fuel k k'
      && all (List.map fst pairs) (List.map fst pairs')
      && all (List.map snd pairs) (List.map snd pairs')
      && all (Option.to_list default) (Option.to_list default')
    | App (f, xs), App (g, ys) when same_function f g -> all xs ys
    | (App _, _ | _, App _) when fuel > 0 -> (
      match opened_once w a, opened_once w b with
      | Some a', _ when same (fuel - 1) a' b -> true
      | _, Some b' -> same (fuel - 1) a b'
      | _ -> false)
    | _ -> false
  and same_function f g =
    match f, g with
    | Is f, Is g -> w.same f g
    | Var x, Var y -> x = y
    | App (f, xs), App (g, ys) ->
      same_function f g && List.compare_lengths xs ys = 0 && List.for_all2 (same 0) xs ys
    | _ -> false
  in
  same max_opened a b

(* The call of a function without a body that this is, such as and(p, q) for a
   condition with a name of its own *)
let opened w t =
  let rec go fuel t = match opened_once w t with Some t when fuel > 0 -> go (fuel - 1) t | _ -> t in
  go max_opened t

let all_of w t =
  let rec go fuel t =
    match opened w t with
    | App (Is f, ts) when fuel > 0 && w.name f = Some "and" -> List.concat_map (go (fuel - 1)) ts
    | _ -> [ t ]
  in
  go max_opened t

(* The conditions, the steps and the claim *)
let rec parts (e : Ast.t) =
  match (strip e).node with
  | Let { items; body } when Ast.names_of_let items = [] ->
    let ps, shown, claim = parts body in
    (ps, items @ shown, claim)
  | Get ({ node = Map { pairs = [ ({ node = Bool true; _ }, body); ({ node = Bool false; _ }, { node = Bool true; _ }) ]; default = None }; _ }, p) ->
    let ps, shown, claim = parts body in
    (p :: ps, shown, claim)
  | _ -> ([], [], strip e)

(* That these are values of type a, or the parts of one *)
let members_of w a = function
  | [ e ] -> [ App (Is a, [ e ]) ]
  | es -> (
    match w.view a with
    | Product ts when List.compare_lengths ts es = 0 -> List.map2 (fun t e -> App (Is t, [ e ])) ts es
    | _ -> [ App (Is a, [ Row es ]) ])

(* What the law says, where its variables stand for themselves *)
let law_text (xs, _, outside) e = read (List.map (fun x -> (x, Var x)) xs, outside) e

(* What is known where the law claims this step: the types of its variables, its
   conditions and the steps before. *)
let known_at w a law step =
  match w.code law with
  | None -> None
  | Some ((xs, body, _) as code) ->
    let rec go facts (e : Ast.t) =
      match (strip e).node with
      | Let { items; body } when Ast.names_of_let items = [] ->
        let rec claims facts = function
          | [] -> go facts body
          | Ast.Claim (_, l, { node = Bool true; _ }) :: _ when l == step -> Some facts
          | Ast.Claim (_, l, { node = Bool true; _ }) :: rest -> claims (law_text code l :: facts) rest
          | _ :: rest -> claims facts rest
        in
        claims facts items
      | Get ({ node = Map { pairs = [ ({ node = Bool true; _ }, body); ({ node = Bool false; _ }, _) ]; default = None }; _ }, p) ->
        go (law_text code p :: facts) body
      | _ -> None
    in
    Option.map (fun facts -> (facts, law_text code step)) (go (members_of w a (List.map (fun x -> Var x) xs)) body)

(* Do these facts say p in the same words? A fact can be a theorem, whose
   conditions are to be shown in the same way. What holds for all values of a
   type is shown for one that nothing else is known about. *)
let rec is_shown ?(fuel = max_shown) w facts p =
  let is_shown = is_shown ~fuel:(fuel - 1) w in
  let theorem t =
    match opened w t with
    | App (Is f, es) -> (match w.constant f with Some (`Theorem (a, says, assumed)) -> Some (a, says, assumed, es) | _ -> None)
    | _ -> None
  in
  let shows q fact =
    same_text w q fact
    ||
    match opened w fact with
    | If_all (given, claim) when fuel > 0 -> List.exists (same_text w q) (all_of w claim) && List.for_all (is_shown facts) given
    | _ -> (
    match theorem fact with
    | Some (_, says, _, es) when fuel > 0 -> (
      match w.code says with
      | Some (ys, body, there) when List.compare_lengths ys es = 0 ->
        let given, _, claim = parts body in
        let read = read (List.combine ys es, there) in
        List.exists (same_text w q) (all_of w (read claim)) && List.for_all (fun p -> is_shown facts (read p)) given
      | _ -> false)
    | _ -> false)
  in
  (* sub(T, f), and functions(T, B)(f): the values, what is known about them, and
     what is said about them *)
  let for_each t =
    match opened w t with
    | App (Is g, [ t; f ]) when w.name g = Some "sub" -> (
      match f, t with
      | Function_of (n, _), App (Is g, ts) when n > 1 && w.name g = Some "product" && List.length ts = n -> Some (ts, fun xs -> App (f, xs))
      | Function_of (n, _), _ when n > 1 -> None
      | _ -> Some ([ t ], fun xs -> App (f, xs)))
    | App (Is g, [ f ]) -> (
      match w.view g with
      | Arrow (a, b) -> Some ([ Is a ], fun xs -> App (Is b, [ App (f, xs) ]))
      | _ -> None)
    | _ -> None
  in
  let one q =
    List.exists (fun fact -> List.exists (shows q) (all_of w fact)) facts
    || (fuel > 0
       &&
       match for_each q, theorem q with
       | Some (ts, says), _ ->
         let xs = List.map (fun _ -> new_var ()) ts in
         let about_xs fact =
           List.filter_map
             (fun part ->
               match for_each part with
               | Some (ts', says) when List.compare_lengths ts ts' = 0 && List.for_all2 (same_text w) ts ts' -> Some (says xs)
               | _ -> None)
             (all_of w fact)
         in
         is_shown (List.map2 (fun t x -> App (t, [ x ])) ts xs @ List.concat_map about_xs facts @ facts) (says xs)
       (* A theorem is true for each value that it is about. *)
       | None, Some (a, _, None, es) -> List.for_all (is_shown facts) (members_of w a es)
       | None, _ -> (
         match opened w q with
         (* Two classes are equal if their members are related. *)
         | App (Is g, [ a; b ]) when w.name g = Some "=" -> (
           let rec class_ t =
             match opened w t with
             | Claimed (claims, t) -> Option.map (fun (more, c) -> (claims @ more, c)) (class_ t)
             | Class_with (q, a) -> Some ([], (q, a))
             | _ -> None
           in
           match class_ a, class_ b with
           | Some (claims, (q, a)), Some (claims', (r, b)) when w.same q r -> (
             match w.constant q with
             | Some (`Quotient (t, rel, true)) ->
               List.for_all (is_shown facts) (claims @ claims' @ [ App (Is t, [ a ]); App (Is t, [ b ]); App (Is rel, [ a; b ]) ])
             | _ -> false)
           | _ -> false)
         | App (Is g, ts) when w.name g = Some "or" ->
           let denied t = match opened w t with App (Is g, [ p ]) when w.name g = Some "not" -> Some p | _ -> None in
           let given = List.filter_map denied ts in
           given <> [] && List.exists (fun t -> denied t = None && is_shown (given @ facts) t) ts
         | _ -> false))
  in
  List.for_all one (all_of w p)

(* Do the steps before this one say it? *)
let is_said w a law step = match known_at w a law step with Some (facts, p) -> is_shown w facts p | None -> false

(* A step thm(e) can say the claim itself, about the same values written in
   another way: P(2 * (n + 1)) is P((2 * n) + 2). Then nothing has to be known
   about P, only that the values are equal. This gives what is left to prove, for
   each such step: the conditions of the theorem, and an equation for each pair
   of values. The step itself is proven already, so e is something that the
   theorem is about. Before that, it says if the steps say all of the claim
   themselves, so that nothing is left to prove. *)
let instances w a law steps =
  let exception Differs in
  let if_ p a b = node (Get (node (Map { pairs = [ (node (Bool true), a); (node (Bool false), b) ]; default = None }), p)) in
  let theorem outside f =
    match Option.bind (outside f) w.constant with Some (`Theorem (_, says, _)) -> Some says | _ -> None
  in
  (* What a theorem says in a step thm(e), where its variables stand for the parts of e *)
  let step_text code (ys, _, there) es =
    if List.compare_lengths ys es <> 0 then None
    else Some (read (List.map2 (fun y e -> (y, law_text code e)) ys es, there))
  in
  let facts_of ((xs, body, _) as code) =
    let given, shown, _ = parts body in
    members_of w a (List.map (fun x -> Var x) xs)
    @ List.map (law_text code) (given @ List.filter_map (function Ast.Claim (_, step, { node = Bool true; _ }) -> Some step | _ -> None) shown)
  in
  let same_claim ((xs, claim, outside) as code) (ys, claim', there) es =
    let pairs = ref [] in
    let as_given a b =
      match step_text code (ys, claim', there) es with
      | Some there -> same_text w (law_text code a) (there b)
      | None -> false
    in
    let is_bound names (e : Ast.t) = match e.node with Name x -> List.mem x names | _ -> false in
    let has_name (e : Ast.t) = match e.node with Name _ | Op _ -> true | _ -> false in
    (* A call of a function, and not a computation such as (2 * n) + 1 *)
    let is_plain f = has_name f && match f.node with
      | Name o | Op o -> not (List.mem o [ "+"; "-"; "*"; "/"; "div"; "mod"; "neg"; "abs" ])
      | _ -> false
    in
    let rec go (a : Ast.t) (b : Ast.t) =
      let a = strip a and b = strip b in
      let all xs ys = if List.compare_lengths xs ys = 0 then List.iter2 go xs ys else raise Differs in
      match a.node, b.node with
      | _ when as_given a b -> ()
      | _ when is_bound xs a || is_bound ys b -> pairs := (a, b) :: !pairs
      | (Name _ | Op _), (Name _ | Op _) -> (
        match outside a, there b with Some f, Some g when w.same f g -> () | _ -> raise Differs)
      | (Bool _ | Str _ | Chr _), (Bool _ | Str _ | Chr _) -> if a.node <> b.node then raise Differs
      | (Tuple es, Tuple es') | (List es, List es') -> all es es'
      | Call (f, es), Call (g, es') when is_plain (strip f) && is_plain (strip g) ->
        if is_bound xs (strip f) || is_bound ys (strip g) then raise Differs;
        go f g;
        all es es'
      | Call (f, es), Call (g, es') when goes_on f && goes_on g -> (
        (* A function that is made or given here, such as near(d)(x, y) *)
        let before = !pairs in
        try go_function f g; all es es' with Differs -> pairs := (a, b) :: before)
      | (Num _ | Call _), (Num _ | Call _) -> pairs := (a, b) :: !pairs
      | _ -> raise Differs
    and goes_on f = match (strip f).node with Call _ | Name _ -> true | _ -> false
    (* Equal functions, without asking about all their values *)
    and go_function f g =
      let f = strip f and g = strip g in
      match f.node, g.node with
      | _ when as_given f g -> ()
      | _ when is_bound xs f || is_bound ys g -> raise Differs
      | Call _, Call _ | Name _, Name _ -> go f g
      | _ -> raise Differs
    in
    match go claim claim' with () -> Some !pairs | exception Differs -> None
  in
  let left facts ((xs, body, outside) as code) (_, step) =
    match (strip step).node with
    | Call (f, es) when not (List.exists (fun x -> mentions x f) xs) ->
      Option.bind (theorem outside f) @@ fun says ->
      Option.bind (w.code says) @@ fun (ys, body', there) ->
      let given, shown, claim = parts body and given', _, claim' = parts body' in
      let is_open p =
        match step_text code (ys, body', there) es with
        | Some there -> not (is_shown w facts (there p))
        | None -> true
      in
      let given' = List.filter is_open given' in
      (* The claim can be a part of what the theorem says. *)
      let rec conjuncts (e : Ast.t) =
        match (strip e).node with
        | Call (f, es) when Option.bind (there f) w.name = Some "and" -> List.concat_map conjuncts es
        | _ -> [ e ]
      in
      let claims = match conjuncts claim' with [ _ ] -> [ claim' ] | parts -> claim' :: parts in
      Option.bind (List.find_map (fun claim' -> same_claim (xs, claim, outside) (ys, claim', there) es) claims) @@ fun pairs ->
      (* What the theorem says about its variables is a function of them here. *)
      let values = ref [] in
      let at_step e =
        let x = Printf.sprintf "%%%d" (List.length !values) in
        Option.iter (fun f -> values := (x, f) :: !values) (w.derive says ys e []);
        node (Call (name_of x, es))
      in
      let must = List.map at_step given' @ List.map (fun (a, b) -> node (Call (node (Op "="), [ a; at_step b ]))) pairs in
      let all = List.fold_right (fun p rest -> if_ p rest (node (Bool false))) must (node (Bool true)) in
      (* The other steps can show the conditions. *)
      let others = List.filter (function Ast.Claim (_, l, _) -> l != step | _ -> false) shown in
      let all = if others = [] || given' = [] then all else node (Let { items = others; body = all }) in
      Option.map
        (fun left -> (must <> [], left))
        (w.derive law xs (List.fold_right (fun p rest -> if_ p rest (node (Bool true))) given all) !values)
    | _ -> None
  in
  match w.code law with
  | None -> (false, [])
  | Some ((_, body, _) as code) ->
    let _, _, claim = parts body in
    let facts = facts_of code in
    let ways = List.filter_map (left facts code) steps in
    (List.exists (fun (is_open, _) -> not is_open) ways || is_shown w facts (law_text code claim), List.map snd ways)

(* This step as a law of its own, without the other steps and without the conditions
   that are about recursive functions. To follow these takes much work, and a step
   such as k + 1 > 0 often does not need them, or that the values of a theorem are of
   its types. *)
let alone w law step =
  match w.code law with
  | None -> None
  | Some (xs, body, outside) ->
    let given, _, _ = parts body in
    let follows (e : Ast.t) =
      let used = List.filter (fun x -> not (List.mem x xs)) (names_in e) in
      List.exists
        (fun x -> match outside (name_of x) with Some f -> List.exists (recursive w) (f :: reached w f) | None -> false)
        used
    in
    let simple = List.filter (fun p -> not (follows p)) given in
    let if_ p a b = node (Get (node (Map { pairs = [ (node (Bool true), a); (node (Bool false), b) ]; default = None }), p)) in
    w.derive law xs (List.fold_right (fun p rest -> if_ p rest (node (Bool true))) simple step) []

(* What `proof` asks. Each step of the law is proven first, and used after
   that. The law is false for a value for which a step is false. If a claim
   shows that, `Not has the place of it. *)
let prove w a law =
  match steps_of w law with
  | [] -> (match decide w a law with `Not v -> `Not (v, None) | (`Proven | `Undecided) as r -> r)
  | steps ->
    let instances = lazy (instances { w with steps = { shown = List.map snd steps; next = None } } a law steps) in
    let instance () =
      let w = { w with steps = { shown = List.map snd steps; next = None } } in
      List.exists (fun left -> decide w a left = `Proven) (snd (Lazy.force instances))
    in
    let whole = law and whole_type = a in
    (* The steps are in the law itself, also if it is about classes. *)
    let a, law, written =
      match w.cover a with None -> (a, law, Fun.id) | Some c -> (c.base, c.onto law, c.written)
    in
    let at = ref None in
    let answer f v =
      if not (w.same f law) then w.answer f v
      else begin
        broken := None;
        match w.answer f v with
        | `Fails when !broken <> None -> at := !broken; `Bool false
        | r -> at := None; r
      end
    in
    let w = { w with answer } in
    let failed v = ignore (answer law v); `Not (written v, !at) in
    let rec go shown = function
      | [] -> (
        let by_a_step () =
          trying w (fun t -> t.law { w with steps = { shown; next = None } } whole_type whole);
          `Proven
        in
        if fst (Lazy.force instances) then by_a_step ()
        else
          match decide_plain { w with steps = { shown; next = None } } a law with
          | `Not v -> failed v
          | `Undecided when instance () -> by_a_step ()
          | (`Proven | `Undecided) as r -> r)
      | (pos, step) :: rest -> (
        let w = { w with steps = { shown; next = Some step } } in
        let answer =
          if is_said w whole_type whole step then `Proven
          else if
            (* [next] is not in this law: the kernel gets the whole law, with its steps. *)
            match alone w law step with
            | Some law -> decide_plain { w with laws = []; steps = { shown = []; next = Some step } } a law = `Proven
            | None -> false
          then `Proven
          else
            match decide_plain w a law with
            (* Many laws and steps can hide the few that a step needs, and it often needs none. *)
            | `Undecided when w.laws <> [] || shown <> [] -> (
              match decide_plain { w with laws = [] } a law with
              | `Undecided when shown <> [] -> decide_plain { w with laws = []; steps = { shown = []; next = Some step } } a law
              | answer -> answer)
            | answer -> answer
        in
        match answer with
        | `Proven -> go (step :: shown) rest
        | `Not v -> failed v
        | `Undecided ->
          let how_far = match !progress with Some s -> "; " ^ s | None -> "" in
          progress := Some (Printf.sprintf "the claim at %s is not proven%s" (place pos) how_far);
          `Undecided)
    in
    go [] steps

(* The same statement, up to the names of its variables. *)
let same_statement w f g =
  match w.code f, w.code g with
  | Some (ps, a, outside), Some (qs, b, outside') when List.compare_lengths ps qs = 0 ->
    let names = List.combine ps qs in
    let rec go (a : Ast.t) (b : Ast.t) =
      let a = strip a and b = strip b in
      let all xs ys = List.compare_lengths xs ys = 0 && List.for_all2 go xs ys in
      let free () = match outside a, outside' b with Some x, Some y -> w.same x y | _ -> false in
      match a.node, b.node with
      | Name x, Name y -> (
        match List.assoc_opt x names with
        | Some z -> z = y
        | None -> (not (List.mem y qs)) && free ())
      | Name x, _ when List.mem x ps -> false
      | _, Name y when List.mem y qs -> false
      | (Name _ | Op _), (Name _ | Op _) -> free ()
      | Num x, Num y -> Q.equal x y
      | (Bool _ | Str _ | Chr _), (Bool _ | Str _ | Chr _) -> a.node = b.node
      | Call (f, xs), Call (g, ys) -> go f g && all xs ys
      | Tuple xs, Tuple ys | List xs, List ys -> all xs ys
      | Get (m, k), Get (n, l) -> go m n && go k l
      | Map { pairs = p; default = None }, Map { pairs = q; default = None } ->
        all (List.map fst p) (List.map fst q) && all (List.map snd p) (List.map snd q)
      | _ -> false
    in
    go a b
  | _ -> false

(* The message for a law that is false for this value. *)
let false_law v = function
  | None -> Printf.sprintf "the law does not hold for %s" v
  | Some pos -> Printf.sprintf "the law does not hold for %s: the claim at %s is false" v (place pos)

(* Does f give a member of b for every member of a? [gives] asks this about one
   member, and [defined] is true if f gives anything. *)
let maps_into w a ~gives ~defined =
  let a, gives, defined =
    match w.cover a with Some c -> (c.base, c.onto gives, c.onto defined) | None -> (a, gives, defined)
  in
  match decide w a gives with
  | `Undecided ->
    let fails v = holds w a v = Some true && w.answer defined v = `Fails in
    let values =
      limited (fun () ->
          match members w depth a with Some vs -> vs | None -> samples w nesting a @ candidates)
    in
    if List.exists fails values then Some false else None
  | `Proven -> Some true
  | `Not _ -> Some false

(* The value y of type s with op(x, y) = e. That is what [is] asks, and [f] is
   the function that gives it. *)
let inverse w (s, op, e) f ~is x =
  let w = { w with constant = (fun g -> if g == f then Some (`Inverse (s, op, e)) else w.constant g) } in
  let right y = holds w s y = Some true && holds w is y = Some true in
  altogether @@ fun () ->
  match limited (fun () -> members w depth s) with
  | Some ys -> List.find_opt right ys
  | None -> (
    let found = ref None in
    let result t =
      match closed t with
      | Some y when !found = None && right y -> found := Some y
      | _ -> ()
    in
    match term_of_value x with
    | exception No_answer -> None
    | x ->
      let nothing _ = None in
      ignore
        (limited (fun () ->
             by_cases ~result w nothing (fun _ -> false) [] (fun _ lo hi -> simplest lo hi) (fun _ -> true)
               s f x));
      !found)

(* The same in a set with quotients in it. The answer is what is found in the
   base of its cover. *)
let inverse_class w (s, op, e) f ~is x =
  match w.cover s with
  | None -> None
  | Some c -> (
    let w = { w with constant = (fun g -> if g == f then Some (`Inverse (s, op, e)) else w.constant g) } in
    let is = c.onto is in
    let right y = holds w c.base y = Some true && holds w is y = Some true in
    altogether @@ fun () ->
    match limited (fun () -> members w depth c.base) with
    | Some ys -> Option.map c.member (List.find_opt right ys)
    | None ->
      let found = ref None in
      let rec leaves s t =
        match t with
        | Class (q, t) -> (
          match w.constant q with Some (`Quotient (s, _, _)) -> leaves s t | _ -> [ None ])
        | _ ->
          match w.view s, t with
          | Product ss, Parts ts when w.cover s <> None && List.compare_lengths ss ts = 0 ->
            List.concat (List.map2 leaves ss ts)
          | _ -> [ closed t ]
      in
      let result t =
        let ys = leaves s t in
        if !found = None && not (List.mem None ys) then
          match List.filter_map Fun.id ys with
          | [ y ] when right y -> found := Some y
          | ys when right (Value.Tuple ys) -> found := Some (Value.Tuple ys)
          | _ -> ()
      in
      let rec known x =
        match w.constant x with
        | Some (`Num q) -> Poly (Poly.constant q)
        | Some (`Char c) -> Letter (Poly.constant (Q.of_int c))
        | Some (`Bool b) -> Truth (Some b)
        | Some (`Tuple xs) -> Parts (List.map known xs)
        | Some (`Class (q, x)) -> Class (q, known x)
        | Some `Empty -> Items []
        | Some (`Cells xs) -> Items (List.map (fun x -> One (known x)) xs)
        | _ -> raise No_answer
      in
      ignore
        (limited (fun () ->
             by_cases ~result w (fun _ -> None) (fun _ -> false) [] (fun _ lo hi -> simplest lo hi) (fun _ -> true)
               s f (known x)));
      Option.map c.member !found)

(* How many members a type has, if it can be seen to have finitely many. Equal
   ones count once. For classes, [equal] says whether two are equal, or None if
   it does not know, and [set_of] makes a type of a list of them. *)
let size w ~equal ~set_of t =
  let all t =
    each_once := true;
    Fun.protect ~finally:(fun () -> each_once := false) (fun () ->
        altogether (fun () -> limited (fun () -> members w depth t)))
  in
  match w.cover t with
  | None -> Option.map (fun vs -> List.length (distinct vs)) (all t)
  | Some c -> (
    let rec is_new k = function
      | [] -> Some true
      | k' :: more -> (
        match equal k k' with Some false -> is_new k more | Some true -> Some false | None -> None)
    in
    let rec go seen = function
      | [] -> Some (List.length seen)
      | v :: vs ->
        let k = c.member v in
        Option.bind (is_new k seen) (fun yes -> go (if yes then k :: seen else seen) vs)
    in
    (* Of infinitely many members too: a class that is not in the list is added
       to it, until it is proven that there is no other. *)
    let rec add seen =
      Option.bind (set_of seen) (fun listed ->
          match decide_plain w c.base (c.onto listed) with
          | `Proven -> Some (List.length seen)
          | `Undecided -> None
          | `Not v ->
            let k = c.member v in
            if is_new k seen = Some true then add (seen @ [ k ]) else None)
    in
    match all c.base with Some vs -> go [] (distinct vs) | None -> altogether (fun () -> add []))

let sub w a b =
  match decide w a b with `Proven -> Some true | `Not _ -> Some false | `Undecided -> None

(* a < b: every a is a b, and some b is not an a. *)
let strict w a b =
  match sub w a b with Some true -> Option.map not (sub w b a) | r -> r

(* Is this function a type? A type answers every value with a Boolean. It is
   none if it does not do so for a candidate, and it is one if that follows from
   its definition. `Unknown: the checker does not know what a candidate gives. *)
let is_type w f =
  let answers = List.map (w.answer f) candidates in
  if List.exists (function `Other | `Fails -> true | _ -> false) answers then `No
  else if List.mem `Unknown answers then `Unknown
  else if limited (fun () -> asked w ~sure:true depth nothing f) then begin
    trying w (fun t -> t.answers w f);
    `Yes
  end
  else `Unproven

(* `=` on functions that are types: a is a subtype of b, and b of a. A value
   that only one of them has shows that they differ. That they are the same is
   only known if both answer every value. *)
let same_type w a b =
  match is_type w a, is_type w b with
  | `No, _ | _, `No -> `Not_types
  | `Unknown, _ | _, `Unknown -> `Undecided
  | a_is, b_is -> (
    match sub w a b with
    | Some false -> `Answer false
    | r -> (
      match r, sub w b a with
      | _, Some false -> `Answer false
      | Some true, Some true when a_is = `Yes && b_is = `Yes -> `Answer true
      | _ -> `Undecided))

(* Two theorems are equal if they say the same, however they are proven. *)
let same_theorem w (a, p) (b, q) =
  (w.same a b || same_type w a b = `Answer true) && same_statement w p q

(* Do these theorems say the law in the same words, for the same variables? In a
   law about classes, each variable is the class of something. *)
let in_words w theorems a law =
  let read' = read in
  match w.code law with
  | None -> false
  | Some (xs, body, outside) ->
    let given, _, claim = parts body in
    let types = match xs, w.view a with _ :: _ :: _, Product ts when List.compare_lengths ts xs = 0 -> ts | _ -> [ a ] in
    List.compare_lengths types xs = 0
    &&
    let value t x =
      match w.constant t with
      | Some (`Quotient (s, _, true)) -> (Class_with (t, Var x), s)
      | _ -> (Var x, t)
    in
    let values = List.map2 value types xs in
    let vars = List.map2 (fun x (v, _) -> (x, v)) xs values in
    let read = read (vars, outside) in
    let says (b, thm) =
      let types' = match values, w.view b with _ :: _ :: _, Product ts -> ts | _ -> [ b ] in
      match w.code thm with
      | Some (ys, body, there)
        when List.compare_lengths ys xs = 0 && List.compare_lengths types' values = 0
             && List.for_all2 (fun t (_, s) -> w.same t s) types' values ->
        let given, _, claim = parts body in
        let read = read' (List.map2 (fun y x -> (y, Var x)) ys xs, there) in
        Some (If_all (List.map read given, read claim))
      | _ -> None
    in
    let known = List.filter_map says theorems in
    let facts = List.map2 (fun x (_, s) -> App (Is s, [ Var x ])) xs values @ List.map read given @ known in
    known <> [] && is_shown w facts (read claim)

(* The same with what is proven before: each theorem is a type, and what holds
   for all its values. [ask] is the question if none of them says the same. *)
let by_theorems w theorems a law ask =
  let about_a = List.filter (fun (b, _) -> w.same a b || same_type w a b = `Answer true) theorems in
  if List.exists (fun (_, thm) -> same_statement w thm law) about_a then `Proven
  else if in_words w theorems a law then begin
    (* The law is true if these theorems are, which are known to be. *)
    let under b law = List.fold_right (fun (_, thm) law -> w.given thm law) (List.filter (fun (b', _) -> w.same b b') theorems) law in
    trying w (fun t ->
        match w.cover a with
        | Some c when about_a = [] -> t.law w c.base (under c.base (c.onto law))
        | _ -> t.law w a (under a law));
    `Proven
  end
  else
    let w = { w with laws = List.fold_left (fun laws thm -> with_law w thm laws) w.laws theorems } in
    match ask w with
    | `Undecided ->
      let before = !progress in
      (* For a law about classes, also what is known about their members *)
      let about_members =
        match w.cover a with
        | None -> []
        | Some c -> List.filter_map (fun (b, thm) -> if w.same b c.base then Some (b, w.given thm (c.onto law)) else None) theorems
      in
      if List.exists (fun (_, thm) -> decide w a (w.given thm law) = `Proven) about_a
      || List.exists
           (fun (b, law) ->
             (* The theorem is the condition of this law. It is known to be true. *)
             let shown = match w.code law with Some (_, { node = Get (_, p); _ }, _) -> [ p ] | _ -> [] in
             decide_plain { w with steps = { shown; next = None } } b law = `Proven)
           about_members
      then `Proven
      else (progress := before; `Undecided)
    | r -> r

(* The same for something that has to hold, with what the program has proven
   before. That is only asked if there is no answer without it. *)
let by_proven w proven theorems a law ask =
  match by_theorems w theorems a law ask with
  | `Undecided -> (
    let before = !progress in
    match List.filter (fun (b, _) -> w.same a b) (Lazy.force proven) with
    | [] -> `Undecided
    | found ->
      let r = by_theorems w (theorems @ found) a law ask in
      if r = `Undecided then progress := before;
      r)
  | r -> r

(* Is there nothing in these laws of which the value is not known? [is_known]
   says it for one value. *)
let all_known w ~is_known fs =
  let around f =
    match w.code f with
    | None -> true
    | Some (ps, body, outside) ->
      List.for_all
        (fun x ->
          List.mem x ps
          || match outside { Ast.pos = body.pos; node = Name x } with Some v -> is_known v | None -> true)
        (names_in body)
  in
  List.for_all (fun f -> is_known f && List.for_all around (f :: reached w f)) fs

module SMap = Map.Make (String)

type t =
  | Num of Q.t
  | Char of int  (* a Unicode scalar value: 0..1114111 without the surrogates *)
  | Bool of bool
  | Wild
  | Sym of string  (* a text as the key of a map, see [key_of]; no other value *)
  | Tuple of t list  (* the empty tuple is the unit () *)
  | Nil  (* also the empty string *)
  | Cons of cell
  | Map of map
  | Theory of map  (* the value of export(x, y): its names as texts, and no default *)
  | Closure of closure
  | Builtin of builtin
  | Operator of operator
  | Composite of t list  (* in execution order *)
  | Deferred of thunk  (* a pure suspended value, computed at most once *)
  | Waiting of thunk
      (* the argument for a parameter written defer(x), computed when x is used. It
         only stands in an environment, or in the arguments on their way to one *)
  (* Descriptions of effects. They run every time they are reached, and their
     results are never cached. Only the runtime may execute an Io. *)
  | Io of io
  | Seq of t * t  (* effect(e1, e2) with a deferred part *)

and io =
  | Perform of (unit -> t)
  | Bind of t * (t -> t)  (* async: run the effect, pass its value on *)

(* [rest] is a list or a deferred list, which makes infinite lists possible. *)
and cell = { head : t; rest : t }

(* [index] covers scalar keys; other keys are found by scanning. *)
and map = {
  entries : (t * thunk) list;
  index : thunk SMap.t;
  default : thunk option;
  universe : bool;  (* the identity of inter *)
}

and closure = {
  params : string list;
  body : Ast.t;
  env : env;
  mutable folds : claim list;
      (* that it is associative, so f(x, y, z) is f(f(x, y), z), or transitive, so
         it is f(x, y) and f(y, z); see Interp.declare *)
}

(* Semigroup(T, f) = true, or Monoid(T, f, e) = true with an identity, or
   Transitive(T, f) = true for a [relation]. *)
(* [on] is the type of the structure. *)
and claim = { at : Ast.pos; operation : string; on : thunk; relation : bool; neutral : thunk option }

and builtin = {
  name : string;
  arity : int;
  strict : bool;  (* force deferred arguments first *)
  made : made;
  run : ctx -> t list -> t;
}

(* What a builtin gave when it was called: a type, on(A, f) or inverse(S, op, e). *)
and made =
  | Itself
  | List_of of t
  | Product_of of t list
  | Arrow_of of t * t
  | Restricted of { domain : t; inside : t; check : ctx -> t -> unit }
      (* [check] fails for an argument that is not in the domain *)
  | Inverse_of of { set : t; op : t; e : t; proven : bool }  (* that it is a group *)
  | Quotient_of of { set : t; rel : t; proven : bool }  (* that it is an equivalence relation *)
  | Theorem_of of theorem
  | Class_maker of t  (* class(q) without the check of its domain *)
  | Class_of of { quotient : t; member : t }
  | Lifted of { domain : t; inside : t }  (* lift(a, f), also without the check *)
  | Folded of { op : t; right : bool }  (* foldl(op), or foldr(op) if [right] *)

(* What proof(...) and assumption(...) give: the statement is true for every
   member of the set. If that needs assumptions, only a proof that names this
   theorem may use it. *)
and theorem = {
  set : t;
  statement : t;
  assumed : bool;  (* an assumption: nothing proves it *)
  rests_on : t list;  (* the assumptions that its proof uses *)
  parts : (t * t) list;  (* if it is about a structure and needs assumptions: the laws of that *)
}

(* An operator is a monoid: it folds over any number of arguments. `=` also
   takes any number but is a relation, not a monoid. The symbols - / < > ≠ are ordinary builtins of two arguments. *)
and operator = {
  op : string;
  monoid : bool;
  stop : bool option;
      (* and/or: evaluate arguments from the left and stop at this value *)
  identity : unit -> t;
  check : ctx -> t -> unit;
  fold : ctx -> t list -> t;  (* two or more arguments *)
  op_strict : bool;
}

(* A computation run at most once. *)
and thunk = { mutable state : state; label : string }

and state =
  | Code of { site : Ast.pos; env : env; code : Ast.t }  (* only in Waiting *)
  | Pending of (unit -> t)
  | Running
  | Done of t
  | Failed of exn * Ast.pos  (* and the site of the error *)

and env = { modul : modul; vars : (string * t) list }

(* A source file: a map from names to values. *)
and modul = {
  dir : string;
  binds : (string, thunk) Hashtbl.t;
  mutable names : string list;  (* in declaration order *)
  mutable operations : string list;  (* see Structure.is_operation *)
  mutable claims : claim list;
  inside : (Ast.block * env) option;  (* for the names of a let: what is around it *)
}

(* The effects a program can ask for. The only door to the world. *)
and runtime = {
  read : string -> (string, string) result;
  write : string -> string -> (unit, string) result;
  log : string -> (unit, string) result;
}

and ctx = {
  rt : runtime;
  mutable modules : (string, t option) Hashtbl.t;  (* None: its value is not there yet *)
  mutable pos : Ast.pos;
  mutable own : string;  (* the file that is run, as opposed to a library *)
  mutable site : Ast.pos;  (* the last call in that file, see Ast.blame *)
  mutable depth : int;  (* see Eval.max_depth *)
  mutable waiting : int;  (* see Eval.max_waiting *)
  mutable stack : thunk list;
  mutable laws : (t * t * t list) list;  (* proven by `proof`, see Subtype.with_law *)
  mutable theorems : (t * t) list;  (* everything that `proof` has proven, without assumptions *)
  mutable used : t list;  (* the assumptions behind the steps thm(x) of the proof that is being checked *)
}

(* The functions that Subtype tries: fn(x, m(x)), where the default of m is an
   error, and fn(_, c). *)
let table_body, constant_body =
  let e node = { Ast.pos = Ast.no_pos; node } in
  let call f x = e (Ast.Call (e (Ast.Name f), [ x ])) in
  (call "m" (e (Ast.Name "x")), e (Ast.Name "c"))

(* Such a function stands for all functions with these results, and for all maps
   with them. *)
let is_open = function Closure { body; _ } -> body == table_body | _ -> false

let kind = function
  | Num _ -> "Number"
  | Char _ -> "Char"
  | Bool _ -> "Boolean"
  | Wild -> "wildcard"
  | Tuple _ -> "tuple"
  | Nil | Cons _ | Sym _ -> "List"
  | Map _ -> "Map"
  | Theory _ -> "Theory"
  | Closure _ | Builtin _ | Composite _ -> "function"
  | Operator { monoid = false; _ } -> "relation"
  | Operator _ -> "operator"
  | Deferred _ | Waiting _ | Io _ | Seq _ -> "deferred"

let is_function = function
  | Closure _ | Builtin _ | Operator _ | Composite _ -> true
  | _ -> false

(* A value that is neither a function, a map nor an effect. x(op, a) folds from
   such an x. *)
let is_plain = function
  | Num _ | Char _ | Bool _ | Wild | Sym _ | Tuple _ | Nil | Cons _ -> true
  | _ -> false

let unit = Tuple []
let is_theorem = function Builtin { made = Theorem_of _; _ } -> true | _ -> false

let is_class = function Builtin { made = Class_of _; _ } -> true | _ -> false

(* A class for a message, where only its text is needed. *)
let class_text name =
  Builtin
    { name; arity = 1; strict = false; made = Class_of { quotient = unit; member = unit };
      run = (fun _ _ -> assert false) }

let new_module ?inside dir =
  { inside; dir; binds = Hashtbl.create 16; names = []; operations = []; claims = [] }

let rec find_binding m x =
  match Hashtbl.find_opt m.binds x, m.inside with
  | None, Some (_, outer) -> find_binding outer.modul x
  | t, _ -> t

let int n = Num (Q.of_int n)
let ready v = { state = Done v; label = "" }

(* Code that runs later still belongs to the call that made it. If it fails,
   the site stays as it was at the error. *)
let from_site ctx site f x =
  let now = ctx.site in
  ctx.site <- site;
  let v = f x in
  ctx.site <- now;
  v
let placed ctx f = from_site ctx ctx.site f

let suspend ?(label = "") f = { state = Pending f; label }

let of_list vs =
  List.fold_left
    (fun rest head -> Cons { head; rest })
    Nil (List.rev vs)

let of_string s =
  let cs = Option.value (Lexer.decode s) ~default:[] in
  List.fold_left
    (fun rest c -> Cons { head = Char c; rest })
    Nil (List.rev cs)

(* The number of a character, as in char(n). *)
let scalar_value = function
  | Num q when Z.equal (Q.den q) Z.one && Z.fits_int (Q.num q) ->
    let c = Z.to_int (Q.num q) in
    if Uchar.is_valid c then Some c else None
  | _ -> None

(* Is this run part of a question, as in Subtype.attempt? Then what cannot be
   decided must stay unknown, and is not remembered. *)
let asking = ref false
let is_undecided text = String.starts_with ~prefix:"cannot decide" text

(* ---- maps ---- *)

let scalar = function
  | Num q -> Some ("n" ^ Q.to_string q)
  | Char c -> Some ("c" ^ string_of_int c)
  | Bool b -> Some (if b then "true" else "false")
  | Sym s -> Some ("s" ^ s)
  | _ -> None

let empty_map =
  { entries = []; index = SMap.empty; default = None; universe = false }

(* A text is kept as a key in one piece, so that it is found without comparing
   lists. A list with a part that is not evaluated yet, or a very long text,
   stays a list; Eval.equal knows both forms. *)
let max_key = 10_000

let key_of v =
  let b = Buffer.create 8 in
  let rec go n = function
    | Nil -> n > 0
    | Cons { head = Char c; rest; _ } when n < max_key -> Buffer.add_string b (Lexer.encode c); go (n + 1) rest
    | Deferred { state = Done v; _ } -> go n v
    | _ -> false
  in
  match v with Cons _ when go 0 v -> Sym (Buffer.contents b) | v -> v

let of_key = function Sym s -> of_string s | v -> v

(* Keys must be distinct. *)
let make_map ?default entries =
  let entries = List.map (fun (k, t) -> (key_of k, t)) entries in
  let add ix (k, t) =
    match scalar k with Some s -> SMap.add s t ix | None -> ix
  in
  { empty_map with entries; default;
    index = List.fold_left add SMap.empty entries }

let symbol m name = SMap.find_opt ("s" ^ name) m.index
let tagged tag v = Map (make_map [ (Sym tag, ready v) ])
(* Texts that all map to `true`: more likely a set than a record. With one text
   it is also the tagged value ok(true). *)
let is_plain_set = function
  | _ :: _ :: _ as entries ->
    List.for_all (function _, { state = Done (Bool true); _ } -> true | _ -> false) entries
  | _ -> false

let ok v = tagged "ok" v
let err msg = tagged "err" (of_string msg)

(* ---- printing ---- *)

(* How many deferred cells printing may compute before it writes `...`. *)
let print_limit = 100

(* (cells, complete). [force] may decline to evaluate a deferred rest. *)
let list_shape force l =
  let rec go acc budget = function
    | Nil -> (List.rev acc, true)
    | Cons c -> go (c :: acc) budget c.rest
    | Deferred { state = Done v; _ } -> go acc budget v
    | Deferred thunk when budget > 0 -> (
      match force thunk with
      | Some v -> go acc (budget - 1) v
      | None -> (List.rev acc, false))
    | _ -> (List.rev acc, false)
  in
  go [] print_limit l

(* A character as it is written inside these quotes. *)
let in_quotes quote = function
  | 10 -> "\\n"
  | 9 -> "\\t"
  | 92 -> "\\\\"
  | c when c = Char.code quote -> Printf.sprintf "\\%c" quote
  | c -> Lexer.encode c

let show_char c = "'" ^ in_quotes '\'' c ^ "'"
let show_string cs = "\"" ^ String.concat "" (List.map (in_quotes '"') cs) ^ "\""

(* The characters, if there is nothing else in this list. *)
let all_chars vs =
  let char = function Char c -> Some c | _ -> None in
  let cs = List.filter_map char vs in
  if List.compare_lengths cs vs = 0 then Some cs else None

(* What a value is written as: text, and values inside it. *)
type piece = Text of string | Inside of t | Later of (unit -> piece)

let commas ps =
  let add ps rest = Text ", " :: List.rev_append (List.rev ps) rest in
  match List.fold_right add ps [] with [] -> [] | _ :: ps -> ps

let all_inside vs = commas (List.map (fun v -> [ Inside v ]) vs)

(* A value inside itself has no end. *)
let max_nesting = 1_000_000

(* A value can be nested deeper than the stack, so what is left to write is a list, with the
   depth of each part. *)
let write pieces v =
  let out = Buffer.create 64 in
  let rec go = function
    | [] -> Buffer.contents out
    | (_, []) :: rest -> go rest
    | (depth, p :: ps) :: rest -> (
      let rest = (depth, ps) :: rest in
      match p with
      | Text s -> Buffer.add_string out s; go rest
      | Later p -> go ((depth, [ p () ]) :: rest)
      | Inside _ when depth = max_nesting -> raise Stack_overflow
      | Inside v -> go ((depth + 1, pieces v) :: rest))
  in
  go [ (0, [ Inside v ]) ]

(* [force] evaluates map entries and deferred lists; error messages pass a function that does
   not, so describing a value never runs code. *)
let show force =
  write @@ function
  | Num q -> [ Text (Q.to_string q) ]
  | Char c -> [ Text (show_char c) ]
  | Bool b -> [ Text (string_of_bool b) ]
  | Wild -> [ Text "_" ]
  | Sym s -> [ Text (show_string (Option.value (Lexer.decode s) ~default:[])) ]
  | Tuple vs -> (Text "(" :: all_inside vs) @ [ Text ")" ]
  | Nil -> [ Text "[]" ]
  | Cons _ as v -> (
    let cells, complete = list_shape force v in
    let vs = List.map (fun c -> c.head) cells in
    match all_chars vs with
    | Some cs when complete -> [ Text (show_string cs) ]
    | _ -> (Text "[" :: all_inside vs) @ [ Text (if complete then "]" else ", ...]") ])
  | Map { universe = true; _ } -> [ Text "U" ]
  | Theory { entries; _ } ->
    let name = function Sym s, _ -> [ Text s ] | k, _ -> [ Inside k ] in
    (Text "export(" :: commas (List.map name entries)) @ [ Text ")" ]
  | Map m ->
    let written t = match force t with Some v -> Inside v | None -> Text "..." in
    let entry (k, t) = [ Text "("; Inside k; Text ", "; Later (fun () -> written t); Text ")" ] in
    let default = Option.map (fun t -> (Wild, t)) m.default in
    let entries = m.entries @ Option.to_list default in
    (Text "map(" :: commas (List.map entry entries)) @ [ Text ")" ]
  | Closure { body; env = { vars = [ (_, v) ]; _ }; _ } when body == constant_body ->
    [ Text "fn(_, "; Inside v; Text ")" ]
  | Closure { body; env = { vars = [ (_, Map m) ]; _ }; _ } when body == table_body ->
    [ Text "fn(x, "; Inside (Map { m with default = None }); Text "(x))" ]
  | Closure { params = [ x ]; body; _ } -> [ Text ("fn(" ^ Ast.show_params [ x ] body ^ ", ...)") ]
  | Closure c -> [ Text ("fn((" ^ Ast.show_params c.params c.body ^ "), ...)") ]
  | Builtin b -> [ Text b.name ]
  | Operator o -> [ Text o.op ]
  | Composite fs -> (Text "..(" :: all_inside fs) @ [ Text ")" ]
  | Deferred _ | Waiting _ | Io _ | Seq _ -> [ Text "defer(...)" ]

(* For error messages. *)
let no_char v = "no character has the code " ^ show (fun _ -> None) v

let describe v =
  let s = show (fun t -> match t.state with Done v -> Some v | _ -> None) v in
  let s =
    match Lexer.decode s with
    | Some cs when List.length cs > 60 ->
      String.concat "" (List.map Lexer.encode (List.filteri (fun i _ -> i < 57) cs)) ^ "..."
    | _ -> s
  in
  match v with Builtin { made = Class_of _; _ } -> s | _ -> kind v ^ " " ^ s

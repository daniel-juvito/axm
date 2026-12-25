module SMap = Map.Make (String)

type t =
  | Num of Q.t
  | Char of int  (* a Unicode scalar value: 0..1114111 without the surrogates *)
  | Bool of bool
  | Wild
  | Sym of string  (* a bare name used as a map key *)
  | Tuple of t list  (* the empty tuple is the unit () *)
  | Nil  (* also the empty string *)
  | Cons of cell
  | Map of map
  | Closure of closure
  | Builtin of builtin
  | Operator of operator
  | Composite of t list  (* in execution order *)
  | Seed of t * t  (* x(op), waiting for the arguments to fold *)
  | Deferred of thunk  (* a pure suspended value, computed at most once *)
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
      (* that it is associative, so f(x, y, z) is f(f(x, y), z); see Interp.declare *)
}

(* Semigroup(T, f) = true, or Monoid(T, f, e) = true with an identity. *)
and claim = { operation : string; neutral : thunk option }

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
  mutable imports : (string * string) list;  (* the names bound to import("path") *)
}

(* The effects a program can ask for. The only door to the world. *)
and runtime = {
  read : string -> (string, string) result;
  write : string -> string -> (unit, string) result;
  log : string -> (unit, string) result;
}

and ctx = {
  rt : runtime;
  mutable modules : (string, modul) Hashtbl.t;
  mutable pos : Ast.pos;
  mutable own : string;  (* the file that is run, as opposed to a library *)
  mutable site : Ast.pos;  (* the last call in that file, see Ast.blame *)
  mutable depth : int;
  mutable stack : thunk list;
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
  | Sym _ -> "name"
  | Tuple _ -> "tuple"
  | Nil | Cons _ -> "List"
  | Map _ -> "Map"
  | Closure _ | Builtin _ | Composite _ -> "function"
  | Operator { monoid = false; _ } -> "relation"
  | Operator _ -> "operator"
  | Seed _ -> "seed"
  | Deferred _ | Io _ | Seq _ -> "deferred"

let is_function = function
  | Closure _ | Builtin _ | Operator _ | Composite _ | Seed _ -> true
  | _ -> false

let new_module dir =
  { dir; binds = Hashtbl.create 16; names = []; operations = []; claims = []; imports = [] }

let int n = Num (Q.of_int n)
let unit = Tuple []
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

(* Keys must be distinct. *)
let make_map ?default entries =
  let add ix (k, t) =
    match scalar k with Some s -> SMap.add s t ix | None -> ix
  in
  { empty_map with entries; default;
    index = List.fold_left add SMap.empty entries }

let symbol m name = SMap.find_opt ("s" ^ name) m.index
let tagged tag v = Map (make_map [ (Sym tag, ready v) ])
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

(* [force] evaluates map entries and deferred lists; error messages pass a function that does
   not, so describing a value never runs code. *)
let rec show force v =
  let commas vs = String.concat ", " (List.map (show force) vs) in
  match v with
  | Num q -> Q.to_string q
  | Char c -> show_char c
  | Bool b -> string_of_bool b
  | Wild -> "_"
  | Sym s -> s
  | Tuple vs -> "(" ^ commas vs ^ ")"
  | Nil -> "[]"
  | Cons _ -> (
    let cells, complete = list_shape force v in
    match all_chars (List.map (fun c -> c.head) cells) with
    | Some cs when complete -> show_string cs
    | _ ->
      "[" ^ commas (List.map (fun c -> c.head) cells)
      ^ if complete then "]" else ", ...]")
  | Map { universe = true; _ } -> "U"
  | Map m ->
    let entry (k, t) =
      show force k ^ ", "
      ^ match force t with Some v -> show force v | None -> "..."
    in
    let default = Option.map (fun t -> (Wild, t)) m.default in
    let all = m.entries @ Option.to_list default in
    "map(" ^ String.concat ", " (List.map entry all) ^ ")"
  | Closure { body; env = { vars = [ (_, v) ]; _ }; _ } when body == constant_body ->
    "fn(_, " ^ show force v ^ ")"
  | Closure { body; env = { vars = [ (_, Map m) ]; _ }; _ } when body == table_body ->
    "fn(x, " ^ show force (Map { m with default = None }) ^ "(x))"
  | Closure { params = [ x ]; _ } -> "fn(" ^ x ^ ", ...)"
  | Closure c -> "fn((" ^ String.concat ", " c.params ^ "), ...)"
  | Builtin b -> b.name
  | Operator o -> o.op
  | Composite fs -> "..(" ^ commas fs ^ ")"
  | Seed (x, op) -> show force x ^ "(" ^ show force op ^ ")"
  | Deferred _ | Io _ | Seq _ -> "defer(...)"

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
  kind v ^ " " ^ s

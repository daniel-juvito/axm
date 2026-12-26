(* Source positions, errors and the syntax tree. *)

type pos = { file : string; line : int; col : int }

let no_pos = { file = ""; line = 0; col = 0 }

(* Every error in an axm program: syntax, contradiction or evaluation. *)
exception Error of pos * string

let fail_at pos fmt = Printf.ksprintf (fun s -> raise (Error (pos, s))) fmt

let error_message pos msg =
  if pos.line = 0 then msg
  else Printf.sprintf "%s:%d:%d: %s" pos.file pos.line pos.col msg

(* An error in a library belongs to the call that led there: [pos] is that call
   and [inside] the place in the library. *)
let blame_message pos inside msg =
  error_message pos msg
  ^
  match inside with
  | Some p -> Printf.sprintf "\n  inside %s:%d:%d" p.file p.line p.col
  | None -> ""

(* [site] is the last call in the program's own file, [own], if there is one. *)
let blame ~own ~site pos =
  if pos.line > 0 && site.line > 0 && pos.file <> own then (site, Some pos) else (pos, None)

type t = { pos : pos; node : node }

and node =
  | Num of Q.t
  | Chr of int
  | Str of string
  | Bool of bool
  | Wild
  | Op of string
  | Name of string
  (* [(k)] is kept distinct from [k]: a bare name used as a map key is the
     name itself, a parenthesised one is evaluated. *)
  | Paren of t
  | Call of t * t list
  (* The name in a op b, which is op(a, b), with the number of arguments. It has
     the value of the name. For a op b op c that must be an operation that is
     associative or transitive. *)
  | Infix of int * t
  | Tuple of t list
  | List of t list
  | Map of map
  | Fn of string list * t
  | Defer of t
  | Get of t * t
  | Import of string  (* static path *)
  | Import_dyn of t
  | Let of block
  | From of t * string  (* what this name is in a module, see [Open] *)

and map = { pairs : (t * t) list; default : t option }

(* let((x, 1), (y, x(+)(1)), body), when a value uses a name that is not bound
   before it, or the let has an `open`, which Interp.resolve expands. And
   claim(c, body), which binds no names and has only claims. *)
and block = { mutable items : stmt list; body : t }

and stmt =
  | Bind of pos * string * t
  | Claim of pos * t * t  (* [lhs = rhs] where lhs is not a plain name *)
  (* [open(module, a, b)], or [open(module)] for all its names. Interp.expand
     turns it into bindings. *)
  | Open of pos * t * (pos * string) list
  | Expr of t
  | Unpack of pos * string list * t  (* (x, y), value in a let *)

(* The names that a let writes on the left, or takes with open(M, x). *)
let names_of_let items =
  List.concat_map
    (function
      | Bind (_, x, _) -> [ x ]
      | Unpack (_, xs, _) -> List.filter (( <> ) "_") xs
      | Open (_, _, xs) -> List.map snd xs
      | Claim _ | Expr _ -> [])
    items

let compares x = List.mem x [ "="; "≠"; "<"; ">" ]

let no_chain x ~claim =
  let p = Printf.sprintf in
  p "`%s` is not known to be associative or transitive, so a %s b %s c needs brackets, as in %s%s" x x x
    (if compares x then p "(a %s b) and (b %s c)" x x else p "(a %s b) %s c" x x)
    (if x = "×" then ", which is not ×(a, b, c)"
     else if claim then p "; or claim Semigroup(T, %s) or Transitive(T, %s)" x x
     else "")

let two_meanings = "is claimed to be both associative and transitive, so with more than two arguments it has two meanings"

(* The built-in functions of two values that are transitive relations. For them
   r(a, b, c) is r(a, b) and r(b, c), as it is for `=`. *)
let is_relation x = List.mem x [ "<"; ">"; "sub" ]

let pattern = function [ x ] -> x | xs -> "(" ^ String.concat ", " xs ^ ")"

let rec mentions x (e : t) =
  let any = List.exists (mentions x) in
  match e.node with
  | Name y -> x = y
  | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Import _ -> false
  | Paren e | Infix (_, e) | Defer e | Import_dyn e | From (e, _) -> mentions x e
  | Call (f, es) -> any (f :: es)
  | Tuple es | List es -> any es
  | Get (a, b) -> any [ a; b ]
  | Fn (ps, body) -> (not (List.mem x ps)) && mentions x body
  | Map { pairs; default } ->
    any (List.concat_map (fun (k, v) -> [ k; v ]) pairs @ Option.to_list default)
  | Let { items; body } ->
    let item = function
      | Bind (_, _, e) | Unpack (_, _, e) | Open (_, e, _) | Expr e -> [ e ]
      | Claim (_, l, r) -> [ l; r ]
    in
    (not (List.mem x (names_of_let items))) && any (body :: List.concat_map item items)

(* The same code, wherever it stands. *)
let rec same (a : t) (b : t) =
  let all = List.equal same in
  match a.node, b.node with
  | (Paren a | Infix (_, a)), _ -> same a b
  | _, (Paren b | Infix (_, b)) -> same a b
  | Num x, Num y -> Q.equal x y
  | Chr x, Chr y -> x = y
  | Str x, Str y | Op x, Op y | Name x, Name y -> x = y
  | Bool x, Bool y -> x = y
  | Wild, Wild -> true
  | Call (f, xs), Call (g, ys) -> same f g && all xs ys
  | Tuple xs, Tuple ys | List xs, List ys -> all xs ys
  | Get (a, b), Get (c, d) -> same a c && same b d
  | Fn (ps, a), Fn (qs, b) -> ps = qs && same a b
  | Map { pairs; default }, Map { pairs = pairs'; default = default' } ->
    List.equal (fun (k, v) (k', v') -> same k k' && same v v') pairs pairs'
    && Option.equal same default default'
  | _ -> false

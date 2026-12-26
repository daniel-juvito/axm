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
  (* The name between a and b in a op b, which is op(a, b). It has the value of
     the name, and that must be an associative operation. *)
  | Infix of t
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

let not_infix x ~claim =
  Printf.sprintf "`%s` is not known to be associative, so it cannot stand between its arguments; write %s(a, b)%s" x x
    (if claim then Printf.sprintf ", or claim Semigroup(T, %s)" x else "")

let pattern = function [ x ] -> x | xs -> "(" ^ String.concat ", " xs ^ ")"

let rec mentions x (e : t) =
  let any = List.exists (mentions x) in
  match e.node with
  | Name y -> x = y
  | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Import _ -> false
  | Paren e | Infix e | Defer e | Import_dyn e | From (e, _) -> mentions x e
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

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
  | Tuple of t list
  | List of t list
  | Map of map
  | Fn of string list * t
  | Defer of t
  | Get of t * t
  | Import of string  (* static path *)
  | Import_dyn of t
  | From of t * string  (* what this name is in a module, see [Open] *)

and map = { pairs : (t * t) list; default : t option }

type stmt =
  | Bind of pos * string * t
  | Claim of pos * t * t  (* [lhs = rhs] where lhs is not a plain name *)
  (* [open(module, a, b)], or [open(module)] for all its names. Interp.expand
     turns it into bindings. *)
  | Open of pos * t * (pos * string) list
  | Expr of t

(* Positions, errors and the tree that the parser builds. Not trusted: the
   kernel reads the core terms that Desugar makes of this tree. *)

type pos = { file : string; line : int; col : int }

exception Error of pos * string

let no_pos = { file = ""; line = 0; col = 0 }
let fail_at pos fmt = Printf.ksprintf (fun s -> raise (Error (pos, s))) fmt

let where pos = if pos.line = 0 then "" else Printf.sprintf "%s:%d:%d" pos.file pos.line pos.col
let error_message pos msg = if pos.line = 0 then msg else where pos ^ ": " ^ msg

type e = { pos : pos; node : node }

and node =
  | Num of Q.t
  | Chr of int
  | Str of string
  | Bool of bool
  | Wild
  | Name of string  (* also operators such as + *)
  | Call of e * e list  (* f(a, b) *)
  | Infix of string * e list  (* a op b op c *)
  | Pair of e * e  (* a: b *)
  | Tuple of e list  (* (), (a, b, ...) *)
  | Paren of e
  | List of e list
  | Set of e list
  | Map of (e * e) list * e option
  | Fn of e * e  (* the pattern is checked by Desugar *)
  | Let of e list * e
  | Claim of e list * e
  | Proof of e * e * e list * e option * bool  (* given, claim, steps, measure, assumed *)
  | If of e * e * e
  | Get of e * e
  | Defer of e
  | Import of (string * string * string list * pos) list * e
  | Open of e
  | Export of (string * pos) list

let reserved =
  [ "fn"; "let"; "claim"; "proof"; "assumption"; "map"; "set"; "defer"; "if"; "get"; "import"; "export"; "open";
    "true"; "false"; "_" ]

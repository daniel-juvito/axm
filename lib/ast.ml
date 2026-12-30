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
  | Export of t list  (* export(x, y); each one is a Name *)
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
  | Defers of string list * t  (* the body of a fn, and its parameters written defer(x) *)
  | Get of t * t
  | Import of string  (* the value of this file, in an import *)
  | Open of t  (* open(path), an effect *)
  | Let of block
  | From of t * string  (* what this name is in a Theory, for f in import("m" => M(f), body) *)

and map = { pairs : (t * t) list; default : t option }

(* let((x, 1), (y, x(+, 1)), body), when a value uses a name that is not bound
   before it, or the let is an import. And claim(c, body), which binds no names and has
   only claims. *)
and block = { items : stmt list; body : t }

and stmt =
  | Bind of pos * string * t
  | Claim of pos * t * t  (* [lhs = rhs] where lhs is not a plain name *)
  | Expr of t
  | Unpack of pos * string list * t  (* (x, y), value in a let *)

(* The names that a let binds. *)
let names_of_let items =
  List.concat_map
    (function
      | Bind (_, x, _) -> [ x ]
      | Unpack (_, xs, _) -> List.filter (( <> ) "_") xs
      | Claim _ | Expr _ -> [])
    items

let compares x = List.mem x [ "="; "≠"; "<"; ">" ]

let no_chain x ~claim =
  let p = Printf.sprintf in
  p "`%s` is not known to be associative or transitive, so a %s b %s c needs brackets, as in %s%s" x x x
    (if compares x then p "(a %s b) and (b %s c)" x x else p "(a %s b) %s c" x x)
    (if claim then p "; or claim Semigroup(T, %s) or Transitive(T, %s), or write foldl(%s) or foldr(%s)" x x x x
     else "")

let two_meanings = "is claimed to be both associative and transitive, so with more than two arguments it has two meanings"

(* The built-in functions of two values that are transitive relations. For them
   r(a, b, c) is r(a, b) and r(b, c), as it is for `=`. *)
let is_relation x = List.mem x [ "<"; ">"; "sub" ]

(* The other built-in functions of two values that take more in a way that
   follows from two: - and / fold from the left, as right actions, → folds from
   the right, and × is the flat product. *)
let chains x = is_relation x || List.mem x [ "≠"; "-"; "/"; "functions"; "product" ]

(* All ordered pairs of a list: r(a, b, c) is r(a, b) and r(a, c) and r(b, c).
   For a transitive relation that is the same as its neighbours, and for ≠ it
   says that all differ. *)
let rec ordered_pairs = function
  | [] -> []
  | x :: rest -> List.map (fun y -> (x, y)) rest @ ordered_pairs rest

let pattern = function [ x ] -> x | xs -> "(" ^ String.concat ", " xs ^ ")"

let rec mentions x (e : t) =
  let any = List.exists (mentions x) in
  match e.node with
  | Name y -> x = y
  | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Import _ -> false
  | Paren e | Infix (_, e) | Defer e | Defers (_, e) | Open e | From (e, _) -> mentions x e
  | Call (f, es) -> any (f :: es)
  | Tuple es | List es | Export es -> any es
  | Get (a, b) -> any [ a; b ]
  | Fn (ps, body) -> (not (List.mem x ps)) && mentions x body
  | Map { pairs; default } ->
    any (List.concat_map (fun (k, v) -> [ k; v ]) pairs @ Option.to_list default)
  | Let { items; body } ->
    let item = function
      | Bind (_, _, e) | Unpack (_, _, e) | Expr e -> [ e ]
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
  | Tuple xs, Tuple ys | List xs, List ys | Export xs, Export ys -> all xs ys
  | Get (a, b), Get (c, d) -> same a c && same b d
  | Fn (ps, a), Fn (qs, b) -> ps = qs && same a b
  | Defers (xs, a), Defers (ys, b) -> xs = ys && same a b
  | Map { pairs; default }, Map { pairs = pairs'; default = default' } ->
    List.equal (fun (k, v) (k', v') -> same k k' && same v v') pairs pairs'
    && Option.equal same default default'
  | _ -> false

(* ---- parameters written defer(x) ---- *)

(* Which of these parameters are, by the body of their function. *)
let deferred params (body : t) =
  match body.node with
  | Defers (xs, _) -> List.map (fun p -> List.mem p xs) params
  | _ -> List.map (fun _ -> false) params

let defers (body : t) = match body.node with Defers _ -> true | _ -> false

(* The names that [inline] makes end in % and a number, which is not shown. *)
let written x = match String.index_opt x '%' with Some i -> String.sub x 0 i | None -> x

(* The parameters of a function, for a message. *)
let show_params params body =
  String.concat ", "
    (List.map2 (fun p d -> if d then "defer(" ^ written p ^ ")" else written p) params (deferred params body))

(* f(a, b, c) as f(f(a, b), c), so that c can wait for the rest. *)
let nested (e : t) =
  match e.node with
  | Call (f, a :: rest) ->
    let f = match f.node with Infix (_, g) -> { f with node = Infix (2, g) } | _ -> f in
    List.fold_left (fun acc b -> { e with node = Call (f, [ acc; b ]) }) a rest
  | _ -> e

(* The names in e that are not bound in it. *)
let free_names e =
  let found = ref [] in
  let rec go bound (e : t) =
    let all = List.iter (go bound) in
    match e.node with
    | Name x -> if not (List.mem x bound || List.mem x !found) then found := x :: !found
    | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Import _ -> ()
    | Paren e | Infix (_, e) | Defer e | Defers (_, e) | Open e | From (e, _) -> go bound e
    | Call (f, es) -> all (f :: es)
    | Tuple es | List es | Export es -> all es
    | Get (a, b) -> all [ a; b ]
    | Fn (ps, body) -> go (ps @ bound) body
    | Map { pairs; default } ->
      all (List.concat_map (fun (k, v) -> [ k; v ]) pairs @ Option.to_list default)
    | Let { items; body } ->
      let bound = names_of_let items @ bound in
      let item = function
        | Bind (_, _, e) | Unpack (_, _, e) | Expr e -> [ e ]
        | Claim (_, l, r) -> [ l; r ]
      in
      List.iter (go bound) (body :: List.concat_map item items)
  in
  go [] e;
  !found

(* The body of a function with an expression in place of each parameter. All
   other names get [mark] at their end, so none of them is a name of the
   expressions. None if the body depends on where it stands, or on how a name
   is written. *)
let inline mark args body =
  let rec go bound (e : t) =
    let into = go bound in
    let node =
      match e.node with
      | Name x when (not (List.mem x bound)) && List.mem_assoc x args -> Paren (List.assoc x args)
      | Name x -> Name (x ^ mark)
      | (Num _ | Chr _ | Str _ | Bool _ | Wild | Op _) as n -> n
      | Import _ | Open _ | Export _ -> raise Exit
      | Paren e -> Paren (into e)
      | Infix (n, e) -> (
        match into e with { node = Name _; _ } as e -> Infix (n, e) | e when n = 2 -> e.node | _ -> raise Exit)
      | Defer e -> Defer (into e)
      | Defers (xs, e) -> Defers (List.map (fun x -> x ^ mark) xs, into e)
      | From (e, x) -> From (into e, x)
      | Call (f, es) -> Call (into f, List.map into es)
      | Tuple es -> Tuple (List.map into es)
      | List es -> List (List.map into es)
      | Get (a, b) -> Get (into a, into b)
      | Fn (ps, body) -> Fn (List.map marked ps, go (ps @ bound) body)
      | Map { pairs; default } ->
        Map { pairs = List.map (fun (k, v) -> (into k, into v)) pairs; default = Option.map into default }
      | Let { items; body } ->
        let into = go (names_of_let items @ bound) in
        let item = function
          | Bind (pos, x, e) -> Bind (pos, x ^ mark, into e)
          | Unpack (pos, xs, e) -> Unpack (pos, List.map marked xs, into e)
          | Claim (pos, l, r) -> Claim (pos, into l, into r)
          | Expr e -> Expr (into e)
        in
        Let { items = List.map item items; body = into body }
    in
    { e with node }
  and marked x = if x = "_" then x else x ^ mark in
  match go [] body with e -> Some e | exception Exit -> None

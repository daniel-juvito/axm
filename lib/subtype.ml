(* Is every value of one type also a value of another?

   A type is a total predicate, so in general this is undecidable. The answer
   is `true` when it follows from the definitions, `false` when there is a
   witness: a value of the first type that is not in the second. Otherwise
   there is no answer.

   The interpreter and the checker represent functions differently, so this
   file works on any representation that can describe itself as a [world]. *)

type 'f shape =
  | Prim of string  (* Number, Char or Tagged *)
  | Elem of 'f  (* List(a), and String = List(Char) *)
  | Rule of string * Ast.t * (Ast.t -> 'f option)
      (* fn(x, body), and how to evaluate a part of body without x *)
  | Other

type 'f world = {
  view : 'f -> 'f shape;
  same : 'f -> 'f -> bool;
  is_and : 'f -> bool;
  holds : 'f -> Value.t -> bool option;  (* None: no Boolean answer *)
}

(* Run f without disturbing the interpreter if it fails. *)
let quietly (ctx : Value.ctx) f =
  let pos = ctx.pos and depth = ctx.depth and stack = ctx.stack in
  let r = match f () with v -> Some v | exception Ast.Error _ -> None in
  ctx.pos <- pos;
  ctx.depth <- depth;
  ctx.stack <- stack;
  r

let rec strip (e : Ast.t) = match e.node with Paren e -> strip e | _ -> e

let rec mentions x (e : Ast.t) =
  let any = List.exists (mentions x) in
  match e.node with
  | Name y -> x = y
  | Num _ | Str _ | Bool _ | Wild | Op _ | Import _ -> false
  | Paren e | Defer e | Import_dyn e -> mentions x e
  | Call (f, es) -> any (f :: es)
  | Tuple es | List es -> any es
  | Get (a, b) -> any [ a; b ]
  | Fn (ps, body) -> (not (List.mem x ps)) && mentions x body
  | Map { pairs; default } ->
    any (List.concat_map (fun (k, v) -> [ k; v ]) pairs @ Option.to_list default)

(* fn(x, and(A(x), B(x), ...)) is inside A and inside B. Returns the types
   found this way, and whether they are the whole definition. *)
let parts w x body eval =
  let rec go (e : Ast.t) =
    let e = strip e in
    match e.node with
    | Bool true -> ([], true)
    | Call (f, [ a ]) when (strip a).node = Name x && not (mentions x f) -> (
      match eval f with Some t -> ([ t ], true) | None -> ([], false))
    | Call (f, (_ :: _ :: _ as es)) when not (mentions x f) -> (
      match eval f with
      | Some g when w.is_and g ->
        let rs = List.map go es in
        (List.concat_map fst rs, List.for_all snd rs)
      | _ -> ([], false))
    | _ -> ([], false)
  in
  go body

let rec proves w fuel a b =
  fuel > 0
  && (w.same a b
      || (match w.view a, w.view b with
          | Prim x, Prim y -> x = y || (x = "Char" && y = "Number")
          | Elem x, Elem y -> proves w (fuel - 1) x y
          | _ -> false)
      || (match w.view b with
          | Rule (x, body, eval) ->
            let ts, whole = parts w x body eval in
            whole && List.for_all (proves w (fuel - 1) a) ts
          | _ -> false)
      ||
      match w.view a with
      | Rule (x, body, eval) ->
        List.exists (fun t -> proves w (fuel - 1) t b) (fst (parts w x body eval))
      | _ -> false)

(* Values to try, one or more of every kind. *)
let candidates =
  let open Value in
  let half = Num (Q.of_ints 1 2) in
  let tag name v = Map (make_map [ (Sym name, ready v) ]) in
  [ of_list [ int 0xd800 ];  (* a surrogate: a Number but not a Char *)
    int 0; int 1; int 2; int 3; int (-1); int (-2); half; int 97; int 0xd800;
    int 0x110000; Bool true; Bool false; Nil; of_string "a"; of_string "ab";
    of_list [ int 1; int 2 ]; of_list [ int (-1) ]; of_list [ half ];
    of_list [ Bool true ]; of_list [ Nil ]; of_list [ of_string "a" ];
    of_list [ unit ]; unit; Tuple [ int 1; int 2 ]; ok (int 1); ok (int 2);
    ok unit; err "a"; tag "just" (int 1); tag "just" (int 2);
    tag "nothing" unit; tag "left" (int 1); tag "right" (int 1);
    Map empty_map ]

(* A value of type a that is not of type b. *)
let witness w a b =
  List.find_opt
    (fun v -> w.holds a v = Some true && w.holds b v = Some false)
    candidates

let sub w a b =
  if proves w 20 a b then Some true
  else if witness w a b <> None then Some false
  else None

(* a < b: every a is a b, and some b is not an a. *)
let strict w a b =
  match sub w a b with
  | Some true ->
    if witness w b a <> None then Some true
    else if proves w 20 b a then Some false
    else None
  | r -> r

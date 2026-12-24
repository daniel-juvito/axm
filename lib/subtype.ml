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
  name : 'f -> string option;  (* of a builtin function or an operator *)
  number : 'f -> Q.t option;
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

(* What a rule fn(x, and(...)) asks of x, one part at a time. *)
type 'f part =
  | Type of 'f  (* T(x) *)
  | Self of bool * Range.t option
      (* x is in the range, or in none if the range is empty. The flag: only a
         number can pass. ≠(x, 0) lets everything else through. *)
  | Length of Range.t option  (* len(x) is in the range *)
  | Never
  | Opaque  (* anything else *)

let parts w x body eval =
  let named e = if mentions x e then None else Option.bind (eval e) w.name in
  let number e = if mentions x e then None else Option.bind (eval e) w.number in
  (* x itself, or its length *)
  let subject (e : Ast.t) =
    match (strip e).node with
    | Name y when y = x -> Some `Self
    | Call (f, [ a ]) when (strip a).node = Name x && named f = Some "len" -> Some `Length
    | _ -> None
  in
  let on what ~numeric r =
    match what with
    | `Self -> Self (numeric, r)
    | `Length -> Length (Option.bind r (Range.meet (Range.at_least 0)))
  in
  let rec compare yes op a b =
    match subject a, number b with
    | Some s, Some q -> (
      let at strict = Some (q, strict) in
      let is = Some (Range.Is q) and is_not = Range.make { Range.full with except = [ q ] } in
      match op, yes with
      | "=", true | "≠", false -> on s ~numeric:true is
      | "=", false | "≠", true -> on s ~numeric:false is_not
      | "<", true -> on s ~numeric:true (Some (Range.between None (at true)))
      | "<", false -> on s ~numeric:true (Some (Range.between (at false) None))
      | ">", true -> on s ~numeric:true (Some (Range.between (at true) None))
      | ">", false -> on s ~numeric:true (Some (Range.between None (at false)))
      | _ -> Opaque)
    | _ when subject b <> None && number a <> None ->
      compare yes (match op with "<" -> ">" | ">" -> "<" | op -> op) b a
    | _ -> Opaque
  in
  let is_comparison = function Some ("<" | ">" | "=" | "≠") -> true | _ -> false in
  let rec go yes (e : Ast.t) =
    let e = strip e in
    match e.node with
    | Bool b -> if b = yes then [] else [ Never ]
    | Call (f, [ a ]) when named f = Some "not" -> go (not yes) a
    | Call ({ node = Call (a, [ op ]); _ }, [ b ]) when is_comparison (named op) ->
      [ compare yes (Option.get (named op)) a b ]
    | Call (f, [ a ]) when yes && (strip a).node = Name x && not (mentions x f) -> (
      match eval f with Some t -> [ Type t ] | None -> [ Opaque ])
    | Call (f, (_ :: _ :: _ as es)) -> (
      match named f, es with
      | Some "and", _ when yes -> List.concat_map (go true) es
      | Some op, [ a; b ] -> [ compare yes op a b ]
      | _ -> [ Opaque ])
    | _ -> [ Opaque ]
  in
  go true body

(* What is certain about every value of a type. *)
type facts = {
  is_number : bool;
  range : Range.t;  (* if it is a number *)
  is_list : bool;
  length : Range.t;  (* if it is a list *)
  empty : bool;  (* there are no such values *)
}

let nothing =
  { is_number = false; range = Range.any; is_list = false; length = Range.at_least 0;
    empty = false }

let rec facts w fuel t =
  if fuel = 0 then nothing
  else
    let both a b =
      let range = Range.meet a.range b.range and length = Range.meet a.length b.length in
      let is_number = a.is_number || b.is_number and is_list = a.is_list || b.is_list in
      { is_number; is_list;
        range = Option.value range ~default:Range.any;
        length = Option.value length ~default:(Range.at_least 0);
        empty =
          a.empty || b.empty || (is_number && is_list) || (is_number && range = None)
          || (is_list && length = None) }
    in
    let none = { nothing with empty = true } in
    match w.view t with
    | Prim "Number" -> { nothing with is_number = true }
    | Prim "Char" ->
      let q n = Some (Q.of_int n, false) in
      { nothing with is_number = true; range = Range.between ~whole:true (q 0) (q 0x10ffff) }
    | Elem _ -> { nothing with is_list = true }
    | Rule (x, body, eval) ->
      let one = function
        | Type t -> facts w (fuel - 1) t
        | Self (is_number, Some range) -> { nothing with is_number; range }
        | Length (Some length) -> { nothing with is_list = true; length }
        | Self (_, None) | Length None | Never -> none
        | Opaque -> nothing
      in
      List.fold_left (fun acc p -> both acc (one p)) nothing (parts w x body eval)
    | _ -> nothing

let rec proves w fuel a b =
  fuel > 0
  && (w.same a b
      || (match w.view a, w.view b with
          | Prim x, Prim y -> x = y || (x = "Char" && y = "Number")
          | Elem x, Elem y -> proves w (fuel - 1) x y
          | _ -> false)
      || (let f = facts w fuel a in
          f.empty
          || (match w.view b with
              | Prim "Number" -> f.is_number
              | Rule (x, body, eval) ->
                let holds = function
                  | Type t -> proves w (fuel - 1) a t
                  | Self (_, Some r) -> f.is_number && Range.covers r f.range
                  | Length (Some r) -> f.is_list && Range.covers r f.length
                  | Self (_, None) | Length None | Never | Opaque -> false
                in
                List.for_all holds (parts w x body eval)
              | _ -> false))
      ||
      match w.view a with
      | Rule (x, body, eval) ->
        List.exists
          (function Type t -> proves w (fuel - 1) t b | _ -> false)
          (parts w x body eval)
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

let rec first n = function x :: xs when n > 0 -> x :: first (n - 1) xs | _ -> []

(* Numbers on both sides of every bound. *)
let near r =
  let r = Range.range r in
  let half = Q.of_ints 1 2 in
  let around q = [ q; Q.add q half; Q.sub q half; Q.add q Q.one; Q.sub q Q.one ] in
  let bounds = List.filter_map (Option.map fst) [ r.lo; r.hi ] in
  let middle = match bounds with [ a; b ] -> [ Q.div (Q.add a b) (Q.of_int 2) ] | _ -> [] in
  middle @ List.concat_map around (bounds @ r.except)

(* Values that are likely to tell this type from others. *)
let rec samples w fuel t =
  let f = facts w 20 t in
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
      match elem w 20 t with
      | None -> None
      | Some e -> Some (first 6 (List.filter (fun v -> w.holds e v = Some true)
                                   (samples w (fuel - 1) e @ candidates)))
  in
  let elements = Option.value element ~default:Value.[ int 1; Bool true; Nil ] in
  let lists =
    List.concat_map
      (fun n -> List.map (fun v -> Value.of_list (List.init n (fun _ -> v))) elements)
      (List.sort_uniq compare (1 :: lengths))
  in
  if f.is_number then numbers else if f.is_list then lists else numbers @ lists

(* The a of a type inside List(a). *)
and elem w fuel t =
  if fuel = 0 then None
  else
    match w.view t with
    | Elem e -> Some e
    | Rule (x, body, eval) ->
      List.find_map (function Type t -> elem w (fuel - 1) t | _ -> None) (parts w x body eval)
    | _ -> None

(* A value of type a that is not of type b. *)
let witness w a b =
  let tells v = w.holds a v = Some true && w.holds b v = Some false in
  match List.find_opt tells candidates with
  | Some v -> Some v
  | None -> List.find_opt tells (samples w 2 a @ samples w 2 b)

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

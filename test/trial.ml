(* Tries values for every law that counts as proven, while the other tests run.

   Subtype calls [law] whenever it answers `Proven, for the interpreter and for
   the checker. The members that are tried come from [draw], which follows the
   definition of a type, so a type that calls itself and a type of functions have
   members too. This does not show that a proof is right, but a wrong one is
   likely to be found. What has no value to try is counted, by its kind. *)
open Axm
open Subtype

let rnd = Random.State.make [| 91 |]
let int n = Random.State.int rnd n
let pick l = List.nth l (int (List.length l))

let laws = ref 0  (* that count as proven *)
let about_types = ref 0  (* of these, about all types *)
let empty = ref 0  (* of these, about a type without members *)
let values = ref 0  (* that were tried *)
let unknown = ref 0  (* of these, without an answer from the checker *)
let untried : (string, int) Hashtbl.t = Hashtbl.create 16
let wrong : string list ref = ref []
let source = ref ""  (* the program that runs *)

let in_library file = List.mem "lib" (String.split_on_char '/' (Filename.dirname file))
let count table key = Hashtbl.replace table key (1 + Option.value (Hashtbl.find_opt table key) ~default:0)
let is_wrong what v = wrong := Printf.sprintf "%s for %s, in:\n%s" what (Structure.describe v) !source :: !wrong

(* A function that calls itself for every number down to 0 takes too long, or too
   many calls, for a large one. That says nothing about the law, so laws with
   such functions get small numbers. *)
let only_small = ref false

let rec small = function
  | Value.Num q -> Q.leq (Q.abs q) (Q.of_int 15)
  | Tuple vs -> List.for_all small vs
  | Cons { head; rest; _ } -> small head && small rest
  | _ -> true

let number () =
  match if !only_small then int 4 + (4 * int 2) else int 10 with
  | n when n > 3 && !only_small -> Q.of_ints (int 31 - 15) (1 + int 3)
  | 0 | 1 | 2 | 3 -> Q.of_int (int 7 - 2)
  | 4 | 5 -> Q.of_int (int 41 - 20)
  | 6 -> Q.of_int (int 2_000_001 - 1_000_000)
  | _ -> Q.of_ints (int 41 - 20) (1 + int 6)

let char () = Value.Char (match int 4 with 0 -> int 0x250 | 1 -> 48 + int 10 | _ -> 97 + int 6)

(* A number in these bounds, most often near one of them. *)
let number_in r =
  let b = Range.range r in
  let close = List.filter (fun q -> Range.mem q r) (near r) in
  let away =
    let far = Q.abs (number ()) in
    match b.lo, b.hi with
    | Some (l, _), Some (h, _) ->
      let q = Q.add l (Q.mul (Q.sub h l) (Q.of_ints (int 101) 100)) in
      if b.whole then Range.floor q else q
    | Some (l, _), None -> Q.add l (if b.whole then Range.ceil far else far)
    | None, Some (h, _) -> Q.sub h (if b.whole then Range.ceil far else far)
    | None, None -> if b.whole then Range.floor (number ()) else number ()
  in
  if Range.mem away r && (close = [] || int 3 > 0) then Some away
  else if close = [] then None
  else Some (pick close)

let tags = [ "ok"; "err"; "just"; "nothing"; "left"; "right" ]

(* Any value at all. *)
let rec anything fuel =
  match if fuel = 0 then int 4 else int 8 with
  | 0 | 1 -> Value.Num (number ())
  | 2 -> char ()
  | 3 -> pick candidates
  | 4 -> Value.of_list (List.init (int 4) (fun _ -> anything (fuel - 1)))
  | 5 -> let v = anything (fuel - 1) in Value.of_list (List.init (int 4) (fun _ -> v))
  | 6 -> Value.Tuple (List.init (2 + int 2) (fun _ -> anything (fuel - 1)))
  | _ -> Value.tagged (pick tags) (anything (fuel - 1))

let parsed src =
  match (Parser.file "" src).node with
  | Ast.Fn (params, body) -> Value.Closure { params; body; env = { modul = no_module; vars = [] }; folds = [] }
  | _ -> assert false

(* Functions that are written out, as in a program. *)
let written =
  List.map parsed
    [ "fn(x, x)"; "fn(x, x + 1)"; "fn(x, x * x)"; "fn(x, 1 - (2 * x))"; "fn(x, x > 0)"; "fn(x, not(x))"; "fn(x, [x])";
      "fn(x, [x, x])"; "fn(x, (x, x))"; "fn(x, len(x))"; "fn(x, x ++ x)"; "fn(x, x = 0)"; "fn((x, y), x)";
      "fn((x, y), (y, x))"; "fn((x, y), x - y)" ]

let attempts = 12

(* A type that calls itself can take many tries. This ends the search for one law. *)
let left = ref 0

(* A member of this type, or None if none was found. *)
let rec draw : 'f. 'f world -> int -> 'f -> Value.t option =
  fun w fuel t ->
  let from_parts () =
    (* One of the forms that the definition allows. A small one at the end. *)
    match limited (fun () -> cases w depth [ Type t ]) with
    | [] -> None
    | forms ->
      let flat f = not (List.exists (fun a -> match w.view a with Elem _ | Product _ -> true | _ -> false) f.is) in
      let small = List.filter flat forms in
      let forms = if fuel <= 0 && small <> [] then small else forms in
      let rec go n =
        if n = 0 then None
        else
          match draw_form w fuel (pick forms) with
          | Some v when holds w t v = Some true -> Some v
          | _ -> go (n - 1)
      in
      go attempts
  in
  decr left;
  if fuel < -3 || !left < 0 then None
  else
  match w.view t with
  | Prim "Number" -> Some (Num (number ()))
  | Prim "Integer" -> Some (Num (Range.floor (number ())))
  | Prim "Char" -> Some (char ())
  | Prim "Tagged" -> Some (Value.tagged (pick tags) (anything 2))
  | Prim _ -> List.find_opt (fun v -> holds w t v = Some true) (List.rev candidates)
  | Elem e ->
    let rec cells n = if n = 0 then [] else match draw w (fuel - 1) e with Some v -> v :: cells (n - 1) | None -> [] in
    Some (Value.of_list (cells (if fuel <= 0 then 0 else int 5)))
  | Product ts ->
    let parts = List.map (draw w (fuel - 1)) ts in
    if List.mem None parts then None else Some (Tuple (List.map Option.get parts))
  | Arrow (a, b) -> func w fuel t a b
  | Table (entries, default) -> (
    let known = List.filter_map (fun (v, yes) -> if yes then Some v else None) entries in
    match default with
    | false -> if known = [] then None else Some (pick known)
    | true ->
      let v = anything 2 in
      if holds w t v = Some true then Some v else None)
  | Rule _ -> from_parts ()
  | Other -> (
    (* Groups, rings and so on: a law about all of them *)
    match Option.map Structure.examples_of (Symbolic.kind w t) with
    | Some (_ :: _ as examples) -> Some (pick examples)
    | _ -> None)

(* A value of this form. It may still not be in the type. *)
and draw_form : 'f. 'f world -> int -> 'f facts -> Value.t option =
  fun w fuel f ->
  let inner = List.filter (fun a -> match w.view a with Rule _ -> false | _ -> true) f.is in
  let structured = List.filter (fun a -> match w.view a with Elem _ | Product _ | Arrow _ -> true | _ -> false) inner in
  if f.value <> None then f.value
  else if f.is_number then Option.map (fun q -> Value.Num q) (number_in f.range)
  else if f.is_char then Some (char ())
  else if f.is_list then begin
    let length =
      match number_in f.length with
      | Some q when Range.is_whole q && Q.leq Q.zero q && Q.leq q (Q.of_int 50) -> Q.to_int q
      | _ -> int 4
    in
    let length = if fuel <= 0 && Range.mem Q.zero f.length then 0 else if int 3 > 0 && Range.mem (Q.of_int (length mod 5)) f.length then length mod 5 else length in
    let element =
      match List.find_map (fun a -> match w.view a with Elem e -> Some e | _ -> None) structured with
      | Some e -> fun () -> draw w (fuel - 1) e
      | None ->
        let one = anything 1 in
        if int 2 = 0 then fun () -> Some one
        else if int 2 = 0 then fun () -> Some (Value.Num (number ()))
        else fun () -> Some (anything 1)
    in
    let cells = List.init length (fun _ -> element ()) in
    if List.mem None cells then None else Some (Value.of_list (List.map Option.get cells))
  end
  else if structured <> [] then draw w fuel (pick structured)
  else if f.is_tagged then Some (Value.tagged (pick tags) (anything 2))
  else match f.size with
    | Some n -> Some (Tuple (List.init n (fun _ -> anything 1)))
    | None -> Some (anything 2)

(* A function from a to b: a constant, one that is written out, or a table of
   some results with another for the rest. *)
and func : 'f. 'f world -> int -> 'f -> 'f -> 'f -> Value.t option =
  fun w fuel t a b ->
  match draw w (fuel - 1) b with
  | None -> None
  | Some rest -> (
    match int 3 with
    | 0 -> Some (constant rest)
    | 1 ->
      let some = List.init 4 (fun _ -> pick written) in
      Some (Option.value (List.find_opt (fun v -> holds w t v = Some true) some) ~default:(constant rest))
    | _ ->
      let entry _ =
        match draw w (fuel - 1) a, draw w (fuel - 1) b with
        | Some x, Some y when comparable x -> Some (x, Value.ready y)
        | _ -> None
      in
      let entries = List.filter_map entry [ 1; 2; 3; 4 ] in
      (* A function has one result for each value. *)
      let once = List.map (fun x -> List.find (fun (y, _) -> equal x y) entries) (distinct (List.map fst entries)) in
      Some (closure "x" Value.table_body "m" (Map (Value.make_map ~default:(Value.ready rest) once))))

let per_law = 24
(* A law with a law in it, for all k, can take all the work that there is for one
   value, some seconds each time. A group with many of these sets this, and then
   each of them gets this many such values. *)
let max_heavy = ref max_int
let per_question = 5_000  (* see Subtype.total *)

let sampled w t =
  match Option.map Structure.examples_of (Symbolic.kind w t) with
  | Some examples -> examples
  | None ->
  left := 1_000;
  let drawn = List.filter_map (fun fuel -> draw w fuel t) (List.init per_law (fun i -> i mod 5)) in
  let near = limited (fun () -> samples w nesting t) in
  let near = if List.length near > per_law then List.init per_law (fun _ -> pick near) else near in
  drawn @ near @ candidates

(* What a type looks like, for the report. *)
let rec kind : 'f. 'f world -> int -> 'f -> string =
  fun w n t ->
  match w.view t with
  | Prim p -> p
  | Elem e -> if n = 0 then "List" else "List(" ^ kind w (n - 1) e ^ ")"
  | Product _ -> "product"
  | Arrow _ -> "functions"
  | Table _ -> "a table"
  | Rule _ -> if recursive_in w t <> [] then "a type that calls itself" else "a type with a definition"
  | Other -> "not known"

(* A member that the prover finds: what shows that not every member of a is in a
   type without members. This b stands for that type. *)
let found : 'f. 'f world -> 'f -> 'f -> [ `Proven | `Not of Value.t | `Undecided ] =
  fun w a b ->
  let never = { Ast.pos = Ast.no_pos; node = Ast.Bool false } in
  let is_b f = f == b in
  let w =
    { w with
      laws = [];
      steps = no_steps;
      view = (fun f -> if is_b f then Rule ("x", never, fun _ -> None) else w.view f);
      code = (fun f -> if is_b f then Some ([ "x" ], never, fun _ -> None) else w.code f);
      answer = (fun f v -> if is_b f then `Bool false else w.answer f v) }
  in
  total := 0;
  decide_alone w a b

(* Does this law need a recursive function, also in a theorem that is a step of it? *)
let rec goes_deep : 'f. int -> 'f world -> 'f -> bool =
  fun fuel w law ->
  recursive_in w law <> []
  || fuel > 0
     &&
     match w.code law with
     | None -> false
     | Some (_, body, outside) ->
       List.exists
         (fun x ->
           match Option.bind (outside { Ast.pos = body.pos; node = Name x }) w.constant with
           | Some (`Theorem (_, says, _)) -> goes_deep (fuel - 1) w says
           | _ -> false)
         (names_in body)

let law : 'f. 'f world -> 'f -> 'f -> unit =
  fun w a b ->
  incr laws;
  only_small := recursive_in w a <> [] || goes_deep 3 w b;
  let all = limited (fun () -> members w depth a) in
  let vs =
    match all with
    | Some vs when List.compare_length_with vs per_law <= 0 -> vs
    | Some vs -> let vs = Array.of_list vs in List.init per_law (fun _ -> vs.(int (Array.length vs)))
    | None -> sampled w a
  in
  let vs = if !only_small then List.filter small vs else vs in
  let tried = ref 0 and undecided = ref 0 and too_long = ref 0 in
  let try_ v =
    total := max_total - per_question;
    if holds w a v = Some true then
      match w.answer b v with
      | `Bool true -> incr tried; incr values
      | `Bool false -> incr tried; incr values; is_wrong "a law that counts as proven is false" v
      | `Other | `Fails -> incr tried; incr values; is_wrong "a law that counts as proven has no answer" v
      | `Unknown ->
        incr undecided; incr unknown
  in
  List.iter
    (fun v ->
      if !too_long < !max_heavy then begin
        try_ v;
        if !total > max_total then incr too_long
      end)
    vs;
  if !tried = 0 then begin
    total := 0;
    if all = Some [] || limited (fun () -> cases w depth [ Type a ]) = [] then incr empty
    else begin
      (match found w a b with `Not v -> try_ v | `Proven -> incr empty; tried := 1 | `Undecided -> ());
      if !tried = 0 then count untried (if !undecided > 0 then "without an answer" else kind w 1 a)
    end
  end

let answers : 'f. 'f world -> 'f -> unit =
  fun w t ->
  List.iter
    (fun v ->
      total := max_total - per_question;
      incr values;
      match w.answer t v with
      | `Other | `Fails -> is_wrong "a type that counts as total has no answer" v
      | _ -> ())
    (List.init per_law (fun _ -> anything 2) @ candidates)

(* Such a law is tried for the same few types each time, and many tests start
   with the same definitions. So one in a library needs this only once, for the
   interpreter and for the checker, and one in the same place of other programs a
   few times. *)
let seen = Hashtbl.create 64
let repeated = ref 0

let types : 'f. 'f world -> string -> 'f list -> 'f -> 'f -> (unit -> bool) -> unit =
  fun w about parts _ _ is_false ->
  let places = List.filter_map (fun f -> Option.map (fun (_, (e : Ast.t), _) -> { e.pos with file = (if in_library e.pos.file then e.pos.file else "") }) (w.code f)) parts in
  let key = (about, places, List.map w.name parts) in
  count seen key;
  let own = List.exists (fun (p : Ast.pos) -> p.file = "" && p.line > 1) places in
  if Hashtbl.find seen key > (if own then 10 else 2) then
    incr repeated
  else begin
  incr laws;
  incr about_types;
  if is_false () then wrong := ("a law about all types is false for some, in:\n" ^ !source) :: !wrong
  end

(* Most tests import a library, and each import proves its laws again. A place in
   a library is tried this often. *)
let per_place = 20
let places : (Ast.pos, int) Hashtbl.t = Hashtbl.create 64
let again = ref false

(* The libraries that another group tries, for a group that is about what is built on them. *)
let elsewhere : string list ref = ref []

let at (pos : Ast.pos) =
  again := false;
  if in_library pos.file then begin
    count places pos;
    again := Hashtbl.find places pos > per_place || List.mem (Filename.basename pos.file) !elsewhere;
    if !again then incr repeated
  end

let start () =
  trial :=
    Some
      { at;
        law = (fun w a b -> if not !again then law w a b);
        theorem = (fun _ _ _ _ _ -> ());
        assume = (fun _ _ _ -> ());
        answers = (fun w t -> if not !again then answers w t);
        refuted = (fun _ _ _ _ -> ());
        about_types = types }

let report suite =
  if !laws > 0 then begin
    let left = Hashtbl.fold (fun k n l -> (n, k) :: l) untried [] in
    Printf.printf "%s: %d proven laws tried with %d values (%d more without an answer), %d about all types, %d about nothing, %d not tried%s; %d more were tried before\n"
      suite !laws !values !unknown !about_types !empty
      (List.fold_left (fun a (n, _) -> a + n) 0 left)
      (if left = [] then ""
       else ": " ^ String.concat ", " (List.map (fun (n, k) -> Printf.sprintf "%d %s" n k) (List.sort (Fun.flip compare) left)))
      !repeated
  end

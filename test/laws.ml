(* Gives the kernel every law that counts as proven while the tests run. It runs
   the law itself, and only the reasons why a case cannot be come from the
   prover. What the kernel cannot follow yet is counted, by the reason. *)

open Axm

(* The last theorems, and whether the kernel accepts them. It is asked when one
   is used. Only those that it accepts may help with a law. *)
let theorems : (Obj.t * Obj.t * bool Lazy.t) list ref = ref []
let is_accepted (t, law) =
  match List.find_opt (fun (t', law', _) -> t' == Obj.repr t && law' == Obj.repr law) !theorems with
  | Some (_, _, yes) -> (try Lazy.force yes with Lazy.Undefined -> false (* its proof uses itself *))
  | None -> false
let facts (w : 'f Subtype.world) () = List.filter is_accepted w.laws

let shape (w : 'f Subtype.world) f : 'f Kernel_law.shape =
  match w.constant f, w.code f, w.name f with
  | Some (`Num q), _, _ -> Number q
  | Some (`Char c), _, _ -> Character c
  | Some (`Bool b), _, _ -> Boolean b
  | Some (`Tuple fs), _, _ -> Tuple fs
  | Some `Empty, _, _ -> List []
  | Some (`Cells fs), _, _ -> List fs
  | Some (`Start (x, op)), _, _ -> Fold (x, op)
  | Some (`Chain fs), _, _ -> Chain fs
  | Some (`On (a, f)), _, _ -> On (a, f)
  | Some (`Record ([ (s, get) ], None)), _, _ -> (match get () with Some x -> Tag_of (s, x) | None -> Other "a tag")
  | Some (`Record _), _, _ -> (
    match w.entries f with Some (entries, default) -> Map_of (entries, default) | None -> Other "a tag")
  | Some (`Quotient (s, r, true)), _, _ -> Quotient (s, r)
  | Some (`Quotient _), _, _ -> Other "a quotient that is not proven"
  | Some (`Class_of q), _, _ -> Class_of q
  | Some (`Class (q, x)), _, _ -> Class_with (q, x)
  | Some (`Lift (a, f)), _, _ -> Lift (a, f)
  | Some (`Inverse (s, op, e)), _, _ -> Inverse_in (s, op, e)
  | Some (`Theorem (t, law)), _, _ -> if is_accepted (t, law) then Theorem (t, law) else Other "a theorem that the kernel did not check"
  | None, Some (params, body, outside), _ -> Function (params, body, outside)
  | None, None, name -> (
    match w.view f, name, w.entries f with
    | Elem t, _, _ -> List_type t
    | Product ts, _, _ -> Product_type ts
    | Arrow (a, b), _, _ -> Arrow_type (a, b)
    | Prim name, _, _ | _, Some name, _ -> Builtin name
    | _, _, Some (entries, default) -> Map_of (entries, default)
    | _ -> match w.cells f with Some fs -> List fs | None -> Other "a map")

(* What `Group` and so on mean, for the kernel *)
let definitions name =
  Option.map
    (fun (_, laws) ->
      { Kernel_law.parts = (fun ~split parts -> Structure.named name ~split parts);
        laws = List.map (fun (law : Structure.law) -> (law.sets, law.test)) laws })
    (List.assoc_opt name Structure.all)

let poly = List.fold_left (fun p (m, q) -> Poly.add p (Poly.term m q)) Poly.zero

(* The prover's reason why these conditions cannot hold *)
let find_reason ~whole conditions =
  let premises = List.map (fun (r, p) -> (r, poly p)) conditions in
  let left = ref 600 in
  let spend () = decr left; if !left < 0 then raise Poly.Too_large in
  (* Linear takes the first equation that gives a variable, and one without
     products says more. *)
  let degree p = List.fold_left (fun d (m, _) -> max d (Ideal.degree m)) 0 (Poly.terms p) in
  let conditions = List.stable_sort (fun (_, p, _) (_, q, _) -> compare (degree p) (degree q)) (Linear.given premises) in
  let inverse, others = List.partition (fun (_, p, _) -> Poly.mentions Ideal.last p) conditions in
  let reason conditions =
    match Linear.values_or_reason ~premises ~spend ~integer:whole 0 (fun _ _ _ -> Q.zero) conditions with
    | Ok _ -> None
    | Error proof -> Some (Lazy.force proof)
  in
  (* What follows from the equations if something is not 0 *)
  let consequences () =
    let equations = List.filter_map (function Kernel.Zero, p, why -> Some (p, why) | _ -> None) (inverse @ others) in
    if inverse = [] || List.compare_length_with (List.filter (fun (p, _) -> degree p > 1) equations) 2 < 0 then []
    else begin
      left := min !left 300;
      Ideal.consequences ~spend equations
      |> List.filter (fun (p, _) -> not (Poly.mentions Ideal.last p))
      |> List.map (fun (p, why) -> (Kernel.Zero, p, why))
    end
  in
  match reason others with
  | Some proof -> Some proof
  | None -> (match consequences () with [] -> None | found -> reason (found @ others))

let refute ~whole conditions = try find_reason ~whole conditions with Poly.Too_large -> None

let shown = ref 0 and time = ref 0. and wrong = ref []
(* With AXM_WHY="a list", the programs with such a law are printed, and with
   AXM_WHY=all those with any law that is not checked. *)
let not_shown : (string, int) Hashtbl.t = Hashtbl.create 16

(* ---- changed laws ---- *)

let random = Random.State.make [| 91 |]
let changed = ref 0 and still_true = ref 0

(* The law with one number, one Boolean or one operation in it changed *)
let change (law : Ast.t) =
  let other = function
    | "<" -> ">" | ">" -> "<" | "=" -> "≠" | "≠" -> "=" | "and" -> "or" | "or" -> "and" | "+" -> "*" | "*" -> "+" | "-" -> "+"
    | "div" -> "mod" | "mod" -> "div" | "Number" -> "Integer" | "Integer" -> "Number" | x -> x
  in
  let places = ref 0 and at = ref (-1) in
  let here () = incr places; !places - 1 = !at in
  let rec go (e : Ast.t) =
    let all = List.map go in
    let node : Ast.node =
      match e.node with
      | Num q when here () -> Num (Q.add q (if Random.State.bool random then Q.one else Q.minus_one))
      | Bool b when here () -> Bool (not b)
      | Op x when other x <> x && here () -> Op (other x)
      | Name x when other x <> x && here () -> Name (other x)
      | Paren e -> Paren (go e)
      | Infix (n, e) -> Infix (n, go e)
      | Defers (xs, e) -> Defers (xs, go e)
      | Call (f, es) -> let f = go f in Call (f, all es)
      | Tuple es -> Tuple (all es)
      | List es -> List (all es)
      | Fn (ps, body) -> Fn (ps, go body)
      | Get (a, b) -> let a = go a in Get (a, go b)
      | Map { pairs; default } ->
        let pairs = List.map (fun (k, v) -> (k, go v)) pairs in
        Map { pairs; default = Option.map go default }
      | n -> n
    in
    { e with node }
  in
  ignore (go law);
  if !places = 0 then None
  else begin
    at := Random.State.int random !places;
    places := 0;
    Some (go law)
  end

(* What the kernel says of a changed law is compared with what running it gives. *)
let try_changed : 'f. 'f Subtype.world -> 'f -> 'f -> unit =
  fun w a b ->
  match w.code b with
  | None -> ()
  | Some (params, body, _) ->
    match Option.bind (change body) (fun body -> w.derive b params body []) with
    | None -> ()
    | Some b ->
      incr changed;
      if Kernel_law.check (shape w) ~definitions ~same:w.same ~recursive:(Subtype.recursive w) ~facts:(facts w) ~refute a b = Ok () then begin
        incr still_true;
        let is_false v =
          Subtype.total := Subtype.max_total - Trial.per_question;
          Subtype.holds w a v = Some true && match w.answer b v with `Bool true | `Unknown -> false | _ -> true
        in
        (* The recursion for a large number can be too deep for the interpreter. *)
        let rec is_small = function
          | Value.Num q -> Q.lt (Q.abs q) (Q.of_int 10_000)
          | Tuple vs -> List.for_all is_small vs
          | _ -> true
        in
        match List.find_opt is_false (List.filter is_small (Trial.sampled w a)) with
        | Some v ->
          wrong := Printf.sprintf "the kernel accepts a law that is false for %s, changed from one in:\n%s" (Structure.describe v) !Trial.source :: !wrong
        | None -> ()
      end

let last_lines source =
  let lines = List.filter (( <> ) "") (List.map String.trim (String.split_on_char '\n' source)) in
  let n = List.length lines in
  String.concat " | " (List.filteri (fun i _ -> i >= n - 3) lines)

let law : 'f. 'f Subtype.world -> 'f -> 'f -> unit =
  fun w a b ->
  let start = Sys.time () in
  (match Kernel_law.check (shape w) ~definitions ~same:w.same ~recursive:(Subtype.recursive w) ~facts:(facts w) ~refute a b with
   | Ok () ->
     incr shown; if !shown mod 3 = 0 then try_changed w a b
   | Error why ->
     if String.starts_with ~prefix:"a wrong reason" why then wrong := (why ^ ", in:\n" ^ !Trial.source) :: !wrong;
     if List.mem (Sys.getenv_opt "AXM_WHY") [ Some why; Some "all" ] then Printf.printf "%s, in: %s\n" why (last_lines !Trial.source);
     Trial.count not_shown why
   );
  time := !time +. (Sys.time () -. start)

(* The law without its steps *)
let rec without_steps (e : Ast.t) : Ast.t =
  match e.node with
  | Let { items; body } when List.for_all (function Ast.Claim _ -> true | _ -> false) items -> without_steps body
  | Call (f, es) -> { e with node = Call (f, List.map without_steps es) }
  | Paren e' -> { e with node = Paren (without_steps e') }
  | _ -> e

(* What a theorem says is true if the kernel accepts it, or the law with the
   steps. Both are made at the same place, so their names have the same values. *)
let theorem : 'f. 'f Subtype.world -> 'f -> 'f -> 'f -> unit =
  fun w a law statement ->
  let is_true b = Kernel_law.check (shape w) ~definitions ~same:w.same ~recursive:(Subtype.recursive w) ~facts:(facts w) ~refute a b = Ok () in
  let says_the_same () =
    match w.code law, w.code statement with
    | Some (xs, p, _), Some (ys, q, _) -> xs = ys && without_steps p = without_steps q
    | _ -> false
  in
  let accepted = lazy (is_true statement || (says_the_same () && is_true law)) in
  theorems := (Obj.repr a, Obj.repr statement, accepted) :: List.filteri (fun i _ -> i < 100) !theorems

(* One test asks about a million small types in the same program. *)
let per_program = 1_000
let program = ref "" and asked = ref 0

let is_early () =
  if !program != !Trial.source then begin
    program := !Trial.source;
    asked := 0
  end;
  incr asked;
  !asked <= per_program

let start () =
  Trial.start ();
  match !Subtype.trial with
  | None -> ()
  | Some t ->
    let about_types w about parts a b is_false =
      t.about_types w about parts a b is_false;
      if is_early () then law w a b
    and law w a b =
      t.law w a b;
      if not !Trial.again && is_early () then law w a b
    in
    Subtype.trial := Some { t with theorem; about_types; law }

let report suite =
  let missing = Hashtbl.fold (fun k n l -> (n, k) :: l) not_shown [] |> List.sort (Fun.flip compare) in
  let count = List.fold_left (fun a (n, _) -> a + n) 0 missing in
  if !shown + count > 0 then
    Printf.printf "%s: %d laws checked by the kernel in %.1f s, %d not yet%s; %d changed laws, %d of them still true\n" suite !shown !time count
      (if missing = [] then "" else ": " ^ String.concat ", " (List.map (fun (n, k) -> Printf.sprintf "%d %s" n k) missing))
      !changed !still_true

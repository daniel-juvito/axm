(* Gives the kernel what counts as proven. It runs the law itself, and only the
   reasons why a case cannot be come from the prover. *)

(* The last theorems, and whether the kernel accepts them. It is asked when one
   is used. Only those that it accepts may help with a law. *)
let theorems : (Obj.t * Obj.t * bool Lazy.t) list ref = ref []
let is_accepted (t, law) =
  match List.find_opt (fun (t', law', _) -> t' == Obj.repr t && law' == Obj.repr law) !theorems with
  | Some (_, _, yes) -> (try Lazy.force yes with Lazy.Undefined -> false (* its proof uses itself *))
  | None -> false
let add a statement accepted =
  theorems := (Obj.repr a, Obj.repr statement, accepted) :: List.filteri (fun i _ -> i < Subtype.max_laws) !theorems

let facts w law () =
  let all = List.filter is_accepted (Subtype.relevant w law) in
  let near = Subtype.nearest w law all in
  if List.compare_lengths near all = 0 then [ all ] else [ all; near ]

let shape (w : 'f Subtype.world) f : 'f Kernel_law.shape =
  match w.constant f, w.code f, w.name f with
  | Some (`Num q), _, _ -> Number q
  | Some (`Char c), _, _ -> Character c
  | Some (`Bool b), _, _ -> Boolean b
  | Some (`Tuple fs), _, _ -> Tuple fs
  | Some `Empty, _, _ -> List []
  | Some (`Cells fs), _, _ -> List fs
  | Some (`Chain fs), _, _ -> Chain fs
  | Some (`Fold (op, right)), _, _ -> Folding (op, right)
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
  | Some (`Theorem (t, law, _)), _, _ -> if is_accepted (t, law) then Theorem (t, law) else Other "a theorem that the kernel did not check"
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

(* Ok if the kernel follows that every a is a b, and otherwise why it does not *)
let check w a b =
  Kernel_law.check (shape w) ~definitions ~same:w.Subtype.same ~recursive:(Subtype.recursive w) ~facts:(facts w b) ~refute a b

(* The law without its steps *)
let rec without_steps (e : Ast.t) : Ast.t =
  match e.node with
  | Let { items; body } when List.for_all (function Ast.Claim _ -> true | _ -> false) items -> without_steps body
  | Call (f, es) -> { e with node = Call (f, List.map without_steps es) }
  | Paren e' -> { e with node = Paren (without_steps e') }
  (* The conditions of a law stand in an if, which is a map. *)
  | Get (f, x) -> { e with node = Get (without_steps f, without_steps x) }
  | Map m -> { e with node = Map { m with pairs = List.map (fun (k, v) -> (k, without_steps v)) m.pairs } }
  | _ -> e

(* What a theorem says is true if the kernel accepts it, or the law with the
   steps. Both are made at the same place, so their names have the same values.
   A step that is a theorem itself may be needed too. *)
let theorem : 'f. 'f Subtype.world -> ('f * 'f) list -> 'f -> 'f -> 'f -> unit =
  fun w steps a law statement ->
  let is_true b =
    check w a b = Ok ()
    || List.exists
         (fun ((about, says) as step) ->
           is_accepted step
           &&
           match w.cover a with
           | Some c when not (w.same a about) -> check w about (w.given says (c.onto b)) = Ok ()
           | _ -> check w a (w.given says b) = Ok ())
         steps
  in
  let says_the_same () =
    match w.code law, w.code statement with
    | Some (xs, p, _), Some (ys, q, _) -> xs = ys && without_steps p = without_steps q
    | _ -> false
  in
  add a statement (lazy (is_true statement || (says_the_same () && is_true law)))

(* What `axm check` does with every law that counts as proven: [report] gets the
   place in the program, and why the kernel does not follow the proof. *)
let trial report : Subtype.trial =
  let place = ref Ast.no_pos in
  let law : 'f. 'f Subtype.world -> 'f -> 'f -> unit =
    fun w a b ->
    match check w a b with
    | Ok () -> ()
    | Error why -> report !place why
    | exception Stack_overflow -> report !place "the proof is too deep"
  in
  { at = (fun pos -> place := pos); law; theorem; assume = (fun _ a statement -> add a statement (lazy true)); answers = (fun _ _ -> ()); refuted = (fun _ _ _ _ -> ()); about_types = (fun w _ _ a b _ -> law w a b) }

(* Run f with this. *)
let checked report f =
  let before = !Subtype.trial in
  Subtype.trial := Some (trial report);
  Fun.protect f ~finally:(fun () -> Subtype.trial := before; theorems := [])

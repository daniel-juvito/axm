(* Can these conditions on numbers hold at the same time? This is Gaussian
   elimination for the equations and Fourier-Motzkin elimination for the rest,
   which is exact for linear conditions on fractions.

   In a condition that is not linear, every product of variables counts as a
   number of its own. Then the conditions say less than they do, so the answer
   "no" is still certain. *)

type relation = Zero | Negative | Not_positive
type condition = relation * Poly.t

(* A bound, and whether it is excluded. *)
type bound = (Q.t * bool) option

exception Impossible

let max_conditions = 200

(* Conditions with only a constant left are true, or there is no solution. *)
let simplify conditions =
  let useful (relation, p) =
    match Poly.to_constant p with
    | None -> true
    | Some q ->
      let s = Q.sign q in
      let true_ = match relation with Zero -> s = 0 | Negative -> s < 0 | Not_positive -> s <= 0 in
      if true_ then false else raise Impossible
  in
  let kept = List.filter useful conditions in
  if List.compare_length_with kept max_conditions > 0 then raise Poly.Too_large;
  kept

(* The same condition with a first coefficient of 1 or -1, once. *)
let distinct conditions =
  let unit (relation, p) =
    let q = snd (Poly.leading p) in
    (relation, Poly.scale (Q.inv (Q.abs q)) p)
  in
  let same (r, p) (s, q) = r = s && Poly.is_zero (Poly.sub p q) in
  List.fold_left
    (fun acc c -> let c = unit c in if List.exists (same c) acc then acc else c :: acc)
    [] conditions
  |> List.rev

(* Values for all variables below n that meet the conditions, or None if there
   are none. [pick i lo hi] chooses a value for variable i between two bounds.
   Products are not checked, so for conditions that are not linear the values
   are only a guess. [spend] is called for every step. *)
let solve ~spend n pick conditions =
  let product = function [ (_, 1) ] -> false | _ -> true in
  (* The value of p, and what each variable or product was given. *)
  let value given p =
    List.fold_left
      (fun sum (m, q) ->
        let v = if m = [] then Q.one else Option.value (List.assoc_opt m given) ~default:Q.zero in
        Q.add sum (Q.mul q v))
      Q.zero (Poly.terms p)
  in
  let choose m lo hi =
    match m with
    | [ (i, 1) ] -> pick i lo hi
    | _ -> (
      match lo, hi with
      | Some (l, _), Some (h, _) -> Q.div (Q.add l h) (Q.of_int 2)
      | Some (l, _), None -> Q.add l Q.one
      | None, Some (h, _) -> Q.sub h Q.one
      | None, None -> Q.zero)
  in
  let rec go conditions =
    spend ();
    let conditions = simplify conditions in
    match List.partition (fun (r, _) -> r = Zero) conditions with
    | (_, p) :: equations, others -> equation p (equations @ others)
    | [], others -> eliminate (distinct others)
  (* Solve p = 0 for a variable that is not in a product, if there is one, and
     put the solution in its place. *)
  and equation p rest =
    let terms = Poly.terms p in
    let alone (m, _) =
      match m with
      | [ (i, 1) ] -> not (List.exists (fun (m', _) -> m' <> m && List.mem_assoc i m') terms)
      | _ -> false
    in
    let solution (m, q) = Poly.scale (Q.neg (Q.inv q)) (Poly.sub p (Poly.term m q)) in
    match List.find_opt alone terms with
    | Some (([ (i, _) ] as m), q) ->
      let e = solution (m, q) in
      let given = go (List.map (fun (r, c) -> (r, Poly.substitute i e c)) rest) in
      (m, value given e) :: given
    | _ ->
      let m, q = Poly.leading p in
      let e = solution (m, q) in
      let replace c =
        let k = Poly.coefficient m c in
        Poly.add (Poly.sub c (Poly.term m k)) (Poly.scale k e)
      in
      let given = go (List.map (fun (r, c) -> (r, replace c)) rest) in
      (m, value given e) :: given
  (* Products first and variable 0 last, so that it gets its value first. *)
  and eliminate conditions =
    let monomials =
      List.concat_map (fun (_, p) -> List.map fst (Poly.terms p)) conditions
      |> List.filter (( <> ) [])
      |> List.sort_uniq (fun a b -> compare (product b, b) (product a, a))
    in
    match monomials with
    | [] -> []
    | m :: _ ->
      let with_m, without =
        List.partition (fun (_, p) -> Q.sign (Poly.coefficient m p) <> 0) conditions
      in
      (* Each says m < e or m > e, or allows both to be equal. *)
      let bound (relation, p) =
        let k = Poly.coefficient m p in
        (relation, Poly.scale (Q.neg (Q.inv k)) (Poly.sub p (Poly.term m k)))
      in
      let upper, lower = List.partition (fun (_, p) -> Q.sign (Poly.coefficient m p) > 0) with_m in
      let upper = List.map bound upper and lower = List.map bound lower in
      let between (r, l) (s, u) =
        spend ();
        ((if r = Negative || s = Negative then Negative else Not_positive), Poly.sub l u)
      in
      let given = go (List.concat_map (fun l -> List.map (between l) upper) lower @ without) in
      let nearest better bounds =
        List.fold_left
          (fun best (r, e) ->
            let q = value given e and strict = r = Negative in
            match best with
            | Some (b, s) when Q.equal b q -> Some (b, s || strict)
            | Some (b, _) when not (better q b) -> best
            | _ -> Some (q, strict))
          None bounds
      in
      let v = choose m (nearest Q.gt lower) (nearest Q.lt upper) in
      (m, v) :: given
  in
  match go conditions with
  | given ->
    let one i =
      match List.assoc_opt [ (i, 1) ] given with Some q -> q | None -> pick i None None
    in
    Some (List.init n one)
  | exception Impossible -> None

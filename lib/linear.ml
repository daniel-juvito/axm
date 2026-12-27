(* Can these conditions on numbers hold at the same time? This is Gaussian
   elimination for the equations and Fourier-Motzkin elimination for the rest,
   which is exact for linear conditions on fractions. Where the numbers are
   whole it is the Omega test (Pugh, 1991), which is exact too.

   In a condition that is not linear, every product of variables counts as a
   number of its own. Then the conditions say less than they do, so the answer
   "no" is still certain. Before that, a condition of degree 2 is written as a
   sum of squares, if it is one. *)

type relation = Kernel.relation = Zero | Negative | Not_positive
type condition = relation * Poly.t

(* A bound, and whether it is excluded. *)
type bound = (Q.t * bool) option

exception Impossible of Reason.impossible

let contradiction why = raise (Impossible (False why))

(* Called for all conditions that cannot hold, with the reason for the kernel.
   Nothing is done with it now, but the tests check it. *)
let refuted : (whole:(int -> bool) -> condition list -> Kernel.proof Lazy.t -> unit) ref =
  ref (fun ~whole:_ _ _ -> ())

(* From here on, each condition comes with the reason why it holds. *)

let max_conditions = 200

(* The sum without its constant is a whole number, so dividing by the largest
   factor and rounding the constant loses nothing. *)
let tighten (relation, p, why) =
  let sum = List.filter (fun (m, _) -> m <> []) (Poly.terms p) in
  let nums = List.fold_left (fun g (_, (q : Q.t)) -> Z.gcd g q.num) Z.zero sum
  and dens = List.fold_left (fun l (_, (q : Q.t)) -> Z.lcm l q.den) Z.one sum in
  let by = Q.make dens nums in
  let p = Poly.scale by p and why = Reason.scaled by why in
  let c = Poly.coefficient [] p in
  let round q = Poly.add p (Poly.constant (Q.sub q c)) in
  match relation with
  | Zero -> if Range.is_whole c then (Zero, p, why) else contradiction why
  | Not_positive when Range.is_whole c -> (Not_positive, p, why)
  | Not_positive -> (Not_positive, round (Range.ceil c), Reason.make (Round why))
  | Negative -> (Not_positive, round (Q.add (Range.floor c) Q.one), Reason.make (Round why))

(* A sum of squares is never negative, and it is 0 only if every square is. So
   p = c * l^2 + ... + k with k > 0 meets no condition, and with k = 0 it only
   meets those that allow 0, where every l is 0. *)
let without_squares ((relation, p, why) as condition) =
  let zeros p why =
    (* The condition without these squares *)
    let less squares =
      let part (c, l) = (Poly.constant c, Reason.make (Square l)) in
      if squares = [] then why else Reason.sum (lazy ((Poly.constant Q.one, why) :: List.map part squares))
    in
    match Poly.squares p with
    | Some (ls, k) when Q.sign k > 0 || (Q.sign k = 0 && relation = Negative) -> contradiction (less ls)
    | Some (ls, k) when Q.sign k = 0 ->
      let root ((_, l) as square) =
        (Zero, l, Reason.make (Root (less (List.filter (( != ) square) ls), l)))
      in
      Some (List.map root ls)
    | _ -> None
    | exception Poly.Too_large -> None
  in
  let found =
    match zeros p why with
    | None when relation = Zero -> zeros (Poly.neg p) (Reason.scaled Q.minus_one why)
    | r -> r
  in
  Option.value found ~default:[ condition ]

(* Conditions with only a constant left are true, or there is no solution. *)
let simplify whole conditions =
  let useful ((relation, p, why) as c) =
    match Poly.to_constant p with
    | None ->
      Some (if List.for_all (fun (m, _) -> whole m) (Poly.terms p) then tighten c else c)
    | Some q ->
      let s = Q.sign q in
      let true_ = match relation with Zero -> s = 0 | Negative -> s < 0 | Not_positive -> s <= 0 in
      if true_ then None else contradiction why
  in
  let kept = List.filter_map useful conditions in
  if List.compare_length_with kept max_conditions > 0 then raise Poly.Too_large;
  kept

(* Every condition once. *)
let distinct conditions =
  let unit (relation, p, _) = (relation, Poly.scale (Q.inv (Q.abs (snd (Poly.leading p)))) p) in
  let same c d =
    let (r, p) = unit c and (s, q) = unit d in
    r = s && Poly.is_zero (Poly.sub p q)
  in
  List.rev
    (List.fold_left (fun acc c -> if List.exists (same c) acc then acc else c :: acc) [] conditions)

(* Values for the variables below n that meet the conditions, or the reason why
   there are none. [integer i] says whether variable i is a whole number.
   [pick i lo hi] chooses a value for variable i between two bounds. Products are
   not checked, so for conditions that are not linear the values are only a
   guess. [spend] is called for every step. Each condition comes with the reason
   why it follows from the premises. *)
let values_or_reason ~premises ~spend ~integer n pick conditions =
  let last =
    let variables (_, p, _) = List.concat_map (fun (m, _) -> List.map fst m) (Poly.terms p) in
    List.fold_left max (n - 1) (List.concat_map variables conditions)
  in
  (* New variables are whole numbers. *)
  let fresh = ref last and names = ref [] in
  let whole m = List.for_all (fun (i, _) -> i > last || integer i) m in
  let product = function [ (_, 1) ] -> false | _ -> true in
  let choose m lo hi =
    let fits q = Range.above lo q && Range.below hi q && ((not (whole m)) || Range.is_whole q) in
    let own () =
      match lo, hi with
      | _ when fits Q.zero -> Q.zero
      | Some (l, _), _ when whole m -> Range.ceil l
      | _, Some (h, _) when whole m -> Range.floor h
      | Some (l, _), Some (h, _) -> Q.div (Q.add l h) (Q.of_int 2)
      | Some (l, _), None -> Q.add l Q.one
      | None, Some (h, _) -> Q.sub h Q.one
      | None, None -> Q.zero
    in
    match m with
    | [ (i, 1) ] when i < n -> let q = pick i lo hi in if fits q then q else own ()
    | _ -> own ()
  in
  let given_to given m =
    if m = [] then Q.one
    else match List.assoc_opt m given with Some q -> q | None -> choose m None None
  in
  let value given p =
    List.fold_left (fun sum (m, q) -> Q.add sum (Q.mul q (given_to given m))) Q.zero (Poly.terms p)
  in
  let alone p = function
    | [ (i, 1) ] as m ->
      not (List.exists (fun (m', _) -> m' <> m && List.mem_assoc i m') (Poly.terms p))
    | _ -> false
  in
  let is_unit q = Q.equal (Q.abs q) Q.one in
  let rec go conditions =
    spend ();
    let conditions = simplify whole (List.concat_map without_squares conditions) in
    (* An equation that gives a variable says more than one that only gives a
       product, so it comes first. *)
    let gives_variable (r, p, _) = r = Zero && List.exists (fun (m, _) -> alone p m) (Poly.terms p) in
    let equations, others = List.partition (fun (r, _, _) -> r = Zero) conditions in
    match List.partition gives_variable equations with
    | (_, p, why) :: some, rest | ([] as some), (_, p, why) :: rest -> equation p why (some @ rest @ others)
    | [], [] -> eliminate (distinct others)
  (* Put e in the place of a variable, or of a product. This is where m - e = 0
     comes from: *)
  and replace p m e equal conditions =
    (* The new c, and k in c = k * (m - e) + the new c *)
    let in_ c =
      match m with
      | [ (i, 1) ] when alone p m -> (Poly.substitute i e c, lazy (Poly.quotient i e c))
      | _ ->
        let k = Poly.coefficient m c in
        (Poly.add (Poly.sub c (Poly.term m k)) (Poly.scale k e), lazy (Poly.constant k))
    in
    let change (r, c, why) =
      let c', k = in_ c in
      (r, c', Reason.sum (lazy [ (Poly.constant Q.one, why); (Poly.neg (Lazy.force k), equal) ]))
    in
    let given = go (List.map change conditions) in
    (m, value given e) :: given
  (* Solve p = 0 for a variable, or else for a product. *)
  and equation p why rest =
    let terms = List.filter (fun (m, _) -> m <> []) (Poly.terms p) in
    let first test = List.find_opt test terms in
    let fraction (m, _) = not (whole m) in
    let simple t = fraction t || (is_unit (snd t) && not (List.exists fraction terms)) in
    let found =
      match first (fun t -> simple t && alone p (fst t)) with
      | Some t -> Some t
      | None -> first simple
    in
    match found with
    | Some (m, q) ->
      replace p m (Poly.scale (Q.neg (Q.inv q)) (Poly.sub p (Poly.term m q))) (Reason.scaled (Q.inv q) why) rest
    | None ->
      (* All are whole, and no coefficient is 1. This gives an equation with
         smaller coefficients and a new variable. *)
      let smaller a b = if Q.lt (Q.abs (snd b)) (Q.abs (snd a)) then b else a in
      let m, q = List.fold_left smaller (List.hd terms) terms in
      let by = Q.add (Q.abs q) Q.one in
      let nearest a = Range.floor (Q.add (Q.div a by) (Q.of_ints 1 2)) in
      let rest_of a = Q.sub a (Q.mul by (nearest a)) in
      incr fresh;
      let name =
        let times (m, a) = Poly.term m (Q.neg (nearest a)) in
        Reason.make (Name (!fresh, List.fold_left Poly.add Poly.zero (List.map times (Poly.terms p))))
      in
      names := (!fresh, name) :: !names;
      let others =
        List.fold_left
          (fun acc (m', a) -> if m' = m then acc else Poly.add acc (Poly.term m' (rest_of a)))
          (Poly.scale (Q.neg by) (Poly.variable !fresh))
          (Poly.terms p)
      in
      let sign = Q.of_int (Q.sign q) in
      let equal =
        Reason.sum (lazy [ (Poly.constant (Q.mul sign by), name); (Poly.constant (Q.neg sign), why) ])
      in
      replace p m (Poly.scale sign others) equal ((Zero, p, why) :: rest)
  (* Fractions first, products before variables, and variable 0 last, so that it
     gets its value first. *)
  and eliminate conditions =
    let with_ m = List.partition (fun (_, p, _) -> Q.sign (Poly.coefficient m p) <> 0) conditions in
    (* Nothing is lost if all coefficients on one side are 1. *)
    let exact m =
      let ks = List.map (fun (_, p, _) -> Poly.coefficient m p) (fst (with_ m)) in
      List.for_all (fun k -> Q.leq k Q.one) ks || List.for_all (fun k -> Q.geq k Q.minus_one) ks
    in
    let order m = (whole m, not (product m), whole m && not (exact m)) in
    let monomials =
      List.concat_map (fun (_, p, _) -> List.map fst (Poly.terms p)) conditions
      |> List.filter (( <> ) [])
      |> List.sort_uniq (fun a b -> compare (order a, b) (order b, a))
    in
    match monomials with
    | [] -> []
    | m :: _ when whole m -> eliminate_whole m conditions (with_ m)
    | m :: _ ->
      let with_m, without = with_ m in
      (* Each says m < e or m > e, or allows both to be equal. *)
      let bound (relation, p, why) =
        let k = Poly.coefficient m p in
        ( relation,
          Poly.scale (Q.neg (Q.inv k)) (Poly.sub p (Poly.term m k)),
          Reason.scaled (Q.inv (Q.abs k)) why )
      in
      let upper, lower = List.partition (fun (_, p, _) -> Q.sign (Poly.coefficient m p) > 0) with_m in
      let upper = List.map bound upper and lower = List.map bound lower in
      let between (r, l, why) (s, u, why') =
        spend ();
        ( (if r = Negative || s = Negative then Negative else Not_positive),
          Poly.sub l u,
          Reason.sum (lazy Poly.[ (constant Q.one, why); (constant Q.one, why') ]) )
      in
      let given = go (List.concat_map (fun l -> List.map (between l) upper) lower @ without) in
      let nearest better bounds =
        List.fold_left
          (fun best (r, e, _) ->
            let q = value given e and strict = r = Negative in
            match best with
            | Some (b, s) when Q.equal b q -> Some (b, s || strict)
            | Some (b, _) when not (better q b) -> best
            | _ -> Some (q, strict))
          None bounds
      in
      (m, choose m (nearest Q.gt lower) (nearest Q.lt upper)) :: given
  (* Each condition says b * m >= e or a * m <= e, with whole numbers. *)
  and eliminate_whole m conditions (with_m, without) =
    let side (_, p, why) =
      let k = Poly.coefficient m p in
      let e = Poly.sub p (Poly.term m k) in
      if Q.sign k > 0 then Either.Left (k, Poly.neg e, why) else Right (Q.neg k, e, why)
    in
    let upper, lower = List.partition_map side with_m in
    let pairs lower pair = List.concat_map (fun l -> List.map (fun u -> spend (); pair l u) upper) lower @ without in
    let parts a why b why' = lazy Poly.[ (constant a, why); (constant b, why') ] in
    let between (a, l) (b, u) = Poly.sub (Poly.scale a l) (Poly.scale b u) in
    let near_pairs () =
      pairs lower (fun (b, l, why) (a, u, why') ->
          (Not_positive, between (a, l) (b, u), Reason.sum (parts a why b why')))
    in
    let finish given =
      let bound better round sides =
        List.fold_left
          (fun best (k, e, _) ->
            let q = round (Q.div (value given e) k) in
            match best with Some (b, _) when not (better q b) -> best | _ -> Some (q, false))
          None sides
      in
      (m, choose m (bound Q.gt Range.ceil lower) (bound Q.lt Range.floor upper)) :: given
    in
    let one (k, _, _) = Q.equal k Q.one in
    if List.for_all one upper || List.for_all one lower then finish (go (near_pairs ()))
    else begin
      let greatest = List.fold_left (fun a (k, _, _) -> Q.max a k) Q.one upper in
      (* If b * m is more than e + last for each lower bound, then there is a
         whole number between the bounds if there is a gap between them. *)
      let far (b, e, why) =
        let last = Range.floor (Q.div (Q.sub (Q.sub (Q.mul greatest b) greatest) b) greatest) in
        ((b, e, why), last, if Q.sign last < 0 then why else Reason.make Assumed)
      in
      let lower = List.map far lower in
      let gap ((b, l, _), last, why) (a, u, why') =
        let extra = Q.mul (Q.sub a Q.one) (Q.sub b Q.one) in
        ( Not_positive,
          Poly.add (between (a, l) (b, u)) (Poly.constant extra),
          Reason.sum ~less:(Q.sub (Q.mul a (Q.add last Q.one)) extra) (parts a why b why') )
      in
      match go (pairs lower gap) with
      | given -> finish given
      | exception Impossible no_gap ->
        ignore (go (near_pairs ()));
        (* If there is a solution, m is close to one of its lower bounds. *)
        let rec try_ = function
          | [] -> raise (Impossible no_gap)
          | ((b, e, why), last, far) :: rest ->
            if Q.gt last (Q.of_int max_conditions) then raise Poly.Too_large;
            let last = Q.to_int last in
            (* [why] says that b * m >= e + i. *)
            let rec from i why =
              if i > last then try_ rest
              else begin
                let p = Poly.sub (Poly.term m b) (Poly.add e (Poly.constant (Q.of_int i))) in
                let low = Reason.make Assumed and high = if i = last then far else Reason.make Assumed in
                match go ((Zero, p, Reason.make (Both (low, why))) :: conditions) with
                | given -> given
                | exception Impossible here -> (
                  match from (i + 1) high with
                  | given -> given
                  | exception Impossible more -> raise (Impossible (Cases (Poly.neg p, (low, here), (high, more)))))
              end
            in
            from 0 why
        in
        try_ lower
    end
  in
  match go conditions with
  | given -> Ok (List.init n (fun i -> given_to given [ (i, 1) ]))
  | exception Impossible why ->
    Error (lazy (Reason.to_kernel ~names:!names ~conditions:(List.length premises) why))

(* The same without the reason, which only the tests look at. *)
let solve_from ~premises ~spend ~integer n pick conditions =
  match values_or_reason ~premises ~spend ~integer n pick conditions with
  | Ok values -> Some values
  | Error proof ->
    !refuted ~whole:(fun i -> i >= 0 && integer i) premises proof;
    None

(* The conditions as they are given, with that as their reason. The first one
   has this number. *)
let given ?(first = 0) = List.mapi (fun i (r, p) -> (r, p, Reason.make (Given (first + i))))

let solve ~spend ~integer n pick conditions =
  solve_from ~premises:conditions ~spend ~integer n pick (given conditions)

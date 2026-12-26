(* What follows from equations between products. If p = 0 for each p in a list,
   then every sum of multiples of them is 0 too. Buchberger's algorithm finds
   the multiples in which products cancel: from a * d = b * c and c * f = d * e
   it gets d * (a * f - b * e) = 0. *)

(* The largest part of a polynomial: first the one with most of [last], and then
   the one of the highest degree. So the results without [last] are all that
   the equations say about the other variables. *)
let last = -1

let degree m = List.fold_left (fun d (_, n) -> d + n) 0 m

let larger a b =
  let key m = (Poly.exponent last m, degree m) in
  match compare (key a) (key b) with
  | 0 ->
    (* The one with more of the first variable that is not the same in both. *)
    let rec go a b =
      match a, b with
      | (i, n) :: a, (j, k) :: b -> if i = j then if n = k then go a b else n > k else i < j
      | _ -> a <> []
    in
    go a b
  | c -> c > 0

let leading p =
  match Poly.terms p with
  | [] -> invalid_arg "Ideal.leading"
  | t :: ts -> List.fold_left (fun (m, q) (n, r) -> if larger n m then (n, r) else (m, q)) t ts

(* a / b, if that is a product too *)
let over a b =
  if List.for_all (fun (i, n) -> Poly.exponent i a >= n) b then
    Some (List.filter_map (fun (i, n) -> match n - Poly.exponent i b with 0 -> None | n -> Some (i, n)) a)
  else None

let common_multiple a b =
  let more = List.filter (fun (i, _) -> Poly.exponent i a = 0) b in
  List.sort compare (List.map (fun (i, n) -> (i, max n (Poly.exponent i b))) a @ more)

let unit p = Poly.scale (Q.inv (snd (leading p))) p
let times m q p = Poly.mul (Poly.term m q) p

(* p without multiples of these, whose leading coefficients are 1. *)
let rec rest ~spend basis p =
  if Poly.is_zero p then p
  else begin
    spend ();
    let m, q = leading p in
    match List.find_map (fun b -> Option.map (fun k -> (k, b)) (over m (fst (leading b)))) basis with
    | Some (k, b) -> rest ~spend basis (Poly.sub p (times k q b))
    | None ->
      let first = Poly.term m q in
      Poly.add first (rest ~spend basis (Poly.sub p first))
  end

let max_size = 40

(* Equations that say the same as these, with all that can be found by
   cancelling. Raises Poly.Too_large if they are too many. *)
let consequences ~spend equations =
  let rec go basis = function
    | [] -> basis
    | p :: more -> (
      match rest ~spend basis p with
      | p when Poly.is_zero p -> go basis more
      | p when Poly.to_constant p <> None -> [ p ]
      | p ->
        let p = unit p in
        if List.length basis >= max_size then raise Poly.Too_large;
        let m = fst (leading p) in
        let cancel b =
          let n = fst (leading b) in
          let all = common_multiple m n in
          (* Without a common factor nothing new comes out. *)
          if degree all = degree m + degree n then None
          else
            let part m p = times (Option.get (over all m)) Q.one p in
            Some (Poly.sub (part m p) (part n b))
        in
        (* Those that p makes smaller are looked at again. *)
        let again, kept = List.partition (fun b -> over (fst (leading b)) m <> None) basis in
        let found = List.filter_map cancel kept in
        let size p = if Poly.is_zero p then 0 else degree (fst (leading p)) in
        go (p :: kept) (List.stable_sort (fun a b -> compare (size a) (size b)) (again @ found @ more)))
  in
  go [] equations

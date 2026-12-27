(* Polynomials with rational coefficients, in variables 0, 1, 2, ... Every
   polynomial has one representation, so two of them are equal everywhere if
   and only if they are the same here. *)

(* The exponent of each variable, without those that are 0. *)
module Monomial = struct
  type t = (int * int) list
  let compare : t -> t -> int = compare
end

module M = Map.Make (Monomial)

type t = Q.t M.t  (* no coefficient is 0 *)

exception Too_large

let max_degree = 32
let max_terms = 500
let max_bits = 10_000  (* of a coefficient *)

let zero : t = M.empty
let term m q : t = if Q.sign q = 0 then zero else M.singleton m q
let constant q = term [] q
let variable i = term [ (i, 1) ] Q.one

let is_zero = M.is_empty

let to_constant (p : t) =
  match M.bindings p with [] -> Some Q.zero | [ ([], q) ] -> Some q | _ -> None

let to_variable (p : t) =
  match M.bindings p with [ ([ (i, 1) ], q) ] when Q.equal q Q.one -> Some i | _ -> None

let checked (p : t) =
  let large (q : Q.t) = Z.numbits q.num > max_bits || Z.numbits q.den > max_bits in
  if M.cardinal p > max_terms || M.exists (fun _ q -> large q) p then raise Too_large;
  p

let add (a : t) (b : t) =
  let sum _ x y = let q = Q.add x y in if Q.sign q = 0 then None else Some q in
  checked (M.union sum a b)

let scale q (p : t) = if Q.sign q = 0 then zero else checked (M.map (Q.mul q) p)
let neg p = scale Q.minus_one p
let sub a b = add a (neg b)

let rec times (a : Monomial.t) (b : Monomial.t) : Monomial.t =
  match a, b with
  | [], m | m, [] -> m
  | (i, n) :: a', (j, k) :: b' ->
    if i = j then (i, n + k) :: times a' b'
    else if i < j then (i, n) :: times a' b
    else (j, k) :: times a b'

let mul (a : t) (b : t) =
  M.fold
    (fun m x acc ->
      M.fold
        (fun n y acc ->
          let mn = times m n in
          if List.fold_left (fun d (_, k) -> d + k) 0 mn > max_degree then raise Too_large;
          add acc (term mn (Q.mul x y)))
        b acc)
    a zero

let terms (p : t) = M.bindings p
let coefficient m (p : t) = Option.value (M.find_opt m p) ~default:Q.zero

(* A term with variables. There must be one. *)
let leading (p : t) = M.max_binding p

let rec power e n = if n = 0 then constant Q.one else mul e (power e (n - 1))

let exponent i m = Option.value (List.assoc_opt i m) ~default:0

(* The polynomial with e in place of variable i. *)
let substitute i e (p : t) =
  M.fold
    (fun m x acc -> add acc (mul (term (List.remove_assoc i m) x) (power e (exponent i m))))
    p zero

(* The q in p = q * (variable i - e) + substitute i e p *)
let quotient i e (p : t) =
  let rec powers n =  (* (x^n - e^n) / (x - e) *)
    if n = 0 then zero else add (mul e (powers (n - 1))) (power (variable i) (n - 1))
  in
  M.fold (fun m x acc -> add acc (mul (term (List.remove_assoc i m) x) (powers (exponent i m)))) p zero

(* The polynomial with 1/e in place of variable i, times e^n, and n, which is
   the degree in that variable. *)
let clear i e (p : t) =
  let n = M.fold (fun m _ n -> max n (exponent i m)) p 0 in
  ( M.fold
      (fun m x acc -> add acc (mul (term (List.remove_assoc i m) x) (power e (n - exponent i m))))
      p zero,
    n )

let variables (p : t) = List.sort_uniq compare (List.concat_map (fun (m, _) -> List.map fst m) (terms p))

(* p with these values for its variables, all at once: a value can have a
   variable with the same number as one that is replaced. *)
let at_once values (p : t) =
  let factor (i, n) = power (Option.value (List.assoc_opt i values) ~default:(variable i)) n in
  List.fold_left (fun sum (m, q) -> add sum (List.fold_left (fun p x -> mul p (factor x)) (constant q) m)) zero (terms p)

let mentions i (p : t) = M.exists (fun m _ -> List.mem_assoc i m) p

(* p = a * variable i + b, without i in a and b. None if p is not like that. *)
let linear_in i (p : t) =
  let a, b = M.partition (fun m _ -> List.mem_assoc i m) p in
  if M.exists (fun m _ -> List.assoc i m <> 1) a then None
  else Some (M.fold (fun m q acc -> add acc (term (List.remove_assoc i m) q)) a zero, b)

(* p as a sum of squares c * l^2 with each c > 0, and a constant k. The result
   has each c and l, which is linear, and k. This completes the square for one
   variable after the other. If p has degree 2 and is never below some number,
   this finds the squares, and k is the least value of p. Otherwise the result
   is None. *)
let squares (p : t) =
  let rec go ls p =
    match to_constant p with
    | Some k -> Some (List.rev ls, k)
    | None ->
      let i = fst (List.hd (fst (leading p))) in
      let c = coefficient [ (i, 2) ] p in
      if Q.sign c <= 0 then None
      else
        let half m x acc =
          match List.assoc_opt i m with
          | Some 1 -> add acc (term (List.remove_assoc i m) (Q.div x (Q.mul (Q.of_int 2) c)))
          | _ -> acc
        in
        let l = M.fold half p (variable i) in
        go ((c, l) :: ls) (sub p (scale c (mul l l)))
  in
  let degree m = List.fold_left (fun d (_, n) -> d + n) 0 m in
  let degrees = M.fold (fun m _ d -> max d (degree m)) p 0 in
  if degrees <> 2 then None else go [] p

(* The variables that every term has, with their exponents, and the polynomial
   without them. *)
let factors (p : t) =
  match M.bindings p with
  | [] -> ([], p)
  | (m, _) :: rest ->
    let least (i, n) =
      let n =
        List.fold_left
          (fun n (m, _) -> min n (Option.value (List.assoc_opt i m) ~default:0)) n rest
      in
      if n > 0 then Some (i, n) else None
    in
    let common = List.filter_map least m in
    let without m =
      List.filter_map
        (fun (i, n) ->
          let n = n - Option.value (List.assoc_opt i common) ~default:0 in
          if n > 0 then Some (i, n) else None)
        m
    in
    ( common,
      M.fold (fun m q acc -> M.add (without m) q acc) p M.empty )

(* Values for the variables 0 to n - 1 for which p is not 0. [pool i] has the
   values to choose from. In one variable, p has no more zeros than its degree,
   so this finds values if the pools are larger than that. *)
let apart p n pool =
  let rec go p i =
    if i = n then if is_zero p then None else Some []
    else
      List.find_map
        (fun q ->
          let p = substitute i (constant q) p in
          if is_zero p then None else Option.map (fun qs -> q :: qs) (go p (i + 1)))
        (pool i)
  in
  match go p 0 with r -> r | exception Too_large -> None

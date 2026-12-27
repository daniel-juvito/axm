(* Checks the reasons that the prover gives for "these conditions on numbers
   cannot all hold". It does not look for reasons, and it uses no code of the
   prover, so a mistake there cannot hide itself: what is wrong does not pass.

   A condition is p = 0, p < 0 or p <= 0 for a polynomial p. From the conditions,
   the facts 0, 1, 2, ..., every step makes one more fact. In the end one of them
   is false for any numbers, as 1 <= 0 is. *)

type relation = Zero | Negative | Not_positive

(* A list of terms: a product of variables, each with its exponent, and its
   coefficient. *)
type poly = ((int * int) list * Q.t) list

type step =
  | Combine of (poly * int) list * Q.t
      (* the sum of multiples of facts, less a number that is not negative *)
  | Square of poly  (* - p * p <= 0 *)
  | Round of int
  | Root of int * poly  (* c * p * p <= 0 for a positive c, so p = 0 *)
  | Both of int * int  (* p <= 0 and - p <= 0, so p = 0 *)
  | Name of int * poly  (* a new variable for p, which is a whole number *)

type proof = { steps : step list; finish : finish }

and finish =
  | False of int
  | Split of poly * proof * proof  (* p is a whole number, so - p <= 0 or p + 1 <= 0 *)

exception Wrong of string

let require ok what = if not ok then raise (Wrong what)

(* ---- polynomials ---- *)

module M = Map.Make (struct
  type t = (int * int) list  (* by variable, and no exponent is 0 *)

  let compare = Stdlib.compare
end)

let rec times a b =
  match a, b with
  | [], m | m, [] -> m
  | (i, n) :: a', (j, k) :: b' ->
    if i = j then (i, n + k) :: times a' b' else if i < j then (i, n) :: times a' b else (j, k) :: times a b'

let add_term m q p =
  let q = Q.add q (Option.value (M.find_opt m p) ~default:Q.zero) in
  if Q.sign q = 0 then M.remove m p else M.add m q p

let add a b = M.fold add_term b a
let mul a b = M.fold (fun m q p -> M.fold (fun n r p -> add_term (times m n) (Q.mul q r) p) b p) a M.empty
let constant q = add_term [] q M.empty
let scale q p = mul (constant q) p
let equal a b = M.is_empty (add a (scale Q.minus_one b))

let read terms =
  let factor (i, n) = require (n > 0) "an exponent that is not positive"; [ (i, n) ] in
  List.fold_left (fun p (m, q) -> add_term (List.fold_left times [] (List.map factor m)) q p) M.empty terms

let to_constant p = if M.for_all (fun m _ -> m = []) p then Some (Option.value (M.find_opt [] p) ~default:Q.zero) else None

module Set = Set.Make (Int)
module Facts = Map.Make (Int)

let variables p = M.fold (fun m _ s -> List.fold_left (fun s (i, _) -> Set.add i s) s m) p Set.empty

(* ---- facts ---- *)

type state = {
  facts : (relation * Q.t M.t) Facts.t;
  count : int;
  used : Set.t;  (* the variables in the facts *)
  whole : Set.t;  (* of these, the ones that are whole numbers *)
}

let fact s i =
  match Facts.find_opt i s.facts with Some f -> f | None -> raise (Wrong "a fact that is not there")

let know s (relation, p) =
  { s with facts = Facts.add s.count (relation, p) s.facts; count = s.count + 1; used = Set.union s.used (variables p) }

let is_whole q = Z.equal (Q.den q) Z.one
let floor q = Q.of_bigint (Z.fdiv (Q.num q) (Q.den q))
let ceil q = Q.neg (floor (Q.neg q))

(* Is p without its constant always a whole number? *)
let whole_sum s p = M.for_all (fun m q -> m = [] || (is_whole q && List.for_all (fun (i, _) -> Set.mem i s.whole) m)) p
let constant_of p = Option.value (M.find_opt [] p) ~default:Q.zero
let whole s p = whole_sum s p && is_whole (constant_of p)

let combine s parts less =
  require (Q.sign less >= 0) "a sum less a negative number";
  let one (relation, sum) (by, i) =
    let by = read by and r, p = fact s i in
    let relation =
      match r, to_constant by with
      | Zero, _ -> relation
      | _, Some q when Q.sign q = 0 -> relation
      | r, Some q ->
        require (Q.sign q > 0) "a negative multiple of an inequality";
        if r = Negative || relation = Negative then Negative else Not_positive
      | _, None -> raise (Wrong "a multiple of an inequality by something unknown")
    in
    (relation, add sum (mul by p))
  in
  let relation, sum = List.fold_left one (Zero, M.empty) parts in
  ((if relation = Zero && Q.sign less > 0 then Not_positive else relation), add sum (constant (Q.neg less)))

let step s = function
  | Combine (parts, less) -> know s (combine s parts less)
  | Square p ->
    let p = read p in
    know s (Not_positive, scale Q.minus_one (mul p p))
  | Round i ->
    let r, p = fact s i in
    require (whole_sum s p) "rounding something that may be a fraction";
    let c = constant_of p in
    let with_ c' = add p (constant (Q.sub c' c)) in
    know s (Not_positive, with_ (if r = Negative then Q.add (floor c) Q.one else ceil c))
  | Root (i, l) ->
    let r, p = fact s i and l = read l in
    require (r <> Negative) "a root of an inequality that excludes 0";
    let square = mul l l in
    require (not (M.is_empty square)) "a root of 0";
    let m, q = M.min_binding square in
    let c = Q.div (Option.value (M.find_opt m p) ~default:Q.zero) q in
    require (Q.sign c > 0 && equal p (scale c square)) "a root of something that is no square";
    know s (Zero, l)
  | Both (i, j) ->
    let r, p = fact s i and r', q = fact s j in
    require (r = Not_positive && r' = Not_positive && M.is_empty (add p q)) "two bounds that do not meet";
    know s (Zero, p)
  | Name (i, p) ->
    let p = read p in
    require (not (Set.mem i s.used)) "a name that is taken";
    (* So p does not mention variable i, which is not known to be whole. *)
    require (whole s p) "a name for something that may be a fraction";
    let s = know s (Zero, add (read [ ([ (i, 1) ], Q.one) ]) (scale Q.minus_one p)) in
    { s with whole = Set.add i s.whole }

(* Can no numbers make this true? *)
let is_false s (relation, p) =
  match relation, to_constant p with
  | Zero, None -> whole_sum s p && not (is_whole (constant_of p))
  | _, None -> false
  | Zero, Some q -> Q.sign q <> 0
  | Negative, Some q -> Q.sign q >= 0
  | Not_positive, Some q -> Q.sign q > 0

let rec refutes s { steps; finish } =
  let s = List.fold_left step s steps in
  match finish with
  | False i -> require (is_false s (fact s i)) "the last fact can be true"
  | Split (p, low, high) ->
    let p = read p in
    require (whole s p) "cases of something that may be a fraction";
    refutes (know s (Not_positive, scale Q.minus_one p)) low;
    refutes (know s (Not_positive, add p (constant Q.one))) high

(* Does this show that the conditions cannot hold together? [whole i] says
   whether variable i is a whole number. *)
let check ~whole conditions proof =
  match
    let start = { facts = Facts.empty; count = 0; used = Set.empty; whole = Set.empty } in
    let s = List.fold_left (fun s (r, p) -> know s (r, read p)) start conditions in
    refutes { s with whole = Set.filter whole s.used } proof
  with
  | () -> Ok ()
  | exception Wrong why -> Error why

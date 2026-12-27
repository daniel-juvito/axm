(* Why something about numbers is so, as the prover found it. This is what the
   prover hands to [Kernel], which checks it. *)

type t = { id : int; how : how }

and how =
  | Given of int  (* condition number i *)
  | Assumed  (* one of two cases, see [Cases] *)
  | Sum of (Poly.t * t) list Lazy.t * Q.t
  | Square of Poly.t
  | Round of t
  | Root of t * Poly.t
  | Both of t * t
  | Name of int * Poly.t

(* Why there are no such numbers. *)
type impossible =
  | False of t
  | Cases of Poly.t * case * case  (* - p <= 0, or p + 1 <= 0 *)

and case = t * impossible

let count = ref 0
let make how = incr count; { id = !count; how }

let sum ?(less = Q.zero) parts = make (Sum (parts, less))
let scaled q r = if Q.equal q Q.one then r else sum (lazy [ (Poly.constant q, r) ])

(* ---- for the kernel ---- *)

module Ids = Map.Make (Int)

type state = {
  place : int Ids.t;  (* of each reason among the facts *)
  facts : int;
  steps : Kernel.step list;  (* the last one first *)
}

(* [names] has the reason for every new variable. It comes before the first use
   of that variable. *)
let to_kernel ~names ~conditions impossible : Kernel.proof =
  let rec named p s =
    List.fold_left
      (fun s i -> match List.assoc_opt i names with Some r -> fst (place r s) | None -> s)
      s (Poly.variables p)
  and place r s =
    match r.how, Ids.find_opt r.id s.place with
    | Given i, _ | _, Some i -> (s, i)
    | how, None ->
      let s, step =
        match how with
        | Given _ | Assumed -> invalid_arg "Reason.to_kernel"
        | Sum (parts, less) ->
          let part (s, parts) (p, r) =
            let s, i = place r (named p s) in
            (s, (Poly.terms p, i) :: parts)
          in
          let s, parts = List.fold_left part (s, []) (Lazy.force parts) in
          (s, Kernel.Combine (List.rev parts, less))
        | Square p -> (named p s, Square (Poly.terms p))
        | Round r -> let s, i = place r s in (s, Round i)
        | Root (r, p) -> let s, i = place r s in (s, Root (i, Poly.terms p))
        | Both (a, b) ->
          let s, i = place a s in
          let s, j = place b s in
          (s, Both (i, j))
        | Name (i, p) -> (named p s, Name (i, Poly.terms p))
      in
      ({ place = Ids.add r.id s.facts s.place; facts = s.facts + 1; steps = step :: s.steps }, s.facts)
  in
  let rec proof s impossible : Kernel.proof =
    let s, finish =
      match impossible with
      | False r -> let s, i = place r s in (s, Kernel.False i)
      | Cases (p, low, high) ->
        let s = named p s in
        let case (r, impossible) =
          proof { place = Ids.add r.id s.facts s.place; facts = s.facts + 1; steps = [] } impossible
        in
        (s, Split (Poly.terms p, case low, case high))
    in
    { steps = List.rev s.steps; finish }
  in
  proof { place = Ids.empty; facts = conditions; steps = [] } impossible

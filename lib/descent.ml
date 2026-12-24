(* Does recursion end? By size-change termination: every endless chain of
   calls would have to make some measure smaller endlessly often, which no
   measure allows.

   A measure is a kind and the position of a parameter. An arc from a measure
   of the caller to one of the callee says that it does not grow. A strict arc
   says that it gets smaller by at least some fixed amount, and that it was
   above some fixed bound before the call. *)

type kind =
  | Down  (* the number itself *)
  | Up  (* the number, negated: it counts up to a limit *)
  | Length  (* of a finite list *)

type measure = kind * int
type arc = { from : measure; into : measure; strict : bool }

(* Functions are numbered by the caller of this file. *)
type call = { caller : int; callee : int; arcs : arc list }

let max_calls = 300

(* The arcs in a fixed order, at most one between two measures. *)
let normal arcs =
  let weaker a = List.exists (fun b -> b.from = a.from && b.into = a.into && b.strict) arcs in
  List.sort_uniq compare (List.filter (fun a -> a.strict || not (weaker a)) arcs)

let compose f g =
  let through a =
    List.filter_map
      (fun b ->
        if a.into = b.from then
          Some { from = a.from; into = b.into; strict = a.strict || b.strict }
        else None)
      g.arcs
  in
  { caller = f.caller; callee = g.callee; arcs = normal (List.concat_map through f.arcs) }

(* All functions that f calls, directly or not. *)
let reachable calls f =
  let rec go seen f =
    List.fold_left
      (fun seen c -> if c.caller = f && not (List.mem c.callee seen) then go (c.callee :: seen) c.callee else seen)
      seen calls
  in
  go [] f

(* Is every chain of these calls that comes back to f again and again finite?
   `false` if that is not proven. *)
let ends calls f =
  let calls = List.sort_uniq compare (List.map (fun c -> { c with arcs = normal c.arcs }) calls) in
  let after = reachable calls f in
  let cyclic = List.filter (fun g -> List.mem f (reachable calls g)) after in
  let inside c = List.mem c.caller cyclic && List.mem c.callee cyclic in
  let calls = List.filter inside calls in
  let exception Too_many in
  (* Add what two calls after each other do, until nothing is new. *)
  let rec close all = function
    | [] -> all
    | c :: rest ->
      if List.length all + List.length rest > max_calls then raise Too_many;
      let next = List.filter_map (fun d -> if c.callee = d.caller then Some (compose c d) else None) calls in
      let fresh = List.filter (fun d -> not (List.mem d all || List.mem d rest)) (List.sort_uniq compare next) in
      close (List.rev_append fresh all) (List.rev_append fresh rest)
  in
  match close calls calls with
  | exception Too_many -> false
  | all ->
    List.for_all
      (fun c ->
        c.caller <> f || c.callee <> f
        || compose c c <> c
        || List.exists (fun a -> a.strict && a.from = a.into) c.arcs)
      all

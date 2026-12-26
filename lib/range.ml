(* What is known about a number: its exact value, or bounds, whether it is
   whole, whether it is the code of a character, and a few values it cannot be. Every operation covers all results
   that are possible for the numbers its arguments stand for. *)

type bound = (Q.t * bool) option  (* true: the bound itself is excluded *)
type range = { lo : bound; hi : bound; whole : bool; code : bool; except : Q.t list }
type t = Is of Q.t | In of range

let full = { lo = None; hi = None; whole = false; code = false; except = [] }
let any = In full
let is_whole q = Z.equal (Q.den q) Z.one
let whole = function Is q -> is_whole q | In r -> r.whole
let floor q = Q.of_bigint (Z.fdiv (Q.num q) (Q.den q))
let ceil q = Q.of_bigint (Z.cdiv (Q.num q) (Q.den q))
let max_except = 4

(* The codes of all characters: the surrogates in between are not. *)
let parts = [ (Q.zero, Q.of_int 0xd7ff); (Q.of_int 0xe000, Q.of_int 0x10ffff) ]
let is_code q = is_whole q && List.exists (fun (l, h) -> Q.leq l q && Q.leq q h) parts

let above lo q =
  match lo with None -> true | Some (l, strict) -> if strict then Q.gt q l else Q.geq q l

let below hi q =
  match hi with None -> true | Some (h, strict) -> if strict then Q.lt q h else Q.leq q h

let mem q = function
  | Is x -> Q.equal x q
  | In r ->
    above r.lo q && below r.hi q
    && ((not r.whole) || is_whole q)
    && ((not r.code) || is_code q)
    && not (List.exists (Q.equal q) r.except)

(* The simplest form; None if no number fits. Whole numbers between two codes
   without surrogates in between are codes. *)
let rec make r =
  let in_part (l, h) =
    match r.lo, r.hi with Some (a, _), Some (b, _) -> Q.leq l a && Q.leq b h | _ -> false
  in
  let r = if r.code then { r with whole = true } else r in
  let r = if r.whole && List.exists in_part parts then { r with code = true } else r in
  let is x = function Some (y, false) -> Q.equal x y | _ -> false in
  let out x = List.exists (Q.equal x) r.except in
  match r.lo, r.hi with
  | Some (l, strict), _ when r.whole && (strict || not (is_whole l)) ->
    let l = if strict then Q.add (floor l) Q.one else ceil l in
    make { r with lo = Some (l, false) }
  | _, Some (h, strict) when r.whole && (strict || not (is_whole h)) ->
    let h = if strict then Q.sub (ceil h) Q.one else floor h in
    make { r with hi = Some (h, false) }
  | Some (l, false), _ when out l -> make { r with lo = Some (l, true) }
  | _, Some (h, false) when out h -> make { r with hi = Some (h, true) }
  | Some (l, s), Some (h, t) when Q.gt l h || (Q.equal l h && (s || t)) -> None
  | Some (l, _), hi when is l hi -> if mem l (In { r with except = [] }) then Some (Is l) else None
  | _ ->
    let inside q = mem q (In { r with except = [] }) in
    let except = List.sort_uniq Q.compare (List.filter inside r.except) in
    (* Zero matters most. *)
    let zero, others = List.partition (fun q -> Q.sign q = 0) except in
    Some (In { r with except = zero @ List.filteri (fun i _ -> i < max_except) others })

let make_exn r = Option.value (make r) ~default:any

let range = function
  | Is q -> { lo = Some (q, false); hi = Some (q, false); whole = is_whole q; code = is_code q; except = [] }
  | In r -> r

let between ?(whole = false) lo hi = make_exn { full with lo; hi; whole }
let at_least n = between ~whole:true (Some (Q.of_int n, false)) None

let scalar_values = List.map (fun (l, h) -> between ~whole:true (Some (l, false)) (Some (h, false))) parts
let codes = In { full with lo = Some (Q.zero, false); hi = Some (Q.of_int 0x10ffff, false); whole = true; code = true }
let code = function Is q -> is_code q | In r -> r.code

let equal a b =
  let bound = Option.equal (fun (x, s) (y, t) -> Q.equal x y && s = t) in
  match a, b with
  | Is x, Is y -> Q.equal x y
  | In x, In y ->
    bound x.lo y.lo && bound x.hi y.hi && x.whole = y.whole && x.code = y.code
    && List.equal Q.equal x.except y.except
  | _ -> false

(* Both are true of the number. None if they contradict each other. *)
let meet a b =
  let pick better x y =
    match x, y with
    | None, z | z, None -> z
    | Some (p, s), Some (q, t) ->
      if Q.equal p q then Some (p, s || t) else if better p q then x else y
  in
  let x = range a and y = range b in
  make
    { lo = pick Q.gt x.lo y.lo; hi = pick Q.lt x.hi y.hi; whole = x.whole || y.whole; code = x.code || y.code;
      except = x.except @ y.except }

(* The number is one or the other. *)
let join a b =
  let pick better x y =
    match x, y with
    | None, _ | _, None -> None
    | Some (p, s), Some (q, t) ->
      if Q.equal p q then Some (p, s && t) else if better p q then x else y
  in
  let x = range a and y = range b in
  let edge = function Some (q, true) -> [ q ] | _ -> [] in
  let out =
    (Q.zero :: x.except) @ y.except @ edge x.lo @ edge x.hi @ edge y.lo @ edge y.hi
    |> List.filter (fun q -> not (mem q a || mem q b))
  in
  make_exn
    { lo = pick Q.lt x.lo y.lo; hi = pick Q.gt x.hi y.hi; whole = x.whole && y.whole;
      code = x.code && y.code; except = out }

(* Everything in b is in a. *)
let covers a b = equal (join a b) a

(* Keep only what recursion does not change forever: the sign, whether it is
   whole, and whether it can be zero. *)
let widen v =
  let r = range v in
  let zero = Q.zero in
  let lo =
    if not (above r.lo zero) then Some (zero, true)
    else match r.lo with Some (l, false) when Q.sign l = 0 -> Some (zero, false) | _ -> None
  and hi =
    if not (below r.hi zero) then Some (zero, true)
    else match r.hi with Some (h, false) when Q.sign h = 0 -> Some (zero, false) | _ -> None
  in
  let except = if mem zero v then [] else [ zero ] in
  match make { full with lo; hi; whole = r.whole; except } with
  | Some (In _ as w) -> w
  | _ -> at_least 0  (* v is 0: most loops count up from there *)

(* ---- arithmetic ---- *)

let neg = function
  | Is q -> Is (Q.neg q)
  | In r ->
    let flip = Option.map (fun (q, s) -> (Q.neg q, s)) in
    make_exn { r with lo = flip r.hi; hi = flip r.lo; code = false; except = List.map Q.neg r.except }

let add a b =
  match a, b with
  | Is x, Is y -> Is (Q.add x y)
  | _ ->
    let x = range a and y = range b in
    let sum p q =
      match p, q with Some (p, s), Some (q, t) -> Some (Q.add p q, s || t) | _ -> None
    in
    let except =
      match a, b with
      | Is c, In r | In r, Is c -> List.map (Q.add c) r.except
      | _ -> []
    in
    make_exn { full with lo = sum x.lo y.lo; hi = sum x.hi y.hi; whole = x.whole && y.whole; except }

let sub a b = add a (neg b)

let mul a b =
  match a, b with
  | Is x, Is y -> Is (Q.mul x y)
  | (Is c, _ | _, Is c) when Q.sign c = 0 -> Is c
  | _ ->
    let x = range a and y = range b in
    (* Bounds as numbers with infinity; the flag says "not reached". *)
    let ends r =
      [ (match r.lo with None -> (Q.minus_inf, true) | Some b -> b);
        (match r.hi with None -> (Q.inf, true) | Some b -> b) ]
    in
    let times (p, s) (q, t) =
      if Q.sign p = 0 || Q.sign q = 0 then
        (Q.zero, not ((Q.sign p = 0 && not s) || (Q.sign q = 0 && not t)))
      else (Q.mul p q, s || t)
    in
    let all = List.concat_map (fun p -> List.map (times p) (ends y)) (ends x) in
    let best better =
      List.fold_left
        (fun (p, s) (q, t) ->
          if Q.equal p q then (p, s && t) else if better q p then (q, t) else (p, s))
        (List.hd all) (List.tl all)
    in
    let bound (q, s) = if Q.is_real q then Some (q, s) else None in
    let except =
      match a, b with
      | Is c, In r | In r, Is c -> List.map (Q.mul c) r.except
      | _ -> if mem Q.zero a || mem Q.zero b then [] else [ Q.zero ]
    in
    make_exn
      { full with lo = bound (best Q.lt); hi = bound (best Q.gt); whole = x.whole && y.whole; except }

(* a / b, where b is not zero. *)
let div a b =
  match b with
  | Is c -> mul a (Is (Q.inv c))
  | In r ->
    let inv = function
      | Some (q, s) when Q.sign q <> 0 -> Some (Q.inv q, s)
      | _ -> None
    in
    let positive = (match r.lo with Some (l, _) -> Q.sign l >= 0 | None -> false)
    and negative = match r.hi with Some (h, _) -> Q.sign h <= 0 | None -> false in
    let zero = Some (Q.zero, true) in
    let inverse =
      if positive then between (if r.hi = None then zero else inv r.hi) (inv r.lo)
      else if negative then between (inv r.hi) (if r.lo = None then zero else inv r.lo)
      else In { full with except = [ Q.zero ] }
    in
    mul a inverse

let abs a =
  match a with
  | Is q -> Is (Q.abs q)
  | In r ->
    if (match r.lo with Some (l, _) -> Q.sign l >= 0 | None -> false) then a
    else if (match r.hi with Some (h, _) -> Q.sign h <= 0 | None -> false) then neg a
    else
      let hi =
        match r.lo, r.hi with
        | Some (l, s), Some (h, t) ->
          let l = Q.neg l in
          if Q.equal l h then Some (h, s && t) else if Q.gt l h then Some (l, s) else Some (h, t)
        | _ -> None
      in
      make_exn
        { full with lo = Some (Q.zero, false); hi; whole = r.whole;
          except = (if mem Q.zero a then [] else [ Q.zero ]) }

(* 0 <= mod(a, b) < |b| *)
let modulo a b =
  let hi = match (range (abs b)).hi with Some (h, _) -> Some (h, true) | None -> None in
  between ~whole:(whole a && whole b) (Some (Q.zero, false)) hi

(* The whole quotient that goes with [modulo]. *)
let quotient a b =
  let sign v =
    if (match (range v).lo with Some (l, _) -> Q.sign l >= 0 | None -> false) then 1
    else if (match (range v).hi with Some (h, _) -> Q.sign h <= 0 | None -> false) then -1
    else 0
  in
  let zero = Some (Q.zero, false) in
  match sign a * sign b with
  | 1 -> between ~whole:true zero None
  | -1 -> between ~whole:true None zero
  | _ -> between ~whole:true None None

(* ---- questions ---- *)

(* Some b when it is certain. *)
let same a b =
  match a, b with
  | Is x, Is y -> Some (Q.equal x y)
  | _ -> if meet a b = None then Some false else None

let less a b =
  let x = range a and y = range b in
  match x, y with
  | { hi = Some (h, s); _ }, { lo = Some (l, t); _ } when Q.lt h l || (Q.equal h l && (s || t)) ->
    Some true
  | { lo = Some (l, _); _ }, { hi = Some (h, _); _ } when Q.geq l h -> Some false
  | _ -> None

(* The numbers, when there are only a few. *)
let few = function
  | Is q -> Some [ q ]
  | In { lo = Some (l, _); hi = Some (h, _); whole = true; _ } as v when Q.leq (Q.sub h l) (Q.of_int 8) ->
    let rec go q = if Q.gt q h then [] else q :: go (Q.add q Q.one) in
    Some (List.filter (fun q -> mem q v) (go l))
  | _ -> None

(* v cut at some points: the pieces in order, without the empty ones. *)
let cut points v =
  let points = List.sort_uniq Q.compare points in
  let part lo hi = meet v (In { full with lo; hi }) in
  let rec go lo = function
    | [] -> [ part lo None ]
    | q :: qs -> part lo (Some (q, true)) :: part (Some (q, false)) (Some (q, false)) :: go (Some (q, true)) qs
  in
  match v with Is _ -> [ v ] | In _ -> List.filter_map Fun.id (go None points)

(* Put pieces back together after some were dropped. What was cut out must
   stay out, so there may be more than one result. *)
let glue pieces kept =
  let is_kept p = List.exists (equal p) kept in
  let rec go acc = function
    | [] -> Option.to_list acc
    | p :: ps when is_kept p -> go (Some (match acc with None -> p | Some a -> join a p)) ps
    | Is _ :: ps when acc <> None -> (
      match ps with
      | p :: _ when is_kept p -> (
        match acc, p with
        | Some (In _), In _ -> go acc ps
        | _ -> Option.to_list acc @ go None ps)
      | _ -> Option.to_list acc @ go None ps)
    | _ :: ps -> Option.to_list acc @ go None ps
  in
  go None pieces

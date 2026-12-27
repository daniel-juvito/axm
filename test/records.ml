(* Gives the kernel the reason for every "these conditions on numbers cannot
   hold" that the prover says while the tests run. And gives it reasons that
   must be wrong, because there are numbers for which the conditions hold. *)

open Axm

let checked = ref 0 and steps = ref 0 and largest = ref 0
let spoiled = ref 0
let too_large = ref 0  (* reasons that Poly has no room for *)
let time = ref 0.
let wrong = ref []
let random = Random.State.make [| 91 |]
let below n = Random.State.int random n

let rec size (p : Kernel.proof) =
  List.length p.steps + match p.finish with False _ -> 1 | Split (_, a, b) -> 1 + size a + size b

let show conditions =
  let term (m, q) =
    String.concat " * " (Q.to_string q :: List.map (fun (i, n) -> Printf.sprintf "x%d^%d" i n) m)
  in
  let one (r, p) =
    String.concat " + " (List.map term p)
    ^ match r with Kernel.Zero -> " = 0" | Negative -> " < 0" | Not_positive -> " <= 0"
  in
  String.concat "; " (List.map one conditions)

(* ---- wrong reasons ---- *)

(* These conditions with other constants, so that they hold for some numbers *)
let possible ~whole conditions =
  let values = Hashtbl.create 8 in
  let value i =
    match Hashtbl.find_opt values i with
    | Some q -> q
    | None ->
      let q = Q.of_ints (below 9 - 4) (if whole i then 1 else 1 + below 3) in
      Hashtbl.add values i q;
      q
  in
  let rec power q n = if n = 0 then Q.one else Q.mul q (power q (n - 1)) in
  let term (m, q) = List.fold_left (fun q (i, n) -> Q.mul q (power (value i) n)) q m in
  let change (r, p) =
    let v = List.fold_left (fun sum t -> Q.add sum (term t)) Q.zero p in
    match r with
    | Kernel.Zero -> (r, ([], Q.neg v) :: p)
    | Negative -> (r, if Q.sign v < 0 then p else ([], Q.sub Q.minus_one v) :: p)
    | Not_positive -> (r, if Q.sign v <= 0 then p else ([], Q.neg v) :: p)
  in
  List.map change conditions

(* One number somewhere in this reason changed *)
let rec spoil (p : Kernel.proof) : Kernel.proof =
  let near i = max 0 (i + if below 2 = 0 then 1 else -1) in
  let number q =
    match below 4 with
    | 0 -> Q.add q Q.one
    | 1 -> Q.sub q Q.one
    | 2 -> Q.neg q
    | _ -> Q.div q (Q.of_int 2)
  in
  let one f l = let n = below (max 1 (List.length l)) in List.mapi (fun i x -> if i = n then f x else x) l in
  let poly p = if p = [] || below 3 = 0 then ([], number Q.zero) :: p else one (fun (m, q) -> (m, number q)) p in
  let step : Kernel.step -> Kernel.step = function
    | Combine (parts, less) when below 4 = 0 -> Combine (parts, number less)
    | Combine (parts, less) ->
      Combine (one (fun (p, i) -> if below 2 = 0 then (poly p, i) else (p, near i)) parts, less)
    | Square p -> Square (poly p)
    | Round i -> Round (near i)
    | Root (i, p) -> if below 2 = 0 then Root (near i, p) else Root (i, poly p)
    | Both (i, j) -> if below 2 = 0 then Both (near i, j) else Both (i, near j)
    | Name (i, p) -> if below 3 = 0 then Name (near i, p) else Name (i, poly p)
  in
  match p.finish with
  | _ when p.steps <> [] && below 3 > 0 -> { p with steps = one step p.steps }
  | False i -> { p with finish = False (near i) }
  | Split (q, a, b) ->
    { p with
      finish =
        (match below 3 with
         | 0 -> Split (poly q, a, b)
         | 1 -> Split (q, spoil a, b)
         | _ -> Split (q, a, spoil b)) }

let try_wrong ~whole conditions proof =
  let conditions = possible ~whole conditions in
  let try_ proof =
    incr spoiled;
    if Kernel.check ~whole conditions proof = Ok () then
      wrong := ("the kernel accepts a wrong reason for: " ^ show conditions) :: !wrong
  in
  try_ proof;
  for _ = 1 to 3 do try_ (spoil proof) done

(* ---- the prover's reasons ---- *)

let refuted ~whole conditions proof =
  let conditions = List.map (fun (r, p) -> (r, Poly.terms p)) conditions in
  let start = Sys.time () in
  match Lazy.force proof with
  | exception Poly.Too_large -> incr too_large
  | proof ->
    let answer = Kernel.check ~whole conditions proof in
    time := !time +. (Sys.time () -. start);
    incr checked;
    let n = size proof in
    steps := !steps + n;
    largest := max !largest n;
    (match answer with
     | Ok () -> ()
     | Error why -> wrong := Printf.sprintf "%s, in the reason why not: %s" why (show conditions) :: !wrong);
    if !checked mod 20 = 0 then try_wrong ~whole conditions proof

let start () = Linear.refuted := refuted

let report suite =
  if !checked > 0 then
    Printf.printf "%s: %d reasons checked by the kernel in %.1f s, %d steps, at most %d; %d too large; %d wrong ones rejected\n"
      suite !checked !time !steps !largest !too_large (!spoiled - List.length (List.filter (String.starts_with ~prefix:"the kernel") !wrong))

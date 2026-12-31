(* TRUSTED. The kernel: it checks a proof by evaluating its claim on unknowns.

   The variables of a proof are unknowns. A number is a linear form over
   unknowns, floor(...) of a form, and calls whose value stays unknown. When a
   question about them is not decided by what is known (the facts of this
   case), the kernel splits the case in two, adds the answer to the facts of
   each, and evaluates again from the start. A proof is accepted when every case
   gives true. The rules it uses are those of CORE.md, section "The kernel":

   1. open definitions: the evaluator itself (fn, let, at, defer);
   2. split cases on a Bool that is not decided, with the answer as a fact;
   3. arithmetic of the ordered field of numbers, with floor(k + y) = k + floor(y)
      for a whole number k, and a whole x is c*q + r with 0 <= r < c;
   4. rewrite with equations that are facts;
   5. use a Theorem that is already accepted as a fact;
   6. (induction: not yet);
   7. axioms: only AXIOMS.md; an assumption is marked, never proved.

   A call that is inside a call of the same function, and whose way the facts do
   not decide, is not opened: its value stays an unknown. That stops the
   kernel from opening a recursive definition forever. *)
open Eval

type facts = {
  subst : (string * lin) list;  (* an unknown is this form *)
  ints : string list;  (* unknowns that are whole numbers *)
  bounds : (string * (Q.t option * Q.t option)) list;
  ineqs : (lin * bool) list;  (* l < 0 when true, l <= 0 when false *)
  diseqs : lin list;  (* l <> 0 *)
  kinds : (string * string * bool) list;
  truths : (string * bool) list;
  nvars : int;
  said : string list;  (* the facts in words, newest first *)
}

let empty = { subst = []; ints = []; bounds = []; ineqs = []; diseqs = []; kinds = []; truths = []; nvars = 0; said = [] }
let now = ref empty

let is_int q = Z.equal (Q.den q) Z.one
let int_atom f (k, a, q) = is_int q && (match a with AVar _ -> List.mem k f.ints | AFloor _ -> true | ACall _ -> false)

(* l with what is known put in: the unknowns that are forms, and floor(...). *)
let rec norm f l =
  List.fold_left
    (fun acc (k, a, q) ->
      let v = match List.assoc_opt k f.subst, a with
        | Some l', _ -> l'
        | None, AFloor l0 -> floor_of f (norm f l0)
        | None, _ -> of_atom a in
      lin_add acc (scale q v))
    (const l.c) l.ts

(* floor(w + y) = w + floor(y), for the whole part w. *)
and floor_of f l =
  let whole, rest = List.partition (int_atom f) l.ts in
  let w = { c = Q.zero; ts = whole } in
  if rest = [] then lin_add w (const (Q.of_bigint (Z.fdiv (Q.num l.c) (Q.den l.c))))
  else lin_add w (of_atom (AFloor { c = l.c; ts = rest }))

let bound f a = match a with AVar _ -> List.assoc_opt (atom_key a) f.bounds |> Option.value ~default:(None, None) | AFloor _ | ACall _ -> (None, None)

(* The least and the most that l can be, where it is known. *)
let range f l =
  List.fold_left
    (fun (lo, hi) (_, a, q) ->
      let blo, bhi = bound f a in
      let lo' = if Q.sign q > 0 then blo else bhi and hi' = if Q.sign q > 0 then bhi else blo in
      ( Option.bind lo (fun x -> Option.map (fun y -> Q.add x (Q.mul q y)) lo'),
        Option.bind hi (fun x -> Option.map (fun y -> Q.add x (Q.mul q y)) hi') ))
    (Some l.c, Some l.c) l.ts

let whole f l = is_int l.c && List.for_all (int_atom f) l.ts
let same_lin a b = lin_key a = lin_key b
let neg l = scale Q.minus_one l
let gt0 = function Some x -> Q.sign x > 0 | None -> false
let lt0 = function Some x -> Q.sign x < 0 | None -> false

let decide f c =
  match c with
  | Lt l ->
    let l = norm f l in
    let lo, hi = range f l in
    if l.ts = [] then Some (Q.sign l.c < 0)
    else if lt0 hi || (whole f l && (match hi with Some h -> Q.leq h Q.minus_one | None -> false)) then Some true
    else if (match lo with Some x -> Q.sign x >= 0 | None -> false) then Some false
    else if List.exists (fun (m, s) -> same_lin (norm f m) l && (s || List.exists (fun d -> same_lin (norm f d) l) f.diseqs)) f.ineqs then Some true
    else if List.exists (fun (m, _) -> same_lin (norm f m) (neg l)) f.ineqs then Some false
    else None
  | Eq l ->
    let l = norm f l in
    let lo, hi = range f l in
    if l.ts = [] then Some (Q.sign l.c = 0)
    else if gt0 lo || lt0 hi then Some false
    else if
      whole f { l with c = Q.zero }
      && (let g = List.fold_left (fun g (_, _, q) -> Z.gcd g (Q.num q)) Z.zero l.ts in
          not (is_int l.c && Z.equal (Z.rem (Q.num l.c) g) Z.zero))
    then Some false
    else if List.exists (fun d -> let d = norm f d in same_lin d l || same_lin d (neg l)) f.diseqs then Some false
    else if List.exists (fun (m, s) -> s && (let m = norm f m in same_lin m l || same_lin m (neg l))) f.ineqs then Some false
    else None
  | Kind (k, a) -> (
    let key = atom_key a in
    match a with
    | AFloor _ -> Some (k = "Number")
    | _ when List.mem_assoc key f.subst -> Some (k = "Number")
    | AVar _ when List.mem key f.ints || List.mem_assoc key f.bounds -> Some (k = "Number")
    | _ ->
      if List.exists (fun (x, k', b) -> x = key && k' = k && b) f.kinds then Some true
      else if List.exists (fun (x, k', b) -> x = key && ((k' = k && not b) || (k' <> k && b))) f.kinds then Some false
      else None)
  | Truth a -> List.assoc_opt (atom_key a) f.truths

(* ---- adding a fact; None when it contradicts the others ---- *)

let ok f = match f.bounds |> List.find_opt (fun (_, (lo, hi)) -> match lo, hi with Some a, Some b -> Q.gt a b | _ -> false) with
  | Some _ -> None
  | None -> Some f

let set_bound f x lo hi =
  let olo, ohi = Option.value (List.assoc_opt x f.bounds) ~default:(None, None) in
  let pick better a b = match a, b with Some a, Some b -> Some (if better a b then a else b) | Some a, None | None, Some a -> Some a | None, None -> None in
  let lo = pick Q.gt lo olo and hi = pick Q.lt hi ohi in
  let r q up = if List.mem x f.ints then Some (Q.of_bigint ((if up then Z.cdiv else Z.fdiv) (Q.num q) (Q.den q))) else Some q in
  let lo = Option.bind lo (fun q -> r q true) and hi = Option.bind hi (fun q -> r q false) in
  ok { f with bounds = (x, (lo, hi)) :: List.remove_assoc x f.bounds }

(* l <= 0, or l < 0 when strict *)
let rec add_ineq f l strict =
  let l = norm f l in
  let l, strict = if strict && whole f l then (lin_add l (const Q.one), false) else (l, strict) in
  match l.ts with
  | [] -> if (if strict then Q.sign l.c < 0 else Q.sign l.c <= 0) then Some f else None
  | [ (x, AVar _, q) ] ->
    let v = Q.div (Q.neg l.c) q in
    let f = { f with ineqs = (if strict then [ (l, true) ] else []) @ f.ineqs } in
    if Q.sign q > 0 then set_bound f x None (Some v) else set_bound f x (Some v) None
  | _ -> Some { f with ineqs = (l, strict) :: f.ineqs }

(* an unknown is this form now: its bounds become inequalities *)
and solve f a e =
  let key = atom_key a in
  let f = { f with subst = (key, e) :: f.subst } in
  let f = { f with subst = List.map (fun (k, l) -> (k, norm f l)) f.subst } in
  let lo, hi = Option.value (List.assoc_opt key f.bounds) ~default:(None, None) in
  let f = { f with bounds = List.remove_assoc key f.bounds } in
  let f = match lo with Some q -> add_ineq f (lin_sub (const q) e) false | None -> Some f in
  Option.bind f (fun f -> match hi with Some q -> add_ineq f (lin_sub e (const q)) false | None -> Some f)

let rank f (k, a, q) =
  match a with
  | ACall _ -> 4
  | AFloor _ -> 3
  | AVar _ when not (List.mem k f.ints) -> 2
  | AVar _ -> if Q.equal (Q.abs q) Q.one then 1 else 0

(* For messages: 3q1 + 2, floor(...), and f(x) for a call that stays unknown. *)
let rec show_lin l =
  let name x = if String.length x > 1 && x.[0] = '%' then String.sub x 1 (String.length x - 1) else x in
  let atom = function AVar x -> name x | AFloor l -> "floor(" ^ show_lin l ^ ")" | ACall (_, v, _) -> "f(" ^ show_arg v ^ ")" in
  let term (_, a, q) = (if Q.equal q Q.one then "" else if Q.equal q Q.minus_one then "-" else Q.to_string q) ^ atom a in
  match List.map term l.ts @ (if Q.sign l.c = 0 && l.ts <> [] then [] else [ Q.to_string l.c ]) with
  | [] -> "0"
  | ts -> String.concat " + " ts

and show_arg v = match force v with Sym (Lin l) -> show_lin l | Sym (Neu (AVar x)) -> x | v -> key v

let show_cond c b =
  match c, b with
  | Lt l, true -> show_lin l ^ " < 0" | Lt l, false -> show_lin l ^ " >= 0"
  | Eq l, true -> show_lin l ^ " = 0" | Eq l, false -> show_lin l ^ " ≠ 0"
  | Kind (k, a), b -> (if b then "" else "not ") ^ k ^ "(" ^ show_lin (of_atom a) ^ ")"
  | Truth a, b -> show_lin (of_atom a) ^ " is " ^ string_of_bool b

let assume f c b =
  let f = { f with said = show_cond c b :: f.said } in
  match c, b with
  | Lt l, true -> add_ineq f l true
  | Lt l, false -> add_ineq f (neg l) false
  | Eq l, true -> (
    let l = norm f l in
    match l.ts with
    | [] -> if Q.sign l.c = 0 then Some f else None
    (* floor(x) = x: x is a whole number *)
    | [ (_, AFloor { c; ts = [ (x, AVar _, q1) ] }, q); (x', AVar _, q') ] | [ (x', AVar _, q'); (_, AFloor { c; ts = [ (x, AVar _, q1) ] }, q) ]
      when x = x' && Q.sign c = 0 && Q.equal q1 Q.one && Q.equal (Q.add q q') Q.zero && Q.sign l.c = 0 ->
      ok { f with ints = x :: f.ints }
    | ts ->
      let best = List.fold_left (fun b t -> if rank f t > rank f b then t else b) (List.hd ts) ts in
      let _, a, q = best in
      solve f a (scale (Q.neg (Q.inv q)) (lin_sub l (scale q (of_atom a)))))
  | Eq l, false -> (
    let l = norm f l in
    let f = { f with diseqs = l :: f.diseqs } in
    match l.ts with
    | [] -> if Q.sign l.c <> 0 then Some f else None
    | [ (x, AVar _, q) ] when List.mem x f.ints -> (
      let v = Q.div (Q.neg l.c) q in
      match List.assoc_opt x f.bounds with
      | Some (Some lo, hi) when Q.equal lo v -> set_bound f x (Some (Q.add lo Q.one)) hi
      | Some (lo, Some hi) when Q.equal hi v -> set_bound f x lo (Some (Q.sub hi Q.one))
      | _ -> Some f)
    | _ -> Some f)
  | Kind (k, a), b ->
    let key = atom_key a in
    if List.exists (fun (x, k', b') -> x = key && ((k' = k && b' <> b) || (k' <> k && b && b'))) f.kinds then None
    else Some { f with kinds = (key, k, b) :: f.kinds }
  | Truth a, b -> Some { f with truths = (atom_key a, b) :: f.truths }

(* floor(l) by the remainder: when l is (k1 x1 + ... + kn xn) / c + d with whole
   unknowns and some ki = +-1, the cases are k1 x1 + ... = c q + r, r < c. *)
let floor_split f l =
  let ts = List.filter (fun t -> not (int_atom f t)) l.ts in
  if ts = [] || not (List.for_all (fun (k, a, _) -> match a with AVar _ -> List.mem k f.ints | _ -> false) ts) then None
  else
    let c = List.fold_left (fun c (_, _, q) -> Z.lcm c (Q.den q)) Z.one ts in
    let ks = List.map (fun (k, a, q) -> (k, a, Q.mul q (Q.of_bigint c))) ts in
    match List.find_opt (fun (_, _, k) -> Q.equal (Q.abs k) Q.one) ks with
    | None -> None
    | Some ((_, xa, kj) as j) ->
      let others = List.filter (fun t -> t != j) ks in
      let cases =
        List.init (Z.to_int c) (fun r ->
            let qn = Printf.sprintf "%%q%d" (f.nvars + 1) in
            let f = { f with nvars = f.nvars + 1; ints = qn :: f.ints } in
            let rest = List.fold_left (fun acc (_, a, k) -> lin_add acc (scale k (of_atom a))) (const Q.zero) others in
            let e = scale kj (lin_sub (lin_add (scale (Q.of_bigint c) (of_atom (AVar qn))) (const (Q.of_int r))) rest) in
            let f = { f with said = Printf.sprintf "%s = %s" (show_lin (of_atom xa)) (show_lin e) :: f.said } in
            solve f xa e)
      in
      Some cases

let install () =
  hooks.active <- true;
  hooks.decide <- (fun c -> decide !now c);
  hooks.norm <- (fun l -> norm !now l);
  hooks.floor <- (fun l ->
    let l = norm !now l in
    let r = floor_of !now l in
    match List.find_opt (fun (_, a, _) -> match a with AFloor _ -> true | _ -> false) r.ts with
    | Some (_, AFloor inner, _) when floor_split !now inner <> None -> raise (Split inner)
    | _ -> number r);
  hooks.resolve <- (fun a ->
    match List.assoc_opt (atom_key a) !now.subst with
    | Some l -> number l
    | None -> Sym (Neu a))

let uninstall () = hooks.active <- false; now := empty; stack := []

(* ---- proving ---- *)

let max_cases = 20000
let cases = ref 0

(* Every case of [goal] gives true. Error has the case that did not. *)
let rec all_cases f depth goal =
  incr cases;
  if !cases > max_cases || depth > 60 then Error ("too many cases", f)
  else begin
    now := f;
    fuel := 1_000_000;
    stack := [];
    let branch fs = List.fold_left (fun r f' -> match r, f' with Error _, _ -> r | Ok (), None -> r | Ok (), Some f' -> all_cases f' (depth + 1) goal) (Ok ()) fs in
    match force (goal ()) with
    | Bool true -> Ok ()
    | v -> Error ("it is " ^ key v, f)
    | exception Excluded -> Ok ()
    | exception Undecided c -> branch [ assume f c true; assume f c false ]
    | exception Split l -> (match floor_split f l with Some fs -> branch fs | None -> Error ("cannot split floor", f))
    | exception Stuck m -> Error ("cannot decide " ^ m, f)
    | exception Fail m -> Error (m, f)
    | exception Stack_overflow -> Error ("the evaluation does not stop", f)
  end

let run goal =
  install ();
  cases := 0;
  Fun.protect ~finally:uninstall (fun () ->
      match all_cases empty 0 goal with
      | Ok () -> Ok ()
      | Error (m, f) -> Error (m ^ (if f.said = [] then "" else ", in the case " ^ String.concat ", " (List.rev f.said))))

let rec strip t = match t with Loc (_, t) -> strip t | t -> t

(* The goal of a proof: if the conditions and the steps hold, so does the claim.
   [theorem] says which steps are Theorems that are accepted, and they are
   facts. Other steps are proved first, under the same conditions. *)
let prove (p : proof) env ~theorem =
  let vars = bind_names p.vars in
  let env () = List.fold_left (fun e x -> Env.add x (hooks.resolve (AVar x)) e) env vars in
  let under hyps c = List.fold_right (fun h b -> If (h, b, Lit (Bool true))) hyps c in
  let used = List.filter (fun s -> match strip s with App (Var f, _) -> theorem f && not (List.mem f vars) | _ -> false) p.steps in
  let others = List.filter (fun s -> not (List.memq s used)) p.steps in
  let rec go done_ = function
    | [] -> run (fun () -> eval (env ()) (under (p.hyps @ used @ others) p.claim))
    | s :: rest -> (match run (fun () -> eval (env ()) (under (p.hyps @ used @ done_) s)) with
      | Ok () -> go (done_ @ [ s ]) rest
      | Error m -> Error ("a step is not proved: " ^ m))
  in
  go [] others

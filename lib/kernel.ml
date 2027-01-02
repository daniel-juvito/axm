(* TRUSTED. The kernel: it checks a proof by evaluating its claim on unknowns.

   The variables of a proof are unknowns. A number is a sum of products of
   unknowns, floor(...) of such a sum, and calls whose value stays unknown, each
   times a fraction: a linear form, where a product counts as one unknown. When a
   question about them is not decided by what is known (the facts of this
   case), the kernel splits the case in two, adds the answer to the facts of
   each, and evaluates again from the start. A proof is accepted when every case
   gives true. The rules it uses are those of CORE.md, section "The kernel":

   1. open definitions: the evaluator itself (fn, let, at, defer);
   2. split cases on a Bool that is not decided, with the answer as a fact;
   3. arithmetic of the ordered field of numbers: products, 1/x, and sums of
      inequalities that are facts, each times a number >= 0; floor(k + y) =
      k + floor(y) for a whole k, and a whole x is c*q + r with 0 <= r < c;
   4. rewrite with equations that are facts;
   5. use a Theorem that is already accepted as a fact;
   6. induction: a proof may use itself where its measure is smaller, and a
      call that is not opened stops when a Theorem R(f(x)) says so;
   7. axioms: only AXIOMS.md; an assumption is marked, never proved.

   A call that is inside a call of the same function, and whose way the facts do
   not decide, is not opened: its value stays an unknown. That stops the
   kernel from opening a recursive definition forever. Every other step of a
   case is evaluation that ends, for every value in the case. So a proof is
   total when every call that is not opened is known to stop (rule 6), and
   partial when one is not: then it says nothing where that call does not stop. *)
open Eval

type facts = {
  subst : (string * (atom * lin)) list;  (* an unknown is this form *)
  ints : string list;  (* unknowns that are whole numbers *)
  ineqs : (lin * bool) list;  (* l < 0 when true, l <= 0 when false *)
  diseqs : lin list;  (* l <> 0 *)
  kinds : (string * string * bool) list;
  truths : (string * bool) list;
  nvars : int;
  said : string list;  (* the facts in words, newest first *)
}

let names : (int * string) list ref = ref []  (* of functions, for messages *)

let empty = { subst = []; ints = []; ineqs = []; diseqs = []; kinds = []; truths = []; nvars = 0; said = [] }
let now = ref empty

let is_int q = Z.equal (Q.den q) Z.one
let rec int_atom f (k, a, q) =
  is_int q && (match a with AVar _ | ACall _ -> List.mem k f.ints | AFloor _ -> true | AMul fs -> List.for_all (fun a -> int_atom f (atom_key a, a, Q.one)) fs)

(* l with what is known put in: the unknowns that are forms, and floor(...). *)
let rec norm f l =
  List.fold_left
    (fun acc (k, a, q) ->
      let v = match List.assoc_opt k f.subst, a with
        | Some (_, l'), _ -> l'
        | None, AFloor l0 -> floor_of f (norm f l0)
        | None, AMul fs ->
          let p = List.fold_left (fun l a -> lin_mul l (norm f (of_atom a))) (const Q.one) fs in
          if lin_key p = lin_key (of_atom a) then p else norm f p  (* a product may be known too *)
        | None, _ -> of_atom a in
      lin_add acc (scale q v))
    (const l.c) l.ts

(* floor(w + y) = w + floor(y), for the whole part w. *)
and floor_of f l =
  let whole, rest = List.partition (int_atom f) l.ts in
  let w = { c = Q.zero; ts = whole } in
  if rest = [] then lin_add w (const (Q.of_bigint (Z.fdiv (Q.num l.c) (Q.den l.c))))
  else lin_add w (of_atom (AFloor { c = l.c; ts = rest }))

let same_lin a b = lin_key a = lin_key b
let neg l = scale Q.minus_one l

(* An inequality (l, strict): l < 0 when strict, and l <= 0 when not. When l is
   s + c for a whole number s, then s < -c and s <= -c are the same as s <= n for
   the greatest whole number n that fits. *)
let tight f (l, strict) =
  let d = List.fold_left (fun d (_, _, q) -> Z.lcm d (Q.den q)) Z.one l.ts and g = List.fold_left (fun g (_, _, q) -> Z.gcd g (Q.num q)) Z.zero l.ts in
  let { c; ts } = if l.ts = [] then l else scale (Q.make d g) l in
  if ts <> [] && List.for_all (int_atom f) ts then ({ c = Q.of_bigint (if strict then Z.succ (Z.fdiv (Q.num c) (Q.den c)) else Z.cdiv (Q.num c) (Q.den c)); ts }, false)
  else (l, strict)

(* The inequalities that are known: the facts, and floor(y) <= y < floor(y) + 1
   for each floor(y) in them or in [cs]. *)
let inequalities f cs =
  let rec floors seen ls =
    List.fold_left (fun seen (_, a, _) -> match a with
      | AFloor y when not (List.mem_assoc (atom_key a) seen) -> floors ((atom_key a, (of_atom a, y)) :: seen) [ y ]
      | _ -> seen) seen (List.concat_map (fun l -> l.ts) ls) in
  f.ineqs @ List.concat_map (fun (_, (a, y)) -> [ (lin_sub a y, false); (lin_sub (lin_sub y a) (const Q.one), true) ]) (floors [] (List.map fst (cs @ f.ineqs)))

(* Some inequalities, each times a number >= 0, add up to 0 < 0 or to q <= 0 for
   a number q > 0: they cannot all be true. Farkas finds the numbers, and this is
   the check. *)
let contradict cs =
  match Farkas.weights cs with
  | None -> false
  | Some ks ->
    let sum = List.fold_left2 (fun sum k (l, _) -> lin_add sum (scale k l)) (const Q.zero) ks cs in
    List.for_all (fun k -> Q.sign k >= 0) ks && sum.ts = []
    && (Q.sign sum.c > 0 || (Q.sign sum.c = 0 && List.exists2 (fun k (_, s) -> s && Q.sign k > 0) ks cs))

(* [cs] cannot be true with the facts *)
let refuted f cs =
  let cs = List.map (tight f) cs in
  contradict (cs @ inequalities f cs)

let rec decide f c =
  (* x y = 0 when x = 0 or y = 0, and the sign of x y is that of x times that of y *)
  let monomial l zero =
    match l with
    | { c; ts = [ (_, AMul fs, q) ] } when Q.sign c = 0 ->
      let ask c = match decide f c with Some b -> b | None -> raise (Undecided c) in
      if List.exists (fun a -> ask (Eq (of_atom a))) fs then Some zero
      else Some (not zero && List.fold_left (fun neg a -> ask (Lt (of_atom a)) <> neg) (Q.sign q < 0) fs)
    | _ -> None in
  match c with
  | Lt l ->
    let l = norm f l in
    if l.ts = [] then Some (Q.sign l.c < 0)
    else if refuted f [ (neg l, false) ] then Some true
    else if refuted f [ (l, true) ] then Some false
    else monomial l false
  | Eq l ->
    let l = norm f l in
    if l.ts = [] then Some (Q.sign l.c = 0)
    else if List.exists (fun d -> same_lin d l || same_lin d (neg l)) f.diseqs then Some false
    else if refuted f [ (l, false); (neg l, false) ] then Some false
    else if refuted f [ (l, true) ] && refuted f [ (neg l, true) ] then raise (Holds c)
    else monomial l true
  | Kind (k, a) -> (
    let key = atom_key a in
    match a with
    | AFloor _ | AMul _ -> Some (k = "Number")
    | _ when List.mem_assoc key f.subst -> Some (k = "Number")
    | (AVar _ | ACall _) when List.mem key f.ints || List.exists (fun (l, _) -> match l.ts with [ (x, _, _) ] -> x = key | _ -> false) f.ineqs -> Some (k = "Number")
    | _ ->
      if List.exists (fun (x, k', b) -> x = key && k' = k && b) f.kinds then Some true
      else if List.exists (fun (x, k', b) -> x = key && ((k' = k && not b) || (k' <> k && b))) f.kinds then Some false
      else None)
  | Truth a -> List.assoc_opt (atom_key a) f.truths

(* ---- adding a fact; None when it contradicts the others ---- *)

(* The facts are kept with what is known put in. *)
let tidy f = { f with ineqs = List.map (fun (l, s) -> tight f (norm f l, s)) f.ineqs; diseqs = List.map (norm f) f.diseqs }

(* None when no value is in this case. What is not 0, and not below 0, is above. *)
let rec settle f =
  if refuted f [] then None
  else
    let side d = if refuted f [ (d, true) ] then Some (d, neg d) else if refuted f [ (neg d, true) ] then Some (d, d) else None in
    match List.find_map side f.diseqs with
    | None -> Some f
    | Some (d, l) -> settle { f with diseqs = List.filter (( != ) d) f.diseqs; ineqs = tight f (l, true) :: f.ineqs }

(* The greatest is taken. The longest call first, as f(f(x)) before f(x). A
   product last, and then the longest one, so that the parts of a product that is
   written stay as they are. *)
let rank f (k, a, q) =
  match a with
  | ACall _ -> 104 + String.length k
  | AFloor _ -> 103
  | AVar _ when not (List.mem k f.ints) -> 102
  | AVar _ -> if Q.equal (Q.abs q) Q.one then 101 else 100
  | AMul fs -> List.length fs

(* the unknown k is inside an unknown of l, and is not that unknown itself *)
let rec inside k l =
  List.exists (fun (_, a, _) -> match a with
    | AMul fs -> List.exists (fun a -> atom_key a = k || inside k (of_atom a)) fs
    | AFloor l -> List.exists (fun (k', _, _) -> k' = k) l.ts || inside k l
    | AVar _ | ACall _ -> false) l.ts

(* l = 0: one of its unknowns is a form of the others. An unknown that is also
   inside another one is not taken, because it would be a form of itself. *)
let rec equate f l =
  let l = norm f l in
  let rank ((k, _, _) as t) = if inside k l then -1 else rank f t in
  match l.ts with
  | [] -> if Q.sign l.c = 0 then Some f else None
  | t :: ts ->
    let _, a, q = List.fold_left (fun b t -> if rank t > rank b then t else b) t ts in
    solve f a (scale (Q.neg (Q.inv q)) (lin_sub l (scale q (of_atom a))))

(* The unknown a is the form e now. The equations of unknowns that it is inside
   of are given again. *)
and solve f a e =
  let key = atom_key a in
  let again, subst = List.partition (fun (_, (m, e)) -> inside key (of_atom m) || inside key e) f.subst in
  let f = { f with subst = (key, (a, e)) :: subst } in
  let f = tidy { f with subst = List.map (fun (k, (a, l)) -> (k, (a, norm f l))) f.subst } in
  List.fold_left (fun f (_, (m, e)) -> Option.bind f (fun f -> equate f (lin_sub (of_atom m) e))) (Some f) again

(* For messages: 3q1 + 2, floor(...), and f(x) for a call that stays unknown. *)
let rec show_lin l =
  let name x = if String.length x > 1 && x.[0] = '%' then String.sub x 1 (String.length x - 1) else x in
  let atom = function
    | AVar x -> name x
    | AFloor l -> "floor(" ^ show_lin l ^ ")"
    | AMul fs -> String.concat "·" (List.map (fun a -> show_lin (of_atom a)) fs)
    | ACall (0, v, _) -> "1/(" ^ show_arg v ^ ")"
    | ACall (-1, _, k) -> k
    | ACall (id, v, _) -> Option.value (List.assoc_opt id !names) ~default:"f" ^ "(" ^ show_arg v ^ ")" in
  let term (_, a, q) = (if Q.equal q Q.one then "" else if Q.equal q Q.minus_one then "-" else Q.to_string q) ^ atom a in
  match List.map term l.ts @ (if Q.sign l.c = 0 && l.ts <> [] then [] else [ Q.to_string l.c ]) with
  | [] -> "0"
  | ts -> String.concat " + " ts

and show_arg v =
  match force v with
  | Sym (Lin l) -> show_lin l
  | Sym (Neu a) -> show_lin (of_atom a)
  | Tuple a -> String.concat ", " (Array.to_list (Array.map show_arg a))
  | v -> key v

let show_cond c b =
  match c, b with
  | Lt l, true -> show_lin l ^ " < 0" | Lt l, false -> show_lin l ^ " >= 0"
  | Eq l, true -> show_lin l ^ " = 0" | Eq l, false -> show_lin l ^ " ≠ 0"
  | Kind (k, a), b -> (if b then "" else "not ") ^ k ^ "(" ^ show_lin (of_atom a) ^ ")"
  | Truth a, b -> show_lin (of_atom a) ^ " is " ^ string_of_bool b

let assume f c b =
  let f = { f with said = show_cond c b :: f.said } in
  match c, b with
  | Lt l, _ -> Some { f with ineqs = tight f (norm f (if b then l else neg l), b) :: f.ineqs }
  | Eq l, true -> (
    let l = norm f l in
    match l.ts with
    (* floor(x) = x: x is a whole number *)
    | [ (_, AFloor { c; ts = [ (x, (AVar _ | ACall _), q1) ] }, q); (x', (AVar _ | ACall _), q') ]
    | [ (x', (AVar _ | ACall _), q'); (_, AFloor { c; ts = [ (x, (AVar _ | ACall _), q1) ] }, q) ]
      when x = x' && Q.sign c = 0 && Q.equal q1 Q.one && Q.equal (Q.add q q') Q.zero && Q.sign l.c = 0 ->
      Some (tidy { f with ints = x :: f.ints })
    | _ -> equate f l)
  | Eq l, false -> Some { f with diseqs = norm f l :: f.diseqs }
  | Kind (k, a), b ->
    let key = atom_key a in
    if List.exists (fun (x, k', b') -> x = key && ((k' = k && b' <> b) || (k' <> k && b && b'))) f.kinds then None
    else Some { f with kinds = (key, k, b) :: f.kinds }
  | Truth a, b -> Some { f with truths = (atom_key a, b) :: f.truths }

(* floor(l) by the remainder: when l is (k1 x1 + ... + kn xn) / c + d with whole
   unknowns and some ki = +-1, the cases are k1 x1 + ... = c q + r, r < c. *)
let floor_split f l =
  let ts = List.filter (fun t -> not (int_atom f t)) l.ts in
  if ts = [] || not (List.for_all (fun (k, a, _) -> match a with AVar _ | ACall _ -> List.mem k f.ints | _ -> false) ts) then None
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

(* ---- rule 6: induction, and calls that stop ---- *)

(* A Theorem R(f(x)) for its variables x: where its conditions hold, f(x)
   stops and R holds of its value. [self] while that Theorem is proved: then it
   may be used only where the measure is smaller. *)
type stopper = { tid : int; fid : int; vars : pat; env : env; hyps : term list; r : term; self : bool }

let stoppers : stopper list ref = ref []
let self_id = ref (-1)  (* the proof that is checked, which may use itself *)
let induction : (pat * term * env) option ref = ref None  (* its variables, measure, env *)
let stopping : string list ref = ref []  (* calls of this case that are known to stop *)
let here : string list ref = ref []  (* what is partial in this case *)
let partial : string list ref = ref []  (* in the cases that are done *)

let rec strip t = match t with Loc (_, t) -> strip t | t -> t

let rec of_pat ?(mark = "") = function
  | PVar x | PDefer x -> hooks.resolve (AVar (x ^ mark))
  | PTuple ps -> Tuple (Array.of_list (List.map (of_pat ~mark) ps))
  | PWild -> Tuple [||]

let rec pat_term = function PVar x | PDefer x -> Var x | PTuple ps -> Tup (List.map pat_term ps) | PWild -> Tup []

(* The claim R(f(x)), with x exactly the variables. *)
let stopper_of (p : proof) env (c : clo) ~self =
  let rec same pat t = match pat, strip t with PVar x, Var y -> x = y | PTuple ps, Tup ts -> List.length ps = List.length ts && List.for_all2 same ps ts | _ -> false in
  match strip p.claim with
  | App (r, call) when p.laws = [] -> (
    match strip call with
    | App (Var f, args) when same p.vars args && not (List.mem f (bind_names p.vars)) -> (
      match force (Env.find f env) with
      | Clo fc -> Some { tid = c.id; fid = fc.id; vars = p.vars; env; hyps = p.hyps; r; self }
      | _ -> None
      | exception _ -> None)
    | _ -> None)
  | _ -> None

(* Conditions and measures are the kernel's own questions, not a part of what is
   read, so they are asked while nothing is. *)
let fact k = while_reading [ a_fact ] k
let ask k = try k () with (Undecided _ | Split _) as e -> raise (Ask e)
let prim n v = (List.assoc n (Lazy.force prims)) v
let yes v = match force v with Bool b -> b | _ -> fail "a measure is compared as numbers"
let components v = match force v with Tuple a -> Array.to_list (Array.map force a) | v -> [ v ]
let natural v = yes (prim "atom_eq" (Tuple [| prim "num_floor" v; v |])) && not (yes (prim "num_less" (Tuple [| v; Num Q.zero |])))

let rec below xs ys =
  match xs, ys with
  | x :: xs, y :: ys -> yes (prim "num_less" (Tuple [| x; y |])) || (yes (prim "atom_eq" (Tuple [| x; y |])) && below xs ys)
  | _ -> false

(* The measure at [arg] is below the measure at the variables, and that one is a
   whole number >= 0, or a tuple of them (lexicographic). *)
let descends arg =
  match !induction with
  | None -> fail "no measure"
  | Some (vars, m, env) -> while_reading [] @@ fun () ->
    let mu v = components (eval (bind vars v env) m) in
    let top = mu (of_pat vars) and low = mu arg in
    if not (List.for_all natural top) then fail "the measure %s is not a whole number >= 0" (show_arg (Tuple (Array.of_list top)));
    if List.length top <> List.length low then fail "the measure has another length";
    if not (below low top) then
      fail "the measure does not go down: %s is not below %s" (show_arg (Tuple (Array.of_list low))) (show_arg (Tuple (Array.of_list top)))

let note m = if not (List.mem m !here || List.mem an_argument !reading) then here := m :: !here

(* A call f(arg) that is not opened: it stops if a stopper for f holds at arg, or if
   it is a part of a fact, which is true. *)
let unopened id arg atom =
  let k = atom_key atom in
  let other () = if List.mem a_fact !reading then stopping := k :: !stopping else note (show_lin (of_atom atom) ^ " is not known to stop") in
  if not (List.mem k !stopping) then
    match List.find_opt (fun s -> s.fid = id) !stoppers with
    | None -> other ()
    | Some s -> (
      (* its conditions must be decided by the facts: a split here would let
         the kernel open the call further, and look for a stopper again *)
      let env = bind s.vars arg s.env in
      match while_reading [] (fun () -> List.for_all (fun h -> truth (eval env h)) s.hyps) with
      | false | (exception (Undecided _ | Split _ | Stuck _)) -> other ()
      | true ->
        ask (fun () ->
            if s.self then descends arg;
            stopping := k :: !stopping;
            if not (while_reading (k :: !reading) (fun () -> truth (apply (force (eval env s.r)) (hooks.resolve atom)))) then raise Impossible))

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
    | Some (_, l) -> number l
    | None -> Sym (Neu a));
  hooks.call <- (fun id a -> if id = !self_id then ask (fun () -> descends a));
  hooks.unopened <- unopened;
  hooks.stops <- (fun a -> List.mem (atom_key a) !stopping || List.mem an_argument !reading);
  hooks.holds <- (fun a -> List.mem (atom_key a) !reading || List.mem a_fact !reading)

let uninstall () =
  hooks.active <- false; now := empty; stack := []; Eval.depth := 0;
  hooks.call <- (fun _ _ -> ()); hooks.unopened <- (fun _ _ _ -> ()); hooks.stops <- (fun _ -> false); hooks.holds <- (fun _ -> false);
  stoppers := []; self_id := -1; induction := None; stopping := []; reading := []; here := []

(* ---- proving ---- *)

let max_cases = ref 20000
let cases = ref 0

(* Every case of [goal] gives true. Error has the case that did not. *)
let rec all_cases f depth goal =
  incr cases;
  if !cases > !max_cases || depth > 200 then Error ("too many cases", f)
  else begin
    now := f;
    fuel := 1_000_000;
    stack := []; Eval.depth := 0;
    stopping := []; reading := [];
    here := [];
    let branch fs = List.fold_left (fun r f' -> match r, Option.bind f' settle with Error _, _ -> r | Ok (), None -> r | Ok (), Some f' -> all_cases f' (depth + 1) goal) (Ok ()) fs in
    let leaf () = partial := List.filter (fun m -> not (List.mem m !partial)) !here @ !partial; Ok () in
        let rec answer = function
      | Ask e -> answer e
      | Impossible -> Ok ()
      | Excluded a -> note (show_lin (of_atom a) ^ " is not known to stop"); leaf ()
      | Holds c -> branch [ assume f c true ]
      | Undecided c -> branch [ assume f c true; assume f c false ]
      | Split l -> (match floor_split f l with Some fs -> branch fs | None -> Error ("cannot split floor", f))
      | Stuck m -> Error ("cannot decide " ^ m, f)
      | Fail m -> Error (m, f)
      | Stack_overflow -> Error ("the evaluation does not stop", f)
      | e -> raise e
    in
    match (match force (goal ()) with Sym (Neu _) as v -> Bool (truth v) | v -> v) with
    | Bool true -> leaf ()
    | v -> Error ("it gives " ^ (try key v with _ -> "an unknown value"), f)
    | exception e -> answer e
  end

(* Ok with what is partial, [] when the proof is total. *)
let run goal =
  install ();
  cases := 0;
  partial := [];
  Fun.protect ~finally:uninstall (fun () ->
      match all_cases empty 0 goal with
      | Ok () -> Ok (List.rev !partial)
      | Error (m, f) -> Error (m ^ (if f.said = [] then "" else ", in the case " ^ String.concat ", " (List.rev f.said))))

(* A step that uses a Theorem T as a fact: T(e), or if(c, T(e), true). It gives
   c, T and e. *)
let rec use s =
  match strip s with
  | App (Var t, arg) -> Some ([], t, arg)
  | If (c, a, b) when strip b = Lit (Bool true) -> Option.map (fun (cs, t, arg) -> (c :: cs, t, arg)) (use a)
  | _ -> None

let parts t = match strip t with Tup ts -> ts | t -> [ t ]

(* What a step gives for a law: fn(v, a step), or t, which is fn(v, t(v)). *)
let law_of a =
  match strip a with
  | Var t when t <> "'" -> Some (PVar "'", App (Var t, Var "'"))
  | Lam (v, s) when use s <> None -> Some (v, s)
  | _ -> None

(* The Theorems that a step uses. *)
let rec theorems s =
  match use s with
  | Some (_, t, arg) -> t :: List.concat_map (fun a -> match law_of a with Some (_, s) -> theorems s | None -> []) (parts arg)
  | None -> []

(* The goal of a proof: if the conditions and the steps hold, so does the claim.
   [theorem] finds the Theorems that are accepted. A step that uses one is a fact,
   and so is a step that uses a law of this proof; the proof itself is one where
   its measure is smaller (rule 6). Other steps are proved first, under the same
   conditions. For a Theorem R(f(x)) the kernel computes f(x) itself, so that R
   cannot leave it uncomputed. *)
let prove (p : proof) penv (self : clo) ~theorem ~stops =
  let vars = bind_names p.vars in
  names := Env.fold (fun x v acc -> match v with Clo c | Susp { contents = Forced (Clo c) } -> (c.id, x) :: acc | _ -> acc) penv [];
  let bind_all (q : proof) v e = List.fold_left (fun e (x, l) -> Env.add x (eval e (Proof l)) e) (bind q.vars v e) q.laws in
  let env () = bind_all p (of_pat p.vars) penv in
  let own = stopper_of p penv self ~self:true in
  let all e = List.for_all (fun t -> truth (eval e t)) in
  (* the conditions of the proof are true here, and its laws are Theorems *)
  let given () =
    stoppers := Option.to_list own @ List.filter (fun s -> s.tid <> self.id) stops;
    self_id := self.id;
    induction := Some (p.vars, Option.value p.measure ~default:(pat_term p.vars), penv);
    let e = env () in
    if fact (fun () -> all e p.hyps) then Some e else None in
  let find t = match List.assoc_opt t p.laws with Some l -> Some (l, env) | None -> if List.mem t vars then None else Option.map (fun (q, e) -> (q, fun () -> e)) (theorem t) in
  (* what a step asks for is no part of the claim, so that an error there is one *)
  let sure k = try k () with Excluded a -> raise (Stuck ("the kind of " ^ show_lin (of_atom a))) in
  (* T(v) is true: where the conditions of T hold at v, its claim does *)
  let holds e s = sure (fun () ->
    let cs, t, arg = Option.get (use s) in
    not (all e cs) ||
    let (q : proof), qenv = Option.get (find t) and v = eval e arg in
    (match force (eval e (Var t)) with Clo c -> hooks.call c.id v | _ -> ());
    let e = bind_all q v (qenv ()) in
    not (all e q.hyps) || fact (fun () -> truth (eval e q.claim))) in
  let after steps () = Option.bind (given ()) (fun e -> if List.for_all (holds e) steps then Some e else None) in
  (* Each law of a Theorem is proved for what the step gives, where the step is
     asked for, for all values that the law is about: they are marked with '. *)
  let rec laws given mark hidden s =
    let cs, t, arg = Option.get (use s) in
    let q = fst (Option.get (find t)) in
    let args = try List.combine (bind_names q.vars) (parts arg) with Invalid_argument _ -> [] in
    List.concat_map (fun (x, (l : proof)) ->
      match Option.bind (List.assoc_opt x args) law_of with
      | Some (pat, s) when (let _, t, _ = Option.get (use s) in find t <> None && not (List.mem t (bind_names pat @ hidden))) ->
        let here () = Option.bind (given ()) (fun e ->
          if not (sure (fun () -> all e cs)) then None
          else
            let v = of_pat ~mark l.vars in
            let e' = bind l.vars v (bind_all q (eval e arg) (snd (Option.get (find t)) ())) in
            if fact (fun () -> all e' l.hyps) then Some (bind pat v e, e') else None) in
        run (fun () -> match here () with Some (e, e') when holds e s -> eval e' l.claim | _ -> Bool true)
        :: laws (fun () -> Option.map fst (here ())) (mark ^ "'") (bind_names pat @ hidden) s
      | _ -> [ Error (x ^ " is given no Theorem t, or fn(v, t(v))") ]) q.laws in
  let used, others = List.partition (fun s -> match use s with Some (_, t, _) -> find t <> None | None -> false) p.steps in
  let claim e = match own, strip p.claim with
    | Some s, App (_, call) -> apply (force (eval e s.r)) (force (eval e call))
    | _ -> eval e p.claim in
  let under steps k () = match after used () with
    | Some e when sure (fun () -> all e steps) -> k e
    | _ -> Bool true in
  let rec go what notes = function
    | [] -> Ok (List.sort_uniq compare notes)
    | r :: rest -> (match r () with Ok n -> go what (notes @ n) rest | Error m -> Error (what ^ m)) in
  let rec before done_ = function s :: rest -> (fun () -> run (under done_ (fun e -> eval e s))) :: before (done_ @ [ s ]) rest | [] -> [] in
  Result.bind (go "a law is not proved: " [] (List.map Fun.const (List.concat (List.mapi (fun i s -> laws (after (List.filteri (fun j _ -> j < i) used)) "'" [] s) used)))) (fun notes ->
  Result.bind (go "a step is not proved: " notes (before [] others)) (fun notes ->
  go "" notes [ (fun () -> run (under others claim)) ]))

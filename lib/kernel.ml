(* TRUSTED. The kernel: it checks a proof by evaluating its claim on unknowns.

   The variables of a proof are unknowns. A number is a linear form over
   unknowns, floor(...) of a form, and calls whose value stays unknown. When a
   question about them is not decided by what is known (the facts of this
   case), the kernel splits the case in two, adds the answer to the facts of
   each, and evaluates again from the start. A proof is accepted when every case
   gives true. The rules it uses are those of CORE.md, section "The kernel":

   1. open definitions: the evaluator itself (fn, let, at, defer);
   2. split cases on a Bool that is not decided, with the answer as a fact, and
      on an unknown tuple: (), a pair of new unknowns, or of another size;
   3. arithmetic of the ordered field of numbers, with floor(k + y) = k + floor(y)
      for a whole number k, and a whole x is c*q + r with 0 <= r < c;
   4. rewrite with equations that are facts;
   5. use a Theorem that is already accepted as a fact;
   6. induction: a proof may use itself where its measure is smaller, or where
      its measure, one of its conditions P(a), is a call made inside P(a) at
      the variables; a call that is not opened stops when a Theorem R(f(x))
      says so, or when it is made inside a condition or inside R(f(x));
   7. axioms: only AXIOMS.md; an assumption is marked, never proved.

   A call that is inside a call of the same function, and whose way the facts do
   not decide, is not opened: its value stays an unknown. That stops the
   kernel from opening a recursive definition forever. Every other step of a
   case is evaluation that ends, for every value in the case. So a proof is
   total when every call that is not opened is known to stop (rule 6), and
   partial when one is not: then it says nothing where that call does not stop. *)
open Eval

type facts = {
  subst : (string * lin) list;  (* an unknown is this form *)
  ints : string list;  (* unknowns that are whole numbers *)
  bounds : (string * (Q.t option * Q.t option)) list;
  ineqs : (lin * bool) list;  (* l < 0 when true, l <= 0 when false *)
  diseqs : lin list;  (* l <> 0 *)
  kinds : (string * string * bool) list;
  truths : (string * bool) list;
  tuples : (string * string list) list;  (* an unknown is a tuple of new unknowns *)
  notshape : (string * int) list;  (* an unknown tuple does not have n parts *)
  sizes : (string * string) list;  (* the size of a tuple that is not () or a pair *)
  nvars : int;
  said : string list;  (* the facts in words, newest first *)
}

let names : (int * string) list ref = ref []  (* of functions, for messages *)

let empty = { subst = []; ints = []; bounds = []; ineqs = []; diseqs = []; kinds = []; truths = []; tuples = []; notshape = []; sizes = []; nvars = 0; said = [] }
let now = ref empty

let is_int q = Z.equal (Q.den q) Z.one
let int_atom f (k, a, q) = is_int q && (match a with AVar _ | ACall _ -> List.mem k f.ints | AFloor _ -> true)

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

(* The least and the most that an unknown can be, where it is known:
   floor(l) lies between floor of the least and floor of the most of l. *)
let rec bound f a =
  match a with
  | AVar _ | ACall _ -> List.assoc_opt (atom_key a) f.bounds |> Option.value ~default:(None, None)
  | AFloor l ->
    let fl q = Q.of_bigint (Z.fdiv (Q.num q) (Q.den q)) in
    let lo, hi = range f l in
    (Option.map fl lo, Option.map fl hi)

(* The least and the most that l can be, where it is known. *)

and range f l =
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

(* l - m, and the least and the most that it can be *)
let offset f m l = range f (lin_sub l m)

(* An inequality fact m <= 0 (m < 0 when strict), with l = m + d for a d
   whose bounds are known: then l <= 0, or l = d - m >= 0. *)
let below_by f l = List.exists (fun (m, s) -> match snd (offset f (norm f m) l) with Some d -> Q.sign d < 0 || (s && Q.sign d = 0) | None -> false) f.ineqs
let above_by f l = List.exists (fun (m, s) -> match fst (offset f (neg (norm f m)) l) with Some d -> Q.sign d > 0 || (s && Q.sign d = 0) | None -> false) f.ineqs
let not_below f l = List.exists (fun (m, _) -> match fst (offset f (neg (norm f m)) l) with Some d -> Q.sign d >= 0 | None -> false) f.ineqs

let rec decide f c =
  match c with
  | Lt l ->
    let l = norm f l in
    let lo, hi = range f l in
    if l.ts = [] then Some (Q.sign l.c < 0)
    else if lt0 hi || (whole f l && (match hi with Some h -> Q.leq h Q.minus_one | None -> false)) then Some true
    else if (match lo with Some x -> Q.sign x >= 0 | None -> false) then Some false
    else if List.exists (fun (m, s) -> same_lin (norm f m) l && (s || List.exists (fun d -> let d = norm f d in same_lin d l || same_lin d (neg l)) f.diseqs)) f.ineqs then Some true
    else if List.exists (fun (m, _) -> same_lin (norm f m) (neg l)) f.ineqs then Some false
    else if below_by f l then Some true
    else if not_below f l then Some false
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
    else if below_by f l || above_by f l then Some false
    else None
  | Kind (k, a) -> (
    let key = atom_key a in
    match a with
    | AFloor _ -> Some (k = "Number")
    | _ when List.mem_assoc key f.subst -> Some (k = "Number")
    | (AVar _ | ACall _) when List.mem key f.ints || List.mem_assoc key f.bounds -> Some (k = "Number")
    | _ ->
      if List.exists (fun (x, k', b) -> x = key && k' = k && b) f.kinds then Some true
      else if List.exists (fun (x, k', b) -> x = key && ((k' = k && not b) || (k' <> k && b))) f.kinds then Some false
      else None)
  | Truth a -> List.assoc_opt (atom_key a) f.truths
  | Shape (a, n) -> (
    let key = atom_key a in
    if List.mem (key, n) f.notshape then Some false
    else match List.assoc_opt key f.sizes with
      | Some s -> decide f (Eq (lin_sub (of_atom (AVar s)) (const (Q.of_int n))))
      | None -> None)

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
  | [ (x, (AVar _ | ACall _), q) ] ->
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
  let atom = function
    | AVar x -> name x
    | AFloor l -> "floor(" ^ show_lin l ^ ")"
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
  | Shape (a, n), b -> show_lin (of_atom a) ^ (if b then " has " else " has not ") ^ string_of_int n ^ " parts"

let rec assume f c b =
  let f = { f with said = show_cond c b :: f.said } in
  match c, b with
  | Lt l, true -> add_ineq f l true
  | Lt l, false -> add_ineq f (neg l) false
  | Eq l, true -> (
    let l = norm f l in
    match l.ts with
    | [] -> if Q.sign l.c = 0 then Some f else None
    (* floor(x) = x: x is a whole number *)
    | [ (_, AFloor { c; ts = [ (x, (AVar _ | ACall _), q1) ] }, q); (x', (AVar _ | ACall _), q') ]
    | [ (x', (AVar _ | ACall _), q'); (_, AFloor { c; ts = [ (x, (AVar _ | ACall _), q1) ] }, q) ]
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
    | [ (x, (AVar _ | ACall _), q) ] when List.mem x f.ints -> (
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
  (* rule 2: an unknown tuple is (), a pair of new unknowns, or of another size *)
  | Shape (a, n), b ->
    let key = atom_key a and is s m = Eq (lin_sub (of_atom (AVar s)) (const (Q.of_int m))) in
    let f = if b then { f with nvars = f.nvars + n; tuples = (key, List.init n (fun i -> Printf.sprintf "%%t%d" (f.nvars + i + 1))) :: f.tuples }
      else { f with notshape = (key, n) :: f.notshape } in
    (match List.assoc_opt key f.sizes with
     | Some s -> assume f (is s n) b
     | None when List.mem (key, 0) f.notshape && List.mem (key, 2) f.notshape ->
       (* neither () nor a pair: its size is a new whole number, not 0 or 2 *)
       let s = Printf.sprintf "%%s%d" (f.nvars + 1) in
       let f = { f with nvars = f.nvars + 1; ints = s :: f.ints; sizes = (key, s) :: f.sizes } in
       Option.bind (set_bound f s (Some Q.one) None) (fun f -> List.fold_left (fun f (k, m) -> if k = key then Option.bind f (fun f -> assume f (is s m) false) else f) (Some f) f.notshape)
     | None -> Some f)

(* floor(l) by the remainder: when l is (k1 x1 + ... + kn xn) / c + d with whole
   unknowns and some ki = +-1, the cases are k1 x1 + ... = c q + r, r < c. *)
let floor_split f l =
  let ts = List.filter (fun t -> not (int_atom f t)) l.ts in
  if ts = [] || not (List.for_all (fun (k, a, _) -> match a with AVar _ | ACall _ -> List.mem k f.ints | AFloor _ -> false) ts) then None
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
let given : (term * term) option ref = ref None  (* a measure that is a condition f(a) of the proof *)
let recording = ref false  (* while a condition of the proof is computed at the variables *)
let measuring = ref false  (* while that condition is the measure *)
let top : string option ref = ref None  (* its call there *)
let inside : string list ref = ref []  (* the calls made inside it: they stop, and take fewer steps *)
let left : string list ref = ref []  (* the calls that stayed unknown in a condition: they stop *)
let stopping : string list ref = ref []  (* calls of this case that are known to stop *)
let here : string list ref = ref []  (* what is partial in this case *)
let partial : string list ref = ref []  (* in the cases that are done *)

let rec strip t = match t with Loc (_, t) -> strip t | t -> t
let rec same_term a b = match strip a, strip b with
  | Var x, Var y -> x = y
  | App (f, x), App (g, y) -> same_term f g && same_term x y
  | Tup xs, Tup ys -> List.length xs = List.length ys && List.for_all2 same_term xs ys
  | _ -> false
(* the key of a call, when its argument has no suspension that key would force *)
let rec forced v = match v with Susp { contents = Forced v } -> forced v | Susp _ -> false | Tuple a -> Array.for_all forced a | _ -> true
let call_key id a = if forced a then Printf.sprintf "fn#%d%s" id (key a) else raise Exit

let rec of_pat = function
  | PVar x | PDefer x -> hooks.resolve (AVar x)
  | PTuple ps -> Tuple (Array.of_list (List.map of_pat ps))
  | PWild -> Tuple [||]

let rec pat_term = function PVar x | PDefer x -> Var x | PTuple ps -> Tup (List.map pat_term ps) | PWild -> Tup []

(* The claim R(f(x)), with x exactly the variables. *)
let stopper_of (p : proof) env (c : clo) ~self =
  let rec same pat t = match pat, strip t with PVar x, Var y -> x = y | PTuple ps, Tup ts -> List.length ps = List.length ts && List.for_all2 same ps ts | _ -> false in
  match strip p.claim with
  | App (r, call) -> (
    match strip call with
    | App (Var f, args) when same p.vars args && not (List.mem f (bind_names p.vars)) -> (
      match force (Env.find f env) with
      | Clo fc -> Some { tid = c.id; fid = fc.id; vars = p.vars; env; hyps = p.hyps; r; self }
      | _ -> None
      | exception _ -> None)
    | _ -> None)
  | _ -> None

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
  match !induction, !given with
  | None, _ -> fail "no measure"
  (* the measure is the condition f(a): f(a) at arg is a call made while f(a)
     was computed at the variables, so it takes fewer steps (rule 6) *)
  | Some (vars, _, env), Some (ft, at) ->
    let env = bind vars arg env in
    (match force (eval env ft) with
     | Clo c when List.mem (call_key c.id (eval env at)) !inside -> ()
     | _ -> fail "the measure does not go down: it is not computed inside the condition at the variables")
  | Some (vars, m, env), None ->
    let mu v = components (eval (bind vars v env) m) in
    let top = mu (of_pat vars) and low = mu arg in
    if not (List.for_all natural top) then fail "the measure %s is not a whole number >= 0" (show_arg (Tuple (Array.of_list top)));
    if List.length top <> List.length low then fail "the measure has another length";
    if not (below low top) then
      fail "the measure does not go down: %s is not below %s" (show_arg (Tuple (Array.of_list low))) (show_arg (Tuple (Array.of_list top)))

let note m = if not (List.mem m !here) then here := m :: !here

(* A call f(arg) that is not opened: it stops if a stopper for f holds at arg. *)
let unopened id arg atom =
  let k = atom_key atom in
  let says = show_lin (of_atom atom) ^ " is not known to stop" in
  let note m = if not !recording then note m in
  if !recording then left := k :: !left;
  if not (List.mem k !stopping || List.mem k !left && not !recording) then
    match List.find_opt (fun s -> s.fid = id) !stoppers with
    | None -> note says
    | Some s -> (
      (* its conditions must be decided by the facts: a split here would let
         the kernel open the call further, and look for a stopper again *)
      let env = bind s.vars arg s.env in
      match List.for_all (fun h -> truth (eval env h)) s.hyps with
      | false | (exception (Undecided _ | Split _ | Stuck _)) -> note says
      | true ->
        ask (fun () ->
            if s.self then descends arg;
            stopping := k :: !stopping;
            (* R(f(arg)) is computed and true: the calls inside it stop too *)
            let old = !recording in
            recording := true;
            let r = Fun.protect ~finally:(fun () -> recording := old) (fun () ->
              try truth (apply (force (eval env s.r)) (hooks.resolve atom)) with Excluded _ -> false) in
            if not r then raise Impossible))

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
  hooks.resolve <- (let rec r a =
    match List.assoc_opt (atom_key a) !now.tuples, List.assoc_opt (atom_key a) !now.subst with
    | Some ps, _ -> Tuple (Array.of_list (List.map (fun p -> r (AVar p)) ps))
    | None, Some l -> number l
    | None, None -> Sym (Neu a) in r);
  hooks.size <- (fun a ->
    let shape n = match decide !now (Shape (a, n)) with Some b -> b | None -> raise (Undecided (Shape (a, n))) in
    if shape 0 then Num Q.zero else if shape 2 then Num (Q.of_int 2)
    else match List.assoc_opt (atom_key a) !now.sizes with Some s -> hooks.resolve (AVar s) | None -> raise (Stuck "size"));
  hooks.call <- (fun id a ->
    if !measuring then (match call_key id a with
      | k -> if !top = None then top := Some k else if Some k <> !top then inside := k :: !inside
      | exception _ -> ());
    if id = !self_id then ask (fun () -> descends a));
  hooks.known <- (fun id a ->
    if !recording || !left = [] then None
    else match call_key id a with
      | k when List.mem k !left -> Some (hooks.resolve (ACall (id, a, k)))
      | _ | (exception _) -> None);
  hooks.unopened <- unopened;
  hooks.stops <- (fun a -> List.mem (atom_key a) !stopping || (not !recording && List.mem (atom_key a) !left))

let uninstall () =
  hooks.active <- false; now := empty; stack := []; Eval.depth := 0;
  hooks.call <- (fun _ _ -> ()); hooks.known <- (fun _ _ -> None); hooks.size <- (fun _ -> raise (Stuck "size"));
  given := None; recording := false; measuring := false; top := None; inside := []; left := [];
  hooks.unopened <- (fun _ _ _ -> ()); hooks.stops <- (fun _ -> false);
  stoppers := []; self_id := -1; induction := None; stopping := []; here := []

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
    stack := []; Eval.depth := 0;
    stopping := [];
    here := [];
    recording := false; measuring := false; top := None; inside := []; left := [];
    let branch fs = List.fold_left (fun r f' -> match r, f' with Error _, _ -> r | Ok (), None -> r | Ok (), Some f' -> all_cases f' (depth + 1) goal) (Ok ()) fs in
    let leaf () = partial := List.filter (fun m -> not (List.mem m !partial)) !here @ !partial; Ok () in
    let rec answer = function
      | Ask e -> answer e
      | Impossible -> Ok ()
      | Excluded a -> note (show_lin (of_atom a) ^ " is not known to stop"); leaf ()
      | Undecided c -> branch [ assume f c true; assume f c false ]
      | Split l -> (match floor_split f l with Some fs -> branch fs | None -> Error ("cannot split floor", f))
      | Stuck m -> Error ("cannot decide " ^ m, f)
      | Fail m -> Error (m, f)
      | Stack_overflow -> Error ("the evaluation does not stop", f)
      | e -> raise e
    in
    match (match force (goal ()) with Sym (Neu _) as v -> Bool (truth v) | v -> v) with
    | Bool true -> leaf ()
    | v -> Error ("it is " ^ key v, f)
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

(* A step that uses a Theorem T as a fact: T(e), or if(c, T(e), true). *)
let rec step_theorem s =
  match strip s with
  | App (Var f, _) -> Some f
  | If (_, a, b) -> (match strip b with Lit (Bool true) -> step_theorem a | _ -> None)
  | _ -> None

(* The goal of a proof: if the conditions and the steps hold, so does the claim.
   [theorem] says which steps are Theorems that are accepted, and they are
   facts; the proof itself is one, where its measure is smaller (rule 6). Other
   steps are proved first, under the same conditions. For a Theorem R(f(x)) the
   kernel computes f(x) itself, so that R cannot leave it uncomputed. *)
let prove (p : proof) penv (self : clo) ~theorem ~stops =
  let vars = bind_names p.vars in
  names := Env.fold (fun x v acc -> match v with Clo c | Susp { contents = Forced (Clo c) } -> (c.id, x) :: acc | _ -> acc) penv [];
  let env () = List.fold_left (fun e x -> Env.add x (hooks.resolve (AVar x)) e) penv vars in
  let own = stopper_of p penv self ~self:true in
  let setup () =
    stoppers := Option.to_list own @ List.filter (fun s -> s.tid <> self.id) stops;
    self_id := self.id;
    induction := Some (p.vars, Option.value p.measure ~default:(pat_term p.vars), penv);
    given := (match Option.map strip p.measure with
      | Some (App (ft, at) as m) when List.exists (same_term m) p.hyps -> Some (ft, at)
      | _ -> None)
  in
  (* the condition that is the measure: its calls are recorded; if one of them
     has the wrong kind, the condition fails there and the case is empty *)
  let holds e h =
    let cond () = match !given with
      | Some (ft, at) when same_term h (App (ft, at)) && !top = None ->
        let fv = force (eval e ft) and av = eval e at in
        measuring := true;
        Fun.protect ~finally:(fun () -> measuring := false) (fun () -> truth (apply fv av))
      | _ -> truth (eval e h) in
    if not (List.memq h p.hyps) then truth (eval e h)
    else begin
      recording := true;
      match cond () with
      | b -> recording := false; b
      | exception Excluded _ -> recording := false; false
      | exception ex -> recording := false; raise ex
    end in
  let claim e = match own, strip p.claim with
    | Some s, App (_, call) -> apply (force (eval e s.r)) (force (eval e call))
    | _ -> eval e p.claim in
  let under conds k () = setup (); let e = env () in if List.for_all (holds e) conds then k e else Bool true in
  let used = List.filter (fun s -> match step_theorem s with Some f -> theorem f && not (List.mem f vars) | None -> false) p.steps in
  let others = List.filter (fun s -> not (List.memq s used)) p.steps in
  let rec go done_ notes = function
    | [] -> Result.map (fun n -> List.sort_uniq compare (notes @ n)) (run (under (p.hyps @ used @ others) claim))
    | s :: rest -> (match run (under (p.hyps @ used @ done_) (fun e -> eval e s)) with
      | Ok n -> go (done_ @ [ s ]) (notes @ n) rest
      | Error m -> Error ("a step is not proved: " ^ m))
  in
  go [] [] others

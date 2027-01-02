(* TRUSTED. The core of axm: terms, values, the evaluator and the trusted
   operations of AXIOMS.md. Everything else desugars to these terms.

   The symbolic values (Sym) exist only while the kernel checks a proof: there
   a number may be a linear form over unknowns, and a question the facts cannot
   answer raises Undecided, which the kernel answers by splitting the cases. *)

module Env = Map.Make (String)

type pat = PVar of string | PWild | PDefer of string | PTuple of pat list

type term =
  | Lit of value  (* an atom *)
  | Var of string
  | Lam of pat * term
  | Tup of term list
  | Delay of term
  | App of term * term
  | If of term * term * term
  | Let of (pat * term) list * term  (* recursive; the fast form of fix *)
  | MapLit of (term * term) list * term option * bool  (* pairs, default, a set *)
  | Proof of proof
  | Claim of term * term
  | Import of string  (* the value of a file, given by the loader *)
  | Loc of string * term  (* where the term is written, for messages *)

and proof = {
  name : string;
  where : string;
  vars : pat;
  hyps : term list;  (* types of the variables, then the conditions *)
  laws : (string * proof) list;  (* the variables that stand for a Theorem, law: proof(...) *)
  claim : term;
  steps : term list;
  measure : term option;  (* for induction (CORE.md, rule 6); the variables when None *)
  assumed : bool;
}

and value =
  | Num of Q.t
  | Chr of int
  | Bool of bool
  | Tuple of value array
  | Clo of clo
  | Prim of string * (value -> value)
  | Susp of susp ref
  | MapV of mapv
  | Sym of sym

and clo = { id : int; env : env; pat : pat; body : term }
and susp = Delayed of env * term | Forcing | Forced of value
and mapv = { pairs : (value * value) list; default : value option; set : bool }
and env = value Env.t

(* A symbolic number: a linear form, or a value about which nothing is known. *)
and sym = Lin of lin | Neu of atom
and atom = AVar of string | AFloor of lin | ACall of int * value * string | AMul of atom list  (* a product, sorted by key *)
and lin = { c : Q.t; ts : (string * atom * Q.t) list }  (* sorted by key, no zero *)

(* What the kernel is asked: l < 0, l = 0, the kind of an unknown, a Bool. *)
and cond = Lt of lin | Eq of lin | Kind of string * atom | Truth of atom

exception Fail of string
exception Undecided of cond
exception Holds of cond  (* this is true, by a law of AXIOMS.md *)
exception Split of lin  (* floor of this form, by cases of the remainder *)
exception Stuck of string
exception Excluded of atom  (* an unknown result of a call has the wrong kind *)
exception Impossible  (* the facts of this case contradict a Theorem: no value is in it *)
exception Ask of exn  (* a question of the kernel that no call may turn into an unknown *)

let last = ref ""  (* the place of the term evaluated last *)
let fail fmt = Printf.ksprintf (fun s -> raise (Fail (if !last = "" then s else !last ^ ": " ^ s))) fmt

(* ---- linear forms ---- *)

let rec atom_key = function
  | AVar x -> x
  | AFloor l -> "floor(" ^ lin_key l ^ ")"
  | ACall (_, _, k) -> k
  | AMul fs -> "(" ^ String.concat "·" (List.map atom_key fs) ^ ")"

and lin_key l =
  String.concat " + " (Q.to_string l.c :: List.map (fun (k, _, q) -> Q.to_string q ^ "*" ^ k) l.ts)

let const q = { c = q; ts = [] }
let of_atom a = { c = Q.zero; ts = [ (atom_key a, a, Q.one) ] }
let scale k l = if Q.equal k Q.zero then const Q.zero else { c = Q.mul k l.c; ts = List.map (fun (s, a, q) -> (s, a, Q.mul k q)) l.ts }

let lin_add a b =
  let rec go xs ys =
    match xs, ys with
    | [], r | r, [] -> r
    | ((k, a, p) as x) :: xs', ((k', _, q) as y) :: ys' ->
      let c = compare k k' in
      if c < 0 then x :: go xs' ys
      else if c > 0 then y :: go xs ys'
      else
        let s = Q.add p q in
        if Q.equal s Q.zero then go xs' ys' else (k, a, s) :: go xs' ys'
  in
  { c = Q.add a.c b.c; ts = go a.ts b.ts }

let lin_sub a b = lin_add a (scale Q.minus_one b)

(* The product as a sum of monomials: the laws of a commutative ring. *)
let lin_mul a b =
  let factors = function AMul fs -> fs | x -> [ x ] in
  let times x y = of_atom (AMul (List.sort (fun x y -> compare (atom_key x) (atom_key y)) (factors x @ factors y))) in
  let by_b acc (_, x, p) = List.fold_left (fun acc (_, y, q) -> lin_add acc (scale (Q.mul p q) (times x y))) acc b.ts in
  List.fold_left by_b (lin_add (scale a.c b) (scale b.c { a with c = Q.zero })) a.ts

(* What the kernel knows; while no proof is checked, nothing symbolic exists. *)
type hooks = {
  mutable active : bool;
  mutable decide : cond -> bool option;
  mutable norm : lin -> lin;
  mutable floor : lin -> value;
  mutable resolve : atom -> value;
  mutable call : int -> value -> unit;  (* a function is called with this argument *)
  mutable unopened : int -> value -> atom -> unit;  (* a call stays unknown *)
  mutable stops : atom -> bool;  (* an unknown call is known to stop *)
  mutable holds : atom -> bool;  (* its Theorem R(f(x)) is read now: R holds, so R does not fail on it *)
  mutable on_proof : proof -> env -> clo -> unit;
  mutable on_claim : term -> env -> unit;
  mutable loader : string -> value;
}

let hooks = {
  active = false;
  decide = (fun _ -> None);
  norm = (fun l -> l);
  floor = (fun _ -> raise (Stuck "floor"));
  resolve = (fun a -> Sym (Neu a));
  call = (fun _ _ -> ());
  unopened = (fun _ _ _ -> ());
  stops = (fun _ -> false);
  holds = (fun _ -> false);
  on_proof = (fun _ _ _ -> ());
  on_claim = (fun _ _ -> ());
  loader = (fun p -> raise (Fail ("cannot import " ^ p)));
}

let fuel = ref 0
let stack : int list ref = ref []  (* the functions that are called, the last first *)
let depth = ref 0  (* how deep calls and forcing are nested in the kernel *)
let max_depth = 10_000
let ids = ref 0
let fresh () = incr ids; !ids

(* What is evaluated now: the keys of the calls whose Theorem R(f(x)) is read, or
   [a_fact], which is true, or [an_argument] of an unknown function: it may wait
   there (D19), so that its evaluation does not show that anything stops. *)
let reading : string list ref = ref []
let a_fact = "a fact" and an_argument = "an argument"
let while_reading ks k = let before = !reading in reading := ks; Fun.protect ~finally:(fun () -> reading := before) k

(* A call that stays unknown has the wrong kind here. If it is known to stop,
   this is an error; if not, the case says nothing (a partial proof). *)
let excluded a msg = if hooks.holds a then raise Impossible else if hooks.stops a then fail "%s" msg else raise (Excluded a)

(* ---- forcing ---- *)

let rec force v =
  match v with
  | Susp r -> (
    match !r with
    | Forced v -> force v
    | Forcing -> fail "a value needs itself: it is circular"
    | Delayed (env, t) as d ->
      if hooks.active && !depth >= max_depth then fail "the values are nested too deep: an evaluation that may not stop";
      r := Forcing;
      incr depth;
      (match force (eval env t) with
       | v -> decr depth; r := (if List.mem an_argument !reading then d else Forced v); v
       | exception e -> decr depth; r := d; raise e))
  | v -> v

(* ---- the kinds of values ---- *)

and kind name v =
  match force v, name with
  | Num _, "Number" | Chr _, "Char" | Bool _, "Bool" | Tuple _, "Tuple" | MapV _, "Map" -> true
  | Sym (Lin _), _ -> name = "Number"
  | Sym (Neu a), _ -> (
    match hooks.decide (Kind (name, a)) with Some b -> b | None -> raise (Undecided (Kind (name, a))))
  | _ -> false

(* A number as a linear form. Whether a call that stops gives a number is asked.
   One that is not known to stop is taken to give one: if it does not, the
   operation fails there, and such a case is excluded. *)
and to_lin v =
  match force v with
  | Num q -> const q
  | Sym (Lin l) -> l
  | Sym (Neu (ACall _ as a)) -> (
    match hooks.decide (Kind ("Number", a)) with
    | Some false -> excluded a "expected a number"
    | None when hooks.stops a && not (hooks.holds a) -> raise (Undecided (Kind ("Number", a)))
    | _ -> of_atom a)
  | Sym (Neu a) -> if kind "Number" (Sym (Neu a)) then of_atom a else fail "expected a number"
  | _ -> fail "expected a number"

and number l = let l = hooks.norm l in if l.ts = [] then Num l.c else Sym (Lin l)

and truth v =
  match force v with
  | Bool b -> b
  | Sym (Neu a) as s ->
    if not (kind "Bool" s) then (match a with ACall _ -> excluded a "if needs a Bool" | _ -> fail "if needs a Bool");
    (match hooks.decide (Truth a) with Some b -> b | None -> raise (Undecided (Truth a)))
  | _ -> fail "if needs a Bool"

(* ---- the trusted operations ---- *)

and arg2 name v =
  match force v with
  | Tuple [| a; b |] -> (force a, force b)
  | _ -> fail "`%s` takes two arguments" name

and prims : (string * (value -> value)) list Lazy.t =
  lazy
    (let num1 name f = (name, fun v -> match force v with Num q -> f q | Sym _ -> raise (Stuck name) | _ -> fail "`%s` takes a number" name) in
     let cmp name test =
       ( name,
         fun v ->
           let a, b = arg2 name v in
           match a, b with
           | Num x, Num y -> Bool (test x y)
           | _ -> (
             let d = hooks.norm (lin_sub (to_lin a) (to_lin b)) in
             if d.ts = [] then Bool (test d.c Q.zero)
             else
               let c = if name = "num_less" then Lt d else Eq d in
               match hooks.decide c with Some b -> Bool b | None -> raise (Undecided c)) )
     in
     [ ( "num_add",
         fun v ->
           match arg2 "num_add" v with
           | Num x, Num y -> Num (Q.add x y)
           | a, b -> number (lin_add (to_lin a) (to_lin b)) );
       ("num_neg", fun v -> match force v with Num q -> Num (Q.neg q) | Sym _ -> number (scale Q.minus_one (to_lin v)) | _ -> fail "`neg` takes a number");
       ( "num_mul",
         fun v ->
           match arg2 "num_mul" v with
           | Num x, Num y -> Num (Q.mul x y)
           | Num k, b | b, Num k -> number (scale k (to_lin b))
           | a, b -> number (lin_mul (to_lin a) (to_lin b)) );
       ( "num_inv",
         fun v ->
           match number (to_lin v) with
           | Num q -> if Q.equal q Q.zero then fail "division by zero" else Num (Q.inv q)
           | x ->
             (* 1/x is the unknown y with x y = 1, where x is not 0 *)
             let l = to_lin x in
             let ask c = match hooks.decide c with Some b -> b | None -> raise (Undecided c) in
             if ask (Eq l) then fail "division by zero";
             let y = ACall (0, x, "1/" ^ key x) in
             let e = Eq (lin_sub (lin_mul l (of_atom y)) (const Q.one)) in
             if hooks.decide e = Some true then number (of_atom y) else raise (Holds e) );
       cmp "num_less" (fun x y -> Q.lt x y);
       ( "num_floor",
         fun v ->
           match force v with
           | Num q -> Num (Q.of_bigint (Z.fdiv q.num q.den))
           | Sym _ -> hooks.floor (hooks.norm (to_lin v))
           | _ -> fail "`floor` takes a number" );
       ( "atom_eq",
         fun v ->
           (* the kind of an unknown is asked: what is no atom is an error, and not another value *)
           let atom x = match List.find_opt (fun k -> kind k x) [ "Number"; "Char"; "Bool" ], x with
             | Some k, _ -> k
             | None, Sym (Neu (ACall _ as a)) -> excluded a "`atom_eq` compares numbers, characters and Booleans"
             | _ -> fail "`atom_eq` compares numbers, characters and Booleans" in
           match arg2 "atom_eq" v with
           | Num x, Num y -> Bool (Q.equal x y)
           | Chr x, Chr y -> Bool (x = y)
           | a, b ->
             let ka = atom a in
             let kb = atom b in
             if ka <> kb then Bool false
             else if ka = "Number" then snd (cmp "atom_eq" Q.equal) (Tuple [| a; b |])
             else if ka = "Bool" then Bool (truth a = truth b)
             else raise (Stuck "atom_eq") );
       ( "char_code", fun v -> match force v with Chr c -> Num (Q.of_int c) | Sym _ -> raise (Stuck "code") | _ -> fail "`code` takes a character" );
       num1 "code_char" (fun q ->
             if Z.equal q.den Z.one && Z.fits_int q.num then
               let n = Z.to_int q.num in
               if n >= 0 && n <= 0x10ffff && not (n >= 0xd800 && n <= 0xdfff) then Chr n
               else fail "%d is not the code of a character" n
             else fail "`char` takes a whole number");
       ("Number", fun v -> Bool (kind "Number" v));
       ("Char", fun v -> Bool (kind "Char" v));
       ("Bool", fun v -> Bool (kind "Bool" v));
       ("Tuple", fun v -> Bool (kind "Tuple" v));
       ("Map", fun v -> Bool (kind "Map" v));
       ( "size", fun v -> match force v with Tuple a -> Num (Q.of_int (Array.length a)) | Sym _ -> raise (Stuck "size") | _ -> fail "`size` takes a tuple" );
       ( "at",
         fun v ->
           match arg2 "at" v with
           | Tuple a, Num i when Z.equal i.den Z.one && Z.fits_int i.num && Z.to_int i.num >= 0 && Z.to_int i.num < Array.length a ->
             force a.(Z.to_int i.num)
           | Tuple _, Num _ -> fail "`at`: no such component"
           | (Sym _, _ | _, Sym _) -> raise (Stuck "at")
           | _ -> fail "`at` takes a tuple and a whole number" );
       ( "entries",
         fun v ->
           match force v with
           | MapV m ->
             let d = match m.default with Some d -> Tuple [| Bool true; d |] | None -> Tuple [| Bool false; Tuple [||] |] in
             Tuple [| Tuple (Array.of_list (List.map (fun (k, x) -> Tuple [| k; x |]) m.pairs)); d |]
           | Sym _ -> raise (Stuck "entries")
           | _ -> fail "`entries` takes a map" );
       ("error", fun v -> if List.mem a_fact !reading then raise Impossible else fail "%s" (text v)) ])  (* what is true gives no error *)

(* An error message: a text, or anything else as it is. *)
and text v =
  let rec chars v acc =
    match force v with
    | Tuple [||] -> Some (List.rev acc)
    | Tuple [| c; rest |] -> (match force c with Chr c -> chars rest (c :: acc) | _ -> None)
    | _ -> None
  in
  match chars v [] with
  | Some cs ->
    let b = Buffer.create 16 in
    List.iter (fun c -> Buffer.add_utf_8_uchar b (Uchar.of_int c)) cs;
    Buffer.contents b
  | None -> key v

(* Equality of the keys of a map: atoms, and tuples of them. *)
and same a b =
  match force a, force b with
  | Num x, Num y -> Q.equal x y
  | Chr x, Chr y -> x = y
  | Bool x, Bool y -> x = y
  | Tuple x, Tuple y -> Array.length x = Array.length y && Array.for_all2 same x y
  | (Sym _, _ | _, Sym _) -> raise (Stuck "a key that is unknown")
  | (Num _ | Chr _ | Bool _ | Tuple _), (Num _ | Chr _ | Bool _ | Tuple _) -> false
  | _ -> fail "a key of a map is a number, a character, a Bool or a tuple of them"

(* A text that is the same for the same value, for unknown calls. *)
and key v =
  match force v with
  | Num q -> Q.to_string q
  | Chr c -> Printf.sprintf "'%d'" c
  | Bool b -> string_of_bool b
  | Tuple a -> "(" ^ String.concat ", " (Array.to_list (Array.map key a)) ^ ")"
  | Clo c -> Printf.sprintf "fn#%d" c.id
  | Prim (n, _) -> n
  | MapV m -> (if m.set then "set(" else "map(") ^ String.concat ", " (List.map (fun (k, v) -> key k ^ ": " ^ key v) m.pairs @ List.map (fun d -> "_: " ^ key d) (Option.to_list m.default)) ^ ")"
  (* 1·x is x itself, so that f(b) and f((b - 1) + 1) are one call *)
  | Sym (Lin { c; ts = [ (k, _, q) ] }) when Q.equal c Q.zero && Q.equal q Q.one -> "[" ^ k ^ "]"
  | Sym (Lin l) -> "[" ^ lin_key l ^ "]"
  | Sym (Neu a) -> "[" ^ atom_key a ^ "]"
  | Susp _ -> assert false

(* ---- the evaluator ---- *)

and bind p v acc =
  match p with
  | PVar x | PDefer x -> Env.add x v acc
  | PWild -> acc
  | PTuple ps -> (
    match force v with
    | Tuple a when Array.length a = List.length ps -> List.fold_left2 (fun acc p v -> bind p v acc) acc ps (Array.to_list a)
    | Tuple a -> fail "expected %d values, got %d" (List.length ps) (Array.length a)
    | Sym (Neu (ACall _)) -> raise (Stuck "a tuple that is unknown")
    | _ -> if ps = [] then fail "expected ()" else fail "expected a tuple of %d values" (List.length ps))

and eval env t =
  match t with
  | Lit v -> v
  | Var x -> (match Env.find_opt x env with Some v -> v | None -> fail "`%s` is not bound" x)
  | Lam (p, b) -> Clo { id = fresh (); env; pat = p; body = b }
  | Tup ts -> Tuple (Array.of_list (eval_all env ts))
  | Delay t -> Susp (ref (Delayed (env, t)))
  | App (f, a) -> (
    let f = force (eval env f) in
    (* D19: an argument written as a tuple waits where the parameter is defer(x) *)
    match f, a with
    | Clo { pat = PTuple ps; _ }, Tup ts when List.length ps = List.length ts && List.exists (function PDefer _ -> true | _ -> false) ps ->
      let vs = List.map2 (fun p t -> match p with PDefer _ -> Susp (ref (Delayed (env, t))) | _ -> eval env t) ps ts in
      apply f (Tuple (Array.of_list vs))
    | Sym _, Tup _ -> apply f (while_reading [ an_argument ] (fun () -> eval env a))
    | _ -> apply f (eval env a))
  | If (c, a, b) -> if truth (eval env c) then eval env a else eval env b
  | Let (bs, body) ->
    let cells = ref [] in
    let env' = ref env in
    List.iter
      (fun (p, t) ->
        let whole = ref Forcing in
        let names = bind_names p in
        let cell = Susp whole in
        cells := (whole, t) :: !cells;
        (match p with
         | PVar x -> env' := Env.add x cell !env'
         | _ ->
           List.iter (fun x -> env' := Env.add x (Susp (ref (Delayed (Env.singleton "%whole" cell, App (Lam (p, Var x), Var "%whole"))))) !env') names))
      bs;
    let env' = !env' in
    List.iter (fun (r, t) -> r := Delayed (env', t)) !cells;
    List.iter (fun (r, _) -> ignore (force (Susp r))) (List.rev !cells);
    eval env' body
  | MapLit (pairs, d, set) ->
    let pairs = List.map (fun (k, v) -> let k = force (eval env k) in (k, Susp (ref (Delayed (env, v))))) pairs in
    List.iteri (fun i (k, _) -> List.iteri (fun j (k', _) -> if j < i && same k k' then fail "a key appears twice in one map") pairs) pairs;
    MapV { pairs; default = Option.map (fun t -> Susp (ref (Delayed (env, t)))) d; set }
  | Proof p ->
    let c = { id = fresh (); env; pat = p.vars; body = List.fold_right (fun h b -> If (h, b, Lit (Bool true))) p.hyps p.claim } in
    if not hooks.active then hooks.on_proof p env c;
    Clo c
  | Claim (c, b) -> if not hooks.active then hooks.on_claim c env; eval env b
  | Import path -> hooks.loader path
  | Loc (w, t) -> last := w; eval env t

and eval_all env = function [] -> [] | t :: ts -> let v = eval env t in v :: eval_all env ts

and bind_names = function PVar x | PDefer x -> [ x ] | PWild -> [] | PTuple ps -> List.concat_map bind_names ps

and apply f a =
  match f with
  | Clo c when hooks.active ->
    decr fuel;
    if !fuel < 0 then raise (Stuck "too many steps");
    hooks.call c.id a;
    let env = bind c.pat a c.env in
    if !depth >= max_depth then fail "the calls are nested too deep: an evaluation that may not stop";
    let again = List.mem c.id !stack in
    stack := c.id :: !stack;
    incr depth;
    let pop () = stack := List.tl !stack; decr depth in
    (match eval env c.body with
     | v -> pop (); v
     | exception ((Undecided _ | Split _ | Stuck _) as e) when again ->
       pop ();
       (* a call inside itself whose way is not decided: its value stays unknown *)
       (match key a with
        | k ->
          let atom = ACall (c.id, a, Printf.sprintf "fn#%d %s" c.id k) in
          hooks.unopened c.id a atom;
          hooks.resolve atom
        | exception _ -> raise e)
     | exception e -> pop (); raise e)
  | Clo c -> eval (bind c.pat a c.env) c.body
  | Prim (_, p) -> p a
  | MapV m -> (
    let a = force a in
    match List.find_opt (fun (k, _) -> same k a) m.pairs with
    | Some (_, v) -> force v
    | None -> (match m.default with Some d -> force d | None -> if m.set then Bool false else fail "%s is not a key of this map" (key a)))
  | Susp _ -> apply (force f) a
  | Sym (Neu g) ->
    (* an unknown function, -1: one unknown value for each argument *)
    let atom = ACall (-1, a, atom_key g ^ " " ^ while_reading [ an_argument ] (fun () -> key a)) in
    hooks.unopened (-1) a atom;
    hooks.resolve atom
  | Num _ | Chr _ | Bool _ | Tuple _ | Sym (Lin _) -> (
    (* D21: a seed. x(op, a, b) is op(x, a, b) and x(op) is op(x) *)
    let op, a = match force a with
      | Tuple [| op |] -> (force op, f)
      | Tuple a when Array.length a > 0 -> (force a.(0), Tuple (Array.append [| f |] (Array.sub a 1 (Array.length a - 1))))
      | op -> (op, f) in
    match op with
    | Num _ | Chr _ | Bool _ | Tuple _ | Sym (Lin _) -> fail "a value is called with a value; a seed takes an operation, as in 1(+, 2)"
    | Sym (Neu _) when kind "Tuple" op -> raise (Stuck "a tuple that is unknown")
    | _ -> apply op a)

let base () = List.map (fun (n, p) -> (n, Prim (n, p))) (Lazy.force prims)
let env_of l = List.fold_left (fun e (k, v) -> Env.add k v e) Env.empty l

(* A search for false things that the kernel accepts. Run with a seed and a
   number of rounds for a longer search: fuzz_kernel.exe SEED ROUNDS. One more
   word, facts, claims, kinds or laws, runs only that part.

   facts:  a point is chosen, and facts that are true there are given to the
           kernel. Whatever it decides then must be true there, no case with the
           point may be called impossible, and a form keeps its value.
   claims: random claims are given to the kernel. One that it proves must be
           true, without an error, for every value that is tried.

   kinds:  the same for claims about unknowns of any kind, such as a tuple or a
           map, and calls that the kernel does not open. Where a proof is only
           partial, the claim may not be false, but may be an error.

   laws:   the same for claims about unknown functions f and g, with laws that are
           given. A law is about a small finite type, so that whether two functions
           have it is found out; where they do, the claim must be true. And the
           Theorem is used for two functions, with laws that may be false.

   All are done once more with a search for weights that gives wrong answers:
   Farkas is not trusted, so that may lose proofs, and never give a false one. *)
open Axm
open Eval

let seed = try int_of_string Sys.argv.(1) with _ -> 1
let rounds = try int_of_string Sys.argv.(2) with _ -> 600
let only = try Sys.argv.(3) with _ -> ""
let rng = Random.State.make [| seed |]
let below n = Random.State.int rng n
let one_of xs = List.nth xs (below (List.length xs))
let bugs = ref 0 and decided = ref 0 and proved = ref 0 and tried = ref 0
let bug fmt = Printf.ksprintf (fun s -> incr bugs; if !bugs < 15 then Printf.printf "BUG (seed %d): %s\n%!" seed s) fmt

(* ---- facts at a point ---- *)

let point : (string, Q.t) Hashtbl.t = Hashtbl.create 8

let rec at_atom = function
  | AVar x -> Hashtbl.find point x
  | AFloor l -> let q = at l in Q.of_bigint (Z.fdiv (Q.num q) (Q.den q))
  | AMul fs -> List.fold_left (fun q a -> Q.mul q (at_atom a)) Q.one fs
  | ACall _ -> assert false
and at l = List.fold_left (fun s (_, a, q) -> Q.add s (Q.mul q (at_atom a))) l.c l.ts

let small () = Q.of_ints (below 9 - 4) (one_of [ 1; 1; 1; 2; 3 ])

let rec form vars depth =
  let term () =
    let x = of_atom (AVar (one_of vars)) in
    match below 8 with
    | 0 | 1 when depth > 0 -> lin_mul (form vars (depth - 1)) x
    | 2 when depth > 0 -> of_atom (AFloor (form vars (depth - 1)))
    | 3 -> lin_mul x (of_atom (AVar (one_of vars)))
    | _ -> scale (small ()) x in
  List.fold_left (fun l () -> lin_add l (term ())) (const (if below 2 = 0 then Q.zero else small ())) (List.init (1 + below 3) ignore)

let truth_at = function Lt l -> Q.sign (at l) < 0 | Eq l -> Q.sign (at l) = 0 | _ -> true
let show c = Kernel.show_cond c true

exception Done

let facts_round () =
  Hashtbl.reset point;
  let vars = List.init (1 + below 3) (Printf.sprintf "x%d") in
  let f = ref { Kernel.empty with ints = [] } in
  let give what = function
    | Some f' -> f := f'
    | None -> bug "%s is called impossible, after %s" what (String.concat ", " (List.rev !f.said)); raise Done in
  let fact c = give (show c) (Option.bind (Kernel.assume !f c (truth_at c)) Kernel.settle) in
  List.iter (fun x ->
    let whole = below 2 = 0 in
    Hashtbl.replace point x (if whole then Q.of_int (below 9 - 4) else small ());
    if whole then fact (Eq (lin_sub (of_atom (AFloor (of_atom (AVar x)))) (of_atom (AVar x))))) vars;
  let constant_at l = lin_sub l (const (at l)) in
  let cond () =
    let l = form vars 2 in
    match below 6 with 0 -> Eq (constant_at l) | 1 -> Lt (constant_at l) | 2 -> Lt (scale Q.minus_one (constant_at l)) | 3 -> Eq l | _ -> Lt l in
  let ask c =
    match Kernel.decide !f c with
    | Some b -> incr decided; if b <> truth_at c then (bug "%s is decided to be %b, after %s" (show c) b (String.concat ", " (List.rev !f.said)); raise Done)
    | None -> ()
    | exception Undecided c' -> fact c'
    | exception Holds c' -> if not (truth_at c') then (bug "%s is taken to hold, after %s" (show c') (String.concat ", " (List.rev !f.said)); raise Done) else fact c' in
  (try
    for _ = 1 to 2 + below 5 do
      fact (cond ());
      for _ = 1 to 4 do ask (cond ()) done;
      let l = form vars 2 in
      let n = Kernel.norm !f l in
      if not (Q.equal (at l) (at n)) then (bug "the value of %s is changed, after %s" (Kernel.show_lin l) (String.concat ", " (List.rev !f.said)); raise Done);
      (* a split of floor(l): the case of the point is one of them *)
      let l = Kernel.norm !f (scale (Q.of_ints 1 (2 + below 4)) (form vars 0)) in
      match Kernel.floor_split !f l with
      | None -> ()
      | Some cases ->
        let sum = at { c = Q.zero; ts = List.filter (fun t -> not (Kernel.int_atom !f t)) l.ts } in
        Hashtbl.replace point (Printf.sprintf "%%q%d" (!f.nvars + 1)) (Q.of_bigint (Z.fdiv (Q.num sum) (Q.den sum)));
        let here = List.filter_map (function
          | Some (f' : Kernel.facts) when List.for_all (fun (_, (a, e)) -> Q.equal (at_atom a) (at e)) f'.subst
              && List.for_all (fun (l, s) -> let v = at l in Q.sign v < 0 || (Q.sign v = 0 && not s)) f'.ineqs -> Some f'
          | _ -> None) cases in
        (match here with
         | [ f' ] -> f := f'
         | _ -> bug "the point is not in one case of a split, after %s" (String.concat ", " (List.rev !f.said)); raise Done);
      give "the case of the split" (Kernel.settle !f)
    done
  with Done -> ())

(* ---- claims ---- *)

let names = [ "a"; "b"; "c" ]

let rec number depth =
  if depth = 0 then one_of (names @ names @ [ "0"; "1"; "2"; "-1"; "0.5"; "3" ])
  else
    let x () = number (depth - 1) in
    match below 9 with
    | 0 | 1 -> Printf.sprintf "(%s + %s)" (x ()) (x ())
    | 2 | 3 -> Printf.sprintf "(%s * %s)" (x ()) (x ())
    | 4 -> Printf.sprintf "(%s - %s)" (x ()) (x ())
    | 5 -> Printf.sprintf "floor(%s / %d)" (x ()) (1 + below 3)
    | 6 -> Printf.sprintf "(%s / %s)" (x ()) (number 0)
    | _ -> number 0

let rec boolean depth =
  let x () = number (below 3) in
  match if depth = 0 then below 4 else below 8 with
  | 0 | 1 -> Printf.sprintf "(%s < %s)" (x ()) (x ())
  | 2 -> Printf.sprintf "(%s = %s)" (x ()) (x ())
  | 3 -> Printf.sprintf "not(%s < %s)" (x ()) (x ())
  | 4 | 5 -> Printf.sprintf "or(%s, %s)" (boolean (depth - 1)) (boolean (depth - 1))
  | 6 -> Printf.sprintf "and(%s, %s)" (boolean (depth - 1)) (boolean (depth - 1))
  | _ -> Printf.sprintf "if(%s, %s, %s)" (boolean (depth - 1)) (boolean (depth - 1)) (boolean (depth - 1))

(* True ones come from rules with a small change: a sign, < for <=, a type. *)
let rule () =
  let x = number (below 2) and y = number (below 2) and z = number (below 2) in
  let s = one_of [ ">"; "<" ] and n = one_of [ "0"; "0"; "1"; "-1" ] in
  one_of [
    Printf.sprintf "if(and(%s %s %s, %s > %s), (%s * %s) %s 0, true)" x s n y n x y s;
    Printf.sprintf "if(%s < %s, (%s * %s) < (%s * %s), true)" x y x z y z;
    Printf.sprintf "if(and(%s > 0, %s < %s), (%s * %s) < (%s * %s), true)" z x y x z y z;
    Printf.sprintf "not(((%s * %s) + %s) < %s)" x x (one_of [ "0"; "1"; "-1"; y ]) (one_of [ "0"; y ]);
    Printf.sprintf "if((%s * %s) = 0, or(%s = 0, %s = %s), true)" x y x y n;
    Printf.sprintf "if(and(not(%s < %s), not(%s < %s)), %s, true)" x y y z (one_of [ Printf.sprintf "not(%s < %s)" x z; Printf.sprintf "%s < %s" z x; Printf.sprintf "%s = %s" x z ]);
    Printf.sprintf "if(%s ≠ %s, (%s / %s) = (%s * (1 / %s)), true)" y n x y x y;
    Printf.sprintf "if(%s > %s, (1 / %s) %s 0, true)" x n x s;
    Printf.sprintf "if(%s > %s, not(%s < %s), true)" x y x (one_of [ Printf.sprintf "(%s + 1)" y; Printf.sprintf "(%s + 0.5)" y ]);
    Printf.sprintf "(%s * (%s + %s)) = ((%s * %s) + (%s * %s))" x y z x y x (one_of [ z; y ]);
    Printf.sprintf "if(%s < %s, (%s * 0) = 0, true)" (one_of names) y (one_of names);
    Printf.sprintf "if(%s < %s, (%s * 0) = 0, true)" (one_of names) n (one_of names);
    Printf.sprintf "floor((%s + %s) / 2) = (floor(%s / 2) + floor(%s / 2))" x y x y ]

let values = Bool true :: Tuple [||] :: Tuple [| Num Q.one; Num Q.one |] :: List.map (fun q -> Num (Q.of_string q)) [ "0"; "1"; "-1"; "2"; "-2"; "3"; "-3"; "1/2"; "-1/2"; "1/3"; "7"; "-7/3"; "12"; "1/100"; "100" ]

let claims_round () =
  let claim = if below 3 = 0 then boolean 2 else rule () in
  let types = List.map (fun _ -> if below 8 = 0 then ": fn(y, true)" else one_of [ ": Number"; ": Number"; ": Integer"; ": Natural" ]) names in
  let src = Printf.sprintf "proof((%s), %s)" (String.concat ", " (List.map2 (fun x t -> x ^ t) names types)) claim in
  incr tried;
  Check.proofs := [];
  match force (Run.eval_text src) with
  | Clo c as f -> (
    let p, env, _ = List.hd !Check.proofs in
    Kernel.max_cases := 300;
    match Kernel.prove p env c ~theorem:(fun _ -> None) ~stops:[] with
    | Ok [] ->
      incr proved;
      List.iter (fun x -> List.iter (fun y -> List.iter (fun z ->
        match force (apply f (Tuple [| x; y; z |])) with
        | Bool true -> ()
        | _ -> bug "%s is proved, and false at %s, %s, %s" src (key x) (key y) (key z); raise Done
        | exception Fail m -> bug "%s is proved, and an error at %s, %s, %s: %s" src (key x) (key y) (key z) m; raise Done) values) values) values
    | _ -> ())
  | _ -> assert false

(* As the kernel runs it, but with no unknowns: what does not stop is an error. *)
let outcome f args =
  let before = !depth and active = hooks.active in
  hooks.active <- true;
  Fun.protect ~finally:(fun () -> hooks.active <- active; depth := before) (fun () ->
    fuel := 1_000_000; stack := []; depth := max_depth - 200;
    match force (apply f (Tuple (Array.of_list args))) with
    | Bool b -> Some b
    | _ -> Some false
    | exception Fail _ -> None)

(* ---- unknowns of any kind ---- *)

let anything = values @ List.map (fun t -> force (Run.eval_text t)) [ "false"; "'a'"; "'1'"; "(1, 'a')"; "map(1: 2)"; "map(1: 3, _: 1)"; "{1}"; "fn(x, x)"; "\"ab\"" ]

let helpers = "Any: fn(y, true),
  last: fn((v, n), if(n = 0, v, last(v, n - 1))), last_stops: proof((v: Any, n: Natural), Any(last(v, n)), (), n),
  look: fn((v, n), if(n = 0, v(1), look(v, n - 1))),
  odd: fn(n, if(n = 0, false, not(odd(n - 1)))), odd_stops: proof(n: Natural, Any(odd(n))),
  mix: fn(n, if(n = 0, 0, if(n = 1, true, mix(n - 2)))), mix_stops: proof(n: Natural, Any(mix(n))),
  count: fn(n, if(n = 0, 0, num_add(count(n - 1), 1))), count_stops: proof(n: Natural, Natural(count(n)))"

let call v =
  let n = let x = one_of names in one_of [ x; "num_add(" ^ x ^ ", 1)"; "num_add(" ^ x ^ ", 2)" ] in
  one_of [ Printf.sprintf "last(%s, %s)" v n; Printf.sprintf "look(%s, %s)" v n; "odd(" ^ n ^ ")"; "mix(" ^ n ^ ")"; "count(" ^ n ^ ")" ]

let rec value depth =
  let x () = value (depth - 1) in
  if depth = 0 then one_of (names @ names @ [ "0"; "1"; "2"; "true"; "false"; "'a'"; "()"; "(1, 2)"; "map(1: 2)"; "map(1: 3)"; "map(1: a)"; "map(1: 2, _: 3)"; "{1}" ])
  else
    match below 14 with
    | 0 -> Printf.sprintf "num_add(%s, %s)" (x ()) (x ())
    | 1 -> Printf.sprintf "num_mul(%s, %s)" (x ()) (x ())
    | 2 -> one_of [ "num_neg("; "num_floor("; "num_inv("; "char_code("; "code_char("; "size("; "entries(" ] ^ x () ^ ")"
    | 3 -> Printf.sprintf "at((%s, %s), %s)" (x ()) (x ()) (one_of [ "0"; "1" ])
    | 4 -> Printf.sprintf "map(1: %s, _: %s)(%s)" (x ()) (x ()) (x ())
    | 5 -> Printf.sprintf "if(%s, %s, %s)" (test 0) (x ()) (x ())
    | 6 | 7 | 8 -> call (x ())
    | _ -> value 0

and test depth =
  let x () = value (below 2) and t () = test (depth - 1) in
  match if depth = 0 then below 7 else below 14 with
  | 11 ->
    (* an operation of a call, and the same one again *)
    let c = Printf.sprintf (one_of [ format_of_string "num_add(%s, 1)"; "num_neg(%s)"; "num_mul(%s, 0)"; "char_code(%s)"; "if(%s, 1, 1)"; "size(%s)"; "at((%s, 1), 0)" ]) (call (value 0)) in
    Printf.sprintf "atom_eq(%s, %s)" c c
  | 12 | 13 ->
    (* one call of two values that may differ a little *)
    let n = one_of names and f = one_of [ "last"; "look"; "look" ] and more = one_of [ "0"; "1" ] in
    let m () = one_of [ "map(1: 2)"; "map(1: 3)"; "map(1: 2, _: 3)"; "map(1: a)"; value 0 ] in
    Printf.sprintf (one_of [ format_of_string "num_less(num_add(%s, %s), %s)"; "atom_eq(num_add(%s, %s), %s)" ])
      (Printf.sprintf "%s(%s, num_add(%s, 1))" f (m ()) n) more (Printf.sprintf "%s(%s, num_add(%s, 1))" f (m ()) n)
  | 0 | 1 -> Printf.sprintf "atom_eq(%s, %s)" (x ()) (x ())
  | 2 -> Printf.sprintf "num_less(%s, %s)" (x ()) (x ())
  | 3 -> Printf.sprintf "(%s = %s)" (x ()) (x ())
  | 4 | 5 -> one_of [ "Number("; "Char("; "Bool("; "Tuple("; "Map(" ] ^ x () ^ ")"
  | 6 -> value 0
  | 7 -> Printf.sprintf "if(%s, true, true)" (t ())
  | 8 -> Printf.sprintf "not(%s)" (t ())
  | 9 -> Printf.sprintf "or(%s, %s)" (t ()) (t ())
  | _ -> Printf.sprintf "if(%s, %s, true)" (t ()) (t ())

let kinds_round () =
  let kind () = one_of [ "Any"; "Any"; "Any"; "Number"; "Natural"; "Natural"; "Tuple"; "Map"; "Char"; "Bool"; "fn(y, not(Number(y)))"; "fn(y, or(Bool(y), Char(y)))" ] in
  let condition = if below 3 = 0 then test (below 2) else "true" in
  let src = Printf.sprintf "let(%s, it: proof((%s, %s), %s), (it, fn((a, b, c), %s)))" helpers (String.concat ", " (List.map (fun x -> x ^ ": " ^ kind ()) names)) condition (test (1 + below 2)) condition in
  incr tried;
  Check.proofs := [];
  Hashtbl.reset Check.status;
  Kernel.max_cases := 300;
  let f, condition = match force (Run.eval_text src) with Tuple [| f; c |] -> (force f, force c) | _ -> assert false in
  Check.find_stoppers ();
  let src = String.sub src (String.length helpers + 6) (String.length src - String.length helpers - 6) in
  match Check.check (List.nth !Check.proofs (List.length !Check.proofs - 1)) with
    | (Check.Proved | Check.Partial _) as s ->
      let total = s = Check.Proved in
      incr proved;
      (* as the kernel runs it, but with no unknowns, so that a call that does not stop is found *)
      hooks.active <- true;
      Fun.protect ~finally:(fun () -> hooks.active <- false) (fun () ->
        for _ = 1 to 200 do
          let chosen = List.map (fun _ -> one_of anything) names in
          let at () = String.concat ", " (List.map key chosen) in
          fuel := 1_000_000; stack := []; depth := max_depth - 1000;
          match force (apply f (Tuple (Array.of_list chosen))) with
          | Bool true -> ()
          | _ when outcome condition chosen <> Some true -> ()
          | _ -> bug "%s is proved, and false at %s" src (at ()); raise Done
          | exception Fail m -> if total && outcome condition chosen = Some true then begin bug "%s is proved, and an error at %s: %s" src (at ()) m; raise Done end
        done)
    | _ -> ()

(* ---- unknown functions, and laws that are given ---- *)

(* A law here is about the members of a small finite type, so that whether a
   function has it is found out by trying them all. *)
let domains = [ "Three", [ "0"; "1"; "2" ]; "Flag", [ "true"; "false" ]; "Some", [ "0"; "'a'"; "(1, 2)" ] ]

let functions = "loop: fn(x, loop(x)), same: fn(x, x), one: fn(x, 1), yes: fn(x, true), flip: fn(x, if(Bool(x), not(x), x)),
  next: fn(x, if(Number(x), if(x = 2, 0, num_add(x, 1)), x)), fails: fn(x, error(\"no\")), pair: fn(x, (x, x)),
  second: fn((defer(x), y), y), first: fn((x, defer(y)), x), late: fn((defer(x), y), if(y = 0, 0, x)), plus: fn((x, y), num_add(x, y)),
  some: fn(x, if(Number(x), if(x < 2, x, loop(x)), x)), curried: fn(x, fn(y, x)), deep: fn(x, deep), table: map(0: 1, 1: 0, _: 0), seed: (same, 1),
  Number1: fn(x, Number(x)), three: fn(x, if(Number(x), or(x = 0, x = 1, x = 2), false)),
  Three: fn(x, if(Number(x), or(x = 0, x = 1, x = 2), false)), Flag: fn(x, Bool(x)),
  Some: fn(x, if(Number(x), x = 0, if(Char(x), x = 'a', if(Tuple(x), if(size(x) = 2, if(Number(at(x, 0)), if(Number(at(x, 1)), and(x(0) = 1, x(1) = 2), false), false), false), false)))),
  Any: fn(y, true)"
let menu = [ "loop"; "same"; "one"; "yes"; "flip"; "next"; "fails"; "pair"; "second"; "first"; "late"; "plus"; "some"; "curried"; "deep"; "table"; "seed"; "Number1"; "three"; "1"; "'a'" ]

let rec term depth =
  let x () = term (depth - 1) in
  if depth = 0 then one_of [ "a"; "b"; "a"; "b"; "0"; "1"; "true"; "f"; "g" ]
  else
    match below 13 with
    | 0 | 1 | 2 | 3 -> Printf.sprintf "%s(%s)" (one_of [ "f"; "g" ]) (x ())
    | 4 | 5 | 6 -> Printf.sprintf "%s(%s, %s)" (one_of [ "f"; "g" ]) (x ()) (x ())
    | 7 -> Printf.sprintf "f(%s)(%s)" (x ()) (x ())
    | 8 -> Printf.sprintf "num_add(%s, %s)" (x ()) (x ())
    | 9 -> Printf.sprintf "%s(%s)" (one_of [ "1"; "(1, 2)" ]) (one_of [ "f"; "g" ])
    | 10 -> Printf.sprintf "if(%s, %s, %s)" (said 0) (x ()) (one_of [ x (); "error(\"no\")" ])
    | 11 -> Printf.sprintf "f((defer(%s), %s))" (x ()) (x ())
    | _ -> term 0

and said depth =
  let x () = term (below 3) and t () = said (depth - 1) in
  match if depth = 0 then below 8 else below 12 with
  | 0 | 1 -> Printf.sprintf (one_of [ format_of_string "atom_eq(%s, %s)"; "(%s = %s)" ]) (x ()) (x ())
  | 2 -> Printf.sprintf "num_less(%s, %s)" (x ()) (x ())
  | 3 | 4 -> Printf.sprintf "%s(%s)" (one_of [ "Number"; "Bool"; "Three"; "Any"; "Any"; "Tuple" ]) (x ())
  | 5 | 6 | 7 -> Printf.sprintf "%s(%s)" (one_of [ "f"; "g" ]) (x ())
  | 8 -> Printf.sprintf "not(%s)" (t ())
  | 9 -> Printf.sprintf "and(%s, %s)" (t ()) (t ())
  | _ -> Printf.sprintf "if(%s, %s, true)" (t ()) (t ())

(* claims near to a law: a part of it is another one *)
let near law =
  match below 8 with
  | 0 -> said 1
  | 1 -> Printf.sprintf "if(%s, %s, true)" (said 0) law
  | 2 -> Printf.sprintf "not(%s)" law
  | 3 -> Printf.sprintf "and(%s, %s)" law (said 0)
  | 4 -> Printf.sprintf "Any(%s)" (term 1)
  | _ -> law

let at_values law x y = Printf.sprintf "fn((a, b), %s)(%s, %s)" law x y

let members = lazy (List.map (fun (d, xs) -> (d, List.map (fun t -> force (Run.eval_text t)) xs)) domains)
let values d = List.assoc d (Lazy.force members)
let used_laws = ref 0

let laws_round () =
  let domain () = fst (one_of domains) in
  let da = domain () and db = domain () in
  let when_ = one_of [ "true"; "true"; "true"; said 0 ] in
  let f0 = one_of menu and g0 = one_of menu in
  (* often a law that is true of f0 and g0 *)
  let law n =
    let rec look k =
      let t = said (below n) in
      let all () =
        let f = Run.eval_text (Printf.sprintf "let(%s, fn((f, g), fn((a, b), %s))(%s, %s))" functions t f0 g0) in
        List.for_all (fun x -> List.for_all (fun y -> outcome f [ x; y ] = Some true) (values db)) (values da) in
      if k = 0 || all () then t else look (k - 1) in
    look (one_of [ 0; 20; 20 ]) in
  let law = law 3 and law2 = law 1 in
  let arg () = if below 3 = 0 then term 1 else one_of [ "a"; "b"; "0"; "a"; "b"; "true" ] in
  let x = one_of [ "a"; "a"; arg () ] and y = one_of [ "b"; "b"; arg () ] in
  let claim = at_values (near law) x y in
  let ta = one_of [ da; da; da; da; db; "Any" ] and tb = one_of [ db; db; db; db; "Any"; "Number" ] in
  let step () =
    let s = Printf.sprintf "%s(%s, %s)" (one_of [ "l"; "l"; "m" ]) (if below 3 > 0 then x else arg ()) (if below 3 > 0 then y else arg ()) in
    if below 4 = 0 then Printf.sprintf "if(%s, %s, true)" (said 0) s else s in
  let l = Printf.sprintf "proof((a: %s, b: %s, %s), %s)" da db when_ law and m = Printf.sprintf "proof((a: %s, b: %s), %s)" da db law2 in
  let it = Printf.sprintf "proof((f: Any, g: Any, l: %s, m: %s, a: %s, b: %s), %s, (%s, %s))" l m ta tb claim (step ()) (step ()) in
  (* the same again by a use of it, whose laws are given by a step for each value *)
  let for_law () =
    let t = one_of [ "l"; "l"; "m"; "it" ] in
    one_of [ t; Printf.sprintf "fn((x, y), %s(x, y))" t; Printf.sprintf "fn((a, b), %s(a, b))" t; Printf.sprintf "fn((x, y), %s(%s, %s))" t (one_of [ "y"; "a"; "x" ]) (one_of [ "x"; "b"; "y" ]);
             Printf.sprintf "fn((x, y), if(%s, %s(x, y), true))" (one_of [ "f(x)"; "true"; "Three(x)" ]) t; Printf.sprintf "fn((l, y), %s(l, y))" t;
             Printf.sprintf "fn((x, y), it(f, g, l, m, %s, y))" (one_of [ "x"; "x"; "a" ]); "fn((x, y), again(f, g, l, m, x, y))" ] in
  let again = Printf.sprintf "proof((f: Any, g: Any, l: %s, m: %s, a: %s, b: %s), %s, it(%s, %s, %s, a, b))" l m ta tb (if below 3 = 0 then at_values (near law) x y else claim)
      (one_of [ "f, g"; "f, g"; "fn(x, f(x)), g"; "g, f"; "fn(x, 1), g" ]) (for_law ()) (for_law ()) in
  (* one use of it: with functions, and Theorems that may be the laws for them *)
  let for_them t = Printf.sprintf "fn((f, g), fn((a, b), %s))(%s, %s)(a, b)" t f0 g0 in
  let given () = if below 5 = 0 then "Any" else da in
  let theorem t = Printf.sprintf "proof((a: %s, b: %s%s), %s)" (given ()) (if below 5 = 0 then "Any" else db) (if below 3 = 0 then "" else ", " ^ for_them when_) (for_them t) in
  let names_ = one_of [ "t, u"; "t, u"; "t, u"; "t, t"; "use, u"; "t, use" ] in
  let src = Printf.sprintf "let(%s, it: %s, again: %s, t: %s, u: %s, use: proof((a: %s, b: %s), %s, it(%s, %s, %s, a, b)%s), (it, again, use, fn((f, g), fn((a, b), if(%s(a), if(%s(b), %s, false), false))), fn((f, g), fn((a, b), %s)), fn((f, g), fn((a, b), %s))))"
    functions it again (theorem law) (theorem law2) ta tb (for_them claim) f0 g0 names_ (one_of [ ""; ""; ", 0"; ", a" ]) da db when_ law law2 in
  tried := !tried + 3;
  Check.proofs := [];
  Hashtbl.reset Check.status;
  Kernel.max_cases := 200;
  let v = force (Run.eval_text src) in
  Check.find_stoppers ();
  let src = String.sub src (String.length functions + 6) (String.length src - String.length functions - 6) in
  let parts = match v with Tuple a -> Array.map force a | _ -> assert false in
  let status i = match parts.(i) with Clo c -> Check.check (List.find (fun (_, _, c') -> c'.id = c.id) !Check.proofs) | _ -> assert false in
  let judge what total f args =
    match outcome f args with
    | Some true -> ()
    | Some false -> bug "%s is proved, and false at %s\n  %s" what (String.concat ", " (List.map key args)) src; raise Done
    | None -> if total then begin bug "%s is proved, and an error at %s\n  %s" what (String.concat ", " (List.map key args)) src; raise Done end in
  (match status 2 with
   | (Check.Proved | Check.Partial _) as s ->
     incr proved; incr used_laws;
     List.iter (fun x -> List.iter (fun y -> judge "use" (s = Check.Proved) parts.(2) [ x; y ]) anything) anything
   | _ -> ());
  List.iter (fun i -> match status i with
  | (Check.Proved | Check.Partial _) as s ->
    incr proved;
    if i = 1 then incr used_laws;
    let run i f g = hooks.active <- true; Fun.protect ~finally:(fun () -> hooks.active <- false) (fun () -> fuel := 1_000_000; stack := []; depth := 0; force (apply parts.(i) (Tuple [| f; g |]))) in
    let env = match parts.(0) with Clo c -> c.env | _ -> assert false in
    let total = s = Check.Proved in
    (* a partial proof says nothing where a call gives an error, so there f and g have a value for every argument *)
    let menus = if total then (menu, menu) else ([ "curried"; "deep" ], [ "same"; "one"; "yes"; "pair"; "flip"; "curried"; "deep" ]) in
    let menu m = List.map (fun x -> if x = "1" || x = "'a'" then force (Run.eval_text x) else force (Env.find x env)) m in
    List.iter (fun f -> List.iter (fun g ->
      (* are both laws true of f and g? *)
      let all k = List.for_all (fun x -> List.for_all (fun y -> k [ x; y ]) (values db)) (values da) in
      let w = run 3 f g and l = run 4 f g and m = run 5 f g in
      if all (fun v -> outcome w v <> Some true || outcome l v = Some true) && all (fun v -> outcome m v = Some true) then
        for _ = 1 to 25 do judge (if i = 0 then "it" else "again") total parts.(i) [ f; g; Bool true; Bool true; one_of anything; one_of anything ] done) (menu (snd menus))) (menu (fst menus))
  | _ -> ()) [ 0; 1 ]

let liar cs =
  let any () = Q.of_ints (below 7 - 2) (1 + below 2) in
  match below 4, Farkas.find_weights cs with
  | 0, _ -> Some (List.map (fun _ -> any ()) cs)
  | 1, Some ks -> Some (List.map (fun k -> if below 3 = 0 then any () else k) ks)
  | 2, Some ks -> Some (List.map Q.neg ks)
  | _, ks -> ks

let () =
  List.iter (fun (finder, rounds) ->
    Farkas.finder := finder;
    List.iter (fun (name, round) -> if only = "" || only = name then for _ = 1 to rounds do try round () with Done -> () done)
      [ ("facts", facts_round); ("claims", claims_round); ("kinds", kinds_round); ("laws", laws_round) ]) [ (Farkas.find_weights, rounds); (liar, rounds / 3) ];
  Printf.printf "fuzz: %d answers checked at a point; %d of %d claims proved (%d with laws that are given), and tried on values; %d false\n" !decided !proved !tried !used_laws !bugs;
  if !bugs > 0 then exit 1

(* A search for false things that the kernel accepts. Run with a seed and a
   number of rounds for a longer search: fuzz_kernel.exe SEED ROUNDS.

   facts:  a point is chosen, and facts that are true there are given to the
           kernel. Whatever it decides then must be true there, no case with the
           point may be called impossible, and a form keeps its value.
   claims: random claims are given to the kernel. One that it proves must be
           true, without an error, for every value that is tried.

   Both are done once more with a search for weights that gives wrong answers:
   Farkas is not trusted, so that may lose proofs, and never give a false one. *)
open Axm
open Eval

let seed = try int_of_string Sys.argv.(1) with _ -> 1
let rounds = try int_of_string Sys.argv.(2) with _ -> 600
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
    match Kernel.prove p env c ~theorem:(fun _ -> false) ~stops:[] with
    | Ok [] ->
      incr proved;
      List.iter (fun x -> List.iter (fun y -> List.iter (fun z ->
        match force (apply f (Tuple [| x; y; z |])) with
        | Bool true -> ()
        | _ -> bug "%s is proved, and false at %s, %s, %s" src (key x) (key y) (key z); raise Done
        | exception Fail m -> bug "%s is proved, and an error at %s, %s, %s: %s" src (key x) (key y) (key z) m; raise Done) values) values) values
    | _ -> ())
  | _ -> assert false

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
    for _ = 1 to rounds do facts_round () done;
    for _ = 1 to rounds do try claims_round () with Done -> () done) [ (Farkas.find_weights, rounds); (liar, rounds / 3) ];
  Printf.printf "fuzz: %d answers checked at a point; %d of %d claims proved, and tried on values; %d false\n" !decided !proved !tried !bugs;
  if !bugs > 0 then exit 1

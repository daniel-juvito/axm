(* NOT TRUSTED. The search for a contradiction in linear inequalities. The
   kernel checks the answer itself: a wrong answer can only make a proof fail.

   Given inequalities l <= 0, or l < 0 when strict, [weights] looks for numbers
   k >= 0, one for each, so that the sum of k l is a number that is > 0, or is 0
   where a strict one counts. By the lemma of Farkas there are such numbers
   whenever the inequalities contradict each other. *)
open Eval

(* x >= 0 with m x = b, where b >= 0: the first phase of the simplex method,
   with the rule of Bland, so that it ends. *)
let solve m b =
  let rows = Array.length m and cols = Array.length m.(0) in
  let basis = Array.make rows (-1) in
  let rec step () =
    (* the rows that have no column yet should go to 0 *)
    let cost j = let s = ref Q.zero in Array.iteri (fun i r -> if basis.(i) < 0 then s := Q.add !s r.(j)) m; !s in
    let rec enter j = if j = cols then None else if Q.sign (cost j) > 0 then Some j else enter (j + 1) in
    match enter 0 with
    | None -> ()
    | Some j ->
      let best = ref (-1) in
      Array.iteri (fun i r ->
        if Q.sign r.(j) > 0 then
          if !best < 0 then best := i
          else
            let c = Q.compare (Q.div b.(i) r.(j)) (Q.div b.(!best) m.(!best).(j)) in
            if c < 0 || (c = 0 && basis.(i) < basis.(!best)) then best := i) m;
      let p = !best in
      let inv = Q.inv m.(p).(j) in
      m.(p) <- Array.map (Q.mul inv) m.(p);
      b.(p) <- Q.mul inv b.(p);
      Array.iteri (fun i r ->
        if i <> p && Q.sign r.(j) <> 0 then begin
          let k = r.(j) in
          m.(i) <- Array.mapi (fun c x -> if Q.sign m.(p).(c) = 0 then x else Q.sub x (Q.mul k m.(p).(c))) r;
          b.(i) <- Q.sub b.(i) (Q.mul k b.(p))
        end) m;
      basis.(p) <- j;
      step ()
  in
  step ();
  let x = Array.make cols Q.zero in
  let solved = ref true in
  Array.iteri (fun i j -> if j >= 0 then x.(j) <- b.(i) else if Q.sign b.(i) <> 0 then solved := false) basis;
  if !solved then Some x else None

(* The unknowns get a number. An unknown that only goes up, or only goes down,
   cannot cancel: every inequality with it is left out, and so on. *)
let search cs =
  let numbers = Hashtbl.create 64 in
  let number k = match Hashtbl.find_opt numbers k with Some n -> n | None -> let n = Hashtbl.length numbers in Hashtbl.add numbers k n; n in
  let rows = Array.of_list (List.map (fun (l, s) -> (List.map (fun (k, _, q) -> (number k, q)) l.ts, l.c, s)) cs) in
  let unknowns = Hashtbl.length numbers in
  let up = Array.make unknowns 0 and down = Array.make unknowns 0 and there = Array.make (Array.length rows) true in
  let count by = List.iter (fun (n, q) -> let side = if Q.sign q > 0 then up else down in side.(n) <- side.(n) + by) in
  Array.iter (fun (ts, _, _) -> count 1 ts) rows;
  let rec prune () =
    let again = ref false in
    Array.iteri (fun i (ts, _, _) ->
      if there.(i) && List.exists (fun (n, _) -> up.(n) = 0 || down.(n) = 0) ts then begin
        there.(i) <- false; count (-1) ts; again := true
      end) rows;
    if !again then prune () in
  prune ();
  let left = Array.of_list (List.filter (fun i -> there.(i)) (List.init (Array.length rows) Fun.id)) in
  if left = [||] then None
  else begin
    (* every unknown cancels; the sum of the constants is t >= 0; t, or the
       weight of the strict ones, is there *)
    let place = Array.make unknowns (-1) and used = ref 0 in
    Array.iteri (fun n u -> if u > 0 then begin place.(n) <- !used; incr used end) up;
    let unknowns = !used and cols = Array.length left in
    let m = Array.make_matrix (unknowns + 2) (cols + 1) Q.zero in
    Array.iteri (fun j i ->
      let ts, c, s = rows.(i) in
      List.iter (fun (n, q) -> m.(place.(n)).(j) <- q) ts;
      m.(unknowns).(j) <- c;
      if s then m.(unknowns + 1).(j) <- Q.one) left;
    m.(unknowns).(cols) <- Q.minus_one;
    m.(unknowns + 1).(cols) <- Q.one;
    let b = Array.make (unknowns + 2) Q.zero in
    b.(unknowns + 1) <- Q.one;
    Option.map (fun x ->
      let ks = Array.make (Array.length rows) Q.zero in
      Array.iteri (fun j i -> ks.(i) <- x.(j)) left;
      Array.to_list ks) (solve m b)
  end

(* Most questions are about one fact again: k times the first inequality and
   one other are enough, for k > 0. *)
let find_weights cs =
  let pair (l, s) (m, t) =
    match l.ts, m.ts with
    | (x, _, p) :: _, (y, _, q) :: _ when x = y && Q.sign p * Q.sign q < 0 ->
      let k = Q.neg (Q.div q p) in
      let sum = lin_add (scale k l) m in
      if sum.ts = [] && (Q.sign sum.c > 0 || (Q.sign sum.c = 0 && (s || t))) then Some k else None
    | _ -> None in
  let rec find first i = function
    | [] -> None
    | c :: cs -> (match pair first c with Some k -> Some (k, i) | None -> find first (i + 1) cs) in
  match cs with
  | first :: others -> (
    match find first 1 others with
    | Some (k, i) -> Some (List.mapi (fun j _ -> if j = 0 then k else if j = i then Q.one else Q.zero) cs)
    | None -> search cs)
  | [] -> None

(* A test may put a search here that gives wrong answers. *)
let finder = ref find_weights
let weights cs = !finder cs

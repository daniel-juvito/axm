(* Checks that a law is true: that b(v) is `true` for every value v for which
   a(v) is. It uses no code of the prover.

   The law is run once with a value that nothing is known about. Where the next
   step depends on what the value is, every case is run. A case is only left out
   for a reason why its conditions on numbers cannot hold together, which
   [Kernel] checks. The reasons come from outside, from [refute], and a wrong one
   can only make this say no. What it cannot run exactly ends it without a yes.

   Arguments are evaluated even if they are not needed. That can only end it too
   early. *)

open Kernel

(* What a value of the program is. The interpreter and the checker have their own
   values, so this says how they are read. *)
type 'f shape =
  | Number of Q.t
  | Character of int
  | Boolean of bool
  | Tuple of 'f list
  | List of 'f list
  | Function of string list * Ast.t * (Ast.t -> 'f option)
      (* fn((x, ...), body), and the value of a part of body without x, ... *)
  | Builtin of string
  | Chain of 'f list  (* one after the other *)
  | Fold of 'f * 'f  (* x(op) *)
  | On of 'f * 'f  (* on(a, f) *)
  | List_type of 'f
  | Product_type of 'f list
  | Set of (Value.t * bool) list * bool  (* the answers, and the one for all other values *)
  | Unreadable

(* Why this set of conditions cannot hold *)
type refute = whole:(int -> bool) -> (relation * poly) list -> proof option

type polynomial = Q.t M.t

type 'f value =
  | Num of polynomial
  | Chr of polynomial  (* the character with this code *)
  | Truth of bool
  | Parts of 'f value list
  | Cells of 'f value list
  | Any of int  (* something, see [things] *)
  | Known of 'f
  | Lambda of string list * Ast.t * 'f scope
  | Start of 'f value * 'f value

and 'f scope = { vars : (string * 'f value) list; outside : Ast.t -> 'f option }

exception Stuck of string  (* no answer *)

exception No_such_value  (* what this case says about it cannot be *)

let stuck what = raise (Stuck what)

(* The cases that there are, each with what is true in it. The run ends here, and
   starts again for each of them. *)
exception Cases of (relation * polynomial) list list

(* What is known about something *)
type 'f thing = Is of 'f value | Not of kind list

and kind =
  | Of of string  (* a type *)
  | Of_size of int  (* a tuple *)
  | True_or_false of bool
  | Exactly of Q.t

let same_kind a b = match a, b with Exactly p, Exactly q -> Q.equal p q | _ -> a = b

let max_runs = 1_000
let max_steps = 20_000  (* of one run *)
let max_calls = 20  (* of one function inside itself *)

let variable i = read [ ([ (i, 1) ], Q.one) ]
let minus a b = add a (scale Q.minus_one b)
let negative p = (Negative, p)
let positive p = (Negative, scale Q.minus_one p)

(* One run. [path] says which case to take, for each time that there are some. *)
let run (type f) (read : f -> f shape) path (a : f) (b : f) =
  let path = ref path and facts = ref [] and steps = ref 0 and calls = ref [] in
  let count = ref 0 and whole = ref Set.empty in
  let things : (int, f thing) Hashtbl.t = Hashtbl.create 8 in
  let signs = ref [] and wholes = ref [] and quotients = ref [] and inverses = ref [] in
  let spend () = incr steps; if !steps > max_steps then stuck "too many steps" in
  let fresh ?(is_whole = false) () =
    let i = !count in
    incr count;
    if is_whole then whole := Set.add i !whole;
    variable i
  in
  let state () = { facts = Facts.empty; count = 0; used = Set.empty; whole = !whole } in
  let learn more = facts := more @ !facts in
  let choose cases =
    match !path with
    | [] -> raise (Cases cases)
    | n :: rest ->
      path := rest;
      learn (List.nth cases n);
      n
  in
  let same_poly = equal in
  let degree i m = Option.value (List.assoc_opt i m) ~default:0 in
  (* p times the n-th power of what variable i is the inverse of, without i *)
  let clear (q, i) p =
    let n = M.fold (fun m _ n -> max n (degree i m)) p 0 in
    let rec power n = if n = 0 then constant Q.one else mul q (power (n - 1)) in
    let term m c = mul (add_term (List.remove_assoc i m) c M.empty) (power (n - degree i m)) in
    (M.fold (fun m c sum -> add sum (term m c)) p M.empty, n)
  in
  (* -1, 0 or 1 *)
  let rec sign p =
    spend ();
    match to_constant p with
    | Some q -> Q.sign q
    | None -> (
      match List.find_map (fun (p', s) -> if same_poly p p' then Some s else if same_poly p (scale Q.minus_one p') then Some (- s) else None) !signs with
      | Some s -> s
      | None ->
        let ask () = [| -1; 0; 1 |].(choose [ [ negative p ]; [ (Zero, p) ]; [ positive p ] ]) in
        let follows s = learn [ (if s = 0 then (Zero, p) else if s < 0 then negative p else positive p) ]; s in
        let s =
          match List.find_opt (fun (_, i) -> Set.mem i (variables p)) !inverses with
          | Some ((q, _) as inverse) ->
            let p', n = clear inverse p in
            let s = sign p' in
            follows (if n mod 2 = 0 then s else s * sign q)
          | None -> (
            match factors p with
            | (i, n) :: more, rest when more <> [] || n > 1 || to_constant rest = None ->
              let factor (i, n) = let s = sign (variable i) in if n mod 2 = 0 then s * s else s in
              follows (List.fold_left (fun s f -> if s = 0 then 0 else s * factor f) (sign rest) ((i, n) :: more))
            | _ -> ask ())
        in
        signs := (p, s) :: !signs;
        s)
  (* The variables that every term has, and p without them *)
  and factors p =
    let least = function
      | [] -> []
      | (m, _) :: rest ->
        List.filter_map
          (fun (i, n) -> match List.fold_left (fun n (m, _) -> min n (degree i m)) n rest with 0 -> None | n -> Some (i, n)) m
    in
    let common = least (M.bindings p) in
    let without m = List.filter_map (fun (i, n) -> match n - degree i common with 0 -> None | n -> Some (i, n)) m in
    (common, M.fold (fun m q p -> add_term (without m) q p) p M.empty)
  in
  let is_zero p = sign p = 0 in
  let is_negative p = sign p < 0 in
  let is_integer p =
    match to_constant p with
    | Some q -> is_whole q
    | None when Kernel.whole (state ()) p -> true
    | None -> (
      match List.find_opt (fun (p', _) -> same_poly p p') !wholes with
      | Some (_, yes) -> yes
      | None ->
        (* It is a whole number, or it is between two of them. *)
        let n = minus p (fresh ~is_whole:true ()) in
        let yes = choose [ [ (Zero, n) ]; [ positive n; negative (minus n (constant Q.one)) ] ] = 0 in
        wholes := (p, yes) :: !wholes;
        yes)
  in
  (* The whole number q with 0 <= p - q * n < n *)
  let quotient p n =
    match List.find_opt (fun (p', n', _) -> Q.equal n n' && same_poly p p') !quotients with
    | Some (_, _, q) -> q
    | None ->
      let q = fresh ~is_whole:true () in
      let rest = minus p (scale n q) in
      learn [ (Not_positive, scale Q.minus_one rest); negative (minus rest (constant n)) ];
      quotients := (p, n, q) :: !quotients;
      q
  in
  let inverse p =
    match to_constant p with
    | Some q -> constant (Q.inv q)
    | None -> (
      match List.find_opt (fun (p', _) -> same_poly p p') !inverses with
      | Some (_, i) -> variable i
      | None ->
        let i = !count in
        let v = fresh () in
        inverses := (p, i) :: !inverses;
        v)
  in
  (* ---- values ---- *)
  let anything () =
    let i = Hashtbl.length things in
    Hashtbl.replace things i (Not []);
    Any i
  in
  let rec now = function
    | Any i as v -> (match Hashtbl.find things i with Is v -> now v | Not _ -> v)
    | v -> v
  in
  let excluded kind kinds =
    let is_not kind = List.exists (same_kind kind) kinds in
    is_not kind || (match kind with Exactly _ | Of "Integer" -> is_not (Of "Number") | _ -> false)
  in
  (* Is this of the given kind? If it may be, it is [make ()] in that case. *)
  let is_kind i kind make =
    match Hashtbl.find things i with
    | Is _ -> assert false
    | Not kinds when excluded kind kinds -> false
    | Not kinds ->
      if choose [ []; [] ] = 0 then begin
        let v = make () in
        Hashtbl.replace things i (Is v);
        (match v with
         | Num p -> List.iter (function Exactly q when is_zero (minus p (constant q)) -> raise No_such_value | _ -> ()) kinds
         | _ -> ());
        true
      end
      else begin
        Hashtbl.replace things i (Not (kind :: kinds));
        false
      end
  in
  let known f =
    let rec go f =
      match read f with
      | Number q -> Num (constant q)
      | Character c -> Chr (constant (Q.of_int c))
      | Boolean b -> Truth b
      | Tuple fs -> Parts (List.map go fs)
      | List fs -> Cells (List.map go fs)
      | Fold (x, op) -> Start (go x, go op)
      | _ -> Known f
    in
    go f
  in
  let rec of_value : Value.t -> f value = function
    | Num q -> Num (constant q)
    | Char c -> Chr (constant (Q.of_int c))
    | Bool b -> Truth b
    | Tuple vs -> Parts (List.map of_value vs)
    | Nil -> Cells []
    | Cons { head; rest } -> (
      match of_value rest with Cells vs -> Cells (of_value head :: vs) | _ -> stuck "a value")
    | _ -> stuck "a value"
  in
  let items v = match now v with Parts vs -> vs | v -> [ v ] in
  let pack = function [ v ] -> v | vs -> Parts vs in
  let number v = match now v with Num p -> p | _ -> stuck "not known to be a number" in
  let truth v = match now v with Truth b -> b | _ -> stuck "not known to be a Boolean" in
  let is_function = function
    | Lambda _ -> true
    | Known f -> (match read f with Function _ | Builtin _ | Chain _ | On _ -> true | _ -> false)
    | _ -> false
  in
  let new_number () = Num (fresh ()) and new_integer () = Num (fresh ~is_whole:true ()) in
  let new_character () =
    let p = fresh ~is_whole:true () in
    learn [ (Not_positive, scale Q.minus_one p); (Not_positive, minus p (constant (Q.of_int 0x10ffff))) ];
    Chr p
  in
  let rec equal a b =
    spend ();
    match now a, now b with
    | Num p, Num q | Chr p, Chr q -> is_zero (minus p q)
    | Truth a, Truth b -> a = b
    | Parts a, Parts b | Cells a, Cells b -> List.compare_lengths a b = 0 && List.for_all2 equal a b
    | (Num _ | Chr _ | Truth _ | Parts _ | Cells _), (Num _ | Chr _ | Truth _ | Parts _ | Cells _) -> false
    | Any i, ((Num _ | Chr _ | Truth _ | Parts _) as v) | ((Num _ | Chr _ | Truth _ | Parts _) as v), Any i -> like i v && equal (Any i) v
    | _ -> stuck "`=` of something else"
  (* Is it of the same kind as this value? *)
  and like i = function
    | Num p as v -> (
      match to_constant p with
      | Some q -> is_kind i (Exactly q) (fun () -> v)
      | None -> is_kind i (Of "Number") new_number)
    | Chr _ -> is_kind i (Of "Char") new_character
    | Truth b -> is_kind i (True_or_false b) (fun () -> Truth b)
    | Parts vs -> is_tuple i (List.length vs)
    | _ -> stuck "a list"
  and is_tuple i n =
    is_kind i (Of_size n) (fun () -> Parts (List.init n (fun _ -> anything ())))
  in
  let mentions scope e = List.exists (fun (x, _) -> Ast.mentions x e) scope.vars in
  let rec strip (e : Ast.t) = match e.node with Paren e | Infix (_, e) | Defers (_, e) -> strip e | _ -> e in
  let rec eval scope (e : Ast.t) =
    spend ();
    if not (mentions scope e) then match scope.outside e with Some f -> known f | None -> stuck "a part that has no value"
    else
      match e.node with
      | Name x -> List.assoc x scope.vars
      | Paren e | Infix (_, e) | Defers (_, e) -> eval scope e
      | Tuple es -> pack (List.map (eval scope) es)
      | List es -> Cells (List.map (eval scope) es)
      | Fn (ps, body) -> Lambda (ps, body, scope)
      | Get ({ node = Map { pairs; default }; _ }, k) -> branch scope pairs default (eval scope k)
      | Get (m, k) -> let m = eval scope m in apply m (eval scope k)
      | Call ({ node = Map { pairs; default }; _ }, [ k ]) -> branch scope pairs default (eval scope k)
      | Call (f, es) -> (
        let f = eval scope f in
        let es = match es with [ { node = Tuple es; _ } ] -> es | es -> es in
        match f, es with
        | Known g, _ :: _ :: _ when read g = Builtin "and" -> Truth (List.for_all (fun e -> truth (eval scope e)) es)
        | Known g, _ :: _ :: _ when read g = Builtin "or" -> Truth (List.exists (fun e -> truth (eval scope e)) es)
        | _ -> apply f (pack (List.map (eval scope) es)))
      | Let { items; body } ->
        (* A false claim is an error, so there is no answer then. *)
        let claim = function
          | Ast.Claim (_, l, r) ->
            let l = eval scope l in
            if not (equal l (eval scope r)) then stuck "a claim that may be false"
          | _ -> stuck "a let"
        in
        List.iter claim items;
        eval scope body
      | Map _ -> stuck "a map"
      | Defer _ -> stuck "defer"
      | _ -> stuck "an expression"
  (* A map that is written in place, as `if` is. All its keys differ. *)
  and branch scope pairs default given =
    let key ((k : Ast.t), v) =
      match (strip k).node with
      | Num _ | Chr _ | Bool _ -> ((strip k).node, v)
      | _ -> stuck "a key"
    in
    let pairs = List.map key pairs in
    if List.length (List.sort_uniq compare (List.map fst pairs)) < List.length pairs then stuck "a key";
    let is : Ast.node -> bool = function
      | Num q -> equal given (Num (constant q))
      | Chr c -> equal given (Chr (constant (Q.of_int c)))
      | Bool b -> equal given (Truth b)
      | _ -> assert false
    in
    match List.find_opt (fun (k, _) -> is k) pairs, default with
    | Some (_, v), _ | None, Some v -> eval scope v
    | None, None -> stuck "a map without this key"
  and enter ps body scope arg =
    let args = match ps with [ _ ] -> [ arg ] | _ -> tuple (List.length ps) arg in
    if List.compare_lengths ps args <> 0 then stuck "the number of arguments";
    let before = !calls in
    calls := body :: before;
    if List.compare_length_with (List.filter (( == ) body) !calls) max_calls > 0 then stuck "a recursive function";
    let v = eval { scope with vars = List.combine ps args @ scope.vars } body in
    calls := before;
    v
  (* What a function of n parameters gets. For anything else than a tuple of
     n parts it fails. *)
  and tuple n arg =
    match now arg with
    | Any i -> if is_tuple i n then items (Any i) else stuck "the number of arguments"
    | v -> items v
  and apply f arg =
    spend ();
    match now f with
    | Lambda (ps, body, scope) -> enter ps body scope arg
    | Start (x, op) -> (
      let args = items arg in
      match op with
      | Known g when (match read g with Builtin ("+" | "*" | "=" | "and" | "or") -> true | _ -> false) ->
        apply op (pack (x :: args))
      | _ -> List.fold_left (fun x y -> apply op (Parts [ x; y ])) x args)
    | (Num _ | Chr _ | Truth _ | Parts _) as x when is_function (now arg) -> Start (x, arg)
    | Known f -> (
      match read f with
      | Function (ps, body, outside) -> enter ps body { vars = []; outside } arg
      | Chain fs -> List.fold_left (fun x f -> apply (Known f) x) arg fs
      | On (a, f) ->
        if not (truth (apply (Known a) arg)) then stuck "an argument outside the domain";
        apply (Known f) arg
      | Product_type ts -> (
        let n = List.length ts in
        let has parts = List.for_all2 (fun t v -> truth (apply (Known t) v)) ts parts in
        match now arg with
        | Parts vs -> Truth (List.length vs = n && has vs)
        | Any i -> Truth (is_tuple i n && has (items (Any i)))
        | Num _ | Chr _ | Truth _ | Cells _ -> Truth false
        | _ -> stuck "a function in a type")
      | List_type t -> (
        match now arg with
        | Cells vs -> Truth (List.for_all (fun v -> truth (apply (Known t) v)) vs)
        | Num _ | Chr _ | Truth _ | Parts _ -> Truth false
        | _ -> stuck "a list")
      | Set (entries, default) ->
        let rec look = function
          | [] -> default
          | (v, yes) :: rest -> if equal arg (of_value v) then yes else look rest
        in
        Truth (look entries)
      | Builtin name -> builtin name arg
      | _ -> stuck "something that is not read")
    | _ -> stuck "a call of something unknown"
  and builtin name arg =
    let one = constant Q.one in
    match name, now arg, items arg with
    | "Number", Any i, _ -> Truth (is_kind i (Of "Number") new_number)
    | "Integer", Any i, _ -> Truth (is_kind i (Of "Integer") new_integer)
    | "Char", Any i, _ -> Truth (is_kind i (Of "Char") new_character)
    | "Number", Num _, _ | "Char", Chr _, _ -> Truth true
    | "Integer", Num p, _ -> Truth (is_integer p)
    | ("Number" | "Integer" | "Char"), (Num _ | Chr _ | Truth _ | Parts _ | Cells _), _ -> Truth false
    | "id", v, _ -> v
    | "+", _, vs -> Num (List.fold_left (fun sum v -> add sum (number v)) M.empty vs)
    | "*", _, vs -> Num (List.fold_left (fun product v -> mul product (number v)) one vs)
    | "-", _, [ x; y ] -> Num (difference x y)
    | "/", _, [ x; y ] ->
      let x = number x and y = number y in
      if is_zero y then stuck "a division by zero";
      Num (mul x (inverse y))
    | ("div" | "mod" | "divmod"), _, [ x; y ] -> (
      let p = number x in
      match to_constant (number y) with
      | Some n when Q.sign n <> 0 ->
        let size = Q.abs n in
        let q = quotient p size in
        let rest = Num (minus p (scale size q)) and q = Num (if Q.sign n < 0 then scale Q.minus_one q else q) in
        if name = "div" then q else if name = "mod" then rest else Parts [ q; rest ]
      | _ -> stuck "div by something unknown")
    | "neg", _, [ x ] -> Num (scale Q.minus_one (number x))
    | "code", _, [ x ] -> (match now x with Chr p -> Num p | _ -> stuck "not known to be a character")
    | "abs", _, [ x ] -> let p = number x in Num (if is_negative p then scale Q.minus_one p else p)
    | "succ", _, [ x ] -> Num (add (number x) one)
    | "pred", _, [ x ] -> Num (minus (number x) one)
    | "=", _, x :: (_ :: _ as rest) -> Truth (List.for_all (equal x) rest)
    | "≠", _, [ x; y ] -> Truth (not (equal x y))
    | "<", _, [ x; y ] -> Truth (is_negative (difference x y))
    | ">", _, [ x; y ] -> Truth (is_negative (difference y x))
    | ("<" | ">"), _, x :: (y :: _ :: _ as rest) ->
      Truth (truth (builtin name (Parts [ x; y ])) && truth (builtin name (Parts rest)))
    | "and", _, vs -> Truth (List.for_all truth vs)
    | "or", _, vs -> Truth (List.exists truth vs)
    | "not", _, [ x ] -> Truth (not (truth x))
    | "has", _, [ t; x ] -> Truth (truth (apply t x))
    | "fst", _, [ x; _ ] -> x
    | "snd", _, [ _; y ] -> y
    | "swap", _, [ x; y ] -> Parts [ y; x ]
    | _ -> stuck ("`" ^ name ^ "`")
  and difference x y =
    match now x, now y with
    | Chr p, Chr q | Num p, Num q -> minus p q
    | _ -> stuck "not known to be a number"
  in
  let v = anything () in
  let answer () = if truth (apply (Known a) v) then truth (apply (Known b) v) else true in
  match answer () with
  | yes -> `Answer yes
  | exception No_such_value -> `Answer true
  | exception Cases cases ->
    (* Something that is not 0 has an inverse, here variable -1. *)
    let inverse = function
      | [ (Negative, p) ] -> [ (Zero, minus (mul p (variable (-1))) (constant Q.one)) ]
      | _ -> []
    in
    (* None if there is nothing new to look at *)
    let conditions = function
      | [] -> []
      | more -> List.map (fun (r, p) -> (r, M.bindings p)) (inverse more @ more @ !facts)
    in
    let whole = !whole in
    `Cases ((fun i -> Set.mem i whole), List.map conditions cases)

(* Is b(v) `true` for every v with a(v) = true? Otherwise why this does not say so.
   [refute] is asked for each case, and what it says is checked. *)
let check read ~(refute : refute) a b =
  let runs = ref 0 in
  let rec go path =
    incr runs;
    if !runs > max_runs then stuck "too many cases";
    match run read (List.rev path) a b with
    | `Answer true -> ()
    | `Answer false -> stuck "it may be false"
    | `Cases (whole, cases) ->
      let case n conditions =
        let impossible =
          conditions <> []
          &&
          match refute ~whole conditions with
          | None -> false
          | Some proof -> (
            match Kernel.check ~whole conditions proof with
            | Ok () -> true
            | Error why -> stuck ("a wrong reason: " ^ why))
        in
        if not impossible then go (n :: path)
      in
      List.iteri case cases
  in
  match go [] with () -> Ok () | exception Stuck why -> Error why

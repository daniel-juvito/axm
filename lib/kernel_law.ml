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
  | Arrow_type of 'f * 'f
  | Map_of of (Value.t * (unit -> 'f option)) list * (unit -> 'f option) option  (* and for all other keys; None is no value *)
  | Tag_of of string * 'f  (* just(x), ... *)
  | Inverse_in of 'f * 'f * 'f  (* inverse(S, op, e), in a group *)
  | Quotient of 'f * 'f  (* S / r, for an equivalence relation r *)
  | Class_of of 'f  (* the function that gives the class in this quotient *)
  | Class_with of 'f * 'f  (* the class of this value in this quotient *)
  | Lift of 'f * 'f  (* lift(a, f) *)
  | Other of string  (* what it is, for the report *)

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
  | After of 'f value list  (* one after the other, the last one first *)
  | Map of ('f value * (unit -> 'f value)) list * (unit -> 'f value) option
  | Tag of string * 'f value
  | Class of 'f * 'f value
  | Lists of 'f value  (* types *)
  | Tuples of 'f value list
  | Functions of 'f value * 'f value
  | Common of 'f value list  (* inter(A, B, ...) *)
  | Some_function of int  (* see [functions] *)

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
  | Tagged of string
  | List_of_size of int
  | Unique of int  (* a new number each time: nothing follows if it is not of this kind *)

let same_kind a b = match a, b with Exactly p, Exactly q -> Q.equal p q | _ -> a = b

let max_runs = 1_000
let max_steps = 20_000  (* of one run *)
let max_calls = 20  (* of one function inside itself *)

let variable i = read [ ([ (i, 1) ], Q.one) ]
let minus a b = add a (scale Q.minus_one b)
let negative p = (Negative, p)
let positive p = (Negative, scale Q.minus_one p)

(* One run. [path] says which case to take, for each time that there are some. *)
let run (type f) ~same (read : f -> f shape) path (a : f) (b : f) =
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
  let unique () = let i = !count in incr count; Unique i in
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
  (* A function that nothing is known about, but its type. It gives the same for
     the same argument. *)
  let functions : (int, f value * f value * (f value * f value) list ref) Hashtbl.t = Hashtbl.create 8 in
  (* While a value is looked for: the variables for it, and what must be 0. *)
  let wanted = ref None in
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
  let is_wanted p =
    match !wanted with Some (unknown, _) -> not (Set.disjoint unknown (variables p)) | None -> false
  in
  let is_zero p =
    match !wanted with
    | Some (unknown, zeros) when is_wanted p -> wanted := Some (unknown, p :: zeros); true
    | _ -> sign p = 0
  in
  let is_negative p = if is_wanted p then stuck "an order for a value that is looked for" else sign p < 0 in
  let is_integer p =
    match to_constant p with
    | Some q -> is_whole q
    | None when is_wanted p || Kernel.whole (state ()) p -> true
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
  let rec known f =
    let rec go f =
      match read f with
      | Number q -> Num (constant q)
      | Character c -> Chr (constant (Q.of_int c))
      | Boolean b -> Truth b
      | Tuple fs -> Parts (List.map go fs)
      | List fs -> Cells (List.map go fs)
      | Fold (x, op) -> Start (go x, go op)
      (* A type or a map can be inside itself, so [now] reads the parts later. *)
      | List_type t -> Lists (Known t)
      | Product_type ts -> Tuples (List.map (fun t -> Known t) ts)
      | Arrow_type (a, b) -> Functions (Known a, Known b)
      | Map_of (entries, default) ->
        let get v () = match v () with Some v -> go v | None -> stuck "a key without a value" in
        Map (List.map (fun (k, v) -> (of_value k, get v)) entries, Option.map get default)
      | Tag_of (s, x) -> Tag (s, Known x)
      | Class_with (q, x) -> Class (q, Known x)
      | _ -> Known f
    in
    go f
  and of_value : Value.t -> f value = function
    | Num q -> Num (constant q)
    | Char c -> Chr (constant (Q.of_int c))
    | Bool b -> Truth b
    | Tuple vs -> Parts (List.map of_value vs)
    | Nil -> Cells []
    | Cons { head; rest } -> (
      match of_value rest with Cells vs -> Cells (of_value head :: vs) | _ -> stuck "a value")
    | Map { entries = [ (Sym s, { state = Done v; _ }) ]; default = None; _ } -> Tag (s, of_value v)
    | Map m ->
      let get ({ state; _ } : Value.thunk) () = match state with Done v -> of_value v | _ -> stuck "a value" in
      Map (List.map (fun (k, v) -> (of_value k, get v)) m.entries, Option.map get m.default)
    | Sym s -> of_value (Value.of_string s)
    | _ -> stuck "a value"
  in
  let now v = match now v with Known f -> known f | v -> v in
  let text s = of_value (Value.of_string s) in
  let items v = match now v with Parts vs -> vs | v -> [ v ] in
  let pack = function [ v ] -> v | vs -> Parts vs in
  let number v = match now v with Num p -> p | _ -> stuck "not known to be a number" in
  let truth v = match now v with Truth b -> b | _ -> stuck "not known to be a Boolean" in
  let is_function = function
    | Lambda _ | Some_function _ | After _ -> true
    | Known f -> (match read f with Function _ | Builtin _ | Chain _ | On _ | Inverse_in _ | Lift _ | Class_of _ -> true | _ -> false)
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
    | Tag (s, a), Tag (t, b) -> s = t && equal a b
    | Class (p, a), Class (q, b) when same p q -> (
      match read p with
      | Quotient (_, r) -> if !wanted = None then truth (apply (known r) (Parts [ a; b ])) else equal a b
      | _ -> stuck "a class")
    | (Num _ | Chr _ | Truth _ | Parts _ | Cells _ | Tag _), (Num _ | Chr _ | Truth _ | Parts _ | Cells _ | Tag _) -> false
    | Class _, (Num _ | Chr _ | Truth _ | Parts _ | Cells _ | Tag _) | (Num _ | Chr _ | Truth _ | Parts _ | Cells _ | Tag _), Class _ -> false
    | Any i, ((Num _ | Chr _ | Truth _ | Parts _ | Cells _ | Tag _) as v)
    | ((Num _ | Chr _ | Truth _ | Parts _ | Cells _ | Tag _) as v), Any i -> like i v && equal (Any i) v
    | ((Map _ | Tag _) as a), ((Map _ | Tag _) as b) ->
      let parts = function Tag (s, v) -> ([ (text s, fun () -> v) ], None) | Map (entries, default) -> (entries, default) | _ -> assert false in
      let (a, x), (b, y) = (parts a, parts b) in
      let is_in b (k, v) = match List.find_opt (fun (l, _) -> equal k l) b with Some (_, w) -> equal (v ()) (w ()) | None -> false in
      List.compare_lengths a b = 0 && List.for_all (is_in b) a
      && (match x, y with None, None -> true | Some v, Some w -> equal (v ()) (w ()) | _ -> false)
    | Map _, (Num _ | Chr _ | Truth _ | Parts _ | Cells _) | (Num _ | Chr _ | Truth _ | Parts _ | Cells _), Map _ -> false
    | Any i, (Map _ as v) | (Map _ as v), Any i when !wanted = None ->
      is_kind i (unique ()) (fun () -> v)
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
    | Cells vs -> is_kind i (List_of_size (List.length vs)) (fun () -> Cells (List.map (fun _ -> anything ()) vs))
    | Tag (s, _) -> is_tagged i s
    | _ -> stuck "a value"
  and is_tagged i s = is_kind i (Tagged s) (fun () -> Tag (s, anything ()))
  and is_tuple i n =
    is_kind i (Of_size n) (fun () -> Parts (List.init n (fun _ -> anything ())))
  and mentions scope e = List.exists (fun (x, _) -> Ast.mentions x e) scope.vars
  and eval scope (e : Ast.t) =
    spend ();
    if not (mentions scope e) then match scope.outside e with Some f -> known f | None -> stuck "a part that has no value"
    else
      match e.node with
      | Name x -> List.assoc x scope.vars
      | Paren e | Infix (_, e) | Defers (_, e) -> eval scope e
      | Tuple es -> pack (List.map (eval scope) es)
      | List es -> Cells (List.map (eval scope) es)
      | Fn (ps, body) -> Lambda (ps, body, scope)
      | Get (m, k) -> let m = eval scope m in apply m (eval scope k)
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
      | Map { pairs = [ ({ node = Str s; _ }, v) ]; default = None } -> Tag (s, eval scope v)
      | Map { pairs; default } ->
        let later e () = eval scope e in
        let key (k : Ast.t) = if mentions scope k then stuck "a key" else eval scope k in
        let entries = List.map (fun (k, v) -> (key k, later v)) pairs in
        let rec differ = function
          | [] -> ()
          | (k, _) :: rest -> if List.exists (fun (l, _) -> equal k l) rest then stuck "a key" else differ rest
        in
        differ entries;
        Map (entries, Option.map later default)
      | Defer _ -> stuck "defer"
      | _ -> stuck "an expression"
  (* A map without a default is a set if all its values are true, and then it
     gives false for everything else. *)
  and look_up entries default k =
    match List.find_opt (fun (k', _) -> equal k k') entries, default with
    | Some (_, v), _ | None, Some v -> v ()
    | None, None ->
      if List.for_all (fun (_, v) -> match now (v ()) with Truth b -> b | _ -> false) entries then Truth false
      else stuck "a map without this key"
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
    | Map (entries, default) -> look_up entries default arg
    | Tag (s, v) -> look_up [ (text s, fun () -> v) ] None arg
    | Class (q, x) -> (
      match read q with
      | Quotient (s, r) -> Truth (truth (apply (known s) arg) && truth (apply (known r) (Parts [ x; arg ])))
      | _ -> stuck "a class")
    | Some_function i ->
      let a, b, given = Hashtbl.find functions i in
      if not (truth (apply a arg)) then stuck "an argument outside the domain";
      (match List.find_opt (fun (x, _) -> equal arg x) !given with
       | Some (_, y) -> y
       | None when !wanted <> None -> stuck "a function of a value that is looked for"
       | None ->
         let y = anything () in
         if not (truth (apply b y)) then raise No_such_value;
         given := (arg, y) :: !given;
         y)
    | After fs -> List.fold_right apply fs arg
    | Common ts -> Truth (List.for_all (fun t -> truth (apply t arg)) ts)
    | Tuples ts -> (
      let n = List.length ts in
      let has parts = List.for_all2 (fun t v -> truth (apply t v)) ts parts in
      match now arg with
      | Parts vs -> Truth (List.length vs = n && has vs)
      | Any i -> Truth (is_tuple i n && has (items (Any i)))
      | v when is_plain v -> Truth false
      | _ -> stuck "a function in a type")
    | Lists t -> (
      match now arg with
      | Cells vs -> Truth (List.for_all (fun v -> truth (apply t v)) vs)
      | Any _ -> stuck "a list"
      | v when is_plain v -> Truth false
      | _ -> stuck "a function in a type")
    | Functions (a, b) -> (
      match now arg with
      | Any i ->
        let n = Hashtbl.length functions in
        Truth
          (is_kind i (unique ()) (fun () ->
               Hashtbl.replace functions n (a, b, ref []);
               Some_function n))
      | (Lambda _ | Known _ | Some_function _ | After _ | Map _) as f -> for_all a (fun x -> truth (apply b (apply f x))); Truth true
      | _ -> stuck "a value as a function")
    | Known f -> (
      match read f with
      | Function (ps, body, outside) -> enter ps body { vars = []; outside } arg
      | Chain fs -> List.fold_left (fun x f -> apply (known f) x) arg fs
      | On (a, f) ->
        if not (truth (apply (known a) arg)) then stuck "an argument outside the domain";
        apply (known f) arg
      | Inverse_in (s, op, e) ->
        if not (truth (apply (known s) arg)) then stuck "an argument outside the domain";
        find_value (known s) [ (fun y -> equal (apply (known op) (Parts [ arg; y ])) (known e)) ]
      | Quotient (s, _) -> (
        match now arg with
        | Class (q, _) when same f q -> Truth true
        | Any i ->
          Truth
            (is_kind i (unique ()) (fun () ->
                 let x = anything () in
                 if not (truth (apply (known s) x)) then raise No_such_value;
                 Class (f, x)))
        | Num _ | Chr _ | Truth _ | Parts _ | Cells _ | Tag _ -> Truth false
        | _ -> stuck "a class")
      | Class_of q ->
        (match read q with
         | Quotient (s, _) when truth (apply (known s) arg) -> Class (q, arg)
         | _ -> stuck "an argument outside the domain")
      | Lift (a, f) ->
        if not (truth (apply (known a) arg)) then stuck "an argument outside the domain";
        apply (known f) (representative (known a) arg)
      | Builtin name -> builtin name arg
      | Other what -> stuck what
      | _ -> stuck "a value as a function")
    | _ -> stuck "a call of something unknown"
  (* What the function in lift(a, f) gets *)
  and representative a arg =
    match now a, now arg with
    | Known q, Class (p, x) when same p q -> x
    | Known q, _ when (match read q with Quotient _ -> true | _ -> false) -> stuck "a class"
    | Tuples ts, Parts vs when List.compare_lengths ts vs = 0 -> Parts (List.map2 representative ts vs)
    | Tuples _, _ -> stuck "a class"
    | _, v -> v
  and is_plain = function Map _ | Num _ | Chr _ | Truth _ | Parts _ | Cells _ | Tag _ | Class _ -> true | _ -> false
  (* This is true for all values of type t, or there is no answer. The rest of the
     run is done for every case of x, also for those that are not of type t. *)
  and for_all t is_true =
    let x = anything () in
    if truth (apply t x) && not (is_true x) then stuck "it may be false inside"
  (* A value of type t for which all of this is true. How it is found does not
     matter, because it is tried. *)
  and find_value t conditions =
    let suits y = truth (apply t y) && List.for_all (fun is_true -> is_true y) conditions in
    let shapes = Hashtbl.fold (fun _ thing vs -> match thing with Is v -> v :: vs | Not _ -> vs) things [] in
    let rec first = function
      | [] -> None
      | make :: more -> (
        match make () with
        | Some y when suits y -> Some y
        | _ | (exception Stuck _) -> first more)
    in
    let solutions = List.map (fun shape () -> solved shape conditions) (shape t :: shapes) in
    let members = List.map (fun y () -> Some y) (members t) in
    let classes =
      match now t with
      | Known f when (match read f with Quotient _ -> true | _ -> false) ->
        List.init 12 (fun n () -> Some (Class (f, Num (constant (Q.of_int n)))))
      | _ -> []
    in
    match first (if members = [] then solutions @ classes else members) with
    | Some y -> y
    | None -> stuck "a value that is not found"
  (* What a value of type t looks like, with numbers to be found *)
  and shape t =
    match now t with
    | Tuples ts -> Parts (List.map shape ts)
    | Common (t :: _) -> shape t
    | Known f -> (match read f with Quotient (s, _) -> Class (f, shape (known s)) | _ -> Num M.empty)
    | _ -> Num M.empty
  (* Some values that may be of type t: all of a finite set. No answer depends on
     these being the right ones. *)
  and members t =
    match now t with
    | Map (entries, _) -> List.map fst entries
    | Tuples ts when List.fold_left (fun n t -> n * List.length (members t)) 1 ts <= 100 ->
      let all = List.fold_right (fun t rest -> List.concat_map (fun v -> List.map (fun vs -> v :: vs) rest) (members t)) ts [ [] ] in
      List.map (fun vs -> Parts vs) all
    | Common ts -> (match List.filter (( <> ) []) (List.map members ts) with [] -> [] | vs :: _ -> vs)
    | Known f -> (match read f with Quotient (s, _) -> List.map (fun v -> Class (f, v)) (members (known s)) | _ -> [])
    | _ -> []
  (* A value of this shape for which the conditions may be true. They are run once
     with unknown numbers, where every polynomial with such a number that is asked
     about is taken to be 0. That gives equations, which are solved one by one. *)
  and solved shape conditions =
    if !wanted <> None then stuck "a value inside another";
    let unknown = ref Set.empty in
    let rec copy v =
      match now v with
      | Num _ ->
        unknown := Set.add !count !unknown;
        Num (fresh ())
      | Parts vs -> Parts (List.map copy vs)
      | Tag (s, v) -> Tag (s, copy v)
      | Class (q, v) -> Class (q, copy v)
      | v -> v
    in
    let y = copy shape in
    wanted := Some (!unknown, []);
    let holds = match List.for_all (fun is_true -> is_true y) conditions with yes -> yes | exception (Stuck _ | No_such_value) -> false in
    let zeros = match !wanted with Some (_, zeros) -> List.rev zeros | None -> [] in
    wanted := None;
    if not holds then None
    else begin
      let put i e p =
        M.fold (fun m q sum ->
            let rec power n = if n = 0 then constant Q.one else mul e (power (n - 1)) in
            add sum (mul (add_term (List.remove_assoc i m) q M.empty) (power (degree i m))))
          p M.empty
      in
      (* p = a * (variable i) + b *)
      let linear i p =
        let a, b = M.partition (fun m _ -> degree i m > 0) p in
        let a = M.fold (fun m q a -> add_term (List.remove_assoc i m) q a) a M.empty in
        if M.exists (fun m _ -> degree i m > 1) p || not (Set.disjoint !unknown (variables a)) then None else Some (a, b)
      in
      let rec solve values = function
        | [] -> values
        | p :: rest -> (
          let can i = match linear i p with Some (a, b) when not (is_zero a) -> Some (i, a, b) | _ -> None in
          match List.find_map can (Set.elements (Set.inter !unknown (variables p))) with
          | None -> solve values rest
          | Some (i, a, b) ->
            let e = mul (scale Q.minus_one b) (inverse a) in
            solve ((i, e) :: List.map (fun (j, p) -> (j, put i e p)) values) (List.map (put i e) rest))
      in
      let values = solve [] zeros in
      let rec fill v =
        match v with
        | Num p ->
          let p = List.fold_left (fun p (i, e) -> put i e p) p values in
          Num (Set.fold (fun i p -> put i M.empty p) !unknown p)
        | Parts vs -> Parts (List.map fill vs)
        | Tag (s, v) -> Tag (s, fill v)
        | Class (q, v) -> Class (q, fill v)
        | v -> v
      in
      Some (fill y)
    end
  and builtin name arg =
    let one = constant Q.one in
    match name, now arg, items arg with
    | "Number", Any i, _ -> Truth (is_kind i (Of "Number") new_number)
    | "Integer", Any i, _ -> Truth (is_kind i (Of "Integer") new_integer)
    | "Char", Any i, _ -> Truth (is_kind i (Of "Char") new_character)
    | "Number", Num _, _ | "Char", Chr _, _ -> Truth true
    | "Integer", Num p, _ -> Truth (is_integer p)
    | "Tagged", Tag _, _ -> Truth true
    | ("Number" | "Integer" | "Char"), (Tag _ | Class _ | Map _), _
    | ("Number" | "Integer" | "Char" | "Tagged"), (Num _ | Chr _ | Truth _ | Parts _ | Cells _), _ -> Truth false
    | "product", _, (_ :: _ :: _ as ts) -> Tuples ts
    | "List", t, _ -> Lists t
    | ".", _, (_ :: _ :: _ as fs) ->
      let fs = List.map now fs in
      if List.for_all (function Map _ -> true | f -> is_function f) fs then After fs else stuck "not known to be a function"
    | "functions", _, [ a; b ] -> Functions (a, b)
    | "inter", _, (_ :: _ as ts) -> Common ts
    | "sub", _, [ a; b ] -> (
      match now a, now b with
      | Common (t :: conditions), Map ([], None) ->
        ignore (find_value t (List.map (fun c y -> truth (apply c y)) conditions));
        Truth false
      | a, b -> for_all a (fun x -> truth (apply b x)); Truth true)
    | ("just" | "ok" | "err" | "left" | "right"), v, _ -> Tag (name, v)
    | "tag", Tag (s, _), _ -> text s
    | "char", Num p, _ ->
      let below n = is_negative (minus p (constant (Q.of_int n))) in
      if is_integer p && not (below 0) && (below 0xd800 || (not (below 0xe000) && below 0x110000)) then Chr p
      else stuck "a character that does not exist"
    | "match", _, [ m; r ] -> (match now r with Tag (s, v) -> apply (apply m (text s)) v | _ -> stuck "not known to be tagged")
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
  let answer () = if truth (apply (known a) v) then truth (apply (known b) v) else true in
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
let check read ~same ~(refute : refute) a b =
  let runs = ref 0 in
  let rec go path =
    incr runs;
    if !runs > max_runs then stuck "too many cases";
    match run ~same read (List.rev path) a b with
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

(* Checks that a law is true: that b(v) is `true` for every value v for which
   a(v) is. It uses no code of the prover.

   The law is run once with a value that nothing is known about. Where the next
   step depends on what the value is, every case is run. A case is only left out
   for a reason why its conditions on numbers cannot hold together, which
   [Kernel] checks. The reasons come from outside, from [refute], and a wrong one
   can only make this say no. What it cannot run exactly ends it without a yes.

   Arguments are evaluated even if they are not needed. That can only end it too
   early.

   A list of any length is a list with an unknown part in it. A recursive function
   is followed with induction: the law is taken to hold for smaller values, see
   [size]. *)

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
  | Folding of 'f * bool  (* foldl(op), or foldr(op) if true *)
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
  | Theorem of 'f * 'f  (* a type, and a law that is proven for all its values *)
  | Other of string  (* what it is, for the report *)

(* What a structure is by definition: `Group`, `Ring`, ... Given its name: names
   for its parts, and its laws. Each is a function of members of some parts, for
   which it has to be true. *)
type definition = { parts : 'a. split:(string -> int -> 'a -> 'a list) -> 'a list -> (string * 'a) list; laws : (string list * Ast.t) list }
type definitions = string -> definition option

(* The structures of which the kernel knows what their members look like. The
   first ones have one operation, and the others have two. *)
type algebra = Nothing (* any type *) | Semigroup | Monoid | Group | Abelian | Semiring | Ring | Field

let algebras =
  [ ("Semigroup", Semigroup); ("Monoid", Monoid); ("Group", Group); ("Abelian", Abelian); ("Semiring", Semiring);
    ("Ring", Ring); ("Field", Field) ]

(* Products of members that nothing is known about. In a word, a member with
   false is an inverse. *)
module Words = Map.Make (struct type t = int list let compare = compare end)

type member =
  | Word of (int * bool) list
  | Ratio of Z.t Words.t * Z.t Words.t  (* sums of products, one divided by the other *)

(* Why this set of conditions cannot hold *)
type refute = whole:(int -> bool) -> (relation * poly) list -> proof option

type polynomial = Q.t M.t

type 'f value =
  | Num of polynomial
  | Chr of polynomial  (* the character with this code *)
  | Truth of bool
  | Parts of 'f value list
  | Cells of 'f item list  (* a list *)
  | Any of int  (* something, see [things] *)
  | Known of 'f
  | Lambda of string list * Ast.t * 'f scope
  | After of 'f value list  (* one after the other, the last one first *)
  | Folded of 'f value * bool  (* foldl(op), or foldr(op) if true *)
  | Map of ('f value * (unit -> 'f value)) list * (unit -> 'f value) option
  | Tag of string * 'f value
  | Tagged_value of int  (* its tag is not known yet, see [tagged] *)
  | Class of 'f * 'f value
  | Primitive of string  (* a builtin, in a law that is written here *)
  (* An unknown structure, see [structures] *)
  | Carrier of int  (* its set *)
  | Operation of int * operation
  | Member of int * member
  (* types *)
  | Restricted of 'f value * 'f value  (* on(a, f) *)
  | Lists of 'f value
  | Difference of 'f value * 'f value  (* what is in the first, and not in the second *)
  | Tuples of 'f value list
  | Functions of 'f value * 'f value
  | Common of 'f value list  (* inter(A, B, ...) *)
  | Same of 'f value  (* same(T) *)
  | Some_function of int  (* see [functions] *)

and operation = Join | Plus | Times | Inverted | Negated | Reciprocal

(* Some unknown elements stand in a list as one item, see [lists]. *)
and 'f item = One of 'f value | Rest of int

and 'f scope = { vars : (string * 'f value) list; outside : Ast.t -> 'f option; is_ours : bool }
    (* [is_ours] if every other name in it is a builtin *)

exception Stuck of string  (* no answer *)

exception No_such_value  (* what this case says about it cannot be *)

exception Failed of string  (* no answer, and nothing else is tried instead *)

let stuck what = raise (Stuck what)

(* The cases that there are, each with what is true in it. The run ends here, and
   starts again for each of them. *)
exception Cases of (relation * polynomial) list list

(* A value with some tag, and what is known about it *)
type 'f tagged = { mutable tag : string option; mutable other_tags : string list (* it has none of these *); content : 'f value }

(* What is known about something *)
type 'f thing = Is of 'f value | Not of kind list

and kind =
  | Of of string  (* a type *)
  | Of_size of int  (* a tuple *)
  | True_or_false of bool
  | Exactly of Q.t
  | Tagged of string
  | Unique of int  (* a new number each time: nothing follows if it is not of this kind *)

(* What an unknown list is, as far as it is known *)
type 'f part = {
  length : polynomial;
  mutable is : 'f item list option;
  mutable elements : 'f value list;  (* some that are looked at *)
  mutable types : 'f value list;  (* what holds for each element *)
  made : ('f value * int) option;  (* it is lmap(f, that list) *)
}

(* Proof by induction: a law for v may use that it holds for every w with
   size w < size v. The size is a whole number that is not below [lowest], so
   there is no endless chain of smaller and smaller values. The same goes for what
   is inside v: an element, a part of a tuple, or something inside these. *)
type size =
  | At of int list  (* the number, or the length of the list, in this place of v *)
  | Sum of int list  (* these parts of v together *)
  | Inside

let lowest = -1_000
let max_instances = 12  (* of the law, in one run *)
let max_unfolds = 4  (* of calls that the law for a smaller value says nothing about *)

let same_kind a b = match a, b with Exactly p, Exactly q -> Q.equal p q | _ -> a = b

let max_runs = 10_000
let max_steps = 20_000  (* of one run *)
let max_choices = 100  (* in one run *)
let max_all_steps = 1_000_000  (* of all runs for one law *)
let max_values = 8  (* for which a hypothesis is used *)
let max_cancelled = 20  (* terms, for one division *)
let max_tried = 100  (* values, where one has to be found *)
let max_calls = 20  (* of one function inside itself *)

let variable i = read [ ([ (i, 1) ], Q.one) ]
let minus a b = add a (scale Q.minus_one b)
let negative p = (Negative, p)
let positive p = (Negative, scale Q.minus_one p)

(* One run. [path] says which case to take, for each time that there are some. *)
let run (type f) ~same ~recursive ?size ?goal ~(side_ok : f -> bool) ~steps:all_steps ~wanted_sizes ~kinds ~laws ~recursive_ones ~(definitions : definitions) (read_shape : f -> f shape) path (a : f) (b : f) =
  (* A quotient, an inverse or a lift is only what it says if a law holds: the
     relation is an equivalence, the structure is a group, equal classes give
     equal results. The prover says so, but the kernel checks it again, with
     [side_ok], before anything is done with the value. With [goal], this run is
     such a check: whether the law for that value holds. *)
  let side : (f -> f shape -> unit) ref = ref (fun _ _ -> ()) in
  let read f = let shape = read_shape f in !side f shape; shape in
  let path = ref path and facts = ref [] and steps = ref 0 and calls = ref [] in
  let count = ref 0 and whole = ref Set.empty in
  let things : (int, f thing) Hashtbl.t = Hashtbl.create 8 in
  let signs = ref [] and wholes = ref [] and quotients = ref [] and inverses = ref [] in
  let spend () = incr steps; incr all_steps; if !steps > max_steps then stuck "too many steps" in
  let fresh ?(is_whole = false) () =
    let i = !count in
    incr count;
    if is_whole then whole := Set.add i !whole;
    variable i
  in
  let unique () = let i = !count in incr count; Unique i in
  let state () = { facts = Facts.empty; count = 0; used = Set.empty; whole = !whole } in
  (* The variables that the facts give a value *)
  let known_values = ref [] in
  let degree i m = Option.value (List.assoc_opt i m) ~default:0 in
  (* p with e for variable i *)
  let put i e p =
    if not (Set.mem i (variables p)) then p
    else
      M.fold (fun m q sum ->
          let rec power n = if n = 0 then constant Q.one else mul e (power (n - 1)) in
          add sum (mul (add_term (List.remove_assoc i m) q M.empty) (power (degree i m))))
        p M.empty
  in
  let put_all values p = List.fold_left (fun p (i, e) -> put i e p) p values in
  let learn more =
    facts := more @ !facts;
    List.iter
      (function
        | Zero, p ->
          let p = put_all !known_values p in
          let value i =
            let a, b = M.partition (fun m _ -> degree i m > 0) p in
            match M.bindings a with [ ([ (_, 1) ], c) ] -> Some (i, scale (Q.neg (Q.inv c)) b) | _ -> None
          in
          Option.iter (fun found -> known_values := !known_values @ [ found ]) (List.find_map value (Set.elements (variables p)))
        | _ -> ())
      more
  in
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
  (* Which of them may be asked now, for what that is new *)
  let may_ask = ref (fun _ -> true) in
  (* Is this law true for every value of this type? *)
  let hypotheses : (f value * f value * bool) list ref = ref [] in
  let examples = ref [] in  (* for which laws like these are not true *)
  let gaps = ref [] in  (* parts of how much something fails by *)
  let lists : (int, f part) Hashtbl.t = Hashtbl.create 8 in
  (* What a recursive function gave, or what it gives where the law is taken to
     hold. Then nothing is known about the result but what the law says. *)
  let results : ((string * f value) * f value * f value) list ref = ref [] in
  (* Is this the law for a smaller value, which is true? Then there are no errors. *)
  let assuming = ref true in
  (* Is it still the question whether v is of type a? Only the values for which
     a(v) is true matter, so there are no errors here either. *)
  let in_type = ref true in
  let fail what = if !assuming then raise No_such_value else stuck what in
  (* The calls that the law makes itself, and the values it was used for *)
  let is_own = ref true in  (* and not a law that was proven before *)
  let first_calls = ref [] and instances = ref [] in
  let whole_law = ref None and unfolds = ref 0 in
  let curried = ref [] in
  let facts_used = ref [] in
  let trying = ref false in  (* is something looked for, so that [Stuck] is not the end? *)
  (* While a value is looked for: the variables for it, and what must be 0. *)
  let wanted = ref None in
  let same_poly = equal in
  (* p times the n-th power of what variable i is the inverse of, without i *)
  let clear (q, i) p =
    let n = M.fold (fun m _ n -> max n (degree i m)) p 0 in
    let rec power n = if n = 0 then constant Q.one else mul q (power (n - 1)) in
    let term m c = mul (add_term (List.remove_assoc i m) c M.empty) (power (n - degree i m)) in
    (M.fold (fun m c sum -> add sum (term m c)) p M.empty, n)
  in
  (* The same number without variable i, the inverse of q, if q can be cancelled.
     i * q is 1, so p - c * (i * q - 1) is p, whatever c is. *)
  let cancel (q, i) p =
    let total m = List.fold_left (fun n (_, k) -> n + k) 0 m in
    let largest p =
      M.fold (fun m c found -> match found with Some (n, _) when total n > total m -> found | _ -> Some (m, c)) p None
    in
    let one_less = minus (mul (variable i) q) (constant Q.one) in
    let rec go n p =
      match largest (M.filter (fun m _ -> degree i m > 0) p), largest q with
      | None, _ -> Some p
      | Some (m, a), Some (top, c) when n > 0 && List.for_all (fun (j, k) -> degree j m >= k) ((i, 1) :: top) ->
        let rest = List.filter_map (fun (j, k) -> match k - degree j ((i, 1) :: top) with 0 -> None | k -> Some (j, k)) m in
        go (n - 1) (minus p (mul (add_term rest (Q.div a c) M.empty) one_less))
      | _ -> None
    in
    go max_cancelled p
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
          | Some ((q, _) as inverse) -> (
            match cancel inverse p with
            | Some p' -> follows (sign p')
            | None ->
              let p', n = clear inverse p in
              let s = sign p' in
              follows (if n mod 2 = 0 then s else s * sign q))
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
  let tagged : (int, f tagged) Hashtbl.t = Hashtbl.create 8 in
  let rec now = function
    | Any i as v -> (match Hashtbl.find things i with Is v -> now v | Not _ -> v)
    | Tagged_value i as v -> (match Hashtbl.find tagged i with { tag = Some s; content; _ } -> Tag (s, content) | _ -> v)
    | v -> v
  in
  let excluded kind kinds =
    let is_not kind = List.exists (same_kind kind) kinds in
    is_not kind || (match kind with Exactly _ | Of "Integer" -> is_not (Of "Number") | Tagged _ -> is_not (Of "Tagged") | _ -> false)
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
      | List fs -> Cells (List.map (fun f -> One (go f)) fs)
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
      match of_value rest with Cells vs -> Cells (One (of_value head) :: vs) | _ -> stuck "a value")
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
  let is_function = function
    | Lambda _ | Some_function _ | After _ | Folded _ | Same _ | Operation _ | Primitive _ | Restricted _ -> true
    | Known f -> (match read f with Function _ | Builtin _ | Chain _ | Folding _ | On _ | Inverse_in _ | Lift _ | Class_of _ -> true | _ -> false)
    | _ -> false
  in
  let new_number () = Num (fresh ()) and new_integer () = Num (fresh ~is_whole:true ()) in
  let characters = ref [] in
  let new_character () =
    let p = fresh ~is_whole:true () in
    characters := p :: !characters;
    learn [ (Not_positive, scale Q.minus_one p); (Not_positive, minus p (constant (Q.of_int 0x10ffff))) ];
    (* No character has a code from 0xd800 to 0xdfff: these are the surrogates,
       which are no Unicode scalar values. *)
    ignore (choose [ [ (Not_positive, minus p (constant (Q.of_int 0xd7ff))) ]; [ (Not_positive, minus (constant (Q.of_int 0xe000)) p) ] ]);
    Chr p
  in
  let new_list ?length ?made types =
    let length = match length with Some p -> p | None -> fresh ~is_whole:true () in
    learn [ (Not_positive, scale Q.minus_one length) ];
    let i = Hashtbl.length lists in
    Hashtbl.replace lists i { length; is = None; elements = []; types; made };
    i
  in
  let structures : (int, algebra) Hashtbl.t = Hashtbl.create 4 in
  (* What a member is, if that is known by now. Only in a ring. *)
  let letters : (int, Z.t Words.t) Hashtbl.t = Hashtbl.create 8 and letter_count = ref 0 in
  let in_same = ref false in  (* is this `same`, for two values that are found in the same way? *)
  let not_zero = ref [] in  (* sums that are not 0 in this case *)
  let new_structure algebra =
    let s = Hashtbl.length structures in
    Hashtbl.replace structures s algebra;
    s
  in
  let has_two s = Hashtbl.find structures s >= Semiring in
  let owners : (int, int) Hashtbl.t = Hashtbl.create 8 in  (* the structure that it is a member of *)
  let unit_sum = Words.singleton [] Z.one in
  let make_letter s x = Member (s, if has_two s then Ratio (Words.singleton [ x ] Z.one, unit_sum) else Word [ (x, true) ]) in
  let new_member s =
    incr letter_count;
    Hashtbl.replace owners !letter_count s;
    make_letter s !letter_count
  in
  let sum a b = Words.union (fun _ p q -> let r = Z.add p q in if Z.sign r = 0 then None else Some r) a b in
  let minus_sum a = Words.map Z.neg a in
  let product s a b =
    let word u v = if Hashtbl.find structures s = Field then List.sort compare (u @ v) else u @ v in
    Words.fold (fun u p all -> Words.fold (fun v q all -> spend (); sum all (Words.singleton (word u v) (Z.mul p q))) b all) a Words.empty
  in
  (* With what is known by now about its letters *)
  let rec filled s a =
    if not (Words.exists (fun w _ -> List.exists (Hashtbl.mem letters) w) a) then a
    else
      let letter x = match Hashtbl.find_opt letters x with Some a -> a | None -> Words.singleton [ x ] Z.one in
      filled s
        (Words.fold (fun w q all -> sum all (List.fold_left (fun p x -> product s p (letter x)) (Words.singleton [] q) w)) a Words.empty)
  in
  let ratio s = function
    | Ratio (a, b) ->
      let b = filled s b in
      if Words.is_empty b then raise No_such_value;
      (filled s a, b)
    | Word _ -> assert false
  in
  let same_sum = Words.equal Z.equal in
  (* Without what cancels. In an abelian group the order does not matter. *)
  let reduced s w =
    let algebra = Hashtbl.find structures s in
    if algebra < Group then w
    else
      let add w (x, up) = match w with (y, up') :: rest when x = y && up <> up' -> rest | _ -> (x, up) :: w in
      List.rev (List.fold_left add [] (if algebra = Abelian then List.stable_sort (fun (x, _) (y, _) -> compare x y) w else w))
  in
  let same_member s a b =
    match a, b with
    | Word a, Word b -> reduced s a = reduced s b
    | a, b -> let (a, b), (c, d) = (ratio s a, ratio s b) in same_sum (product s a d) (product s c b)
  in
  let map_items = ref (fun _ _ -> assert false) and have_types = ref (fun _ _ -> assert false) in
  let rec word items =
    List.concat_map
      (function
        | One _ as item -> [ item ]
        | Rest i as item -> (
          let part = Hashtbl.find lists i in
          match part.is, part.made with
          | Some items, _ -> word items
          | None, Some (f, from) when word [ Rest from ] <> [ Rest from ] ->
            let items = !map_items f (word [ Rest from ]) in
            part.is <- Some items;
            !have_types part.types items;
            word items
          | _ -> [ item ]))
      items
  in
  let length items =
    List.fold_left (fun n item -> add n (match item with One _ -> constant Q.one | Rest i -> (Hashtbl.find lists i).length)) M.empty items
  in
  let new_tagged () =
    let i = Hashtbl.length tagged in
    Hashtbl.replace tagged i { tag = None; other_tags = []; content = anything () };
    Tagged_value i
  in
  let has_tag i s =
    let t = Hashtbl.find tagged i in
    if t.tag <> None then t.tag = Some s
    else if List.mem s t.other_tags then false
    else begin
      let yes = choose [ []; [] ] = 0 in
      if yes then t.tag <- Some s else t.other_tags <- s :: t.other_tags;
      yes
    end
  in
  let is_plain = function Tagged_value _ | Map _ | Num _ | Chr _ | Truth _ | Parts _ | Cells _ | Tag _ | Class _ -> true | _ -> false in
  (* The value as one of this kind. For another kind it is an error. *)
  let unless_error what v = if is_plain v then fail what else stuck what in
  (* Results that nothing is known about. If one has to be a number, that all
     results of this function are is made a part of the law. *)
  let unknown_results : (int, f) Hashtbl.t = Hashtbl.create 8 in
  let needs i kind =
    match Hashtbl.find_opt unknown_results i with
    | Some f when not (!assuming || List.exists (fun (g, k) -> same f g && k = kind) !kinds) ->
      kinds := (f, kind) :: !kinds;
      raise (Failed "a result of an unknown kind")
    | _ -> ()
  in
  let rec number v =
    match now v with
    | Num p -> p
    | Any i when needs i `Number; false -> assert false
    | Any i as v when is_kind i (Of "Number") new_number -> number v
    | Any _ -> fail "not known to be a number"
    | v -> unless_error "not known to be a number" v
  in
  let rec truth v =
    match now v with
    | Truth b -> b
    | Any i when needs i `Boolean; false -> assert false
    | Any i as v when is_kind i (True_or_false true) (fun () -> Truth true) || is_kind i (True_or_false false) (fun () -> Truth false) -> truth v
    | Any _ -> fail "not known to be a Boolean"
    | v -> unless_error "not known to be a Boolean" v
  in
  let different = ref [] and unlike = ref [] in  (* pairs of lists, or of other things, that are not equal in this case *)
  let is_list i = is_kind i (Of "List") (fun () -> Cells [ Rest (new_list []) ]) in
  let rec list v =
    match now v with
    | Cells items -> word items
    | Any i when needs i `List; false -> assert false
    | Any i as v when is_list i -> list v
    | Any _ -> fail "not known to be a list"
    | v -> unless_error "not known to be a list" v
  in
  (* The same without looking at any case *)
  let depth = ref 0 in  (* a type can be inside itself *)
  let rec same_value v w =
    let before = !depth in
    depth := before + 1;
    Fun.protect ~finally:(fun () -> depth := before) (fun () -> before < 5 && same_here v w)
  and same_here v w =
    let all vs ws = List.compare_lengths vs ws = 0 && List.for_all2 same_value vs ws in
    spend ();
    (match v, w with Known f, Known g -> same f g | _ -> false)
    ||
    match now v, now w with
    | Num p, Num q | Chr p, Chr q -> M.is_empty (put_all !known_values (minus p q))
    | Truth a, Truth b -> a = b
    | Any i, Any j | Some_function i, Some_function j -> i = j
    | Known f, Known g -> same f g
    | Parts vs, Parts ws | Tuples vs, Tuples ws | Common vs, Common ws | After vs, After ws -> all vs ws
    | Cells a, Cells b ->
      let a = word a and b = word b in
      List.compare_lengths a b = 0
      && List.for_all2 (fun a b -> match a, b with One v, One w -> same_value v w | Rest i, Rest j -> i = j | _ -> false) a b
    | Tag (s, v), Tag (t, w) -> s = t && same_value v w
    | Tagged_value i, Tagged_value j -> i = j
    | Class (p, v), Class (q, w) -> same p q && same_value v w
    | Lists v, Lists w -> same_value v w
    | Primitive s, Primitive t -> s = t
    | Primitive s, Known f | Known f, Primitive s -> read f = Builtin s
    | Carrier i, Carrier j -> i = j
    | Operation (i, f), Operation (j, g) -> i = j && f = g
    | Member (i, a), Member (j, b) -> i = j && same_member i a b
    | Restricted (a, b), Restricted (c, d) | Difference (a, b), Difference (c, d) -> same_value a c && same_value b d
    | Functions (a, b), Functions (c, d) -> same_value a c && same_value b d
    | Lambda (ps, body, scope), Lambda (ps', body', scope') ->
      (body == body' || (ps = ps' && Ast.same body body'))
      && List.for_all
           (fun x ->
             List.mem x ps
             ||
             match List.assoc_opt x scope.vars, List.assoc_opt x scope'.vars with
             | Some v, Some w -> same_value v w
             | None, None -> scope.outside == scope'.outside || same_outside body x scope scope'
             | _ -> false)
           (Ast.free_names body)
    | _ -> false
  and same_outside (e : Ast.t) x scope scope' =
    let name = { e with node = Ast.Name x } in
    match scope.outside name, scope'.outside name with Some f, Some g -> same f g | _ -> false
  in
  let rec has_member v =
    match now v with
    | Member _ | Any _ | Tagged_value _ -> true
    | Parts vs -> List.exists has_member vs
    | Tag (_, v) | Class (_, v) -> has_member v
    | Cells items -> List.exists (function One v -> has_member v | Rest _ -> true) items
    | _ -> false
  in
  (* Is this sum 0 in this ring? Its zero and its one differ if it is a field, and
     then a product is only 0 if one of its members is. *)
  let rec is_zero_sum s a =
    let a = filled s a and is_field = Hashtbl.find structures s = Field in
    let is_unit a = Words.for_all (fun w q -> w = [] && Z.equal (Z.abs q) Z.one) a in
    if Words.is_empty a then true
    else if Hashtbl.find structures s < Ring then stuck "a comparison in a semiring"
    else if List.exists (fun (t, b) -> s = t && (let b = filled s b in same_sum a b || same_sum a (minus_sum b))) !not_zero then false
    else if is_field && is_unit a then false
    else
      let shared =
        if not is_field then []
        else
          let words = List.map fst (Words.bindings a) in
          List.filter (fun x -> List.for_all (List.mem x) words) (List.sort_uniq compare (List.hd words))
      in
      match shared with
      | x :: _ when not (same_sum a (Words.singleton [ x ] Z.one)) ->
        let rec without = function y :: rest -> if x = y then rest else y :: without rest | [] -> [] in
        is_zero_sum s (Words.singleton [ x ] Z.one)
        || is_zero_sum s (Words.fold (fun w q b -> Words.add (without w) q b) a Words.empty)
      | _ ->
        if !trying then stuck "a comparison while a value is looked for";
        let yes = choose [ []; [] ] = 0 in
        if yes then begin
          (* A member that this gives the value of *)
          let value w q =
            match w with
            | [ x ] when Z.equal (Z.abs q) Z.one ->
              let rest = Words.remove w a in
              if Words.exists (fun w _ -> List.mem x w) rest then None
              else Some (x, if Z.sign q > 0 then minus_sum rest else rest)
            | _ -> None
          in
          match List.find_map (fun (w, q) -> value w q) (Words.bindings a) with
          | Some (x, b) ->
            Hashtbl.replace letters x b;
            if List.exists (fun (t, b) -> Words.is_empty (filled t b)) !not_zero then raise No_such_value
          | None -> ()
        end
        else not_zero := (s, a) :: !not_zero;
        yes
  in
  (* `=` for members of an unknown structure. In a semigroup these may be
     functions, and then only what its law is about can be compared: products of
     three. A monoid compares x with x, and a ring also compares x with 0. *)
  let equal_members s a b =
    let unknown () = stuck "it may be the same" and algebra = Hashtbl.find structures s in
    if same_member s a b then
      match a with Word w when (algebra = Nothing && not !in_same) || (algebra = Semigroup && List.compare_length_with w 3 < 0) -> unknown () | _ -> true
    else if not (has_two s) then unknown ()
    else
      let (a, _), (b, _) = (ratio s a, ratio s b) in
      if Words.is_empty a then is_zero_sum s b else if Words.is_empty b then is_zero_sum s a else unknown ()
  in
  let operate s op arg =
    let member v = match now v with Member (t, m) when s = t -> m | _ -> stuck "an argument outside the domain" in
    let word v = match member v with Word w -> w | Ratio _ -> assert false in
    let ratio v = ratio s (member v) in
    let make a b = Member (s, Ratio (a, b)) in
    match op, items arg with
    | Join, [ x; y ] -> let a = word x in Member (s, Word (reduced s (a @ word y)))
    | Inverted, [ x ] -> Member (s, Word (reduced s (List.rev_map (fun (x, up) -> (x, not up)) (word x))))
    | Plus, [ x; y ] ->
      let (a, b), (c, d) = (ratio x, ratio y) in
      make (sum (product s a d) (product s c b)) (product s b d)
    | Times, [ x; y ] ->
      let (a, b), (c, d) = (ratio x, ratio y) in
      make (product s a c) (product s b d)
    | Negated, [ x ] -> let a, b = ratio x in make (minus_sum a) b
    | Reciprocal, [ x ] ->
      let a, b = ratio x in
      if is_zero_sum s a then fail "a division by zero";
      make b a
    | _ -> stuck "the number of arguments"
  in
  let neutral s op =
    match op with Join -> Member (s, Word []) | Plus -> Member (s, Ratio (Words.empty, unit_sum)) | _ -> Member (s, Ratio (unit_sum, unit_sum))
  in
  let rec equal a b =
    spend ();
    match now a, now b with
    | Num p, Num q | Chr p, Chr q -> is_zero (minus p q)
    | Truth a, Truth b -> a = b
    | Parts a, Parts b -> List.compare_lengths a b = 0 && List.for_all2 equal a b
    | Cells a, Cells b -> equal_words (word a) (word b)
    | Any i, Any j when i = j -> true
    | Member (s, a), Member (t, b) when s = t -> equal_members s a b
    | Tag (s, a), Tag (t, b) -> s = t && equal a b
    | Tagged_value i, Tagged_value j when i = j -> true
    | (Tagged_value i as a), (Tag (s, _) as b) | (Tag (s, _) as b), (Tagged_value i as a) -> has_tag i s && equal a b
    | Tagged_value _, (Num _ | Chr _ | Truth _ | Parts _ | Cells _) | (Num _ | Chr _ | Truth _ | Parts _ | Cells _), Tagged_value _ -> false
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
    (* There are no errors here, so they are no functions. *)
    | Any i, Any j when !assuming && !wanted = None -> (
      match Hashtbl.find things i, Hashtbl.find things j with
      | Not kinds, Not kinds' ->
        if List.mem (i, j) !unlike || List.mem (j, i) !unlike then false
        else if choose [ []; [] ] = 0 then begin
          Hashtbl.replace things i (Is (Any j));
          Hashtbl.replace things j (Not (kinds @ kinds'));
          true
        end
        else (unlike := (i, j) :: !unlike; false)
      | _ -> assert false)
    | Any i, (Map _ as v) | (Map _ as v), Any i when !wanted = None ->
      is_kind i (unique ()) (fun () -> v)
    | _ -> stuck "`=` of something else"
  and equal_words a b =
    match a, b with
    | One v :: a, One w :: b -> equal v w && equal_words a b
    | Rest i :: a, Rest j :: b when i = j -> equal_words a b
    | Rest i :: a, Rest j :: b when fst (origin i) = fst (origin j) ->
      let from, get = origin i and _, get' = origin j in
      each from (fun x -> if not (equal (get x) (get' x)) then stuck "it may be false inside");
      equal_words a b
    | [], [] -> true
    | [], w | w, [] -> List.for_all is_empty w
    | _ -> (
      match List.rev a, List.rev b with
      | One v :: a, One w :: b -> equal v w && equal_words (List.rev a) (List.rev b)
      | Rest i :: a, Rest j :: b when i = j -> equal_words (List.rev a) (List.rev b)
      | [ Rest i ], w | w, [ Rest i ] ->
        let w = List.rev w in
        if List.mem (Rest i) w then begin
          let once = ref false in
          List.for_all (fun item -> if item = Rest i && not !once then (once := true; true) else is_empty item) w
        end
        else is_this i w
      | _ -> (
        match uncons a, uncons b with
        | Some (v, a), Some (w, b) -> equal v w && equal_words (word a) (word b)
        | None, None -> true
        | _ -> false))
  and is_empty = function One _ -> false | Rest i -> is_zero (Hashtbl.find lists i).length
  (* An unknown list is equal to this one, or it is not. *)
  and is_this i items =
    let part = Hashtbl.find lists i in
    if !wanted <> None then stuck "a list in a value that is looked for";
    let is_known (a, b) =
      let same a b = same_value (Cells a) (Cells b) in
      (same a [ Rest i ] && same b items) || (same b [ Rest i ] && same a items)
    in
    if List.exists is_known !different then false
    else if choose [ [ (Zero, minus part.length (length items)) ]; [] ] = 0 then begin
      part.is <- Some items;
      !have_types part.types items;
      true
    end
    else begin
      different := ([ Rest i ], items) :: !different;
      false
    end
  (* The list that this one is made from, and what gives its elements *)
  and origin i =
    match (Hashtbl.find lists i).made with
    | Some (f, from) -> let i, get = origin from in (i, fun x -> apply f (get x))
    | None -> (i, Fun.id)
  (* Do these elements have type t? If not, there is one that has not. *)
  and have t = function
    | One v -> truth (apply t v)
    | Rest i -> (
      let part = Hashtbl.find lists i in
      match part.is with
      | Some items -> List.for_all (have t) (word items)
      | None ->
        if !wanted <> None then stuck "a list in a value that is looked for";
        List.exists (same_value t) part.types
        ||
        if choose [ []; [ positive part.length ] ] = 0 then (part.types <- t :: part.types; true)
        else if truth (apply t (element part)) then raise No_such_value
        else false)
  (* Any element, or None if this case is about something that cannot be one *)
  and some_element part =
    let x = match part.made with None -> Some (anything ()) | Some (f, from) -> Option.map (apply f) (some_element (Hashtbl.find lists from)) in
    match x with Some x when List.for_all (fun t -> truth (apply t x)) part.types -> Some x | _ -> None
  and element part =
    match some_element part with
    | Some x -> part.elements <- x :: part.elements; x
    | None -> raise No_such_value
  (* The first element and the rest, or None for [] *)
  and uncons = function
    | [] -> None
    | One v :: rest -> Some (v, rest)
    | Rest i :: rest -> (
      let part = Hashtbl.find lists i in
      match part.is with
      | Some items -> uncons (word items @ rest)
      | None ->
        if !wanted <> None then stuck "a list in a value that is looked for";
        match part.made with
        | Some (_, from) -> ignore (uncons [ Rest from ]); uncons (word (Rest i :: rest))
        | None ->
        if is_zero part.length then (part.is <- Some []; uncons rest)
        else begin
          let x = element part in
          let more = new_list ~length:(minus part.length (constant Q.one)) part.types in
          part.is <- Some [ One x; Rest more ];
          Some (x, Rest more :: rest)
        end)
  (* Is it of the same kind as this value? *)
  and like i = function
    | Num p as v -> (
      match to_constant p with
      | Some q -> is_kind i (Exactly q) (fun () -> v)
      | None -> is_kind i (Of "Number") new_number)
    | Chr _ -> is_kind i (Of "Char") new_character
    | Truth b -> is_kind i (True_or_false b) (fun () -> Truth b)
    | Parts vs -> is_tuple i (List.length vs)
    | Cells _ -> is_list i
    | Tag (s, _) -> is_tagged i s
    | _ -> stuck "a value"
  and is_tagged i s = is_kind i (Tagged s) (fun () -> Tag (s, anything ()))
  and is_tuple i n =
    is_kind i (Of_size n) (fun () -> Parts (List.init n (fun _ -> anything ())))
  (* This is evaluated here, though the program may never need it. So in the type
     an error in it does not say that v is not of that type. After that it is no
     difference: here a law only holds if there are no errors in these parts. *)
  and perhaps_unused : 'a. (unit -> 'a) -> 'a = fun value -> if !in_type then proving value else value ()
  (* What is not true if there is an error in it *)
  and proving : 'a. (unit -> 'a) -> 'a = fun value ->
    let before = !assuming in
    assuming := false;
    let v = try value () with Stuck _ as e -> assuming := before; raise e in
    assuming := before;
    v
  and mentions scope e = List.exists (fun (x, _) -> Ast.mentions x e) scope.vars
  and eval scope (e : Ast.t) =
    spend ();
    match e.node with
    | Defer e -> perhaps_unused (fun () -> eval scope e)
    | _ ->
    if not (scope.is_ours || mentions scope e) then match scope.outside e with Some f -> known f | None -> stuck "a part that has no value"
    else
      match e.node with
      | Name x when List.mem_assoc x scope.vars -> List.assoc x scope.vars
      | (Name x | Op x) when scope.is_ours -> Primitive x
      | Paren e | Infix (_, e) | Defers (_, e) -> eval scope e
      | Tuple es -> pack (List.map (eval scope) es)
      | List es -> Cells (List.map (fun e -> One (eval scope e)) es)
      | Fn (ps, body) -> Lambda (ps, body, scope)
      | Get (m, k) -> let m = eval scope m in apply m (eval scope k)
      | Call (f, es) -> (
        let f = eval scope f in
        let es = match es with [ { node = Tuple es; _ } ] -> es | es -> es in
        match f, es with
        | Primitive "and", _ -> Truth (List.for_all (fun e -> truth (eval scope e)) es)
        | Primitive "or", _ -> Truth (List.exists (fun e -> truth (eval scope e)) es)
        | Known g, _ :: _ :: _ when read g = Builtin "and" -> Truth (List.for_all (fun e -> truth (eval scope e)) es)
        | Known g, _ :: _ :: _ when read g = Builtin "or" -> Truth (List.exists (fun e -> truth (eval scope e)) es)
        | _ -> apply f (pack (List.map (eval scope) es)))
      | Let { items; body } ->
        (* A false claim is an error, so there is no answer then. *)
        let claim = function
          | Ast.Claim (_, l, r) ->
            let l = eval scope l in
            if not (with_gap (fun () -> equal l (eval scope r))) then begin
              use_hypotheses ();
              stuck "a claim that may be false"
            end
          | _ -> stuck "a let"
        in
        List.iter claim items;
        eval scope body
      | Map { pairs = [ ({ node = Str s; _ }, v) ]; default = None } -> Tag (s, eval scope v)
      | Map { pairs; default } ->
        let later e () = eval scope e in
        let entries = List.map (fun (k, v) -> (eval scope k, later v)) pairs in
        let rec differ = function
          | [] -> ()
          | (k, _) :: rest -> if List.exists (fun (l, _) -> equal k l) rest then stuck "a key" else differ rest
        in
        differ entries;
        Map (entries, Option.map later default)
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
    let in_same_before = !in_same in
    in_same := false;
    let restore () = calls := before; in_same := in_same_before in
    let v = try eval { scope with vars = List.combine ps args @ scope.vars } body with Stuck _ as e -> restore (); raise e in
    restore ();
    v
  (* What a function of n parameters gets. For anything else than a tuple of
     n parts it fails. *)
  and tuple n arg =
    match now arg with
    | Any i -> if is_tuple i n then items (Any i) else fail "the number of arguments"
    | v -> items v
  and apply f arg =
    spend ();
    match now f with
    | Lambda (ps, body, scope) as f ->
      let go () = enter ps body scope arg in
      if List.memq body !curried then call ("", f) ~body arg go else go ()
    (* x(op) is op(x), and x(op, a, b) is op(x, a, b), for a plain value x. *)
    | (Num _ | Chr _ | Truth _ | Parts _) as x when is_function (now arg) -> apply arg x
    (* x(m) is m(x) for a set or a map m too *)
    | (Num _ | Chr _ | Truth _ | Parts _ | Cells _) as x when (match now arg with Map _ -> true | _ -> false) -> apply arg x
    | (Num _ | Chr _ | Truth _ | Parts _) as x
      when (match now arg with Parts (op :: _ :: _) -> is_function (now op) | _ -> false) -> (
      match now arg with
      | Parts (op :: args) -> apply op (pack (x :: args))
      | _ -> assert false)
    | Map (entries, default) -> look_up entries default arg
    | Tag (s, v) -> look_up [ (text s, fun () -> v) ] None arg
    | Class (q, x) -> (
      match read q with
      | Quotient (s, r) -> Truth (truth (apply (known s) arg) && truth (apply (known r) (Parts [ x; arg ])))
      | _ -> stuck "a class")
    | Some_function i ->
      let a, b, given = Hashtbl.find functions i in
      in_domain a arg;
      (* If it is not known that two members, or two functions, are the same, the
         results may differ. *)
      let rec has_function v =
        match now v with
        | Some_function _ | Lambda _ | After _ -> true
        | Parts vs -> List.exists has_function vs
        | _ -> false
      in
      let compared x = not (has_member arg || has_member x || has_function arg || has_function x) in
      (match List.find_opt (fun (x, _) -> same_value arg x || (compared x && equal arg x)) !given with
       | Some (_, y) -> y
       | None when !wanted <> None -> stuck "a function of a value that is looked for"
       | None when not (!may_ask arg) -> stuck "a new value of a function"
       | None ->
         let y = anything () in
         if not (truth (apply b y)) then raise No_such_value;
         given := (arg, y) :: !given;
         y)
    | After fs -> List.fold_right apply fs arg
    | Folded (op, right) -> (
      match now arg with
        | Parts [] -> fail "no arguments"
        | Parts (x :: rest) when not right -> List.fold_left (fun acc a -> apply op (Parts [ acc; a ])) x rest
        | Parts xs ->
          let rec go = function [ x ] -> x | x :: rest -> let r = go rest in apply op (Parts [ x; r ]) | [] -> assert false in
          go xs
        | (Num _ | Chr _ | Truth _) as x -> x
        | _ -> stuck "a fold of an unknown argument")
    | Same t -> (
      match now t, items arg with
      | Functions (a, b), [ f; g ] -> for_all a (fun x -> truth (apply (Same b) (Parts [ apply f x; apply g x ]))); Truth true
      | t, vs -> (match t with Known f when (match read f with Other _ -> true | _ -> false) -> stuck "`same`"
        | _ ->
          let before = !in_same in
          in_same := true;
          let v = try builtin "=" (Parts vs) with e -> in_same := before; raise e in
          in_same := before;
          v))
    | Primitive name -> builtin name arg
    | Restricted (a, f) ->
      in_domain a arg;
      apply f arg
    | Difference (a, b) -> Truth (truth (apply a arg) && not (truth (apply b arg)))
    | Carrier s -> (
      match now arg with
      | Member (s', _) when s = s' -> Truth true
      | Any i -> Truth (is_kind i (unique ()) (fun () -> new_member s))
      | _ -> stuck "a value of an unknown type")
    | Operation (s, op) -> operate s op arg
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
      | Cells items -> Truth (List.for_all (have t) (word items))
      | Any i -> Truth (is_list i && List.for_all (have t) (list (Any i)))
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
      | Some_function i when (let a', b', _ = Hashtbl.find functions i in same_value a a' && same_value b b') -> Truth true
      | (Lambda _ | Known _ | Some_function _ | After _ | Map _ | Operation _ | Restricted _) as f -> for_all a (fun x -> truth (apply b (apply f x))); Truth true
      | _ -> stuck "a value as a function")
    | Known f -> (
      match read f with
      | Function (ps, body, outside) ->
        let go () = enter ps body { vars = []; outside; is_ours = false } arg in
        if not (recursive f) then go ()
        else (match body.node with
          | Fn (_, inner) -> curried := inner :: !curried; go ()
          | _ -> call ("", Known f) ~body arg go)
      | Chain fs -> List.fold_left (fun x f -> apply (known f) x) arg fs
      | Folding (op, right) -> apply (Folded (known op, right)) arg
      | On (a, f) ->
        in_domain (known a) arg;
        apply (known f) arg
      | Inverse_in (s, op, e) ->
        in_domain (known s) arg;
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
      | Theorem (t, law) ->
        in_domain (known t) arg;
        if not (!assuming || !trying) then assume ~own:false law arg;
        Truth true
      | Class_of q ->
        (match read q with
         | Quotient (s, _) -> in_domain (known s) arg; Class (q, arg)
         | _ -> stuck "a class")
      | Lift (a, f) ->
        in_domain (known a) arg;
        apply (known f) (representative (known a) arg)
      | Builtin name -> builtin name arg
      | Other what -> stuck what
      | _ -> stuck "a value as a function")
    | _ -> stuck "a call of something unknown"
  (* ---- induction ---- *)
  and look_result f arg =
    List.find_map (fun ((s, g), arg', v) -> if s = fst f && same_value (snd f) g && same_value arg arg' then Some v else None) !results
  and remember f arg v = results := (f, arg, v) :: !results; v
  and is_short arg =
    match now arg with
    | Cells items -> (match word items with [ One _ ] -> true | _ -> false)
    | _ -> false
  (* A call of a recursive function. Where the law is used for a smaller value,
     the call has a result, because the law has. It is not followed. *)
  and call ?body f arg ?(unknown = anything) go =
    let is_inside = match body with Some body -> List.memq body !calls | None -> true in
    let first v = (match f with "", Known f when !is_own && not (!in_type || is_inside || !trying) -> has_kinds f v | _ -> ()); v in
    match look_result f arg with
    | Some v -> first v
    | None when !wanted <> None -> go ()
    (* For a list with one element the call says more than that there is a
       result. *)
    | None when !assuming && is_short arg -> remember f arg (first (go ()))
    | None when !assuming && (not (is_known arg)) && not (!in_type && not is_inside) -> 
      let v = unknown () in
      (match f, v with ("", Known f), Any i ->
         Hashtbl.replace unknown_results i f;
         if not (List.exists (same f) !recursive_ones) then recursive_ones := f :: !recursive_ones | _ -> ());
      remember f arg (first v)
    | None ->
      List.iter (use_fact arg) laws;
      if is_inside then use_law f arg;
      if not (is_inside && body <> None) then first_calls := (f, resolved arg) :: !first_calls;
      (match look_result f arg with
       | Some v -> v
       | None ->
         if is_inside && not (is_known arg) then begin
           incr unfolds;
           if !unfolds > (if size = None then 1 else max_unfolds) then
             raise (Failed (if body = None then "a list that is not known" else "a recursive function"))
         end;
         remember f arg (first (go ())))
  (* What the law says about the results of f, next to what it says itself. It
     is about the calls that it makes, and so it is not known inside f. *)
  and has_kinds f v =
    List.iter
      (function
        | g, `Number when same f g -> ignore (number v)
        | g, `List when same f g -> ignore (list v)
        | g, `Boolean when same f g -> ignore (truth v)
        | g, `Whole when same f g -> (
          match now v with
          | Num p -> if not (is_integer p) then fail "not known to be whole"
          | Any i when is_kind i (Of "Number") new_number -> has_kinds f v
          | _ -> ())
        | g, `Count when same f g -> (
          match now v with
          | Num p -> if not (is_integer p) || is_negative p then fail "not known to be 0 or more"
          | Any i when is_kind i (Of "Number") new_number -> has_kinds f v
          | _ -> ())
        | g, `Numbers when same f g -> (
          match now v with
          | Cells items -> if not (List.for_all (have (Primitive "Number")) (word items)) then fail "not known to be numbers"
          | Any i when is_list i -> has_kinds f v
          | _ -> ())
        | _ -> ())
      !kinds
  (* without a number or a list that is not known *)
  and is_known v =
    match now v with
    | Num p | Chr p -> to_constant p <> None
    | Parts vs -> List.for_all is_known vs
    | Cells items -> List.for_all (function One v -> is_known v | Rest _ -> false) (word items)
    | Tag (_, v) | Class (_, v) -> is_known v
    | Any _ -> false
    | _ -> true
  (* Uses a proven law for the arguments of a call, for one of them, or for the
     two parts of a list, as in f(xs ++ [x]), where [x] is given as x or as a list. *)
  and use_fact arg (t, law) =
    let try_ w =
      let before = !trying in
      trying := true;
      let yes = (not (List.exists (fun (l, w') -> l == law && same_value w w') !facts_used)) && (try proving (fun () -> truth (apply (known t) w)) with Stuck _ -> false) in
      trying := before;
      if yes then begin
        facts_used := (law, w) :: !facts_used;
        assume ~own:false law w
      end
    in
    if List.length !facts_used < max_instances then begin
      let one = function [ One x ] -> x | items -> Cells items in
      let rec parts before = function
        | item :: (_ :: _ as after) ->
          let before = before @ [ item ] in
          let as_one = Parts [ one before; one after ] and as_lists = Parts [ Cells before; Cells after ] in
          (match before, after with [ One _ ], _ | _, [ One _ ] -> [ as_one; as_lists ] | _ -> [ as_lists ]) @ parts before after
        | _ -> []
      in
      let all = arg :: (match now arg with Parts vs -> vs | _ -> []) in
      List.iter try_ all;
      List.iter (fun v -> match now v with Cells items -> List.iter try_ (parts [] (word items)) | _ -> ()) all
    end
  (* Uses the law for the values that make one of its calls this one. *)
  and use_law f arg =
    match !whole_law with
    | None -> ()
    | Some v ->
      let sizes_of v =
        match resolved v with
        | Parts vs ->
          let is_sized = function Num _ | Cells _ -> true | _ -> false in
          List.concat (List.mapi (fun i v -> if is_sized v then [ At [ i ] ] else []) vs)
          @ (let is_whole = function Num p -> Kernel.whole (state ()) p | Cells _ -> true | _ -> false in
             match List.filter (fun i -> is_whole (List.nth vs i)) (List.init (List.length vs) Fun.id) with
             | _ :: _ :: _ as all -> [ Sum all ]
             | _ -> [])
          @ [ Inside ]
        | Num _ -> [ At [] ]
        | Cells _ -> [ At []; Inside ]
        | _ -> [ Inside ]
      in
      List.iter (fun s -> if not (List.mem s !wanted_sizes) then wanted_sizes := !wanted_sizes @ [ s ]) (sizes_of v);
      (match size with
       | None -> ()
       | Some size ->
         let use ((s, g), arg') =
           if s = fst f && same_value (snd f) g then begin
             let try_ last =
               let w = replaced (matched ~last arg' arg) v in
               if List.length !instances < max_instances && not (List.exists (same_value w) !instances) then begin
                 instances := w :: !instances;
                 if is_smaller size w v then assume b w
               end
             in
             if size = Inside then (if same_value arg' v && is_smaller size arg v then assume b arg)
             else List.iter try_ [ false; true ]
           end
         in
         List.iter use (List.rev !first_calls))
  and is_smaller size w v =
    let before = !trying in
    trying := true;
    let yes =
      match
        proving @@ fun () ->
        truth (apply (known a) w)
        &&
        if size = Inside then is_in w v
        else
          match size_of size w, size_of size v with
           | Some m, Some n -> is_integer m && is_integer n && is_negative (minus m n) && not (is_negative (minus m (constant (Q.of_int lowest))))
           | _ -> false
      with
      | yes -> yes
      | exception Stuck _ -> false
    in
    trying := before;
    yes
  and is_in w v =
    let within v = same_value w v || is_in w v in
    let rec item = function
      | One v -> within v
      | Rest i ->
        let part = Hashtbl.find lists i in
        List.exists within part.elements || (match part.is with Some items -> List.exists item items | None -> false)
    in
    match now v with Parts vs -> List.exists within vs | Cells items -> List.exists item items | Tag (_, v) -> within v | _ -> false
  and size_of size v =
    match size, now v with
    | At [], Num p -> Some p
    | At [], Cells items -> Some (length (word items))
    | At (i :: more), Parts vs when i < List.length vs -> size_of (At more) (List.nth vs i)
    | Sum all, _ ->
      let add_size n i = match n, size_of (At [ i ]) v with Some n, Some m -> Some (add n m) | _ -> None in
      List.fold_left add_size (Some M.empty) all
    | _ -> None
  (* This law is true for w. It is the one to prove, or a proven one. *)
  and assume ?(own = true) law w =
    let calls_before = !calls and assuming_before = !assuming and own_before = !is_own in
    is_own := own;
    let trying_before = !trying in
    calls := [];
    assuming := true;
    (match truth (apply (known law) w) with
     | true | (exception Stuck _) -> ()
     | false -> raise No_such_value);
    assuming := assuming_before;
    is_own := own_before;
    trying := trying_before;
    calls := calls_before
  (* The value with what is known by now in the place of each Any *)
  and resolved v =
    match now v with
    | Parts vs -> Parts (List.map resolved vs)
    | Tag (s, v) -> Tag (s, resolved v)
    | Class (q, v) -> Class (q, resolved v)
    | Cells items -> Cells (List.map (function One v -> One (resolved v) | rest -> rest) items)
    | v -> v
  (* What the variables in v have to be, so that it is w. This is only a guess. *)
  and matched ~last v w =
    let numbers = ref [] and parts = ref [] and others = ref [] in
    let rec go v w =
      match v, now w with
      | Num p, Num q -> (
        let p = put_all !numbers p in
        let solve i =
          let a, b = M.partition (fun m _ -> degree i m > 0) p in
          match M.bindings a with
          | [ ([ (_, 1) ], c) ] when not (List.mem_assoc i !numbers) -> Some (i, scale (Q.inv c) (minus q b))
          | _ -> None
        in
        let all = Set.elements (variables p) in
        match List.find_map solve (if last then List.rev all else all) with
        | Some found -> numbers := found :: !numbers
        | None -> ())
      | Parts vs, Parts ws when List.compare_lengths vs ws = 0 -> List.iter2 go vs ws
      | Tag (_, v), Tag (_, w) | Class (_, v), Class (_, w) -> go v w
      | Cells vs, Cells ws -> go_items (List.filter (fun item -> word [ item ] <> []) vs) (word ws)
      | Any i, w -> if not (List.mem_assoc i !others) then others := (i, w) :: !others
      | _ -> ()
    and go_items vs ws =
      match vs, ws with
      | One v :: vs, One w :: ws -> go v w; go_items vs ws
      | Rest i :: vs, Rest j :: ws when i = j && vs <> [] -> go_items vs ws
      | [ Rest i ], ws -> (
        match (Hashtbl.find lists i).made, ws with
        | Some (_, i), [ Rest j ] -> (match (Hashtbl.find lists j).made with Some (_, j) -> go_items [ Rest i ] [ Rest j ] | None -> ())
        | Some _, _ -> ()
        | None, _ -> if not (List.mem_assoc i !parts) then parts := (i, ws) :: !parts)
      | _ -> (
        match List.rev vs, List.rev ws with
        | One v :: vs, One w :: ws -> go v w; go_items (List.rev vs) (List.rev ws)
        | Rest i :: vs, Rest j :: ws when i = j -> go_items (List.rev vs) (List.rev ws)
        | _ -> ())
    in
    go v w;
    (!numbers, !parts, !others)
  and replaced (numbers, parts, others) v =
    let rec go v =
      match v with
      | Num p -> Num (put_all numbers p)
      | Parts vs -> Parts (List.map go vs)
      | Tag (s, v) -> Tag (s, go v)
      | Class (q, v) -> Class (q, go v)
      | Cells items ->
        Cells (List.concat_map (function One v -> [ One (go v) ] | Rest i -> (match List.assoc_opt i parts with Some items -> items | None -> [ Rest i ])) items)
      | Any i -> (match List.assoc_opt i others with Some w -> w | None -> v)
      | v -> v
    in
    go v
  (* ---- lists ---- *)
  (* For the part of a list that is not known, `lmap`, `filter` and `fold` are
     recursive functions. *)
  and over_rest name f args i ~unknown ~follow =
    call (name, f) (Parts (args @ [ Cells [ Rest i ] ])) ~unknown (fun () -> follow (uncons [ Rest i ]))
  (* In a list that is not known, this has to be so for every element. *)
  and each i must_hold =
    let part = Hashtbl.find lists i in
    separately (fun () -> Option.iter must_hold (some_element part))
  and lmap f items =
    let item = function
      | One x -> [ One (perhaps_unused (fun () -> apply f x)) ]
      | Rest i -> (
        let made = List.find_opt (fun j -> match (Hashtbl.find lists j).made with Some (g, k) -> i = k && same_value f g | None -> false)
            (List.init (Hashtbl.length lists) Fun.id) in
        match made with
        | Some j -> [ Rest j ]
        | None ->
          each i (fun x -> ignore (apply f x));
          [ Rest (new_list ~length:(Hashtbl.find lists i).length ~made:(f, i) []) ])
    in
    List.concat_map item (word items)
  and filter f items =
    let item = function
      | One x -> if perhaps_unused (fun () -> truth (apply f x)) then [ One x ] else []
      | Rest i ->
        list
          (over_rest "filter" f [] i
             ~unknown:(fun () ->
               each i (fun x -> ignore (truth (apply f x)));
               let part = Hashtbl.find lists i in
               let j = new_list part.types in
               learn [ (Not_positive, minus (Hashtbl.find lists j).length part.length) ];
               Cells [ Rest j ])
             ~follow:(function
               | None -> Cells []
               | Some (x, rest) -> let first = if truth (apply f x) then [ One x ] else [] in Cells (first @ filter f rest)))
    in
    List.concat_map item (word items)
  and fold op start items =
    let next acc = function
      | One x -> apply op (Parts [ acc; x ])
      | Rest i -> (
        let from acc =
          over_rest "fold" op [ acc ] i ~unknown:anything
            ~follow:(function None -> acc | Some (x, rest) -> let acc = apply op (Parts [ acc; x ]) in fold op acc rest)
        in
        (* Adding to acc is adding to 0, and then to acc. If nothing is added,
           acc may be something else than a number. *)
        match op with
        | Known f when read f = Builtin "+" ->
          let acc = perhaps_unused (fun () -> number acc) in
          Num (add acc (number (from (Num M.empty))))
        | Known f when read f = Builtin "*" ->
          let acc = perhaps_unused (fun () -> number acc) in
          Num (mul acc (number (from (Num (constant Q.one)))))
        | Known f when read f = Builtin "cat" ->
          let acc = perhaps_unused (fun () -> list acc) in
          Cells (acc @ list (from (Cells [])))
        | _ -> from acc)
    in
    List.fold_left next start (word items)
  (* The first n elements, and the rest *)
  and cut n items =
    if not (is_integer n) || is_negative n then fail "a number of elements";
    let rec go n = function
      | [] -> ([], [])
      | items when is_zero n -> ([], items)
      | (One _ as x) :: rest -> let before, after = go (minus n (constant Q.one)) rest in (x :: before, after)
      | Rest i :: rest ->
        let part = Hashtbl.find lists i in
        let more = minus n part.length in
        if part.is <> None then go n (word (Rest i :: rest))
        else if not (is_negative more) then let before, after = go more rest in (Rest i :: before, after)
        else if part.made <> None || to_constant n <> None then (ignore (uncons [ Rest i ]); go n (word (Rest i :: rest)))
        else begin
          let before = Rest (new_list ~length:n part.types) and after = Rest (new_list ~length:(scale Q.minus_one more) part.types) in
          part.is <- Some [ before; after ];
          ([ before ], after :: rest)
        end
    in
    go n (word items)
  (* What the function in lift(a, f) gets *)
  and representative a arg =
    match now a, now arg with
    | Known q, Class (p, x) when same p q -> x
    | Known q, _ when (match read q with Quotient _ -> true | _ -> false) -> stuck "a class"
    | Tuples ts, Parts vs when List.compare_lengths ts vs = 0 -> Parts (List.map2 representative ts vs)
    | Tuples _, _ -> stuck "a class"
    | _, v -> v
  (* This is true for all values of type t, or there is no answer. *)
  and for_all t is_true =
    separately (fun () ->
        let x = anything () in
        if is_member t x && not (examples := x :: !examples; with_gap (fun () -> is_true x)) then begin
          use_hypotheses ();
          stuck "it may be false inside"
        end)
  (* A call for something outside the domain has no result, so this has to be
     proven, also where the call is a part of a type. *)
  and in_domain t arg =
    let before = !in_type in
    in_type := false;
    let yes =
      Fun.protect ~finally:(fun () -> in_type := before) (fun () ->
          proving (fun () -> with_gap (fun () -> truth (apply t arg)) || (use_hypotheses (); false)))
    in
    if not yes then begin
      (* It can be the result of a recursive function, of which it is not known yet
         that it is a number. *)
      let rec look v = match now v with Parts vs -> List.iter look vs | Any i -> ignore (needs i `Number) | _ -> () in
      look arg;
      stuck "an argument outside the domain"
    end
  (* If this is false, a part of how much it fails by is one of the gaps. *)
  and with_gap is_true =
    let before = !signs in
    let yes = is_true () in
    let rec last = function
      | l when l == before -> ()
      | (p, s) :: _ when s <> 0 && to_constant p = None -> gaps := Num (scale (Q.of_ints s 4) p) :: !gaps
      | _ :: l -> last l
      | [] -> ()
    in
    if not yes then last !signs;
    yes
  (* sub(t, law): in one case it is true. In the other there is a value of type
     t for which the law is not true. *)
  and known_for_all t law = List.find_opt (fun (t', law', _) -> same_value t t' && same_value law law') !hypotheses
  and is_true_for_all t law =
    match known_for_all t law with
    | Some (_, _, yes) -> yes
    | None ->
      let yes = choose [ []; [] ] = 0 in
      hypotheses := (t, law, yes) :: !hypotheses;
      if not (yes || !in_type || !assuming) then begin
        let x = anything () in
        if not (is_member t x) || (examples := x :: !examples; with_gap (fun () -> truth (apply law x))) then raise No_such_value
      end;
      yes
  (* Uses the hypotheses that are true for values that functions were asked for,
     and then also for the gaps: if |a - b| > d, then something that is nearer to
     both shows that they are apart. *)
  and use_hypotheses () =
    let gaps = List.filteri (fun i _ -> i < 2) !gaps in
    let true_ones = List.filter (fun (_, _, yes) -> yes) !hypotheses in
    if true_ones <> [] && not !trying then begin
      let add_new xs x = if List.exists (same_value x) xs then xs else xs @ [ x ] in
      let given () = Hashtbl.fold (fun _ (_, _, given) xs -> List.rev_map fst !given @ xs) functions [] in
      let examples = List.fold_left add_new [] (List.concat_map items !examples) in
      let asked = List.fold_left add_new examples (List.concat_map items (given ())) in
      let asked = List.filteri (fun i _ -> i < max_values) asked in
      let attempt f = try Some (f ()) with Stuck _ -> None in
      let use values is_wanted (t, law, _) =
        let types = match now t with Tuples ts -> ts | _ -> [ t ] in
        let rec choices = function
          | [] -> [ [] ]
          | t :: ts ->
            let rest = choices ts in
            let is_one x = attempt (fun () -> truth (apply t x)) = Some true in
            List.concat_map (fun x -> if is_one x then List.map (List.cons x) rest else []) values
        in
        List.concat_map
          (fun xs -> Option.value (attempt (fun () -> follows_from law (pack xs))) ~default:[])
          (List.filter is_wanted (choices types))
      in
      let all values is_wanted =
        (* One by one, because fewer conditions are easier to refute *)
        List.iter
          (fun hypothesis ->
            let is_new (r, p) =
              (match to_constant p with Some q -> Q.sign q > 0 || (r = Negative && Q.sign q = 0) | None -> true)
              && not (List.exists (fun (r', q) -> r = r' && same_poly p q) !facts)
            in
            match List.filter is_new (use values is_wanted hypothesis) with [] -> () | facts -> ignore (choose [ facts ]))
          true_ones
      in
      trying := true;
      may_ask := (fun _ -> false);
      (* The examples alone are often enough. *)
      if examples <> [] then all examples (fun _ -> true);
      all asked (fun xs -> not (List.for_all (fun x -> List.memq x examples) xs));
      (* What a law about one value says of a gap, if no function is asked for it *)
      if asked <> [] then all gaps (function [ _ ] -> true | _ -> false);
      may_ask := (fun x -> List.exists (same_value x) gaps);
      (* A gap can be equal to another value in this case, so this is about where it comes from. *)
      let is_gap x = List.memq x gaps in
      if gaps <> [] then all (asked @ gaps) (fun xs -> List.exists is_gap xs && (asked = [] || not (List.for_all is_gap xs)));
      may_ask := (fun _ -> true);
      trying := false
    end
  (* Conditions on numbers that hold because law(arg) is true. They are only read
     from it, so that there is no case for each of them. *)
  and follows_from law arg =
    let value yes v = if truth v <> yes then raise No_such_value else [] in
    let rec from_body yes ps body scope arg =
      let args = match ps with [ _ ] -> [ arg ] | ps -> tuple (List.length ps) arg in
      from yes { scope with vars = List.combine ps args @ scope.vars } body
    and from_call yes f arg =
      match now f with
      | Lambda (ps, body, scope) -> from_body yes ps body scope arg
      | Known g as f -> (
        match read g with
        | Theorem (t, law) when yes && truth (apply (known t) arg) -> from_call yes (known law) arg
        | Function (ps, body, outside) when not (recursive g) -> from_body yes ps body { vars = []; outside; is_ours = false } arg
        | _ -> value yes (apply f arg))
      | f -> value yes (apply f arg)
    and from yes scope (e : Ast.t) =
      match e.node with
      | Call (f, es) -> (
        let f = now (eval scope f) in
        let name = match f with Known g -> (match read g with Builtin s -> s | _ -> "") | Primitive s -> s | _ -> "" in
        match name, es with
        | "not", [ e ] -> from (not yes) scope e
        | "and", _ when yes -> List.concat_map (from yes scope) es
        | "or", _ when not yes -> List.concat_map (from yes scope) es
        | ("<" | ">"), [ x; y ] ->
          let x = eval scope x in
          let y = eval scope y in
          let p = if name = "<" then difference x y else difference y x in
          [ (if yes then negative p else (Not_positive, scale Q.minus_one p)) ]
        | "", _ -> from_call yes f (pack (List.map (eval scope) es))
        | _ -> value yes (eval scope e))
      (* An `if`, such as a theorem with conditions *)
      | Get ({ node = Map { pairs = [ ({ node = Bool a; _ }, v); ({ node = Bool b; _ }, v') ]; default = None }; _ }, k) when a <> b ->
        from yes scope (if truth (eval scope k) = a then v else v')
      | _ -> value yes (eval scope e)
    in
    from_call true law arg
  (* As for the value of the law itself: if there is an error in the type, x is
     not in it. Not while something is tried, because that would end the case. *)
  and is_member t x =
    if !trying then truth (apply t x)
    else begin
      let before = !assuming and in_type_before = !in_type in
      assuming := true;
      in_type := true;
      let yes = try truth (apply t x) with Stuck _ as e -> assuming := before; in_type := in_type_before; raise e in
      assuming := before;
      in_type := in_type_before;
      yes
    end
  (* Something that has to be so for any choices in it. It is a case of its own,
     which ends there. While something is tried, it is done in every case. *)
  and separately must_hold =
    let before = !assuming in
    assuming := false;
    if !trying then must_hold ()
    else if choose [ []; [] ] = 0 then begin
      (match must_hold () with () -> () | exception Stuck why -> raise (Failed why));
      raise No_such_value
    end;
    assuming := before
  (* A value of type t for which all of this is true. How it is found does not
     matter, because it is tried. *)
  and find_value t conditions =
    if !assuming && not !in_type then stuck "a value that has to be found";
    let before = !trying and before' = !assuming in
    trying := true;
    assuming := false;
    let suits y = try truth (apply t y) && List.for_all (fun is_true -> is_true y) conditions with Stuck _ -> false in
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
    | Some y -> trying := before; assuming := before'; y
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
    | Carrier s -> some_members s
    | Difference (t, _) -> members t
    | Tuples ts ->
      let each = List.map members ts in
      (* The first ones of each, so that there are not too many *)
      let rec most n = if List.fold_left (fun all vs -> all * min n (List.length vs)) 1 each <= max_tried then n else most (n - 1) in
      let first = let n = most max_tried in List.map (List.filteri (fun i _ -> i < n)) each in
      let all = List.fold_right (fun vs rest -> List.concat_map (fun v -> List.map (fun vs -> v :: vs) rest) vs) first [ [] ] in
      List.map (fun vs -> Parts vs) all
    | Common ts -> (match List.filter (( <> ) []) (List.map members ts) with [] -> [] | vs :: _ -> vs)
    | Known f -> (match read f with Quotient (s, _) -> List.map (fun v -> Class (f, v)) (members (known s)) | _ -> [])
    | _ -> []
  (* Members that are made of those that there are *)
  and some_members s =
    let algebra = Hashtbl.find structures s in
    let all = List.init !letter_count succ in
    let ones = List.filter (fun x -> Hashtbl.find_opt owners x = Some s) all in
    if has_two s then begin
      let ones = List.map (fun x -> make_letter s x) ones in
      let signed = if algebra < Ring then ones else ones @ List.map (operate s Negated) ones in
      let below =
        if algebra < Field then []
        else List.filter_map (fun (t, a) -> if s = t then Some (Member (s, Ratio (unit_sum, a))) else None) !not_zero
      in
      let pairs op vs = List.concat_map (fun v -> List.map (fun w -> operate s op (Parts [ v; w ])) signed) vs in
      (neutral s Plus :: neutral s Times :: signed) @ below @ pairs Times below @ pairs Times signed @ pairs Plus signed
    end
    else begin
      let ones = List.concat_map (fun x -> if algebra < Group then [ [ (x, true) ] ] else [ [ (x, true) ]; [ (x, false) ] ]) ones in
      let pairs = if algebra < Group then [] else List.concat_map (fun v -> List.map (fun w -> v @ w) ones) ones in
      let neutral = if algebra < Monoid then [] else [ [] ] in
      List.map (fun w -> Member (s, Word (reduced s w))) (neutral @ ones @ pairs)
    end
  (* ---- structures ---- *)
  (* Is it one of these structures? By definition, it is if it follows the laws. *)
  and is_structure name { parts; laws } arg =
    match now arg with
    | Any i -> (
      match List.assoc_opt name algebras with
      | None when name <> "Magma" -> stuck ("`" ^ name ^ "`")
      | algebra ->
        Truth
          (is_kind i (Of name) (fun () ->
               let s = new_structure (Option.value algebra ~default:Semigroup) in
               let one op = [ Operation (s, op); neutral s op ] in
               Parts
                 (Carrier s
                 ::
                 (match algebra with
                  | None ->
                    let n = Hashtbl.length functions in
                    Hashtbl.replace functions n (Tuples [ Carrier s; Carrier s ], Carrier s, ref []);
                    [ Some_function n ]
                  | Some (Nothing | Semigroup) -> [ Operation (s, Join) ]
                  | Some (Monoid | Group | Abelian) -> one Join
                  | Some (Semiring | Ring | Field) -> one Plus @ one Times)))))
    | _ ->
      let split _ n v = match now v with Parts vs when List.length vs = n -> vs | _ -> stuck "the parts of a structure" in
      let vars = match parts ~split (items arg) with vars -> vars | exception Invalid_argument _ -> fail "the parts of a structure" in
      let scope = { vars; outside = (fun _ -> None); is_ours = true } in
      List.iter
        (fun (sets, test) ->
          let t = match List.map (fun x -> List.assoc x vars) sets with [ t ] -> t | ts -> Tuples ts in
          for_all t (fun v -> truth (apply (eval scope test) v)))
        laws;
      Truth true
  (* inverse(S, op, e), where these are of an unknown structure *)
  and inverse_of set op e =
    match now set, now op with
    | Carrier s, Operation (t, Join) when s = t && Hashtbl.find structures s >= Group && same_value e (neutral s Join) -> Operation (s, Inverted)
    | Carrier s, Operation (t, Plus) when s = t && Hashtbl.find structures s >= Ring && same_value e (neutral s Plus) -> Operation (s, Negated)
    | Difference (set, but), Operation (s, Times)
      when Hashtbl.find structures s = Field && same_value set (Carrier s) && same_value e (neutral s Times)
           && (match now but with Map ([ (x, _) ], None) -> same_value x (neutral s Plus) | _ -> false) -> Operation (s, Reciprocal)
    | _ -> stuck "`inverse`"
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
    | "Tagged", (Tag _ | Tagged_value _), _ -> Truth true
    | "Tagged", Any i, _ -> Truth (is_kind i (Of "Tagged") new_tagged)
    | ("Number" | "Integer" | "Char"), (Tagged_value _ | Tag _ | Class _ | Map _), _
    | ("Number" | "Integer" | "Char" | "Tagged"), (Num _ | Chr _ | Truth _ | Parts _ | Cells _), _ -> Truth false
    | "product", _, (_ :: _ :: _ as ts) -> Tuples ts
    | "List", t, _ -> Lists t
    | ".", _, (_ :: _ :: _ as fs) ->
      let fs = List.map now fs in
      if List.for_all (function Map _ -> true | f -> is_function f) fs then After fs else stuck "not known to be a function"
    | "..", _, (_ :: _ :: _ as fs) -> builtin "." (Parts (List.rev fs))
    | "functions", _, [ a; b ] -> Functions (a, b)
    | "foldl", _, [ op ] -> Folded (op, false)
    | "foldr", _, [ op ] -> Folded (op, true)
    | "functions", _, a :: (_ :: _ :: _ as rest) -> Functions (a, builtin name (Parts rest))
    | "inter", _, (_ :: _ as ts) -> Common ts
    | "sub", _, [ a; b ] -> (
      match now a, now b with
      | Common (t :: conditions), Map ([], None) ->
        ignore (find_value t (List.map (fun c y -> truth (apply c y)) conditions));
        Truth false
      | a, b when not !trying || known_for_all a b <> None -> Truth (is_true_for_all a b)
      | a, b -> for_all a (fun x -> truth (apply b x)); Truth true)
    | ("just" | "ok" | "err" | "left" | "right"), v, _ -> Tag (name, v)
    | "tag", Tag (s, _), _ -> text s
    | "char", Num p, _ ->
      let below n = is_negative (minus p (constant (Q.of_int n))) in
      if List.exists (fun q -> M.is_empty (put_all !known_values (minus p q))) !characters then Chr p
      else if is_integer p && not (below 0) && (below 0xd800 || (not (below 0xe000) && below 0x110000)) then Chr p
      else stuck "a character that does not exist"
    | "match", _, [ m; r ] -> (
      (* Is it one of the tags that m has? *)
      (match now r, now m with
       | Tagged_value i, Map (entries, _) -> List.iter (fun (k, _) -> match name_in k with Some s -> ignore (has_tag i s) | None -> ()) entries
       | Tagged_value i, Tag (s, _) -> ignore (has_tag i s)
       | _ -> ());
      match now r, now m with
      | Tag (s, v), _ -> apply (apply m (text s)) v
      | Tagged_value i, Map (entries, Some default)
        when List.for_all (fun (k, _) -> name_in k <> None) entries -> apply (default ()) (Hashtbl.find tagged i).content
      | Tagged_value _, Map (entries, None) when List.for_all (fun (k, _) -> name_in k <> None) entries -> fail "a missing name"
      | Tagged_value _, Tag _ -> fail "a missing name"
      | _ -> stuck "not known to be tagged")
    | "id", v, _ -> v
    | "same", t, _ -> Same t
    | "len", v, _ -> Num (length (list v))
    | "head", v, _ -> (match uncons (list v) with Some (x, _) -> x | None -> fail "`head` of an empty list")
    | "tail", v, _ -> (match uncons (list v) with Some (_, rest) -> Cells rest | None -> fail "`tail` of an empty list")
    | "cat", _, vs -> Cells (List.concat_map list vs)
    | "take", _, [ n; l ] -> let n = number n in Cells (fst (cut n (list l)))
    | "split", _, [ l; n ] -> let n = number n in let before, after = cut n (list l) in Parts [ Cells before; Cells after ]
    | "lmap", _, [ f; l ] -> Cells (lmap (now f) (list l))
    | "filter", _, [ f; l ] -> Cells (filter (now f) (list l))
    | "fold", _, [ op; start; l ] -> fold (now op) start (list l)
    | "+", _, vs -> Num (List.fold_left (fun sum v -> add sum (number v)) M.empty vs)
    | "*", _, vs -> Num (List.fold_left (fun product v -> mul product (number v)) one vs)
    | "-", _, [ x; y ] -> Num (difference x y)
    (* -(x, a, b) is -(-(x, a), b), and the same for /. A → B → C is A → (B → C). *)
    | ("-" | "/"), _, x :: (_ :: _ :: _ as rest) ->
      List.fold_left (fun acc y -> builtin name (Parts [ acc; y ])) x rest
    | "/", _, [ x; y ] ->
      let x = number x and y = number y in
      if is_zero y then fail "a division by zero";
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
    | "≠", _, (_ :: _ :: _ :: _ as vs) -> Truth (List.for_all (fun (x, y) -> not (equal x y)) (Ast.ordered_pairs vs))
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
    | "×", _, (_ :: _ :: _ as ts) -> Tuples ts
    | "the types of Axm", Any i, _ -> Truth (is_kind i (unique ()) (fun () -> Carrier (new_structure Nothing)))
    (* As wherever a type is needed: any function *)
    | "the types of Axm", (Carrier _ | Functions _ | Lists _ | Tuples _), _ -> Truth true
    | "the types of Axm", t, _ when is_function t -> Truth true
    | "the types of Axm", Map (entries, None), _ when List.for_all (fun (_, v) -> match now (v ()) with Truth _ -> true | _ -> false) entries ->
      Truth true
    | "diff", _, [ a; b ] -> Difference (a, b)
    | "on", _, [ a; f ] -> Restricted (a, f)
    | "inverse", _, [ s; op; e ] -> inverse_of s op e
    | _ -> (
      match definitions name with
      | Some definition -> is_structure name definition arg
      | None -> stuck ("`" ^ name ^ "`"))
  (* The string that this is, if it is known *)
  and name_in v =
    match now v with
    | Cells items ->
      let letter = function
        | One c -> (match now c with Chr p -> Option.map (fun q -> Lexer.encode (Q.to_int q)) (to_constant p) | _ -> None)
        | Rest _ -> None
      in
      let letters = List.map letter items in
      if List.mem None letters then None else Some (String.concat "" (List.filter_map Fun.id letters))
    | _ -> None
  and difference x y =
    match now x, now y with
    | Chr p, Chr q -> minus p q
    | (Any i, Chr _ | Chr _, Any i) when is_kind i (Of "Char") new_character -> difference x y
    | _ -> minus (number x) (number y)
  in
  map_items := lmap;
  (* The laws without which a quotient, an inverse or a lift means something else *)
  let side_checked = ref [] in
  let well_defined a g =
    (* For each quotient in a, two members x and y with r(x, y); for each other
       part, one value. *)
    let rec sides t =
      match now t with
      | Known q -> (
        match read q with
        | Quotient (s, r) -> `Classes (known s, known r)
        | _ -> `Plain t)
      | Tuples ts -> `Parts (List.map sides ts)
      | t -> `Plain t
    in
    let shape = sides a in
    let rec types = function `Classes (s, _) -> [ s; s ] | `Plain t -> [ t ] | `Parts ss -> List.concat_map types ss in
    let all = types shape in
    let t, split = match all with [ t ] -> (t, fun v -> [ v ]) | ts -> (Tuples ts, items) in
    for_all t (fun v ->
        let vs = ref (split v) in
        let next () = match !vs with v :: rest -> vs := rest; v | [] -> stuck "the parts of a lift" in
        let related = ref true in
        let rec values = function
          | `Classes (_, r) ->
            let x = next () in
            let y = next () in
            related := !related && truth (apply r (Parts [ x; y ]));
            (x, y)
          | `Plain _ -> let z = next () in (z, z)
          | `Parts ss -> let l, r = List.split (List.map values ss) in (pack l, pack r)
        in
        let x, y = values shape in
        (not !related) || equal (apply g x) (apply g y));
    true
  in
  let side_law f =
    match read_shape f with
    | Quotient (s, r) -> truth (builtin "Equivalence" (Parts [ known s; known r ]))
    | Inverse_in (s, op, e) -> truth (builtin "Group" (Parts [ known s; known op; known e ]))
    | Lift (a, g) -> well_defined (known a) (known g)
    | _ -> false
  in
  (side :=
     fun f shape ->
       if not (List.memq f !side_checked) then begin
         side_checked := f :: !side_checked;
         let what = match shape with Quotient _ -> Some "a quotient" | Inverse_in _ -> Some "an inverse" | Lift _ -> Some "a lift" | _ -> None in
         match what with
         | Some what when not (side_ok f) -> raise (Failed (what ^ " that the kernel did not check"))
         | _ -> ()
       end);
  (have_types := fun types items -> if not (List.for_all (fun t -> List.for_all (have t) items) types) then raise No_such_value);
  let v = anything () in
  let answer () =
    match goal with
    | Some f ->
      assuming := false;
      in_type := false;
      side_law f
    | None ->
    if truth (apply (known a) v) then begin
      assuming := false;
      in_type := false;
      calls := [];
      whole_law := Some (resolved v);
      first_calls := [];
      with_gap (fun () -> truth (apply (known b) v)) || (use_hypotheses (); false)
    end
    else true
  in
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
let check_by ?size ?goal ~side_ok ~steps ~wanted_sizes ~kinds ~laws ~recursive_ones ~definitions read ~same ~recursive ~(refute : refute) a b =
  let runs = ref 0 in
  let rec go path =
    incr runs;
    if !runs > max_runs || List.compare_length_with path max_choices > 0 || !steps > max_all_steps then stuck "too many cases";
    match run ?size ?goal ~side_ok ~steps ~wanted_sizes ~kinds ~laws ~recursive_ones ~definitions ~same ~recursive read (List.rev path) a b with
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
  match go [] with () -> Ok () | exception (Stuck why | Failed why) -> Error why

(* What the kernel found about the laws of quotients, inverses and lifts, the
   last ones first *)
let sides : (Obj.t list * bool) list ref = ref []
let max_sides = 100

(* First without induction. If that comes to a recursive function, or to a list
   that is not known, it is tried for each size. After that, all of this is done
   with the help of [facts]: laws that are proven, each with its type. There are
   some choices of them to try. *)
let check read ~definitions ~same ~recursive ~facts ~refute a b =
  let steps = ref 0 and wanted_sizes = ref [] and kinds = ref [] and recursive_ones = ref [] in
  (* Whether the law for a quotient, an inverse or a lift holds, see [run]. Each
     is checked by runs of its own, with no facts, so the answer is about the
     value alone and is kept for the next laws. Until there is an answer, it is
     no. *)
  let rec side_ok f =
    (* The same parts are the same law, also in a value made again. *)
    let key =
      List.map Obj.repr
        (match read f with Quotient (s, r) -> [ s; r ] | Inverse_in (s, op, e) -> [ s; op; e ] | Lift (a, g) -> [ a; g ] | _ -> [ f ])
      @ [ Obj.repr (match read f with Quotient _ -> 0 | Inverse_in _ -> 1 | Lift _ -> 2 | _ -> 3) ]
    in
    let is_key k = List.compare_lengths k key = 0 && List.for_all2 ( == ) k key in
    match List.find_opt (fun (k, _) -> is_key k) !sides with
    | Some (_, yes) -> yes
    | None ->
      let keep yes = sides := (key, yes) :: List.filteri (fun i (k, _) -> i < max_sides && not (is_key k)) !sides in
      keep false;
      let yes =
        check_by ~goal:f ~side_ok ~steps:(ref 0) ~wanted_sizes:(ref []) ~kinds:(ref []) ~laws:[] ~recursive_ones:(ref [])
          ~definitions read ~same ~recursive ~refute a b
        = Ok ()
      in
      keep yes;
      yes
  in
  let attempt ?size facts = check_by ?size ~side_ok ~steps ~wanted_sizes ~kinds ~laws:facts ~recursive_ones ~definitions read ~same ~recursive ~refute a b in
  let by facts size =
    let rec go () =
      let before = !kinds in
      attempt ~size facts = Ok () || (!kinds != before && go ())
    in
    let start with_ = kinds := with_; go () in
    let some_kind fs = fs <> [] && List.exists (fun kind -> start (List.map (fun f -> (f, kind)) fs)) [ `Whole; `Count; `Numbers ] in
    start []
    || some_kind !recursive_ones
    (* One of them can count the steps of another one. *)
    || (match !recursive_ones with [] | [ _ ] -> false | fs -> List.exists (fun f -> some_kind [ f ]) fs)
  in
  match attempt [] with
  | Ok () -> Ok ()
  | Error why ->
    if !wanted_sizes = [] then Error why
    else if List.exists (by []) !wanted_sizes then Ok ()
    else
      let with_ facts =
        steps := 0;
        kinds := [];
        facts <> [] && (attempt facts = Ok () || List.exists (by facts) !wanted_sizes)
      in
      if List.exists with_ (facts ()) then Ok () else Error why

(* Laws about all types and all functions, such as those of the category Axm.
   A law is run once, with symbols in place of the types and functions, and two
   sides are the same if they come out as the same expression:

     .(.(f, g), h)(x)  and  .(f, .(g, h))(x)  are both  f(g(h(x)))

   When the law looks into an unknown value, as `match` does, it is run again
   for every form that the type of the value allows. What is not understood
   gives No_answer, so nothing is proven by mistake. This never finds that a law
   is false.

   Laws about all structures of a kind, such as all groups, are run in the same
   way. The members of an unknown structure are words of symbols, because two
   expressions are equal in every monoid if and only if they are the same word.
   In a group, x next to its inverse cancels, and in an abelian group the order
   does not matter. The members of a ring are sums of words with coefficients, and
   those of a field are fractions of these. *)

open Subtype

exception No_answer
exception No_value  (* there are no values like this *)

type 'f term =
  | Known of 'f  (* without symbols *)
  | Num of Q.t
  | Truth of bool
  | Tuple of 'f term list
  | Tag of string * 'f term  (* just(x), ... *)
  | Nil
  | Cons of 'f term * 'f term
  | Mapped of 'f term * 'f term * 'f term
      (* lmap(f, xs), and the type of the elements of xs, which is unknown *)
  | Lambda of string list * Ast.t * 'f scope
  | Later of Ast.t * 'f scope  (* the argument for a parameter written defer(x); only in [vars] *)
  | Chain of 'f term list  (* in execution order *)
  | Single of 'f term * 'f term list * int
      (* what f does with one element of the list in this place, if it is a
         function that goes through a list as lmap does: see [by_elements] *)
  | Record of (string * 'f lazy_term) list * 'f lazy_term option  (* map((just, ...), (_, ...)) *)
  | Same of 'f term  (* see Builtins.same_in *)
  | Builtin of string
  | On of 'f term * 'f term
  (* An unknown structure: its operation, the function that gives inverses, and
     a member as the product of others, or of their inverses if the Boolean is
     false. A product of one is written without Word. *)
  | Operation of 'f structure
  | Inverse of 'f structure
  | Word of 'f structure * ('f term * bool) list
  (* The same for two operations: they are the functions for x + y, x * y, -x and
     1/x. A member is a fraction, and 1 is below it if it is not in a field. *)
  | Plus of 'f structure
  | Times of 'f structure
  | Negative of 'f structure
  | Reciprocal of 'f structure
  | Fraction of 'f structure * 'f sum * 'f sum
  (* Types *)
  | Type of int  (* any type *)
  | Arrow of 'f term * 'f term
  | Product of 'f term list
  | Many of 'f term  (* List(a) *)
  | Inter of 'f term list
  | Diff of 'f term * 'f term
  | Set of 'f term list
  | Anything  (* about these values nothing is known *)
  (* Unknown values, with their types: a symbol, and what a function gives *)
  | Var of int * 'f term
  | Result of 'f term * 'f term * 'f term

(* Words with coefficients that are not 0. No word is there twice. In a semiring
   every coefficient is positive, because there is nothing to make another. *)
and 'f sum = (Z.t * 'f term list) list

and 'f structure = { kind : Structure.kind; set : 'f term }  (* set is a Type *)

and 'f lazy_term = unit -> 'f term
and 'f scope = { vars : (string * 'f term) list; outside : Ast.t -> 'f option; from : 'f option }

let max_runs = 500

(* The name of the type of the objects of Axm. *)
let objects = "the types of Axm"

let kind w f = Option.bind (w.name f) (fun s -> List.assoc_opt s Structure.kinds)

(* One run of the law. [choose n] picks one of n forms. *)
let run w ~choose sets law =
  let count = ref 0 in
  let fresh t = incr count; Var (!count, t) in
  let forms = ref [] in
  let structures = ref [] in
  (* Sums that are not 0 in this run *)
  let nonzero = ref [] in
  (* Whether a value is only being tried, see [has_member] *)
  let trying = ref false in
  (* Calls for the rest of a list, that are not followed. See [by_elements]. *)
  let assumed = ref [] in
  (* The symbols for values that exist where the law is now. *)
  let here = ref [] in
  let name f = w.name f in
  let expose = function
    | Known f as t -> (
      let tuple fs = List.map (fun f -> Known f) fs in
      let get f () = match f () with Some f -> Known f | None -> raise No_answer in
      match w.constant f with
      | Some (`Num q) -> Num q
      | Some (`Bool b) -> Truth b
      | Some (`Tuple fs) -> Tuple (tuple fs)
      | Some (`Chain fs) -> Chain (tuple fs)
      | Some `Empty -> Nil
      | Some (`Cells fs) -> List.fold_right (fun f rest -> Cons (Known f, rest)) fs Nil
      | Some (`Record ([ (tag, f) ], None)) -> Tag (tag, get f ())
      | Some (`Record (entries, default)) ->
        Record (List.map (fun (k, f) -> (k, get f)) entries, Option.map get default)
      | _ -> (
        match w.view f with
        | Subtype.Arrow (a, b) -> Arrow (Known a, Known b)
        | Subtype.Product ts -> Product (tuple ts)
        | Subtype.Elem a -> Many (Known a)
        | _ -> t))
    | t -> t
  in
  (* Certainly the same. *)
  let rec same a b =
    match resolve a, resolve b with
    | Num p, Num q -> Q.equal p q
    | Truth a, Truth b -> a = b
    | Tuple a, Tuple b | Product a, Product b | Chain a, Chain b -> all_same a b
    | Tag (s, a), Tag (t, b) -> s = t && same a b
    | Nil, Nil -> true
    | Cons (x, xs), Cons (y, ys) -> same x y && same xs ys
    | Mapped (f, xs, _), Mapped (g, ys, _) -> same f g && same xs ys
    | Many a, Many b -> same a b
    | Single (f, a, i), Single (g, b, j) -> i = j && same f g && all_same a b
    | Type i, Type j | Var (i, _), Var (j, _) -> i = j
    | Operation s, Operation t | Inverse s, Inverse t | Plus s, Plus t | Times s, Times t
    | Negative s, Negative t | Reciprocal s, Reciprocal t -> same s.set t.set
    | (Fraction (s, _, _) as a), b | b, (Fraction (s, _, _) as a) -> (
      match fraction s a, fraction s b with
      | Some (a, b), Some (c, d) -> same_sum s (mul s a d) (mul s c b)
      | _ -> false)
    | Builtin s, Builtin t -> s = t
    | (Word (s, _) as a), b | b, (Word (s, _) as a) -> (
      match letters s a, letters s b with
      | Some a, Some b ->
        if s.kind >= Group then reduced s (a @ inverted b) = []
        else List.compare_lengths a b = 0 && List.for_all2 (fun (x, _) (y, _) -> same x y) a b
      | _ -> false)
    | Arrow (a, b), Arrow (c, d) | Result (a, b, _), Result (c, d, _) -> same a c && same b d
    | Known f, Known g -> f == g || w.same f g
    | Lambda (ps, e, s), Lambda (qs, e', s') ->
      ps = qs && e == e'
      && (match s.from, s'.from with Some f, Some g -> f == g || w.same f g | _ -> false)
      && List.for_all
           (fun x ->
             (not (mentions x e))
             ||
             match List.assoc_opt x s.vars, List.assoc_opt x s'.vars with
             | Some a, Some b -> same a b
             | None, None -> true
             | _ -> false)
           (List.map fst (s.vars @ s'.vars))
    | _ -> false
  and all_same a b = List.compare_lengths a b = 0 && List.for_all2 same a b
  (* ---- sums ---- *)
  and same_word s a b =
    List.compare_lengths a b = 0
    &&
    if s.kind = Field then missing a b = Some [] else List.for_all2 same a b
  (* The letters of b without those of a, if they are all there *)
  and missing a b =
    let rec remove x = function
      | [] -> None
      | y :: rest -> if same x y then Some rest else Option.map (List.cons y) (remove x rest)
    in
    List.fold_left (fun b x -> Option.bind b (remove x)) (Some b) a
  and plus s a b =
    let rec put (q, w) = function
      | [] -> [ (q, w) ]
      | (r, v) :: rest when same_word s w v ->
        let q = Z.add q r in
        if Z.sign q = 0 then rest else (q, v) :: rest
      | t :: rest -> t :: put (q, w) rest
    in
    if not (spend ()) then raise No_answer;
    List.fold_left (fun a t -> put t a) a b
  and mul s a b =
    List.fold_left
      (fun acc (q, w) -> plus s acc (List.map (fun (r, v) -> (Z.mul q r, w @ v)) b)) [] a
  and same_sum s a b =
    List.compare_lengths a b = 0
    && List.for_all (fun (q, w) -> List.exists (fun (r, v) -> Z.equal q r && same_word s w v) b) a
  and minus a = List.map (fun (q, w) -> (Z.neg q, w)) a
  and one_ = [ (Z.one, []) ]
  (* A member of this structure as a fraction. What is known by now about its
     letters is filled in. *)
  and fraction s t =
    match resolve t with
    | Fraction (s', a, b) when same s.set s'.set ->
      let letter x =
        match resolve x with
        | Var _ | Result _ -> ([ (Z.one, [ x ]) ], one_)
        | t -> (match fraction s t with Some f -> f | None -> raise No_answer)
      in
      let times (a, b) (c, d) = (mul s a c, mul s b d) in
      let word (q, w) = List.fold_left (fun f x -> times f (letter x)) ([ (q, []) ], one_) w in
      let sum terms =
        List.fold_left
          (fun (a, b) t -> let c, d = word t in (plus s (mul s a d) (mul s c b), mul s b d))
          ([], one_) terms
      in
      let known (_, w) =
        List.for_all (fun x -> match resolve x with Var _ | Result _ -> true | _ -> false) w
      in
      if List.for_all known (a @ b) then Some (a, b)
      else
        let a, b = sum a and c, d = sum b in
        Some (mul s a d, mul s b c)
    | (Var (_, u) | Result (_, _, u)) as x when same s.set u -> Some ([ (Z.one, [ x ]) ], one_)
    | _ -> None
  (* ---- words ---- *)
  (* A member of this structure as a product. *)
  and letters s t =
    match resolve t with
    | Word (s', l) when same s.set s'.set -> Some (reduced s l)
    | (Var (_, u) | Result (_, _, u)) as x when same s.set u -> Some [ (x, true) ]
    | _ -> None
  and inverted l = List.rev_map (fun (x, up) -> (x, not up)) l
  (* Without what cancels. In an abelian group the letters need not be next to
     each other. *)
  and reduced s l =
    let rec without (x, up) = function
      | [] -> None
      | (y, up') :: rest when up <> up' && same x y -> Some rest
      | y :: rest ->
        if s.kind = Abelian then Option.map (List.cons y) (without (x, up) rest) else None
    in
    if s.kind < Group then l
    else
      List.rev
        (List.fold_left
           (fun acc x -> match without x acc with Some rest -> rest | None -> x :: acc) [] l)
  (* What is known by now about an unknown value. *)
  and resolve t =
    match expose t with
    | (Var _ | Result _) as t -> (
      let is_this u =
        match t, u with
        | Var (i, _), Var (j, _) -> i = j
        | Result (f, x, _), Result (g, y, _) -> same f g && same x y
        | _ -> false
      in
      match List.find_opt (fun (u, _) -> is_this u) !forms with
      | Some (_, form) -> resolve form
      | None -> t)
    | t -> t
  in
  let rec of_value = function
    | Value.Num q -> Num q
    | Bool b -> Truth b
    | Tuple vs -> Tuple (List.map of_value vs)
    | _ -> raise No_answer
  in
  let word s l = match reduced s l with [ (x, true) ] -> x | l -> Word (s, l) in
  let product_ s l =
    if l = [] && not (Structure.has_identity s.kind) then raise No_answer;
    word s l
  in
  let members_of s t = match letters s t with Some l -> l | None -> raise No_answer in
  (* The letters that every word has. Only for a field. *)
  let common = function
    | [] -> []
    | (_, w) :: rest ->
      let shared a b =
        List.fold_left
          (fun (both, b) x ->
            match missing [ x ] b with Some b -> (x :: both, b) | None -> (both, b)) ([], b) a
        |> fst
      in
      List.fold_left (fun acc (_, v) -> shared acc v) w rest
  in
  let without letters a =
    List.map (fun (q, w) -> (q, Option.get (missing letters w))) a
  in
  let over s a b =
    (* What is below is not 0, and so neither are its letters. *)
    let a, b =
      if s.kind < Field || a = [] then (a, one_)
      else if same_sum s a b then (one_, one_)
      else
        let both = common (a @ b) in
        (without both a, without both b)
    in
    match a, b with
    | [ (q, [ x ]) ], [ (r, []) ] when Z.equal q Z.one && Z.equal r Z.one -> x
    | _ -> Fraction (s, a, b)
  in
  let fraction s t = match fraction s t with Some f -> f | None -> raise No_answer in
  let zero s = over s [] one_ and one s = over s one_ one_ in
  let is_unit = function [ (q, []) ] -> Z.equal (Z.abs q) Z.one | _ -> false in
  let rec occurs x t =
    same x t
    ||
    match resolve t with
    | Var _ -> false
    | Result (f, y, _) -> occurs x f || occurs x y
    | Tuple ts -> List.exists (occurs x) ts
    | Fraction (_, a, b) -> List.exists (fun (_, w) -> List.exists (occurs x) w) (a @ b)
    | _ -> true
  in
  (* Is this sum 0? If that is not known, both answers are tried. For the answer
     yes, there must be a letter that this gives the value of. *)
  let is_zero s a =
    let known a = List.exists (fun b -> same_sum s a b || same_sum s a (minus b)) !nonzero in
    if a = [] then true
    else if s.kind < Ring then raise No_answer
    else
      let letters = if s.kind = Field then common a else [] in
      let rest = if letters = [] then a else without letters a in
      let letters = List.filter (fun x -> not (known [ (Z.one, [ x ]) ])) letters in
      let solution () =
        List.find_map
          (function
            | q, [ x ] when Z.equal (Z.abs q) Z.one ->
              let others = List.filter (fun (_, w) -> not (List.exists (same x) w && List.length w = 1)) rest in
              if List.exists (fun (_, w) -> List.exists (occurs x) w) others then None
              else Some (x, if Z.sign q > 0 then minus others else others)
            | _ -> None)
          rest
      in
      let certain = known a || (s.kind = Field && is_unit rest) || (letters = [] && rest != a && known rest) in
      let forms_ = List.map (fun x -> (x, zero s)) letters in
      let forms_ =
        if certain || known rest then forms_
        else
          match solution () with
          | Some (x, b) when letters = [] -> [ (x, over s b one_) ]
          | _ -> raise No_answer
      in
      if known a || forms_ = [] then false
      else if !trying then raise No_answer
      else
        let i = choose (List.length forms_ + 1) in
        match List.nth_opt forms_ i with
        | Some form -> forms := form :: !forms; true
        | None ->
          nonzero := (a :: rest :: List.map (fun x -> [ (Z.one, [ x ]) ]) letters) @ !nonzero;
          false
  in
  let structure_of set = List.find_opt (fun s -> same s.set set) !structures in
  let rec generic_with ~is_in t =
    let generic = generic_with ~is_in in
    match resolve t with
    | Product ts -> Tuple (List.map generic ts)
    | Diff (a, b) ->
      let x = generic a in
      if is_in b x then raise No_value;
      x
    | Known f when kind w f <> None -> (
      incr count;
      let set = Type !count and kind = Option.get (kind w f) in
      if Structure.has_two kind then begin
        let s = { kind; set } in
        structures := s :: !structures;
        Tuple [ set; Plus s; zero s; Times s; one s ]
      end
      else if kind = Magma then Tuple [ set; fresh (Arrow (Product [ set; set ], set)) ]
      else
        let s = { kind; set } in
        structures := s :: !structures;
        Tuple ([ set; Operation s ] @ if Structure.has_identity kind then [ word s [] ] else []))
    | t ->
      let x = fresh t in
      here := x :: !here;
      x
  in
  let rec generic t =
    generic_with t ~is_in:(fun t x ->
        match look (is_in t x) with Truth b -> b | _ -> raise No_answer)
  and eval scope (e : Ast.t) =
    if not (spend ()) then raise No_answer;
    let outside =
      if List.exists (fun (x, _) -> mentions x e) scope.vars then None else scope.outside e
    in
    match outside with
    | Some f -> Known f
    | None -> (
      match e.node with
      | Name x -> (match List.assoc_opt x scope.vars with Some (Later (e, scope)) -> eval scope e | Some t -> t | None -> raise No_answer)
      | Op o -> Builtin o
      | Paren e | Defers (_, e) | Infix (_, e) -> eval scope e
      | Tuple es -> pack (List.map (eval scope) es)
      | List es -> List.fold_right (fun e rest -> Cons (eval scope e, rest)) es Nil
      | Fn (ps, body) -> Lambda (ps, body, scope)
      | Map { pairs = (_ :: _ as pairs); default = None }
        when List.for_all
               (fun (_, v) -> (strip v).node = Bool true)
               pairs ->
        Set (List.map (fun (k, _) -> eval scope k) pairs)
      | Map { pairs; default } ->
        let entry ((k : Ast.t), v) =
          match (strip k).node with Str s -> (s, fun () -> eval scope v) | _ -> raise No_answer
        in
        let entries = List.map entry pairs in
        let tags = List.map fst entries in
        if List.compare_lengths (List.sort_uniq compare tags) tags <> 0 then raise No_answer;
        (match entries, default with
         | [ (tag, content) ], None -> Tag (tag, content ())
         | _ -> Record (entries, Option.map (fun v () -> eval scope v) default))
      | Get ({ node = Map { pairs; default }; _ }, k) -> (
        (* An `if`, or a choice between values written out *)
        let k = eval scope k in
        let is_key ((key : Ast.t), _) =
          match (strip key).node with
          | Bool _ | Num _ | Tuple [] | List [] -> equals (eval scope key) k
          | _ -> raise No_answer
        in
        match List.filter is_key pairs, default with
        | [ (_, v) ], _ | [], Some v -> eval scope v
        | _ -> raise No_answer)
      | Call (f, es) -> (
        let f = eval scope f in
        match named f with
        | Some "and" -> logic true (List.map (fun e () -> eval scope e) es)
        | Some "or" -> logic false (List.map (fun e () -> eval scope e) es)
        | Some "cat" ->
          let now (e : Ast.t) = match (strip e).node with Defer e -> eval scope e | _ -> eval scope e in
          List.fold_right joined (List.map now es) Nil
        | _ -> apply f (pack (arguments scope f es)))
      | _ -> raise No_answer)
  (* As in Subtype *)
  and arguments scope f es =
    let code =
      match f with
      | Lambda (ps, body, _) -> Some (ps, body)
      | Known g -> Option.map (fun (ps, body, _) -> (ps, body)) (w.code g)
      | _ -> None
    in
    match code with
    | Some (ps, body) when Ast.defers body && List.compare_lengths ps es = 0 ->
      List.map2 (fun e later -> if later then Later (e, scope) else eval scope e) es (Ast.deferred ps body)
    | _ -> List.map (eval scope) es
  and joined a b =
    match resolve a, resolve b with
    | Nil, b -> b
    | Cons (x, xs), _ -> Cons (x, joined xs b)
    | a, Nil -> (match each a with Some _ -> a | None -> raise No_answer)
    | _ -> raise No_answer
  and named = function Known f -> name f | Builtin s -> Some s | _ -> None
  and pack = function [ t ] -> t | ts -> Tuple ts
  (* `and` if [unit], and `or` if not. *)
  and logic unit = function
    | [] -> Truth unit
    | e :: rest -> (
      match look (e ()) with
      | Truth b -> if b = unit then logic unit rest else Truth b
      | _ -> raise No_answer)
  (* A value that something depends on: choose a form for it if it is unknown. *)
  and look t =
    match resolve t with
    | (Var (_, u) | Result (_, _, u)) as t -> (
      match shapes u with
      | [] -> raise No_value
      | shapes ->
        forms := (t, List.nth shapes (choose (List.length shapes))) :: !forms;
        look t)
    | Mapped (f, xs, _) -> lmap f (look xs)
    | t -> t
  (* As [same], but it looks into unknown values if that is needed. *)
  and agree a b =
    same a b
    ||
    match each a, each b with
    | Some (f, xs, t), Some (g, ys, _) when same xs ys ->
      (* It is enough that every element gives the same. *)
      ignore (every t (fun x -> Truth (agree (f x) (g x))));
      true
    | _ -> alike a b
  (* An unknown list as lmap(f, xs) *)
  and each t =
    match resolve t with
    | Mapped (f, xs, t) -> Some (apply f, xs, t)
    | (Var (_, u) | Result (_, _, u)) as xs -> (
      match resolve u with Many t -> Some (Fun.id, xs, t) | _ -> None)
    | _ -> None
  and alike a b =
    let look t = try look t with No_answer -> t in
    let a = look a in
    match a, look b with
    | Tag (s, a), Tag (t, b) -> s = t && agree a b
    | Tuple a, Tuple b -> List.compare_lengths a b = 0 && List.for_all2 agree a b
    | Cons (x, xs), Cons (y, ys) -> agree x y && agree xs ys
    | a, b -> same a b
  (* lmap, which calls f with every element *)
  and lmap f xs =
    match resolve xs with
    | Nil -> Nil
    | Cons (x, xs) -> Cons (apply f x, lmap f xs)
    | Mapped (g, xs, t) -> mapped (Chain [ g; f ]) xs t
    | (Var (_, u) | Result (_, _, u)) as xs -> (
      match resolve u with Many t -> mapped f xs t | _ -> lmap f (look xs))
    | _ -> raise No_answer
  and mapped f xs t =
    ignore (every t (fun x -> ignore (apply f x); Truth true));
    Mapped (f, xs, t)
  (* The answer of `=`. Only for values without functions. *)
  and equals a b =
    match structure_with a, structure_with b with
    | Some s, _ | None, Some s when Structure.has_two s.kind ->
      (* As for one operation. That `=` compares every member with 0 follows from
         the inverses of the addition: their law asks it. *)
      if same a b then true
      else
        let (a, _), (b, _) = (fraction s a, fraction s b) in
        if a = [] then is_zero s b else if b = [] then is_zero s a else raise No_answer
    | Some s, _ | None, Some s ->
      (* Different words may still be equal in some structures. The members of a
         semigroup can be functions, and `=` does not compare all of those. It
         does compare what its law is about: products of three. *)
      if same a b && (Structure.has_identity s.kind || List.length (members_of s a) >= 3) then true
      else raise No_answer
    | None, None ->
    match look a, look b with
    | Tuple a, Tuple b when List.compare_lengths a b = 0 -> List.for_all Fun.id (List.map2 equals a b)
    | Cons (x, xs), Cons (y, ys) -> List.for_all Fun.id [ equals x y; equals xs ys ]
    | Nil, Nil -> true
    | (Nil | Cons _), (Num _ | Truth _ | Tuple _ | Tag _)
    | (Num _ | Truth _ | Tuple _ | Tag _), (Nil | Cons _)
    | Nil, Cons _ | Cons _, Nil -> false
    | a, b -> Subtype.equal (value a) (value b)
  and structure_with t =
    match resolve t with
    | Word (s, _) | Fraction (s, _, _) -> Some s
    | Var (_, u) | Result (_, _, u) -> structure_of u
    | _ -> None
  and value t =
    match look t with
    | Num q -> Value.Num q
    | Truth b -> Bool b
    | Tuple ts -> Tuple (List.map value ts)
    | _ -> raise No_answer
  (* Every value of this type has one of these forms. *)
  and shapes t =
    if not (spend ()) then raise No_answer;
    match resolve t with
    | Product ts -> [ Tuple (List.map generic ts) ]
    | Many t as list -> (
      match shapes t with
      | [] -> [ Nil ]
      | _ | (exception No_answer) -> [ Nil; Cons (generic t, fresh list) ])
    | Lambda ([ x ], body, scope) ->
      let probe = fresh Anything in
      let scope = { scope with vars = (x, probe) :: scope.vars } in
      shapes_in scope probe body
    | Known f -> (
      match limited (fun () -> members w depth f) with
      | Some vs when List.compare_length_with vs max_cases <= 0 -> List.map of_value vs
      | _ -> (
        match w.code f with
        | Some ([ x ], body, outside) ->
          let probe = fresh Anything in
          shapes_in { vars = [ (x, probe) ]; outside; from = Some f } probe body
        | _ -> raise No_answer))
    | _ -> raise No_answer
  (* The forms of the values [probe] for which this condition holds. *)
  and shapes_in scope probe (e : Ast.t) =
    match (strip e).node with
    | Call (f, es) -> (
      let f = eval scope f in
      let is_probe e = same (eval scope e) probe in
      let equal_to a b =
        match is_probe a, is_probe b with
        | true, false -> [ of_value (value (eval scope b)) ]
        | false, true -> [ of_value (value (eval scope a)) ]
        | _ -> raise No_answer
      in
      match f, es with
      | Known g, [ a; b ] when name g = Some "=" -> equal_to a b
      | Known g, [ e ] when name g = Some "not" -> (
        match (strip e).node with
        | Call (f, [ a; b ]) -> (
          match eval scope f with
          | Known g when name g = Some "≠" -> equal_to a b
          | _ -> raise No_answer)
        | _ -> raise No_answer)
      | Known g, _ when name g = Some "and" ->
        let rec first = function
          | [] -> raise No_answer
          | e :: rest -> ( try shapes_in scope probe e with No_answer -> first rest)
        in
        first es
      | Known g, _ when name g = Some "or" -> List.concat_map (shapes_in scope probe) es
      | Known g, [ m; r ] when name g = Some "match" && is_probe r -> (
        let never handler =
          match shapes handler with [] -> true | _ | (exception No_answer) ->
          match look (apply handler (fresh Anything)) with
          | Truth false -> true
          | _ | (exception No_answer) -> false
        in
        match handlers (eval scope m) with
        | entries, default ->
          (match default with
           | Some d when not (never (d ())) -> raise No_answer
           | _ -> ());
          List.filter_map
            (fun (tag, handler) ->
              let handler = handler () in
              if never handler then None
              else if tag = "deferred" then raise No_answer
              else Some (Tag (tag, content handler)))
            entries)
      | t, [ x ] when is_probe x -> shapes t
      | _ -> raise No_answer)
    | _ -> raise No_answer
  (* A map from tags. With one tag it looks like a tagged value. *)
  and handlers m =
    match resolve m with
    | Record (entries, default) -> (entries, default)
    | Tag (tag, handler) -> ([ (tag, fun () -> handler) ], None)
    | _ -> raise No_answer
  (* What a tag carries if this handler answers true. *)
  and content handler =
    match resolve handler with
    | Lambda ([], _, _) -> Tuple []
    | Known f when (match w.code f with Some ([], _, _) -> true | _ -> false) -> Tuple []
    | t -> (
      match shapes t with
      | [ (Tuple [] | Num _ | Truth _) as only ] -> only
      | _ | (exception No_answer) -> generic t)
  and items n t =
    match resolve t with
    | Tuple ts when List.length ts = n -> ts
    | t when n = 1 -> [ t ]
    | _ -> (
      match look t with Tuple ts when List.length ts = n -> ts | _ -> raise No_answer)
  and enter ps body scope arg =
    let args = match ps with [ _ ] -> [ arg ] | _ -> items (List.length ps) arg in
    eval { scope with vars = List.combine ps args @ scope.vars } body
  (* A function that calls itself, with an unknown list xs as an argument. If
     f([]) is [], and f(x, ...rest) is g(x) and then f(rest), it is lmap(g, xs), by
     induction on the length of xs. Here g(x) is the element of f([x]). *)
  and by_elements f arg =
    let args = match resolve arg with Tuple ts -> ts | t -> [ t ] in
    let is_this (g, given, _) = same f g && all_same args given in
    let rec first i = function
      | [] -> None
      | t :: rest -> (match each t with Some found -> Some (i, found) | None -> first (i + 1) rest)
    in
    match List.find_opt is_this !assumed with
    | Some (_, _, t) -> Some t
    | None -> (
      match first 0 args with
      | Some (i, (element, _, t)) when calls_itself f ->
        let put list = List.mapi (fun j t -> if i = j then list else t) args in
        let call list = apply f (pack (put list)) in
        let one = Single (f, put Nil, i) in
        let step x =
          let x = element x in
          let rest = fresh Anything in
          let result = fresh (Many Anything) in
          let before = !assumed in
          assumed := (f, put rest, result) :: before;
          let all = Fun.protect ~finally:(fun () -> assumed := before) (fun () -> call (Cons (x, rest))) in
          match resolve all with
          | Cons (y, more) when same more result && same y (apply one x) -> Truth true
          | _ -> raise No_answer
        in
        if not (is_nil (call Nil)) then raise No_answer;
        ignore (every t step);
        Some (lmap one (List.nth args i))
      | _ -> None)
  and calls_itself f =
    match resolve f with
    | Known f -> recursive w f
    | Lambda (_, _, { from = Some f; _ }) -> recursive w f
    | _ -> false
  and apply f arg =
    match by_elements f arg with Some t -> t | None -> follow f arg
  and is_named t = match resolve t with Known f -> name f <> None || w.code f <> None | _ -> false
  and follow f arg =
    if not (spend ()) then raise No_answer;
    match resolve f with
    | Single (f, args, i) -> (
      let list = Cons (arg, Nil) in
      match resolve (apply f (pack (List.mapi (fun j t -> if i = j then list else t) args))) with
      | Cons (y, rest) when is_nil rest -> y
      | _ -> raise No_answer)
    | Lambda (ps, body, scope) -> enter ps body scope arg
    | Chain fs -> List.fold_left (fun x f -> apply f x) arg fs
    | Builtin name -> builtin name arg
    (* x(op) is op(x), and x(op, a, b) folds from x, for a number x. *)
    | Num _ as x when is_named arg -> apply arg x
    (* x(f) is f(x) for every plain value x and every function or map f *)
    | x when is_plain x && is_called arg -> apply arg x
    | Num _ as x when (match resolve arg with Tuple (op :: _ :: _) -> is_named op | _ -> false) -> (
      match resolve arg with Tuple (op :: args) -> apply op (Tuple (x :: args)) | _ -> assert false)
    | On (a, f) -> require (is_in a arg); apply f arg
    | Operation s -> product_ s (List.concat_map (members_of s) (items 2 arg))
    | Inverse s -> word s (inverted (members_of s arg))
    | Plus s ->
      let (a, b), (c, d) = operands s arg in
      over s (plus s (mul s a d) (mul s c b)) (mul s b d)
    | Times s ->
      let (a, b), (c, d) = operands s arg in
      over s (mul s a c) (mul s b d)
    | Negative s -> let a, b = fraction s arg in over s (minus a) b
    | Reciprocal s ->
      let a, b = fraction s arg in
      if is_zero s a then raise No_answer;
      over s b a
    | Inter ts -> logic true (List.map (fun t () -> is_in t arg) ts)
    | Diff (a, b) ->
      logic true
        [ (fun () -> is_in a arg);
          (fun () -> match look (is_in b arg) with Truth b -> Truth (not b) | _ -> raise No_answer) ]
    | Set ts -> Truth (List.exists (equals arg) ts)
    (* The keys of a record are texts, so a number or a Boolean gets the default *)
    | Record (_, Some default) when (match resolve arg with Num _ | Truth _ -> true | _ -> false) -> default ()
    | (Type _ | Arrow _ | Product _ | Many _) as t -> member t arg
    | Same t -> (
      let l, r = match items 2 arg with [ l; r ] -> (l, r) | _ -> raise No_answer in
      match resolve t with
      | Arrow (a, b) ->
        every a (fun x -> apply (Same b) (Tuple [ apply l x; apply r x ]))
      | _ -> if agree l r then Truth true else raise No_answer)
    | (Var (_, t) | Result (_, _, t)) as f -> (
      match resolve t with
      | Arrow (a, b) ->
        require (member a arg);
        Result (f, arg, b)
      | _ -> raise No_answer)
    | Known f as t -> (
      match w.constant f with
      | Some (`On (a, g)) -> apply (On (Known a, Known g)) arg
      | _ ->
      match w.view f, w.code f, name f with
      | (Table _ | Prim ("Number" | "Integer" | "Char" | "Theory") | Elem _), _, _ -> member t arg
      | _, Some (ps, body, outside), _ -> enter ps body { vars = []; outside; from = Some f } arg
      | _, None, Some name -> builtin name arg
      | _ -> raise No_answer)
    | _ -> raise No_answer
  and operands s arg =
    match items 2 arg with [ x; y ] -> (fraction s x, fraction s y) | _ -> raise No_answer
  (* Is this true for every value of type a? If there are none, it is, but that
     says nothing about the rest of the law. *)
  and every a test =
    let before = !here in
    (try require (test (generic a)) with No_value -> ());
    here := before;
    Truth true
  (* Some values of this type that certainly exist, the simple ones first. *)
  and some_of t : _ Seq.t =
    let ( let* ) xs f = Seq.concat_map f xs in
    let list = List.to_seq in
    let pairs xs ys f = let* x = list xs in Seq.map (fun y -> f x y) (list ys) in
    match resolve t with
    | Product ts ->
      List.fold_right
        (fun t rest -> let* x = some_of t in Seq.map (List.cons x) rest) ts (Seq.return [])
      |> Seq.map (fun ts -> Tuple ts)
    | Inter (t :: _) | Diff (t, _) -> some_of t
    | Type _ as set -> (
      let known = List.filter (function Var (_, u) -> same u set | _ -> false) !here in
      match structure_of set with
      | Some s when Structure.has_two s.kind ->
        let call f x y = apply f (Tuple [ x; y ]) in
        let signed = if s.kind < Ring then known else known @ List.map (apply (Negative s)) known in
        (* 1/x, if it is known that x is not 0 *)
        let below =
          let is_known x = List.exists (same_sum s (fst (fraction s x))) !nonzero in
          if s.kind < Field then [] else List.map (apply (Reciprocal s)) (List.filter is_known known)
        in
        List.fold_right Seq.append
          [ list ((zero s :: one s :: signed) @ below); pairs below signed (call (Times s)) ]
          (pairs signed signed (call (Plus s)))
      | Some s when s.kind >= Group ->
        (* Also the solutions of a * y = b and y * a = b *)
        let letters = List.concat_map (fun x -> [ [ (x, true) ]; [ (x, false) ] ]) known in
        Seq.append (list (List.map (word s) ([] :: letters))) (pairs letters letters (fun a b -> word s (a @ b)))
      | Some s when s.kind = Monoid -> list (word s [] :: known)
      | _ -> list known)
    | _ -> Seq.empty
  and has_member t =
    let is x =
      if not (spend ()) then raise No_answer;
      match look (is_in t x) with Truth b -> b | _ | (exception No_answer) -> false
    in
    let before = !trying in
    trying := true;
    Fun.protect ~finally:(fun () -> trying := before) @@ fun () ->
    let rec exists xs =
      match xs () with Seq.Nil -> false | Seq.Cons (x, rest) -> is x || exists rest
    in
    exists (some_of t)
  and is_empty t =
    match resolve t with
    | Record ([], None) -> true
    | Known f -> w.view f = Table ([], false)
    | _ -> false
  (* Do these parts follow the laws of a structure? *)
  and follows name parts =
    let vars = Structure.named name ~split:(fun _ n t -> items n t) parts in
    let names = List.map (fun s -> (s, Builtin s)) [ "has"; "and"; "or"; "not"; "sub"; "inter"; "same" ] in
    let scope = { vars = vars @ names; outside = (fun _ -> None); from = None } in
    let holds (law : Structure.law) =
      let sets = Product (List.map (fun x -> List.assoc x vars) law.sets) in
      let sets = match sets with Product [ t ] -> t | t -> t in
      ignore (every sets (fun x -> apply (eval scope law.test) x))
    in
    List.iter holds (snd (List.assoc name Structure.all));
    Truth true
  and require t = match look t with Truth true -> () | _ -> raise No_answer
  (* Is it a value of this type? No answer if that is not clear. *)
  and member t arg =
    let arg = resolve arg in
    match arg with
    | (Var (_, u) | Result (_, _, u)) when same t u -> Truth true
    | _ -> (
      match resolve t, arg with
      (* A plain value x is in it if ev(x) is: if A is a type of functions,
         and f(x) is in B for every f in A *)
      | Arrow (a, b), x when is_plain x -> (
        match resolve a with
        | Arrow _ -> every a (fun f -> is_in b (apply f x))
        | _ -> raise No_answer)
      | Arrow (a, b), _ ->
        every a (fun x -> is_in b (apply arg x))
      | Product ts, _ ->
        List.iter2 (fun t x -> require (is_in t x)) ts (items (List.length ts) arg);
        Truth true
      | Type _, (Word (s, _) | Fraction (s, _, _)) when same t s.set -> Truth true
      | Many _, Nil -> Truth true
      | Many t, Cons (x, xs) ->
        require (is_in t x);
        is_in (Many t) xs
      | Many t, _ -> (
        match each arg with
        | Some (f, _, u) -> every u (fun x -> is_in t (f x))
        | None -> if is_list (look arg) then is_in (Many t) arg else raise No_answer)
      | Known t, (Var (_, u) | Result (_, _, u))
        when (match resolve u with Known u -> proves w depth u t | _ -> false) -> Truth true
      | Known t, _ -> (
        match holds w t (value arg) with Some b -> Truth b | None -> raise No_answer)
      | _ -> raise No_answer)
  and is_nil t = match resolve t with Nil -> true | _ -> false
  (* Neither a function nor a map, as Value.is_plain *)
  and is_plain = function
    | Num _ | Truth _ | Tuple _ | Nil | Cons _ -> true
    | Known f -> (match w.constant f with Some (`Num _ | `Bool _ | `Char _ | `Tuple _ | `Cells _ | `Empty) -> true | _ -> false)
    | _ -> false
  (* Certainly a function or a map *)
  and is_called f =
    match resolve f with
    | Lambda _ | Chain _ | Builtin _ | Set _ | Record (_, Some _) -> true
    | Var (_, u) | Result (_, _, u) -> (match resolve u with Arrow _ -> true | _ -> false)
    | Known f -> (match w.view f with Table _ -> true | _ -> false)
    | _ -> false
  and is_list = function Nil | Cons _ -> true | _ -> false
  and is_in t arg = match member t arg with r -> r | exception No_answer -> apply t arg
  and builtin name arg =
    let two () = match items 2 arg with [ a; b ] -> (a, b) | _ -> raise No_answer in
    let all () = match resolve arg with Tuple ts -> ts | t -> [ t ] in
    match name with
    | "id" -> arg
    | "." | ".." -> (
      match all () with
      | [] -> raise No_answer
      | fs -> Chain (if name = "." then List.rev fs else fs))
    | "+" | "*" | "-" | "<" | ">" -> (
      (* Only for numbers that are known, such as the n in power(x, n). *)
      let number t = match resolve t with Num q -> q | _ -> raise No_answer in
      match name, List.map number (all ()) with
      | "+", (_ :: _ as qs) -> Num (List.fold_left Q.add Q.zero qs)
      | "*", (_ :: _ as qs) -> Num (List.fold_left Q.mul Q.one qs)
      | "-", [ a; b ] -> Num (Q.sub a b)
      | "<", [ a; b ] -> Truth (Q.lt a b)
      | ">", [ a; b ] -> Truth (Q.gt a b)
      | _ -> raise No_answer)
    | "just" | "ok" | "err" | "left" | "right" -> Tag (name, arg)
    | "match" -> (
      let m, r = two () in
      match handlers m, look r with
      | (entries, default), Tag (tag, content) -> (
        match List.assoc_opt tag entries, default with
        | Some handler, _ | None, Some handler -> apply (handler ()) content
        | None, None -> raise No_answer)
      | _ -> raise No_answer)
    | "Tagged" -> (
      match look arg with
      | Tag _ -> Truth true
      | Num _ | Truth _ | Tuple _ | Nil | Cons _ -> Truth false
      | _ -> raise No_answer)
    | "lmap" -> let f, xs = two () in lmap f xs
    | "cat" -> List.fold_right joined (all ()) Nil
    | "head" -> (match look arg with Cons (x, _) -> x | _ -> raise No_answer)
    | "tail" -> (match look arg with Cons (_, xs) -> xs | _ -> raise No_answer)
    | "fst" -> fst (two ())
    | "snd" -> snd (two ())
    | "swap" -> let a, b = two () in Tuple [ b; a ]
    | "not" -> (match look arg with Truth b -> Truth (not b) | _ -> raise No_answer)
    | "and" -> logic true (List.map (fun t () -> t) (all ()))
    | "or" -> logic false (List.map (fun t () -> t) (all ()))
    | "=" | "≠" ->
      let a, b = two () in
      Truth (equals a b = (name = "="))
    | "has" -> let t, x = two () in is_in t x
    | "same" -> Same arg
    | "functions" -> let a, b = two () in Arrow (a, b)
    | "product" -> Product (all ())
    | "List" -> Many arg
    | "inter" -> Inter (all ())
    | "diff" -> let a, b = two () in Diff (a, b)
    | "on" -> let a, f = two () in On (a, f)
    | "fold" -> (
      match items 3 arg with
      | [ op; start; xs ] ->
        let rec go acc xs =
          match look xs with
          | Nil -> acc
          | Cons (x, xs) -> go (apply op (Tuple [ acc; x ])) xs
          | _ -> raise No_answer
        in
        go start xs
      | _ -> raise No_answer)
    | "inverse" -> (
      match List.map resolve (items 3 arg) with
      | [ set; Operation s; e ]
        when s.kind >= Group && same set s.set && same e (word s []) -> Inverse s
      | [ set; Plus s; e ] when s.kind >= Ring && same set s.set && same e (zero s) -> Negative s
      | [ Diff (set, but); Times s; e ]
        when s.kind = Field && same set s.set && same e (one s)
             && (match resolve but with Set [ x ] -> same x (zero s) | _ -> false) -> Reciprocal s
      | _ -> raise No_answer)
    | _ when List.mem_assoc name Structure.kinds || List.mem name [ "Module"; "VectorSpace"; "injective"; "surjective"; "iso" ] ->
      follows name (items (Structure.arity name) arg)
    | "sub" ->
      let a, b = two () in
      if is_empty b && has_member a then Truth false else every a (is_in b)
    | _ when name = objects -> (
      (* As wherever a type is needed: a function or a set. *)
      match resolve arg with
      | Type _ | Arrow _ | Product _ | Many _ | Lambda ([ _ ], _, _) -> Truth true
      | Known f when (match w.view f with Table _ | Rule _ | Prim _ | Elem _ -> true | _ -> false) ->
        Truth true
      | _ -> raise No_answer)
    | _ -> raise No_answer
  in
  let argument s = if name s = Some objects then (incr count; Type !count) else generic (Known s) in
  match look (apply (Known law) (pack (List.map argument sets))) with Truth b -> b | _ -> false

(* Is the law true for one value of each of these sets? *)
let proven w sets law =
  let left = ref [ [] ] and runs = ref 0 in
  let true_for choices =
    let given = ref (List.rev choices) and made = ref [] in
    let choose n =
      let i =
        match !given with
        | i :: rest -> given := rest; if i < n then i else raise No_answer
        | [] ->
          for i = n - 1 downto 1 do left := (i :: !made) :: !left done;
          0
      in
      made := i :: !made;
      i
    in
    match run w ~choose sets law with
    | answer -> answer
    | exception No_answer -> false
    | exception No_value -> true
  in
  let rec go () =
    match !left with
    | [] -> in_time ()
    | choices :: rest ->
      incr runs;
      left := rest;
      !runs <= max_runs && true_for choices && go ()
  in
  limited ~more:(9 * max_work) go

(* A law about all structures of a kind, or about these and other values. *)
let rec about_structures w a =
  kind w a <> None
  || match w.view a with Subtype.Product ts -> List.exists (about_structures w) ts | _ -> false

let decide w a law =
  if not (about_structures w a) then `Undecided
  else if proven w [ a ] law then `Proven
  else
    let examples = match kind w a with Some k -> Structure.examples_of k | None -> [] in
    match List.find_opt (fun v -> limited (fun () -> holds w law v) = Some false) examples with
    | Some v -> `Not v
    | None -> `Undecided

let register () = Subtype.structures := { decide }

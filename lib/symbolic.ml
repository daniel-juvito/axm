(* Laws about all types and all functions, such as those of the category Axm.
   A law is run once, with symbols in place of the types and functions, and two
   sides are the same if they come out as the same expression:

     .(.(f, g), h)(x)  and  .(f, .(g, h))(x)  are both  f(g(h(x)))

   When the law looks into an unknown value, as `match` does, it is run again
   for every form that the type of the value allows. What is not understood
   gives No_answer, so nothing is proven by mistake. This never finds that a law
   is false. *)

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
  | Chain of 'f term list  (* in execution order *)
  | Record of (string * 'f lazy_term) list * 'f lazy_term option  (* map(just, ..., _, ...) *)
  | Same of 'f term  (* see Builtins.same_in *)
  (* Types *)
  | Type of int  (* any type *)
  | Arrow of 'f term * 'f term
  | Product of 'f term list
  | Many of 'f term  (* List(a) *)
  | Anything  (* about these values nothing is known *)
  (* Unknown values, with their types: a symbol, and what a function gives *)
  | Var of int * 'f term
  | Result of 'f term * 'f term * 'f term

and 'f lazy_term = unit -> 'f term
and 'f scope = { vars : (string * 'f term) list; outside : Ast.t -> 'f option; from : 'f option }

let max_runs = 500

(* The name of the type of the objects of Axm. *)
let objects = "the types of Axm"

(* One run of the law. [choose n] picks one of n forms. *)
let run w ~choose sets law =
  let count = ref 0 in
  let fresh t = incr count; Var (!count, t) in
  let forms = ref [] in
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
    | Type i, Type j | Var (i, _), Var (j, _) -> i = j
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
  let rec generic t =
    match resolve t with Product ts -> Tuple (List.map generic ts) | t -> fresh t
  in
  let rec eval scope (e : Ast.t) =
    if not (spend ()) then raise No_answer;
    if not (List.exists (fun (x, _) -> mentions x e) scope.vars) then
      match scope.outside e with Some f -> Known f | None -> raise No_answer
    else
      match e.node with
      | Name x -> List.assoc x scope.vars
      | Paren e -> eval scope e
      | Tuple es -> pack (List.map (eval scope) es)
      | List es -> List.fold_right (fun e rest -> Cons (eval scope e, rest)) es Nil
      | Fn (ps, body) -> Lambda (ps, body, scope)
      | Map { pairs; default } ->
        let entry ((k : Ast.t), v) =
          match k.node with Name s -> (s, fun () -> eval scope v) | _ -> raise No_answer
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
        match f with
        | Known g when name g = Some "and" -> logic true (List.map (fun e () -> eval scope e) es)
        | Known g when name g = Some "or" -> logic false (List.map (fun e () -> eval scope e) es)
        | _ -> apply f (pack (List.map (eval scope) es)))
      | _ -> raise No_answer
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
    match look a, look b with
    | Nil, Nil -> true
    | (Nil | Cons _), (Num _ | Truth _ | Tuple _ | Tag _)
    | (Num _ | Truth _ | Tuple _ | Tag _), (Nil | Cons _)
    | Nil, Cons _ | Cons _, Nil -> false
    | a, b -> Subtype.equal (value a) (value b)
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
  and apply f arg =
    if not (spend ()) then raise No_answer;
    match resolve f with
    | Lambda (ps, body, scope) -> enter ps body scope arg
    | Chain fs -> List.fold_left (fun x f -> apply f x) arg fs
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
      match w.view f, w.code f, name f with
      | (Table _ | Prim ("Number" | "Integer" | "Char") | Elem _), _, _ -> member t arg
      | _, Some (ps, body, outside), _ -> enter ps body { vars = []; outside; from = Some f } arg
      | _, None, Some name -> builtin name arg
      | _ -> raise No_answer)
    | _ -> raise No_answer
  (* Is this true for every value of type a? If there are none, it is, but that
     says nothing about the rest of the law. *)
  and every a test =
    (try require (test (generic a)) with No_value -> ());
    Truth true
  and require t = match look t with Truth true -> () | _ -> raise No_answer
  (* Is it a value of this type? No answer if that is not clear. *)
  and member t arg =
    let arg = resolve arg in
    match arg with
    | (Var (_, u) | Result (_, _, u)) when same t u -> Truth true
    | _ -> (
      match resolve t, arg with
      | Arrow (a, b), _ ->
        every a (fun x -> is_in b (apply arg x))
      | Product ts, _ ->
        List.iter2 (fun t x -> require (is_in t x)) ts (items (List.length ts) arg);
        Truth true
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
    | "sub" ->
      let a, b = two () in
      every a (is_in b)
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
        | i :: rest -> given := rest; i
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
    | [] -> true
    | choices :: rest ->
      incr runs;
      left := rest;
      !runs <= max_runs && true_for choices && go ()
  in
  limited ~more:(9 * max_work) go

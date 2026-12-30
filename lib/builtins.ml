open Value
open Eval

(* ---- unification ---- *)

(* `=`: all arguments are the same, which is trivially so for one or none. *)
let same ctx args =
  match List.map (pure ctx) args with
  | [] -> Bool true
  | x :: rest -> Bool (List.for_all (equal ctx x) rest)

(* ---- composition ---- *)

let identity = ref Nil (* the builtin id, set below *)
let is_identity f =
  match f, !identity with Builtin a, Builtin b -> a == b | _ -> false

(* Chain functions given in execution order. There is no arity rule here:
   .(f, g)(x) is valid exactly when f(g(x)) is. *)
let compose fs =
  let flat = function Composite fs -> fs | f -> [ f ] in
  match
    List.concat_map flat (List.filter (fun f -> not (is_identity f)) fs)
  with
  | [] -> !identity
  | [ f ] -> f
  | fs -> Composite fs

(* ---- argument helpers ---- *)

let num ctx who = function
  | Num q -> q
  | v -> fail ctx "`%s` expects Number, got %s" who (describe v)

let boolean ctx who = function
  | Bool b -> b
  | v -> fail ctx "`%s` expects Boolean, got %s" who (describe v)

let finite_map ctx who = function
  | Map m -> m
  | v -> fail ctx "`%s` expects a finite Set or Map, got %s" who (describe v)

let count ctx who v =
  let q = num ctx who v in
  if Z.equal (Q.den q) Z.one && Q.sign q >= 0 && Q.leq q (Q.of_int 0x3fffffff)
  then Z.to_int (Q.num q)
  else fail ctx "`%s` expects a whole number of elements, got %s" who (Q.to_string q)

let string ctx who v =
  match text ctx v with
  | Some s -> s
  | None -> fail ctx "`%s` expects a String, got %s" who (describe v)

(* Is it a String? Looks no further than the first element that is no Char. *)
let rec is_text ctx v =
  match pure ctx v with
  | Nil -> true
  | Cons c -> (match pure ctx c.head with Char _ -> true | _ -> false) && is_text ctx c.rest
  | _ -> false

(* The text of a value, as it is written in a program. Equal values have the
   same text, so what can be written in several ways, as a function or a map,
   has none. *)
let text_of ctx who =
  write @@ fun v ->
  match strict ctx v with
  | Num q -> [ Text (Q.to_string q) ]
  | Char c -> [ Text (show_char c) ]
  | Bool b -> [ Text (string_of_bool b) ]
  | Tuple vs -> (Text "(" :: all_inside vs) @ [ Text ")" ]
  | Nil -> [ Text "[]" ]
  | Cons _ as l -> (
    let vs = List.map (pure ctx) (slice ctx who l) in
    match all_chars vs with
    | Some cs -> [ Text (show_string cs) ]
    | None -> (Text "[" :: all_inside vs) @ [ Text "]" ])
  | v ->
    fail ctx "`%s` expects a number, a Char, a Boolean, or a tuple or list of these, got %s" who
      (describe v)

(* Two sets compared: a member is a key not mapped to false. *)
let subset ctx a b =
  let member t = match force ctx t with Bool false -> false | _ -> true in
  List.for_all
    (fun (k, t) ->
      (not (member t))
      || match find ctx b k with Some u -> member u | None -> false)
    a.entries

(* Evaluate what is inside a key, so that Subtype can compare it. *)
let rec settle ctx who = function
  | Tuple vs -> List.iter (settle ctx who) vs
  | Cons c -> settle ctx who c.head; settle ctx who (list ctx who c.rest)
  | Map m | Theory m -> List.iter (fun (_, t) -> settle ctx who (force ctx t)) m.entries
  | _ -> ()

(* The members of the class of x. *)
let in_class set rel x =
  match Structure.in_class.node with
  | Fn (params, body) ->
    let vars = [ ("S", set); ("r", rel); ("x", x) ] in
    Closure { params; body; env = { modul = Subtype.no_module; vars }; folds = [] }
  | _ -> assert false

(* ---- products ---- *)

let is_tuple_of ts ctx v =
  let has t v = boolean ctx "product" (strict ctx (apply ctx t v)) in
  match pure ctx v with
  | Tuple vs -> Bool (List.compare_lengths ts vs = 0 && List.for_all2 has ts vs)
  | _ -> Bool false

let product = function
  (* A tuple of one part is that part. *)
  | [ t ] -> t
  | ts ->
    let name = "product(" ^ String.concat ", " (List.map (show (fun _ -> None)) ts) ^ ")" in
    Builtin { name; arity = 1; strict = false; made = Product_of ts; run = (fun ctx -> function
      | [ v ] -> is_tuple_of ts ctx v
      | _ -> assert false) }

(* The class of x in the quotient q. *)
let class_value q x =
  match q with
  | Builtin { made = Quotient_of { set; rel; _ }; name; _ } ->
    let has = in_class set rel x in
    Builtin
      { name = "class(" ^ name ^ ")(" ^ show (fun _ -> None) x ^ ")"; arity = 1; strict = false;
        made = Class_of { quotient = q; member = x };
        run = (fun ctx -> function [ y ] -> apply ctx has y | _ -> assert false) }
  | _ -> assert false

(* What a theorem needs. An assumption needs itself. *)
let assumptions = function
  | Builtin { made = Theorem_of t; _ } as thm -> if t.assumed then [ thm ] else t.rests_on
  | _ -> []

(* Type predicates as Subtype sees them. *)
let predicates ctx : t Subtype.world =
  let builtin = Hashtbl.find Eval.builtins in
  (* A type written with `defer` is the type it gives. *)
  let opened = function
    | Deferred _ as v -> Option.value (Subtype.quietly ctx (fun () -> pure ctx v)) ~default:v
    | v -> v
  in
  (* The same code with the same values around it is the same type. *)
  let rec same n a b =
    match opened a, opened b with
    | Builtin x, Builtin y -> (
      x == y
      || n > 0
         &&
         match x.made, y.made with
         | List_of a, List_of b -> same (n - 1) a b
         | Product_of a, Product_of b ->
           List.compare_lengths a b = 0 && List.for_all2 (same (n - 1)) a b
         | Arrow_of (a, b), Arrow_of (c, d) -> same (n - 1) a c && same (n - 1) b d
         | Restricted r, Restricted s ->
           same (n - 1) r.domain s.domain && same (n - 1) r.inside s.inside
         | Inverse_of a, Inverse_of b ->
           same (n - 1) a.set b.set && same (n - 1) a.op b.op && same (n - 1) a.e b.e
         | Quotient_of a, Quotient_of b -> same (n - 1) a.set b.set && same (n - 1) a.rel b.rel
         | Class_maker a, Class_maker b -> same (n - 1) a b
         | Class_of a, Class_of b ->
           same (n - 1) a.quotient b.quotient && same (n - 1) a.member b.member
         | Lifted a, Lifted b -> same (n - 1) a.domain b.domain && same (n - 1) a.inside b.inside
         | _ -> false)
    | Closure x, Closure y ->
      x == y
      || n > 0 && x.body == y.body && same_env (n - 1) x.env y.env
    | Num x, Num y -> Q.equal x y
    | Char x, Char y -> x = y
    | Bool x, Bool y -> x = y
    | Nil, Nil -> true
    | Operator x, Operator y -> x == y
    | Map x, Map y -> x == y || Subtype.same_set x y
    | _ -> false
  (* The names of one let have the same values if everything around it is the
     same. *)
  and same_env n a b =
    (a.modul == b.modul
     ||
     match a.modul.inside, b.modul.inside with
     | Some (x, a), Some (y, b) -> x == y && n > 0 && same_env (n - 1) a b
     | _ -> false)
    && List.compare_lengths a.vars b.vars = 0
    && List.for_all2 (fun (k, v) (l, w) -> k = l && (v == w || same n v w)) a.vars b.vars
  in
  let inside env e = Option.map opened (Subtype.quietly ctx (fun () -> eval ctx env e)) in
  let members_of = function
    | Builtin { made = Class_of { quotient = Builtin { made = Quotient_of q; _ }; member }; _ } -> (
      match in_class q.set q.rel member with
      | Closure { params; body; env; _ } -> (params, body, inside env)
      | _ -> assert false)
    | _ -> assert false
  in
  let rec covered t : t Structure.covered =
    match opened t with
    | Builtin { made = Quotient_of { set; _ }; _ } as q ->
      let of_ =
        Builtin
          { name = "class"; arity = 1; strict = false; made = Class_maker q;
            run = (fun _ -> function [ x ] -> class_value q x | _ -> assert false) }
      in
      Classes { of_; members = covered set }
    | Builtin { made = Product_of ts; _ } -> Tuples (List.map covered ts)
    | Closure { env = { modul; vars }; _ } when modul == Subtype.no_module && List.mem_assoc "k" vars ->
      (match List.assoc "k" vars with
       | Map m as at ->
         let places = List.map (fun (k, _) -> (k, ready (Bool true))) m.entries in
         Listed { places = Map (make_map ~default:(ready (Bool false)) places); at }
       | _ -> Itself t)
    | Closure { params = [ "x" ]; body; env = { modul; vars }; _ } when modul == Subtype.no_module -> (
      match Subtype.asks body with
      | None -> Itself t
      | Some tests -> (
        let tests = List.map (fun (x, yes) -> (List.assoc_opt x vars, yes)) tests in
        if List.exists (fun (t, _) -> t = None) tests then Itself t
        else
          let tests = List.map (fun (t, yes) -> (Option.get t, yes)) tests in
          let is_quotient (t, yes) = yes && Structure.is_covered (covered t) in
          match List.partition is_quotient tests with
          | (all, _) :: more, others -> Some_of { all = covered all; tests = more @ others }
          | [], _ -> Itself t))
    | _ -> Itself t
  in
  let cover t =
    match covered t with
    | c when not (Structure.is_covered c) -> None
    | c ->
      let types, test, law, vars = Structure.cover c in
      let function_ (e : Ast.t) vars =
        match e.node with
        | Fn (params, body) -> Closure { params; body; env = { modul = Subtype.no_module; vars }; folds = [] }
        | _ -> assert false
      in
      let base = product types in
      let base =
        match test with
        | None -> base
        | Some test ->
          let logic = List.map (fun n -> (n, builtin n)) [ "and"; "or"; "not" ] in
          Closure
            { params = [ "x" ]; body = Subtype.algebra "inter" Ast.no_pos 2; folds = [];
              env = { modul = Subtype.no_module; vars = (Subtype.part 1, base) :: (Subtype.part 2, function_ test vars) :: logic } }
      in
      let onto f = function_ law (("law", f) :: vars) in
      let member v =
        let id = builtin "id" in
        Option.value (Subtype.quietly ctx (fun () -> pure ctx (apply ctx (onto id) v))) ~default:v
      in
      Some { Subtype.base; onto; member; written = member }
  in
  let given p q =
    match Structure.given.node with
    | Fn (params, body) ->
      Closure { params; body; env = { modul = Subtype.no_module; vars = [ ("p", p); ("q", q) ] }; folds = [] }
    | _ -> assert false
  in
  { cover; given; assumed = []; pending = []; laws = []; steps = Subtype.no_steps;
    apart = (fun f -> ignore (Subtype.quietly ctx (fun () -> f ctx.pos)));
    same = same 4;
    name = (function
        | Operator o -> Some o.op
        | Builtin { made = Itself; name; _ } -> Some name
        | _ -> None);
    constant = (function
        | Num q -> Some (`Num q)
        | Char c -> Some (`Char c)
        | Bool b -> Some (`Bool b)
        | Tuple vs -> Some (`Tuple vs)
        | Composite fs -> Some (`Chain fs)
        | Builtin { made = Folded { op; right }; _ } -> Some (`Fold (op, right))
        | Builtin { made = Restricted r; _ } -> Some (`On (r.domain, r.inside))
        | Builtin { made = Inverse_of { set; op; e; proven = true }; _ } -> Some (`Inverse (set, op, e))
        | Builtin { made = Quotient_of { set; rel; proven }; _ } -> Some (`Quotient (set, rel, proven))
        | Builtin { made = Theorem_of t; _ } as thm -> Some (`Theorem (t.set, t.statement, match assumptions thm with [] -> None | thms -> Some (fun () -> ctx.used <- thms @ ctx.used)))
        | Builtin { made = Class_maker q; _ } -> Some (`Class_of q)
        | Builtin { made = Class_of { quotient; member }; _ } -> Some (`Class (quotient, member))
        | Builtin { made = Lifted { domain; inside }; _ } -> Some (`Lift (domain, inside))
        | Nil -> Some `Empty
        | Cons _ as l ->
          let rec cells acc = function
            | Cons c -> cells (c.head :: acc) c.rest
            | Nil -> Some (`Cells (List.rev acc))
            | _ -> None
          in
          cells [] l
        | Map ({ entries = _ :: _ as entries; _ } as m)
          when List.for_all (function Value.Sym _, _ -> true | _ -> false) entries && not (is_plain_set entries) ->
          let get t () = Subtype.quietly ctx (fun () -> force ctx t) in
          let entry = function Value.Sym s, t -> (s, get t) | _ -> assert false in
          Some (`Record (List.map entry entries, Option.map get m.default))
        | _ -> None);
    derive = (fun f params body binds ->
        match f with
        | Closure { env; _ } -> Some (Closure { params; body; env = { env with vars = binds @ env.vars }; folds = [] })
        | _ -> None);
    product = product;
    code = (function
        | Closure { params; body; env; _ } -> Some (params, body, inside env)
        | Builtin { made = Class_of _; _ } as c -> Some (members_of c)
        | _ -> None);
    view = (function
        | Builtin { name = "String"; _ } -> Elem (builtin "Char")
        | Builtin { made = List_of a; _ } -> Elem (opened a)
        | Builtin { made = Product_of ts; _ } -> Product (List.map opened ts)
        | Builtin { made = Arrow_of (a, b); _ } -> Arrow (opened a, opened b)
        | Builtin { name = ("Number" | "Integer" | "Char" | "Tagged" | "Theory") as n; _ } -> Prim n
        | Closure { params = [ x ]; body; env; _ } ->
          Rule (x, body, inside env)
        | Builtin { made = Class_of _; _ } as c ->
          let ys, body, inside = members_of c in
          Rule (List.hd ys, body, inside)
        | Map { entries; default; _ } -> (
          let answer t =
            match Subtype.quietly ctx (fun () -> strict ctx (force ctx t)) with
            | Some (Bool b) -> b
            | _ -> raise Exit
          in
          let entry (k, t) =
            ignore (Subtype.quietly ctx (fun () -> settle ctx "sub" k));
            if Subtype.comparable k then (of_key k, answer t) else raise Exit
          in
          match (List.map entry entries, Option.map answer default) with
          | entries, Some d -> Table (entries, d)
          | entries, None when List.for_all snd entries -> Table (entries, false)
          | _ -> Other
          | exception Exit -> Other)
        | _ -> Other);
    cells = (fun l ->
        let rec cells n acc l =
          match strict ctx l with
          | Nil -> Some (List.rev acc)
          | Cons c when n < 1_000 -> cells (n + 1) (c.head :: acc) c.rest
          | _ -> None
        in
        Option.join (Subtype.quietly ctx (fun () -> cells 0 [] l)));
    entries = (function
        | Map { entries; default; _ } ->
          let get t () = Subtype.quietly ctx (fun () -> force ctx t) in
          let entry (k, t) =
            ignore (Subtype.quietly ctx (fun () -> settle ctx "sub" k));
            if Subtype.comparable k then (of_key k, get t) else raise Exit
          in
          (match (List.map entry entries, Option.map get default) with r -> Some r | exception Exit -> None)
        | _ -> None);
    answer = (fun f v ->
        Subtype.about v (fun () ->
            match Subtype.attempt ctx (fun () -> strict ctx (apply ctx f v)) with
            | Ok (Bool b) -> `Bool b
            | Ok _ -> `Other
            | Error text -> Subtype.failure !Subtype.failed_at text)) }

let undecided ctx a b =
  fail ctx "cannot decide whether %s is a subtype of %s" (describe a) (describe b)

let subtype ctx a b =
  match Subtype.sub (predicates ctx) a b with
  | Some r -> r
  | None -> undecided ctx a b

let strict_subtype ctx a b =
  match Subtype.strict (predicates ctx) a b with
  | Some r -> r
  | None -> undecided ctx a b

let same_type ctx a b =
  match a, b with
  | Builtin { made = Theorem_of s; _ }, Builtin { made = Theorem_of t; _ } ->
    let w = predicates ctx in
    let same (s : theorem) (t : theorem) = Subtype.same_theorem w (s.set, s.statement) (t.set, t.statement) in
    let is_in vs = function
      | Builtin { made = Theorem_of s; _ } ->
        List.exists (function Builtin { made = Theorem_of t; _ } -> same s t | _ -> false) vs
      | _ -> false
    in
    (* That something follows from an assumption does not say that it is true. *)
    let xs = assumptions a and ys = assumptions b in
    `Answer (same s t && List.for_all (is_in ys) xs && List.for_all (is_in xs) ys)
  | _ when is_theorem a || is_theorem b -> `Answer false
  | _ -> Subtype.same_type (predicates ctx) a b

(* ---- functions from a to b ---- *)

let is_function_of ctx name a b v =
  let pos = ctx.pos in
  match pure ctx v with
  | f when is_function f || match f with Map _ -> true | _ -> false -> (
    let env = { modul = Subtype.no_module; vars = [ ("f", f); ("b", b) ] } in
    let ask e = eval ctx env e in
    let gives = ask Structure.gives and defined = ask Structure.defined in
    match Subtype.maps_into (predicates ctx) a ~gives ~defined with
    | Some r -> ctx.pos <- pos; Bool r
    | None ->
      ctx.pos <- pos;
      fail ctx "cannot decide whether %s is in %s" (describe f) name)
  | _ -> Bool false

let functions_type a b =
  let show = show (fun _ -> None) in
  let name = "functions(" ^ show a ^ ", " ^ show b ^ ")" in
  Builtin
    { name; arity = 1; strict = false;
      made = Arrow_of (a, b);
      run = (fun ctx -> function [ v ] -> is_function_of ctx name a b v | _ -> assert false) }

(* When two morphisms of this type are the same. For functions from a to b it
   is enough that they give the same for every member of a. *)
let rec same_in ctx t =
  match (match t with Deferred _ -> pure ctx t | t -> t) with
  | Builtin { made = Arrow_of (a, b); _ } ->
    let env = { modul = Subtype.no_module; vars = [ ("a", a); ("same", same_in ctx b) ] } in
    eval ctx env Structure.pointwise
  | _ -> Hashtbl.find symbols "="

(* ---- operators ---- *)

let operator ?(monoid = true) ?stop ?(check = fun _ _ -> ()) ?(strict = true) op ~identity
    fold =
  { op; monoid; stop; identity; check; fold; op_strict = strict }

let arith op unit f =
  operator op ~identity:(fun () -> int unit)
    ~check:(fun ctx v -> ignore (num ctx op v))
    (fun ctx args ->
      Num (List.fold_left (fun acc v -> f acc (num ctx op v)) (Q.of_int unit) args))

(* The arguments are handled by Eval.decide, which stops early. *)
let logic op unit =
  operator op ~stop:(not unit) ~identity:(fun () -> Bool unit) (fun _ _ -> assert false)

let is_callable ctx v =
  match v with
  | Map _ -> ()
  | _ when is_function v -> ()
  | _ -> fail ctx "composition expects functions, got %s" (describe v)

let cat =
  let deferred = function Deferred _ -> true | _ -> false in
  operator "cat" ~identity:(fun () -> Nil) ~strict:false
    ~check:(fun ctx v -> if not (deferred v) then ignore (list ctx "cat" v))
    (fun ctx args ->
      (* Only the last operand may stay deferred. *)
      match List.rev args with
      | [] -> Nil
      | last :: before ->
        list ctx "cat" (List.fold_left (fun rest l -> append ctx l rest) last before))

(* Types are functions. A map with a `_` answers for everything, so it can be
   one too. A finite set is read as one by [as_type]. *)
let is_type = function Map m -> m.default <> None | v -> is_function v

let sets_or_types ctx who v =
  if not (is_type v) then ignore (finite_map ctx who v)

let rec has_class = function
  | Tuple vs -> List.exists has_class vs
  | Cons { head; rest } -> has_class head || has_class rest
  | v -> is_class v

(* A set read as a type: its members are in, everything else is out. That
   needs members that `=` can compare with any value. *)
let as_type ctx who v =
  match v with
  | Map ({ default = None; _ } as m) when List.exists (fun (k, _) -> has_class k) m.entries ->
    let is_in (k, t) =
      settle ctx who k;
      match strict ctx (force ctx t) with
      | Bool yes -> if yes then Some k else None
      | v -> fail ctx "`%s` expects a type or a set, got a map to %s" who (describe v)
    in
    let ks = List.filter_map is_in m.entries in
    let at = Map (make_map (List.mapi (fun i k -> (int i, ready k)) ks)) in
    if ks = [] then Map (make_map ~default:(ready (Bool false)) [])
    else (
      match (Structure.one_of (List.length ks)).node with
      | Fn (params, body) ->
        Closure { params; body; env = { modul = Subtype.no_module; vars = [ ("k", at) ] }; folds = [] }
      | _ -> assert false)
  | Map ({ default = None; _ } as m) ->
    let member (k, _) =
      settle ctx who k;
      if not (Subtype.comparable k) then
        fail ctx "`%s` cannot use this set as a type: `=` cannot decide about %s" who (describe k)
    in
    let answer (_, t) =
      match strict ctx (force ctx t) with
      | Bool _ -> ()
      | v -> fail ctx "`%s` expects a type or a set, got a map to %s" who (describe v)
    in
    List.iter member m.entries;
    List.iter answer m.entries;
    Map { m with default = Some (ready (Bool false)) }
  | v when is_type v -> v
  | v -> fail ctx "`%s` expects a type or a set, got %s" who (describe v)

(* Combine types into a new one. *)
let algebra ctx who args =
  let args = List.map (as_type ctx who) args in
  let logic = List.map (fun n -> (n, Hashtbl.find Eval.builtins n)) [ "and"; "or"; "not" ] in
  let vars = List.mapi (fun i v -> (Subtype.part (i + 1), v)) args @ logic in
  Closure
    { params = [ "x" ]; body = Subtype.algebra who ctx.pos (List.length args);
      env = { modul = Subtype.no_module; vars }; folds = [] }

(* What two maps say about a key: `or` or `and` if both answers are Boolean,
   else the first. [open_] is the answer that leaves it to the other map. Nothing
   is evaluated before the key is looked up. *)
let joined ctx open_ t u =
  suspend (fun () ->
      match force ctx t with
      | Bool b when b = open_ -> (match force ctx u with Bool b -> Bool b | _ -> Bool open_)
      | v -> v)

let union =
  operator "union" ~identity:(fun () -> Map empty_map)
    ~check:(fun ctx v -> sets_or_types ctx "union" v)
    (fun ctx args ->
      if List.exists is_function args then algebra ctx "union" args
      else
      let ms = List.map (finite_map ctx "union") args in
      let join a b =
        if a.universe then a else if b.universe then b
        else
          let also other (k, t) =
            (k, match other with Some u -> joined ctx false t u | None -> t)
          in
          let left (k, t) =
            also (match find ctx b k with None -> b.default | u -> u) (k, t)
          in
          let fresh = List.filter (fun (k, _) -> find ctx a k = None) b.entries in
          let default =
            match a.default, b.default with
            | Some t, Some u -> Some (joined ctx false t u)
            | None, d | d, None -> d
          in
          make_map ?default (List.map left a.entries @ List.map (also a.default) fresh)
      in
      Map (List.fold_left join empty_map ms))

let inter =
  let universe = { empty_map with default = Some (ready (Bool true)); universe = true } in
  operator "inter" ~identity:(fun () -> Map universe)
    ~check:(fun ctx v -> sets_or_types ctx "inter" v)
    (fun ctx args ->
      let everything = function Map m -> m.universe | _ -> false in
      match List.filter (fun v -> not (everything v)) args with
      | [] -> Map universe
      | [ v ] -> v
      | args when List.exists is_type args -> algebra ctx "inter" args
      | first :: rest ->
        let meet a b =
          let shared (k, t) =
            Option.map (fun u -> (k, joined ctx true t u)) (find ctx b k)
          in
          make_map (List.filter_map shared a.entries)
        in
        let map = finite_map ctx "inter" in
        Map (List.fold_left meet (map first) (List.map map rest)))

let effect_op =
  operator "effect" ~identity:(fun () -> ok unit) ~strict:false
    ~check:(fun ctx v -> if Effects.tag v = None then Effects.not_effect ctx v)
    (fun ctx args ->
      List.fold_left (Effects.sequence ctx) (ok unit) args)

(* ---- functions ---- *)

let fn ?(strict = true) name arity run = { name; arity; strict; made = Itself; run }

let bad_arity _ _ = assert false (* arity is checked before run *)

let fn1 ?strict name f =
  fn ?strict name 1 (fun ctx -> function [ a ] -> f ctx a | _ -> bad_arity ctx ())

let fn2 ?strict name f =
  fn ?strict name 2 (fun ctx -> function [ a; b ] -> f ctx a b | _ -> bad_arity ctx ())

let number_fn name f = fn1 name (fun ctx a -> Num (f (num ctx name a)))

(* Euclidean: x = q*y + r with q whole and 0 <= r < |y|. *)
let divide name pick =
  fn2 name (fun ctx a b ->
      let x = num ctx name a and y = num ctx name b in
      if Q.sign y = 0 then fail ctx "division by zero";
      let t = Q.div x (Q.abs y) in
      let q = Q.of_bigint (Z.fdiv (Q.num t) (Q.den t)) in
      let q = if Q.sign y < 0 then Q.neg q else q in
      pick (Num q) (Num (Q.sub x (Q.mul q y))))

(* First n cells, and what follows. The rest of an infinite list is left
   alone. *)
let take ctx n l =
  let rec go acc n l =
    if n = 0 then (rebuild acc Nil, l)
    else
      match list ctx "take" l with
      | Cons c -> go (c.head :: acc) (n - 1) c.rest
      | _ -> (rebuild acc Nil, Nil)
  in
  go [] n l

let non_empty ctx who l =
  match list ctx who l with
  | Cons c -> c
  | _ -> fail ctx "`%s` of an empty list" who

(* As written in section 12: the tail is deferred. *)
let rec lmap ctx f l =
  match list ctx "lmap" l with
  | Cons c ->
    let head = apply ctx f c.head in
    let rest = Deferred (suspend (placed ctx (fun () -> lmap ctx f c.rest))) in
    Cons { head; rest }
  | l -> l

let rec filter ctx f l =
  match list ctx "filter" l with
  | Cons c when boolean ctx "filter" (strict ctx (apply ctx f c.head)) ->
    let rest = Deferred (suspend (placed ctx (fun () -> filter ctx f c.rest))) in
    Cons { c with rest }
  | Cons c -> filter ctx f c.rest
  | l -> l

(* fold(op, acc, xs): from the left, like the calling convention. *)
let fold ctx op acc xs =
  let rec go acc l =
    match list ctx "fold" l with
    | Cons c -> go (apply ctx op (Tuple [ acc; c.head ])) c.rest
    | _ -> acc
  in
  go acc xs

(* sum = fn((op, xs), fold(op, op(), xs)), for a monoid op. A function is one
   if it is claimed to be. *)
let sum ctx op xs =
  match op with
  | Operator { monoid = true; identity; _ } -> fold ctx op (identity ()) xs
  | Closure c when has_identity c ->
    let pos = ctx.pos in
    let r = fold ctx op (claimed_identity ctx c) xs in
    ctx.pos <- pos;
    !in_claim ctx `Sum (List.filter (fun (a : claim) -> a.neutral <> None) c.folds) (slice ctx "sum" xs);
    r
  | _ -> fail ctx "`sum` needs a monoid, and %s is not one" (describe op)

(* match = fn((m, r), m(tag(r))(r(tag(r)))) *)
let tag_of ctx = function
  | Deferred _ | Io _ | Seq _ -> "deferred"
  | Map { entries = [ (Sym t, _) ]; default = None; _ } -> t
  | v -> fail ctx "expected a tagged value such as ok(x), got %s" (describe v)

let match_tag ctx m r =
  let t = of_string (tag_of ctx r) in
  apply ctx (apply ctx m t) (apply ctx r t)

(* ---- symbols ---- *)

let no_operation ctx name a b =
  fail ctx "`%s` is not defined for %s and %s" name (describe a) (describe b)

let compare_fn ?types name nums sets =
  let possible = function Map _ -> true | v -> is_type v in
  fn2 name (fun ctx a b ->
      match a, b with
      | Num a, Num b -> Bool (nums (Q.compare a b))
      | Char a, Char b -> Bool (nums (compare a b))
      | _ when types <> None && (is_type a && possible b || is_type b && possible a) ->
        let a = as_type ctx name a in
        Bool ((Option.get types) ctx a (as_type ctx name b))
      | Map a, Map b -> Bool (sets ctx a b)
      | _ ->
        no_operation ctx name a b)

(* Filled in below. On types, `/` is `quotient`. *)
let quotient_hook : (ctx -> t -> t -> t) ref = ref (fun _ _ _ -> assert false)

(* foldl(f)(a, b, c) = f(f(a, b), c) and foldr(f)(a, b, c) = f(a, f(b, c)): the
   two ways to make a function of any number of arguments from one of two, so
   that a g b g c can be written for g = foldl(f). *)
let folded right =
  let name = if right then "foldr" else "foldl" in
  fn1 name ~strict:false (fun _ op ->
      let run ctx = function
        | [ arg ] -> (
          let pos = ctx.pos in
          let call a b = ctx.pos <- pos; apply ctx op (Tuple [ a; b ]) in
          match pure ctx arg with
          | Tuple [] -> fail ctx "a function made by `%s` needs at least one argument" name
          | Tuple (x :: rest) when not right -> List.fold_left call x rest
          | Tuple xs ->
            let rec go = function [ x ] -> x | x :: rest -> let r = go rest in call x r | [] -> assert false in
            go xs
          | v -> v)
        | _ -> bad_arity ctx ()
      in
      Builtin
        { name = name ^ "(" ^ show (fun _ -> None) op ^ ")"; arity = 1; strict = false;
          made = Folded { op; right }; run })

let binary =
  let strictly ctx a b = subset ctx a b && not (subset ctx b a) in
  [ fn2 "-" (fun ctx a b ->
        match a, b with
        | Char a, Char b -> int (a - b)
        | Char _, _ | _, Char _ -> no_operation ctx "-" a b
        | _ ->
          let y = num ctx "-" b in
          Num (Q.sub (num ctx "-" a) y));
    fn2 "/" (fun ctx a b ->
        match a with
        | Map _ -> !quotient_hook ctx a b
        | _ when is_function a -> !quotient_hook ctx a b
        | _ ->
          let y = num ctx "/" b in
          let x = num ctx "/" a in
          if Q.sign y = 0 then fail ctx "division by zero" else Num (Q.div x y));
    compare_fn "<" ~types:strict_subtype (fun c -> c < 0) strictly;
    compare_fn ">" ~types:(fun ctx a b -> strict_subtype ctx b a) (fun c -> c > 0) (fun ctx a b -> strictly ctx b a);
    fn2 "≠" ~strict:false (fun ctx a b -> Bool (not (equal ctx a b))) ]

let operators =
  let id () = !identity in
  [ arith "+" 0 Q.add;
    arith "*" 1 Q.mul;
    operator "=" ~monoid:false ~strict:false ~identity:(fun () -> Bool true) same;
    operator "." ~identity:id ~check:is_callable (fun _ fs -> compose (List.rev fs));
    operator ".." ~identity:id ~check:is_callable (fun _ fs -> compose fs) ]

(* ---- primitive types ---- *)

(* Types are predicates, and every predicate answers for every value. *)
let has_tag = function
  | Deferred _ | Io _ | Seq _ -> true
  | Map { entries = [ (Sym _, _) ]; default = None; _ } -> true
  | _ -> false

let is_list_of ctx a v =
  let rec go l =
    match pure ctx l with
    | Nil -> true
    | Cons c -> boolean ctx "List" (strict ctx (apply ctx a c.head)) && go c.rest
    | _ -> false
  in
  go v

let is_char ctx v = match pure ctx v with Char _ -> true | _ -> false

let types =
  [ fn1 "Char" ~strict:false (fun ctx v -> Bool (is_char ctx v));
    fn1 "String" ~strict:false (fun ctx v ->
        let char = Builtin (fn1 "Char" ~strict:false (fun ctx v -> Bool (is_char ctx v))) in
        Bool (is_list_of ctx char v));
    fn1 "Number" ~strict:false (fun ctx v ->
        Bool (match pure ctx v with Num _ -> true | _ -> false));
    fn1 "Integer" ~strict:false (fun ctx v ->
        Bool (match pure ctx v with Num q -> Range.is_whole q | _ -> false));
    fn1 "Theorem" ~strict:false (fun ctx v -> Bool (is_theorem (pure ctx v)));
    fn1 "Theory" ~strict:false (fun ctx v -> Bool (match pure ctx v with Theory _ -> true | _ -> false));
    fn1 "Tagged" ~strict:false (fun ctx v ->
        if is_open v then fail ctx "cannot decide whether a function is Tagged";
        Bool (has_tag v));
    fn1 "List" ~strict:false (fun ctx a ->
        let a = match a with Map { default = None; _ } -> as_type ctx "List" a | a -> a in
        let b =
          fn1 ("List(" ^ show (fun _ -> None) a ^ ")") ~strict:false
            (fun ctx v -> Bool (is_list_of ctx a v))
        in
        Builtin { b with made = List_of a });
    fn1 "product" ~strict:false (fun ctx arg ->
        let part = function Deferred _ as t -> t | t -> as_type ctx "product" t in
        product (List.map part (items (pure ctx arg))));
    fn2 "functions" ~strict:false (fun ctx a b ->
        let part = function Deferred _ as t -> t | t -> as_type ctx "functions" t in
        let a = part a in
        functions_type a (part b)) ]

(* ---- structures ---- *)

let same = ("same", Builtin (fn1 "same" same_in))

(* The objects of Axm are all types. That is not a type itself, so only the laws
   may ask whether something is one of them. *)
let any_type =
  Builtin
    (fn1 Symbolic.objects ~strict:false (fun ctx v ->
         Bool (Subtype.quietly ctx (fun () -> as_type ctx "has" (pure ctx v)) <> None)))

let is_objects = function Builtin { name; _ } -> name = Symbolic.objects | _ -> false

let axm =
  let objects =
    fn1 Symbolic.objects ~strict:false (fun ctx _ -> fail ctx "%s are not a type" Symbolic.objects)
  in
  let part (e : Ast.t) =
    match e.node with
    | Fn (params, body) ->
      Closure { params; body; env = { modul = Subtype.no_module; vars = [] }; folds = [] }
    | Op o -> Hashtbl.find symbols o
    | _ -> assert false
  in
  fun () -> Tuple (Builtin objects :: List.map part Structure.axm)

(* Is this cat on all lists of some type, with []? *)
let is_elements ctx = function
  | "S", t -> (match (predicates ctx).view t with Elem _ -> true | _ -> false)
  | "op", Operator { op = "cat"; _ } | "e", Nil -> true
  | _ -> false

(* A law of a structure that is claimed helps with the laws after it. *)
let learn ctx w set law = ctx.laws <- Subtype.with_theorem w (set, law, law) ctx.laws

(* These theorems that need assumptions, as laws *)
let as_laws = function
  | Builtin { made = Theorem_of t; _ } -> (t.set, t.statement) :: t.parts
  | _ -> []

(* Do these parts follow the laws of this structure? [each] gets every law. *)
let structure ?(each = fun _ _ -> ()) ?(laws = fun () -> []) ?(learn = fun _ _ _ -> ()) ?(theorems = []) ?(proven = lazy []) ctx name args =
  let pos = ctx.pos in
  let split what n v = List.map (strict ctx) (unpack ctx (fun () -> what) n v) in
  let parts =
    List.map
      (fun (x, v) -> (x, if Structure.is_set x then as_type ctx name v else v))
      (Structure.named name ~split args)
  in
  List.iter
    (function
      | _, Map _ -> ()
      | x, op when Structure.is_function_part x && not (is_function op) ->
        fail ctx "`%s` expects a function, got %s" name (describe op)
      | _ -> ())
    parts;
  let parts = List.map (fun (x, v) -> (x, if is_objects v then any_type else v)) parts in
  let env = { modul = new_module ""; vars = same :: parts } in
  let answer =
    let inside e v =
      match apply ctx (eval ctx env e) v with
      | Tuple [ homs; test ] -> Subtype.decide (predicates ctx) (as_type ctx name homs) test
      | _ -> assert false
    in
    Structure.check name ~inside (fun law ->
        let sets = List.map (fun x -> List.assoc x parts) law.sets in
        let test = eval ctx env law.test in
        each (product sets) test;
        if List.exists is_objects sets then
          let w = predicates ctx in
          let try_types () =
            Structure.try_types law ~inside:(fun e v ->
                Option.value (Subtype.quietly ctx (fun () -> inside e v)) ~default:`Undecided)
              ~fails:(fun v -> Subtype.quietly ctx (fun () -> apply ctx test v) = Some (Bool false))
          in
          if Symbolic.proven w sets test then begin
            Subtype.trying w (fun t ->
                t.about_types w (name ^ law.about) (List.map snd parts) (product sets) test (fun () -> try_types () <> `Undecided));
            `Proven
          end
          else try_types ()
        else if Structure.is_free law ~elements:(is_elements ctx) parts then begin
          let w = predicates ctx in
          Subtype.trying w (fun t -> t.law w (product sets) test);
          `Proven
        end
        else
          let set = product sets in
          let w = { (predicates ctx) with laws = laws () } in
          let answer = Subtype.by_proven w proven theorems set test (fun w -> Subtype.decide w set test) in
          if answer = `Proven then learn w set test;
          answer)
  in
  ctx.pos <- pos;
  answer

(* ---- theorems ---- *)

let () =
  in_claim := fun ctx how claims args ->
    let pos = ctx.pos in
    let has (a : claim) =
      let t = as_type ctx a.operation (force ctx a.on) in
      List.for_all (fun v -> boolean ctx a.operation (strict ctx (apply ctx t v))) args
    in
    let ok = List.exists has claims in
    ctx.pos <- pos;
    if not ok then fail ctx "%s" (Structure.outside_claim how (List.length args))

(* What [structure] says if it may also use these theorems, which need
   assumptions. What it learns on the way is kept only if there are none. *)
let structure_by ctx ~theorems ~proven based name args =
  let assumed = List.concat_map as_laws based in
  let parts = ref [] in
  let answer =
    let each set law = parts := (set, law) :: !parts in
    if based = [] then
      structure ~each ~laws:(fun () -> ctx.laws) ~learn:(learn ctx) ~theorems ~proven ctx name args
    else begin
      let w = predicates ctx and theorems = theorems @ assumed in
      let laws = ref (List.fold_left (fun laws law -> Subtype.with_law w law laws) ctx.laws assumed) in
      let learn w set law = laws := Subtype.with_theorem ~steps:theorems w (set, law, law) !laws in
      structure ~each ~laws:(fun () -> !laws) ~learn ~theorems ~proven ctx name args
    end
  in
  (answer, List.rev !parts)

(* The value of proof((x => T, p), q, steps), see Parser.proof_form. Only this
   and assumption(...) make one. Called with values of its set, it gives what it
   says about them. *)
let theorem thm =
  let run ctx = function
    | [ v ] ->
      if not (boolean ctx "Theorem" (strict ctx (apply ctx thm.set v))) then
        fail ctx "this theorem is not about %s" (describe v);
      strict ctx (apply ctx thm.statement v)
    | _ -> assert false
  in
  let name = Structure.theorem_name ~assumed:thm.assumed (List.length thm.rests_on) in
  Builtin { name; arity = 1; strict = false; made = Theorem_of thm; run }

(* The structure that a claim is about, with its parts *)
let about_structure ctx about =
  match about with
  | Tuple [ f; parts ] -> (
    match strict ctx f with
    | Builtin { name; made = Itself; _ } when List.mem_assoc name Structure.all ->
      let args = unpack ctx (fun () -> "`" ^ name ^ "`") (Structure.arity name) (apply ctx parts unit) in
      Some (name, List.map (strict ctx) args)
    | _ -> None)
  | _ -> None

(* What a proof inside this one uses is not used by this one. *)
let apart ctx f =
  let before = ctx.used in
  Fun.protect f ~finally:(fun () -> ctx.used <- before)

let prove ctx set law statement about facts =
  apart ctx @@ fun () ->
  let pos = ctx.pos in
  let set = as_type ctx "proof" set in
  let facts = slice ctx "proof" facts in
  let find_theorems () =
    List.filter
      (fun v ->
        match strict ctx v with
        | v when is_theorem v -> true
        | Bool true -> false
        | Bool false -> Ast.fail_at pos "%s" Structure.false_step
        | v -> Ast.fail_at pos "%s" (Structure.no_step (describe v)))
      facts
    |> List.map (strict ctx)
  in
  let says = List.filter_map (function Builtin { made = Theorem_of t; _ } -> Some (t.set, t.statement) | _ -> None) in
  let world based =
    let w = predicates ctx in
    { w with laws = List.fold_left (fun laws law -> Subtype.with_law w law laws) ctx.laws (List.concat_map as_laws based) }
  in
  (* The proof, with some of the theorems that need assumptions, and the ones
     that the steps thm(x) in it need. *)
  let used = ref [] and parts = ref [] in
  let tracking f =
    ctx.used <- [];
    let r = f () in
    used := ctx.used;
    r
  in
  let plain () =
    let based, others = List.partition (fun thm -> assumptions thm <> []) (find_theorems ()) in
    let ask law based =
      tracking (fun () ->
          match
            Subtype.by_theorems (world based) (says others @ List.concat_map as_laws based) set statement (fun w ->
                Subtype.prove w set law)
          with
          | `Proven -> `Proven
          | `Not (Tuple [], None) -> `Failed "the claim is false"
          | `Not (v, claim) -> `Failed (Subtype.false_law (Structure.describe v) claim)
          | `Undecided -> `Failed (Structure.not_proven ""))
    in
    let kept, answer = Structure.least (ask law) based in
    (* Perhaps the claim needs no step thm(x) with an assumption. *)
    let needed = !used in
    let without = if needed = [] then answer else ask statement kept in
    (match without, answer with
     | `Proven, _ -> ()
     | _, `Proven -> used := needed
     | _, `Failed why -> Ast.fail_at pos "%s" why);
    kept
  in
  let differ a b x =
    let result f = strict ctx (apply ctx f x) in
    let r = result a in
    if equal ctx r (result b) then
      Ast.fail_at pos "%s" (Structure.no_difference ~at:(describe x) ~result:(describe r))
  in
  let kept =
    match about with
    | Tuple [ f; values ] when (match strict ctx f with
        | Builtin { name = "≠"; _ } -> Structure.is_value (fun v -> is_theorem (strict ctx v)) facts
        | _ -> false) -> (
      match List.map (strict ctx) (unpack ctx (fun () -> "`≠`") 2 (apply ctx values unit)) with
      | [ a; b ] when is_function a && is_function b ->
        differ a b (match facts with [ x ] -> x | xs -> Tuple xs);
        []
      | _ -> plain ())
    | _ -> (
      match about_structure ctx about with
      | None -> plain ()
      | Some (name, args) ->
        let based, others = List.partition (fun thm -> assumptions thm <> []) (find_theorems ()) in
        let ask based =
          let answer, laws = structure_by ctx ~theorems:(says others) ~proven:(lazy []) based name args in
          parts := laws;
          answer
        in
        let kept, answer = Structure.least ask based in
        (match answer with
         | `Proven -> ()
         | `Broken why -> Ast.fail_at pos "the claim %s is false: %s" name why
         | `Open laws -> Ast.fail_at pos "%s" (Structure.not_proven laws));
        kept)
  in
  let rests_on =
    List.fold_left (fun all v -> if List.memq v all then all else all @ [ v ]) [] (List.concat_map assumptions kept @ List.rev !used)
  in
  ctx.pos <- pos;
  let steps = says (List.map (strict ctx) facts) @ List.concat_map as_laws kept in
  ctx.pos <- pos;
  let w = world kept in
  let laws = Subtype.with_theorem ~steps w (set, law, statement) ctx.laws in
  if rests_on = [] then begin
    ctx.laws <- laws;
    if not (List.exists (fun (a, thm) -> w.same a set && w.same thm statement) ctx.theorems) then ctx.theorems <- (set, statement) :: ctx.theorems
  end;
  theorem { set; statement; assumed = false; rests_on; parts = (if rests_on = [] then [] else !parts) }

(* assumption((x => T, p), q): a theorem that needs no proof. If there is one, it
   is like any other. It is an error if a value shows that it is false. *)
let assume ctx set law statement about =
  apart ctx @@ fun () ->
  let pos = ctx.pos in
  let set = as_type ctx "assumption" set in
  let wrong why = Ast.fail_at pos "%s" (Structure.false_assumption why) in
  let parts =
    match about_structure ctx about with
    | Some (name, args) -> (
      match structure_by ctx ~theorems:[] ~proven:(lazy ctx.theorems) [] name args with
      | `Broken why, _ -> wrong why
      | `Proven, _ -> None
      | `Open _, parts -> Some parts)
    | None -> (
      match Subtype.prove { (predicates ctx) with laws = ctx.laws } set law with
      | `Not (Tuple [], None) -> wrong ""
      | `Not (v, claim) -> wrong (Subtype.false_law (Structure.describe v) claim)
      | `Proven -> None
      | `Undecided -> Some [])
  in
  ctx.pos <- pos;
  match parts with
  | None -> prove ctx set law statement about Nil
  | Some parts ->
    let w = predicates ctx in
    List.iter (Subtype.assuming w) ((set, statement) :: parts);
    theorem { set; statement; assumed = true; rests_on = []; parts }

let theorem_forms =
  [ fn "theorem" 5 (fun ctx -> function
      | [ set; law; statement; about; facts ] -> prove ctx set law statement about facts
      | _ -> assert false);
    fn "assumption" 5 (fun ctx -> function
      | [ set; law; statement; about; _ ] -> assume ctx set law statement about
      | _ -> assert false);
    fn1 "assumptions" (fun ctx v ->
        if not (is_theorem v) then fail ctx "%s" (Structure.not_a_theorem (describe v));
        of_list (assumptions v)) ]

let structures =
  List.map
    (fun (name, _) ->
      fn name (Structure.arity name) (fun ctx args ->
          match structure ctx name args with
          | `Proven -> Bool true
          | `Broken _ -> Bool false
          | `Open laws -> fail ctx "cannot decide whether %s: %s" (Structure.question name) laws))
    Structure.all

(* `Unknown if this cannot be decided. *)
let or_unknown ctx f =
  let pos = ctx.pos and depth = ctx.depth and waiting = ctx.waiting in
  let stack = ctx.stack and site = ctx.site in
  let answer =
    match f () with
    | r -> r
    | exception Ast.Error (_, text) when is_undecided text ->
      ctx.depth <- depth;
      ctx.waiting <- waiting;
      ctx.stack <- stack;
      `Unknown
  in
  ctx.pos <- pos;
  ctx.site <- site;
  answer

(* A check that a value is in this domain. It fails for one that is not. If this
   cannot be decided, the program goes on, and the checker gives a warning. But
   that something is a structure has to be proven. The answer is whether it is
   decided. *)
let must_be_in domain =
  let show = show (fun t -> match t.state with Done v -> Some v | _ -> None) in
  let known = ref [] in
  let is_structure = match domain with Builtin { made = Itself; name; _ } -> List.mem_assoc name Structure.all | _ -> false in
  (* An algorithm that calls itself passes the same structure on. *)
  let rec identical ctx a b =
    a == b
    ||
    match a, b with
    | Tuple a, Tuple b -> List.compare_lengths a b = 0 && List.for_all2 (identical ctx) a b
    | _ -> (predicates ctx).same a b
  in
  let is_in ctx v =
    match domain with
    | Builtin { name; arity; _ } when is_structure -> (
      let args = unpack ctx (fun () -> "`" ^ name ^ "`") arity v in
      match structure ~laws:(fun () -> ctx.laws) ~proven:(lazy ctx.theorems) ctx name (List.map (strict ctx) args) with
      | `Proven ->
        known := v :: List.filteri (fun i _ -> i < 7) !known;
        `Yes
      | `Broken why -> `No (": " ^ why)
      | `Open laws -> `Open (": " ^ laws))
    | _ -> if boolean ctx "on" (strict ctx (apply ctx (as_type ctx "on" domain) v)) then `Yes else `No ""
  in
  fun ctx v ->
    List.exists (identical ctx v) !known
    || begin
      match or_unknown ctx (fun () -> is_in ctx v) with
      | `Yes -> true
      | `No why -> fail ctx "%s is not in the domain %s%s" (describe v) (show domain) why
      | (`Unknown | `Open _) when !asking ->
        fail ctx "cannot decide whether %s is in the domain %s" (describe v) (show domain)
      | `Open laws -> fail ctx "%s" (Structure.not_in_domain (describe v) (show domain) laws)
      | `Unknown when is_structure -> fail ctx "%s" (Structure.not_in_domain (describe v) (show domain) "")
      | `Unknown -> false
    end

(* on(A, f) is f for the members of A, and an error for anything else. *)
let restrict ?name domain inside =
  let show = show (fun t -> match t.state with Done v -> Some v | _ -> None) in
  let must = must_be_in domain in
  let check ctx v = ignore (must ctx v) in
  let name = Option.value name ~default:("on(" ^ show domain ^ ", " ^ show inside ^ ")") in
  Builtin
    { name; arity = 1; strict = false;
      made = Restricted { domain; inside; check };
      run = (fun ctx -> function
        | [ v ] -> check ctx v; apply ctx inside v
        | _ -> assert false) }

(* inverse(S, op, e) gives the y with op(x, y) = e. In a group there is one for
   every x. *)
let inverse =
  let group = lazy (must_be_in (Builtin (List.find (fun b -> b.name = "Group") structures))) in
  fun ctx set op e ->
    let proven = (Lazy.force group) ctx (Tuple [ set; op; e ]) in
    let set = as_type ctx "inverse" set in
    let name =
      "inverse(" ^ String.concat ", " (List.map (show (fun _ -> None)) [ set; op; e ]) ^ ")"
    in
    let rec f' = lazy (Builtin f)
    and f =
      { name; arity = 1; strict = true; made = Inverse_of { set; op; e; proven };
        run = (fun ctx -> function
          | [ x ] -> (
            let pos = ctx.pos in
            let env = { modul = Subtype.no_module; vars = [ ("op", op); ("e", e); ("x", x) ] } in
            let is = eval ctx env Structure.inverts in
            let w = predicates ctx in
            let y =
              if w.cover set = None then Subtype.inverse w (set, op, e) (Lazy.force f') ~is x
              else Subtype.inverse_class w (set, op, e) (Lazy.force f') ~is x
            in
            ctx.pos <- pos;
            match y with
            | Some y -> y
            | None -> fail ctx "cannot decide what the inverse of %s is" (describe x))
          | _ -> assert false) }
    in
    restrict ~name set (Lazy.force f')

(* ---- quotients ---- *)

(* Do this once for the same values. What is not decided inside a question may be
   decided outside it, so that is not kept. *)
let once f =
  let known = ref [] in
  fun ctx a b ->
    let same = (predicates ctx).same in
    match List.find_opt (fun (x, y, _) -> same x a && same y b) !known with
    | Some (_, _, v) -> v
    | None ->
      let v = f ctx a b in
      if not !asking then known := (a, b, v) :: List.filteri (fun i _ -> i < 7) !known;
      v

let show_call name args = name ^ "(" ^ String.concat ", " (List.map (show (fun _ -> None)) args) ^ ")"

(* Two quotients are the same type if they have the same set, and the relations
   say the same about its members. *)
let same_quotient ctx a b =
  match a, b with
  | Builtin { made = Quotient_of p; _ }, Builtin { made = Quotient_of q; _ } -> (
    (predicates ctx).same a b
    ||
    let undecided () = fail ctx "cannot decide whether two quotients are equal" in
    match same_type ctx p.set q.set with
    | `Answer false -> false
    | `Not_types | `Undecided -> undecided ()
    | `Answer true -> (
      match Structure.same_relation.node with
      | Fn (params, body) -> (
        let env = { modul = Subtype.no_module; vars = [ ("r", p.rel); ("s", q.rel) ] } in
        let law = Closure { params; body; env; folds = [] } in
        match Subtype.decide (predicates ctx) (product [ p.set; p.set ]) law with
        | `Proven -> true
        | `Not _ -> false
        | `Undecided -> undecided ())
      | _ -> assert false))
  | _ -> false

let equivalence = lazy (must_be_in (Builtin (List.find (fun b -> b.name = "Equivalence") structures)))

(* s / r, the type of the classes of r on s. *)
let quotient =
  once @@ fun ctx set rel ->
  let set = as_type ctx "quotient" set in
  if not (is_function rel) then fail ctx "`quotient` expects a relation, got %s" (describe rel);
  let name = show_call "quotient" [ set; rel ] in
  let proven = (Lazy.force equivalence) ctx (Tuple [ set; rel ]) in
  let rec q = lazy (Builtin
    { name; arity = 1; strict = false; made = Quotient_of { set; rel; proven };
      run = (fun ctx -> function
        | [ v ] -> (
          match pure ctx v with
          | Builtin { made = Class_of c; _ } -> Bool (same_quotient ctx (Lazy.force q) c.quotient)
          | v when is_open v -> fail ctx "cannot decide whether a function is a class"
          | _ -> Bool false)
        | _ -> assert false) })
  in
  Lazy.force q

(* class(q)(x) is the set of all y with r(x, y). *)
let class_ ctx = function
  | Builtin { made = Quotient_of { set; _ }; _ } as q ->
    let name = show_call "class" [ q ] in
    let class_of _ = function [ x ] -> class_value q x | _ -> assert false in
    restrict ~name set (Builtin { name; arity = 1; strict = false; made = Class_maker q; run = class_of })
  | v -> fail ctx "`class` expects a quotient, got %s" (describe v)

let rec shape ctx t : t Structure.shape =
  match (match t with Deferred _ -> pure ctx t | t -> t) with
  | Builtin { made = Quotient_of { set; rel; _ }; _ } -> Quotient { set; rel }
  | Builtin { made = Product_of ts; _ } -> Parts (List.map (shape ctx) ts)
  | t -> Plain t

let rec representative ctx (shape : t Structure.shape) v =
  match shape with
  | Plain _ -> v
  | Quotient _ -> (match pure ctx v with Builtin { made = Class_of c; _ } -> c.member | _ -> assert false)
  | Parts ps -> (
    match pure ctx v with
    | Tuple vs -> Tuple (List.map2 (representative ctx) ps vs)
    | _ -> assert false)

(* lift(a, f): f on the members of the classes in a. It must not matter which
   members those are. *)
let lift =
  once @@ fun ctx a f ->
  let a = as_type ctx "lift" a in
  (match f with
   | Map _ -> ()
   | f when is_function f -> ()
   | f -> fail ctx "`lift` expects a function, got %s" (describe f));
  let shape = shape ctx a in
  if not (Structure.has_quotient shape) then fail ctx "%s" (Structure.no_quotient ^ ", got " ^ describe a);
  let types, law, rels = Structure.lift_law shape in
  let law =
    match law.node with
    | Fn (params, body) ->
      Closure { params; body; env = { modul = Subtype.no_module; vars = ("f", f) :: rels }; folds = [] }
    | _ -> assert false
  in
  let types = product types in
  let ask () = Subtype.by_proven { (predicates ctx) with laws = ctx.laws } (lazy ctx.theorems) [] types law (fun w -> Subtype.decide w types law) in
  (match or_unknown ctx (fun () -> (ask ()
                                    :> [ `Proven | `Not of t | `Undecided | `Unknown ])) with
   | `Proven -> ()
   | `Not v -> fail ctx "%s" (Structure.not_lifted shape v)
   | `Undecided | `Unknown ->
     if !asking then fail ctx "cannot decide whether equal classes give the same result";
     fail ctx "%s" Structure.lift_not_proven);
  let name = show_call "lift" [ a; f ] in
  restrict ~name a
    (Builtin
       { name; arity = 1; strict = false; made = Lifted { domain = a; inside = f };
         run = (fun ctx -> function
           | [ v ] -> apply ctx f (representative ctx shape v)
           | _ -> assert false) })

let effectful = function Ok v -> ok v | Error msg -> err msg

let functions =
  [ fn1 "id" ~strict:false (fun _ v -> v);
    number_fn "neg" Q.neg;
    number_fn "abs" Q.abs;
    number_fn "succ" (Q.add Q.one);
    number_fn "pred" (fun q -> Q.sub q Q.one);
    fn1 "not" (fun ctx a -> Bool (not (boolean ctx "not" a)));
    fn1 "code" (fun ctx -> function
      | Char c -> int c
      | v -> fail ctx "`code` expects Char, got %s" (describe v));
    fn1 "char" (fun ctx v ->
        ignore (num ctx "char" v);
        match scalar_value v with Some c -> Char c | None -> fail ctx "%s" (no_char v));
    fn1 "show" (fun ctx v -> of_string (text_of ctx "show" v));
    divide "divmod" (fun q r -> Tuple [ q; r ]);
    divide "div" (fun q _ -> q);
    divide "mod" (fun _ r -> r);
    fn2 "fst" ~strict:false (fun _ a _ -> a);
    fn2 "snd" ~strict:false (fun _ _ b -> b);
    fn2 "swap" ~strict:false (fun _ a b -> Tuple [ b; a ]);
    fn2 "duplicate" (fun ctx n x ->
        match count ctx "duplicate" n with
        | 1 -> x
        | n -> Tuple (List.init n (fun _ -> x)));
    fn1 "head" (fun ctx l -> (non_empty ctx "head" l).head);
    fn1 "tail" (fun ctx l -> list ctx "tail" (non_empty ctx "tail" l).rest);
    fn1 "len" (fun ctx l -> int (List.length (slice ctx "len" l)));
    fn2 "take" (fun ctx n l ->
        fst (take ctx (count ctx "take" n) (list ctx "take" l)));
    fn2 "split" (fun ctx l n ->
        let a, b = take ctx (count ctx "split" n) (list ctx "split" l) in
        Tuple [ a; list ctx "split" b ]);
    fn2 "lmap" lmap;
    fn2 "filter" filter;
    fn "fold" 3 (fun ctx -> function
      | [ op; acc; xs ] -> fold ctx op acc xs
      | _ -> bad_arity ctx ());
    fn2 "sum" sum;
    fn1 "domain" (fun ctx v ->
        match v with
        | Map ({ default = None; _ } as m) | Theory m ->
          Map (make_map (List.map (fun (k, _) -> (k, ready (Bool true))) m.entries))
        | _ -> fail ctx "`domain` expects a finite Map or a Theory, got %s" (describe v));
    fn2 "has" ~strict:false (fun ctx s x ->
        Bool (boolean ctx "has" (strict ctx (apply ctx (as_type ctx "has" (strict ctx s)) x))));
    fn2 "on" (fun ctx a f ->
        ignore (as_type ctx "on" a);
        match f with
        | Map _ -> restrict a f
        | f when is_function f -> restrict a f
        | f -> fail ctx "`on` expects a function, got %s" (describe f));
    fn "inverse" 3 (fun ctx -> function
      | [ set; op; e ] -> inverse ctx set op e
      | _ -> bad_arity ctx ());
    fn1 "size" (fun ctx s ->
        let set = as_type ctx "size" s in
        let pos = ctx.pos in
        let set_of ks = Some (as_type ctx "size" (Map (make_map (List.map (fun k -> (k, ready (Bool true))) ks)))) in
        let n = Subtype.size (predicates ctx) ~equal:(fun a b -> Some (equal ctx a b)) ~set_of set in
        ctx.pos <- pos;
        match n with
        | Some n -> int n
        | None -> fail ctx "cannot count the members of %s: it is not seen to be finite" (describe s));
    fn2 "quotient" quotient;
    fn1 "class" class_;
    fn2 "lift" lift;
    fn1 "comp" (fun ctx a -> algebra ctx "comp" [ a ]);
    fn2 "diff" (fun ctx a b ->
        if is_type a || is_type b then algebra ctx "diff" [ a; b ]
        else
          let a = finite_map ctx "diff" a in
          let b = finite_map ctx "diff" b in
          let stays (k, _) =
            match k, find ctx b k with
            | _, None -> true
            | _, Some u -> (match force ctx u with Bool b -> not b | _ -> false)
          in
          Map (make_map (List.filter stays a.entries)));
    fn2 "sub" (fun ctx a b ->
        if is_type a || is_type b then
          let a = as_type ctx "sub" a in
          Bool (subtype ctx a (as_type ctx "sub" b))
        else Bool (subset ctx (finite_map ctx "sub" a) (finite_map ctx "sub" b)));
    fn1 "force" ~strict:false Effects.force_effect;
    fn1 "fix" (fun ctx f ->
        let rec t =
          { label = ""; state = Pending (fun () -> apply ctx f self) }
        and self = Deferred t in
        force ctx t);
    fn1 "tag" ~strict:false (fun ctx v -> of_string (tag_of ctx v));
    fn2 "match" ~strict:false match_tag;
    fn1 "read" (fun ctx path ->
        let path = string ctx "read" path in
        Effects.io (fun () -> effectful (Result.map of_string (ctx.rt.read path))));
    fn2 "write" (fun ctx path x ->
        let path = string ctx "write" path and x = string ctx "write" x in
        Effects.io (fun () ->
            effectful (Result.map (fun () -> unit) (ctx.rt.write path x))));
    fn1 "log" (fun ctx v ->
        let s = if is_text ctx v then string ctx "log" v else text_of ctx "log" v in
        Effects.io (fun () -> effectful (Result.map (fun () -> unit) (ctx.rt.log s))));
    folded false;
    folded true;
    fn2 "async" ~strict:false (fun ctx f k ->
        Io (Bind (f, placed ctx (fun x -> apply ctx k x)))) ]

let register () =
  if Hashtbl.length builtins = 0 then begin
    Eval.same_type := same_type;
    Eval.same_quotient := same_quotient;
    quotient_hook := quotient;
    Symbolic.register ();
    List.iter (fun o -> Hashtbl.replace symbols o.op (Operator o)) operators;
    List.iter (fun b -> Hashtbl.replace symbols b.name (Builtin b)) binary;
    List.iter
      (fun o -> Hashtbl.replace builtins o.op (Operator o))
      [ logic "and" true; logic "or" false; cat; union; inter; effect_op ];
    List.iter (fun b -> Hashtbl.replace builtins b.name (Builtin b)) (types @ functions @ structures);
    Hashtbl.replace symbols "cat" (Operator cat);
    Hashtbl.replace symbols "×" (Hashtbl.find builtins "product");
    Hashtbl.replace symbols "→" (Hashtbl.find builtins "functions");
    (* Only the laws use this one. A program cannot write it. *)
    Hashtbl.replace symbols (fst same) (snd same);
    (* What the parser makes of a proof and of a claim about one *)
    List.iter (fun b -> Hashtbl.replace (if b.name = "assumptions" then builtins else symbols) b.name (Builtin b)) theorem_forms;
    Hashtbl.replace symbols "Theorem" (Hashtbl.find builtins "Theorem");
    List.iter
      (fun t ->
        Hashtbl.replace builtins t
          (Builtin (fn1 t ~strict:false (fun _ v -> tagged t v))))
      [ "ok"; "err"; "just"; "left"; "right" ];
    Hashtbl.replace builtins "nothing" (tagged "nothing" unit);
    Hashtbl.replace builtins "Axm" (axm ());
    identity := Hashtbl.find builtins "id"
  end

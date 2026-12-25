(* The evaluator: eager, with proper tail calls. *)
open Value
include Effects

(* Bounds nested, non-tail evaluation so runaway recursion is an ordinary
   error rather than a stack overflow. *)
let max_depth = 10_000

(* Filled in by Builtins and Interp, which depend on this module. *)
let symbols : (string, t) Hashtbl.t = Hashtbl.create 16
let builtins : (string, t) Hashtbl.t = Hashtbl.create 64
let static_import : (ctx -> modul -> string -> t) ref =
  ref (fun _ _ _ -> assert false)
let dynamic_import : (ctx -> modul -> t -> t) ref =
  ref (fun _ _ _ -> assert false)

(* Print a value, evaluating what it needs to. *)
let show_value ctx v = show (fun t -> Some (force ctx t)) v

(* ---- lists ---- *)

let list ctx who v =
  match strict ctx v with
  | (Nil | Cons _) as l -> l
  | v -> fail ctx "`%s` expects a List, got %s" who (describe v)

let slice ctx who l =
  let rec go acc l =
    match list ctx who l with
    | Cons c -> go (c.head :: acc) c.rest
    | _ -> List.rev acc
  in
  go [] l

let rebuild heads rest =
  (* last first *)
  List.fold_left (fun rest head -> Cons { head; rest }) rest heads

(* Put [stop] after a list. Once a cell is available, a rest that has not been
   computed yet stays deferred. *)
let rec append ctx l stop =
  let rec go acc l =
    match l with
    | Deferred { state = Pending _ | Running; _ } when acc <> [] ->
      let later = suspend (placed ctx (fun () -> append ctx l stop)) in
      rebuild acc (Deferred later)
    | _ -> (
      match list ctx "cat" l with
      | Cons c -> go (c.head :: acc) c.rest
      | _ -> rebuild acc stop)
  in
  go [] l

(* Read a value as a String. *)
let text ctx v =
  match strict ctx v with
  | Nil | Cons _ ->
    let cs = all_chars (List.map (strict ctx) (slice ctx "text" v)) in
    Option.map (fun cs -> String.concat "" (List.map Lexer.encode cs)) cs
  | _ -> None

(* ---- equality and maps ---- *)

(* Filled in by Builtins. Types are equal if each is a subtype of the other. *)
let same_type : (ctx -> t -> t -> [ `Answer of bool | `Not_types | `Undecided ]) ref =
  ref (fun _ _ _ -> assert false)

(* Structural, except for functions that are types. Any other function is only
   comparable to itself. Equal values must give equal results everywhere, so a
   map is never compared as a type: `union` and map keys can tell a map from a
   function, and one way to write a map from another. *)
let rec equal ctx a b =
  let a = pure ctx a and b = pure ctx b in
  match a, b with
  | Num x, Num y -> Q.equal x y
  | Char x, Char y -> x = y
  | Bool x, Bool y -> x = y
  | Sym x, Sym y -> x = y
  | Wild, Wild | Nil, Nil -> true
  | Tuple x, Tuple y ->
    List.length x = List.length y && List.for_all2 (equal ctx) x y
  | Cons x, Cons y -> x == y || (equal ctx x.head y.head && equal ctx x.rest y.rest)
  | Map x, Map y ->
    let same t u = equal ctx (force ctx t) (force ctx u) in
    x == y
    || List.length x.entries = List.length y.entries
       && List.for_all
            (fun (k, t) ->
              match find ctx y k with Some u -> same t u | None -> false)
            x.entries
       && (match x.default, y.default with
           | None, None -> true
           | Some t, Some u -> same t u
           | _ -> false)
  | Closure x, Closure y when x == y -> true
  | Builtin x, Builtin y when x == y -> true
  | Operator x, Operator y when x == y -> true
  | Composite x, Composite y when x == y -> true
  | _ when is_function a && is_function b -> (
    match !same_type ctx a b with
    | `Answer r -> r
    | `Not_types | `Undecided -> fail ctx "cannot decide whether two functions are equal")
  | (Io _ | Seq _), (Io _ | Seq _) ->
    a == b || fail ctx "cannot decide whether two effects are equal"
  | f, Map _ | Map _, f when is_open f -> fail ctx "cannot decide whether two maps are equal"
  | _ -> false

(* Look a key up without falling back to `_`. *)
and find ctx m k =
  match scalar k with
  | Some s -> SMap.find_opt s m.index
  | None when is_open k && List.exists (fun (k', _) -> kind k' = "Map") m.entries ->
    fail ctx "cannot decide whether two maps are equal"
  | None when is_function k -> None
  | None ->
    List.find_opt (fun (k', _) -> kind k' = kind k && equal ctx k' k) m.entries
    |> Option.map snd

let missing pos k =
  Ast.fail_at pos "key %s is not in the domain of the map"
    (show (fun _ -> None) k)

(* ---- arguments ---- *)

(* An argument list is a tuple: f(a, b) is f applied to (a, b), f() is f
   applied to (), and a single argument is just itself. So every call passes
   exactly one value. *)
let pack = function [ v ] -> v | vs -> Tuple vs
let items = function Tuple vs -> vs | v -> [ v ]

(* Match an argument against a pattern of [want] names. *)
let unpack ctx who want arg =
  if want = 1 then [ arg ]
  else
    let vs = items (pure ctx arg) in
    if List.length vs = want then vs
    else
      fail ctx "%s takes %d argument(s), got %d" (who ()) want (List.length vs)

(* ---- evaluation ---- *)

let lookup env name =
  match List.assoc_opt name env.vars with
  | Some v -> Some (ready v)
  | None -> (
    match Hashtbl.find_opt env.modul.binds name with
    | Some t -> Some t
    | None -> Option.map ready (Hashtbl.find_opt builtins name))

(* M(name) and get(M, name) when M has the bare name as a key. *)
let named_key f (arg : Ast.t) =
  match f, arg.node with
  | Map m, Name x -> symbol m x
  | _ -> None

let bind ctx c arg =
  let who () = describe (Closure c) in
  let vs = unpack ctx who (List.length c.params) arg in
  { c.env with vars = List.fold_left2 (fun e p v -> (p, v) :: e) c.env.vars c.params vs }

let call_from ctx (pos : Ast.pos) =
  ctx.pos <- pos;
  if pos.file = ctx.own then ctx.site <- pos

let rec eval ctx env (e : Ast.t) =
  ctx.depth <- ctx.depth + 1;
  if ctx.depth > max_depth then
    Ast.fail_at e.pos
      "recursion is too deep (over %d nested calls); is a base case missing?"
      max_depth;
  let site = ctx.site in
  let v = eval_tail ctx env e in
  ctx.site <- site;
  ctx.depth <- ctx.depth - 1;
  v

and suspend_expr ctx env e = suspend (placed ctx (fun () -> eval ctx env e))
and eval_all ctx env es = List.map (eval ctx env) es

(* Calls in tail position loop here without growing the stack. *)
and eval_tail ctx env (e : Ast.t) =
  ctx.pos <- e.pos;
  match e.node with
  | Num q -> Value.Num q
  | Chr c -> Char c
  | Str s -> of_string s
  | Bool b -> Value.Bool b
  | Wild -> Value.Wild
  | Op o -> Hashtbl.find symbols o
  | Name x -> (
    match lookup env x with
    | Some t -> force ctx t
    | None -> fail ctx "`%s` is not bound" x)
  | Paren e -> eval_tail ctx env e
  | Tuple es -> Value.Tuple (eval_all ctx env es)
  | List es -> of_list (eval_all ctx env es)
  | Fn (params, body) -> Closure { params; body; env; folds = [] }
  | Defer e -> Deferred (suspend_expr ctx env e)
  | Map m -> build_map ctx env m
  | Import path -> !static_import ctx env.modul path
  | Import_dyn e -> !dynamic_import ctx env.modul (eval ctx env e)
  | From (m, x) -> (
    let v = strict ctx (eval ctx env m) in
    ctx.pos <- e.pos;
    match v with
    | Map _ -> apply ctx v (Sym x)
    | v -> fail ctx "`open` expects a module, got %s" (describe v))
  (* Matching on a map written in place picks a branch without building the
     map, which keeps the branch in tail position. *)
  | Get ({ node = Map m; _ }, k) -> eval_tail ctx env (select ctx env e.pos m k)
  | Get (m, k) -> (
    let m = strict ctx (eval ctx env m) in
    match named_key m k with
    | Some t -> force ctx t
    | None ->
      let k = eval ctx env k in
      call_from ctx e.pos;
      apply ctx m k)
  | Call (f, args) -> (
    let f = eval ctx env f in
    let es = match args with [ { node = Tuple es; _ } ] -> es | es -> es in
    let many = List.length es > 1 in
    match f, args with
    (* and, or: an argument after the deciding one is never evaluated. A
       tuple written in place is the argument list itself. *)
    | Operator ({ stop = Some _; _ } as o), _ when many ->
      decide ctx o (List.map (fun a () -> eval ctx env a) es)
    | Seed (x, Operator ({ stop = Some _; _ } as o)), _ when many ->
      decide ctx o ((fun () -> x) :: List.map (fun a () -> eval ctx env a) es)
    | Seed (x, Operator ({ stop = Some b; _ } as o)), [ _ ]
      when truth ctx o x = b -> Value.Bool b
    | _ ->
    match by_name ctx env f args with
    | Some v -> v
    | None -> (
      let arg = pack (eval_all ctx env args) in
      call_from ctx e.pos;
      match f, arg with
      | (Deferred _ | Io _ | Seq _), Sym "deferred" -> f
      | _ ->
        let rec call f =
          match pure ctx f with
          | Closure c when is_fold ctx c arg -> fold_closure ctx c arg
          | Closure c when is_identity ctx c arg -> claimed_identity ctx c
          | Closure c -> eval_tail ctx (bind ctx c arg) c.body
          | Builtin { made = Restricted r; _ } -> r.check ctx arg; call r.inside
          | f -> apply ctx f arg
        in
        call f))

and truth ctx o v =
  match strict ctx v with
  | Value.Bool b -> b
  | v -> fail ctx "`%s` expects Boolean, got %s" o.op (describe v)

(* Look at arguments from the left until one of them settles the result. *)
and decide ctx o args =
  let stop = Option.get o.stop in
  Value.Bool
    (if List.exists (fun arg -> truth ctx o (arg ()) = stop) args then stop
     else not stop)

(* f(name), when f has the bare name as a key. defer(x) stands for
   map(deferred, x), so asking it for `deferred` gives the suspended
   computation without running it. *)
and by_name ctx env f args =
  match f, args with
  | (Deferred _ | Io _ | Seq _), [ { node = Name "deferred"; _ } ] -> Some f
  | (Deferred _ | Seq _), [ { node = Name x; _ } ] -> (
    match Option.map (force ctx) (lookup env x) with
    | Some (Sym "deferred") -> Some f
    | _ -> Option.map (force ctx) (named_key (pure ctx f) (List.hd args)))
  | _, [ a ] -> Option.map (force ctx) (named_key f a)
  | _ -> None

and key ctx env (e : Ast.t) =
  match e.node with
  | Name x -> Sym x
  | _ -> (
    match strict ctx (eval ctx env e) with
    | (Wild | Closure _ | Builtin _ | Operator _ | Composite _ | Seed _) as k ->
      Ast.fail_at e.pos "%s cannot be a map key" (describe k)
    | k -> k)

(* Keys are eager: all of them are evaluated, and must differ, even when the
   map is only matched on. Values stay as expressions. *)
and keyed ctx env (m : Ast.map) =
  let add acc ((k : Ast.t), v) =
    let kv = key ctx env k in
    if List.exists (fun (k', _) -> kind k' = kind kv && equal ctx k' kv) acc then
      Ast.fail_at k.pos "key %s is bound twice in one map"
        (show (fun _ -> None) kv);
    (kv, v) :: acc
  in
  List.rev (List.fold_left add [] m.pairs)

and build_map ctx env m =
  let entries =
    List.map (fun (k, v) -> (k, suspend_expr ctx env v)) (keyed ctx env m)
  in
  let default = Option.map (suspend_expr ctx env) m.default in
  Map (make_map ?default entries)

and select ctx env pos m (k : Ast.t) =
  let pairs = keyed ctx env m in
  let by_name =
    match k.node with
    | Name x ->
      List.find_opt (function Sym s, _ -> s = x | _ -> false) pairs
    | _ -> None
  in
  match by_name with
  | Some (_, v) -> v
  | None -> (
    let kv = pure ctx (eval ctx env k) in
    let matches (k, _) = kind k = kind kv && equal ctx k kv in
    match List.find_opt matches pairs, m.default with
    | Some (_, v), _ | None, Some v -> v
    | None, None ->
      let entries = List.map (fun (k, v) -> (k, suspend_expr ctx env v)) pairs in
      if is_set ctx entries then { k with node = Ast.Bool false } else missing pos kv)

(* A map is a set if all its values are true. It answers `false` for what is
   not in it. With a bare name as a key it is a record, or a tagged value such
   as ok(true). A value that fails is not true. *)
and is_set ctx entries =
  let is_true t =
    match Subtype.attempt ~real:true ctx (fun () -> strict ctx (force ctx t)) with
    | Ok (Value.Bool b) -> b
    | _ -> false
  in
  List.for_all (function Sym _, _ -> false | _ -> true) entries
  && List.for_all (fun (_, t) -> is_true t) entries

and apply ctx f arg =
  match f, arg with
  | (Deferred _ | Io _ | Seq _), Sym "deferred" -> f
  | _ -> (
    match pure ctx f with
    | Closure c when is_fold ctx c arg -> fold_closure ctx c arg
    | Closure c when is_identity ctx c arg -> claimed_identity ctx c
    | Closure c -> eval ctx (bind ctx c arg) c.body
    | Builtin b -> apply_builtin ctx b arg
    | Operator o ->
      apply_operator ctx o (items (if o.op_strict then pure ctx arg else arg))
    (* f(g(x)), under the same rules as any other call *)
    | Composite fs -> List.fold_left (fun v g -> apply ctx g v) arg fs
    | Seed (x, op) -> fold_from ctx x op (items arg)
    | Map m -> apply_map ctx m arg
    (* An effect stands for map(deferred, ...), so this is a lookup too. *)
    | Io _ | Seq _ -> missing ctx.pos (pure ctx arg)
    | v ->
      (* Everything else is a plain value, and v(op) starts a fold. For a
         function or a map it is an ordinary call. *)
      if is_function arg then Seed (v, arg)
      else
        fail ctx
          "%s is a value; to combine it, pass an operator first, as in 1(+)(2)"
          (describe v))

and apply_map ctx m arg =
  let k = pure ctx arg in
  match find ctx m k, m.default with
  | Some t, _ | None, Some t -> force ctx t
  | None, None ->
    let pos = ctx.pos in
    if is_set ctx m.entries then Value.Bool false else missing pos k

and apply_builtin ctx b arg =
  let partial name run = Builtin { b with name; arity = 1; run } in
  match b.name, if b.arity = 2 then pure ctx arg else arg with
  (* The two partial applications the spec uses. *)
  | "duplicate", (Num q as n) ->
    partial ("duplicate(" ^ Q.to_string q ^ ")") (fun ctx a -> b.run ctx (n :: a))
  | "split", (Num q as n) ->
    partial ("split(" ^ Q.to_string q ^ ")") (fun ctx a -> b.run ctx (a @ [ n ]))
  | _ ->
    let args = unpack ctx (fun () -> "`" ^ b.name ^ "`") b.arity arg in
    b.run ctx (if b.strict then List.map (strict ctx) args else args)

and apply_operator ctx o args =
  if o.stop <> None && args != [] then
    decide ctx o (List.map (fun v () -> v) args)
  else
  let args = if o.op_strict then List.map (strict ctx) args else args in
  List.iter (o.check ctx) args;
  match args with
  | [] -> o.identity ()
  | [ x ] -> x
  | _ -> o.fold ctx args

(* f(x, y, z) = f(f(x, y), z), if f is claimed to be associative. *)
and is_fold ctx c arg =
  c.folds <> [] && List.length c.params = 2
  && match pure ctx arg with Tuple (_ :: _ :: _ :: _) -> true | _ -> false

(* f() = e, if f is claimed to be a monoid with this identity. *)
and is_identity ctx c arg =
  has_identity c && List.length c.params = 2
  && match pure ctx arg with Tuple [] -> true | _ -> false

and has_identity c = List.exists (fun (a : claim) -> a.neutral <> None) c.folds

(* The same function may be a monoid on several types. *)
and claimed_identity ctx c =
  let pos = ctx.pos in
  let e = List.map (force ctx) (List.filter_map (fun (a : claim) -> a.neutral) c.folds) in
  ctx.pos <- pos;
  match e with
  | [] -> assert false
  | e :: rest ->
    if not (List.for_all (equal ctx e) rest) then
      fail ctx "%s has more than one identity" (describe (Closure c));
    e

and fold_closure ctx c arg =
  match items (pure ctx arg) with
  | x :: rest -> fold_from ctx x (Closure c) rest
  | [] -> assert false

(* x(op)(args...) = foldl(op, x, args) *)
and fold_from ctx x op args =
  match op, args with
  | _, [] -> x
  | Operator o, _ -> apply_operator ctx o (x :: args)
  | _ -> List.fold_left (fun acc a -> apply ctx op (Value.Tuple [ acc; a ])) x args

let () = apply_hook := apply

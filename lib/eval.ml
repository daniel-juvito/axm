(* The evaluator: eager, with proper tail calls. *)
open Value
include Effects

(* Bounds how deep evaluation nests in the stack of the interpreter, so that
   running out of it is an ordinary error. *)
let max_depth = 10_000

(* Bounds the calls of the program that wait for another call, so that runaway
   recursion ends. They are not on that stack, see [rest]. Questions about types
   try many arguments, and are not worth that much work. *)
let max_waiting = 1_000_000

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

(* Two quotients. This is filled in there too. *)
(* What is claimed holds for the members of a type. This fails if none of these
   claims is about all these values. *)
let in_claim : (ctx -> [ `Fold | `Chain | `Sum ] -> claim list -> t list -> unit) ref =
  ref (fun _ _ _ _ -> assert false)
let same_quotient : (ctx -> t -> t -> bool) ref = ref (fun _ _ _ -> assert false)

(* A function with a parameter written defer(x) gives a value where another one
   with the same results fails, so [equal] cannot compare them as types. *)
let waits = function Closure c -> Ast.defers c.body | _ -> false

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
  | Sym s, (Cons _ as l) | (Cons _ as l), Sym s -> equal ctx (of_string s) l
  | Cons x, Cons y -> x == y || (equal ctx x.head y.head && equal ctx x.rest y.rest)
  | Map x, Map y | Theory x, Theory y ->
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
  (* With or without the mark of a claim it is the same function. *)
  | Closure x, Closure y when x == y || (x.body == y.body && x.env == y.env) -> true
  | Builtin x, Builtin y when x == y -> true
  | Operator x, Operator y when x == y -> true
  | Composite x, Composite y when x == y -> true
  | Builtin { made = Class_of a; _ }, Builtin { made = Class_of b; _ } ->
    !same_quotient ctx a.quotient b.quotient
    && (match a.quotient with
        | Builtin { made = Quotient_of q; _ } -> (
          let pos = ctx.pos in
          let r = strict ctx (!apply_hook ctx q.rel (Tuple [ a.member; b.member ])) in
          ctx.pos <- pos;
          match r with
          | Bool r -> r
          | v -> fail ctx "`=` expects Boolean, got %s" (describe v))
        | _ -> assert false)
  | Builtin { made = Quotient_of _; _ }, Builtin { made = Quotient_of _; _ } -> !same_quotient ctx a b
  (* A class is no other function, even if that has the same members. *)
  | c, f when is_class c && is_function f || is_class f && is_function c ->
    if is_open c || is_open f then fail ctx "cannot decide whether two functions are equal" else false
  | _ when is_function a && is_function b && (waits a || waits b) ->
    fail ctx "cannot decide whether two functions are equal"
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
  match scalar (key_of k) with
  | Some s -> SMap.find_opt s m.index
  | None when is_open k && List.exists (fun (k', _) -> kind k' = "Map") m.entries ->
    fail ctx "cannot decide whether two maps are equal"
  | None when is_function k && not (is_class k) -> None
  | None ->
    List.find_opt (fun (k', _) -> kind k' = kind k && equal ctx k' k) m.entries
    |> Option.map snd

let missing pos k =
  Ast.fail_at pos "key %s is not in the domain of the map"
    (show (fun _ -> None) k)

let not_exported pos k = Ast.fail_at pos "the Theory does not export %s" (show (fun _ -> None) k)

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
  | Some (Waiting t) -> Some t
  | Some v -> Some (ready v)
  | None -> (
    match find_binding env.modul name with
    | Some t -> Some t
    | None -> Option.map ready (Hashtbl.find_opt builtins name))

(* M("name") and get(M, "name"), without making a list of the text first. *)
let named_key f (arg : Ast.t) =
  match f, arg.node with
  | (Map m | Theory m), Str x -> symbol m x
  | _ -> None

let bind ctx c arg =
  let who () = describe (Closure c) in
  let vs = unpack ctx who (List.length c.params) arg in
  { c.env with vars = List.fold_left2 (fun e p v -> (p, v) :: e) c.env.vars c.params vs }

let call_from ctx (pos : Ast.pos) =
  ctx.pos <- pos;
  if pos.file = ctx.own then ctx.site <- pos

(* What is left to do when a call inside another one gives its value. This is
   the stack of the program, kept on the heap, so that it can be much deeper
   than the stack of the interpreter. Each entry has the site to go back to. *)
type rest =
  | Done
  | Keep of { site : Ast.pos; waiting : thunk; rest : rest }  (* the value of this argument *)
  | Callee of { site : Ast.pos; env : env; call : Ast.t; args : Ast.t list; rest : rest }
  | Args of
      { site : Ast.pos; env : env; call : Ast.t; f : t; ready : t list; next : arg list; rest : rest }
  | Items of
      { site : Ast.pos; env : env; make : t list -> t; ready : t list; next : Ast.t list; rest : rest }
  | Decide of { site : Ast.pos; env : env; o : operator; next : Ast.t list; rest : rest }
  | Head of { site : Ast.pos; env : env; call : Ast.t; x : t; next : Ast.t list; rest : rest }
      (* the operator in x(op, a, b) *)
  | Pick of
      { site : Ast.pos; env : env; at : Ast.pos; map : Ast.map; pairs : (t * Ast.t) list; key : Ast.t;
        rest : rest }

(* An argument, or one for a parameter written defer(x). *)
and arg = Now of Ast.t | Later of Ast.t

let too_deep (e : Ast.t) limit =
  Ast.fail_at e.pos "recursion is too deep (over %d nested calls); is a base case missing?" limit

(* Something that waited goes on, at its own site. *)
let back ctx site =
  ctx.site <- site;
  ctx.waiting <- ctx.waiting - 1

(* A value that needs no call inside it, so nothing has to wait for it. *)
let is_atom env (e : Ast.t) =
  match e.node with
  | Name x -> (match List.assoc_opt x env.vars with Some (Waiting { state = Code _; _ }) -> false | _ -> true)
  | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Infix _ | Fn _ | Defer _ -> true
  | _ -> false

(* The names of a let, and what they stand for. Filled in by Interp. *)
let enter_let : (ctx -> env -> Ast.block -> env) ref = ref (fun _ _ _ -> assert false)

(* Evaluate from inside the interpreter, as built-in functions do. *)
let rec eval ctx env (e : Ast.t) =
  ctx.depth <- ctx.depth + 1;
  if ctx.depth > max_depth then too_deep e max_depth;
  let site = ctx.site in
  let v = run ctx env e Done in
  ctx.site <- site;
  ctx.depth <- ctx.depth - 1;
  v

and suspend_expr ctx env e = suspend (placed ctx (fun () -> eval ctx env e))

and atom ctx env (e : Ast.t) =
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
  | Infix (2, e) -> atom ctx env e
  | Infix (_, e) -> (
    let v = atom ctx env e in
    ctx.pos <- e.pos;
    match pure ctx v with
    | Operator _ | Closure { folds = _ :: _; _ } -> v
    | Builtin { made = Itself; name; _ } when Ast.chains name -> v
    | Builtin { made = Folded _; _ } -> v
    | v ->
      let x = match e.node with Name x -> x | _ -> assert false in
      fail ctx "%s" (Ast.no_chain x ~claim:(match v with Closure _ -> true | _ -> false)))
  | Fn (params, body) -> Closure { params; body; env; folds = [] }
  | Defer e -> Deferred (suspend_expr ctx env e)
  | _ -> assert false

(* Evaluate e, and then do the rest. Every call here is a tail call, and so is
   every call in [finish] and the functions between them. A call in tail
   position of the program adds nothing to the rest. *)
and run ctx env (e : Ast.t) rest =
  ctx.pos <- e.pos;
  match e.node with
  | Name x when not (is_atom env e) -> (
    match List.assoc x env.vars with
    | Waiting ({ state = Code { site; env; code }; _ } as waiting) ->
      let now = ctx.site in
      ctx.site <- site;
      (match rest with
       (* What waits for a value that is only this one gets it from here, so a
          loop through such arguments needs no space. *)
       | Keep k ->
         k.waiting.state <- Pending (fun () -> resume ctx waiting);
         run ctx env code (Keep { k with waiting })
       | _ -> inside ctx env code (Keep { site = now; waiting; rest }))
    | _ -> assert false)
  | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ | Name _ | Infix _ | Fn _ | Defer _ ->
    finish ctx (atom ctx env e) rest
  | Paren e | Defers (_, e) -> run ctx env e rest
  | Tuple es -> items_from ctx env (fun vs -> Value.Tuple vs) [] es rest
  | List es -> items_from ctx env of_list [] es rest
  | Map m -> finish ctx (build_map ctx env m) rest
  | Export names ->
    let entry (e : Ast.t) = match e.node with Name x -> (Sym x, suspend_expr ctx env e) | _ -> assert false in
    finish ctx (Theory (make_map (List.map entry names))) rest
  | Import path -> finish ctx (!static_import ctx env.modul path) rest
  | Let b -> run ctx (!enter_let ctx env b) b.body rest
  | Open e -> finish ctx (!dynamic_import ctx env.modul (eval ctx env e)) rest
  | From (m, x) -> (
    let v = strict ctx (eval ctx env m) in
    ctx.pos <- e.pos;
    match v with
    | Theory _ -> finish ctx (apply ctx v (Sym x)) rest
    | v -> fail ctx "names in brackets need a Theory, the value of export(...), got %s" (describe v))
  (* Matching on a map written in place picks a branch without building the
     map, which keeps the branch in tail position. *)
  | Get ({ node = Map map; _ }, key) -> (
    let pairs = keyed ctx env map in
    let by_name =
      match key.node with
      | Str x -> List.find_opt (function Sym s, _ -> s = x | _ -> false) pairs
      | _ -> None
    in
    match by_name with
    | Some (_, v) -> run ctx env v rest
    | None ->
      if is_atom env key then run ctx env (pick ctx env e.pos map pairs key (atom ctx env key)) rest
      else inside ctx env key (Pick { site = ctx.site; env; at = e.pos; map; pairs; key; rest }))
  | Get (m, k) -> (
    let m = strict ctx (eval ctx env m) in
    match named_key m k with
    | Some t -> finish ctx (force ctx t) rest
    | None ->
      let k = eval ctx env k in
      call_from ctx e.pos;
      finish ctx (apply ctx m k) rest)
  | Call (f, args) ->
    if is_atom env f then called ctx env e (atom ctx env f) args rest
    else inside ctx env f (Callee { site = ctx.site; env; call = e; args; rest })

(* Evaluate e, for which something has to wait. *)
and inside ctx env e rest =
  ctx.waiting <- ctx.waiting + 1;
  let limit = if !asking then max_depth else max_waiting in
  if ctx.waiting > limit then too_deep e limit;
  run ctx env e rest

(* v is what the rest was waiting for. *)
and finish ctx v rest =
  match rest with
  | Done -> v
  | Keep { site; waiting; rest } ->
    back ctx site;
    (* As in [resume] *)
    if tag v <> Some "deferred" then waiting.state <- Done v;
    finish ctx v rest
  | Callee { site; env; call; args; rest } -> back ctx site; called ctx env call v args rest
  | Args { site; env; call; f; ready; next; rest } ->
    back ctx site;
    args_from ctx env call f (v :: ready) next rest
  | Items { site; env; make; ready; next; rest } ->
    back ctx site;
    items_from ctx env make (v :: ready) next rest
  | Decide { site; env; o; next; rest } ->
    back ctx site;
    decided ctx env o v next rest
  | Head { site; env; call; x; next; rest } ->
    back ctx site;
    seed_head ctx env call x v next rest
  | Pick { site; env; at; map; pairs; key; rest } ->
    back ctx site;
    run ctx env (pick ctx env at map pairs key v) rest

and items_from ctx env make ready next rest =
  match next with
  | [] -> finish ctx (make (List.rev ready)) rest
  | e :: next when is_atom env e -> items_from ctx env make (atom ctx env e :: ready) next rest
  | e :: next -> inside ctx env e (Items { site = ctx.site; env; make; ready; next; rest })

and args_from ctx env call f ready next rest =
  match next with
  | [] -> applied ctx call f (pack (List.rev ready)) rest
  | Later code :: next ->
    let waiting = { state = Code { site = ctx.site; env; code }; label = "" } in
    args_from ctx env call f (Waiting waiting :: ready) next rest
  | Now e :: next when is_atom env e -> args_from ctx env call f (atom ctx env e :: ready) next rest
  | Now e :: next -> inside ctx env e (Args { site = ctx.site; env; call; f; ready; next; rest })

(* and, or: look at the arguments from the left until one of them settles the result. *)
and decide_from ctx env o next rest =
  match next with
  | [] -> finish ctx (Value.Bool (not (Option.get o.stop))) rest
  | e :: next when is_atom env e -> decided ctx env o (atom ctx env e) next rest
  | e :: next -> inside ctx env e (Decide { site = ctx.site; env; o; next; rest })

and decided ctx env o v next rest =
  let stop = Option.get o.stop in
  if truth ctx o v = stop then finish ctx (Value.Bool stop) rest
  else decide_from ctx env o next rest

and called ctx env (e : Ast.t) f args rest =
  let es = match args with [ { node = Tuple es; _ } ] -> es | es -> es in
  let many = match es with _ :: _ :: _ -> true | _ -> false in
  (* A single argument may ask for "deferred", see [is_deferred]. *)
  let f = match f with Deferred _ when many -> pure ctx f | _ -> f in
  match f, args with
  | Closure c, _ when folds_late c es -> run ctx env (Ast.nested { e with node = Call (callee e, es) }) rest
  (* and, or: an argument after the deciding one is never evaluated. A
     tuple written in place is the argument list itself. *)
  | Operator ({ stop = Some _; _ } as o), _ when many -> decide_from ctx env o es rest
  (* x(op, a, b) for an x that is not a function or a map: op comes first, so
     that and, or and a parameter written defer(x) can see it. *)
  | x, _ when many && is_plain x -> (
    match es with
    | op :: next when is_atom env op -> seed_head ctx env e x (atom ctx env op) next rest
    | op :: next -> inside ctx env op (Head { site = ctx.site; env; call = e; x; next; rest })
    | [] -> assert false)
  | _ -> (
    match by_name ctx f args with
    | Some v -> finish ctx v rest
    | None -> args_from ctx env e f [] (arguments f args es) rest)

(* f(a, b, c), where f is claimed to be associative and its second argument may
   not be needed. *)
and folds_late c es =
  List.length es > 2 && List.length c.params = 2 && Ast.defers c.body && c.folds <> []
  && not (List.exists (fun (a : claim) -> a.relation) c.folds)

and callee (e : Ast.t) = match e.node with Call (f, _) -> f | _ -> assert false

(* Which arguments wait until they are used. One that computes all of them, as
   p in f(p), does not. *)
and arguments f args es =
  let now = List.map (fun e -> Now e) args in
  match f with
  | Closure { params; body; _ } when Ast.defers body && List.compare_lengths params es = 0 ->
    List.map2 (fun e later -> if later then Later e else Now e) es (Ast.deferred params body)
  | _ -> now

(* x(op, a, b) once op is known: op(x, a, b), which stops early for and and
   or, and waits with a and b if the second parameter of op does. *)
and seed_head ctx env e x op next rest =
  ctx.pos <- e.pos;
  match op with
  | Operator ({ stop = Some _; _ } as o) -> decided ctx env o x next rest
  | Closure { params = [ _; _ ] as params; body; _ }
    when Ast.defers body && List.nth (Ast.deferred params body) 1 ->
    args_from ctx env e x [ op ] (List.map (fun e -> Later e) next) rest
  | _ -> args_from ctx env e x [ op ] (List.map (fun e -> Now e) next) rest

(* defer(x) stands for map("deferred" => x), so asking it for "deferred" gives
   the suspended computation without running it. *)
and is_deferred ctx k = equal ctx (Sym "deferred") k

and applied ctx (e : Ast.t) f arg rest =
  call_from ctx e.pos;
  match f, arg with
  | (Deferred _ | Io _ | Seq _), Cons _ when is_deferred ctx arg -> finish ctx f rest
  | _ ->
    let rec call f =
      match pure ctx f with
      | Closure c when is_fold ctx c arg -> finish ctx (fold_closure ctx c arg) rest
      | Closure c when is_identity ctx c arg -> finish ctx (claimed_identity ctx c) rest
      | Closure c -> run ctx (bind ctx c arg) c.body rest
      | Builtin { made = Restricted r; _ } -> r.check ctx arg; call r.inside
      | f -> finish ctx (apply ctx f arg) rest
    in
    call f

and truth ctx o v =
  match strict ctx v with
  | Value.Bool b -> b
  | v -> fail ctx "`%s` expects Boolean, got %s" o.op (describe v)

and by_name ctx f args =
  match args with [ a ] -> Option.map (force ctx) (named_key f a) | _ -> None

and key ctx env (e : Ast.t) =
  let rec spine n = function Cons c when n < max_key -> spine (n + 1) (strict ctx c.rest) | _ -> () in
  match strict ctx (eval ctx env e) with
  | k when is_class k -> k
  | (Wild | Closure _ | Builtin _ | Operator _ | Composite _) as k ->
    Ast.fail_at e.pos "%s cannot be a map key" (describe k)
  | Cons { head = Char _; _ } as k -> spine 0 k; key_of k
  | k -> k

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

(* The branch of a map written in place for the key k, which has the value v. *)
and pick ctx env pos (m : Ast.map) pairs (k : Ast.t) v =
  let kv = pure ctx v in
  let matches (k, _) = kind k = kind kv && equal ctx k kv in
  match List.find_opt matches pairs, m.default with
  | Some (_, v), _ | None, Some v -> v
  | None, None ->
    let entries = List.map (fun (k, v) -> (k, suspend_expr ctx env v)) pairs in
    if is_set ctx entries then { k with node = Ast.Bool false } else missing pos kv

(* A map is a set if all its values are true. It answers `false` for what is
   not in it. A value that fails is not true. *)
and is_set ctx entries =
  let is_true t =
    match Subtype.attempt ~real:true ctx (fun () -> strict ctx (force ctx t)) with
    | Ok (Value.Bool b) -> b
    | _ -> false
  in
  List.for_all (fun (_, t) -> is_true t) entries

and apply ctx f arg =
  match f, arg with
  | (Deferred _ | Io _ | Seq _), Cons _ when is_deferred ctx arg -> f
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
    | Map m -> apply_map ctx m arg
    | Theory m -> (
      let k = pure ctx arg in
      match find ctx m k with Some t -> force ctx t | None -> not_exported ctx.pos k)
    (* An effect stands for map((deferred, ...)), so this is a lookup too. *)
    | Io _ | Seq _ -> missing ctx.pos (pure ctx arg)
    (* Everything else is a plain value. For a function or a map it is an
       ordinary call. *)
    | v -> seed_call ctx v arg)

(* x(op) is op(x), and x(op, a, b) is op(x, a, b), for a plain value x. *)
and seed_call ctx x arg =
  let pos = ctx.pos in
  let pure v = let v = pure ctx v in ctx.pos <- pos; v in
  match pure arg with
  | op when is_function op -> apply ctx op x
  (* x(m) is m(x) for a set or a map m too: everything that can be called *)
  | Map _ as m -> apply ctx m x
  | Tuple (op :: (_ :: _ as args)) when is_function (pure op) -> seed_from ctx x (pure op) args
  | _ ->
    fail ctx "%s is a value; to combine it, pass an operator first, as in 1(+, 2)" (describe x)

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
  | name, Tuple (_ :: _ :: _ :: _ as args) when b.made = Itself && Ast.is_relation name -> chain ctx (Builtin b) args
  (* -(x, a, b) is -(-(x, a), b), and the same for /: a right action, folded
     from the left. A → B → C is A → (B → C), folded from the right. *)
  | ("-" | "/"), Tuple (x :: (_ :: _ :: _ as args)) when b.made = Itself ->
    let pos = ctx.pos in
    List.fold_left (fun acc a -> ctx.pos <- pos; apply ctx (Builtin b) (Value.Tuple [ acc; a ])) x args
  (* ≠(a, b, c): all of them differ *)
  | "≠", Tuple (_ :: _ :: _ :: _ as args) when b.made = Itself ->
    let pos = ctx.pos in
    Value.Bool
      (List.for_all
         (fun (x, y) -> ctx.pos <- pos; strict ctx (apply ctx (Builtin b) (Value.Tuple [ x; y ])) = Value.Bool true)
         (Ast.ordered_pairs args))
  | "functions", Tuple (a :: (_ :: _ :: _ as rest)) when b.made = Itself ->
    let pos = ctx.pos in
    let tail = apply ctx (Builtin b) (Value.Tuple rest) in
    ctx.pos <- pos;
    apply ctx (Builtin b) (Value.Tuple [ a; tail ])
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
    let stop = Option.get o.stop in
    Value.Bool (if List.exists (fun v -> truth ctx o v = stop) args then stop else not stop)
  else
  let args = if o.op_strict then List.map (strict ctx) args else args in
  List.iter (o.check ctx) args;
  match args with
  | [] -> o.identity ()
  | [ x ] when o.op <> "=" -> x
  | _ -> o.fold ctx args

(* f(x, y, z) means something if f is claimed to be associative or transitive. *)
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
  let relations, operations = List.partition (fun (a : claim) -> a.relation) c.folds in
  match items (pure ctx arg) with
  | _ when relations <> [] && operations <> [] -> fail ctx "%s %s" (describe (Closure c)) Ast.two_meanings
  | args when relations <> [] -> !in_claim ctx `Chain relations args; chain ctx (Closure c) args
  | x :: rest as args -> !in_claim ctx `Fold operations args; fold_from ctx x (Closure c) rest
  | [] -> assert false

(* r(a, b, c) is r(a, b) and r(b, c), for a transitive relation. *)
and chain ctx r args =
  let pos = ctx.pos in
  let rec go = function
    | a :: (b :: rest as next) -> (
      ctx.pos <- pos;
      match strict ctx (apply ctx r (Value.Tuple [ a; b ])) with
      | Value.Bool false as v -> v
      | Bool true when rest <> [] -> go next
      | Bool true as v -> v
      | v ->
        ctx.pos <- pos;
        fail ctx "%s is claimed to be a relation, but it gives %s" (describe r) (describe v))
    | _ -> assert false
  in
  go args

(* foldl(op, x, args) *)
and fold_from ctx x op args =
  match op, args with
  | _, [] -> x
  | Operator o, _ -> apply_operator ctx o (x :: args)
  | _ -> List.fold_left (fun acc a -> apply ctx op (Value.Tuple [ acc; a ])) x args

(* x(op, args...) = op(x, args...): what that means is up to op *)
and seed_from ctx x op args =
  match op with
  | Operator o -> apply_operator ctx o (x :: args)
  | _ -> apply ctx op (Value.Tuple (x :: args))

let () = apply_hook := apply; eval_hook := eval

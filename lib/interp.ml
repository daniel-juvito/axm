(* Modules, static checks and the entry points. *)
open Value
open Eval

type checks = { claims : (Ast.pos * Ast.t * Ast.t * string) list; exprs : Ast.t list; parts : thunk list }

let env_of modul = { modul; vars = [] }

let is_bound env x = List.mem_assoc x env.vars || find_binding env.modul x <> None

(* ---- files ---- *)

let module_path dir name =
  let name = if Filename.check_suffix name ".axm" then name else name ^ ".axm" in
  if Filename.is_relative name then Filename.concat dir name else name

(* Resolve `.` and `..` so one file has one identity however it is reached. *)
let normalize path =
  let path =
    if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path
  in
  let step acc = function
    | "" | "." -> acc
    | ".." -> (match acc with _ :: t -> t | [] -> [])
    | s -> s :: acc
  in
  "/" ^ String.concat "/" (List.rev (List.fold_left step [] (String.split_on_char '/' path)))

(* A path as it stands in messages: without the directory we are in. *)
let shown path =
  let here = Sys.getcwd () ^ "/" in
  let n = String.length here in
  if String.starts_with ~prefix:here path then String.sub path n (String.length path - n)
  else path

let read_file path =
  match
    let ic = open_in_bin path in
    Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
        really_input_string ic (in_channel_length ic))
  with
  | s -> Ok s
  | exception Sys_error msg -> Error msg
  | exception End_of_file -> Error (path ^ ": unexpected end of file")

(* ---- open ---- *)

(* The names in this file that are bound to import("path"). If one is bound
   twice, the first binding counts, as everywhere. *)
let static_imports ~imports ~bound stmts =
  let add (imports, seen) (s : Ast.stmt) =
    match s with
    | Bind (_, x, _) when bound x || List.mem x seen -> (imports, seen)
    | Bind (_, x, { node = Import path; _ }) -> ((x, path) :: imports, x :: seen)
    | Bind (_, x, _) -> (imports, x :: seen)
    | _ -> (imports, seen)
  in
  fst (List.fold_left add (imports, []) stmts)

(* The file whose names `open(m)` takes. *)
let opened_file dir imports (m : Ast.t) =
  let file path = normalize (module_path dir path) in
  match (Subtype.strip m).node with
  | Import path -> file path
  | Name x when List.mem_assoc x imports -> file (List.assoc x imports)
  | _ ->
    Ast.fail_at m.pos
      "`open` can only take all names of an import(\"...\"), or of a name bound to one; \
       list the names, as in open(P, x, y)"

(* The lets around the value of a file, and that value. *)
let rec around (e : Ast.t) =
  match e.node with Let b -> let blocks, v = around b.body in (b :: blocks, v) | _ -> ([], e)

(* The names in a map that ends a file, if it has nothing but names. *)
let exports (e : Ast.t) =
  match e.node with
  | Map { pairs; default = None } ->
    let name ((k : Ast.t), _) = match k.node with Name x -> x | _ -> raise Exit in
    (try Some (List.map name pairs) with Exit -> None)
  | _ -> None

(* All names that a file gives, each with how many files lie between it and a
   file that binds the name itself. They are read from the code, because they
   have to be known before anything runs. Files may open each other, so the
   way to a name goes through every file that is reached, the nearest first. *)
let names_of pos file =
  let read pos file =
    match read_file file with
    | Error msg -> Ast.fail_at pos "cannot load module: %s" msg
    | Ok src ->
      let blocks, value = around (Parser.file (shown file) src) in
      let opened (names, files, imports) (b : Ast.block) =
        let imports = static_imports ~imports ~bound:(fun _ -> false) b.items in
        let file (s : Ast.stmt) =
          match s with
          | Open (_, m, []) -> Some (m.pos, opened_file (Filename.dirname file) imports m)
          | _ -> None
        in
        (Ast.names_of_let b.items @ names, List.filter_map file b.items @ files, imports)
      in
      let names, files, _ = List.fold_left opened ([], [], []) blocks in
      (exports value, names, List.rev files)
  in
  let seen = Hashtbl.create 8 in
  let rec visit far found files =
    let bound (pos, file) =
      if Hashtbl.mem seen file then ([], [])
      else begin
        Hashtbl.replace seen file ();
        let _, names, files = read pos file in
        (names, files)
      end
    in
    let names, next = List.split (List.map bound files) in
    let add found x = if List.mem_assoc x found then found else (x, far) :: found in
    let found = List.fold_left add found (List.concat names) in
    match List.concat next with [] -> found | next -> visit (far + 1) found next
  in
  match read pos file with
  | None, _, _ ->
    Ast.fail_at pos "%s does not end in a map of names, as map(x => x); list the names, as in open(P, x, y)"
      (shown file)
  | Some names, _, _ ->
    let found = visit 0 [] [ (pos, file) ] in
    List.map (fun x -> (x, Option.value (List.assoc_opt x found) ~default:0)) names

(* open(m, x, y) is x = m(x) and y = m(y), and open(m) is that for all names of
   m. The latter come last, so that the first binding of a name is the one that
   is nearest to its value. This keeps files that open each other from going
   round in circles. Also gives the names that came from an open without a
   list. *)
let expand ~dir ~imports ~bound stmts =
  let imports = static_imports ~imports ~bound stmts in
  let take m (pos, x) = Ast.Bind (pos, x, { pos; node = From (m, x) }) in
  let written (s : Ast.stmt) =
    match s with
    | Open (_, m, names) -> List.map (take m) names
    | s -> [ s ]
  in
  let whole (s : Ast.stmt) =
    match s with
    | Open (pos, m, []) -> Some (pos, m, names_of m.pos (opened_file dir imports m))
    | _ -> None
  in
  let whole = List.filter_map whole stmts in
  let taken = List.concat_map (fun (pos, m, xs) -> List.map (fun (x, far) -> (far, take m (pos, x))) xs) whole in
  let taken = List.stable_sort (fun (a, _) (b, _) -> compare a b) taken in
  ( List.concat_map written stmts @ List.map snd taken,
    List.map (fun (pos, _, xs) -> (pos, List.map fst xs)) whole,
    imports )

(* ---- static pass ---- *)

(* Reject unbound names and load static imports before anything runs, so a
   mistake in a branch that is never taken is still reported. *)
let rec resolve ~dir ~imports ~opened ~bound ~import scope (e : Ast.t) =
  let within names =
    let imports = List.filter (fun (x, _) -> not (List.mem x names)) imports in
    resolve ~dir ~imports ~opened ~bound ~import (names @ scope)
  in
  let go = within [] in
  let is_known x = List.mem x scope || bound x || Hashtbl.mem builtins x in
  (* A position where a bare name may stand for itself. *)
  let key (e : Ast.t) = match e.node with Name _ -> () | _ -> go e in
  match e.node with
  | Wild -> Ast.fail_at e.pos "`_` is not a value; it only stands for anything as a key of a map or as a parameter"
  | Num _ | Chr _ | Str _ | Bool _ | Op _ -> ()
  | Name x ->
    if not (is_known x)
    then
      if List.mem x Parser.reserved then
        Ast.fail_at e.pos "`%s` is syntax and must be called" x
      else Ast.fail_at e.pos "`%s` is not bound" x
  | Call ({ node = Op "="; _ }, { node = Name x; pos } :: _) when not (is_known x || List.mem x Parser.reserved) ->
    Ast.fail_at pos "`%s` is not bound; `=` only compares, and a name gets its value in let(%s => ..., body)" x x
  | Infix (_, { node = Name x; _ }) when not (is_known x || List.mem x Parser.reserved) ->
    Ast.fail_at e.pos "`%s` is not bound; it stands where an operator would, so a comma may be missing before it" x
  | Paren e | Infix (_, e) | Defer e | Import_dyn e | From (e, _) -> go e
  | Tuple es | List es -> List.iter go es
  | Map { pairs; default } ->
    List.iter (fun (k, v) -> key k; go v) pairs;
    Option.iter go default
  | Fn (ps, body) -> within ps body
  | Get (f, k) -> go f; key k
  | Call (f, [ a ]) -> go f; key a
  | Call (f, args) -> go f; List.iter go args
  | Import path -> import e.pos path
  | Let b ->
    let own = Ast.names_of_let b.items in
    let imports = List.filter (fun (x, _) -> not (List.mem x own)) imports in
    let items, whole, imports = expand ~dir ~imports ~bound:(fun _ -> false) b.items in
    opened ~bound:(fun x -> List.mem x scope || bound x) b.items whole;
    b.items <- items;
    let go = resolve ~dir ~imports ~opened ~bound ~import (Ast.names_of_let items @ scope) in
    List.iter (resolve_stmt go) items;
    go b.body

and resolve_stmt go (s : Ast.stmt) =
  match s with
  | Expr e | Bind (_, _, e) | Unpack (_, _, e) -> go e
  | Claim (_, l, r) -> go l; go r
  | Open (_, m, _) -> go m

(* The files are loaded last. One that imports this file in turn can then use
   it. [each] gets the way to resolve one expression, and gives what loads the
   files. *)
let resolving ~dir ~imports ~opened ~bound ~import each =
  let files = ref [] in
  let later pos path = files := (pos, path) :: !files in
  each (resolve ~dir ~imports ~opened ~bound ~import:later []);
  fun () -> List.iter (fun (pos, path) -> import pos path) (List.rev !files)

(* The function bound to x takes more than two arguments if it is claimed to be
   associative or transitive. The mark
   is on the function, so it stays when the function is passed on. *)
let mark m x =
  match (Hashtbl.find m.binds x).state with
  | Done (Closure c) -> c.folds <- List.filter (fun (a : claim) -> a.operation = x) m.claims
  | _ -> ()

(* What these statements claim to be associative or transitive, and where. *)
let folds ~bound stmts =
  let claim (s : Ast.stmt) =
    match s with
    | Claim (_, l, r) -> List.map (fun f -> (l.pos, f)) (Structure.folds ~bound l r)
    | _ -> []
  in
  List.concat_map claim stmts

(* The names that these statements bind to an operation, and the claims that
   one of them is associative. This only reads the code, so it is known before
   anything runs. [known] is for names that are already in this scope, and
   [bound] also for those around it. *)
let read_claims ~known ~bound ~operations stmts =
  let own (operations, all) (s : Ast.stmt) =
    match s with
    | Unpack (_, xs, _) -> (operations, xs @ all)
    | Bind (_, x, e) when not (known x || List.mem x all) ->
      ((if Structure.is_operation e then x :: operations else operations), x :: all)
    | _ -> (operations, all)
  in
  let operations, all = List.fold_left own (operations, []) stmts in
  let bound x = bound x || List.mem x all in
  (operations, List.filter (fun (_, (f : Structure.fold)) -> List.mem f.operation operations) (folds ~bound stmts))

(* claim(Semigroup(T, op), body): in the body, op is the same function with the
   mark. [mark claims x] gives this for one name. *)
let marked ~bound ~claim ~mark stmts =
  let claims =
    List.filter_map
      (fun (at, (f : Structure.fold)) -> if bound f.operation then Some (f.operation, claim (at, f)) else None)
      (folds ~bound stmts)
  in
  let names = List.sort_uniq compare (List.map fst claims) in
  let own x = List.filter_map (fun (y, c) -> if x = y then Some c else None) claims in
  (List.map snd claims, List.map (fun x -> (x, mark (own x) x)) names)

let claim_of ctx env (at, { Structure.operation; relation; identity; _ }) =
  { at; operation; relation; neutral = Option.map (suspend_expr ctx env) identity }

(* Bind the names of statements in the module of env, without evaluating them,
   so bindings may refer to each other in any order. *)
let bind_names ctx env ~site stmts =
  let m = env.modul in
  let operations, claims =
    read_claims ~known:(Hashtbl.mem m.binds) ~bound:(is_bound env) ~operations:m.operations stmts
  in
  let claims = List.map (claim_of ctx env) claims in
  m.operations <- operations;
  m.claims <- claims @ m.claims;
  let add acc (s : Ast.stmt) =
    match s with
    | Open _ -> acc
    | Expr e -> { acc with exprs = e :: acc.exprs }
    | Claim (p, l, r) -> { acc with claims = (p, l, r, "") :: acc.claims }
    | Bind (p, x, r) when Hashtbl.mem m.binds x ->
      let l = { Ast.pos = p; node = Name x } in
      { acc with claims = (p, l, r, "`" ^ x ^ "` is bound twice: ") :: acc.claims }
    | Bind (_, x, r) ->
      let value = from_site ctx site @@ fun () ->
        let v = eval ctx env r in
        match v, List.filter (fun (a : claim) -> a.operation = x) m.claims with
        | Closure c, (_ :: _ as claims) -> c.folds <- claims; v
        | _ -> v
      in
      Hashtbl.replace m.binds x (suspend ~label:x value);
      m.names <- m.names @ [ x ];
      acc
    | Unpack (pos, xs, r) ->
      List.iter
        (fun x -> if Hashtbl.mem m.binds x then Ast.fail_at pos "`%s` is bound already, and a name in a tuple can be bound only once" x)
        xs;
      let name = Ast.pattern xs in
      let parts =
        suspend ~label:name
          (from_site ctx site (fun () ->
               let v = eval ctx env r in
               ctx.pos <- pos;
               Tuple (unpack ctx (fun () -> name) (List.length xs) v)))
      in
      let part i () = match force ctx parts with Tuple vs -> List.nth vs i | _ -> assert false in
      List.iteri
        (fun i x -> if x <> "_" then Hashtbl.replace m.binds x (suspend ~label:x (part i)))
        xs;
      m.names <- m.names @ List.filter (( <> ) "_") xs;
      { acc with parts = parts :: acc.parts }
  in
  let checks = List.fold_left add { claims = []; exprs = []; parts = [] } stmts in
  List.iter (fun (a : claim) -> mark m a.operation) claims;
  { claims = List.rev checks.claims; exprs = List.rev checks.exprs; parts = List.rev checks.parts }

let load_import ctx m pos path =
  ctx.pos <- pos;
  ignore (!static_import ctx m path)

(* Declare the entries of a session. *)
let declare ctx m stmts =
  let stmts, _, imports = expand ~dir:m.dir ~imports:m.imports ~bound:(Hashtbl.mem m.binds) stmts in
  m.imports <- imports;
  let checks = bind_names ctx (env_of m) ~site:Ast.no_pos stmts in
  resolving ~dir:m.dir ~imports ~opened:(fun ~bound:_ _ _ -> ()) ~bound:(Hashtbl.mem m.binds)
    ~import:(load_import ctx m)
    (fun resolve -> List.iter (resolve_stmt resolve) stmts) ();
  checks

(* The lines proof(T, law) of a session, which are claims too. *)
let proofs ~bound exprs =
  let is_proof (e : Ast.t) =
    match (Subtype.strip e).node with
    | Call ({ node = Name "proof"; _ }, _) -> not (bound "proof")
    | _ -> false
  in
  List.filter is_proof exprs

(* The values that claims are written about: numbers, characters, text, Booleans,
   and tuples and lists of them, also under a name. [value] has the value of a
   name. Nothing is evaluated here but arithmetic on two numbers. *)
let values_in ~value claims =
  let found = ref [] in
  let note v = found := v :: !found; Some v in
  let rec go scope (e : Ast.t) =
    let go_all es = List.map (go scope) es in
    let ignore_all es = ignore (go_all es); None in
    let whole make es =
      let vs = go_all es in
      if List.for_all Option.is_some vs then note (make (List.map Option.get vs)) else None
    in
    match e.node with
    | Num q -> note (Value.Num q)
    | Chr c -> note (Char c)
    | Str s -> note (Value.of_string s)
    | Bool b -> note (Bool b)
    | Name x -> if List.mem x scope then None else Option.bind (value x) note
    | Paren e | Infix (_, e) -> go scope e
    | Tuple es -> whole (fun vs -> Value.Tuple vs) es
    | List es -> whole Value.of_list es
    | Call ({ node = Call (x, [ { node = Name o | Op o; _ } ]); _ }, [ y ]) -> (
      match o, go scope x, go scope y with
      | "+", Some (Num a), Some (Num b) -> note (Num (Q.add a b))
      | "-", Some (Num a), Some (Num b) -> note (Num (Q.sub a b))
      | "*", Some (Num a), Some (Num b) -> note (Num (Q.mul a b))
      | "/", Some (Num a), Some (Num b) when Q.sign b <> 0 -> note (Num (Q.div a b))
      | _ -> None)
    | Call ({ node = Op (("+" | "*") as o); _ }, es) -> (
      let number = function Some (Value.Num q) -> q | _ -> raise Exit in
      match List.map number (go_all es) with
      | x :: qs -> note (Num (List.fold_left (if o = "+" then Q.add else Q.mul) x qs))
      | [] | (exception Exit) -> None)
    | Call (f, es) -> ignore_all (f :: es)
    | Get (f, k) -> ignore_all (f :: key k)
    | Map { pairs; default } ->
      ignore_all (List.concat_map (fun (k, v) -> key k @ [ v ]) pairs @ Option.to_list default)
    | Fn (ps, body) -> ignore (go (ps @ scope) body); None
    | Let { items; body } ->
      let scope = Ast.names_of_let items @ scope in
      let item (s : Ast.stmt) =
        match s with
        | Bind (_, _, e) | Unpack (_, _, e) | Open (_, e, _) | Expr e -> [ e ]
        | Claim (_, l, r) -> [ l; r ]
      in
      List.iter (fun e -> ignore (go scope e)) (List.concat_map item items @ [ body ]);
      None
    | Wild | Op _ | Defer _ | Import _ | Import_dyn _ | From _ -> None
  (* A bare name is the key itself. *)
  and key (k : Ast.t) = match k.node with Name _ -> [] | _ -> [ k ] in
  List.iter (fun e -> ignore (go [] e)) claims;
  Subtype.distinct (List.rev !found)

(* What these statements claim, with the lines proof(T, law). *)
let claimed ~bound claims exprs =
  List.concat_map (fun (_, l, r, _) -> [ l; r ]) claims @ proofs ~bound exprs

(* A value that is known to its last part, without evaluating anything. *)
let rec plain (v : Value.t) =
  match v with
  | Num _ | Char _ | Bool _ | Nil -> true
  | Tuple vs -> List.for_all plain vs
  | Cons { head; rest = (Nil | Cons _) as rest } -> plain head && plain rest
  | _ -> false

(* Check a claim of this scope, with what the others are about at hand. *)
let beside env (checks : checks) f =
  let value x =
    match lookup env x with Some { state = Done v; _ } when plain v -> Some v | _ -> None
  in
  let bound x = Hashtbl.mem env.modul.binds x in
  let values = lazy (values_in ~value (claimed ~bound checks.claims checks.exprs)) in
  Subtype.mentioning { Subtype.none with values } f

(* The value of an expression that is a line of a session. *)
let line ctx m checks e =
  let run () = eval ctx (env_of m) e in
  if proofs ~bound:(Hashtbl.mem m.binds) [ e ] = [] then run () else beside (env_of m) checks run

(* Force every binding, which visits them in dependency order, then verify
   every claim. *)
let evaluate ctx env checks =
  let m = env.modul in
  List.iter (fun t -> ignore (force ctx t)) checks.parts;
  List.iter (fun n -> ignore (force ctx (Hashtbl.find m.binds n))) m.names;
  beside env checks @@ fun () ->
  List.iter
    (fun (pos, l, r, what) ->
      match Structure.claimed ~bound:(is_bound env) l r with
      | Some (name, args) -> (
        (* Neither proven nor broken: the checker has given a warning. *)
        let arity = Structure.arity name in
        let arg = pack (List.map (eval ctx env) args) in
        ctx.pos <- l.pos;
        let args = unpack ctx (fun () -> "`" ^ name ^ "`") arity arg in
        match Builtins.structure ctx name (List.map (strict ctx) args) with
        | `Broken why -> Ast.fail_at l.pos "the claim %s is false: %s" name why
        | `Proven | `Open _ -> ())
      | None -> (
        let l = strict ctx (eval ctx env l) in
        let r = strict ctx (eval ctx env r) in
        ctx.pos <- pos;
        let same =
          try equal ctx l r
          with Ast.Error (p, msg) when what <> "" -> Ast.fail_at p "%s%s" what msg
        in
        if not same then
          Ast.fail_at pos "%sunification of %s and %s fails" what
            (show_value ctx l) (show_value ctx r)))
    checks.claims

(* The names of a let, before any of them is evaluated. *)
let open_let ctx outer (b : Ast.block) =
  let names = Ast.names_of_let b.items in
  let m = new_module ~inside:(b, outer) outer.modul.dir in
  let mark claims x () =
    match eval ctx outer { Ast.pos = ctx.pos; node = Name x } with
    | Closure c ->
      let old = List.filter (fun (a : claim) -> not (List.exists (fun (b : claim) -> a.at = b.at) claims)) c.folds in
      Closure { c with folds = claims @ old }
    | v -> v
  in
  let _, ops = marked ~bound:(is_bound outer) ~claim:(claim_of ctx outer) ~mark b.items in
  let env = { modul = m; vars = List.filter (fun (x, _) -> not (List.mem x names || List.mem_assoc x ops)) outer.vars } in
  let checks = bind_names ctx env ~site:ctx.site b.items in
  List.iter
    (fun (x, op) ->
      Hashtbl.replace m.binds x (suspend ~label:x op);
      m.names <- m.names @ [ x ])
    ops;
  (env, checks)

let () =
  enter_let := fun ctx outer b ->
    let env, checks = open_let ctx outer b in
    evaluate ctx env checks;
    env

(* ---- loading ---- *)

(* A map that ends a file is there before the file has been evaluated, because
   its values are not needed yet. This is what makes circular imports work. *)
let is_early (e : Ast.t) = exports e <> None

let circular path =
  Printf.sprintf "circular import: the value of %s is needed before it is there; let the file end in map(x => x)"
    (shown path)

let load ctx path =
  let id = normalize path in
  match Hashtbl.find_opt ctx.modules id with
  | Some (Some v) -> v
  | Some None ->
    fail ctx "%s" (circular path)
  | None -> (
    match read_file id with
    | Error msg -> fail ctx "cannot load module: %s" msg
    | Ok src -> (
      let m = new_module (Filename.dirname id) in
      Hashtbl.replace ctx.modules id None;
      let run () =
        let e = Parser.file (shown path) src in
        let load_files =
          resolving ~dir:m.dir ~imports:[] ~opened:(fun ~bound:_ _ _ -> ()) ~bound:(fun _ -> false)
            ~import:(load_import ctx m) (fun resolve -> resolve e)
        in
        let blocks, value = around e in
        let enter (env, todo) b =
          let env, checks = open_let ctx env b in
          (env, (env, checks) :: todo)
        in
        let env, todo = List.fold_left enter (env_of m, []) blocks in
        let finish () =
          let v = eval ctx env value in
          Hashtbl.replace ctx.modules id (Some v);
          v
        in
        if is_early value then ignore (finish ());
        load_files ();
        List.iter (fun (env, checks) -> evaluate ctx env checks) (List.rev todo);
        match Hashtbl.find ctx.modules id with Some v -> v | None -> finish ()
      in
      match from_site ctx Ast.no_pos run () with
      | v -> v
      | exception e -> Hashtbl.remove ctx.modules id; raise e))

let overflow = "recursion is too deep: out of stack"

let () =
  static_import := (fun ctx m name -> load ctx (module_path m.dir name));
  (* import(expr) is an effect that yields the module or err. Like any effect
     it is not cached: the file is read again each time it runs. *)
  dynamic_import := fun ctx m name ->
    let path = module_path m.dir (Builtins.string ctx "import" name) in
    Effects.io (fun () ->
        let depth = ctx.depth and waiting = ctx.waiting and stack = ctx.stack in
        let modules = ctx.modules and site = ctx.site in
        ctx.modules <- Hashtbl.create 8;
        Fun.protect ~finally:(fun () -> ctx.modules <- modules) @@ fun () ->
        match load ctx path with
        | v -> ok v
        | exception Ast.Error (pos, msg) ->
          ctx.depth <- depth;
          ctx.waiting <- waiting;
          ctx.stack <- stack;
          ctx.site <- site;
          err (Ast.error_message pos msg))

(* ---- entry points ---- *)

let create rt =
  Builtins.register ();
  { rt; modules = Hashtbl.create 8; pos = Ast.no_pos; own = ""; site = Ast.no_pos; depth = 0; waiting = 0;
    stack = [] }

let guard ctx f =
  let failed pos msg =
    let pos, inside = Ast.blame ~own:ctx.own ~site:ctx.site pos in
    ctx.depth <- 0;
    ctx.waiting <- 0;
    ctx.stack <- [];
    Error (Ast.blame_message pos inside msg)
  in
  ctx.site <- Ast.no_pos;
  match f () with
  | v -> Ok v
  | exception Ast.Error (pos, msg) -> failed pos msg
  | exception Stack_overflow -> failed ctx.pos overflow

let not_a_program = "this file is a function, but not of a list of texts, so it cannot run as a program; import it"

(* Whether v can be called with the arguments of the program, one list of texts. *)
let rec takes ctx v args =
  match v with
  | Closure c -> List.length c.params = 1
  | Builtin { made = Restricted { domain; _ }; _ } ->
    takes ctx domain args && strict ctx (apply ctx domain args) <> Bool false
  | Builtin b -> b.arity = 1
  | _ -> true

(* The value of a file says what it does as a program. An effect is run, a
   function gets the arguments of the program, and anything else is printed. *)
let run_file ?(args = []) ctx ~print path =
  ctx.own <- shown path;
  guard ctx (fun () ->
      ctx.pos <- Ast.no_pos;
      let v = load ctx path in
      ctx.pos <- Ast.no_pos;
      let given = of_list (List.map of_string args) in
      let v =
        match v with
        | v when is_function v ->
          let fits = takes ctx v given in
          ctx.pos <- Ast.no_pos;
          if fits then apply ctx v given else fail ctx "%s" not_a_program
        | v -> v
      in
      let v = Effects.pure ctx v in
      let effect =
        match v, Effects.tag v with
        | (Io _ | Seq _), _ | _, Some ("ok" | "err" | "deferred") -> true
        | _ -> false
      in
      if not effect then print (show_value ctx v)
      else begin
        let v = Effects.run ctx v in
        match Effects.tag v with
        | Some "err" ->
          let msg = Effects.payload ctx v "err" in
          ctx.pos <- Ast.no_pos;
          fail ctx "err: %s" (match text ctx msg with Some s -> s | None -> show_value ctx msg)
        | _ -> ()
      end)

(* The name of what is typed, in positions. *)
let repl = "<repl>"

(* An interactive scope that grows one input at a time. *)
type session = { ctx : ctx; m : modul }

let session ctx =
  { ctx; m = new_module (Sys.getcwd ()) }

(* Returns the printed form of each bare expression; effects are run. On
   failure the new bindings are dropped so they can be corrected. *)
let eval_source { ctx; m } src =
  ctx.own <- repl;
  let before = m.names and operations = m.operations and claims = m.claims in
  let imports = m.imports in
  let r =
    guard ctx (fun () ->
        let checks = declare ctx m (Parser.session repl src) in
        evaluate ctx (env_of m) checks;
        List.map
          (fun e ->
            match line ctx m checks e with
            | (Io _ | Seq _) as v -> show_value ctx (Effects.run ctx v)
            | v -> show_value ctx v)
          checks.exprs)
  in
  if Result.is_error r then begin
    List.iter
      (fun n -> if not (List.mem n before) then Hashtbl.remove m.binds n)
      m.names;
    m.names <- before;
    m.operations <- operations;
    m.claims <- claims;
    m.imports <- imports;
    List.iter (mark m) operations
  end;
  r

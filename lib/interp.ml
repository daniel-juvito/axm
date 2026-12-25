(* Modules, static checks and the entry points. *)
open Value
open Eval

type checks = { claims : (Ast.pos * Ast.t * Ast.t * string) list; exprs : Ast.t list }

let module_value m =
  Map (make_map (List.map (fun n -> (Sym n, Hashtbl.find m.binds n)) m.names))

let env_of modul = { modul; vars = [] }

(* ---- static pass ---- *)

(* Reject unbound names and load static imports before anything runs, so a
   mistake in a branch that is never taken is still reported. *)
let rec resolve ~bound ~import scope (e : Ast.t) =
  let go = resolve ~bound ~import scope in
  (* A position where a bare name may stand for itself. *)
  let key (e : Ast.t) = match e.node with Name _ -> () | _ -> go e in
  match e.node with
  | Num _ | Chr _ | Str _ | Bool _ | Wild | Op _ -> ()
  | Name x ->
    if not (List.mem x scope || bound x || Hashtbl.mem builtins x)
    then
      if List.mem x Parser.reserved then
        Ast.fail_at e.pos "`%s` is syntax and must be called" x
      else Ast.fail_at e.pos "`%s` is not bound" x
  | Paren e | Defer e | Import_dyn e -> go e
  | Tuple es | List es -> List.iter go es
  | Map { pairs; default } ->
    List.iter (fun (k, v) -> key k; go v) pairs;
    Option.iter go default
  | Fn (ps, body) -> resolve ~bound ~import (ps @ scope) body
  | Get (f, k) -> go f; key k
  | Call (f, [ a ]) -> go f; key a
  | Call (f, args) -> go f; List.iter go args
  | Import path -> import e.pos path

let resolve_stmts ~bound ~import stmts =
  let go = resolve ~bound ~import [] in
  List.iter
    (fun (s : Ast.stmt) ->
      match s with
      | Expr e | Bind (_, _, e) -> go e
      | Claim (_, l, r) -> go l; go r)
    stmts

(* The function bound to x folds if it is claimed to be associative. The mark
   is on the function, so it stays when the function is passed on. *)
let mark m x =
  match (Hashtbl.find m.binds x).state with
  | Done (Closure c) -> c.folds <- List.filter (fun (a : claim) -> a.operation = x) m.claims
  | _ -> ()

(* The names that these statements bind to an operation, and the claims that
   one of them is associative. This only reads the code, so it is known before
   anything runs. *)
let read_claims ~bound ~operations stmts =
  let own (operations, all) (s : Ast.stmt) =
    match s with
    | Bind (_, x, e) when not (bound x || List.mem x all) ->
      ((if Structure.is_operation e then x :: operations else operations), x :: all)
    | _ -> (operations, all)
  in
  let operations, all = List.fold_left own (operations, []) stmts in
  let bound x = bound x || List.mem x all in
  let claim (s : Ast.stmt) =
    match s with
    | Claim (_, l, r) ->
      List.filter_map
        (fun (f : Structure.fold) ->
          if List.mem f.operation operations then Some (l.pos, f) else None)
        (Structure.folds ~bound l r)
    | _ -> []
  in
  (operations, List.concat_map claim stmts)

(* Declare statements without evaluating them, so bindings may refer to each
   other in any order, across files too. *)
let declare ctx m stmts =
  let operations, claims =
    read_claims ~bound:(Hashtbl.mem m.binds) ~operations:m.operations stmts
  in
  let claims =
    List.map
      (fun (_, { Structure.operation; identity; _ }) ->
        { operation; neutral = Option.map (suspend_expr ctx (env_of m)) identity })
      claims
  in
  m.operations <- operations;
  m.claims <- claims @ m.claims;
  let add acc (s : Ast.stmt) =
    match s with
    | Expr e -> { acc with exprs = e :: acc.exprs }
    | Claim (p, l, r) -> { acc with claims = (p, l, r, "") :: acc.claims }
    | Bind (p, x, r) when Hashtbl.mem m.binds x ->
      let l = { Ast.pos = p; node = Name x } in
      { acc with claims = (p, l, r, "`" ^ x ^ "` is bound twice: ") :: acc.claims }
    | Bind (_, x, r) ->
      let value () =
        let v = eval ctx (env_of m) r in
        match v, List.filter (fun (a : claim) -> a.operation = x) m.claims with
        | Closure c, (_ :: _ as claims) -> c.folds <- claims; v
        | _ -> v
      in
      Hashtbl.replace m.binds x (suspend ~label:x value);
      m.names <- m.names @ [ x ];
      acc
  in
  let checks = List.fold_left add { claims = []; exprs = [] } stmts in
  List.iter (fun (a : claim) -> mark m a.operation) claims;
  resolve_stmts stmts ~bound:(Hashtbl.mem m.binds)
    ~import:(fun pos path ->
      ctx.pos <- pos;
      ignore (!static_import ctx m path));
  { claims = List.rev checks.claims; exprs = List.rev checks.exprs }

(* Force every binding, which visits them in dependency order, then verify
   every claim. *)
let evaluate ctx m checks =
  List.iter (fun n -> ignore (force ctx (Hashtbl.find m.binds n))) m.names;
  let env = env_of m in
  List.iter
    (fun (pos, l, r, what) ->
      match Structure.claimed ~bound:(Hashtbl.mem m.binds) l r with
      | Some (name, args) -> (
        (* Neither proven nor broken: the checker has given a warning. *)
        let arity = Structure.arity name in
        let arg = pack (eval_all ctx env args) in
        ctx.pos <- l.pos;
        let args = unpack ctx (fun () -> "`" ^ name ^ "`") arity arg in
        match Builtins.structure ctx name (List.map (strict ctx) args) with
        | `Broken why -> Ast.fail_at l.pos "the claim %s is false: %s" name why
        | `Proven | `Open _ -> ())
      | None -> (
        let l = strict ctx (eval ctx env l) in
        let r = strict ctx (eval ctx env r) in
        ctx.pos <- pos;
        match l, r with
        | Wild, _ | _, Wild -> ()
        | _ ->
          if not (equal ctx l r) then
            Ast.fail_at pos "%sunification of %s and %s fails" what
              (show_value ctx l) (show_value ctx r)))
    checks.claims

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

let read_file path =
  match
    let ic = open_in_bin path in
    Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
        really_input_string ic (in_channel_length ic))
  with
  | s -> Ok s
  | exception Sys_error msg -> Error msg
  | exception End_of_file -> Error (path ^ ": unexpected end of file")

(* A module that is already being loaded is returned as is, which is what
   makes circular imports work. *)
let load_with ctx path k =
  let id = normalize path in
  match Hashtbl.find_opt ctx.modules id with
  | Some m -> m
  | None -> (
    match read_file id with
    | Error msg -> fail ctx "cannot load module: %s" msg
    | Ok src -> (
      let m = new_module (Filename.dirname id) in
      Hashtbl.replace ctx.modules id m;
      match
        let checks = declare ctx m (Parser.program path src) in
        evaluate ctx m checks;
        k m checks
      with
      | () -> m
      | exception e -> Hashtbl.remove ctx.modules id; raise e))

let load ctx path = load_with ctx path (fun _ _ -> ())

let overflow = "recursion is too deep: out of stack"

let () =
  static_import := (fun ctx m name -> module_value (load ctx (module_path m.dir name)));
  (* import(expr) is an effect that yields the module or err. Like any effect
     it is not cached: the file is read again each time it runs. *)
  dynamic_import := fun ctx m name ->
    let path = module_path m.dir (Builtins.string ctx "import" name) in
    Effects.io (fun () ->
        let depth = ctx.depth and stack = ctx.stack and modules = ctx.modules in
        ctx.modules <- Hashtbl.create 8;
        Fun.protect ~finally:(fun () -> ctx.modules <- modules) @@ fun () ->
        match load ctx path with
        | m -> ok (module_value m)
        | exception Ast.Error (pos, msg) ->
          ctx.depth <- depth;
          ctx.stack <- stack;
          err (Ast.error_message pos msg))

(* ---- entry points ---- *)

let create rt =
  Builtins.register ();
  { rt; modules = Hashtbl.create 8; pos = Ast.no_pos; depth = 0; stack = [] }

let guard ctx f =
  let reset msg = ctx.depth <- 0; ctx.stack <- []; Error msg in
  match f () with
  | v -> Ok v
  | exception Ast.Error (pos, msg) -> reset (Ast.error_message pos msg)
  | exception Stack_overflow -> reset (Ast.error_message ctx.pos overflow)

(* Evaluate a file, print its bare expressions, then run `main` if bound. *)
let run_file ctx ~print path =
  guard ctx (fun () ->
      ctx.pos <- Ast.no_pos;
      let run m checks =
        List.iter
          (fun e -> print (show_value ctx (eval ctx (env_of m) e)))
          checks.exprs;
        match Hashtbl.find_opt m.binds "main" with
        | None -> ()
        | Some t -> (
          let v = force ctx t in
          ctx.pos <- Ast.no_pos;
          if Effects.tag v = None then
            fail ctx "`main` must be an effect, got %s" (describe v);
          let v = Effects.run ctx v in
          match Effects.tag v with
          | Some "err" ->
            let msg = Effects.payload ctx v "err" in
            ctx.pos <- Ast.no_pos;
            fail ctx "main: %s"
              (match text ctx msg with Some s -> s | None -> show_value ctx msg)
          | _ -> ())
      in
      ignore (load_with ctx path run))

(* An interactive scope that grows one input at a time. *)
type session = { ctx : ctx; m : modul }

let session ctx =
  { ctx; m = new_module (Sys.getcwd ()) }

(* Returns the printed form of each bare expression; effects are run. On
   failure the new bindings are dropped so they can be corrected. *)
let eval_source { ctx; m } src =
  let before = m.names and operations = m.operations and claims = m.claims in
  let r =
    guard ctx (fun () ->
        let checks = declare ctx m (Parser.program "<repl>" src) in
        evaluate ctx m checks;
        List.map
          (fun e ->
            match eval ctx (env_of m) e with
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
    List.iter (mark m) operations
  end;
  r

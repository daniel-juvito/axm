(* Suspended computations, and effects: descriptions built from the tags ok,
   err and deferred. *)
open Value

let fail ctx fmt = Ast.fail_at ctx.pos fmt

(* Filled in by Eval, which depends on this module. *)
let apply_hook : (ctx -> t -> t -> t) ref = ref (fun _ _ _ -> assert false)

let eval_hook : (ctx -> env -> Ast.t -> t) ref = ref (fun _ _ _ -> assert false)

(* ---- suspended computations ---- *)

let cycle_message ctx t =
  (* The stack holds the innermost thunk first. *)
  let rec upto acc = function
    | [] -> acc
    | s :: rest ->
      let acc = if s.label = "" then acc else s.label :: acc in
      if s == t then acc else upto acc rest
  in
  let base = "circular dependency without a base case" in
  match upto [] ctx.stack with
  | [] -> base
  | first :: _ as names -> base ^ ": " ^ String.concat " -> " (names @ [ first ])

let rec force ctx t =
  match t.state with
  | Code { site; env; code } ->
    t.state <- Pending (fun () -> from_site ctx site (fun () -> !eval_hook ctx env code) ());
    force ctx t
  | Done v -> v
  | Failed (e, site) -> ctx.site <- site; raise e
  | Running -> fail ctx "%s" (cycle_message ctx t)
  | Pending f -> (
    t.state <- Running;
    let saved = ctx.stack in
    ctx.stack <- t :: saved;
    match f () with
    | v ->
      ctx.stack <- saved;
      t.state <- Done v;
      v
    | exception e ->
      ctx.stack <- saved;
      t.state <-
        (match e with
         | Ast.Error (_, text) when !asking && is_undecided text -> Pending f
         | _ -> Failed (e, ctx.site));
      raise e)

(* ---- tags ---- *)

let tag = function
  | Deferred _ | Io _ | Seq _ -> Some "deferred"
  | Map ({ entries = [ (Sym (("ok" | "err" | "deferred") as t), _) ]; _ }) -> Some t
  | _ -> None

let payload ctx v name =
  match v with
  | Map m -> force ctx (Option.get (symbol m name))
  | _ -> assert false

let not_effect ctx v = fail ctx "expected ok, err or deferred, got %s" (describe v)

(* Is this ok(())? *)
let is_unit ctx v =
  let rec unit = function
    | Tuple [] -> true
    | Deferred t -> unit (force ctx t)
    | _ -> false
  in
  tag v = Some "ok" && unit (payload ctx v "ok")

(* Force a deferred value. Its result is kept only if it is a value. A result
   that is itself deferred is a description of work still to do; keeping it
   would link every step of an effect loop to the next, so that whoever holds
   the first step holds them all. *)
let resume ctx t =
  match t.state with
  | Pending f ->
    let v = force ctx t in
    if tag v = Some "deferred" then t.state <- Pending f;
    v
  | _ -> force ctx t

(* ---- the effect machine ---- *)

(* What is left to do once the current effect has finished. *)
type frame =
  | After of t  (* sequence: go on with this effect *)
  | Keep of t  (* an ok value to fall back on if the rest gives ok(()) *)
  | Then of (t -> t)  (* async: pass the value on *)

(* defer(fn((), e)) stands for a computation without arguments. *)
let enter ctx = function
  | Closure { params = []; _ } as f -> !apply_hook ctx f unit
  | v -> v

(* The literal form map((deferred, f)), as the spec writes it. *)
let open_literal ctx v =
  match payload ctx v "deferred" with
  | Map m as body -> (
    match symbol m "compute", symbol m "continue" with
    | Some f, Some k ->
      let k = force ctx k in
      Io (Bind (force ctx f, placed ctx (fun x -> !apply_hook ctx k x)))
    | _ -> body)
  | body -> enter ctx body

(* Execute an effect. This is a loop with its own list of frames, so effects
   of any length run in constant stack space. Without [io] it stops at the
   first I/O and returns what is left as a description. *)
let rec go ctx ~io v frames =
  match v with
  | Deferred t ->
    let v = resume ctx t in
    go ctx ~io (if io || frames != [] then enter ctx v else v) frames
  | Seq (a, b) -> go ctx ~io a (After b :: frames)
  | Io _ when not io -> remaining v frames
  | Io (Perform f) -> go ctx ~io (f ()) frames
  | Io (Bind (f, k)) -> go ctx ~io f (Then k :: frames)
  | Map _ when (io || frames != []) && tag v = Some "deferred" ->
    go ctx ~io (open_literal ctx v) frames
  | _ -> finish ctx ~io v frames

and finish ctx ~io v frames =
  match frames, tag v with
  | [], _ -> v
  | _ :: rest, Some "err" -> finish ctx ~io v rest
  | After e :: rest, Some _ ->
    go ctx ~io e (if is_unit ctx v then rest else keep v rest)
  | Keep w :: rest, Some _ -> finish ctx ~io (if is_unit ctx v then w else v) rest
  | Then k :: rest, Some _ -> go ctx ~io (k (payload ctx v "ok")) rest
  | Then k :: rest, None -> go ctx ~io (k v) rest (* a plain deferred value *)
  | (After _ | Keep _) :: _, None -> not_effect ctx v

(* Of two values to fall back on, the later one wins. That is associativity,
   and it is what keeps the list of frames from growing in a loop. *)
and keep v = function Keep _ :: rest -> Keep v :: rest | rest -> Keep v :: rest

and remaining v = function
  | [] -> v
  | After e :: rest -> remaining (Seq (v, e)) rest
  | Keep w :: rest -> remaining (Seq (w, v)) rest
  | Then k :: rest -> remaining (Io (Bind (v, k))) rest

(* Evaluate pure deferred values; effects are left alone. *)
let pure ctx v =
  match v with Deferred _ | Seq _ -> go ctx ~io:false v [] | _ -> v

(* The same where a value is required. Effects are never run implicitly. *)
let strict ctx v =
  match pure ctx v with
  | Io _ | Seq _ ->
    fail ctx
      "an I/O effect is only a description; pass its result on with `async` \
       or sequence it with `effect`"
  | v -> v

(* force(v): one layer of suspension. *)
let force_effect ctx v =
  match v with
  | Io _ -> strict ctx v (* reports the misuse *)
  | Deferred t -> enter ctx (resume ctx t)
  | Seq _ -> pure ctx v
  | Map _ when tag v = Some "deferred" -> open_literal ctx v
  | v -> v

(* effect(e1, e2) as defined in the spec: the first err wins, otherwise the
   last ok value other than (). With a deferred part the result is a deferred
   effect; building it runs nothing, which keeps this associative. *)
let sequence ctx e1 e2 =
  match tag e1, tag e2 with
  | None, _ -> not_effect ctx e1
  | _, None -> not_effect ctx e2
  | Some "err", _ -> e1
  | Some "ok", _ when is_unit ctx e1 -> e2
  | Some "ok", Some "ok" when is_unit ctx e2 -> e1
  | Some "ok", Some ("ok" | "err") -> e2
  | _ -> Seq (e1, e2)

(* Execute an effect down to ok or err. *)
let run ctx v =
  if tag v = None then not_effect ctx v;
  let r = go ctx ~io:true v [] in
  if tag r = None then not_effect ctx r;
  r

let io perform = Io (Perform perform)

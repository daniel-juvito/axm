(* From the tree of the parser to the core terms of Eval. Not trusted: the
   kernel checks the core terms, not the text. CORE.md has the table of what
   each form is in the core. *)
open Syntax
module E = Eval

type ctx = { dir : string; proofs : string list; locs : bool }

let loc ctx at t = if ctx.locs then E.Loc (at, t) else t

let lit v = E.Lit v
let text s = (* "ab" is ['a', 'b'], a list of characters *)
  let cs = match Lexer.decode s with Some cs -> cs | None -> [] in
  List.fold_right (fun c rest -> E.Tup [ lit (E.Chr c); E.Delay rest ]) cs (E.Tup [])

let list ts = List.fold_right (fun t rest -> E.Tup [ t; E.Delay rest ]) ts (E.Tup [])

let pattern e =
  let names = ref [] in
  let rec go top e =
    match e.node with
    | Paren e -> go top e
    | Name x when List.mem x reserved -> fail_at e.pos "`%s` is reserved" x
    | Name x ->
      if List.mem x !names then fail_at e.pos "`%s` appears twice in one pattern" x;
      names := x :: !names;
      E.PVar x
    | Wild -> E.PWild
    | Defer { node = Name x; _ } when not top -> ignore (go false { e with node = Name x }); E.PDefer x
    | Tuple es -> E.PTuple (List.map (go false) es)
    | _ -> fail_at e.pos "a pattern is a name, _, defer(x) in a tuple, (), or a tuple of them"
  in
  go true e

let rec term ctx e =
  let t = term ctx in
  let at = where e.pos in
  match e.node with
  | Num q -> lit (E.Num q)
  | Chr c -> lit (E.Chr c)
  | Bool b -> lit (E.Bool b)
  | Str s -> text s
  | Wild -> fail_at e.pos "`_` is a pattern, not a value"
  | Name x -> E.Var x
  | Paren e -> t e
  | Pair (a, b) -> E.Tup [ t a; t b ]
  | Tuple es -> E.Tup (List.map t es)
  | List es -> list (List.map t es)
  | Set es -> E.MapLit (List.map (fun k -> (t k, lit (E.Bool true))) es, None, true)
  | Map (pairs, d) ->
    let all_true = pairs <> [] && d = None && List.for_all (fun (_, v) -> v.node = Bool true) pairs in
    E.MapLit (List.map (fun (k, v) -> (t k, t v)) pairs, Option.map t d, all_true)
  | Call ({ node = Name (("and" | "or") as op); _ }, (_ :: _ :: _ :: _ as args))
  | Infix ((("and" | "or") as op), (_ :: _ :: _ :: _ as args)) ->
    (* and(a, b, c) is and(a, and(b, c)), so that it still stops early *)
    let rec nest = function
      | [ a; b ] -> loc ctx (at) (E.App (E.Var op, E.Tup [ t a; t b ]))
      | a :: rest -> loc ctx (at) (E.App (E.Var op, E.Tup [ t a; nest rest ]))
      | [] -> assert false
    in
    nest args
  | Call (f, args) -> loc ctx (at) (E.App (t f, arg ctx args))
  | Infix (op, args) -> loc ctx (at) (E.App (E.Var op, arg ctx args))
  | Fn (p, body) -> E.Lam (pattern p, t body)
  | Let (entries, body) ->
    let entry e =
      match (Parser.bare e).node with
      | Pair (p, v) | Tuple [ p; v ] -> (p, v)
      | Open _ -> fail_at e.pos "`open` is an effect; names from a file come with import(\"m\": M(f, g), ...)"
      | _ -> fail_at e.pos "`let` takes names with their values, as in let(x: 1, y: 2, x + y)"
    in
    let entries = List.map entry entries in
    let proofs = List.filter_map (fun (p, v) -> match p.node, v.node with Name x, Proof _ -> Some x | _ -> None) entries in
    let ctx = { ctx with proofs = proofs @ ctx.proofs } in
    let seen = ref [] in
    let bind (p, v) =
      let pat = pattern p in
      List.iter (fun x -> if List.mem x !seen then fail_at p.pos "`%s` is bound twice in one let" x; seen := x :: !seen) (E.bind_names pat);
      let name = match p.node with Name x -> x | _ -> "" in
      (pat, match v.node with Proof (g, c, s, m, a) -> proof ctx name v.pos g c s m a | _ -> term ctx v)
    in
    let bs = List.map bind entries in
    E.Let (bs, term ctx body)
  | Claim (cs, body) -> List.fold_right (fun c b -> E.Claim (loc ctx (where c.pos) (t c), b)) cs (t body)
  | Proof (g, c, s, m, a) -> proof ctx "" e.pos g c s m a
  | If (c, a, b) -> loc ctx at (E.If (t c, t a, t b))
  | Get (m, k) -> loc ctx (at) (E.App (t m, t k))
  | Defer e -> E.Delay (t e)
  | Open e -> E.MapLit ([ (text "open", t e) ], None, false)
  | Export names ->
    let m = E.MapLit (List.map (fun (x, _) -> (text x, E.Var x)) names, None, false) in
    E.Tup [ m; list (List.map (fun x -> E.Var x) (List.rev ctx.proofs)) ]
  | Import (files, body) ->
    let seen = ref [] in
    let once pos x = if List.mem x !seen then fail_at pos "`%s` is bound twice in one import" x; seen := x :: !seen in
    let bs =
      List.concat_map
        (fun (path, m, xs, pos) ->
          once pos m;
          let path = if Filename.check_suffix path ".axm" then path else path ^ ".axm" in
          let path = if Filename.is_relative path then Filename.concat ctx.dir path else path in
          (E.PVar m, E.Import path)
          :: List.map
               (fun x ->
                 once pos x;
                 (E.PVar x, loc ctx (where pos) (E.App (E.App (E.Var "%at", E.Tup [ E.Var m; lit (E.Num Q.zero) ]), text x))))
               xs)
        files
    in
    E.Let (bs, t body)

and arg ctx = function [] -> E.Tup [] | [ a ] -> term ctx a | args -> E.Tup (List.map (term ctx) args)

(* proof((x: T, p), claim, steps): the variables, their types and conditions. *)
and proof ctx name pos given claim steps measure assumed =
  let vars = ref [] and hyps = ref [] and laws = ref [] in
  List.iter
    (fun g ->
      match (Parser.bare g).node with
      (* law: proof(given, claim), a Theorem that is given *)
      | Pair ({ node = Name x; pos }, { node = Proof (given, claim, steps, measure, assumed); _ }) ->
        if List.mem x reserved then fail_at pos "`%s` is reserved" x;
        if steps <> [] || measure <> None || assumed then fail_at pos "a law that is given is `%s: proof(given, claim)`, without steps" x;
        vars := !vars @ [ x ];
        (match proof ctx x pos given claim [] None true with E.Proof l -> laws := !laws @ [ (x, l) ] | _ -> ())
      | Pair (({ node = Name x; _ } as v), ty) ->
        if List.mem x reserved then fail_at v.pos "`%s` is reserved" x;
        vars := !vars @ [ x ];
        hyps := !hyps @ [ loc ctx (where g.pos) (E.App (term ctx ty, E.Var x)) ]
      | Pair ({ node = Tuple xs; _ }, ty) ->
        let xs = List.map (fun v -> match v.node with Name x -> x | _ -> fail_at v.pos "a variable is a name") xs in
        vars := !vars @ xs;
        hyps := !hyps @ [ loc ctx (where g.pos) (E.App (term ctx ty, E.Tup (List.map (fun x -> E.Var x) xs))) ]
      | _ -> hyps := !hyps @ [ loc ctx (where g.pos) (term ctx g) ])
    (match (Parser.bare given).node with Tuple [] -> [] | _ -> Parser.several given);
  let vars = match !vars with [ x ] -> E.PVar x | xs -> E.PTuple (List.map (fun x -> E.PVar x) xs) in
  E.Proof
    { name = (if name = "" then "proof at " ^ where pos else name); where = where pos; vars; hyps = !hyps; laws = !laws;
      claim = loc ctx (where claim.pos) (term ctx claim); steps = List.map (fun s -> loc ctx (where s.pos) (term ctx s)) steps;
      measure = Option.map (term ctx) measure; assumed }

(* ---- files ---- *)

let read_file path =
  let ic = try open_in_bin path with Sys_error m -> raise (E.Fail m) in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let core_of_text ?(locs = true) file src = term { dir = Filename.dirname file; proofs = []; locs } (Parser.file file src)

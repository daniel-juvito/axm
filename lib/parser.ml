(* Recursive descent parser for GRAMMAR.md. Not trusted. *)
open Syntax

type state = { mutable toks : (Lexer.token * pos) list }

let peek s = List.hd s.toks
let next s =
  let t = peek s in
  if fst t <> Lexer.Eof then s.toks <- List.tl s.toks;
  t

let is s t = fst (peek s) = t
let rec skip_lines s = if is s Newline || is s Blank then (ignore (next s); skip_lines s)

let expect s t =
  let found, pos = next s in
  if found <> t then fail_at pos "expected %s, found %s" (Lexer.show t) (Lexer.show found)

let rec bare e = match e.node with Paren e -> bare e | _ -> e

(* One part of a proof: one thing, or several in brackets. *)
let several e = match (bare e).node with Tuple es -> es | _ -> [ e ]

let wrong pos name usage = fail_at pos "`%s` takes %s" name usage

(* The special forms, recognised by name. Their arguments were read as items. *)
let form pos name args =
  let mk node = { pos; node } in
  match name, args with
  | "fn", [ p; body ] -> Some (mk (Fn (p, body)))
  | "fn", _ -> wrong pos "fn" "a pattern and a body, as in fn(x, x)"
  | "let", _ :: _ :: _ ->
    let r = List.rev args in
    Some (mk (Let (List.rev (List.tl r), List.hd r)))
  | "let", _ -> wrong pos "let" "names with values and then a body, as in let(x: 1, x)"
  | "claim", _ :: _ :: _ ->
    let r = List.rev args in
    Some (mk (Claim (List.rev (List.tl r), List.hd r)))
  | "claim", _ -> wrong pos "claim" "claims and then a body, as in claim(x = 1, x)"
  | "proof", [ g; c ] -> Some (mk (Proof (g, c, [], None, false)))
  | "proof", [ g; c; steps ] -> Some (mk (Proof (g, c, several steps, None, false)))
  | "proof", [ g; c; steps; m ] -> Some (mk (Proof (g, c, several steps, Some m, false)))
  | "proof", _ -> wrong pos "proof" "an assumption, a claim, steps and a measure, as in proof(x: Natural, x + 0 = x)"
  | "assumption", [ g; c ] -> Some (mk (Proof (g, c, [], None, true)))
  | "assumption", _ -> wrong pos "assumption" "an assumption and a claim, and no steps"
  | "map", _ ->
    let entry (pairs, default) e =
      match (bare e).node with
      | Pair ({ node = Wild; pos }, v) | Tuple [ { node = Wild; pos }; v ] ->
        if default <> None then fail_at pos "`_` appears twice in one map";
        (pairs, Some v)
      | Pair (k, v) | Tuple [ k; v ] -> ((k, v) :: pairs, default)
      | _ -> fail_at e.pos "`map` takes pairs of a key and its value, as in map(1: x, _: y)"
    in
    let pairs, default = List.fold_left entry ([], None) args in
    Some (mk (Map (List.rev pairs, default)))
  | "set", _ -> Some (mk (Set args))
  | "defer", [ e ] -> Some (mk (Defer e))
  | "defer", _ -> wrong pos "defer" "one expression"
  | "if", [ c; a; b ] -> Some (mk (If (c, a, b)))
  | "if", _ -> wrong pos "if" "a condition and two branches"
  | "get", [ m; k ] -> Some (mk (Get (m, k)))
  | "get", _ -> wrong pos "get" "a map and a key"
  | "open", [ e ] -> Some (mk (Open e))
  | "open", _ -> wrong pos "open" "the path of a file, and gives an effect"
  | "export", _ ->
    let name seen e =
      match e.node with
      | Name x when List.mem_assoc x seen -> fail_at e.pos "`%s` is exported twice" x
      | Name x when not (List.mem x reserved) -> (x, e.pos) :: seen
      | _ -> fail_at e.pos "`export` takes names, as in export(x, y)"
    in
    Some (mk (Export (List.rev (List.fold_left name [] args))))
  | "import", _ :: _ :: _ ->
    let r = List.rev args in
    let file e =
      let path, taken =
        match (bare e).node with
        | Pair ({ node = Str p; _ }, t) | Tuple [ { node = Str p; _ }; t ] -> (p, t)
        | _ -> fail_at e.pos "`import` takes files written \"path\": M or \"path\": M(f, g), and then a body"
      in
      let name e = match e.node with
        | Name x when not (List.mem x reserved) -> x
        | _ -> fail_at e.pos "`import` takes names, as in \"m\": M(f, g)" in
      match taken.node with
      | Name _ -> (path, name taken, [], e.pos)
      | Call (({ node = Name _; _ } as m), xs) -> (path, name m, List.map name xs, e.pos)
      | _ -> fail_at taken.pos "`import` takes a name for the file, as in \"m\": M(f, g)"
    in
    Some (mk (Import (List.rev_map file (List.tl r), List.hd r)))
  | "import", _ -> wrong pos "import" "files and then a body, as in import(\"m\": M, M)"
  | _ -> None

let rec item s =
  let a = expr s in
  if is s (Punct ":") then begin
    ignore (next s);
    skip_lines s;
    let b = expr s in
    if is s (Punct ":") then fail_at (snd (peek s)) "a: b: c is not a pair; write (a, b): c or a: (b, c)";
    { pos = a.pos; node = Pair (a, b) }
  end
  else a

and expr s =
  let first = operand s in
  let infix_name () =
    match fst (peek s) with
    | Lexer.Operator x -> Some x
    | Lexer.Ident x when not (List.mem x reserved) -> Some x
    | _ -> None
  in
  match infix_name () with
  | None -> first
  | Some op ->
    let rec more acc =
      match infix_name () with
      | Some x when x = op -> ignore (next s); more (operand s :: acc)
      | Some x -> fail_at (snd (peek s)) "`%s` after `%s` needs brackets: there is no precedence" x op
      | None -> List.rev acc
    in
    ignore (next s);
    let rest = more [ operand s ] in
    { pos = first.pos; node = Infix (op, first :: rest) }

and args s close =
  if is s (Punct close) then (ignore (next s); [])
  else
    let rec go acc =
      let e = item s in
      match next s with
      | Punct ",", _ -> go (e :: acc)
      | Punct c, _ when c = close -> List.rev (e :: acc)
      | t, pos -> fail_at pos "expected `,` or `%s`, found %s" close (Lexer.show t)
    in
    go []

and operand s =
  let rec calls e =
    if is s (Punct "(") then begin
      ignore (next s);
      calls { pos = e.pos; node = Call (e, args s ")") }
    end
    else e
  in
  calls (primary s)

and primary s =
  let t, pos = next s in
  let mk node = { pos; node } in
  match t with
  | Lexer.Number q -> mk (Num q)
  | String x -> mk (Str x)
  | Char c -> mk (Chr c)
  | Operator x -> mk (Name x)
  | Ident "true" -> mk (Bool true)
  | Ident "false" -> mk (Bool false)
  | Ident "_" -> mk Wild
  | Ident x when List.mem x reserved ->
    if not (is s (Punct "(")) then fail_at pos "`%s` is reserved" x;
    ignore (next s);
    (match form pos x (args s ")") with Some e -> e | None -> fail_at pos "`%s` is reserved" x)
  | Ident x -> mk (Name x)
  | Punct "∅" -> mk (Map ([], None))
  | Punct "[" -> mk (List (args s "]"))
  | Punct "{" -> mk (Set (args s "}"))
  | Punct "(" -> (
    match args s ")" with
    | [] -> mk (Tuple [])
    | [ e ] -> mk (Paren e)
    | es -> mk (Tuple es))
  | t -> fail_at pos "unexpected %s" (Lexer.show t)

let file name src =
  let s = { toks = Lexer.tokens name src } in
  skip_lines s;
  let e = item s in
  skip_lines s;
  (match peek s with
   | Lexer.Eof, _ -> ()
   | t, pos -> fail_at pos "a file is one expression, but found %s after it" (Lexer.show t));
  e

(* Recursive descent parser. GRAMMAR.md is the reference for this file. *)
open Ast

(* Names that are syntax and cannot be bound. *)
let reserved =
  [ "fn"; "let"; "claim"; "map"; "set"; "defer"; "if"; "get"; "import"; "export"; "open"; "true"; "false"; "_" ]

type state = {
  mutable toks : (Lexer.token * pos) list;
  mutable lets : (Ast.t * Ast.t) list;  (* a let that is written as calls, and as a let *)
}

let peek s = List.hd s.toks (* the list always ends in Eof *)

let next s =
  let t = peek s in
  if fst t <> Lexer.Eof then s.toks <- List.tl s.toks;
  t

let is s t = fst (peek s) = t

let rec skip_lines s = if is s Newline || is s Blank then (ignore (next s); skip_lines s)

let expect s t =
  let found, pos = next s in
  if found <> t then
    fail_at pos "expected %s, found %s" (Lexer.show t) (Lexer.show found)

let set_of elems =
  let entry e = (e, { e with node = Bool true }) in
  Map { pairs = List.map entry elems; default = None }

(* What [form] binds, `fn` or `let`: [x], [(x, y)] or [()]. *)
let params form n =
  let rec go seen = function
    | [] -> List.rev seen
    | { node = Name x; pos } :: rest ->
      if List.mem x reserved then fail_at pos "`%s` is reserved" x;
      if List.mem x seen then fail_at pos "parameter `%s` appears twice" x;
      go (x :: seen) rest
    | { node = Wild; _ } :: rest -> go ("_" :: seen) rest
    | { pos; _ } :: _ ->
      fail_at pos "`%s` expects a name, a tuple of names or () before its %s" form
        (if form = "fn" then "body" else "value")
  in
  match n.node with Tuple es -> go [] es | _ -> go [] [ n ]

let map_form args =
  let rec pairs acc default = function
    | [] -> Map { pairs = List.rev acc; default }
    | { node = Tuple [ { node = Wild; pos }; v ]; _ } :: rest ->
      if default <> None then fail_at pos "`_` appears twice in one map";
      pairs acc (Some v) rest
    | { node = Tuple [ k; v ]; _ } :: rest -> pairs ((k, v) :: acc) default rest
    | { pos; _ } :: _ ->
      fail_at pos "`map` takes pairs of a key and its value, as in map((1, x), (_, y))"
  in
  pairs [] None args

(* claim(a, b, body): a and b are true. =(x, y) is kept as two sides, so that
   an error can show both, and proof(T, law) gives (). *)
let claims e =
  match e.node with
  | Call ({ node = Op "="; _ }, a :: (_ :: _ as others)) ->
    List.map (fun b -> Claim (e.pos, a, b)) others
  | Call ({ node = Name "proof"; _ }, _) -> [ Claim (e.pos, e, { e with node = Tuple [] }) ]
  | _ -> [ Claim (e.pos, e, { e with node = Bool true }) ]

let claim_form pos args =
  match List.rev args with
  | body :: (_ :: _ as rest) -> Let { items = List.concat_map claims (List.rev rest); body }
  | _ -> fail_at pos "`claim` takes claims and then a body, as in claim(=(x, 1), x)"

(* Calls whose arguments are not evaluated eagerly. *)
let call fn args =
  let pos = fn.pos in
  let wrong name n =
    fail_at pos "`%s` takes %d argument(s), got %d" name n (List.length args)
  in
  let node =
    match fn.node, args with
    | Name "fn", [ p; body ] -> Fn (params "fn" p, body)
    | Name "fn", _ -> wrong "fn" 2
    | Name "claim", _ -> claim_form pos args
    | Name "map", _ -> map_form args
    | Name "set", _ -> set_of args
    | Name "defer", [ e ] -> Defer e
    | Name "defer", _ -> wrong "defer" 1
    | Name "if", [ c; a; b ] ->
      let key v = { pos; node = Bool v } in
      let pairs = [ (key true, a); (key false, b) ] in
      Get ({ pos; node = Map { pairs; default = None } }, c)
    | Name "if", _ -> wrong "if" 3
    | Name "get", [ m; k ] -> Get (m, k)
    | Name "get", _ -> wrong "get" 2
    | Name "export", _ ->
      let add seen e =
        match e.node with
        | Name x when List.mem x seen -> fail_at e.pos "`%s` is exported twice" x
        | Name x when not (List.mem x reserved) -> x :: seen
        | _ -> fail_at e.pos "`export` takes names, as in export(x, y)"
      in
      ignore (List.fold_left add [] args);
      Export args
    | Name "import", [ { node = Str p; _ } ] -> Import p
    | Name "import", [ e ] -> Import_dyn e
    | Name "import", _ -> wrong "import" 1
    | Name "open", _ ->
      fail_at pos "`open` stands among the names of a `let`, before its body"
    | _ -> Call (fn, args)
  in
  { pos; node }

let open_form pos = function
  | [] -> fail_at pos "`open` takes a module, as in open(P) or open(P, x, y)"
  | m :: names ->
    let add seen = function
      | { node = Name x; pos } ->
        if List.mem x reserved then fail_at pos "`%s` is reserved" x;
        if List.exists (fun (_, y) -> x = y) seen then
          fail_at pos "`%s` appears twice in one `open`" x;
        (pos, x) :: seen
      | { pos; _ } -> fail_at pos "after its module, `open` takes names"
    in
    Open (pos, m, List.rev (List.fold_left add [] names))

let is_names (e : Ast.t) =
  let name = function { node = Name _ | Wild; _ } -> true | _ -> false in
  name e || match e.node with Tuple es -> List.for_all name es | _ -> false

(* l => r, where l is a name or a tuple of names. *)
let binding l r =
  match l.node with
  | Name x when List.mem x reserved -> fail_at l.pos "`%s` is reserved" x
  | Name x -> Bind (l.pos, x, r)
  | Wild -> Unpack (l.pos, [ "_" ], r)
  | _ -> Unpack (l.pos, params "let" l, r)

(* The entries of a let, and its body. An entry is a pair, of a name or a
   tuple of names and its value, or an open. *)
let entries pos parts =
  let usage pos = fail_at pos "`let` takes pairs of a name and its value, and then a body, as in let((x, 1), x)" in
  let rec go acc = function
    | [ `Expr body ] when acc <> [] -> (List.rev acc, body)
    | `Open o :: rest -> go (o :: acc) rest
    | `Expr { node = Tuple [ l; r ]; _ } :: (_ :: _ as rest) ->
      if not (is_names l) then
        fail_at l.pos "`let` expects a name here; claims stand in claim(=(a, b), body)";
      go (binding l r :: acc) rest
    | `Expr e :: _ :: _ -> usage e.pos
    | _ -> usage pos
  in
  go [] parts

(* If every value only uses names that are bound before it, let((x, value), body)
   is fn(x, body)(value), and more names are one let inside another. *)
let let_form s pos parts =
  let items, body = entries pos parts in
  let names = names_of_let items in
  let rec twice = function
    | [] -> ()
    | Unpack (pos, xs, _) :: rest ->
      List.iter
        (fun x ->
          if x <> "_" && List.length (List.filter (( = ) x) names) > 1 then
            fail_at pos "`%s` is bound twice in one `let`" x)
        xs;
      twice rest
    | _ :: rest -> twice rest
  in
  twice items;
  let rec ordered = function
    | [] -> true
    (* open(L) in the body has to know that L is an import. *)
    | Bind (_, _, { node = Import _; _ }) :: _ -> false
    | ((Bind (_, _, e) | Unpack (_, _, e)) :: rest) as items ->
      let later = names_of_let items in
      List.length (List.sort_uniq compare later) = List.length later
      && (not (List.exists (fun x -> mentions x e) later))
      && ordered rest
    | _ -> false
  in
  let nest item body =
    match item with
    | Bind (_, x, e) -> { pos; node = Call ({ pos; node = Fn ([ x ], body) }, [ e ]) }
    | Unpack (_, xs, e) -> { pos; node = Call ({ pos; node = Fn (xs, body) }, [ e ]) }
    | Claim _ | Open _ | Expr _ -> assert false
  in
  let whole = { pos; node = Let { items; body } } in
  if ordered items then begin
    let calls = List.fold_right nest items body in
    s.lets <- (calls, whole) :: s.lets;
    calls
  end
  else whole

(* x(op)(y), where op computes. Next to an infix operator that computes too it
   would look as if one of the two came first. *)
let is_section (e : Ast.t) =
  match e.node with
  | Call ({ node = Call (_, [ { node = Op o | Name o; _ } ]); _ }, _) ->
    List.mem o [ "+"; "-"; "*"; "/"; "."; ".."; "and"; "or"; "cat"; "union"; "inter"; "effect" ]
  | _ -> false

(* Nothing follows, so a name before it is no operator: a comma is missing. *)
let ends : Lexer.token -> bool = function
  | Punct (")" | "]" | "}" | "," | "=>") | Newline | Blank | Eof -> true
  | _ -> false

(* The operator that comes next, if there is one. *)
let infix s =
  match peek s with
  | Operator o, pos -> Some (o, pos)
  | Number q, pos when Q.sign q < 0 ->
    let n = Q.to_string (Q.neg q) in
    fail_at pos "-%s is a number here; write a - %s, with a space before the %s" n n n
  | Ident x, pos when not (List.mem x reserved || ends (fst (List.nth s.toks 1))) -> Some (x, pos)
  | _ -> None

(* Two operators in one expression *)
let mixed pos o p =
  if compares o && compares p then
    fail_at pos "`%s` after `%s` needs brackets, as in (a %s b) and (b %s c)" p o o p
  else fail_at pos "`%s` after `%s` needs brackets, as in (a %s b) %s c" p o o p

(* ++ is another way to write the built-in cat. *)
let symbol = function "++" -> Op "cat" | o -> Op o

(* a op b op c is op(a, b, c). There is no precedence. *)
let rec expr s =
  let first = operand s in
  match infix s with
  | None -> first
  | Some (o, at) ->
    let is_symbol = match peek s with Operator _, _ -> true | _ -> false in
    let rec go acc =
      match infix s with
      | None -> List.rev acc
      | Some (p, pos) when p <> o -> mixed pos o p
      | Some (_, pos) ->
        if List.length acc = 2 && List.mem o [ "-"; "/"; "≠"; "×"; "→" ] then
          fail_at pos "%s" (no_chain o ~claim:false);
        ignore (next s);
        go (operand s :: acc)
    in
    let args = go [ first ] in
    let bare (e : Ast.t) =
      if is_section e then fail_at e.pos "x(op)(y) next to `%s` needs brackets around it" o
    in
    if not (compares o) then List.iter bare args;
    let op = if is_symbol then symbol o else Infix (List.length args, { pos = at; node = Name o }) in
    { pos = first.pos; node = Call ({ pos = at; node = op }, args) }

and operand s =
  let rec postfix e =
    if is s (Punct "(") then begin
      ignore (next s);
      postfix (match e.node with Name "let" -> let_form s e.pos (let_parts s) | _ -> call e (list s ")"))
    end
    else e
  in
  postfix (primary s)

(* An expression, or a => b for the pair (a, b). *)
and item s = rest_of_item s (expr s)

and rest_of_item s a =
  if not (is s (Punct "=>")) then a else { a with node = Tuple [ a; right s ] }

(* => and what stands to its right, which may start on the next line. *)
and right s =
  ignore (next s);
  skip_lines s;
  let b = expr s in
  if is s (Punct "=>") then
    fail_at (snd (peek s)) "a => b => c could mean two things; write (a => b) => c or a => (b => c)";
  b

(* As [list], but open(M, x) may stand among the entries of a let. *)
and let_parts s =
  let part () =
    match s.toks with
    | (Ident "open", pos) :: (Punct "(", _) :: rest ->
      s.toks <- rest;
      `Open (open_form pos (list s ")"))
    | _ -> `Expr (item s)
  in
  if is s (Punct ")") then (ignore (next s); [])
  else
    let rec go acc =
      let acc = part () :: acc in
      if is s (Punct ",") then (ignore (next s); go acc)
      else (expect s (Punct ")"); List.rev acc)
    in
    go []

(* Comma-separated expressions up to and including the closer. *)
and list s close =
  if is s (Punct close) then (ignore (next s); [])
  else
    let rec go acc =
      let acc = item s :: acc in
      if is s (Punct ",") then (ignore (next s); go acc)
      else (expect s (Punct close); List.rev acc)
    in
    go []

and primary s =
  let t, pos = next s in
  let node =
    match t with
    | Number q -> Num q
    | String x -> Str x
    | Char c -> Chr c
    | Operator o -> symbol o
    | Ident "true" -> Bool true
    | Ident "false" -> Bool false
    | Ident "_" -> Wild
    | Ident x -> Name x
    | Punct "∅" -> Map { pairs = []; default = None }
    | Punct "[" -> List (list s "]")
    | Punct "{" -> set_of (list s "}")
    | Punct "(" -> (
      let first = match s.toks with (_, at) :: _ -> at | [] -> pos in
      match list s ")" with
      (* (a => b) is (a, b). In ((a, b)) the pair starts with a bracket. *)
      | [ { node = Tuple [ a; _ ] as pair; _ } ] when a.pos = first -> pair
      | [ e ] -> Paren e
      | es -> Tuple es)
    | _ -> fail_at pos "expected an expression, found %s" (Lexer.show t)
  in
  { pos; node }

let start file src = { toks = Lexer.tokens file src; lets = [] }

(* After an expression at the top there is nothing more on its line. *)
let end_of_line s =
  match peek s with
  | (Newline | Blank | Eof), _ -> ()
  | t, pos -> fail_at pos "expected end of line, found %s" (Lexer.show t)

(* What is typed in a session, one entry on each line, as if the rest of the
   session were the body: x => 1, open(M, x), claim(c), or an expression. *)
let entry s =
  match s.toks with
  | (Ident "open", pos) :: (Punct "(", _) :: rest ->
    s.toks <- rest;
    [ open_form pos (list s ")") ]
  | (Ident "claim", _) :: (Punct "(", _) :: rest -> (
    let before = s.toks in
    s.toks <- rest;
    match list s ")" with
    | [ e ] when not (is s (Punct "(")) -> claims e
    | _ ->
      s.toks <- before;
      [ Expr (item s) ])
  | _ ->
    let l = expr s in
    if is s (Punct "=>") && is_names l then [ binding l (right s) ] else [ Expr (rest_of_item s l) ]

let session file src =
  let s = start file src in
  (* [apart]: nothing above, or an empty line in between. *)
  let rec go apart acc =
    match peek s with
    | Newline, _ -> ignore (next s); go apart acc
    | Blank, _ -> ignore (next s); go true acc
    | Eof, _ -> List.rev acc
    | Punct "(", pos when not apart ->
      fail_at pos
        "a line cannot start with `(` right below another one; join it \
         to the line above, or leave an empty line between them"
    | _ ->
      let entries = entry s in
      end_of_line s;
      go false (List.rev_append entries acc)
  in
  go true []

(* A file is one expression. The lets around its value are kept as lets, so
   that its names are known before anything runs. *)
let file name src =
  let s = start name src in
  skip_lines s;
  if is s Eof then fail_at (snd (peek s)) "a file is one expression, and this one is empty";
  let e = item s in
  end_of_line s;
  skip_lines s;
  if not (is s Eof) then
    fail_at (snd (peek s)) "a file is one expression, which ends above; put names in let(x => ..., body)";
  let rec keep e =
    match List.assq_opt e s.lets with
    | Some whole -> keep whole
    | None -> (
      match e.node with
      | Let b -> { e with node = Let { b with body = keep b.body } }
      | Paren e -> keep e
      | _ -> e)
  in
  keep e

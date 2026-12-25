(* Recursive descent parser. GRAMMAR.md is the reference for this file. *)
open Ast

(* Names that are syntax and cannot be bound. *)
let reserved =
  [ "fn"; "let"; "map"; "set"; "defer"; "if"; "get"; "import"; "open"; "true"; "false"; "_" ]

type state = { mutable toks : (Lexer.token * pos) list }

let peek s = List.hd s.toks (* the list always ends in Eof *)

let next s =
  let t = peek s in
  if fst t <> Lexer.Eof then s.toks <- List.tl s.toks;
  t

let is s t = fst (peek s) = t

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

let map_form pos args =
  let rec pairs acc default = function
    | [] -> Map { pairs = List.rev acc; default }
    | { node = Wild; pos } :: v :: rest ->
      if default <> None then fail_at pos "`_` appears twice in one map";
      pairs acc (Some v) rest
    | k :: v :: rest -> pairs ((k, v) :: acc) default rest
    | [ _ ] ->
      fail_at pos "`map` takes key/value pairs, got %d arguments"
        (List.length args)
  in
  pairs [] None args

(* let(x, value, body) is fn(x, body)(value). With more names, each is seen by
   what comes after it. *)
let rec let_form pos = function
  | [ p; value; body ] -> Call ({ pos; node = Fn (params "let" p, body) }, [ value ])
  | p :: value :: (_ :: _ :: _ as rest) ->
    let_form pos [ p; value; { pos; node = let_form pos rest } ]
  | _ -> fail_at pos "`let` takes names with their values and then a body, as in let(x, 1, x)"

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
    | Name "let", _ -> let_form pos args
    | Name "map", _ -> map_form pos args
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
    | Name "import", [ { node = Str p; _ } ] -> Import p
    | Name "import", [ e ] -> Import_dyn e
    | Name "import", _ -> wrong "import" 1
    | Name "open", _ ->
      fail_at pos "`open` is a statement: it stands on a line of its own, outside every function"
    | _ -> Call (fn, args)
  in
  { pos; node }

let rec expr s =
  let rec postfix e =
    if is s (Punct "(") then begin
      ignore (next s);
      postfix (call e (list s ")"))
    end
    else e
  in
  postfix (primary s)

(* Comma-separated expressions up to and including the closer. *)
and list s close =
  if is s (Punct close) then (ignore (next s); [])
  else
    let rec go acc =
      let acc = expr s :: acc in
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
    | Operator o -> Op o
    | Ident "true" -> Bool true
    | Ident "false" -> Bool false
    | Ident "_" -> Wild
    | Ident x -> Name x
    | Punct "∅" -> Map { pairs = []; default = None }
    | Punct "[" -> List (list s "]")
    | Punct "{" -> set_of (list s "}")
    | Punct "(" -> (
      match list s ")" with [ e ] -> Paren e | es -> Tuple es)
    | _ -> fail_at pos "expected an expression, found %s" (Lexer.show t)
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

let stmt s =
  match s.toks with
  | (Ident "open", pos) :: (Punct "(", _) :: rest ->
    s.toks <- rest;
    open_form pos (list s ")")
  | _ ->
  let lhs = expr s in
  if not (is s (Operator "=")) then Expr lhs
  else begin
    ignore (next s);
    while is s Newline || is s Blank do ignore (next s) done;
    let rhs = expr s in
    match lhs.node with
    | Name x when List.mem x reserved -> fail_at lhs.pos "`%s` is reserved" x
    | Name x -> Bind (lhs.pos, x, rhs)
    | Bool _ | Wild -> fail_at lhs.pos "the left side is reserved"
    | Op _ -> fail_at lhs.pos "a built-in operator cannot be redefined"
    | _ -> Claim (lhs.pos, lhs, rhs)
  end

let program file src =
  let s = { toks = Lexer.tokens file src } in
  (* [apart]: nothing above, or an empty line in between. *)
  let rec go apart acc =
    match peek s with
    | Newline, _ -> ignore (next s); go apart acc
    | Blank, _ -> ignore (next s); go true acc
    | Eof, _ -> List.rev acc
    | Punct "(", pos when not apart ->
      fail_at pos
        "a line cannot start with `(` right below another statement; join it \
         to the line above, or leave an empty line between them"
    | _ ->
      let st = stmt s in
      (match peek s with
       | (Newline | Blank | Eof), _ -> ()
       | t, pos -> fail_at pos "expected end of line, found %s" (Lexer.show t));
      go false (st :: acc)
  in
  go true []

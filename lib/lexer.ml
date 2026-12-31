open Syntax

type token =
  | Eof
  | Newline
  | Blank  (* an empty line, outside brackets *)
  | Number of Q.t
  | String of string
  | Char of int
  | Ident of string
  | Operator of string
  | Punct of string

let show = function
  | Eof -> "end of input"
  | Newline | Blank -> "end of line"
  | Number q -> "`" ^ Q.to_string q ^ "`"
  | String s -> Printf.sprintf "%S" s
  | Char _ -> "a character"
  | Ident s | Operator s | Punct s -> "`" ^ s ^ "`"

let is_digit c = c >= 0x30 && c <= 0x39

(* ASCII letters, plus non-ASCII code points outside the punctuation
   and mathematical symbol blocks. *)
let is_letter c =
  (c >= 0x41 && c <= 0x5a)
  || (c >= 0x61 && c <= 0x7a)
  || (c >= 0xc0 && c <> 0xd7 && c <> 0xf7 && not (c >= 0x2000 && c <= 0x2bff)
      && not (c >= 0x3000 && c <= 0x303f) && c <> 0xfeff)

let encode c =
  let b = Buffer.create 4 in
  Buffer.add_utf_8_uchar b (Uchar.of_int c);
  Buffer.contents b

let decode s =
  let rec go i acc =
    if i >= String.length s then Some (List.rev acc)
    else
      let d = String.get_utf_8_uchar s i in
      if not (Uchar.utf_decode_is_valid d) then None
      else
        go (i + Uchar.utf_decode_length d)
          (Uchar.to_int (Uchar.utf_decode_uchar d) :: acc)
  in
  go 0 []

(* Newlines are only produced outside brackets, where they end a statement. *)
let tokens file src =
  let cs =
    match decode src with
    | Some l -> Array.of_list l
    | None -> fail_at { file; line = 1; col = 1 } "source is not valid UTF-8"
  in
  let n = Array.length cs in
  let i = ref 0 and line = ref 1 and col = ref 1 and depth = ref 0 in
  let blank = ref true in
  let at k = if !i + k < n then cs.(!i + k) else 0 in
  let is k c = at k = Char.code c in
  let advance () =
    let c = cs.(!i) in
    incr i;
    if c = 10 then (incr line; col := 1) else incr col;
    c
  in
  let out = ref [] in
  while !i < n do
    let pos = { file; line = !line; col = !col } in
    let add t = out := (t, pos) :: !out in
    let c = at 0 in
    let symbol k t = for _ = 1 to k do ignore (advance ()) done; add t in
    if c = 10 then begin
      ignore (advance ());
      if !depth = 0 then add (if !blank then Blank else Newline);
      blank := true
    end
    else if c = 32 || c = 9 || c = 13 then ignore (advance ())
    else begin
    blank := false;
    if is 0 '-' && is 1 '-' then
      while !i < n && at 0 <> 10 do ignore (advance ()) done
    else if is_digit c || (is 0 '-' && is_digit (at 1)) then begin
      let neg = is 0 '-' in
      if neg then ignore (advance ());
      let b = Buffer.create 8 and scale = ref Z.one in
      let digits frac =
        while is_digit (at 0) do
          Buffer.add_char b (Char.chr (advance ()));
          if frac then scale := Z.mul !scale (Z.of_int 10)
        done
      in
      digits false;
      if is 0 '.' && is_digit (at 1) then (ignore (advance ()); digits true);
      let q = Q.make (Z.of_string (Buffer.contents b)) !scale in
      add (Number (if neg then Q.neg q else q))
    end
    else if is 0 '"' || is 0 '\'' then begin
      let quote = advance () in
      let stop () = fail_at pos "unterminated literal" in
      let rec body acc =
        if !i >= n || at 0 = 10 then stop ()
        else
          let c = advance () in
          if c = quote then List.rev acc
          else if c <> Char.code '\\' then body (c :: acc)
          else if !i >= n then stop ()
          else
            let e = advance () in
            if e = Char.code 'n' then body (10 :: acc)
            else if e = Char.code 't' then body (9 :: acc)
            else if e = Char.code '\\' || e = 34 || e = 39 then body (e :: acc)
            else fail_at pos "unknown escape `\\%s`" (encode e)
      in
      match body [], quote with
      | cs, 34 -> add (String (String.concat "" (List.map encode cs)))
      | [ c ], _ -> add (Char c)
      | _ -> fail_at pos "a character literal holds exactly one character"
    end
    else if is_letter c || c = 0x5f then begin
      let b = Buffer.create 8 in
      while !i < n && (is_letter (at 0) || is_digit (at 0) || at 0 = 0x5f) do
        Buffer.add_utf_8_uchar b (Uchar.of_int (advance ()))
      done;
      let x = Buffer.contents b in
      if x <> "_" && (x.[0] = '_' || x.[String.length x - 1] = '_') then
        fail_at pos "`%s`: `_` may only be used inside a name" x;
      add (Ident x)
    end
    else if is 0 '.' && is 1 '.' then symbol 2 (Operator "..")
    else if is 0 '+' && is 1 '+' then symbol 2 (Operator "++")
    (* -> is another way to write → *)
    else if is 0 '-' && is 1 '>' then symbol 2 (Operator "→")
    (* /= is another way to write ≠ *)
    else if is 0 '/' && is 1 '=' then symbol 2 (Operator "≠")
    (* a: b is the pair (a, b). => and ↦ wrote it before. *)
    else if c = 0x3a then symbol 1 (Punct ":")
    else if (is 0 '=' && is 1 '>') || c = 0x21a6 then
      fail_at pos "`%s` is no longer a pair; write a: b for the pair (a, b)" (if c = 0x21a6 then "↦" else "=>")
    else if c = 0x2260 then symbol 1 (Operator "≠")
    else if c = 0xd7 then symbol 1 (Operator "×")
    else if c = 0x2192 then symbol 1 (Operator "→")
    else if c = 0x2205 then symbol 1 (Punct "∅")
    else if c < 128 && String.contains "+-*/.<>=" (Char.chr c) then
      symbol 1 (Operator (encode c))
    else if c < 128 && String.contains "([{" (Char.chr c) then
      (incr depth; symbol 1 (Punct (encode c)))
    else if c < 128 && String.contains ")]}" (Char.chr c) then
      (depth := max 0 (!depth - 1); symbol 1 (Punct (encode c)))
    else if is 0 ',' then symbol 1 (Punct ",")
    else fail_at pos "unexpected character `%s`" (encode c)
    end
  done;
  List.rev ((Eof, { file; line = !line; col = !col }) :: !out)

(* True when src has unclosed brackets, so the REPL asks for another line. *)
let incomplete src =
  match tokens "" src with
  | exception Error _ -> false
  | ts ->
    List.fold_left
      (fun d (t, _) ->
        match t with
        | Punct ("(" | "[" | "{") -> d + 1
        | Punct (")" | "]" | "}") -> d - 1
        | _ -> d)
      0 ts
    > 0

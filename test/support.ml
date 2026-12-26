open Axm

let failures = ref 0
let total = ref 0

let check name ok detail =
  incr total;
  if not ok then begin
    incr failures;
    Printf.printf "FAIL %s\n     %s\n" name (detail ())
  end

let finish suite =
  Printf.printf "%s: %d checks, %d failed\n" suite !total !failures;
  if !failures > 0 then exit 1

let contains s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* A runtime that records effects instead of performing them. *)
let recorder files =
  let trace = ref [] in
  let note s = trace := s :: !trace in
  let rt : Value.runtime =
    { read =
        (fun p ->
          note ("read " ^ p);
          match List.assoc_opt p files with
          | Some s -> Ok s
          | None -> Error ("no such file: " ^ p));
      write = (fun p s -> note ("write " ^ p ^ " " ^ s); Ok ());
      log = (fun s -> note ("log " ^ s); Ok ()) }
  in
  (rt, fun () -> String.concat ";" (List.rev !trace))

(* `Rejected` must be true: the interpreter fails too. Unless an earlier error
   was possible, it is the same error in the same place. *)
let rejected = ref 0

(* The message names the same place in a library, or none if there is none. *)
let same_inside (i : Check.issue) m =
  match i.inside with
  | None -> not (contains m "\n  inside ")
  | Some _ -> String.ends_with ~suffix:(Ast.blame_message Ast.no_pos i.inside "") m

let same_error (i : Check.issue) m =
  String.starts_with ~prefix:(Ast.error_message i.pos i.stem) m && same_inside i m

let agree src (verdict : Check.verdict) r =
  match verdict with
  | Passed | Warned _ -> ()
  | Rejected i ->
    incr rejected;
    let ok = match r with Ok _ -> false | Error m -> (not i.exact) || same_error i m in
    if not ok then
      check ("rejected for good reason: " ^ src) false (fun () ->
          Printf.sprintf "checker      %s\n     interpreter  %s" (Check.message i)
            (match r with Ok _ -> "succeeds" | Error m -> m))

(* What the checker has to prove, or else say that it could not. *)
let duties = [ "division by zero"; "of an empty list"; "in the domain " ]

(* If the run ends in one of these, there was a warning in that place. *)
let foreseen src (verdict : Check.verdict) r =
  match verdict, r with
  | (Passed | Warned _), Error m when List.exists (contains m) duties ->
    let covers (i : Check.issue) =
      contains i.text "too long to follow"
      || List.exists (contains i.text) duties && contains m (Ast.error_message i.pos "") && same_inside i m
    in
    let ok = match verdict with Warned is -> List.exists covers is | _ -> false in
    check ("foreseen: " ^ src) ok (fun () ->
        Printf.sprintf "interpreter  %s\n     checker      %s" m
          (match verdict with
           | Warned is -> String.concat " | " (List.map Check.message is)
           | _ -> "passed"))
  | _ -> ()

(* The entries of a session, as they are written. *)
let statements src =
  let lines = Array.of_list (String.split_on_char '\n' src) in
  let start = Array.make (Array.length lines + 2) 0 in
  Array.iteri (fun i l -> start.(i + 1) <- start.(i) + String.length l + 1) lines;
  let offset (p : Ast.pos) =
    let l = if p.line > Array.length lines then "" else lines.(p.line - 1) in
    let rec go i n =
      if n <= 1 || i >= String.length l then i
      else go (i + Uchar.utf_decode_length (String.get_utf_8_uchar l i)) (n - 1)
    in
    min (String.length src) (start.(p.line - 1) + go 0 p.col)
  in
  let cut a b = String.trim (String.sub src a (b - a)) in
  let rec go from acc = function
    | ((Lexer.Newline | Blank | Eof), p) :: rest ->
      let acc = match from with Some a -> cut a (offset p) :: acc | None -> acc in
      go None acc rest
    | (_, p) :: rest -> go (if from = None then Some (offset p) else from) acc rest
    | [] -> List.rev acc
  in
  match Lexer.tokens "" src with
  | tokens -> go None [] tokens
  | exception Ast.Error _ -> [ src ]

(* The parts of "a, b, c", where a comma inside brackets does not count. *)
let split_list s =
  let depth = ref 0 and from = ref 0 and parts = ref [] in
  let cut i = parts := String.trim (String.sub s !from (i - !from)) :: !parts; from := i + 1 in
  String.iteri
    (fun i c ->
      match c with
      | '(' | '[' | '{' -> incr depth
      | ')' | ']' | '}' -> decr depth
      | ',' when !depth = 0 -> cut i
      | _ -> ())
    s;
  cut (String.length s);
  List.rev !parts

(* a = b, where = is outside all brackets. *)
let equation s =
  let rec go depth first = function
    | (Lexer.Operator "=", (p : Ast.pos)) :: _ when depth = 0 && not first -> Some p
    | (Punct ("(" | "[" | "{"), _) :: rest -> go (depth + 1) false rest
    | (Punct (")" | "]" | "}"), _) :: rest -> go (depth - 1) false rest
    | _ :: rest -> go depth false rest
    | [] -> None
  in
  let split (p : Ast.pos) =
    let lines = String.split_on_char '\n' s in
    let before = List.filteri (fun i _ -> i < p.line - 1) lines and line = List.nth lines (p.line - 1) in
    let rec at i n = if n <= 1 then i else at (i + Uchar.utf_decode_length (String.get_utf_8_uchar line i)) (n - 1) in
    let i = List.fold_left (fun n l -> n + String.length l + 1) 0 before + at 0 p.col in
    (String.trim (String.sub s 0 i), String.trim (String.sub s (i + 1) (String.length s - i - 1)))
  in
  match Lexer.tokens "" s with
  | tokens -> Option.map split (go 0 true tokens)
  | exception Ast.Error _ -> None

(* What claim(...) claims, and a body with claims around it. *)
let claimed s = String.sub s 6 (String.length s - 7)
let claiming claims body =
  if claims = [] then body else "claim(" ^ String.concat ",\n" (claims @ [ body ]) ^ ")"

(* The file that says the same as a session with one expression: its entries
   in a let, its claims in a claim, and the expression as the body. *)
let file_of src =
  let parsed s = match Parser.session "" s with l -> l | exception Ast.Error _ -> raise Exit in
  let sort (entries, claims, bodies) s =
    match parsed s with
    | Expr _ :: _ -> (entries, claims, s :: bodies)
    | Claim _ :: _ -> (entries, s :: claims, bodies)
    | _ -> (s :: entries, claims, bodies)
  in
  match List.fold_left sort ([], [], []) (statements src) with
  | entries, claims, [ body ] ->
    let body = claiming (List.rev_map claimed claims) body in
    Some (if entries = [] then body else "let(\n" ^ String.concat ",\n" (List.rev (body :: entries)) ^ ")")
  | _ | (exception Exit) -> None

(* The library that exports all names of a session: let(..., map(x => x)), with
   proofs as claims. Text that has a value of its own is left as it is. *)
let library_of src =
  let kind s = match Parser.session "" s with item :: _ -> item | [] -> raise Exit in
  let sort (entries, claims, names) s =
    let claim c = (entries, c :: claims, names) in
    match kind s with
    | Expr { node = Call ({ node = Name "proof"; _ }, _); _ } -> claim s
    | Expr _ -> raise Exit
    | Claim _ -> claim (claimed s)
    | item -> (s :: entries, claims, names @ Ast.names_of_let [ item ])
  in
  match List.fold_left sort ([], [], []) (statements src) with
  | exception (Exit | Ast.Error _) -> src
  | entries, claims, names ->
    let opened = List.concat_map (fun s -> match kind s with Open (_, _, l) -> List.map snd l | _ -> []) entries in
    let own = List.sort_uniq compare (List.filter (fun x -> x <> "_" && not (List.mem x opened)) names) in
    let body = "map(" ^ String.concat ", " (List.map (fun x -> x ^ " => " ^ x) own) ^ ")" in
    let body = claiming (List.rev claims) body in
    if entries = [] then body else "let(\n" ^ String.concat ",\n" (List.rev (body :: entries)) ^ ")"

(* The text of a file in a test: main.axm is a program, the rest are libraries. *)
let as_file name src =
  if name = "main.axm" then Option.value (file_of src) ~default:src else library_of src

(* Run src in a fresh session: the last printed expression, and the effects. *)
let run ?(files = [ ("in", "data") ]) src =
  let rt, trace = recorder files in
  let r = Interp.eval_source (Interp.session (Interp.create rt)) src in
  let verdict = Check.source (Check.session ()) src in
  agree src verdict r;
  foreseen src verdict r;
  let last l = match List.rev l with x :: _ -> x | [] -> "" in
  (Result.map last r, trace ())

let show = function Ok s -> "ok: " ^ s | Error e -> "error: " ^ e

let prints ?(defs = "") src want =
  let r, _ = run (defs ^ "\n\n" ^ src) in
  check src (r = Ok want) (fun () -> Printf.sprintf "got  %s\n     want %s" (show r) want)

let fails ?(defs = "") src want =
  let r, trace = run (defs ^ "\n\n" ^ src) in
  let ok = match r with Error e -> contains e want | Ok _ -> false in
  check src (ok && trace = "") (fun () ->
      Printf.sprintf "got  %s [%s]\n     want an error with %S" (show r) trace want)

(* Run the groups that the command line names, or all of them. *)
let groups all =
  match List.tl (Array.to_list Sys.argv) with
  | [] -> List.iter (fun (_, run) -> run ()) all
  | names ->
    List.iter
      (fun name ->
        match List.assoc_opt name all with
        | Some run -> run ()
        | None -> failwith ("there is no group " ^ name))
      names

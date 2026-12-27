open Axm

let () = Laws.start (); Records.start ()

let failures = ref 0
let total = ref 0

let check name ok detail =
  incr total;
  if not ok then begin
    incr failures;
    Printf.printf "FAIL %s\n     %s\n" name (detail ())
  end

(* What Trial and Records found in this process. *)
let conclude name =
  Trial.report name;
  Records.report name;
  Laws.report name;
  List.iteri (fun i w -> if i < 20 then check "proven" false (fun () -> w)) (List.rev !Trial.wrong);
  List.iteri (fun i w -> if i < 20 then check "reason" false (fun () -> w)) (List.rev !Records.wrong @ !Laws.wrong)

let finish suite =
  conclude suite;
  Printf.printf "%s: %d checks, %d failed\n" suite !total !failures;
  if !failures > 0 then exit 1

let contains s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* The parts of s between its commas, apart from those inside brackets *)
let split_at_commas s =
  let part = Buffer.create 32 and parts = ref [] and depth = ref 0 in
  String.iter
    (fun c ->
      (match c with
       | '(' | '[' | '{' -> incr depth
       | ')' | ']' | '}' -> decr depth
       | _ -> ());
      if c = ',' && !depth = 0 then begin
        parts := Buffer.contents part :: !parts;
        Buffer.clear part
      end
      else Buffer.add_char part c)
    s;
  List.rev_map String.trim (Buffer.contents part :: !parts)

(* What is between "f(" and the ")" that ends s *)
let inside f s =
  let n = String.length f in
  if String.starts_with ~prefix:f s && String.ends_with ~suffix:")" s then
    Some (split_at_commas (String.sub s n (String.length s - n - 1)))
  else None

(* The proof that a law, such as "fn((x, y), ...)", holds for a type *)
let proof t law =
  match inside "fn(" law with
  | Some (params :: (_ :: _ as body)) ->
    let given =
      match inside "×(" t, inside "(" params with
      | Some ts, Some xs when List.compare_lengths ts xs = 0 ->
        "(" ^ String.concat ", " (List.map2 (Printf.sprintf "%s => %s") xs ts) ^ ")"
      | _ -> params ^ " => " ^ t
    in
    Printf.sprintf "proof(%s, %s)" given (String.concat ", " body)
  | _ -> Printf.sprintf "proof(x => %s, (%s)(x))" t law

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

(* let(entries, body), inside the imports, which a session writes as lines. *)
let around imports entries body =
  let body =
    if entries = [] then (if imports = [] then body else "\n" ^ body)
    else "let(\n" ^ String.concat ",\n" (entries @ [ body ]) ^ ")"
  in
  let files s = String.sub s 7 (String.length s - 8) in
  if imports = [] then body else "import(\n" ^ String.concat ", " (List.map files imports @ [ body ]) ^ ")"

let is_import s = String.starts_with ~prefix:"import(" s

(* The file that says the same as a session with one expression: its imports
   around a let, its entries in the let, its claims in a claim, and the
   expression as the body. *)
let file_of src =
  let parsed s = match Parser.session "" s with l -> l | exception Ast.Error _ -> raise Exit in
  let sort (imports, entries, claims, bodies) s =
    match parsed s with
    | Expr _ :: _ -> (imports, entries, claims, s :: bodies)
    | Claim _ :: _ -> (imports, entries, s :: claims, bodies)
    | _ when is_import s -> (s :: imports, entries, claims, bodies)
    | _ -> (imports, s :: entries, claims, bodies)
  in
  match List.fold_left sort ([], [], [], []) (statements src) with
  | imports, entries, claims, [ body ] ->
    Some (around (List.rev imports) (List.rev entries) (claiming (List.rev_map claimed claims) body))
  | _ | (exception Exit) -> None

(* The library that exports all names of a session, but for those that it takes
   from another file: let(..., export(x)), with proofs as claims. Text that has a
   value of its own is left as it is. *)
let library_of src =
  let own (s : Ast.stmt) = match s with Bind (_, _, { node = From _; _ }) -> [] | s -> Ast.names_of_let [ s ] in
  let sort (imports, entries, claims, names) s =
    let claim c = (imports, entries, c :: claims, names) in
    match Parser.session "" s with
    | Expr { node = Call ({ node = Op ("theorem" | "assumption"); _ }, _); _ } :: _ -> claim s
    | [] | Expr _ :: _ -> raise Exit
    | Claim _ :: _ -> claim (claimed s)
    | items when is_import s -> (s :: imports, entries, claims, names @ List.concat_map own items)
    | items -> (imports, s :: entries, claims, names @ List.concat_map own items)
  in
  match List.fold_left sort ([], [], [], []) (statements src) with
  | exception (Exit | Ast.Error _) -> src
  | imports, entries, claims, names ->
    let names = List.sort_uniq compare (List.filter (( <> ) "_") names) in
    around (List.rev imports) (List.rev entries)
      (claiming (List.rev claims) ("export(" ^ String.concat ", " names ^ ")"))

(* The line of a session that takes all names of a library. *)
let taking ?(name = "Lib") path =
  let rec exports (e : Ast.t) =
    match e.node with
    | Let b -> exports b.body
    | Export names -> List.map (fun (e : Ast.t) -> match e.node with Name x -> x | _ -> assert false) names
    | _ -> failwith (path ^ " has no names")
  in
  let src = In_channel.with_open_bin (path ^ if Filename.check_suffix path ".axm" then "" else ".axm") In_channel.input_all in
  Printf.sprintf "import(\"%s\" => %s(%s))" path name (String.concat ", " (exports (Parser.file path src)))

(* The text of a file in a test: main.axm is a program, the rest are libraries. *)
let as_file name src =
  if name = "main.axm" then Option.value (file_of src) ~default:src else library_of src

(* Run src in a fresh session: the last printed expression, and the effects. *)
let run ?(files = [ ("in", "data") ]) src =
  Trial.source := src;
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

let processors () =
  let ic = Unix.open_process_in "getconf _NPROCESSORS_ONLN" in
  let n = Option.bind (In_channel.input_line ic) int_of_string_opt in
  ignore (Unix.close_process_in ic);
  max 1 (Option.value n ~default:1)

(* Runs a group in a process of its own, which writes to a file, so that the
   lines of two groups do not mix. The numbers of checks come through a pipe. *)
let start_group (name, run) =
  let file = Filename.temp_file "axm" ".out" in
  let from_child, to_parent = Unix.pipe ~cloexec:true () in
  flush_all ();
  match Unix.fork () with
  | 0 ->
    let out = Unix.openfile file [ O_WRONLY; O_TRUNC ] 0 in
    Unix.dup2 out Unix.stdout;
    Unix.dup2 out Unix.stderr;
    total := 0;
    failures := 0;
    run ();
    conclude name;
    let oc = Unix.out_channel_of_descr to_parent in
    Printf.fprintf oc "%d %d\n" !total !failures;
    close_out oc;
    exit 0
  | pid ->
    Unix.close to_parent;
    (pid, (name, file, Unix.in_channel_of_descr from_child, Unix.gettimeofday ()))

let end_group (name, file, ic, started) status =
  print_string (In_channel.with_open_bin file In_channel.input_all);
  Sys.remove file;
  let counts = In_channel.input_line ic in
  close_in ic;
  (match status, counts with
   | Unix.WEXITED 0, Some line ->
     Scanf.sscanf line "%d %d" (fun n failed ->
         total := !total + n;
         failures := !failures + failed;
         Printf.printf "%s: %d checks, %d failed, %.1f s\n" name n failed (Unix.gettimeofday () -. started))
   | _ -> check ("the group " ^ name) false (fun () -> "it did not run to its end"));
  flush stdout

(* Run the groups that the command line names, or all of them but those in
   AXM_SKIP. As many run at the same time as there are processors, in the order
   of the list. A name may stand for several groups, the parts of a slow one. *)
let groups all =
  let known name = if not (List.mem_assoc name all) then failwith ("there is no group " ^ name) in
  let words s = List.filter (( <> ) "") (String.split_on_char ' ' s) in
  let named = List.tl (Array.to_list Sys.argv) in
  let skipped = words (Option.value (Sys.getenv_opt "AXM_SKIP") ~default:"") in
  List.iter known (named @ skipped);
  let chosen (name, _) = if named = [] then not (List.mem name skipped) else List.mem name named in
  let limit = processors () in
  let rec go running waiting =
    match waiting with
    | group :: rest when List.length running < limit -> go (start_group group :: running) rest
    | _ when running = [] -> ()
    | _ ->
      let pid, status = Unix.wait () in
      end_group (List.assoc pid running) status;
      go (List.remove_assoc pid running) waiting
  in
  go [] (List.filter chosen all)

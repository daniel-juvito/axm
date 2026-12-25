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

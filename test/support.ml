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

(* Run src in a fresh session: the last printed expression, and the effects. *)
let run ?(files = [ ("in", "data") ]) src =
  let rt, trace = recorder files in
  let r = Interp.eval_source (Interp.session (Interp.create rt)) src in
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

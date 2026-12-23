(* axm file.axm   evaluate a file and run its main effect
   axm            start the REPL *)
open Axm

let os : Value.runtime =
  let attempt f = match f () with v -> Ok v | exception Sys_error m -> Error m in
  { read = Interp.read_file;
    write =
      (fun path s ->
        attempt (fun () ->
            let oc = open_out_bin path in
            Fun.protect ~finally:(fun () -> close_out_noerr oc) (fun () ->
                output_string oc s;
                flush oc)));
    log = (fun s -> attempt (fun () -> print_endline s)) }

let repl () =
  let session = Interp.session (Interp.create os) in
  print_endline "axm, Stage 1. Type :q to quit.";
  let rec loop pending =
    print_string (if pending = "" then "> " else "| ");
    match read_line () with
    | exception End_of_file -> print_newline ()
    | ":q" -> ()
    | line ->
      let src = pending ^ line ^ "\n" in
      if Lexer.incomplete src then loop src
      else begin
        (match Interp.eval_source session src with
         | Ok out -> List.iter print_endline out
         | Error msg -> print_endline ("error: " ^ msg));
        loop ""
      end
  in
  loop ""

let () =
  let failed msg = prerr_endline ("axm: " ^ msg); exit 1 in
  match Array.to_list Sys.argv with
  | [ _ ] -> repl ()
  | [ _; path ] -> (
    match Interp.run_file (Interp.create os) ~print:print_endline path with
    | Ok () -> ()
    | Error msg -> failed msg)
  | _ -> failed "usage: axm [file.axm]"

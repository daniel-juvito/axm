(* axm file.axm a b              check a file and run it, with the arguments a and b
   axm check file.axm            only check it, and give every proof to the kernel
   axm check --strict file.axm   the same, and a proof that the kernel cannot
                                 follow is an error
   axm                           start the REPL *)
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

(* False if the program is rejected. Warnings do not stop it. *)
let report (v : Check.verdict) =
  match v with
  | Passed -> true
  | Warned is ->
    List.iter (fun i -> prerr_endline ("warning: " ^ Check.message i)) is;
    true
  | Rejected i ->
    prerr_endline ("rejected: " ^ Check.message i);
    false

let repl () =
  let checker = Check.session () and session = Interp.session (Interp.create os) in
  print_endline "axm, Stage 2. Type :q to quit.";
  let rec loop pending =
    print_string (if pending = "" then "> " else "| ");
    match read_line () with
    | exception End_of_file -> print_newline ()
    | ":q" -> ()
    | line ->
      let src = pending ^ line ^ "\n" in
      if Lexer.incomplete src then loop src
      else begin
        let before = Check.save checker in
        (if report (Check.source checker src) then
           match Interp.eval_source session src with
           | Ok out -> List.iter print_endline out
           | Error msg ->
             Check.restore checker before;
             prerr_endline ("error: " ^ msg));
        loop ""
      end
  in
  loop ""

let () =
  let failed msg = prerr_endline ("axm: " ^ msg); exit 1 in
  match Array.to_list Sys.argv with
  | [ _ ] -> repl ()
  | [ _; "check"; path ] ->
    let v = Check.file ~kernel:true path in
    if not (report v) then exit 1;
    if v = Passed then print_endline "passed"
  | [ _; "check"; "--strict"; path ] ->
    let v = Check.file ~kernel:true path in
    if not (report v) then exit 1;
    (match Check.not_followed v with
     | 0 -> ()
     | n ->
       prerr_endline
         (Printf.sprintf "rejected: the kernel cannot follow %d proof%s, and --strict makes that an error" n (if n = 1 then "" else "s"));
       exit 1);
    if v = Passed then print_endline "passed"
  | _ :: path :: args -> (
    if not (report (Check.file ~args path)) then exit 1;
    match Interp.run_file ~args (Interp.create os) ~print:print_endline path with
    | Ok () -> ()
    | Error msg -> failed msg)
  | [] -> failed "usage: axm [file.axm arguments | check [--strict] file.axm]"

(* axm FILE [ARGS]   runs a program
   axm check [--strict] FILE    checks its claims and proofs with the kernel;
                                with --strict a partial proof fails *)
open Axm

let report f =
  try f () with
  | Syntax.Error (pos, msg) -> prerr_endline (Syntax.error_message pos msg); exit 1
  | Eval.Fail msg -> prerr_endline ("error: " ^ msg); exit 1
  | Eval.Stuck msg -> prerr_endline ("error: " ^ msg); exit 1
  | Stack_overflow -> prerr_endline "error: the evaluation does not stop (stack overflow)"; exit 1

let () =
  match Array.to_list Sys.argv with
  | _ :: "check" :: "--strict" :: file :: _ -> report (fun () -> exit (if Check.check_file ~strict:true file then 0 else 1))
  | _ :: "check" :: file :: _ -> report (fun () -> exit (if Check.check_file file then 0 else 1))
  | _ :: file :: args ->
    report (fun () ->
        let v = Run.load file in
        let v =
          match Eval.force v with
          | Eval.Clo _ -> Eval.apply v (Desugar.list (List.map Desugar.text args) |> Eval.eval Eval.Env.empty)
          | v -> v
        in
        if Run.is_effect v then (match Run.perform v with Ok _ -> () | Error m -> prerr_endline m; exit 1)
        else print_endline (Run.show v))
  | _ -> prerr_endline "usage: axm FILE [ARGS] | axm check [--strict] FILE"; exit 2

(* Not trusted: `axm check` finds the proofs and claims of a file, asks the
   kernel about each one, and says what it answered. *)
open Eval

type status = Proved | Assumed | Uses_assumption | Not_proved of string

let proofs : (proof * env * clo) list ref = ref []
let claims : (term * env) list ref = ref []
let status : (int, status) Hashtbl.t = Hashtbl.create 16

let () =
  hooks.on_proof <- (fun p env c -> if not (List.exists (fun (p', _, _) -> p' == p) !proofs) then proofs := !proofs @ [ (p, env, c) ]);
  hooks.on_claim <- (fun c env -> claims := !claims @ [ (c, env) ])

let theorem_of env f =
  match Env.find_opt f env with
  | Some v -> (
    match force v with
    | Clo c -> List.find_opt (fun (_, _, c') -> c'.id = c.id) !proofs
    | _ -> None
    | exception _ -> None)
  | None -> None

let rec check ((p, env, c) as entry) =
  match Hashtbl.find_opt status c.id with
  | Some (Not_proved "checking") -> Not_proved "it uses itself"
  | Some s -> s
  | None ->
    Hashtbl.replace status c.id (Not_proved "checking");
    let s =
      if p.assumed then Assumed
      else
        let deps = List.filter_map (fun s -> match Kernel.strip s with App (Var f, _) -> theorem_of env f | _ -> None) p.steps in
        let ds = List.map check deps in
        match List.find_opt (function Not_proved _ -> true | _ -> false) ds with
        | Some _ -> Not_proved "a Theorem in its steps is not proved"
        | None -> (
          let theorem f = theorem_of env f <> None in
          match Kernel.prove p env ~theorem with
          | Ok () -> if List.exists (fun s -> s <> Proved) ds then Uses_assumption else Proved
          | Error m -> Not_proved m)
    in
    ignore entry;
    Hashtbl.replace status c.id s;
    s

(* What the kernel says about every proof and claim of a file. *)
let results path =
  proofs := [];
  claims := [];
  Hashtbl.reset status;
  ignore (Run.load path);
  let ps = List.map (fun ((p, _, _) as e) -> (p.name, p.where, check e)) !proofs in
  let cs =
    List.map
      (fun (c, env) ->
        let w = match c with Loc (w, _) -> w | _ -> "" in
        let r =
          match force (eval env c) with
          | Clo k -> (
            match List.find_opt (fun (_, _, k') -> k'.id = k.id) !proofs with
            | Some e -> check e
            | None -> Not_proved "a function is no claim")
          | _ -> (match Kernel.run (fun () -> eval env c) with Ok () -> Proved | Error m -> Not_proved m)
          | exception Fail m -> Not_proved m
        in
        ("claim", w, r))
      !claims
  in
  ps @ cs

let check_file path =
  let rs = results path in
  List.iter
    (fun (name, where, s) ->
      match s with
      | Proved -> Printf.printf "proved   %s\n" name
      | Assumed -> Printf.printf "assumed  %s\n" name
      | Uses_assumption -> Printf.printf "proved   %s, from assumptions\n" name
      | Not_proved m -> Printf.printf "NOT proved  %s (%s): %s\n" name where m)
    rs;
  List.for_all (fun (_, _, s) -> match s with Not_proved _ -> false | _ -> true) rs

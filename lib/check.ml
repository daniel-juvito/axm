(* Not trusted: `axm check` finds the proofs and claims of a file, asks the
   kernel about each one, and says what it answered. It also decides the order
   in which Theorems may use each other: never in a circle, except that a proof
   may use itself where its measure is smaller, which the kernel checks. *)
open Eval

type status = Proved | Assumed | Uses_assumption | Partial of string | Not_proved of string

let proofs : (proof * env * clo) list ref = ref []
let claims : (term * env) list ref = ref []
let status : (int, status) Hashtbl.t = Hashtbl.create 16
let available : Kernel.stopper list ref = ref []  (* Theorems R(f(x)) that are proved, and total *)

let () =
  (* a proof in a function is another one each time that the function is called *)
  hooks.on_proof <- (fun p env c -> proofs := !proofs @ [ (p, env, c) ]);
  hooks.on_claim <- (fun c env -> claims := !claims @ [ (c, env) ])

let theorem_of env f =
  match Env.find_opt f env with
  | Some v -> (
    match force v with
    | Clo c -> List.find_opt (fun (_, _, c') -> c'.id = c.id) !proofs
    | _ -> None
    | exception _ -> None)
  | None -> None

let partial notes = Partial (String.concat "; " notes)

let rec check ((p, env, c) as entry) =
  match Hashtbl.find_opt status c.id with
  | Some (Not_proved "checking") -> Not_proved "it uses itself"
  | Some s -> s
  | None ->
    Hashtbl.replace status c.id (Not_proved "checking");
    let s =
      if p.assumed then Assumed
      else
        let deps = List.filter_map (theorem_of env) (List.concat_map Kernel.theorems p.steps) in
        let deps = List.filter (fun (_, _, c') -> c'.id <> c.id) deps in
        let ds = List.map check deps in
        match List.find_opt (function Not_proved _ -> true | _ -> false) ds with
        | Some _ -> Not_proved "a Theorem in its steps is not proved"
        | None -> (
          let theorem f = Option.map (fun (p, e, _) -> (p, e)) (theorem_of env f) in
          match Kernel.prove p env c ~theorem ~stops:!available with
          | Ok (_ :: _ as notes) -> partial notes
          | Ok [] when List.exists (function Partial _ -> true | _ -> false) ds -> Partial "a Theorem in its steps is partial"
          | Ok [] -> if List.exists (fun s -> s <> Proved) ds then Uses_assumption else Proved
          | Error m -> Not_proved m)
    in
    ignore entry;
    Hashtbl.replace status c.id s;
    s

(* The Theorems R(f(x)) that are total, found in rounds: each round may use
   those of the rounds before it, and never itself but by its measure. *)
let find_stoppers () =
  let candidates =
    List.filter_map (fun ((p, env, c) as e) -> if p.assumed then None else Option.map (fun s -> (e, s)) (Kernel.stopper_of p env c ~self:false)) !proofs
  in
  available := [];
  let rec round () =
    Hashtbl.reset status;
    let pending = List.filter (fun (_, s) -> not (List.memq s !available)) candidates in
    let fresh = List.filter (fun (e, _) -> check e = Proved) pending in
    if fresh <> [] then begin
      available := !available @ List.map snd fresh;
      round ()
    end
  in
  round ();
  Hashtbl.reset status

(* What the kernel says about every proof and claim of a file, and of the files
   that it imports; with [only], about the proofs at these places, and the ones
   that they use. *)
let results ?(only = fun _ -> true) path =
  proofs := [];
  claims := [];
  Hashtbl.reset status;
  available := [];
  Hashtbl.reset Run.files;  (* a file that another check loaded is read again, for its proofs *)
  ignore (Run.load path);
  find_stoppers ();
  let ps = List.filter_map (fun ((p, _, _) as e) -> if only p.where then Some (p.name, p.where, check e) else None) !proofs in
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
          | _ -> (
            let stops = !available in
            match Kernel.run (fun () -> Kernel.stoppers := stops; eval env c) with
            | Ok [] -> Proved
            | Ok notes -> partial notes
            | Error m -> Not_proved m)
          | exception Fail m -> Not_proved m
        in
        ("claim", w, r))
      !claims
  in
  ps @ cs

(* With [strict], a partial proof fails too. *)
let check_file ?(strict = false) path =
  let rs = results path in
  List.iter
    (fun (name, where, s) ->
      match s with
      | Proved -> Printf.printf "proved   %s\n" name
      | Assumed -> Printf.printf "assumed  %s\n" name
      | Uses_assumption -> Printf.printf "proved   %s, from assumptions\n" name
      | Partial m -> Printf.printf "partial  %s (%s): proved only where calls stop; %s\n" name where m
      | Not_proved m -> Printf.printf "NOT proved  %s (%s): %s\n" name where m)
    rs;
  List.for_all (fun (_, _, s) -> match s with Not_proved _ -> false | Partial _ -> not strict | _ -> true) rs

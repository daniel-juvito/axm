(* Gives the kernel every law that counts as proven while the tests run. It runs
   the law itself, and only the reasons why a case cannot be come from the
   prover. What the kernel cannot follow yet is counted, by the reason. *)

open Axm
include Proven

let shown = ref 0 and time = ref 0. and wrong = ref []
(* With AXM_WHY="a list", the programs with such a law are printed, and with
   AXM_WHY=all those with any law that is not checked. *)
let not_shown : (string, int) Hashtbl.t = Hashtbl.create 16

(* ---- changed laws ---- *)

let random = Random.State.make [| 91 |]
let changed = ref 0 and still_true = ref 0

(* The law with one number, one Boolean or one operation in it changed *)
let change (law : Ast.t) =
  let other = function
    | "<" -> ">" | ">" -> "<" | "=" -> "≠" | "≠" -> "=" | "and" -> "or" | "or" -> "and" | "+" -> "*" | "*" -> "+" | "-" -> "+"
    | "div" -> "mod" | "mod" -> "div" | "Number" -> "Integer" | "Integer" -> "Number" | x -> x
  in
  let places = ref 0 and at = ref (-1) in
  let here () = incr places; !places - 1 = !at in
  let rec go (e : Ast.t) =
    let all = List.map go in
    let node : Ast.node =
      match e.node with
      | Num q when here () -> Num (Q.add q (if Random.State.bool random then Q.one else Q.minus_one))
      | Bool b when here () -> Bool (not b)
      | Op x when other x <> x && here () -> Op (other x)
      | Name x when other x <> x && here () -> Name (other x)
      | Paren e -> Paren (go e)
      | Infix (n, e) -> Infix (n, go e)
      | Defers (xs, e) -> Defers (xs, go e)
      | Call (f, es) -> let f = go f in Call (f, all es)
      | Tuple es -> Tuple (all es)
      | List es -> List (all es)
      | Fn (ps, body) -> Fn (ps, go body)
      | Get (a, b) -> let a = go a in Get (a, go b)
      | Map { pairs; default } ->
        let pairs = List.map (fun (k, v) -> (k, go v)) pairs in
        Map { pairs; default = Option.map go default }
      | n -> n
    in
    { e with node }
  in
  ignore (go law);
  if !places = 0 then None
  else begin
    at := Random.State.int random !places;
    places := 0;
    Some (go law)
  end

(* What the kernel says of a changed law is compared with what running it gives. *)
let try_changed : 'f. 'f Subtype.world -> 'f -> 'f -> unit =
  fun w a b ->
  match w.code b with
  | None -> ()
  | Some (params, body, _) ->
    match Option.bind (change body) (fun body -> w.derive b params body []) with
    | None -> ()
    | Some b ->
      incr changed;
      if Proven.check w a b = Ok () then begin
        incr still_true;
        let is_false v =
          Subtype.total := Subtype.max_total - Trial.per_question;
          Subtype.holds w a v = Some true && match w.answer b v with `Bool true | `Unknown -> false | _ -> true
        in
        (* The recursion for a large number can be too deep for the interpreter. *)
        let rec is_small = function
          | Value.Num q -> Q.lt (Q.abs q) (Q.of_int 10_000)
          | Tuple vs -> List.for_all is_small vs
          | _ -> true
        in
        match List.find_opt is_false (List.filter is_small (Trial.sampled w a)) with
        | Some v ->
          wrong := Printf.sprintf "the kernel accepts a law that is false for %s, changed from one in:\n%s" (Structure.describe v) !Trial.source :: !wrong
        | None -> ()
      end

let last_lines source =
  let lines = List.filter (( <> ) "") (List.map String.trim (String.split_on_char '\n' source)) in
  let n = List.length lines in
  String.concat " | " (List.filteri (fun i _ -> i >= n - 3) lines)

let law : 'f. 'f Subtype.world -> 'f -> 'f -> unit =
  fun w a b ->
  let start = Sys.time () in
  (match Proven.check w a b with
   | Ok () ->
     incr shown; if !shown mod 3 = 0 then try_changed w a b
   | Error why ->
     if String.starts_with ~prefix:"a wrong reason" why then wrong := (why ^ ", in:\n" ^ !Trial.source) :: !wrong;
     if List.mem (Sys.getenv_opt "AXM_WHY") [ Some why; Some "all" ] then Printf.printf "%s, in: %s\n" why (last_lines !Trial.source);
     Trial.count not_shown why
   );
  time := !time +. (Sys.time () -. start)

(* ---- refuted laws ---- *)

(* Every law for which the prover finds a counterexample is false, so the kernel
   must not accept it. Each of them is a test that the kernel says no. *)
let refuted_laws = ref 0 and accepted = ref 0 and refuted_time = ref 0.

let refuted : 'f. 'f Subtype.world -> 'f -> 'f -> Value.t -> unit =
  fun w a b v ->
  let start = Sys.time () in
  incr refuted_laws;
  (match Proven.check w a b with
   | Ok () ->
     incr accepted;
     wrong := Printf.sprintf "the kernel accepts a law that the prover refuted with %s, in:\n%s" (Structure.describe v) !Trial.source :: !wrong
   | Error _ | exception Stack_overflow -> ());
  refuted_time := !refuted_time +. (Sys.time () -. start)

(* One test asks about a million small types in the same program. *)
let per_program = 1_000
let program = ref "" and asked = ref 0

let is_early () =
  if !program != !Trial.source then begin
    program := !Trial.source;
    asked := 0
  end;
  incr asked;
  !asked <= per_program

let start () =
  Trial.start ();
  match !Subtype.trial with
  | None -> ()
  | Some t ->
    let about_types w about parts a b is_false =
      t.about_types w about parts a b is_false;
      if is_early () then law w a b
    and law w a b =
      t.law w a b;
      if not !Trial.again && is_early () then law w a b
    in
    Subtype.trial := Some { t with theorem; about_types; law; refuted }

let report suite =
  let missing = Hashtbl.fold (fun k n l -> (n, k) :: l) not_shown [] |> List.sort (Fun.flip compare) in
  let count = List.fold_left (fun a (n, _) -> a + n) 0 missing in
  if !shown + count + !refuted_laws > 0 then
    Printf.printf "%s: %d laws checked by the kernel in %.1f s, %d not yet%s; %d changed laws, %d of them still true; %d refuted laws in %.1f s, %d accepted\n" suite !shown !time count
      (if missing = [] then "" else ": " ^ String.concat ", " (List.map (fun (n, k) -> Printf.sprintf "%d %s" n k) missing))
      !changed !still_true !refuted_laws !refuted_time !accepted

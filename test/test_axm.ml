(* The tests of axm: the core rules, the fast forms against their derived
   definitions, the kernel, and the examples. *)
open Axm

let failed = ref 0
let count = ref 0

let fail name fmt = Printf.ksprintf (fun s -> incr failed; Printf.printf "FAIL %s: %s\n" name s) fmt

let contains s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let result src =
  match Run.show (Run.eval_text src) with
  | s -> s
  | exception Eval.Fail m -> "error: " ^ m
  | exception Eval.Stuck m -> "error: " ^ m
  | exception Syntax.Error (_, m) -> "error: " ^ m

(* [want] is the value as it is shown, or "error: ..." with a part of the message. *)
let case (src, want) =
  incr count;
  let got = result src in
  let ok = if String.length want > 7 && String.sub want 0 7 = "error: " then contains got (String.sub want 7 (String.length want - 7)) else got = want in
  if not ok then fail src "got %s, expected %s" got want

let core =
  [ (* a call takes one value; a seed is the first argument (D21) *)
    ("1(+, 2, 3)", "6"); ("1(+, 2)(*, 3)", "9"); ("1(+)", "1"); ("1(neg)", "-1"); ("3(neg)(abs)", "3");
    ("1(<, 2, 3)", "true"); ("(1, 2)(size)", "2"); ("+(1, 2)", "3"); ("+((1, 2))", "3");
    (* infix (D16) *)
    ("1 + (2 * 3)", "7"); ("1 + 2 * 3", "error: needs brackets"); ("8 - 3 - 2", "3"); ("1 + 2 + 3", "6");
    ("1 < 2 < 3", "true"); ("2 < 1 < 3", "false"); ("3 > 2 > 1", "true"); ("1 = 1 = 1", "true");
    ("1 ≠ 2 ≠ 1", "false"); ("1 /= 2", "true"); ("2 * 3(+, 1)", "8");
    (* numbers are exact, and division is Euclidean *)
    ("0.1(+, 0.2)", "0.3"); ("1 / 3", "1/3"); ("divmod(-7, 2)", "(-4, 1)"); ("divmod(7, -2)", "(-3, 1)");
    ("mod(-1, 5)", "4"); ("floor(-3.5)", "-4"); ("1 / 0", "error: division by zero"); ("max(1, 3, 2)", "3");
    ("Integer(2.5)", "false"); ("Integer(-3)", "true"); ("Natural(-1)", "false"); ("Integer('a')", "false");
    (* pairs, tuples and lists *)
    ("let(p: (1: 2), at(p, 1))", "2"); ("1: 2: 3", "error: not a pair"); ("[1, 2] = (1, (2, ()))", "true"); ("(1, ()) = [1]", "true");
    ("[1, 2] ++ [3]", "[1, 2, 3]"); ("len([1, 2, 3])", "3"); ("\"ab\" = ['a', 'b']", "true"); ("\"a\\tb\"", "\"a\\tb\"");
    ("head(tail([1, 2]))", "2"); ("len(range(0, 100000))", "100000");
    (* let: names see each other, each value once, before the body *)
    ("let(x: 2, y: x(+, 1), x(*, y))", "6"); ("let(fact: fn(n, if(n = 0, 1, n * fact(n - 1))), fact(20))", "2432902008176640000");
    ("let(even: fn(n, if(n = 0, true, odd(n - 1))), odd: fn(n, if(n = 0, false, even(n - 1))), even(10))", "true");
    ("let(x: x + 1, x)", "error: circular"); ("let(x: 1, x: 2, x)", "error: bound twice"); ("let((q, r): divmod(27, 10), q + r)", "9");
    ("let(loop: fn(n, if(n = 0, 0, loop(n - 1))), loop(1000000))", "0");
    (* defer: waits, is computed once, and is forced where it is used *)
    ("let(d: defer(1 + 2), d + 1)", "4"); ("let(xs: (1, defer(xs)), at(at(xs, 1), 0))", "1");
    ("let(f: fn((a, defer(b)), if(a, 1, b)), f(true, 1 / 0))", "1"); ("and(false, 1 / 0)", "false"); ("or(true, 1 / 0)", "true");
    ("and(true, true, false)", "false"); ("and(true, true, true)", "true");
    (* if is the eliminator of Bool *)
    ("1(1, 2)", "error: a seed takes an operation"); ("1((1, 2), 3)", "error: a seed takes an operation");
    ("proof((f: Number, l: proof(a: Number, f(a) = 1, l(0))), f(0) = 1)", "error: without steps");
    ("proof((f: Number, l: assumption(a: Number, f(a) = 1)), f(0) = 1)", "error: without steps");
    ("if(true, 1, 1 / 0)", "1"); ("if(5, true, true)", "error: if needs a Bool");
    (* maps and sets *)
    ("{1, 2}(5)", "false"); ("{1, 2}(2)", "true"); ("map(1: 2)(3)", "error: not a key"); ("map(0: 1, _: 9)(5)", "9");
    ("get(map(\"a\": 1), \"a\")", "1"); ("map(1: 1, 1: 2)", "error: twice"); ("map(1: 1 / 0)(2 - 1)(+, 0)", "error: division by zero");
    ("map(1: 1 / 0, 2: 5)(2)", "5"); ("map(\"a\": 1) = map(\"a\": 1)", "true"); ("{1, 2} = {2, 1}", "true"); ("map(1: 2) = {1}", "false");
    (* = compares; two functions cannot be compared *)
    ("fn(x, x) = fn(x, x)", "error: cannot be compared"); ("(1, 'a') = (1, 'a')", "true"); ("1 = 'a'", "false");
    (* characters *)
    ("char(code('a') + 1)", "'b'"); ("char(55296)", "error: not the code"); ("code(char(1114111))", "1114111");
    (* a library: export gives a Theory, a pair of the names and the theorems *)
    ("at(let(x: 1, export(x)), 0)(\"x\")", "1"); ("let(t: proof(n: Natural, n = n), len(at(let(u: 1, export(u)), 1)))", "1");
    (* effects are data *)
    ("log(\"hi\")", "map(\"log\": \"hi\")"); ("_", "error: pattern") ]

let () =
  List.iter case core;
  (* the fast forms against the derived definitions *)
  incr count;
  (match Run.show (Run.load "differential.axm") with
   | "()" -> ()
   | s -> fail "differential" "these cases differ: %s" s
   | exception Eval.Fail m -> fail "differential" "%s" m);
  (* the kernel *)
  (* [want]: `Proved (total), `Partial, or `Refuted (not proved), for what is written in the file itself *)
  let kernel file want =
    List.iter
      (fun (name, _, s) ->
        incr count;
        let want = if want <> `Proved && String.length name > 6 && String.sub name 0 6 = "total_" then `Proved else want in
        match s, want with
        | (Check.Proved | Check.Assumed | Check.Uses_assumption), `Proved | Check.Partial _, `Partial | Check.Not_proved _, `Refuted -> ()
        | Check.Not_proved m, _ -> fail file "%s is not proved: %s" name m
        | Check.Partial m, _ -> fail file "%s is partial: %s" name m
        | _, _ -> fail file "%s is proved, but it must not be" name)
      (let here where = want <> `Refuted || contains where (Filename.basename file) in
       List.filter (fun (_, where, _) -> here where) (Check.results ~only:here file))
  in
  kernel "kernel/proved.axm" `Proved;
  kernel "kernel/partial.axm" `Partial;
  kernel "kernel/refuted.axm" `Refuted;
  kernel "kernel/refuted_kinds.axm" `Refuted;
  kernel "kernel/structures_refuted.axm" `Refuted;
  kernel "kernel/quotient_refuted.axm" `Refuted;
  kernel "kernel/refuted_products.axm" `Refuted;
  kernel "kernel/real_refuted.axm" `Refuted;
  kernel "kernel/refuted_laws.axm" `Refuted;
  kernel "kernel/real_laws_refuted.axm" `Refuted;
  kernel "kernel/real_inverse_refuted.axm" `Refuted;
  kernel "kernel/real_sqrt_refuted.axm" `Refuted;
  kernel "kernel/real_exp_refuted.axm" `Refuted;
  kernel "kernel/real_complete_refuted.axm" `Refuted;
  kernel "kernel/pi_refuted.axm" `Refuted;
  kernel "kernel/real_sin_refuted.axm" `Refuted;
  kernel "kernel/cos_pi_refuted.axm" `Refuted;
  incr count;
  (match Check.results "kernel/instances.axm" with
   | [ (_, _, Check.Proved); (_, _, Check.Not_proved _) ] -> ()
   | _ -> fail "kernel/instances.axm" "the first is proved and the second is not");
  (* every example runs, and its proofs pass, and are total *)
  let dir = "../examples" in
  Array.iter
    (fun f ->
      if Filename.check_suffix f ".axm" then begin
        incr count;
        let path = Filename.concat dir f in
        match Check.results path with
        | rs -> List.iter (fun (n, _, s) -> match s with Check.Not_proved m | Check.Partial m -> fail path "%s: %s" n m | _ -> ()) rs
        | exception Eval.Fail m -> fail path "%s" m
        | exception Syntax.Error (pos, m) -> fail path "%s" (Syntax.error_message pos m)
      end)
    (Sys.readdir dir);
  Printf.printf "%d checks, %d failed\n" !count !failed;
  if !failed > 0 then exit 1

(* The checker's three answers, each compared with a real run.

   A rejected program must fail in the interpreter, with the same error in the
   same place. A program that gets a warning must still run. Every program in
   the other two suites is checked for the first property too: see
   Support.agree. *)
open Axm
open Support

let prelude = {|Any    => fn(_, true)
Even   => fn(x, and(Number(x), =(mod(x,2), 0)))
Unit   => fn(x, not(≠(x, ())))
Maybe  => fn(a, fn(m, and(Tagged(m), match(map(("nothing", Unit), ("just", a), (_, fn(_, false))), m))))
Effect => fn(a, fn(m, and(Tagged(m), match(map(("err", String), ("ok", a), ("deferred", fn(_, true)), (_, fn(_, false))), m))))
M      => map(("double", fn(x, x(*, 2))), ("inc", fn(x, x(+, 1))))
fact   => fn(n, get(map((0, 1), (_, n(*, fact(n(-, 1))))), n))
count  => fn(n, if(=(n, 0), "done", count(pred(n))))
nat    => cat([0], defer(lmap(succ, nat)))
|}

(* Each group runs in its own process, and needs its own file. *)
let temp =
  lazy
    (let file = Filename.temp_file "axm" ".axm" in
     at_exit (fun () -> Sys.remove file);
     file)

let verdict_of src =
  let oc = open_out_bin (Lazy.force temp) in
  output_string oc (as_file "main.axm" src);
  close_out oc;
  Check.file ~args:[] (Lazy.force temp)

(* Check and run a program, written as a session. With one expression it is
   also a file. The checker never sees what the files contain. *)
let both ?(files = [ ("in", "data") ]) src =
  Trial.source := src;
  let rt, trace = recorder files in
  match file_of src with
  | Some file ->
    let verdict = verdict_of file in
    let out = ref [] in
    let r = Interp.run_file (Interp.create rt) ~print:(fun s -> out := s :: !out) (Lazy.force temp) in
    (verdict, Result.map (fun () -> String.concat ";" (List.rev !out)) r, trace ())
  | None ->
    let verdict = Check.source (Check.session ()) src in
    let r = Interp.eval_source (Interp.session (Interp.create rt)) src in
    (verdict, Result.map (String.concat ";") r, trace ())

let shown (v : Check.verdict) =
  match v with
  | Passed -> "passed"
  | Warned is -> "warned: " ^ String.concat " | " (List.map Check.message is)
  | Rejected i -> "rejected: " ^ Check.message i

(* Is it a proof with a gap, and not one with a counterexample? *)
let is_gap (i : Check.issue) = contains i.text "this proof has a gap"

let rejected ?files src want =
  let v, r, trace = both ?files (prelude ^ "\n" ^ src) in
  let ok =
    match v, r with
    | Rejected i, Error m ->
      contains i.text want && same_error i m
    | _ -> false
  in
  check ("rejected: " ^ src) ok (fun () ->
      Printf.sprintf "%s\n     interpreter: %s [%s]" (shown v) (show r) trace)

let warned ?files src want result =
  let v, r, _ = both ?files (prelude ^ "\n" ^ src) in
  let ok =
    match v with
    | Warned is -> List.exists (fun (i : Check.issue) -> contains i.text want) is && r = Ok result
    | _ -> false
  in
  check ("warned: " ^ src) ok (fun () -> shown v ^ "\n     interpreter: " ^ show r)

let passed ?files src result =
  let v, r, _ = both ?files (prelude ^ "\n" ^ src) in
  check ("passed: " ^ src) (v = Passed && r = Ok result) (fun () ->
      shown v ^ "\n     interpreter: " ^ show r)

(* A law that the program uses has to be proven, by the checker or by the
   program (issue 99). *)
let obligations () =
  let defs =
    "S => diff(Number, {-1})\nNonZero => diff(Number, {0})\nop => fn((x, y), x + y + (x * y))\n\
     total => on(Group, fn((T, f, e), fn(xs, fold(f, e, xs))))\n"
  and closed =
    "product => proof((a => NonZero, b => NonZero), (a * b) ≠ 0)\n\
     closed => proof((x => S, y => S), op(x, y) ≠ -1, product(x + 1, y + 1))\n"
  in
  let gap = ": the operation stays in the set" in
  let both_ways src want why =
    passed (defs ^ closed ^ src) want;
    rejected (defs ^ src) why
  in
  both_ways "claim(Group(S, op, 0), op(1, 2, 3))" "23" ("the claim Group is not proven" ^ gap);
  both_ways "claim(Group(S, op, 0))\nop(1, 2, 3)" "23" ("the claim Group is not proven" ^ gap);
  both_ways "claim(Monoid(S, op, 0), sum(op, [1, 2, 3]))" "23" ("the claim Monoid is not proven" ^ gap);
  both_ways "total(S, op, 0)([1, 2, 3])" "23" ("is not proven to be in the domain Group" ^ gap);
  both_ways "inverse(S, op, 0)(1)" "-1/2" ("is not proven to be in the domain Group" ^ gap);
  (* A theorem proves only what it says, and nothing that is false. *)
  rejected (defs ^ closed ^ "claim(Group(Number, op, 0), 1)") "the claim Group is false";
  rejected (defs ^ closed ^ "claim(Group(S, op, 1), 1)") "the claim Group is false";
  rejected (defs ^ "one => proof((x => S), op(x, 0) ≠ -1)\nclaim(Group(S, op, 0), 1)") ("the claim Group is not proven" ^ gap);
  (* Names come before claims. *)
  passed (defs ^ "claim(Group(S, op, 0))\n" ^ closed ^ "op(1, 2, 3)") "23";
  rejected (defs ^ "claim(Group(S, op, 0), let(" ^ String.concat ", " (List.filter (( <> ) "") (String.split_on_char '\n' closed)) ^ ", op(1, 2, 3)))")
    ("the claim Group is not proven" ^ gap);
  (* What the program gives to `proof` is still named there. *)
  rejected (defs ^ closed ^ "proof((), Group(S, op, 0))") "this proof has a gap";
  passed (defs ^ closed ^ "proof((), Group(S, op, 0), closed)") "Theorem";
  (* The values that are folded *)
  rejected (defs ^ closed ^ "claim(Group(S, op, 0))\nop(1, -1, 3)") "3 arguments are folded, but they are not in the type of the claim";
  rejected (defs ^ closed ^ "claim(Group(S, op, 0))\nsum(op, [1, -1])") "the elements are not in the type of the claim";
  let nat = "Nat => fn(x, and(Integer(x), not(x < 0)))\nadd => fn((x, y), x + y)\n" in
  passed (nat ^ "claim(Monoid(Nat, add, 0), add(1, 2, 3))") "6";
  rejected (nat ^ "claim(Monoid(Nat, add, 0), add(1, -2, 3))") "they are not in the type of the claim";
  (* The relation of a quotient, and the function that is lifted *)
  rejected "r => fn((a, b), (1 / a) = (1 / b))\nNumber / r" "";
  let classes = "cong => fn((a, b), ((a - b) mod 4) = 0)\nZ4 => Integer / cong\nslow => fn(n, if(n = 0, 0, slow(n - 1)))\n" in
  rejected (classes ^ "lift(Z4, fn(x, slow(abs(x))))(class(Z4)(3))") "`lift`: it is not proven that this function gives the same result for equal classes";
  passed (classes ^ "lift(Z4, fn(x, x mod 2))(class(Z4)(3))") "1";
  (* Known only when it runs: a warning, and an error when it gets there. *)
  let later body = Printf.sprintf "async(read(\"in\"), fn(s, log(%s)))" body in
  warned (defs ^ closed ^ "claim(Group(S, op, 0))\n" ^ later "op(len(s) - 1, 2, 3)") "they are not proven to be in the type of the claim" "";
  passed (defs ^ closed ^ "claim(Group(S, op, 0))\n" ^ later "op(len(s), 2, 3)") "";
  (* A division is still a warning: that is about a value, and no law. *)
  warned (later "1 / len(s)") "" ""

(* Laws that are proven before, also when there are many of them (issue 98). *)
let many_laws () =
  let nat = "Nat => fn(n, and(Integer(n), not(n < 0)))\n" in
  let sums = "sum_to => fn(n, if(n = 0, 0, n + sum_to(n - 1)))\nsums => proof(n => Nat, sum_to(n) = ((n * (n + 1)) / 2))\n"
  and cubes = "cubes => fn(n, if(n = 0, 0, (n * n * n) + cubes(n - 1)))\nproof(n => Nat, cubes(n) = (sum_to(n) * sum_to(n)))" in
  let others n =
    String.concat ""
      (List.init n (fun i ->
           Printf.sprintf "f%d => fn(n, if(n = 0, 0, %d + f%d(n - 1)))\np%d => proof(n => Nat, f%d(n) = (%d * n))\n" i (i + 1) i i i (i + 1)))
  in
  rejected (nat ^ "sum_to => fn(n, if(n = 0, 0, n + sum_to(n - 1)))\n" ^ cubes) "this proof has a gap";
  List.iter (fun n -> passed (nat ^ sums ^ others n ^ cubes) "Theorem") [ 0; 19; 20; 60 ];
  (* The laws of a structure that is claimed, or that a proof is about *)
  let lists =
    "Nums => List(Number)\napp => fn((xs, ys), if(xs = [], ys, [head(xs)] ++ app(tail(xs), ys)))\n\
     rev => fn(xs, if(xs = [], [], app(rev(tail(xs)), [head(xs)])))\n"
  and same = "proof(xs => Nums, app(rev(xs), []) = rev(xs))" in
  rejected (lists ^ same) "this proof has a gap";
  passed (lists ^ "claim(Monoid(Nums, app, []))\n" ^ same) "Theorem";
  passed (lists ^ "claim(Monoid(Nums, app, []), " ^ same ^ ")") "Theorem";
  passed (lists ^ "monoid => proof((), Monoid(Nums, app, []))\n" ^ same) "Theorem";
  (* What is built in does what a definition with recursion says. *)
  let numbers = "Nums => List(Number)\n" in
  List.iter
    (fun (f, law) -> passed (numbers ^ "f => " ^ f ^ "\nproof(" ^ law ^ ")") "Theorem")
    [ ("fn((xs, ys), if(xs = [], ys, [head(xs)] ++ f(tail(xs), ys)))", "(xs => Nums, ys => Nums), f(xs, ys) = (xs ++ ys)");
      ("fn(xs, if(xs = [], 0, 1 + f(tail(xs))))", "xs => Nums, f(xs) = len(xs)");
      ("fn(xs, if(xs = [], [], if(head(xs) > 0, [head(xs)] ++ f(tail(xs)), f(tail(xs)))))", "xs => Nums, f(xs) = filter(fn(x, x > 0), xs)") ];
  rejected (numbers ^ "f => fn((xs, ys), if(xs = [], ys, f(tail(xs), [head(xs)] ++ ys)))\nproof((xs => Nums, ys => Nums), f(xs, ys) = (xs ++ ys))")
    "the law does not hold for";
  (* A law about something else does not get in the way. *)
  let rev = "Nums => List(Number)\nrev => fn(xs, if(xs = [], [], rev(tail(xs)) ++ [head(xs)]))\n"
  and cat = "cats => proof((xs => Nums, ys => Nums), rev(xs ++ ys) = (rev(ys) ++ rev(xs)))\n"
  and length = "length => proof(xs => Nums, len(rev(xs)) = len(xs))\n" in
  List.iter (fun laws -> passed (rev ^ laws ^ "proof(xs => Nums, rev(rev(xs)) = xs)") "Theorem") [ cat; cat ^ length; length ^ cat ];
  passed (rev ^ length ^ "proof(xs => Nums, rev(rev(xs)) = xs)") "Theorem";
  rejected (rev ^ "proof(xs => Nums, rev(rev(xs)) = xs)") "this proof has a gap";
  (* A question is not a claim: what a program gives does not depend on it. *)
  rejected (lists ^ "is => Monoid(Nums, app, [])\n(is, " ^ same ^ ")") "this proof has a gap"

let fixtures () =
  (* The line between rejected and warned: the bad value is never looked up,
     so the program works. *)
  warned {|map((1, "one"), (2, 1(+, true)))(1)|} "`+` expects Number, got Boolean true" {|"one"|};
  rejected {|map((1, "one"), (2, 1(+, true)))(2)|} "`+` expects Number, got Boolean true";

  passed "" "";
  (* A recursive call in the first branch does not make an `if` a set. *)
  passed "f => fn((p, xs), if(p(xs), cat([1], f(p, xs)), []))" "";
  passed "f => fn((p, n), if(p(n), 1(+, f(p, n(-, 1))), 0))\nf(fn(x, x(>, 0)), 3)" "3";
  warned "f => fn(n, if(=(n, 0), true, snd(if(5, f(n(-, 1)), true), true)))\nasync(read(\"in\"), fn(s, log(f(len(s)))))"
    "" "";
  passed "f => fn(x, if(x(>, 3), f(x(-, 1)), true))\nf(9)" "true";
  (* Operators and argument counts *)
  rejected "1(+, true)" "`+` expects Number, got Boolean true";
  rejected {|1(<, "a")|} "`<` is not defined for Number 1 and List \"a\"";
  rejected "x => 1\ny => x(cat, [2])" "`cat` expects a List";
  rejected "and(true, 1)" "`and` expects Boolean";
  rejected "M(\"double\")(1, 2)(+, true)" "`*` expects Number";
  rejected "fn((a, b), a)(1, 2, 3)" "takes 2 argument(s), got 3";
  rejected ".(swap, neg)(3)" "`swap` takes 2 argument(s), got 1";
  rejected "1(2)" "is a value";
  rejected "1(/, 0)" "division by zero";
  rejected "head([])" "of an empty list";
  rejected "sum(-, [1])" "`sum` needs a monoid";
  passed "fst(divmod(7, 2))" "3";
  passed "and(false, 1(+, true))" "false";
  (* `=` gives a Boolean, also for values that are not known. *)
  passed "same => fn((x, y), if(=(x, y), 1, 2))\nsame(1, 3)" "2";
  passed "one => fn(x, and(=(x), =()))\none(false)" "true";
  passed "async(read(\"in\"), fn(s, log(show(and(=(head(cat(s, \"x\")), 'd'), true)))))" "";
  rejected "=(1, 2)(+, 1)" "`+` expects Number, got Boolean false";
  rejected "=(_, 10)" "`_` is not a value";
  passed "if(true, 1, 1(+, true))" "1";
  passed "+(head([1, true]), 1)" "2";

  (* Maps, tags and modules *)
  rejected "get(map((1, 2)), 3)" "key 3 is not in the domain";
  rejected "map((1, 2), (1, 3))" "key 1 is bound twice";
  rejected "M(\"dbl\")" "key \"dbl\" is not in the domain";
  passed "M(\"double\")(4)" "8";
  rejected "M(triple)" "`triple` is not bound";
  rejected {|match(map(("ok", neg)), err("no"))|} "key \"err\" is not in the domain";
  rejected "match(map((\"ok\", neg)), 1)" "expected a tagged value";
  rejected "claim(sub(set(\"double\", \"triple\"), domain(M)))" "unification of false and true fails";
  rejected "claim(=(1(+, 1), 3))" "unification of 2 and 3 fails";
  rejected "import(\"no such module\" => M, 1)" "cannot load module";
  passed "match(map((\"ok\", neg)), ok(1))" "-1";

  (* A bare name is a variable, and a key that is a text has quotes. *)
  passed "let(m => map(\"k\" => 1, \"x\" => 2), f => fn(k, m(k)), f(\"x\"))" "2";
  passed "let(k => \"x\", map(k => 1))" "map((\"x\", 1))";
  passed "let(m => map(\"ab\" => 1), m(cat(\"a\", \"b\")))" "1";
  passed "map(cat(\"a\", \"b\") => 1) = map(\"ab\" => 1)" "true";
  passed "map(\"ab\" => 1)(['a', 'b'])" "1";
  passed "force(defer(3)(\"deferred\"))" "3";
  passed "force(defer(3)(cat(\"defer\", \"red\")))" "3";
  passed "tag(ok(1)) = \"ok\"" "true";
  passed "ok(true) = {\"ok\"}" "true";
  passed "sub({\"a\"}, {\"a\", \"b\"})" "true";
  passed "sub({\"a\", \"c\"}, {\"a\", \"b\"})" "false";
  passed "sub({\"a\", \"b\"}, String)" "true";
  passed "claim(proof(x => {\"a\", \"b\"}, len(x) = 1), 1)" "1";
  rejected "claim(proof(x => {\"a\", \"bc\"}, len(x) = 1), 1)" "the law does not hold";
  rejected "map(double => 1)(\"double\")" "`double` is not bound; a key that is a text needs quotes, as in \"double\"";
  rejected "map(\"a\" => 1, cat(\"\", \"a\") => 2)" "key \"a\" is bound twice";
  passed "let(x => 1, y => 2, export(x, y))" "export(x, y)";
  rejected "export(1)" "`export` takes names";
  rejected "let(x => 1, export(x, x))" "`x` is exported twice";
  rejected "let(x => 1, export(x, z))" "`z` is not bound";
  rejected "let(export => 1, 2)" "export";

  (* `export` gives a Theory, which is no map. *)
  let theory body = "let(a => 1, b => 2, yes => true, M => export(a, b), T => export(yes), " ^ body ^ ")" in
  let is body want = passed (theory body) want and not_ body why = rejected (theory body) why in
  is "M(\"b\")" "2";
  is "M(cat(\"\", \"b\"))" "2";
  is "get(M, \"a\")" "1";
  is "(Theory(M), Theory(map(\"a\" => 1)), Theory({1}), Theory(ok(1)), Theory(id), Theory(export()))"
    "(true, false, false, false, false, true)";
  is "(M = export(b, a), M = export(a), M = map(\"a\" => 1, \"b\" => 2), T = {\"yes\"}, export() = map())"
    "(true, false, false, false, false)";
  is "domain(M) = {\"a\", \"b\"}" "true";
  is "(domain(export()) = {}, {M}(M), {M}(T))" "(true, true, false)";
  is "let(a => 3, M(\"a\"))" "1";
  is "(Tagged(T), (Number → Number)(M), List(Theory)([M, T]))" "(false, false, true)";
  is "(sub(Theory, Theory), sub(Theory, Number), sub(Theory, Tagged), sub(Tagged, Theory), sub({M}, Theory), sub({1}, Theory))"
    "(true, false, false, false, true, false)";
  is "(sub(inter(Theory, Number), {}), sub(inter(Theory, String), {}), sub(inter(Theory, Tagged), {}), sub(inter(Theory, union(Theory, Number)), {}))"
    "(true, true, true, false)";
  passed "claim(proof(t => Theory, not(Number(t))), 1)" "1";
  rejected "claim(proof(t => Theory, t = export()), 1)" "the law does not hold";
  not_ "T(\"no\")" "the Theory does not export \"no\"";
  not_ "let(f => fn(k, T(k)), f(\"no\"))" "the Theory does not export \"no\"";
  not_ "T(1)" "the Theory does not export 1";
  not_ "export()(\"a\")" "the Theory does not export \"a\"";
  not_ "union(M, map(1 => 1))" "got Theory export(a, b)";
  not_ "sub(T, Any)" "got Theory export(yes)";
  not_ "neg . M" "composition expects functions";
  not_ "on(Number, M)" "`on` expects a function";
  not_ "tag(T)" "expected a tagged value";
  not_ "match(M, ok(1))" "the Theory does not export \"ok\"";
  not_ "1(+, M)" "`+` expects Number, got Theory";

  (* Predicates stay total *)
  passed {|Even("a")|} "false";
  passed "Maybe(Even)(5)" "false";
  passed "Effect(Even)(defer(ok(3)))" "true";
  passed {|List(Even)([2, "a", 4])|} "false";

  (* Functions: only a call can fail *)
  warned "f => fn(x, +(x, true))" "`+` expects Number, got Boolean true" "";
  rejected "f => fn(x, +(x, true))\nf(1)" "`+` expects Number, got Boolean true";
  warned "f => fn(x, if(Number(x), x(+, 1), +(head(x), true)))\nf(1)" "`+` expects Number" "2";
  passed "f => fn(x, if(Number(x), x(+, 1), 0))\nf(1)" "2";
  passed "f => fn(xs, get(map(([], 0), (_, head(xs))), xs))\nf([7])" "7";
  passed "twice => fn(f, .(f, f))\ntwice(neg)(1)\ntwice(tail)([1,2,3])" "1;[3]";
  warned "d => defer(head(1))" "`head` expects a List, got Number 1" "";
  rejected "d => defer(head(1))\nforce(d)" "`head` expects a List, got Number 1";

  (* Recursion *)
  passed "fact(5)" "120";
  rejected "fact(5)(+, true)" "`+` expects Number, got Boolean true";
  passed "take(3, filter(Even, nat))" "[0, 2, 4]";
  rejected "take(3, lmap(fn(n, cat(n, [1])), nat))" "`cat` expects a List, got Number 0";
  rejected "a => b\nb => a" "circular dependency";
  passed "count(200000)" {|"done"|};
  (* An error after recursion is only certain if the recursion ends. *)
  let after ?(defs = "") call want =
    let src = prelude ^ "\n" ^ defs ^ "\n[" ^ call ^ ", 1(+, true)]" in
    (* Only a program that is sure to end can be run. *)
    let v = verdict_of src in
    if want then begin
      let v, r, _ = both src in
      agree src v (Result.map ignore r);
      check ("runs into the error: " ^ call) (contains (show r) "`+` expects Number, got Boolean true")
        (fun () -> show r)
    end;
    let got = match v with Rejected i -> contains i.text "`+` expects Number, got Boolean true" | _ -> false in
    check (Printf.sprintf "%s, then an error, after %s" call defs) (got = want) (fun () -> shown v)
  in
  let ends ?defs call = after ?defs call true and open_ ?defs call = after ?defs call false in
  ends "count(200000)";
  rejected "[count(200000), 1(+, true)]" "`+` expects Number, got Boolean true";
  ends "f(200)" ~defs:"f => fix(fn(self, fn(n, get(map((0, 1), (_, n(*, self(n(-, 1))))), n))))";
  ends "f(0)" ~defs:"f => fn(n, if(>(n, 1000), 1, f(n(+, 1))))";
  ends "f(1000)" ~defs:"f => fn(n, if(<(n, 1), 0, f(n(-, 0.5))))";
  ends "f(fact(60))" ~defs:"f => fn(n, if(<(n, 1), 0, f(div(n, 2))(+, 1)))";
  ends "f(1000000, 7)" ~defs:"f => fn((a, b), if(=(b, 0), a, f(b, mod(a, b))))";
  ends "f(+, 0, mk(100, []))"
    ~defs:"f => fn((op, a, xs), get(map(([], a), (_, f(op, op(a, head(xs)), tail(xs)))), xs))\nmk => fn((n, xs), if(=(n, 0), xs, mk(n(-, 1), cat([n], xs))))";
  (* Two functions that call each other, and two arguments that take turns *)
  ends "f(1000)"
    ~defs:"f => fn(n, if(=(n, 0), true, g(n(-, 1))))\ng => fn(n, if(=(n, 0), false, f(n(-, 1))))";
  ends "f(2, 60)"
    ~defs:"f => fn((m, n), if(=(m, 0), n(+, 1), if(=(n, 0), f(m(-, 1), 1), f(m(-, 1), f(m, n(-, 1))))))";
  rejected {|async(read("in"), fn(s, log(f(s)(+, true))))
f => fn(xs, if(=(xs, []), 0, f(tail(xs))(+, 1)))|} "`+` expects Number, got Boolean true";
  (* These may not end, or it takes more to see that they do. *)
  open_ "f(1001)" ~defs:"f => fn(n, if(=(n, 0), 1, if(=(n, 5000), 1, f(n(-, 2)))))";
  open_ "f(1000)" ~defs:"f => fn(n, if(<(n, 1), 1, f(n(/, 1))))";
  open_ "f(0.3)" ~defs:"f => fn(n, if(=(n, 0), 1, f(n(/, 2))))";
  open_ "f(0)" ~defs:"f => fn(n, if(>(n, 1000), 1, f(n(-, 1))))";
  open_ "f(3, 4)" ~defs:"f => fn((a, b), if(=(a, 0), 1, f(b, a)))";
  open_ "f(300, 4)"
    ~defs:"f => fn((a, b), if(=(a, 0), 1, if(>(a, b), f(a(-, 1), b(+, 1)), f(a(+, 1), b(-, 1)))))";
  open_ "f(1000)"
    ~defs:"f => fn(n, if(=(n, 0), true, g(n(-, 1))))\ng => fn(n, if(=(n, 0), false, f(n(+, 1))))";
  open_ "f(1000)" ~defs:"f => fn(n, if(=(n, 0), 1, g(fn(n, f(n(-, 1))), n(+, 1))))\ng => fn((h, m), h(m))";
  open_ "f(nat)" ~defs:"f => fn(xs, if(=(xs, []), 0, f(tail(xs))(+, 1)))";

  (* Effects. What a file contains is not known, only that it is text. *)
  rejected {|async(read("in"), fn(s, log(s(+, 1))))|} "`+` expects Number, got List";
  rejected {|async(defer(ok("a")), fn(n, log(n(+, 1))))|} "`+` expects Number, got List \"a\"";
  rejected {|effect(log("x"), err("stop"))|} "err: stop";
  rejected {|cat(read("in"), "x")|} "only a description";
  passed {|async(read("in"), fn(s, log(len(s)(+, 1))))|} "";
  (* The text of an unknown number is not known, but it is never empty. *)
  passed {|async(read("in"), fn(s, log(cat("n = ", show(len(s))))))|} "";
  (* Characters. A number is the code of one if it is in range and no surrogate. *)
  passed {|async(read("in"), fn(s, log(lmap(code, s))))|} "";
  passed {|async(read("in"), fn(s, log(lmap(fn(c, let((n, code(c)), if(and(n(>, 96), n(<, 123)), char(n(-, 32)), c))), s))))|} "";
  passed {|async(read("in"), fn(s, log(char(mod(len(s), 10)(+, 48)))))|} "";
  passed {|async(read("in"), fn(s, log(lmap(.(char, code), s))))|} "";
  passed {|async(read("in"), fn(s, log(lmap(fn(c, char(if(=(c, 'a'), 65, code(c)))), s))))|} "";
  passed {|async(read("in"), fn(s, log(lmap(fn(c, let((n, code(c)), if(n(<, 55295), char(n(+, 1)), c))), s))))|} "";
  warned {|async(read("in"), fn(s, log(lmap(fn(c, char(code(c)(+, 1))), s))))|} "a number that is the code of no character" "";
  warned {|async(read("in"), fn(s, log(lmap(fn(c, char(if(=(c, 'x'), 55296, code(c)))), s))))|} "no character has the code 55296" "";
  warned {|async(read("in"), fn(s, log(char(len(s)))))|} "not proven safe: a number that is the code of no character" "";
  warned {|async(read("in"), fn(s, log(char(mod(len(s), 1000)(+, 55000)))))|} "not proven safe: a number that is the code of no character" "";
  rejected {|async(read("in"), fn(s, log(char(-1(-, len(s))))))|} "no character has the code";
  rejected {|async(read("in"), fn(s, log(code(len(s)))))|} "`code` expects Char, got Number";
  rejected {|async(read("in"), fn(s, log(lmap(succ, cat("a", s)))))|} "`succ` expects Number, got Char 'a'";
  passed {|async(read("in"), fn(s, log(head(show((s, len(s)(>, 2)))))))|} "";
  rejected {|async(read("in"), fn(s, log(show([len(s), id]))))|} "`show` expects a number";
  warned {|async(read("in"), fn(s, log(show(if(len(s)(>, 9), id, 1)))))|} "`show` expects a number" "";
  warned {|async(read("in"), fn(s, log(show([if(len(s)(>, 9), id, 1)]))))|} "`show` expects a number" "";
  warned ~files:[ ("in", "a") ]
    {|async(read("in"), fn(s, log(show(snd(split(lmap(fn(c, id), s), 1))))))|} "`show` expects a number" "";
  warned {|async(read("in"), fn(s, log(show(lmap(fn(c, if(code(c)(>, 200), id, 1)), s)))))|} "`show` expects a number" "";
  rejected {|async(read("in"), fn(s, log(show(len(s))(+, 1))))|} "`+` expects Number, got List";
  (* `log` writes a String as it is, and show(x) for any other x. *)
  rejected "log(['a', defer(1(/, 0))])" "division by zero";
  rejected {|async(read("in"), fn(s, log([len(s)(-, 50), id])))|} "`log` expects a number";
  warned {|async(read("in"), fn(s, log(if(len(s)(>, 9), id, 1))))|} "`log` expects a number" "";
  passed {|async(read("in"), fn(s, log((s, [len(s)]))))|} "";
  (* Which error comes first depends on whether the first element is a Char. *)
  rejected "log(cat(['a', defer(1(/, 0))], defer(head([]))))" "division by zero";
  rejected {|async(read("in"), fn(s, log(cat([len(s)(-, 50), defer(1(/, 0))], defer(head([]))))))|}
    "`head` of an empty list";
  rejected "log(cat([-1, defer(1(/, 0))], defer(head([]))))" "`head` of an empty list"

(* `/`, `head` and `get` need a proof that they are safe. [s] is the content of
   a file, so nothing is known about its length. *)
let proofs () =
  let main body = {|async(read("in"), fn(s, log(p(s))))|} ^ "\np => fn(s, " ^ body ^ ")" in
  let proven ?(defs = "") body = passed (main body ^ "\n" ^ defs) "" in
  let unproven ?(defs = "") body want = warned (main body ^ "\n" ^ defs) want "" in
  (* A condition on the number itself *)
  proven "if(=(len(s), 0), 0, 1(/, len(s)))";
  proven "if(≠(len(s), 0), 1(/, len(s)), 0)";
  proven "if(and(Number(len(s)), not(=(len(s), 0))), 1(/, len(s)), 0)";
  proven "if(or(=(len(s), 0), =(len(s), 1)), 0, 1(/, len(s)(-, 1)))";
  proven "if(=(fold(+, 0, lmap(code, s)), 0), 0, 1(/, fold(+, 0, lmap(code, s))))";
  proven "q(len(s))" ~defs:"q => fn(n, if(>(n, 0), 1(/, n), 0))";
  proven "q(len(s))" ~defs:"q => fn(n, get(map((0, 0), (_, 1(/, n))), n))";
  proven "q(len(s))" ~defs:"q => fn(n, if(=(n, 0), 0, 1(/, n)(+, q(n(-, 1)))))";
  (* No condition needed *)
  proven "1(/, len(s)(+, 1))";
  proven "let((n, len(s)), if(n(>, 0), 1(/, n), 0))";
  proven "let((n, len(s)), (m, n(+, 1)), 1(/, m))";
  proven "let(((q, r), divmod(len(s), 10)), 1(/, r(+, 1))(+, q))";
  proven "let((n, len(s)), if(mod(n, 3)(>, 0), let((k, n(+, 1)), 1(/, mod(n, 3))), 0))";
  proven "if(len(s)(>, 3), let((t, tail(s)), head(t)), 0)";
  proven "let((m, n(+, 1)), (n, len(s)), 1(/, m))";
  proven "let((m, r(+, 1)), ((q, r), divmod(len(s), 10)), 1(/, m)(+, q))";
  proven "fn(k, if(k(>, 0), let((b, a), (a, 1), b(/, k)), 0))(len(s))";
  proven "1(/, len(cat(s, [1])))";
  proven {|get(map((0, "a"), (1, "b")), mod(len(s), 2))|};
  proven {|=(tag(safe_div(10, len(s))), ok)|}
    ~defs:{|safe_div => fn((x, y), if(=(y, 0), err("division by zero"), ok(x(/, y))))|};
  (* Lists *)
  proven "get(map(([], 0), (_, head(s))), s)";
  proven {|if(=(s, ""), 0, head(s))|};
  proven "if(=(len(s), 0), 0, head(s))";
  proven "if(>(len(s), 2), head(tail(tail(s))), 0)";
  proven "lm(succ, lmap(code, s))"
    ~defs:"lm => fn((f, xs), get(map(([], []), (_, cat([f(head(xs))], defer(lm(f, tail(xs)))))), xs))";
  proven "fl(+, 0, lmap(code, s))"
    ~defs:"fl => fn((op, a, xs), get(map(([], a), (_, fl(op, op(a, head(xs)), tail(xs)))), xs))";
  proven "q(len(s))"
    ~defs:{|q => fn(k, if(sub(set(k), domain(t)), get(t, k), "none"))
t => map((1, "a"), (2, "b"))|};
  (* Not proven: a warning, and the program still runs *)
  unproven "1(/, len(s))" "division by zero is possible";
  unproven "let((n, len(s)), 1(/, n))" "division by zero is possible";
  (* The inner n is another number, so what is known about mod(n, 3) no longer
     holds. *)
  unproven "let((n, len(s)), if(mod(n, 3)(>, 0), let((m, n), let((n, m(+, 1)), 1(/, mod(n, 3)))), 0))"
    "division by zero is possible";
  unproven "let((n, len(s)), if(mod(n, 3)(>, 0), let((m, n), let((n, k(+, 1)), (k, m), 1(/, mod(n, 3)))), 0))"
    "division by zero is possible";
  unproven "mod(1, len(s)(-, 1))" "division by zero is possible";
  unproven "mean(lmap(code, s))" "division by zero"
    ~defs:"mean => fn(xs, fold(+, 0, xs)(/, len(xs)))";
  unproven "if(=(s, []), 0, 1(/, code(head(s))(-, 60000)))" "division by zero is possible";
  (* Both ways of the inner `if` fail, and each failure is reported. *)
  unproven "if(=(len(s), 4), 1, 1(/, if(=(s, []), true, 0)))" "division by zero";
  unproven "if(=(len(s), 4), 1, 1(/, if(=(s, []), true, 0)))" "`/` expects Number, got Boolean true";
  unproven "head(s)" "`head` of an empty list is possible";
  unproven "if(=(len(s), 1), 0, tail(s))" "`tail` of an empty list";
  unproven {|get(map((3, "a"), (4, "b")), len(s))|} "is not in the domain of the map";
  (* A function may count on its callers. *)
  passed "ratio => fn((x, y), x(/, y))\nfirst => fn(xs, head(xs))\nratio(1, 2)" "1/2";
  (* Where the checker stops following, it says so. What is left to do grows here
     with every round. *)
  warned {|effect(loop(400), async(ok([]), fn(xs, log(xs))))
loop => fn(n, if(=(n, 0), ok(()), effect(defer(loop(n(-, 1))), ok(n))))|}
    "too long to follow" "";
  (* Issue 15 *)
  passed
    {|safe_div => fn((x, y), if(=(y, 0), err("division by zero"), ok(x(/, y))))
match(map(("ok", fn(v, log("ok"))), ("err", fn(msg, log(msg))), ("deferred", fn(f, force(f)))), safe_div(10, 0))|}
    ""

(* Whatever numbers two ranges stand for, the result of an operation on them
   is in the range computed for it. *)
let infix () =
  passed "1 + 2 + 3" "6";
  passed "fn(x, x + x)(4)" "8";
  passed "f => fn((op, a), a op a)\nf(+, 3)" "6";
  passed "[1] ++ [2] ++ []" "[1, 2]";
  passed "f => fn((op, a), a op a)\nf(++, \"ab\")" "\"abab\"";
  passed "[Monoid(List(Number), ++, []), ++ = cat]" "[true, true]";
  rejected "\"a\" ++ 1" "`cat` expects a List, got Number 1";
  passed "proof(x => Number, =((x + 1) * (x + 1), (x * x) + (2 * x) + 1))" "Theorem";
  passed "proof((S, op, e) => Monoid, sub(S, fn(x, =(x op e, x))))" "Theorem";
  passed "proof((S, add, z, mul, one) => Ring, sub(×(S, S), fn((x, y), =(x mul (x add y), (x mul x) add (x mul y)))))" "Theorem";
  passed "f => fn((x, y), x + y + (x * y))\nclaim(Monoid(Number, f, 0), 1 f 2 f 3)" "23";
  passed "on(Monoid, fn((S, op, e), fn((a, b), a op b op e)))(Number, +, 0)(4, 5)" "9";
  passed "total => fn(n, if(=(n, 0), 0, n + total(n + -1)))\ntotal(10)" "55";
  (* Not proven to be associative, so this is rejected, as for f(1, 2, 3). *)
  rejected "f => fn((x, y), fold(fn((l, c), [c] ++ l), y, fold(fn((l, c), [c] ++ l), [], x)))\nclaim(Semigroup(List(Number), f), [1] f [2] f [3])" "the claim Semigroup is not proven";
  rejected "1 + true" "`+` expects Number, got Boolean true";
  passed "[7 mod 5, 8 - 3]" "[2, 5]";
  passed "f => fn((op, a), a op a)\nf(-, 3)" "0";
  rejected "7 mod 5 mod 2" "`mod` is not known to be associative";
  rejected "f => fn((x, y), x + y)\n1 f 2 f 3" "or claim Semigroup(T, f)";
  passed "f => fn((op, a), a op a op a)\nf(-, 3)" "-3";
  passed "[8 - 3 - 2, 12 / 3 / 2, 8(-, 3, 2), 1(<, 2, 3)]" "[3, 2, 3, true]";
  passed "[1 ≠ 2 ≠ 3, 1 ≠ 2 ≠ 1, 1 /= 2]" "[true, false, true]";
  passed "g => foldl(fn((x, y), x - y))\n[10 g 3 g 2, 10(g, 3, 2)]" "[5, 5]";
  rejected "12 / 3 / 0" "division by zero";
  rejected "f => fn((x, y), x - y)\n10(f, 3, 2)" "takes 2 argument(s), got 3";
  rejected "f => fn((op, a), a op a op a)\nf(mod, 3)" "`op` is not known to be associative";
  (* Relations *)
  passed "f => fn(n, if(0 < n < 5, 10 / n, 0))\nf(3)" "10/3";
  passed "async(read(\"in\"), fn(s, log(show(if(0 < len(s) < 5, 10 / len(s), 0)))))" "";
  passed "sub(fn(x, Number(x) and (0 < x < 10)), fn(x, Number(x) and (-1 < x < 11)))" "true";
  passed "sub(fn(x, Number(x) and (0 < x < 12)), fn(x, Number(x) and (-1 < x < 11)))" "false";
  passed "proof(x => fn(x, Number(x) and (0 < x < 10)), x > 0)" "Theorem";
  passed "proof(x => Number, not(x < x < 3))" "Theorem";
  rejected "proof(x => Number, not(1 < x < 3))" "";
  passed "le => fn((x, y), not(x > y))\nclaim(Transitive(Number, le), 1 le 2 le 2 le 5)" "true";
  passed "cong => fn((x, y), ((x - y) mod 3) = 0)\nclaim(Transitive(Integer, cong), 1 cong 4 cong 7)" "true";
  passed "Six => {1, 2, 3, 6}\ndivides => fn((x, y), (y mod x) = 0)\nclaim(Transitive(Six, divides), 1 divides 2 divides 6)" "true";
  rejected "Six => {1, 2, 3, 6}\ndivides => fn((x, y), (y mod x) = 0)\nclaim(Transitive(Six, divides), 1 divides 4 divides 8)"
    "3 arguments are in a chain, but they are not in the type of the claim";
  rejected "P => fn(n, and(Integer(n), n > 0))\ndivides => fn((x, y), (y mod x) = 0)\nclaim(Transitive(P, divides), 2 divides 4 divides 12)"
    "the claim Transitive is not proven";
  rejected "near => fn((x, y), abs(x - y) < 2)\nclaim(Transitive(Number, near), 1 near 2 near 3)" "the claim Transitive is false";
  rejected "eq => fn((x, y), x = y)\nB => {true, false}\nclaim(Semigroup(B, eq), Transitive(B, eq), false eq true eq false)" "both associative and transitive";
  passed "[Transitive(Number, <), Transitive(Number, =), Transitive(Number, ≠)]" "[true, true, false]";
  (* Equivalence relations are transitive, so they chain too. *)
  let cong = "cong => fn((x, y), ((x - y) mod 12) = 0)\n" and kernel = "kernel => fn(f, fn((x, y), f(x) = f(y)))\n" in
  passed (cong ^ "claim(Equivalence(Integer, cong), [1 cong 13 cong 25, 1 cong 13 cong 14, cong(1, 13, 25)])") "[true, false, true]";
  rejected (cong ^ "1 cong 13 cong 25") "or claim Semigroup(T, cong) or Transitive(T, cong)";
  rejected "claim(Equivalence(Number, <), 1)" "the claim Equivalence is false: it is not reflexive for";
  rejected "claim(Equivalence(Number, fn((x, y), not(x > y))), 1)" "the claim Equivalence is false: it is not symmetric for";
  rejected "claim(Equivalence(Number, fn((x, y), abs(x - y) < 1)), 1)" "the claim Equivalence is false: it is not transitive for";
  passed "[Equivalence(Number, =), Equivalence(Number, <), Equivalence({}, <), Equivalence({1}, <), Equivalence({1, 2, 3}, fn((x, y), or(x = y, and(x < 3, y < 3))))]"
    "[true, false, true, false, true]";
  (* Empty: symmetric and transitive, but not reflexive *)
  rejected "claim(Equivalence({1, 2}, fn((x, y), and(x = 1, y = 1))), 1)" "it is not reflexive for Number 2";
  passed (kernel ^ "claim(Equivalence(List(Number), kernel(len)), Equivalence(Number, kernel(abs)), Equivalence(Number, kernel(fn(x, x * x))), \
     Equivalence(×(Integer, diff(Integer, {0})), kernel(fn((a, b), a / b))), kernel(len)([1, 2], [5, 6]))") "true";
  passed (kernel ^ "claim(Equivalence(List(Number), kernel(fn(xs, fold(+, 0, xs)))), 1)") "1";
  (* Without an answer for a list with 0 *)
  rejected (kernel ^ "claim(Equivalence(List(Number), kernel(fn(xs, fold(fn((a, x), a / x), 1, xs)))), 1)")
    "the claim Equivalence is not proven: reflexivity, symmetry, transitivity";
  (* 1/x has no answer for 0, so this is not reflexive there. *)
  rejected (kernel ^ "claim(Equivalence(Number, kernel(fn(x, 1 / x))), 1)") "the claim Equivalence is not proven";
  passed (kernel ^ "claim(Equivalence(diff(Number, {0}), kernel(fn(x, 1 / x))), 1)") "1";
  (* Fractions as pairs *)
  passed "frac => fn((p, q), let((a, b) => p, (c, d) => q, (a * d) = (b * c)))\nclaim(Equivalence(×(Integer, diff(Integer, {0})), frac), 1)" "1";
  rejected "frac => fn((p, q), let((a, b) => p, (c, d) => q, (a * d) = (b * c)))\nclaim(Equivalence(×(Number, Number), frac), 1)"
    "it is not transitive for";
  let same = "same_by => on(Equivalence, fn((S, r), fn((x, y), r(x, y))))\n" in
  passed (same ^ "same_by(Number, =)(1, 1)") "true";
  rejected (same ^ "same_by(Number, <)(1, 1)") "is not in the domain Equivalence: it is not reflexive for";
  (* The same program with a op b op c and with op(a, b, c) *)
  let p = Printf.sprintf in
  let pick a = a.(Random.int (Array.length a)) in
  Random.init 23;
  let fine = ref 0 and wrong = ref 0 in
  let kinds =
    [| ([| "+"; "*"; "max"; "g" |], [| "0"; "1"; "-2"; "n"; "neg(n)" |]);
       ([| "<"; ">"; "="; "le" |], [| "0"; "1"; "-2"; "n"; "neg(n)" |]);
       ([| "and"; "or" |], [| "true"; "false"; "b"; "=(1(/, n), 1)" |]);
       ([| "cat"; "++" |], [| "[]"; "[n]"; "[b, 1]"; "\"x\"" |]);
       ([| "union"; "inter" |], [| "{}"; "{n}"; "{1, 2}"; "Number"; "inter()" |]);
       ([| "effect" |], [| "ok(1)"; "err(2)"; "log(\"a\")" |]) |]
  in
  let rec gen d ((ops, atoms) as kind) =
    if d = 0 || Random.int 4 = 0 then
      let a = pick (if Random.int 40 = 0 then snd (pick kinds) else atoms) in (a, a)
    else
      let op = pick (if Random.int 60 = 0 then [| "mod" |] else ops) in
      let relation = List.mem op [ "<"; ">"; "="; "le" ] in
      let args = List.init (2 + Random.int 3) (fun _ -> gen (if relation then 0 else d - 1) kind) in
      if relation then
        let rec pairs = function (a, _) :: ((b, _) :: _ as rest) -> p "%s(%s, %s)" op a b :: pairs rest | _ -> [] in
        (p "(%s)" (String.concat (p " %s " op) (List.map fst args)), p "and(%s)" (String.concat ", " (pairs args)))
      else
      ( p "(%s)" (String.concat (p " %s " op) (List.map fst args)),
        p "%s(%s)" op (String.concat ", " (List.map snd args)) )
  in
  for _ = 1 to 800 do
    let a, b = gen 3 (pick kinds) in
    let given = pick [| "0, true"; "2, false"; "-1, true" |] in
    let program e =
      p "max => fn((x, y), if(x(>, y), x, y))\ng => fn((x, y), abs(x + y))\nle => fn((x, y), not(x > y))\nclaim(Semigroup(Number, max), Transitive(Number, le), fn((n, b), %s)(%s))" e given
    in
    let one = program a in
    let v, r, t = both one and v', r', t' = both (program b) in
    agree one v r;
    let kind : Check.verdict -> int = function Passed -> 0 | Warned _ -> 1 | Rejected _ -> 2 in
    let result = function Ok s -> Ok s | Error _ -> Error () in
    (* `mod` is in here to be refused, so there is nothing to compare with. *)
    if contains a "mod" then incr wrong
    else if kind v <> 2 then begin
      incr fine;
      check ("infix: " ^ one) (kind v = kind v' && result r = result r' && t = t') (fun () ->
          p "%s and %s\n     %s and %s" (shown v) (shown v') (show r) (show r'))
    end
    else incr wrong
  done;
  check "infix programs" (!fine > 300 && !wrong > 60) (fun () -> p "%d fine, %d wrong" !fine !wrong)

let ranges () =
  Random.init 11;
  (* Also around the edges of the codes of characters *)
  let base = ref 0 in
  let q () = Q.add (Q.of_int !base) (Q.of_ints (Random.int 13 - 6) (1 + Random.int 2)) in
  let range () =
    base := (match Random.int 9 with 0 -> 0xd7ff | 1 -> 0xe000 | 2 -> 0x10ffff | _ -> 0);
    let bound () = if Random.int 3 = 0 then None else Some (q (), Random.bool ()) in
    match
      Range.make
        { lo = bound (); hi = bound (); whole = Random.bool (); code = Random.int 3 = 0;
          except = List.init (Random.int 3) (fun _ -> q ()) }
    with
    | Some r -> r
    | None -> Is (q ())
  in
  let euclid a b f =
    let m = Q.of_bigint (Z.fdiv (Q.num (Q.div a (Q.abs b))) (Q.den (Q.div a (Q.abs b)))) in
    let rem = Q.sub a (Q.mul (Q.abs b) m) in
    f (if Q.sign b < 0 then Q.neg m else m) rem
  in
  let near r =
    let around = [ 0; 0xd7ff; 0xdc00; 0xe000; 0x10ffff ] in
    List.concat_map
      (fun n -> List.init 3 (fun _ -> Q.add (Q.of_int n) (Q.of_ints (Random.int 13 - 6) (1 + Random.int 2))))
      around
    |> List.filter (fun q -> Range.mem q r)
  in
  let show = function
    | Range.Is q -> Q.to_string q
    | In r ->
      let bound = function
        | None -> "-" | Some (q, s) -> Q.to_string q ^ if s then "!" else "" in
      Printf.sprintf "[%s, %s%s except %s]" (bound r.lo) (bound r.hi)
        (if r.code then ", code" else if r.whole then ", whole" else "") (String.concat "," (List.map Q.to_string r.except))
  in
  for _ = 1 to 20_000 do
    let a = range () and b = range () in
    let inside r = List.filter (fun q -> Range.mem q r) (List.init 8 (fun _ -> q ())) @ near r in
    let bad = ref "" in
    let holds name x y ok = if not ok then
        bad := Printf.sprintf "%s: %s in %s, %s in %s" name (Q.to_string x) (show a) (Q.to_string y) (show b)
    in
    List.iter
      (fun x ->
        List.iter
          (fun y ->
            let has name v r = holds name x y (Range.mem v r) in
            has "add" (Q.add x y) (Range.add a b);
            has "sub" (Q.sub x y) (Range.sub a b);
            has "mul" (Q.mul x y) (Range.mul a b);
            has "neg" (Q.neg x) (Range.neg a);
            has "abs" (Q.abs x) (Range.abs a);
            has "join" x (Range.join a b);
            has "join" y (Range.join a b);
            has "widen" x (Range.widen a);
            if Q.sign y <> 0 then begin
              has "div" (Q.div x y) (Range.div a b);
              euclid x y (fun d m ->
                  has "quotient" d (Range.quotient a b);
                  has "modulo" m (Range.modulo a b))
            end;
            (match Range.less a b with
             | Some l -> holds "less" x y (l = Q.lt x y)
             | None -> ());
            (match Range.same a b with
             | Some e -> holds "same" x y (e = Q.equal x y)
             | None -> ());
            if Q.equal x y then
              holds "meet" x y (match Range.meet a b with Some r -> Range.mem x r | None -> false))
          (inside b);
        let pieces = Range.cut (inside b) a in
        holds "covers" x x ((not (Range.covers b a)) || Range.mem x b);
        holds "code" x x ((not (Range.code a)) || Range.is_code x);
        holds "cut" x x (List.length (List.filter (Range.mem x) pieces) = 1);
        let kept = List.filter (fun _ -> Random.bool ()) pieces in
        let glued = Range.glue pieces kept in
        if List.exists (Range.mem x) kept then
          holds "glue" x x (List.exists (Range.mem x) glued))
      (inside a);
    if !bad <> "" then check "ranges" false (fun () -> !bad)
  done;
  check "ranges" true (fun () -> "")

(* Claims of one claim(...) about values that are not known, as the parameters
   of a function, that no value makes true together (issue 51). A warning: the
   function may never be called. *)
let claims_together () =
  let both = "cannot both be true" and all = "cannot all be true" in
  warned "f => fn(a, claim(=(a, 1), =(a, 2), a))" both "";
  warned "f => fn(a, claim(a = 1, a = 2, a))" both "";
  warned "f => fn(a, claim(<(3, a), <(a, 2), a))" both "";
  warned "f => fn(a, claim(=(a, 5), <(a, 2), a))" both "";
  warned "f => fn(a, claim(=(a, 1), not(=(a, 1)), a))" both "";
  warned "f => fn(a, claim(<(0, a), =(a, 1), =(a, 3), a))" ":27 cannot both be true" "";
  warned "f => fn((a, b), claim(=(a, b), =(a, 1), =(b, 2), a))" all "";
  (* Texts and lists, which narrowing alone does not pin down *)
  warned "f => fn(s, claim(=(s, \"x\"), =(s, \"y\"), s))" both "";
  warned "f => fn(s, claim(s = [1, 2], s = [1, 3], s))" both "";
  warned "f => fn((s, t), claim(=(s, t), =(s, \"x\"), =(t, \"y\"), s))" all "";
  (* A claim(...) inside another, in the same function *)
  warned "f => fn(a, claim(=(a, 1), claim(=(a, 2), a)))" both "";
  warned "f => fn(a, claim(3 < a, claim(a < 2, a)))" both "";
  warned "f => fn(s, claim(s = \"x\", claim(s = \"y\", s)))" both "";
  warned "f => fn(a, let(b => 2, claim(=(a, 1), claim(=(a, b), a))))" both "";
  (* What can be true together passes, and a call decides as before. *)
  passed "f => fn(a, claim(<(0, a), <(a, 10), a))\nf(5)" "5";
  passed "f => fn((a, b), claim(=(a, b), =(a, 1), a))\nf(1, 1)" "1";
  passed "f => fn(a, claim(=(a, 1), a))\nf(1)" "1";
  passed "f => fn(s, claim(s = \"x\", s = ['x'], s))\nf(\"x\")" "\"x\"";
  passed "f => fn(a, claim(0 < a, claim(a < 10, a)))\nf(5)" "5";
  (* A name bound in between may mean something else, so that claim is left alone. *)
  passed "f => fn(a, claim(=(a, 1), let(a => 2, claim(=(a, 2), a))))\nf(1)" "2";
  passed "f => fn(s, claim(=(s, \"x\"), Tagged(s), s))\nforce(f(defer(\"x\")))" "\"x\"";
  (* A deferred value is forced by =, but Tagged looks at it as it is: defer(1)
     makes both true. *)
  passed "f => fn(a, claim(=(a, 1), Tagged(a), a))\nforce(f(defer(1)))" "1";
  rejected "f => fn(a, claim(=(a, 1), =(a, 2), a))\nf(1)" "unification of 1 and 2 fails"

(* A law that is not proven is false if a claim next to it is about a value for
   which it is false. *)
let contradictions () =
  let law = "P => fn(x, ≠(x(*, x)(*, x), 1000003(*, 1000003)(*, 1000003)))\n" in
  let not_proven = "this proof has a gap" in
  let wrong ?(defs = "") claims why =
    rejected (law ^ defs ^ "claim(" ^ claims ^ ", 1)") why;
    (* The same as lines of a session *)
    rejected (law ^ defs ^ "claim(" ^ String.concat ")\nclaim(" (split_list claims) ^ ")\n1\n2") why
  in
  let open_ ?(defs = "") claims = rejected (law ^ defs ^ "claim(" ^ claims ^ ", 1)") not_proven in
  let why = "the law does not hold for Number 1000003" in
  rejected (law ^ "proof(x => Number, P(x))") not_proven;
  (* In either order, and in any form that tells the value *)
  wrong "proof(x => Number, P(x)), proof(x => {1000003}, not(P(x)))" why;
  wrong "proof(x => {1000003}, not(P(x))), proof(x => Number, P(x))" why;
  wrong "proof(x => Number, P(x)), =(P(1000003), false)" why;
  wrong ~defs:"c => 1000003\n" "proof(x => Number, P(x)), =(P(c), false)" why;
  wrong ~defs:"c => succ(1000002)\n" "proof(x => Number, P(x)), =(P(c), false)" why;
  wrong "proof(x => Number, P(x)), =(P(1000000(+, 3)), false)" why;
  wrong "P(1000003)(=, false), proof(x => Number, P(x))" why;
  rejected (law ^ "f => fn(n, claim(P(1000003)(=, false), proof(x => Number, P(x)), n))\nf(1)") why;
  wrong "sub(Number, P), =(P(1000003), false)" "unification of false and true fails";
  (* As a part of what the law is about *)
  wrong "proof((x => Number, y => Number), or(P(x), =(y, 1))), =(P(1000003), false)" "tuple (1000003, ";
  wrong "proof(l => List(Number), or(=(l, []), P(head(l)))), =(P(1000003), false)" "1000003";
  (* The claims of a structure *)
  let near = "max => fn((x, y), if(x(>, y), x, y))\nm => fn((x, y), if(and(=(x, 1000003), =(y, 1000003)), 0, max(x, y)))\n" in
  wrong ~defs:near "Semigroup(Number, m), =(m(1000003, 1000003), 0)" "it is not associative for";
  (* Nothing is made up: what is not known to fail is only a gap. *)
  open_ "proof(x => Number, P(x)), P(1000002)";
  (* This one is proven: x^2 + 1000003 x + 1000003^2 is never 0. *)
  passed (law ^ "claim(proof(x => Number, or(P(x), =(x, 1000003))), =(P(1000003), false), 1)") "1";
  rejected (law ^ "claim(proof(x => Number, P(x)), [1000003])") not_proven;
  rejected (law ^ "claim(=(P(1000003), false), claim(proof(x => Number, P(x)), 1))") not_proven;
  rejected (law ^ "f => fn((c, n), claim(proof(x => Number, P(x)), n))\nf(1000003, 1)") not_proven;
  open_ "proof(x => diff(Number, {1000003}), P(x)), =(P(1000003), false)";
  (* A value that is not computed is not computed for this either. *)
  open_ "proof(x => Number, P(x)), =(if(true, 1, 5(/, 0)), 1)";
  open_ ~defs:"far => cat([1], defer([1(/, 0)]))\n" "proof(x => Number, P(x)), =(head(far), 1)";
  (* The search does not use up what the rest of the program needs. *)
  rejected (law ^ "slow => fn((x, n), if(=(n, 0), P(x), slow(x, n(-, 1))))\nQ => fn(x, or(slow(x, 30), =(x, 1000003)))\nclaim(proof(x => Number, Q(x)), =(P(1000003), false), 1(/, 0))")
    "division by zero";
  (* In a library: its claims are its own. *)
  let lib = Filename.temp_file "axm" ".axm" in
  let write src = Out_channel.with_open_bin lib (fun oc -> output_string oc (library_of (law ^ src))) in
  let import = Printf.sprintf "import(\"%s\" => L)\n" lib in
  write "proof(x => Number, P(x))\nproof(x => {1000003}, not(P(x)))";
  rejected (import ^ "1") why;
  write "proof(x => Number, P(x))";
  rejected (law ^ import ^ "claim(=(P(1000003), false), 1)") not_proven;
  Sys.remove lib;
  (* Generated: laws that fail for one far value, next to claims about others. *)
  Random.init 51;
  let pick l = List.nth l (Random.int (List.length l)) in
  let p = Printf.sprintf in
  for _ = 1 to 150 do
    let c = 1_000 + Random.int 1_000_000 in
    let other = c + pick [ 0; 0; 1; -1; 7 ] in
    let bad = p "fn(x, ≠(x(*, x)(*, x), %d(*, %d)(*, %d)))" c c c in
    let claim v =
      pick
        [ p "=(Q(%d), %b)" v (v <> c); p "proof(x => {%d}, =(Q(x), %b))" v (v <> c);
          p "=(Q(%d(+, %d)), %b)" (v - 5) 5 (v <> c) ]
    in
    let use =
      pick
        [ "proof(x => Number, Q(x))"; "proof(x => Integer, Q(x))"; "sub(Integer, Q)";
          "proof((x => Number, b => Bool), or(b, Q(x)))"; "proof(l => List(Number), or(=(l, []), Q(head(l))))" ]
    in
    let claims = pick [ [ use; claim other ]; [ claim other; use ] ] in
    let src = p "Bool => {true, false}\nQ => %s\nclaim(%s, 1)" bad (String.concat ", " claims) in
    let v, r, _ = both (prelude ^ "\n" ^ src) in
    agree src v r;
    check ("contradiction: " ^ src)
      (match v with
       | Rejected i -> (other = c) = not (is_gap i)
       | Warned _ -> other <> c && contains src "sub("
       (* An undecided `sub` is an error of the interpreter only. *)
       | Passed -> other <> c && contains src "sub(")
      (fun () -> shown v)
  done

let subtypes () =
  passed "<(String, List(Any))" "true";
  passed "sub(Char, Number)" "false";
  passed "sub(inter(Char, Number), {})" "true";
  passed "sub(Char, comp(Number))" "true";
  passed "sub(Char, union(String, Number))" "false";
  passed "sub(String, List(Any))" "true";
  passed "sub(Even, Number)" "true";
  passed "sub(Number, Even)" "false";
  passed "sub(List(Even), List(Number))" "true";
  passed "sub(List(Number), String)" "false";
  passed "sub(Even, Any)" "true";
  passed "<(Even, Even)" "false";
  passed ">(Number, Even)" "true";
  rejected "claim(sub(Number, Even))" "unification of false and true fails";
  rejected "claim(<(List(Any), String))" "unification of false and true fails";
  (* The witness for `strict` is the one in the spec. *)
  let ctx = Interp.create (fst (recorder [])) in
  let type_ src =
    let m = Value.new_module "." in
    match Parser.session "" src with
    | [ Expr e ] -> Eval.eval ctx (Interp.env_of m) e
    | _ -> assert false
  in
  let w =
    Subtype.witness (Builtins.predicates ctx) (type_ "List(fn(_, true))") (type_ "String")
  in
  check "String < List(Any): the witness is [0]"
    (match w with Some v -> Eval.show_value ctx v = "[0]" | None -> false)
    (fun () -> match w with Some v -> Eval.show_value ctx v | None -> "none");
  (* Types that depend on values: bounds and lengths *)
  let given defs src want = passed (defs ^ "\n" ^ src) want in
  let types = {|Range => fn((a, b), fn(x, and(Number(x), <(a, x), <(x, b))))
Vec => fn(n, fn(xs, and(List(Any)(xs), =(len(xs), n))))
VecOf => fn((T, n), fn(xs, and(List(T)(xs), =(len(xs), n))))
Positive => fn(x, and(Number(x), >(x, 0)))
NonZero => fn(x, and(Number(x), ≠(x, 0)))
Filled => fn(xs, and(List(Any)(xs), not(=(len(xs), 0))))|} in
  let types = given types in
  types "sub(Range(1, 5), Range(0, 9))" "true";
  types "sub(Range(0, 9), Range(1, 5))" "false";
  types "<(Range(1, 5), Range(0, 9))" "true";
  types "<(Range(1, 5), Range(1, 5))" "false";
  types "sub(Range(1000, 1001), Positive)" "true";
  types "sub(Range(5, 1), Range(7, 8))" "true";
  types "sub(Positive, NonZero)" "true";
  types "sub(NonZero, Positive)" "false";
  types "sub(Vec(3), Vec(3))" "true";
  types "sub(Vec(3), Vec(2))" "false";
  types "sub(Vec(30), Vec(31))" "false";
  types "<(Vec(3), List(Any))" "true";
  types "sub(Vec(3), Filled)" "true";
  types "sub(Vec(0), Filled)" "false";
  types "sub(VecOf(Positive, 3), VecOf(Number, 3))" "true";
  types "sub(VecOf(Vec(2), 3), VecOf(Vec(3), 3))" "false";
  types "sub(Char, fn(x, not(or(Number(x), List(Any)(x)))))" "true";
  types "sub(fn(x, and(Number(x), x(>, 3))), fn(x, 2(<, x)))" "true";
  types "sub(fn(x, ≠(x, 0)), Number)" "false";
  (* Type algebra *)
  let types = given {|Positive => fn(x, and(Number(x), >(x, 0)))
Zero => fn(x, and(Number(x), =(x, 0)))
Empty => fn(xs, not(≠(xs, [])))
NonEmpty => fn(T, diff(T, Empty))
OneOrTwo => map((1, true), (2, true), (_, false))|} in
  types {|union(Number, String)("a")|} "true";
  types "union(Number, String)(())" "false";
  types "inter(Even, Positive)(4)" "true";
  types {|inter(Positive, Even)("a")|} "false";
  types {|comp(Number)("a")|} "true";
  types "diff(Number, Zero)(0)" "false";
  types {|NonEmpty(String)("a")|} "true";
  types {|NonEmpty(String)("")|} "false";
  types "NonEmpty(String)(neg)" "false";
  types "inter(Number, OneOrTwo)(3)" "false";
  types "diff({1, 2, 3}, {2})" "map((1, true), (3, true))";
  rejected "comp(1)" "`comp` expects a type or a set, got Number 1";
  rejected "diff({1}, 1)" "`diff` expects a finite Set or Map, got Number 1";
  types "sub(inter(Even, Positive), Even)" "true";
  types "sub(Even, union(Even, String))" "true";
  types "sub(union(Even, String), union(String, Number))" "true";
  types "sub(union(Even, String), Number)" "false";
  types "sub(Positive, diff(Number, Zero))" "true";
  types "sub(Number, diff(Number, Zero))" "false";
  types "sub(comp(Number), comp(Even))" "true";
  types "sub(comp(Even), comp(Number))" "false";
  types "sub(comp(comp(Even)), Even)" "true";
  types "sub(Number, union(Positive, comp(Positive)))" "true";
  types "sub(Number, union(Even, diff(Number, Even)))" "true";
  types "sub(inter(Number, String), Even)" "true";
  types "<(NonEmpty(String), String)" "true";
  (* A set is a type: its members, and nothing else *)
  types "<({1}, {1, 2})" "true";
  types "<({1, 2}, Number)" "true";
  types "<(Number, {1, 2})" "false";
  types ">(Number, {1, 2})" "true";
  types "sub({1, 2}, Positive)" "true";
  types "sub({0, 1}, Positive)" "false";
  types "sub(fn(x, or(=(x, 1), =(x, 2))), {1, 2})" "true";
  types {|<({"a", [1]}, List(Any))|} "true";
  types "<({(1, 2), ({1})}, Any)" "true";
  types "<(OneOrTwo, {1, 2, 3})" "true";
  types "<({1, 2}, OneOrTwo)" "false";
  types "<({}, {1})" "true";
  types "<({}, Number)" "true";
  types "<({}, List(Any))" "true";
  types "<({}, Empty)" "true";
  types "<({}, inter(Number, String))" "false";
  types "<({}, {})" "false";
  types "sub({}, {})" "true";
  types "sub({}, inter(Number, String))" "true";
  types "<(String, List(Any))" "true";
  types "inter({1, 2}, {2, 3})" "map((2, true))";
  types "union({1}, {2})" "map((1, true), (2, true))";
  types "inter({1, 2}, Number)(2)" "true";
  types "inter(Number, {1, 2})(3)" "false";
  types {|union({1}, String)("a")|} "true";
  types "diff(Number, {0})(0)" "false";
  types "<(diff(Number, {0}), Number)" "true";
  types "diff({1, 2}, Even)(1)" "true";
  types "comp({1})(1)" "false";
  types "List({1, 2})([1, 2, 1])" "true";
  types "List({1, 2})([1, 3])" "false";
  types "<(List({1, 2}), List(Number))" "true";
  types "inter({1}, OneOrTwo)(1)" "true";
  types "inter(OneOrTwo, map((2, true), (_, false)))(1)" "false";
  types "union(map((1, false), (_, true)), {1})(1)" "true";
  types "union({1}, map((1, false), (_, true)))(1)" "true";
  types "union(map((1, false), (_, true)), {1})(2)" "true";
  types "sub(Any, union(map((1, false), (_, true)), {1}))" "true";
  types "sub(Any, union({1}, map((1, false), (_, true))))" "true";
  types "union(OneOrTwo, map((3, false), (_, true)))(1)" "true";
  types "union(OneOrTwo, map((3, false), (_, true)))(3)" "false";
  types "union(map((1, false)), {1}, OneOrTwo)(1)" "true";
  types "union(map((1, false)), {1})(1)" "true";
  types "union({1}, map((1, false)))(1)" "true";
  types "sub(inter({1}, map((1, false))), {})" "true";
  types "sub(inter(map((1, false)), {1}), {})" "true";
  types "diff({1, 2}, map((1, false), (2, true)))" "map((1, true))";
  types "diff(map((1, false)), {2})(1)" "false";
  types {|inter(map((1, "a")), map((1, "b")))|} {|map((1, "a"))|};
  types {|diff(map((1, "a"), (2, "b")), map((1, "c")))|} {|map((2, "b"))|};
  types "get(inter(map((\"ok\", true)), map((\"ok\", false))), \"ok\")" "false";
  types {|union(map((1, "a"), (_, "z")), map((1, "b"), (2, "c")))|} {|map((1, "a"), (2, "c"), (_, "z"))|};
  types "get(union(map((\"ok\", false)), map((\"ok\", true), (_, true))), \"ok\")" "true";
  types "sub(union(OneOrTwo, {({1})}), union({({1})}, OneOrTwo))" "true";
  types "sub(comp(union(Even, String)), inter(comp(Even), comp(String)))" "true";
  types "sub(inter(comp(Even), comp(String)), comp(union(Even, String)))" "true";
  types "has({1, 2}, 2)" "true";
  types "has({1, 2}, 5)" "false";
  types "has({1, 2}, Number)" "false";
  types "has(Number, 5)" "true";
  types "has(map((1, false)), 1)" "false";
  passed "{1, 2}(5)" "false";
  rejected "<({Number}, Any)" "function Number cannot be a map key";
  passed "<({\"Number\"}, Any)" "true";
  rejected "sub(Number, {Number})" "function Number cannot be a map key";
  rejected "inter({Number}, Number)" "function Number cannot be a map key";
  rejected "comp({Number})" "function Number cannot be a map key";
  rejected "List({Number})" "function Number cannot be a map key";
  rejected "has({Number}, 1)" "function Number cannot be a map key";
  rejected "{(Number)}" "cannot be a map key";
  rejected "sub({[Number]}, Any)" "`sub` cannot use this set as a type: `=` cannot decide about List";
  rejected "sub({(1, [fn(x, x)])}, Any)" "`=` cannot decide about tuple";
  rejected "sub({(map((\"ok\", len)))}, Any)" "`=` cannot decide about Map";
  rejected "sub(map((1, 5)), Any)" "`sub` expects a type or a set, got a map to Number 5";
  rejected "sub(Number, 5)" "`sub` expects a type or a set, got Number 5";
  (* A map with `_` is a type too *)
  types "<(OneOrTwo, Number)" "true";
  types "sub(OneOrTwo, Positive)" "true";
  types "sub(OneOrTwo, Even)" "false";
  types "sub(Number, OneOrTwo)" "false";
  types "sub(OneOrTwo, OneOrTwo)" "true";
  types "<(map((1, true), (_, false)), OneOrTwo)" "true";
  types "sub(OneOrTwo, map((1, true), (_, false)))" "false";
  types "sub(fn(x, or(=(x, 1), =(x, 2))), OneOrTwo)" "true";
  types "sub(inter(Number, OneOrTwo), OneOrTwo)" "true";
  types "sub(comp(OneOrTwo), map((1, false), (_, true)))" "true";
  types "sub(map((0, false), (_, true)), Number)" "false";
  types "sub(diff(Number, Zero), map((0, false), (_, true)))" "true";
  types {|sub(map(("a", true), ("b", true), (_, false)), String)|} "true";
  types "sub(String, comp(Number))" "true";
  (* `=` on types is `sub` both ways *)
  let vec = "Vec => fn(n, fn(xs, and(List(Any)(xs), =(len(xs), n))))\n" in
  types (vec ^ "=(Vec(3), Vec(3))") "true";
  types (vec ^ "=(Vec(3), Vec(4))") "false";
  types (vec ^ "=(Vec(1(+, 2)), Vec(3))") "true";
  types (vec ^ "≠(Vec(3), Vec(4))") "true";
  types "=(List(Number), List(Number), List(Number))" "true";
  types "=(String, List(Char))" "true";
  types "=(Even, Number)" "false";
  types "=(union(Number, String), union(String, Number))" "true";
  types (vec ^ "=((1, Vec(3)), (1, Vec(3)))") "true";
  types "=(fn(x, or(=(x, 1), =(x, 2))), fn(x, or(=(x, 2), =(x, 1))))" "true";
  (* A map is compared by what is in it, because it can be told from another
     map or a function with the same answers. *)
  types "=(OneOrTwo, map((2, true), (1, true), (_, false)))" "true";
  types "=(OneOrTwo, map((1, true), (2, true), (5, false), (_, false)))" "false";
  types "=(OneOrTwo, map((1, true), (2, true), (\"a\", false), (_, false)))" "false";
  types "=(OneOrTwo, fn(x, or(=(x, 1), =(x, 2))))" "false";
  types "=({1, 2}, OneOrTwo)" "false";
  types "=(List({1, 2}), List(OneOrTwo))" "true";
  types "=(OneOrTwo, map((1, true), (_, false)))" "false";
  types "=(OneOrTwo, neg)" "false";
  types {|=(map((1, "a"), (_, "b")), map((1, "c"), (_, "b")))|} "false";
  (* A function that fails for some value is not a type *)
  rejected "=(fn(x, and(Number(x), x(>, 0))), fn(x, and(x(>, 0), Number(x))))"
    "cannot decide whether two functions are equal";
  rejected "=(Number, neg)" "cannot decide whether two functions are equal";
  (* also if no value that is tried shows it *)
  let hidden =
    "A => fn(x, and(Number(x), ≠(x, 1000003)))\n\
     B => fn(x, and(Number(x), 1(/, x(-, 1000003))(≠, 0), ≠(x, 1000003)))\n"
  in
  List.iter
    (fun q ->
      let _, r, _ = both (prelude ^ "\n" ^ hidden ^ q) in
      check ("not decided: " ^ q)
        (match r with Error m -> contains m "cannot decide whether two functions are equal" | _ -> false)
        (fun () -> show r))
    [ "=(A, B)"; "=(B, A)" ];
  types (hidden ^ "=(A, A)") "true";
  types (hidden ^ "=(B, Even)") "false";
  (* A later alternative is only asked if those before it are false *)
  types "=(fn(x, or(not(Number(x)), >(x, 0))), fn(x, or(comp(Number)(x), <(0, x))))" "true";
  types "=(fn(x, and(Number(x), <(mod(x, 7), 3))), fn(x, and(Number(x), >(3, mod(x, 7)))))" "true";
  rejected "=(fn(x, x(+, 1)), fn(x, x(+, 1)))" "cannot decide whether two functions are equal";
  (* Types written with `defer`, and recursive ones *)
  types "sub(List(defer(Number)), List(Number))" "true";
  types "sub(List(Number), List(defer(Number)))" "true";
  types "sub(List(defer(Number)), List(Char))" "false";
  let nest = "Nest => fn(n, get(map((0, Number), (_, defer(List(Nest(n(-, 1)))))), n))\n" in
  types (nest ^ "=(Nest(2), List(List(Number)))") "true";
  types (nest ^ "sub(Nest(3), Nest(2))") "false";
  let trees =
    "Tree => fn(a, fn(x, or(a(x), List(defer(Tree(a)))(x))))\n\
     Lists => List(defer(Lists))\n\
     A => fn(x, or(Number(x), List(B)(x)))\n\
     B => fn(x, or(Number(x), List(A)(x)))\n"
  in
  types (trees ^ "sub(Tree(Integer), Tree(Number))") "true";
  types (trees ^ "sub(Tree(Number), Tree(Integer))") "false";
  types (trees ^ "sub(Tree(Number), List(Tree(Number)))") "false";
  types (trees ^ "sub(List(Tree(Number)), Tree(Number))") "true";
  types (trees ^ "=(Lists, List(Lists))") "true";
  types (trees ^ "sub(Lists, List(Number))") "false";
  types (trees ^ "=(A, B)") "true";
  (* A list in a list in a list *)
  types "List(List(List(Number)))([[[1]]])" "true";
  types "List(List(Number))([[[1]]])" "false";
  types "sub(List(List(List(Number))), List(List(Number)))" "false";
  types "sub(List(List(List(List(Number)))), List(List(List(Number))))" "false";
  (* Neither provable nor refutable: an error, not a guess. *)
  types "P => fn(x, and(Number(x), =(mod(x, 4), 0)))\nQ => fn(x, and(Number(x), =(mod(x, 2), 0)))\n[sub(P, Q), sub(Q, P)]" "[true, false]";
  let r, _ = run "P => fn(x, and(Number(x), ≠(x(*, x), 2)))\nsub(Number, P)" in
  check "undecided" (match r with Error m -> contains m "cannot decide whether" | _ -> false)
    (fun () -> show r)

(* Random types, compared by `sub` and by trying values. *)
let random_types () =
  let pick a = a.(Random.int (Array.length a)) in
  let p = Printf.sprintf in
  let n () = pick [| "0"; "1"; "2"; "3"; "-1"; "5" |] in
  let rec part subject d =
    let op () = pick [| "<"; ">"; "="; "≠" |] in
    match Random.int 9 with
    | 0 | 1 -> p "%s(%s, %s)" (op ()) subject (n ())
    | 2 -> p "%s(%s, %s)" (op ()) (n ()) subject
    | 3 -> p "%s(%s, %s)" subject (pick [| "<"; ">"; "≠" |]) (n ())
    | 4 when d > 0 -> p "not(%s)" (part subject (d - 1))
    | 5 -> pick [| "true"; "Even(x)" |]
    | 6 -> p "or(%s(%s, %s), %s(%s, %s))" (op ()) subject (n ()) (op ()) subject (n ())
    | _ -> p "<(%s, %s)" subject (n ())
  in
  let ctx = Interp.create (fst (recorder [])) in
  let env =
    let m = Value.new_module "." in
    List.iter
      (function
        | Ast.Bind (_, x, e) ->
          let v = Eval.eval ctx (Interp.env_of m) e in
          Hashtbl.replace m.binds x (Value.ready v)
        | _ -> ())
      (Parser.session "" "Any => fn(_, true)\nEven => fn(x, and(Number(x), =(mod(x,2), 0)))");
    Interp.env_of m
  in
  let parse src =
    match Parser.session "" src with [ Expr e ] -> Eval.eval ctx env e | _ -> assert false
  in
  let rec type_ d =
    match Random.int 11 with
    | 6 when d > 0 ->
      p "%s(%s, %s)" (pick [| "union"; "inter" |]) (type_ (d - 1)) (type_ (d - 1))
    | 7 when d > 0 -> p "diff(%s, %s)" (type_ (d - 1)) (type_ (d - 1))
    | 8 when d > 0 -> p "comp(%s)" (type_ (d - 1))
    | 9 | 10 ->
      let members = [ "0"; "1"; "2"; "[]"; "\"a\""; "[1, 2]"; "true"; "(1, 2)"; "([], 1)"; "({1})" ] in
      let members = List.filter (fun _ -> Random.int 4 = 0) members in
      if Random.bool () then p "{%s}" (String.concat ", " members)
      else
        let answer k = p "(%s, %s)" k (pick [| "true"; "true"; "false" |]) in
        p "map(%s)" (String.concat ", " (List.map answer members))
    | 4 ->
      let v () = pick [| n (); n (); "[]"; "\"a\""; "[1, 2]"; "true" |] in
      let a = v () and b = v () and yes = pick [| "true"; "true"; "false" |] in
      let no = if yes = "true" then "false" else "true" in
      if a = b then p "map((%s, %s), (_, %s))" a yes no
      else p "map((%s, %s), (%s, %s), (_, %s))" a yes b (pick [| yes; yes; no |]) no
    | 5 -> p "fn(x, %s(x, %s))" (pick [| "="; "≠" |]) (pick [| n (); "[]" |])
    | 0 -> pick [| "Number"; "Char"; "String"; "Even"; "List(Any)"; "Any" |]
    | 1 when d > 0 -> p "List(%s)" (type_ (d - 1))
    | 3 when d > 0 -> p "×(%s, %s)" (type_ (d - 1)) (type_ (d - 1))
    | 2 when d > 0 ->
      p "fn(x, and(List(%s)(x), %s, %s))" (type_ (d - 1)) (part "len(x)" 1) (part "len(x)" 1)
    | _ -> p "fn(x, and(Number(x), %s, %s))" (part "x" 1) (part "x" 1)
  in
  let w = Builtins.predicates ctx in
  let values =
    let nums = List.init 33 (fun i -> Value.Num (Q.of_ints (i - 12) 2)) in
    let lists =
      List.concat_map
        (fun k -> List.map (fun v -> Value.of_list (List.init k (fun _ -> v)))
            Value.[ int 0; int 1; int (-1); Bool true; Nil; of_list [ int 1; int 2 ] ])
        [ 0; 1; 2; 3; 4; 5; 6; 7 ]
    in
    let parts = Value.[ int 0; int 1; int 2; int (-1); Num (Q.of_ints 1 2); Bool true; Nil; of_string "a" ] in
    let pairs = List.concat_map (fun a -> List.map (fun b -> Value.Tuple [ a; b ]) parts) parts in
    Array.of_list (nums @ lists @ pairs @ Subtype.candidates)
  in
  let type_of src = Builtins.as_type ctx "sub" (parse src) in
  (type_, parse, type_of, w, values, Eval.show_value ctx)

(* `product` and `proof`. *)
let laws_of_types () =
  let bool src = passed ("Bool => {true, false}\n" ^ src) in
  bool "×(Number, Bool)(1, true)" "true";
  bool "×(Number, Bool)(1, 2)" "false";
  bool "×(Number, Bool)(1, true, 3)" "false";
  bool "×(Number, Bool)(1)" "false";
  bool "product((Number, Bool))(1, true)" "true";
  bool "[×()(), ×()(1), ×(Number)(3), ×(Bool)(3)]" "[true, false, true, false]";
  bool "×(×(Bool, Bool), Bool)((true, false), true)" "true";
  bool "×(×(Bool, Bool), Bool)(true, false, true)" "false";
  bool "=(×, product)" "true";
  bool "=(×(Number, Bool), ×(Number, Bool))" "true";
  bool "=(×(×(Number, Number), Number), ×(Number, Number, Number))" "false";
  bool "[×]" "[product]";
  bool "[×(Number, String)]" "[product(Number, String)]";
  rejected "×(Number, 3)" "`product` expects a type or a set, got Number 3";
  passed "×(Number, {\"a\"})(1, \"a\")" "true";
  (* Subtypes, part by part *)
  bool "sub(×(Even, String), ×(Number, List(Any)))" "true";
  bool "sub(×(Number, String), ×(Even, String))" "false";
  bool "<(×(Bool, Bool), ×(Bool, Any))" "true";
  bool "sub(×(Number, Number), ×(Number, Number, Number))" "false";
  bool "sub(×(Number, Number), comp(Number))" "true";
  bool "sub(×(Number, {}), {})" "true";
  bool "sub(inter(×(Even, Number), ×(Number, Even)), ×(Even, Even))" "true";
  bool "sub(×(Number, Number), ×(Number, inter(Number, Even)))" "false";
  bool "sub({(1, 2), (3, 4)}, ×(Number, Even))" "true";
  bool "S => {(true, true), (true, false), (false, true), (false, false)}\n[sub(×(Bool, Bool), S), sub(S, ×(Bool, Bool))]" "[true, true]";
  bool "sub(List(×(Even, Bool)), List(×(Number, Bool)))" "true";
  let tree = "Tree => fn(a, fn(x, or(a(x), ×(defer(Tree(a)), defer(Tree(a)))(x))))\n" in
  bool (tree ^ "Tree(Number)((1, 2), 3)") "true";
  bool (tree ^ "sub(Tree(Even), Tree(Number))") "true";
  bool (tree ^ "sub(Tree(Number), Tree(Even))") "false";
  bool (tree ^ "sub(×(Tree(Bool), Tree(Bool)), Tree(Bool))") "true";
  (* Finite types: every member is asked. *)
  let open_ src = rejected ("Bool => {true, false}\n" ^ src) "this proof has a gap" in
  let wrong src value =
    let src = prelude ^ "\nBool => {true, false}\n" ^ src in
    let v, r, _ = both src in
    let want = "the law does not hold for " ^ value in
    let ok = match v, r with Rejected i, Error m -> i.text = want && m = Check.message i | _ -> false in
    check ("wrong law: " ^ src) ok (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  in
  bool "proof(x => Bool, =(or(x, false), x))" "Theorem";
  wrong "proof(x => Bool, =(or(x, true), x))" "Boolean false";
  wrong "proof(x => ×(Bool, Bool), (\n fn((x, y), or(x, y)))(x))" "tuple (false, false)";
  bool "proof(x => {}, false)" "Theorem";
  bool "proof(x => ×({}, Number), false)" "Theorem";
  bool "proof(x => {1, 2, 3}, ({1, 2, 3, 4})(x))" "Theorem";
  wrong "proof(x => {1, 2, 3}, ({1, 2})(x))" "Number 3";
  bool "proof(x => inter({1, 2, 3, 4}, Even), >(x, 1))" "Theorem";
  bool "proof(x => fn(x, and(Even(x), or(=(x, 2), =(x, 4)))), >(x, 1))" "Theorem";
  wrong "proof(x => diff({1, 2, 3}, {1}), =(x, 2))" "Number 3";
  bool "proof(x => map((1, true), (2, false)), =(x, 1))" "Theorem";
  bool "proof(x => ×(), =(x, ()))" "Theorem";
  bool "proof(x => List({}), =(x, []))" "Theorem";
  let digits = "D => {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}\nadd => fn((x, y), mod(x(+, y), 10))\n" in
  bool (digits ^ "proof((x => D, y => D, z => D), =(add(add(x, y), z), add(x, add(y, z))))") "Theorem";
  wrong (digits ^ "sb => fn((x, y), mod(x(-, y), 10))\nproof((x => D, y => D), =(sb(x, y), sb(y, x)))") "tuple (0, 1)";
  (* 10,000 members are asked, and the rest of the program is still checked. *)
  let four = "proof((a => D, b => D, c => D, d => D), <(a(+, b)(+, c)(+, d), 37))" in
  bool (digits ^ "proof((a => D, b => D, c => D, d => D), <(a(+, b)(+, c)(+, d), 37))") "Theorem";
  rejected (digits ^ four ^ "\n" ^ four ^ "\n1(+, true)") "`+` expects Number";
  open_ (digits ^ "proof((a => D, b => D, c => D, d => D, e => D), <(+(a, b, c, d, e), 46))");
  bool (digits ^ "proof((a => D, b => D, c => D, d => D, e => D), Number(a))") "Theorem";
  (* Infinite types: a counterexample, a definition, or no answer. *)
  let law = "law => fn((x, y), or(not(x(<, y)), not(y(<, x(+, 1)))))\n" in
  wrong (law ^ "proof(x => ×(Number, Number), law(x))") "tuple (0, 1/2)";
  bool (law ^ "proof(x => ×(fn(x, and(Number(x), =(mod(x, 1), 0))), Even), law(x))") "Theorem";
  bool (law ^ "proof(x => ×(Integer, Integer), law(x))") "Theorem";
  bool "proof(x => ×(Even, Even), ×(Number, Number)(x))" "Theorem";
  bool "proof(x => Number, =(x(+, 0), x))" "Theorem";
  bool "proof(x => Number, not(Char(x(+, 1))))" "Theorem";
  wrong "proof(x => Number, ≠(x, 123456))" "Number 123456";
  (* The law has no answer for 1, so it is not proven. *)
  open_ "proof(x => {1, 2}, Number(1(/, x(-, 1))))";
  wrong "proof(x => {1, 2}, =(1(/, x(-, 1)), 0))" "Number 2";
  open_ "proof(x => {1, 2}, x)";
  (* The same if the part without an answer is inside another function *)
  List.iter
    (fun hole ->
      let p = Printf.sprintf "P => fn(x, 1(/, x(-, %s)) = 0)\nB => fn(x, and(Number(x), >(x, 3)))\n" hole in
      List.iter
        (fun (t, law) -> open_ (p ^ proof t law))
        [ ("Number", "fn(x, or(P(x), true))"); ("Number", "fn(x, not(and(P(x), false)))");
          ("Number", "fn(x, or(not(P(x)), P(x)))"); ("Number", "fn(x, or(union(P, B)(x), true))");
          ("Number", "fn(x, or(comp(P)(x), true))"); ("List(Number)", "fn(xs, or(List(P)(xs), true))");
          ("×(Number, Number)", "fn((x, y), or(P(x), true))") ];
      bool (p ^ "proof(x => Number, or(true, P(x)))") "Theorem";
      bool (p ^ "sub(B, union(B, P))") "true")
    [ "0"; "1000003" ];
  bool "Odd => fn(x, and(Number(x), =(mod(x, 2), 1)))\nproof(x => Number, or(Odd(x), true))" "Theorem";
  warned {|async(read("in"), fn(s, log(Theorem(proof(x => {(s)}, true)))))|} "this proof has a gap" "";
  passed "check => fn(T, proof(x => T, false))" "";
  (* Polynomials *)
  let two = "sq => fn(x, x(*, x))\nN2 => ×(Number, Number)\n" in
  let holds law = bool (two ^ "proof((x, y) => N2, " ^ law ^ ")") "Theorem" in
  let fails law value = wrong (two ^ "proof((x, y) => N2, " ^ law ^ ")") value in
  let unknown law = open_ (two ^ "proof((x, y) => N2, " ^ law ^ ")") in
  holds "=(sq(x(+, y)), +(sq(x), *(2, x, y), sq(y)))";
  holds "=(*(x(-, y), x(+, y)), sq(x)(-, sq(y)))";
  holds "=(x(/, 2)(+, x(/, 2)), x)";
  holds "=(x, x, x(*, 1), neg(neg(x)), pred(succ(x)))";
  holds "and(Number(x(*, y)), not(≠(x, x(+, 0))), or(=(x, y), =(y, y)))";
  holds "x(+, y)(<, succ(y)(+, x))";
  holds "=((x, (y, x)), (x(+, 0), (y, x)))";
  holds "=(x(fst, y), snd(y, x), x)";
  holds "=(x(-, y, y), x(-, y(*, 2)))";
  holds "=(+(swap(x, y)), y(+, x))";
  holds "if(=(x(-, x), 0), =(x, x), false)";
  holds "=(fn(z, fn(x, x(+, z)))(y)(1), y(+, 1))";
  holds "=(fn((), x)(), x)";
  holds "=(true, x(=, x))";
  holds "Even(2)";
  holds "=(1(-, x), neg(x)(+, 1))";
  holds "=(.(neg, sq)(x), neg(sq(x)))";
  holds "=(..(neg, sq)(x), sq(x))";
  holds "not(Bool(1))";
  bool "proof(x => Even, and(Even(x), =(x(*, 3), +(x, x, x))))" "Theorem";
  bool "proof((x => Number, s => String), and(String(s), =(x(+, 0), x)))" "Theorem";
  bool "proof((p => ×(Number, Number), z => Number), =(+(p)(+, z), z(+, +(p))))" "Theorem";
  fails "=(sq(x(+, y)), sq(x)(+, sq(y)))" "tuple (1, 2)";
  fails "=(x(id, y, 1), x)" "tuple (1, 2)";
  unknown "≠(sq(x), 2)";
  holds "not(sq(x)(<, 0))";
  holds "or(not(x(<, 0)), not(y(<, 0)), x(*, y)(>, 0))";
  holds "or(≠(x(*, y), 0), =(x, 0), =(y, 0))";
  (* Linear arithmetic *)
  holds "or(x(<, y), =(x, y), y(<, x))";
  holds "=(if(x(<, y), x, x), x)";
  holds "not(abs(x(+, y))(>, abs(x)(+, abs(y))))";
  holds "or(not(x(<, y)), x(<, x(+, y)(/, 2)))";
  holds "or(not(x(<, y)), x(*, y)(<, x(*, y)(+, 1)))";
  fails "or(not(x(>, 1000)), x(<, y), y(<, 998), y(>, 999))" "tuple (55296, 998)";
  fails "or(not(x(>, 1000)), not(x(<, 1001)))" "tuple (2001/2, 0)";
  bool "proof(x => diff(Number, {0}), or(x(>, 0), x(<, 0)))" "Theorem";
  bool "proof(x => Number, or(x(<, 1), x(>, 0)))" "Theorem";
  bool "proof(x => Number, let((y, x(+, 1)), =(y(*, y), x(*, x)(+, x(*, 2))(+, 1))))" "Theorem";
  wrong "k => 2001(/, 2)\nproof(x => diff(Number, {(k)}), or(x(<, k), not(x(<, 1001))))" "Number 4003/4";
  wrong "k => 2001(/, 2)\nproof(x => diff(Number, {(k)}), or(x(>, k), not(x(>, 1000))))" "Number 4001/4";
  bool "k => 2001(/, 2)\nproof(x => diff(Number, {(k)}), or(x(>, k), x(<, k)))" "Theorem";
  bool "proof((x => {0, 1}, y => Number), =(*(x, x, y), x(*, y)))" "Theorem";
  wrong "proof((x => {0, 1, 2}, y => Number), =(*(x, x, y), x(*, y)))" "tuple (2, 1)";
  bool "proof((x => fn(x, >(x, 10)), y => fn(x, >(x, 10))), x(+, y)(>, 20))" "Theorem";
  wrong "proof((x => Even, y => Number), or(not(x(>, 10)), not(x(<, 14)), y(<, x)))" "tuple (12, 12)";
  holds "or(=(x, 0), =(x(/, x), 1))";
  holds "or(not({0, 1}(x)), =(x(*, x), x))";
  holds "or({0, 1}(x), =(x, 0), ≠(x, y), {5}(y), ≠(y, 1))";
  holds "or(=(y, 0), =(x(/, y)(*, y), x))";
  holds "or(not(x(>, 0)), 1(/, x)(>, 0))";
  unknown "=(x(/, x), 1)";
  (* The zeros are the values that are always tried. Others are found. *)
  wrong "proof(x => Number, =(*(x, x(-, 1), x(+, 1), x(-, 2), x(+, 2), x(-, 3), x(-, 1(/, 2)), x(-, 97), x(-, 55296), x(-, 1114112), x(-, 4)), 0))"
    "Number -3";
  bool "sub(Number, fn(x, =(x(*, 0), 0)))" "true";
  bool "=(Number, fn(x, and(Number(x), =(x(+, 1), 1(+, x)))))" "true";
  (* Too large to follow *)
  open_ "sq => fn(x, x(*, x))\nproof(x => Number, =(sq(sq(sq(sq(sq(sq(sq(x(+, 1)))))))), sq(sq(sq(sq(sq(sq(sq(1(+, x)))))))))) ";
  open_ "f => fn((n, x), if(=(n, 0), x, f(n(-, 1), x(+, 1))))\nproof(x => Number, =(f(100000, x), x(+, 100000)))";
  bool "f => fn((n, x), if(=(n, 0), x, f(n(-, 1), x(+, 1))))\nproof(x => Number, =(f(50, x), x(+, 50)))" "Theorem";
  (* Random laws about finite types. The members are known here, so the answer
     is too. *)
  Random.init 10;
  let pick a = a.(Random.int (Array.length a)) in
  let p = Printf.sprintf in
  let ctx = Interp.create (fst (recorder [])) in
  let value src =
    let m = Value.new_module "." in
    match Parser.session "" src with
    | [ Expr e ] -> Eval.eval ctx (Interp.env_of m) e
    | _ -> assert false
  in
  let set () =
    let ns = List.filter (fun _ -> Random.int 3 > 0) [ -1; 0; 1; 2; 3 ] in
    let s = p "{%s}" (String.concat ", " (List.map string_of_int ns)) in
    match Random.int 4 with
    | 0 -> (p "inter(%s, fn(x, >(x, 0)))" s, List.filter (fun n -> n > 0) ns)
    | 1 -> (p "diff(%s, {1})" s, List.filter (fun n -> n <> 1) ns)
    | 2 -> ("fn(x, or(=(x, 1), =(x, 2)))", [ 1; 2 ])
    | _ -> (s, ns)
  in
  let rec number d =
    if d = 0 then pick [| "x"; "y"; "x"; "y"; "0"; "1"; "2" |]
    else p "%s(%s, %s)" (pick [| "+"; "-"; "*" |]) (number (d - 1)) (number (d - 1))
  in
  let test () = p "%s(%s, %s)" (pick [| "<"; ">"; "="; "≠" |]) (number (Random.int 3)) (number 1) in
  let yes = ref 0 and no = ref 0 in
  for _ = 1 to 1_500 do
    let a, xs = set () and b, ys = set () in
    let one = test () and two = test () in
    let law =
      p "fn((x, y), %s)"
        (match Random.int 3 with
         | 0 -> p "or(%s, %s)" one two
         | 1 -> p "or(%s, not(%s))" one two
         | _ -> p "and(%s, %s)" one two)
    in
    let pairs = List.concat_map (fun x -> List.map (fun y -> Value.(Tuple [ int x; int y ])) ys) xs in
    let holds = value law in
    let true_ = List.for_all (fun v -> Eval.apply ctx holds v = Value.Bool true) pairs in
    let src = proof (p "×(%s, %s)" a b) law in
    let v, r, _ = both src in
    let ok =
      match v, r with
      | Passed, Ok _ -> incr yes; true_
      | Rejected i, Error m ->
        incr no;
        let shown = List.map (fun v -> "the law does not hold for " ^ Value.describe v)
            (List.filter (fun v -> Eval.apply ctx holds v = Value.Bool false) pairs) in
        m = Check.message i && List.mem i.text shown
      | _ -> false
    in
    check src ok (fun () -> p "%b, %s" true_ (shown v))
  done;
  check "random laws of both kinds" (!yes > 200 && !no > 200) (fun () -> p "%d true, %d false" !yes !no)

(* A set answers for every value. A map needs the key. *)
let membership () =
  let key k = "key " ^ k ^ " is not in the domain of the map" in
  passed "[{1, 2}(1), {1, 2}(3), {}(1), {(1, 2)}(1, 2), {(1, 2)}(2, 1), {[1]}([2])]"
    "[true, false, false, true, false, false]";
  passed "s => {1, 2}\n[s([]), s(\"a\"), get(s, 3), get({1, 2}, 3), set(1)(2)]"
    "[false, false, false, false, false]";
  (* A set of values never has a function as a member. That is no error, but
     the checker says so. Where that is not certain it says nothing. *)
  let never = "this is always false: a function is never a member of a set of values" in
  warned "s => {1, 2}\ns(neg)" never "false";
  warned "{1}(union)({2})" never "false";
  warned "{1}(<)" never "false";
  warned "f => fn(g, {1, 2}(g))\nf(abs)" never "false";
  passed "[{1}(2), map((1, true), (_, false))(neg), {1}(union, {2}), {(1, 2)}(neg, 2)]" "[false, false, false, false]";
  (* A plain value with a set or a map as op is looked up in it *)
  passed "[3(map(_ => 7)), [1, 2](map(_ => 0)), 3({1, 3}), false({2})]" "[7, 0, true, false]";
  rejected "{1}(union)(3)" "Boolean false is a value";
  passed "map((1, true))(2)" "false";
  passed "map((1, =(1, 1)))(2)" "false";
  passed "[union({1}, {2})(3), inter({1}, {2})(1), diff({1, 2}, {2})(2), domain(map((1, 5)))(2)]"
    "[false, false, false, false]";
  passed "filter({1, 2}, [1, 2, 3, 1])" "[1, 2, 1]";
  passed "f => fn((T, x), T(x))\n[f(Number, 1), f({1}, 2)]" "[true, false]";
  rejected "map((1, 2))(3)" (key "3");
  rejected "map((1, true), (2, false))(3)" (key "3");
  rejected "map((1, true), (2, 1(/, 0)))(3)" (key "3");
  rejected "map((1, 1(/, 0)), (2, true))(3)" (key "3");
  rejected "get(map((1, 2)), 3)" (key "3");
  passed "{\"red\", \"green\"}((1))" "false";
  passed "ok(true)(5)" "false";
  rejected "ok(1)(5)" (key "5");
  rejected "if(5, 1, 2)" (key "5");
  (* So is an `if`, but its condition is meant to be a Boolean. *)
  let condition = "an `if` condition that is not a Boolean is possible" in
  warned "if(5, true, true)" condition "false";
  warned "get(map((false, true), (true, true)), 5)" condition "false";
  warned "f => fn(c, if(c, true, true))\n[f(true), f(3)]" condition "[true, false]";
  passed "f => fn(c, if(c, 1, 2))\n[f(true), f(false)]" "[1, 2]";
  passed "f => fn(c, if(c, true, true))\n1" "1";
  passed "get(map((true, true), (7, true)), 5)" "false";
  let main body =
    Printf.sprintf "async(read(\"in\"), fn(s, log(p(s))))\np => fn(s, %s)" body
  in
  passed (main "{0, 1}(len(s))") "";
  passed (main "if({0, 1}(len(s)), 1, 2)") "";
  warned (main "map((4, true), (1, 5))(len(s))") "is not in the domain of the map" "";
  warned (main "map((1, =(len(s), 4)))(2)") "a key that is not in the domain of the map" "";
  warned (main "if(len(s), true, true)") condition "";
  warned (main "if(if(=(len(s), 4), 5, true), true, true)") condition "";
  warned (main "if(if(=(len(s), 9), 5, true), 1, 2)") "key 5 is not in the domain of the map" "";
  passed (main "if(and(=(len(s), 4), has({1, 2}, len(s))), 1, 2)") "";
  passed (main "if(if(=(len(s), 4), false, true), 1, 2)") "";
  (* What a value warns about is not lost when it was looked at before. *)
  warned (main "fn(m, (m(1), m(2)))(map((2, >(1(/, len(s)), 0))))") "division by zero" "";
  (* Random maps, keys and values, some of which depend on the file. The rule
     is written out here for the values that the file gives. *)
  Random.init 13;
  let pick a = a.(Random.int (Array.length a)) in
  let p = Printf.sprintf in
  let yes = ref 0 and missing = ref 0 in
  for _ = 1 to 2_000 do
    let n = Random.int 4 in
    let value () =
      pick [| ("true", Some true); ("true", Some true); ("true", Some true); ("false", Some false);
              ("7", None); ("=(n, n)", Some true); ("<(n, 2)", Some (n < 2)); ("≠(n, 1)", Some (n <> 1));
              ("=(1(/, n), 1)", if n = 0 then None else Some (n = 1)) |]
    in
    let keys = List.filter (fun _ -> Random.bool ()) [ 0; 1; 2; 3 ] in
    let entries = List.map (fun k -> (k, value ())) keys in
    let k, key = pick [| ("n", n); ("0", 0); ("1", 1); ("2", 2); ("n(+, 1)", n + 1) |] in
    let map = p "map(%s)" (String.concat ", " (List.map (fun (k, (v, _)) -> p "(%d, %s)" k v) entries)) in
    let call = p (pick [| format_of_string "%s(%s)"; "get(%s, %s)"; "fn((m, k), m(k))(%s, %s)" |]) map k in
    let src =
      if Random.int 3 = 0 then p "n => %d\n%s" n call
      else p "async(read(\"in\"), fn(s, f(len(s))))\nf => fn(n, write(\"out\", if(=(%s, true), \"y\", \"n\")))" call
    in
    let v, r, trace = both ~files:[ ("in", String.make n 'x') ] src in
    let file = contains src "write" in
    let want =
      match List.assoc_opt key entries with
      | Some ("7", _) -> `Value (if file then "n" else "7")
      | Some (_, Some b) -> `Value (if file then (if b then "y" else "n") else string_of_bool b)
      | Some (_, None) -> `Fails "division by zero"
      | None ->
        if List.for_all (fun (_, (_, v)) -> v = Some true) entries then
          `Value (if file then "n" else "false")
        else `Fails "is not in the domain of the map"
    in
    let ok =
      match want, r with
      | `Value w, Ok out -> incr yes; (if file then contains trace ("write out " ^ w) else out = w)
      | `Fails w, Error m -> incr missing; contains m w
      | _ -> false
    in
    check src ok (fun () -> show r ^ " " ^ trace);
    agree src v (Result.map ignore r |> Result.map (fun () -> ""));
    foreseen src v r
  done;
  check "random maps of both kinds" (!yes > 300 && !missing > 300) (fun () -> p "%d %d" !yes !missing)

(* Random polynomials. Two that agree on a grid with more points in each
   direction than their degree are the same, so here the answer is known. Each
   equation must be decided. *)
let polynomials () =
  Random.init 14;
  let p = Printf.sprintf in
  let rec poly d =
    match if d = 0 then Random.int 4 else 4 + Random.int 7 with
    | 0 -> ("x", fun (x, _, _) -> x)
    | 1 -> ("y", fun (_, y, _) -> y)
    | 2 -> ("z", fun (_, _, z) -> z)
    | 3 -> let n = Random.int 4 in (string_of_int n, fun _ -> Q.of_int n)
    | k ->
      let a, f = poly (d - 1) and b, g = poly (Random.int d) in
      let two op = fun v -> op (f v) (g v) in
      (match k with
       | 4 -> (p "+(%s, %s)" a b, two Q.add)
       | 5 -> (p "%s(-, %s)" a b, two Q.sub)
       | 6 -> (p "%s(*, %s)" a b, two Q.mul)
       | 7 -> (p "add(%s, %s)" a b, two Q.add)
       | 8 -> (p "neg(%s)" a, fun v -> Q.neg (f v))
       | 9 -> (p "%s(/, 2)" a, fun v -> Q.div (f v) (Q.of_int 2))
       | _ -> (p "fn(x, x(*, %s))(%s)" "3" a, fun v -> Q.mul (Q.of_int 3) (f v)))
  in
  (* The same polynomial, written in another way. *)
  let rewrite (a, f) =
    let b, _ = poly 1 in
    match Random.int 4 with
    | 0 -> (p "+(%s, %s)(-, %s)" b a b, f)
    | 1 -> (p "neg(%s(-, %s))(+, %s)" b a b, f)
    | 2 -> (p "%s(/, 2)(+, %s(/, 2))" a a, f)
    | _ -> (p "*(%s(+, 1), %s)(-, %s(*, %s))" b a b a, f)
  in
  let grid = List.init 9 (fun n -> Q.of_int (n - 4)) in
  let points =
    List.concat_map (fun x -> List.concat_map (fun y -> List.map (fun z -> (x, y, z)) grid) grid) grid
  in
  let types =
    [| ("Number", fun _ -> true); ("Number", fun _ -> true); ("Even", fun q -> Z.is_even (Q.num q));
       ("fn(x, >(x, 10))", fun _ -> true) |]
  in
  let same = ref 0 and different = ref 0 in
  for _ = 1 to 1_500 do
    let a, f = poly (Random.int 3) in
    let b, g = if Random.bool () then rewrite (a, f) else poly (Random.int 3) in
    let equal = List.for_all (fun v -> Q.equal (f v) (g v)) points in
    let hidden = Random.bool () in
    let t () = fst types.(Random.int (Array.length types)) in
    let op, law =
      match Random.int 5 with
      | 0 -> ("and(true, =", ")")
      | 1 -> ("and(=", ", true)")
      | 2 -> ("not(≠", ")")
      | _ -> ("=", "")
    in
    (* Most wrong equations fail for a value that is always tried. After
       multiplying with something that is 0 for these, only the proof can tell. *)
    let side s = if hidden then p "zeros(x)(*, %s)" s else s in
    let a = side a and b = side b in
    let src =
      p "add => fn((x, y), x(+, y))\nzeros => fn(x, *(x, x(-, 1), x(+, 1), x(-, 2), x(+, 2), x(-, 3), x(-, 1(/, 2)), x(-, 97), x(-, 55296), x(-, 1114112)))\nproof((x => %s, y => %s, z => %s), %s(%s, %s)%s)"
        (t ()) (t ()) (t ()) op a b law
    in
    let v, r, _ = both (prelude ^ "\n" ^ src) in
    let ok =
      match v, r with
      | Passed, Ok _ -> incr same; equal
      | Rejected i, Error m -> incr different; (not equal) && (not (is_gap i)) && m = Check.message i
      | _ -> false
    in
    check src ok (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  done;
  check "equations of both kinds" (!same > 300 && !different > 300) (fun () -> p "%d %d" !same !different)

(* Random laws with comparisons, and + and -. Each must be decided. What is
   proven is tried on a grid, and what is rejected fails in the interpreter. *)
let comparisons () =
  Random.init 15;
  let p = Printf.sprintf in
  let pick a = a.(Random.int (Array.length a)) in
  let half = Q.of_ints 1 2 in
  let grid = List.init 13 (fun n -> Q.mul half (Q.of_int (n - 6))) in
  let points =
    List.concat_map (fun x -> List.concat_map (fun y -> List.map (fun z -> (x, y, z)) grid) grid) grid
  in
  let rec term d =
    match if d = 0 then Random.int 4 else Random.int 10 with
    | 0 -> ("u", fun (x, _, _) -> x)
    | 1 -> ("v", fun (_, y, _) -> y)
    | 2 -> ("w", fun (_, _, z) -> z)
    | 3 -> let n = Random.int 3 in (string_of_int n, fun _ -> Q.of_int n)
    | k ->
      let a, f = term (d - 1) and b, g = term (d - 1) in
      let two op = fun v -> op (f v) (g v) in
      (match k with
       | 4 -> (p "max(%s, %s)" a b, two Q.max)
       | 5 -> (p "min(%s, %s)" a b, two Q.min)
       | 6 -> (p "+(%s, %s)" a b, two Q.add)
       | 7 -> (p "-(%s, %s)" a b, two Q.sub)
       | 8 -> (p "abs(%s)" a, fun v -> Q.abs (f v))
       | _ -> (p "%s(/, 2)" a, fun v -> Q.mul half (f v)))
  in
  let compare_ (a, f) (b, g) =
    let op, test =
      pick [| ("<", Q.lt); (">", Q.gt); ("=", Q.equal); ("≠", fun a b -> not (Q.equal a b)) |]
    in
    (p "%s(%s, %s)" op a b, fun v -> test (f v) (g v))
  in
  let not_ (a, f) = (p "not(%s)" a, fun v -> not (f v)) in
  let or_ l =
    (p "or(%s)" (String.concat ", " (List.map fst l)), fun v -> List.exists (fun (_, f) -> f v) l)
  in
  let two name op (a, f) (b, g) = (p "%s(%s, %s)" name a b, fun v -> op (f v) (g v)) in
  let max_ = two "max" Q.max and min_ = two "min" Q.min and plus = two "+" Q.add in
  let equal = two "=" Q.equal and less = two "<" Q.lt in
  (* Laws that are true, some with a mistake. *)
  let law () =
    let a = term 1 and b = term 1 and c = term 0 in
    let d = if Random.int 3 = 0 then term 1 else a in
    match Random.int 9 with
    | 0 -> equal (max_ a (max_ b c)) (max_ (max_ d b) c)
    | 1 -> equal (min_ a (max_ b c)) (max_ (min_ d b) (min_ a c))
    | 2 -> equal (plus (max_ a b) (min_ a b)) (plus d b)
    | 3 -> or_ [ less a b; equal d b; less b a ]
    | 4 -> or_ [ not_ (less a b); not_ (less b c); less d c ]
    | 5 -> or_ [ not_ (less a b); less (plus d c) (plus c b) ]
    | 6 ->
      let t = compare_ a b in
      let x, f = t and y, g = equal d a and z, h = less a b in
      (p "if(%s, %s, or(%s, true))" x y z, fun v -> if f v then g v else h v || true)
    | 7 -> or_ [ compare_ a b; not_ (compare_ d b) ]
    | _ -> or_ [ compare_ (term 2) (term 1); compare_ (term 1) (term 1) ]
  in
  let yes = ref 0 and no = ref 0 in
  for _ = 1 to 1_200 do
    let a, f = law () in
    (* Most values that are always tried are far from what matters here. *)
    let at = if Random.bool () then "0" else "1000(/, 7)" in
    let src =
      p "max => fn((x, y), if(x(>, y), x, y))\nmin => fn((x, y), if(x(<, y), x, y))\n\
         law => fn((u, v, w), %s)\nk => %s\n\
         proof((x => Number, y => Number, z => Number), law(x(-, k), y(-, k), z(-, k)))" a at
    in
    let v, r, _ = both src in
    let ok =
      match v, r with
      | Passed, Ok _ -> incr yes; List.for_all f points
      | Rejected i, Error m -> incr no; (not (is_gap i)) && m = Check.message i
      | _ -> false
    in
    check src ok (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  done;
  check "comparisons of both kinds" (!yes > 300 && !no > 200) (fun () -> p "%d %d" !yes !no)

(* Integer, and laws that need whole numbers. *)
let integers () =
  let bool src want = passed ("Odd => fn(x, and(Number(x), =(mod(x, 2), 1)))\nNat => fn(x, and(Integer(x), not(<(x, 0))))\n" ^ src) want in
  bool "[Integer(3), Integer(-3), Integer(1(/, 2)), Integer(\"a\"), Integer((1, 2)), Integer(neg)]"
    "[true, true, false, false, false, false]";
  bool "[=(Integer, fn(x, and(Number(x), =(mod(x, 1), 0)))), =(Integer, fn(x, and(Number(x), =(0, mod(x, 1))))), <(Integer, Number), <(Nat, Integer), <(Even, Integer), <({1, 2}, Integer), sub(Number, Integer), =(Integer, Even)]"
    "[true, true, true, true, true, true, false, false]";
  bool "[sub(List(Integer), List(Number)), sub(inter(Integer, Even), Nat), sub(Nat, Integer), sub(diff(Number, Integer), Number)]"
    "[true, false, true, true]";
  bool "Integer => {1, 2}\nInteger(3)" "false";
  bool "async(read(\"in\"), fn(s, log(if(Integer(len(s)), 1, 2))))" "";
  bool "[Magma(Integer, +), Monoid(Integer, *, 1), Magma(Even, +), Magma(Even, *), Magma(Odd, +), Magma(Odd, *), Magma(Integer, /)]"
    "[true, true, true, true, false, true, false]";
  bool "add => fn((x, y), mod(x(+, y), 5))\nclaim(Monoid({0, 1, 2, 3, 4}, add, 0))\nclaim(Semigroup(Integer, add))\nadd(4, 4, 4)" "2";
  let holds t law = bool ("proof(x => " ^ t ^ ", (" ^ law ^ ")(x))") "Theorem" in
  holds "Integer" "fn(x, or(Even(x), Odd(x)))";
  holds "Number" "fn(x, =(x, div(x, 3)(*, 3)(+, mod(x, 3))))";
  holds "Number" "fn(x, =(x, div(x, -3)(*, -3)(+, mod(x, -3))))";
  holds "Number" "fn(x, =(divmod(x, 7), (div(x, 7), mod(x, 7))))";
  holds "Integer" "fn(x, =(div(div(x, 2), 3), div(x, 6)))";
  holds "×(Integer, Integer)" "fn((x, y), ≠(*(6, x)(+, *(9, y)), 5))";
  holds "×(Integer, Integer)" "fn((x, y), =(mod(x(*, y), 2), mod(mod(x, 2)(*, mod(y, 2)), 2)))";
  holds "Integer" "fn(x, or(<(x, 11), >(x, 13), =(x, 11), =(x, 12), =(x, 13)))";
  holds "Even" "fn(x, Integer(x(/, 2)))";
  holds "×(Nat, Nat)" "fn((x, y), or(not(x(<, y)), not(y(<, x(+, 1)))))";
  (* The example of the Omega test: there are fractions, but no whole numbers. *)
  let omega = "fn((x, y), or(<(*(11, x)(+, *(13, y)), 27), >(*(11, x)(+, *(13, y)), 45), <(*(7, x)(-, *(9, y)), -10), >(*(7, x)(-, *(9, y)), 4)))" in
  holds "×(Integer, Integer)" omega;
  bool ("sub(×(Number, Number), " ^ omega ^ ")") "false";
  rejected "proof(x => Number, or(not(Integer(x)), ≠(mod(x, 1000), 567), <(x, 5000)))" "the law does not hold for Number 5567";
  rejected "proof(x => Integer, ≠(mod(x, 77), 60))" "the law does not hold for Number";
  (* Congruence, as in examples/lib/prelude.axm. Its laws are proven there. *)
  let congruent = "congruent => fn(n, fn((a, b), =(mod(a(-, b), n), 0)))\n" in
  bool (congruent ^ "[congruent(5)(12, 2), congruent(12)(-7, 5), congruent(-5)(12, 2), congruent(12)(5, 6)]")
    "[true, true, true, false]";
  let implies n m =
    Printf.sprintf "%sproof((a => Integer, b => Integer, congruent(%d)(a, b)), congruent(%d)(a, b))" congruent n m
  in
  bool (implies 6 3) "Theorem";
  rejected (implies 3 6) "the law does not hold for tuple (0, 3)";
  rejected (congruent ^ "congruent(0)(3, 3)") "division by zero";
  (* Linear.solve says yes and no exactly where there are and are not whole
     numbers. In a box they can all be tried. *)
  Random.init 16;
  let some = ref 0 and none = ref 0 in
  for n = 1 to 6_000 do
    let count = 1 + Random.int 3 in
    let box = 1 + Random.int 5 in
    let between a b = a + Random.int (b - a + 1) in
    let line () = (List.init count (fun _ -> between (-7) 7), between (-20) 20) in
    let relation () = match Random.int 5 with 0 -> Linear.Zero | 1 -> Negative | _ -> Not_positive in
    let lines = List.init (1 + Random.int 4) (fun _ -> (relation (), line ())) in
    let poly (ks, c) =
      List.fold_left Poly.add (Poly.constant (Q.of_int c))
        (List.mapi (fun i k -> Poly.scale (Q.of_int k) (Poly.variable i)) ks)
    in
    let sides =
      List.concat
        (List.init count (fun i ->
             let unit k = List.init count (fun j -> if i = j then k else 0) in
             [ (Linear.Not_positive, (unit 1, -box)); (Not_positive, (unit (-1), -box)) ]))
    in
    let all = lines @ sides in
    let fits xs =
      List.for_all
        (fun (r, (ks, c)) ->
          let v = List.fold_left2 (fun s k x -> Q.add s (Q.mul (Q.of_int k) x)) (Q.of_int c) ks xs in
          match r with
          | Linear.Zero -> Q.sign v = 0
          | Negative -> Q.sign v < 0
          | Not_positive -> Q.sign v <= 0)
        all
    in
    let rec points k =
      if k = 0 then [ [] ]
      else
        List.concat_map
          (fun p -> List.init ((2 * box) + 1) (fun x -> Q.of_int (x - box) :: p)) (points (k - 1))
    in
    (* In every other round, only variable 0 is whole. *)
    let integer i = n mod 2 = 0 || i = 0 in
    let answer =
      Linear.solve ~spend:ignore ~integer count (fun _ _ _ -> Q.zero)
        (List.map (fun (r, l) -> (r, poly l)) all)
    in
    let exists = List.exists fits (points count) in
    let ok =
      match answer with
      | Some xs ->
        incr some;
        fits xs && (List.mapi (fun i x -> (not (integer i)) || Range.is_whole x) xs |> List.for_all Fun.id)
      | None -> incr none; not exists
    in
    check (Printf.sprintf "conditions %d" n) ok (fun () ->
        String.concat "; "
          (List.map (fun (_, (ks, c)) -> String.concat " " (List.map string_of_int (ks @ [ c ]))) all))
  done;
  check "conditions of both kinds" (!some > 1_000 && !none > 1_000) (fun () -> Printf.sprintf "%d %d" !some !none);
  (* Random laws. As in comparisons, each must be decided. *)
  let p = Printf.sprintf in
  let pick a = a.(Random.int (Array.length a)) in
  let floor_div n q = Range.floor (Q.div q (Q.of_int n)) in
  let rec term d =
    match if d = 0 then Random.int 3 else 3 + Random.int 6 with
    | 0 -> ("x", fst)
    | 1 -> ("y", snd)
    | 2 -> let n = Random.int 4 in (string_of_int n, fun _ -> Q.of_int n)
    | k ->
      let a, f = term (d - 1) and b, g = term (d - 1) in
      let n = 2 + Random.int 4 in
      (match k with
       | 3 -> (p "%s(+, %s)" a b, fun v -> Q.add (f v) (g v))
       | 4 -> (p "%s(-, %s)" a b, fun v -> Q.sub (f v) (g v))
       | 5 -> (p "%s(*, %d)" a n, fun v -> Q.mul (f v) (Q.of_int n))
       | 6 -> (p "div(%s, %d)" a n, fun v -> floor_div n (f v))
       | _ -> (p "mod(%s, %d)" a n, fun v -> Q.sub (f v) (Q.mul (Q.of_int n) (floor_div n (f v)))))
  in
  let types =
    [| ("Integer", Range.is_whole); ("Number", fun _ -> true);
       ("Even", fun q -> Range.is_whole (Q.div q (Q.of_int 2)));
       ("Nat", fun q -> Range.is_whole q && Q.sign q >= 0) |]
  in
  let grid = List.init 49 (fun n -> Q.of_ints (n - 24) 2) in
  let yes = ref 0 and no = ref 0 in
  for _ = 1 to 700 do
    let s, in_s = pick types and t, in_t = pick types in
    let two = let a, f = term 1 and b, g = term 1 in ((a, f), (b, g)) in
    let (a, f), (b, g) = two in
    let n = 2 + Random.int 4 and c = Random.int 5 in
    let modulo q = Q.sub q (Q.mul (Q.of_int n) (floor_div n q)) in
    let src, law =
      match Random.int 6 with
      | 0 -> (p "=(mod(%s(+, %s), %d), mod(mod(%s, %d)(+, %s), %d))" a b n a n b n, fun v -> Q.equal (modulo (Q.add (f v) (g v))) (modulo (Q.add (modulo (f v)) (g v))))
      | 1 -> (p "or(<(%s, %s), >(%s, %s(-, 1)))" a b a b, fun v -> Q.lt (f v) (g v) || Q.gt (f v) (Q.sub (g v) Q.one))
      | 2 -> (p "or(not(<(%s, %s)), not(<(%s, %s(+, 1))))" a b b a, fun v -> not (Q.lt (f v) (g v) && Q.lt (g v) (Q.add (f v) Q.one)))
      | 3 -> (p "≠(mod(%s, %d), %d)" a n c, fun v -> not (Q.equal (modulo (f v)) (Q.of_int c)))
      | 4 -> (p "Integer(%s)" a, fun v -> Range.is_whole (f v))
      | _ -> (p "or(=(%s, %s), ≠(mod(%s, %d), mod(%s, %d)), >(abs(%s(-, %s)), %d))" a b a n b n a b (n - 1),
              fun v -> Q.equal (f v) (g v) || not (Q.equal (modulo (f v)) (modulo (g v))) || Q.gt (Q.abs (Q.sub (f v) (g v))) (Q.of_int (n - 1)))
    in
    let src = p "Nat => fn(x, and(Integer(x), not(<(x, 0))))\nproof((x => %s, y => %s), %s)" s t src in
    let v, r, _ = both (prelude ^ "\n" ^ src) in
    let true_ =
      List.for_all
        (fun x -> (not (in_s x)) || List.for_all (fun y -> (not (in_t y)) || law (x, y)) grid) grid
    in
    let ok =
      match v, r with
      | Passed, Ok _ -> incr yes; true_
      | Rejected i, Error m -> incr no; (not (is_gap i)) && m = Check.message i
      | _ -> false
    in
    check src ok (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  done;
  check "laws of whole numbers of both kinds" (!yes > 100 && !no > 100) (fun () -> p "%d %d" !yes !no)

(* Has a * y + b = 0 a solution y for every x? The answer for one x is easy to
   find here, so what the checker says can be tested. *)
let solutions () =
  Random.init 17;
  let p = Printf.sprintf in
  let pick a = a.(Random.int (Array.length a)) in
  let yes = ref 0 and no = ref 0 and open_ = ref 0 in
  let types =
    [| ("Number", fun _ -> true); ("Integer", Range.is_whole);
       ("Even", fun q -> Range.is_whole (Q.div q (Q.of_int 2)));
       ("diff(Number, {0})", fun q -> Q.sign q <> 0); ("fn(x, and(Number(x), >(x, 0)))", fun q -> Q.sign q > 0) |]
  in
  let grid = List.init 97 (fun n -> Q.of_ints (n - 48) 4) in
  for _ = 1 to 1_000 do
    let n () = Q.of_int (Random.int 7 - 3) in
    let a0 = n () and b1 = n () and b0 = pick [| Q.zero; n () |] in
    let a1 = pick [| Q.zero; Q.zero; n () |] in
    let s, in_s = pick types and t, in_t = pick types in
    let line k c x = Q.add (Q.mul k x) c in
    let solved x =
      let a = line a1 a0 x and b = line b1 b0 x in
      if Q.sign a = 0 then Q.sign b = 0 else in_t (Q.div (Q.neg b) a)
    in
    let text k c = p "x(*, %s)(+, %s)" (Q.to_string k) (Q.to_string c) in
    let src =
      p "proof(x => %s, not(sub(inter(%s, fn(y, =(%s(*, y)(+, %s), 0))), {})))" s t (text a1 a0) (text b1 b0)
    in
    let v, r, _ = both (prelude ^ "\n" ^ src) in
    let ok =
      match v, r with
      | Passed, Ok _ -> incr yes; List.for_all (fun x -> (not (in_s x)) || solved x) grid
      | Rejected i, Error _ when is_gap i -> incr open_; true
      | Rejected i, Error m ->
        incr no;
        let start = String.rindex i.text ' ' + 1 in
        let x = Q.of_string (String.sub i.text start (String.length i.text - start)) in
        m = Check.message i && in_s x && not (solved x)
      | _ -> false
    in
    check src ok (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  done;
  check "equations with and without solutions" (!yes > 100 && !no > 300 && !open_ < 50) (fun () ->
      p "%d %d %d" !yes !no !open_)

(* Claims about structures, and what they allow. *)
(* Category (section 16) *)
let functions () =
  let defs =
    "Two => {0, 1}\nBits => {true, false}\nff => →(Bits, Bits)\nbelow => fn(n, fn(x, and(Integer(x), not(<(x, 0)), <(x, n))))\n\
     FinSet => ({1, 2}, fn((a, b), →(below(a), below(b))), ., fn(a, id))\nI => (fn(a, a), fn(f, f))\n"
  in
  let is src want = passed (defs ^ src) (string_of_bool want) in
  let wrong src why = rejected (defs ^ src) why in
  let open_ src what = rejected (defs ^ src) what in
  (* Members *)
  is "ff(not)" true;
  is "ff(id)" true;
  is "ff(neg)" false;
  is "ff(3)" false;
  is "ff({true})" true;
  is "ff(map((true, false), (false, 3)))" false;
  is "ff(map((true, false)))" false;
  is "→({}, Two)(neg)" true;
  is "→(Two, {})(neg)" false;
  is "→(Number, Number)(neg)" true;
  is "→(Number, Bits)(fn(x, true))" true;
  is "→(Number, Number)(fn(x, 1(/, x)))" false;
  is "→(Number, Integer)(fn(x, x(/, 2)))" false;
  is "→(×(Integer, Integer), Integer)(*)" true;
  is "→({1, 3}, Number)(map((1, 2), (3, 4)))" true;
  is "→(Two, ff)(map((0, not), (1, id)))" true;
  is "→(Two, ff)(map((0, not), (1, neg)))" false;
  is "sub(→(Number, Integer), →(Integer, Number))" true;
  is "sub(→(Number, Number), →(Number, Integer))" false;
  is "sub(→(Two, Two), →(Two, {0}))" false;
  is "sub(→(Two, {}), {})" true;
  is "=(→(Two, Bits), →({1, 0}, {false, true}))" true;
  wrong "→(3, Number)" "`functions` expects a type or a set, got Number 3";
  wrong "→(Number, 3)" "`functions` expects a type or a set, got Number 3";
  wrong "→(Number)" "`functions` takes 2 argument(s), got 1";
  (* All functions between finite types *)
  passed (defs ^ "proof((f => ff, x => Bits), =(f(f(f(x))), f(x)))") "Theorem";
  passed (defs ^ "proof(x => ff, ff(x))") "Theorem";
  passed (defs ^ "proof((f => →(Two, Two), g => →(Two, Two)), →(Two, Two)(.(f, g)))") "Theorem";
  passed (defs ^ "proof(x => below(3), or(=(x, 0), =(x, 1), =(x, 2)))") "Theorem";
  wrong "proof((f => ff, x => Bits), =(f(f(x)), x))" "the law does not hold for tuple (fn(x, map((true, true), (false, true))(x)), false)";
  wrong "proof((f => ff, x => Bits), =(f(f(x)), f(x)))" "the law does not hold for tuple (fn(x, map((true, false), (false, true))(x)), true)";
  wrong "proof(f => ff, sub(f, Bits))" "the law does not hold for function fn(_, true)";
  (* A member may do anything with other values: these laws are false. *)
  wrong "proof(f => →(Two, Two), not(→(Number, Number)(f)))" "the law does not hold for function fn(_, 0)";
  wrong "proof(f => ff, not(→(Number, Bits)(f)))" "the law does not hold for";
  (* ... and nothing is known about this one. *)
  rejected (defs ^ "proof(f => →(Two, Two), not(→({5}, {6})(f)))") "this proof has a gap";
  rejected (defs ^ "proof(f => →(Two, Two), =(domain(f), Two))") "this proof has a gap";
  (* A map with these results may have more entries, or be compared to a map. *)
  let more = "map((0, 0), (1, 0), (2, 5))" in
  List.iter
    (fun law -> rejected (defs ^ "proof(f => →(Two, Two), " ^ law ^ ")") "this proof has a gap")
    [ "not(=(f, " ^ more ^ "))"; "≠(" ^ more ^ ", f)"; "not({" ^ more ^ "}(f))"; "not({(1, " ^ more ^ ")}(1, f))";
      "map((" ^ more ^ ", false), (_, true))(f)"; "not(→({0}, {3})(fn(x, len(domain(f)))))" ];
  List.iter
    (fun law ->
      let r, _ = run (defs ^ "sub(→(Two, Two), fn(f, " ^ law ^ "))") in
      check ("not decided: " ^ law) (match r with Error m -> contains m "cannot decide whether" | _ -> false) (fun () -> show r))
    [ "not(=(f, " ^ more ^ "))"; "map((" ^ more ^ ", false), (_, true))(f)" ];
  wrong "proof(f => →({}, Two), not(Tagged(f)))" "the law does not hold for Map map((\"ok\", 1))";
  passed (defs ^ "proof(f => →(Two, Two), not(=(f, 3)))") "Theorem";
  passed (defs ^ "proof(f => →({}, Two), →({}, {})(f))") "Theorem";
  (let r, _ = run (defs ^ "T => fn(x, or(=(x, 1), →(Two, defer(T))(x)))\nU => fn(x, or(=(x, 1), →(Two, defer(U))(x), =(x, 2)))\nsub(T, U)") in
   check "a loop of functions" (match r with Error m -> contains m "cannot decide whether" | _ -> false) (fun () -> show r));
  (* Morphisms are compared pointwise, but only there. *)
  passed (defs ^ "claim(Category(FinSet))") "";
  passed (defs ^ "claim(Functor(FinSet, FinSet, fn(a, a), fn(f, f)))") "";
  passed (defs ^ "claim(NatTrans(FinSet, FinSet, I, I, fn(a, id)))") "";
  wrong "claim(NatTrans(FinSet, FinSet, I, I, fn(a, fn(x, 0))))" "η is not natural for function fn(x, map((0, 1))(x)), with the objects tuple (1, 2)";
  let cat rest = "claim(Category({1, 2}, fn((a, b), →(below(a), below(b))), " ^ rest ^ "))" in
  wrong (cat "fn((f, g), .(g, f)), fn(a, id)") "the composition is not a morphism for tuple";
  wrong (cat "., fn(a, fn(x, 0))") "the identity is not neutral for function fn(x, map((0, 1))(x)), with the objects tuple (1, 2)";
  wrong "claim(Category({1}, fn((a, b), →(Number, Number)), ., fn(a, fn(x, 0))))" "the identity is not neutral for function fn(_, 1)";
  open_ "claim(Category({1}, fn((a, b), →(Number, Number)), ., fn(a, id)))" "the claim Category is not proven";
  passed (defs ^ "Category({1}, fn((a, b), →(Two, →(Two, Two))), fn((f, g), f), fn(a, fn(x, id)))") "false";
  passed (defs ^ "claim(Category({1}, fn((a, b), →({0}, →(Two, Two))), fn((f, g), fn(x, .(f(x), g(x)))), fn(a, fn(x, id))))") "";
  wrong "=(fn(x, x), fn(y, y))" "cannot"

let axm () =
  let defs =
    "Either => fn((e, a), fn(m, and(Tagged(m), match(map((\"left\", e), (\"right\", a), (_, fn(_, false))), m))))\n\
     may => fn(f, fn(m, match(map((\"just\", .(just, f)), (\"nothing\", fn((), nothing))), m)))\n\
     eit => fn(f, fn(m, match(map((\"right\", .(right, f)), (\"left\", left)), m)))\n\
     eff => fn(f, fn(e, match(map((\"ok\", .(ok, f)), (\"err\", err), (\"deferred\", fn(d, async(d, .(ok, f))))), e)))\n\
     lis => fn(f, fn(xs, lmap(f, xs)))\nLL => (List, lis)\n\
     duo => fn(f, fn((x, y), (f(x), f(y))))\nDuo => fn(a, ×(a, a))\nDD => (Duo, duo)\nMM => (Maybe, may)\nII => (fn(a, a), fn(f, f))\n\
     Obj => fn((o, h, c, i), o)(Axm)\nOne => ({1}, fn((a, b), {()}), fn((f, g), ()), fn(a, ()))\n\
     Or => fn(t, (fn(a, fn(m, and(Tagged(m), match(map((\"left\", t), (\"right\", a)), m)))), eit))\n"
  in
  let is claim = passed (defs ^ claim) "true"; passed (defs ^ "claim(" ^ claim ^ ")") "" in
  let wrong claim why = passed (defs ^ claim) "false"; rejected (defs ^ "claim(" ^ claim ^ ")") why in
  let open_ claim what = rejected (defs ^ "claim(" ^ claim ^ ")") ("is not proven: " ^ what) in
  let functor_ f = "Functor(Axm, Axm, " ^ f ^ ")" and natural f = "NatTrans(Axm, Axm, " ^ f ^ ")" in
  is "Category(Axm)";
  (* A number with a set or a map as op, in the prover. A claim that passes is
     also followed by the kernel. *)
  is (functor_ "fn(a, Number), fn(f, fn(n, 3(map(_ => n))))");
  is (functor_ "fn(a, Number), fn(f, fn(n, if(3({3}), n, 0)))");
  List.iter
    (fun f -> is (functor_ f))
    [ "fn(a, a), fn(f, f)"; "Maybe, may"; "fn(a, Either(String, a)), eit"; "Duo, duo";
      "fn(a, Maybe(Maybe(a))), .(may, may)"; "fn(a, Maybe(×(a, a))), .(may, duo)";
      "fn(a, →(Number, a)), fn(f, fn(g, .(f, g)))"; "fn(a, Number), fn(f, id)";
      "fn(a, →(Number, ×(a, Number))), fn(f, fn(s, fn(n, fn((x, m), (f(x), m))(s(n)))))";
      "Maybe, fn(f, fn(m, match(map((\"just\", fn(x, just(f(x)))), (_, fn(x, nothing))), m)))";
      "fn(a, Maybe({})), fn(f, fn(x, nothing))"; "fn(a, {1, 2}), fn(f, fn(x, if(=(x, 1), 1, 2)))" ];
  is "Functor(Axm, One, fn(a, 1), fn(f, ()))";
  List.iter
    (fun f -> is (natural f))
    [ "II, II, fn(a, id)"; "II, MM, fn(a, just)"; "II, MM, fn(a, fn(x, nothing))"; "DD, II, fn(a, fst)"; "DD, DD, fn(a, swap)";
      "DD, DD, fn(a, fn((x, y), (x, x)))"; "II, DD, fn(a, fn(x, (x, x)))";
      "(fn(a, Maybe(Maybe(a))), .(may, may)), MM, fn(a, fn(m, match(map((\"just\", id), (\"nothing\", fn((), nothing))), m)))" ];
  (* False for some types *)
  wrong "Category(fn((o, h, c, i), (o, h, .., i))(Axm))" "the composition is not a morphism for tuple";
  wrong "Category(fn((o, h, c, i), (o, h, c, fn(a, fn(x, 0))))(Axm))" "the identity is not a morphism from Map map((false, true), (true, true)) to itself";
  wrong (functor_ "fn(a, 3), may") "F does not give an object for Map map((0, true), (1, true))";
  wrong (functor_ "Maybe, fn(f, id)") "fmap does not give a morphism for";
  wrong (functor_ "Maybe, fn(f, fn(m, nothing))") "fmap does not keep the identity of Map map((0, true), (1, true))";
  wrong (functor_ "Duo, fn(f, fn((x, y), (f(y), f(x))))") "fmap does not keep the identity of";
  wrong (functor_ "Duo, fn(f, fn((x, y), (f(x), f(x))))") "fmap does not keep the identity of";
  wrong (functor_ "fn(a, →(a, Number)), fn(f, fn(g, .(g, f)))") "fmap does not give a morphism for";
  wrong (functor_ "fn(a, fn(m, or(=(m, 0), a(m)))), fn(f, fn(m, if(=(m, 0), 0, f(m))))") "fmap does not keep the composition for";
  wrong (natural "II, MM, fn(a, fn(x, if(Number(x), nothing, just(x))))") "η is not natural for";
  wrong (natural "DD, II, fn(a, if(a(0), fst, snd))") "η is not natural for";
  wrong (natural "MM, II, fn(a, id)") "η does not give a morphism for Map map((0, true), (1, true))";
  wrong (functor_ "fn(a, Either(a, a)), fn(f, fn(m, match(map((\"right\", .(left, f)), (\"left\", .(right, f))), m)))")
    "fmap does not keep the identity of";
  is (natural "Or({1}), Or({1}), fn(a, id)");
  wrong (natural "Or({1}), Or({2}), fn(a, id)") "η does not give a morphism for";
  is (functor_ "fn(a, fn(m, and(Tagged(m), match(map((\"some\", a)), m)))), fn(f, fn(m, match(map((\"some\", fn(x, map((\"some\", f(x)))))), m)))");
  wrong (natural "II, DD, fn(a, fn(x, (x, 0)))") "η does not give a morphism for";
  wrong
    (functor_
       "fn(a, fn(m, and(Tagged(m), match(map((\"just\", a), (_, fn(_, true))), m)))), fn(f, fn(m, match(map((\"just\", .(just, f)), (_, fn(x, nothing))), m)))")
    "fmap does not keep the identity of";
  open_ (functor_ "Effect, fn(f, fn(e, match(map((\"ok\", .(ok, f)), (\"err\", err), (\"deferred\", fn(d, map((\"deferred\", d))))), e)))")
    "fmap gives morphisms, fmap keeps the identities, fmap keeps the composition";
  (* Lists *)
  List.iter
    (fun f -> is (functor_ f))
    [ "List, lis"; "fn(a, List(List(a))), .(lis, lis)"; "fn(a, List(Maybe(a))), .(lis, may)";
      "fn(a, Maybe(List(a))), .(may, lis)"; "fn(a, String), fn(f, id)";
      "fn(a, ×(String, List(a))), fn(f, fn((s, xs), (s, lmap(f, xs))))";
      "fn(a, →(Number, List(a))), fn(f, fn(g, .(lis(f), g)))"; "fn(a, List({})), fn(f, fn(xs, []))" ];
  List.iter
    (fun f -> is (natural f))
    [ "LL, MM, fn(a, fn(xs, get(map(([], nothing), (_, just(head(xs)))), xs)))"; "II, LL, fn(a, fn(x, [x]))";
      "DD, LL, fn(a, fn((x, y), [x, y, x]))"; "MM, LL, fn(a, fn(m, match(map((\"just\", fn(x, [x])), (\"nothing\", fn((), []))), m)))";
      "LL, LL, fn(a, fn(xs, if(=(xs, []), [], tail(xs))))"; "LL, LL, fn(a, fn(xs, if(≠(xs, []), [head(xs), head(xs)], xs)))" ];
  wrong (functor_ "List, fn(f, fn(xs, []))") "fmap does not keep the identity of";
  wrong (functor_ "List, fn(f, fn(xs, xs))") "fmap does not give a morphism for";
  wrong (functor_ "List, fn(f, fn(xs, fold(fn((acc, x), cat([f(x)], acc)), [], xs)))") "fmap does not keep the identity of";
  wrong (functor_ "List, fn(f, fn(xs, snd(lmap(neg, xs), lmap(f, xs))))") "fmap does not give a morphism for";
  wrong (functor_ "fn(a, List(Number)), fn(f, fn(xs, lmap(abs, xs)))") "fmap does not keep the identity of";
  wrong (functor_ "fn(a, List(×(a, a))), fn(f, fn(xs, lmap(fn((x, y), (f(y), f(x))), xs)))") "fmap does not keep the identity of";
  wrong (functor_ "fn(a, ×(List(a), List(a))), fn(f, fn((xs, ys), (lmap(f, ys), lmap(f, xs))))") "fmap does not keep the identity of";
  wrong (functor_ "List, fn(f, fn(xs, if(=(xs, []), [], [f(head(xs))])))") "fmap does not keep the identity of";
  wrong (natural "II, (fn(a, List(Number)), fn(f, id)), fn(a, fn(x, [snd(x, true)]))") "η does not give a morphism for";
  wrong (natural "LL, II, fn(a, head)") "η does not give a morphism for";
  wrong (natural "LL, LL, fn(a, tail)") "η does not give a morphism for";
  wrong (natural "LL, LL, fn(a, fn(xs, filter(Number, xs)))") "η is not natural for";
  wrong (natural "LL, MM, fn(a, fn(xs, if(=(xs, []), nothing, just(head(tail(xs))))))") "η does not give a morphism for";
  open_ (functor_ "List, fn(f, fn(xs, tail(cat([0], lmap(f, xs)))))") "fmap gives morphisms";
  open_ (natural "LL, LL, fn(a, fn(xs, cat(xs, xs)))") "η gives morphisms, naturality";
  wrong
    ("NatTrans(Axm, Axm, (fn(a, ×(List({}), a)), fn(f, fn((xs, y), (xs, f(y))))), (fn(a, ×(List(Number), Number)), fn(f, id)), \
      fn(a, fn((xs, y), (lmap(fn(y, if(=(y, 1), 1, 1)), xs), y))))")
    "η does not give a morphism for";
  (* A function from {} says nothing about the other part. *)
  (let k part =
     "NatTrans(Axm, Axm, II, (fn(a, ×(→({}, Number), Number)), fn(f, id)), fn(a, fn(x, (fn(y, if(=(y, 1), 1, 1)), " ^ part ^ "))))"
   in
   is (k "0");
   wrong (k "true") "η does not give a morphism for Map map((0, true), (1, true))");
  (* Not understood *)
  open_ (functor_ "Effect, eff") "fmap gives morphisms, fmap keeps the identities, fmap keeps the composition";
  open_ (natural "II, II, fn(a, if(a(0), fn(x, x), fn(x, x)))") "η gives morphisms, naturality";
  (* A function can tell a map k from .(k, id), so this is not a functor. *)
  open_ (functor_ "fn(a, →(→(a, Number), Number)), fn(f, fn(c, fn(k, c(.(k, f)))))") "fmap keeps the identities";
  (* What depends on the value of x is not known. *)
  open_ (natural "II, II, fn(a, fn(x, if(Number(x), if(<(x, 5), x, 7), x)))") "η gives morphisms, naturality";
  open_ (natural "II, MM, fn(a, fn(x, if(=(x, 9), nothing, just(x))))") "η gives morphisms, naturality";
  (* The objects of Axm are not a type. *)
  List.iter
    (fun use -> rejected (defs ^ use) "the types of Axm are not a type")
    [ "Obj(Number)"; "has(Obj, Number)" ];
  passed (defs ^ "Number(Axm)") "false"

let categories () =
  let defs =
    "under => fn((a, b), if(>(a, b), {}, {()}))\nbefore => fn((a, b), if(<(a, b), {()}, {}))\n\
     near => fn((a, b), if(<(abs(-(a, b)), 2), {()}, {}))\nonly => fn((f, g), ())\ntop => fn(a, ())\n\
     one => fn((T, op, e), ({()}, fn((a, b), T), op, fn(a, e)))\nfirst => fn((x, y), x)\n\
     mid => fn((x, y), if(=(x, 0), y, if(=(y, 0), x, x(-, y))))\n\
     M2 => ×(Number, Number, Number, Number)\nmm => fn((p, q), row(p)(q))\n\
     row => fn((a, b, c, d), fn((e, f, g, h), (+(*(a, e), *(b, g)), +(*(a, f), *(b, h)), +(*(c, e), *(d, g)), +(*(c, f), *(d, h)))))\n"
  in
  let is cat want =
    passed (defs ^ "Category(" ^ cat ^ ")") (string_of_bool want);
    if want then passed (defs ^ "claim(Category(" ^ cat ^ "))") ""
  in
  let wrong cat why =
    is cat false;
    let src = prelude ^ "\n" ^ defs ^ "claim(Category(" ^ cat ^ "))" in
    let v, r, _ = both src in
    let ok = match v, r with Rejected i, Error m -> contains i.text why && m = Check.message i | _ -> false in
    check ("wrong claim: " ^ src) ok (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  in
  let open_ cat what = rejected (defs ^ "claim(Category(" ^ cat ^ "))") ("the claim Category is not proven: " ^ what) in
  is "{1, 2, 3}, under, only, top" true;
  is "{}, under, only, top" true;
  is "one(Number, +, 0)" true;
  is "one({true, false}, and, true)" true;
  is "{7}, fn((a, b), M2), mm, fn(a, (1, 0, 0, 1))" true;
  is "{1, 2}, map(((1, 1), {0}), ((2, 2), {0}), (_, {})), fn((f, g), 0), map((1, 0), (2, 0))" true;
  (* Each law on its own *)
  wrong "{1, 2, 3}, before, only, top" "the identity is not a morphism from Number 1 to itself";
  wrong "{1, 2, 3}, near, only, top"
    "the composition is not a morphism for tuple ((), ()), with the objects tuple (1, 2, 3)";
  wrong "one({0, 1}, +, 0)" "the composition is not a morphism for tuple (1, 1)";
  wrong "one(Number, first, 0)" "the identity is not neutral for Number 1";
  wrong "one(Number, fn((x, y), y), 0)" "the identity is not neutral for Number 1";
  wrong "one(Number, mid, 0)" "the composition is not associative for tuple";
  wrong "{7}, fn((a, b), M2), mm, fn(a, (1, 0, 0, 2))" "the identity is not neutral for tuple";
  (* The arguments of comp are the right way round: 1 to 2, and then 2 to 3. *)
  is "{1, 2, 3}, fn((a, b), if(>(a, b), {}, {(a, b)})), fn((f, g), (fst(g), snd(f))), fn(a, (a, a))" true;
  wrong "{1, 2, 3}, fn((a, b), if(>(a, b), {}, {(a, b)})), fn((f, g), (fst(f), snd(g))), fn(a, (a, a))"
    "the composition is not a morphism for tuple ((1, 2), (1, 1)), with the objects tuple (1, 1, 2)";
  (* Infinitely many objects: rejected with a counterexample, else open *)
  wrong "Number, before, only, top" "the identity is not a morphism from Number 0 to itself";
  open_ "Number, fn((a, b), if(=(a, b), {()}, {})), only, top" "the composition of two morphisms is a morphism";
  open_ "{1}, fn((a, b), fn(f, =(f, neg))), ., fn(a, id)" "the identities are morphisms";
  is "{1}, fn((a, b), List(Number)), cat, fn(a, [])" true;
  open_ "{1}, fn((a, b), List(Number)), fn((x, y), fold(fn((l, c), [c] ++ l), y, fold(fn((l, c), [c] ++ l), [], x))), fn(a, [])" "neutral identities, associativity";
  rejected (defs ^ "claim(Category({1}, 3, only, top))") "`Category` expects a function, got Number 3";
  rejected (defs ^ "claim(Category(3, under, only, top))") "`Category` expects a type or a set, got Number 3";
  rejected (defs ^ "claim(Category({1}, under, only))") "`Category` takes 4 argument(s), got 3";
  rejected (defs ^ "claim(Category({1}, under, plus, top))\nplus => fn((x, y), ())\nplus(1, 2, 3)") "takes 2 argument(s), got 3";
  (* Functors and natural transformations between them *)
  let defs =
    defs
    ^ "Order => ({1, 2, 3}, under, only, top)\nNear => ({1, 2, 3}, near, only, top)\nBefore => ({1, 2, 3}, before, only, top)\n\
       Add => one(Number, +, 0)\nMul => one(Number, *, 1)\nMat => ({2}, fn((a, b), M2), mm, fn(a, (1, 0, 0, 1)))\n\
       det => fn(m, d(m))\nd => fn((a, b, c, d), a(*, d)(-, b(*, c)))\ni => fn(a, a)\nturn => fn((a, b, c, d), (a, c, b, d))\nflip => fn((a, b, c, d), (d, c, b, a))\nI => (i, i)\n\
       Pairs => ({1, 2, 3}, fn((a, b), if(>(a, b), {}, {(a, b)})), fn((f, g), (fst(g), snd(f))), fn(a, (a, a)))\n"
  in
  let is claim =
    passed (defs ^ claim) "true";
    passed (defs ^ "claim(" ^ claim ^ ")") ""
  in
  let wrong claim why =
    passed (defs ^ claim) "false";
    let src = prelude ^ "\n" ^ defs ^ "claim(" ^ claim ^ ")" in
    let v, r, _ = both src in
    let ok = match v, r with Rejected i, Error m -> contains i.text why && m = Check.message i | _ -> false in
    check ("wrong claim: " ^ src) ok (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  in
  is "Functor(Mat, Mul, fn(a, ()), det)";
  is "Functor(Mul, Mat, fn(a, 2), fn(x, (x, 0, 0, 1)))";
  is "Functor(Order, Order, fn(a, 3), i)";
  is "Functor(Pairs, Order, i, top)";
  is "Functor(Order, Add, top, fn(f, 0))";
  is "NatTrans(Mat, Mat, I, I, fn(a, (3, 0, 0, 3)))";
  is "NatTrans(Order, Order, I, (fn(a, 3), i), top)";
  is "NatTrans(Mat, Mul, (top, det), (top, det), fn(a, 5))";
  is "NatTrans(Mat, Mat, I, (i, fn(m, flip(m))), fn(a, (0, 1, 1, 0)))";
  wrong "NatTrans(Mat, Mat, I, (i, fn(m, flip(m))), fn(a, (1, 0, 0, 1)))" "η is not natural for tuple";
  wrong "NatTrans(Add, Add, (i, fn(x, x(*, 2))), (i, fn(x, x(*, 3))), fn(a, 7))" "η is not natural for Number 1";
  wrong "Functor(Before, Order, i, i)" "the identity in the first category is not a morphism from Number 1 to itself";
  wrong "Functor(Order, Before, i, i)" "the identity in the second category is not a morphism from Number 1 to itself";
  wrong "Functor(Order, Near, i, i)" "the composition in the second category is not a morphism for tuple ((), ()), with the objects tuple (1, 2, 3)";
  wrong "Functor(one(Number, first, 0), Add, i, i)" "the identity in the first category is not neutral for";
  wrong "Functor(Add, one(Number, mid, 0), i, i)" "the composition in the second category is not associative for";
  wrong "Functor(Order, Order, fn(a, a(+, 1)), i)" "F does not give an object for Number 3";
  wrong "Functor(Order, Order, fn(a, 4(-, a)), i)" "fmap does not give a morphism for tuple (), with the objects tuple (1, 2)";
  wrong "Functor(Add, Add, i, fn(x, x(+, 3)))" "fmap does not keep the identity of tuple ()";
  wrong "Functor(Add, Add, i, fn(x, x(*, x)))" "fmap does not keep the composition for tuple (1, 2)";
  wrong "Functor(Mat, Mat, i, fn(m, turn(m)))" "fmap does not keep the composition for tuple";
  wrong "NatTrans(Order, Order, (fn(a, 3), i), I, top)" "η does not give a morphism for Number 1";
  wrong "NatTrans(Mat, Mat, I, I, fn(a, (3, 0, 0, 4)))" "η is not natural for tuple";
  wrong "NatTrans(Order, Order, I, (fn(a, 4(-, a)), i), top)" "gmap does not give a morphism for";
  wrong "NatTrans(Add, Add, (i, fn(x, x(+, 1))), I, fn(a, 0))" "fmap does not keep the identity of tuple ()";
  rejected (defs ^ "claim(Functor((1, 2), Add, i, i))") "the first category of `Functor` takes 4 argument(s), got 2";
  rejected (defs ^ "claim(Functor(Add, Mul, i))") "`Functor` takes 4 argument(s), got 3";
  rejected (defs ^ "claim(Functor(Add, Mul, 1, i))") "`Functor` expects a function, got Number 1";
  rejected (defs ^ "claim(NatTrans(Add, Add, i, i, i))") "the first functor of `NatTrans` takes 2 argument(s), got 1";
  rejected (defs ^ "claim(Functor(Add, ({1}, fn((a, b), fn(f, =(f, neg))), ., fn(a, id)), fn(a, 1), fn(x, neg)))")
    "the claim Functor is not proven: the identities in the second category are morphisms";
  (* A set that depends on something unknown is one of several sets. *)
  passed "f => fn(a, sub({1, 2}, fn(b, has(if(>(a, b), {}, {3}), 3))))\nsub({0, 1}, f)" "true";
  passed "f => fn(a, sub({1, 2}, fn(b, sub(if(>(a, b), {}, {3}), Number))))\nsub({0, 1, 2}, f)" "true"

let claims () =
  let defs =
    "Bool => {true, false}\nZ => {0, 1, 2, 3, 4}\nxor => fn((x, y), ≠(x, y))\n\
     add => fn((x, y), mod(x(+, y), 5))\nmax => fn((x, y), if(x(>, y), x, y))\n"
  in
  let arity = "takes 2 argument(s), got 3" in
  let ok src want = passed (defs ^ src) want in
  let no src want = rejected (defs ^ src) want in
  let open_ src want out = warned (defs ^ src) want out in
  (* No claim: no fold. *)
  no "max(1, 3, 2)" arity;
  no "claim(Magma(Z, max))\nmax(1, 3, 2)" arity;
  no "m => max\nclaim(Semigroup(Z, m))\nmax(1, 3, 2)" arity;
  no "claim(=(Semigroup(Z, max), Bool(true)))\nmax(1, 3, 2)" arity;
  no "Semigroup => fn((S, op), true)\nclaim(Semigroup(Z, max))\nmax(1, 3, 2)" arity;
  no "claim(Semigroup(Z, max))\nmax(1)" "takes 2 argument(s), got 1";
  no "claim(Semigroup(Z, max))\nmax()" "takes 2 argument(s), got 0";
  (* Proven *)
  ok "claim(Semigroup(Z, max))\nmax(1, 3, 2)" "3";
  ok "claim(Semigroup(Z, max), let(f => fn(x, max(x, 1, 2)), y => f(4), y))" "4";
  ok "claim(Semigroup((Z, max)))\nmax(1, 3, 2)" "3";
  ok "claim(Monoid(Z, max, 0))\nmax(1, 3, 2, 4, 1)" "4";
  ok "claim(Abelian(Z, add, 0))\nadd(4, 4, 4)" "2";
  ok "claim(Abelian(Bool, xor, false), let(f => xor, fn(g, g(true, true, true))(f)))" "true";
  ok "[Group(Z, add, 0), Monoid(Z, add, 1), Group(Z, max, 0), Magma(Z, +)]" "[true, false, false, false]";
  ok "claim(Monoid(Z, max, 0))\nclaim(Semigroup(Bool, xor))\nxor(xor(true, false), max(0, 1, 2)(=, 2), true)" "true";
  ok "s => fn((x, y), +(x, y, x(*, y)))\nclaim(Monoid(Number, s, 0))\ns(1, 2, 3)" "23";
  ok "[Semigroup(Number, +), Monoid(Number, *, 1), Monoid(Number, +, 1), Semigroup(Number, -)]" "[true, true, false, false]";
  (* claim(..., body) marks the function in its body only. *)
  ok "claim(Semigroup(Z, max), max(1, 3, 2))" "3";
  ok "claim(Semigroup(Z, max), =(max(1, 3, 2), 3), max(1, 2)(+, max(0, 1, 2)))" "4";
  ok "k => max\nclaim(Semigroup(Z, max), [=(max, k), =(k, max), =(max, max)])" "[true, true, true]";
  ok "f => fn(n, claim(Semigroup(Number, max), max(1, 2, n)))\nf(9)" "9";
  ok "claim(Monoid(Z, max, 0), (max(), sum((max, [1, 4, 2]))))" "(0, 4)";
  no "claim(Semigroup(Z, max), max(1, 3, 2))\nmax(1, 3, 2)" arity;
  no "g => fn(x, max(x, 1, 2))\nclaim(Semigroup(Z, max), g(1))" arity;
  no "m => max\nclaim(Semigroup(Z, m), max(1, 3, 2))" arity;
  no "claim(Semigroup(Number, fn((x, y), x(-, y))), 1)" "the claim Semigroup is false";
  no "claim(=(max(1, 3), 1), 5)" "unification of 3 and 1 fails";
  no "claim(5, 1)" "unification of 5 and true fails";
  no "claim(Semigroup(Z, max), max(1, 9, 2))" "they are not in the type of the claim";
  let known = "the claim Semigroup is not proven" in
  ok "f => fn((T, op), claim(Semigroup(T, op), op(1, 3, 2)))\nf(Z, max)" "3";
  no "f => fn((T, op), claim(Semigroup(T, op), op(1, 3, 2)))\nf(Z, fn((x, y), x(-, y)))" "the claim Semigroup is false";
  open_ "f => fn((op, n), if(=(n, 0), op(1, 3, 2), claim(Semigroup(Z, op), f(op, n(-, 1)))))\nf(max, 40)" known "3";
  open_ "f => fn((op, n), if(=(n, 0), 0, if(=(n, 1), op(1, 3, 2), claim(Semigroup(Z, op), f(op, n(-, 1))))))\n[f(max, 0), f(max, 3000)]" known "[0, 3]";
  let complex = "C => ×(Number, Number)\nm => fn((p, q), t(fst(p), snd(p), fst(q), snd(q)))\nt => fn((a, b, c, d), (a(*, c)(-, b(*, d)), a(*, d)(+, b(*, c))))\n" in
  ok (complex ^ "claim(Monoid(C, m, (1, 0)))\ni => (0, 1)\nm(i, i, i)") "(0, -1)";
  let structures defs l =
    ok (defs ^ "[" ^ String.concat ", " (List.map fst l) ^ "]")
      ("[" ^ String.concat ", " (List.map (fun (_, b) -> string_of_bool b) l) ^ "]")
  in
  let types =
    "Pos => fn(x, and(Number(x), >(x, 0)))\nNat => fn(x, and(Integer(x), not(<(x, 0))))\nN0 => diff(Number, {0})\n\
     mul => fn((x, y), mod(x(*, y), 5))\nmul4 => fn((x, y), mod(x(*, y), 4))\nadd4 => fn((x, y), mod(x(+, y), 4))\nZ4 => {0, 1, 2, 3}\n"
  in
  structures types
    [ ("Group(Number, +, 0)", true); ("Abelian(Number, +, 0)", true); ("Group(Number, *, 1)", false);
      ("Abelian(N0, *, 1)", true); ("Group(Pos, *, 1)", true); ("Group(diff(Integer, {0}), *, 1)", false);
      ("Abelian(Integer, +, 0)", true); ("Abelian(Even, +, 0)", true); ("Group(Nat, +, 0)", false);
      ("Group(Number, fn((x, y), +(x, y, 3)), -3)", true); ("Group(Number, fn((x, y), +(x, x, y)), 0)", false) ];
  structures types
    [ ("Field(Number, +, 0, *, 1)", true); ("Ring(Integer, +, 0, *, 1)", true);
      ("Field(Integer, +, 0, *, 1)", false); ("Semiring(Nat, +, 0, *, 1)", true); ("Ring(Nat, +, 0, *, 1)", false);
      ("Ring(Even, +, 0, *, 1)", false); ("Semiring(Bool, or, false, and, true)", true);
      ("Ring(Bool, or, false, and, true)", false); ("Field(Bool, xor, false, and, true)", true);
      ("Field(Z, add, 0, mul, 1)", true); ("Ring(Z4, add4, 0, mul4, 1)", true);
      ("Field(Z4, add4, 0, mul4, 1)", false); ("Field({0}, add, 0, mul, 0)", false);
      ("Semiring(Number, +, 0, -, 0)", false) ];
  ok (types ^ "claim(Field(Z, add, 0, mul, 1))\n[add(3, 3, 3), mul(3, 3, 3)]") "[4, 2]";
  ok (types ^ "claim(Field((Z, add, 0, mul, 1)))\nmul(2, 2, 2)") "3";
  ok "plus => fn((p, q), (fst(p)(+, fst(q)), snd(p)(+, snd(q))))\nclaim(Abelian(×(Number, Integer), plus, (0, 0)))\nplus((1, 2), (3, 4), (5, 6))" "(9, 12)";
  let vectors =
    "V => ×(Number, Number)\nplus => fn((p, q), (fst(p)(+, fst(q)), snd(p)(+, snd(q))))\n\
     scale => fn((r, p), (r(*, fst(p)), r(*, snd(p))))\nG => (V, plus, (0, 0))\nR => (Number, +, 0, *, 1)\n\
     I => (Integer, +, 0, *, 1)\nF5 => (Z, add, 0, mul, 1)\nF2 => (Bool, xor, false, and, true)\n\
     half => fn((r, p), (r(*, fst(p)), snd(p)))\ntwist => fn((r, p), (r(*, snd(p)), r(*, fst(p))))\n"
  in
  List.iter (fun one -> structures (types ^ vectors) [ one ])
    [ ("Module(G, R, scale)", true); ("VectorSpace(G, R, scale)", true); ("Module(G, I, scale)", true);
      ("VectorSpace(G, I, scale)", false); ("VectorSpace((Number, +, 0), R, *)", true);
      ("Module((Integer, +, 0), I, *)", true); ("Module((Integer, +, 0), R, *)", false);
      ("VectorSpace((Number, +, 0), (Bool, xor, false, and, true), fn((b, v), if(b, v, 0)))", false);
      ("VectorSpace((Z, add, 0), F5, mul)", true); ("VectorSpace((Bool, xor, false), F2, and)", true);
      ("Module(G, R, half)", false); ("Module(G, R, twist)", false); ("Module(G, R, fn((r, p), p))", false);
      ("Module(G, R, fn((r, p), (0, 0)))", false); ("Module((Z, max, 0), F5, mul)", false);
      ("Module((V, fst, (0, 0)), R, scale)", false); ("Module(G, (Number, +, 0, -, 0), scale)", false) ];
  let pairs = "plus => fn((p, q), (fst(p)(+, fst(q)), snd(p)(+, snd(q))))\nclaim(Field(C, plus, (0, 0), m, (1, 0)))" in
  ok (complex ^ pairs) "";
  (* a + b√2 is a field too, but only because no fraction is the root of 2. *)
  no ("C => ×(Number, Number)\nm => fn((p, q), t(fst(p), snd(p), fst(q), snd(q)))\nt => fn((a, b, c, d), (a(*, c)(+, *(2, b, d)), a(*, d)(+, b(*, c))))\n" ^ pairs)
    "the claim Field is not proven: inverses of the multiplication";
  (* Broken: the error says which law, and for what. *)
  let wrong src why =
    let src = prelude ^ "\n" ^ defs ^ src in
    let v, r, _ = both src in
    let ok = match v, r with Rejected i, Error m -> contains i.text why && m = Check.message i | _ -> false in
    check ("wrong claim: " ^ src) ok (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  in
  wrong "claim(Magma(Z, +))" "the claim Magma is false: the operation leaves the set for tuple (1, 4)";
  wrong "s => fn((x, y), x(-, y))\nclaim(Semigroup(Number, s))\ns(3, 2, 1)" "it is not associative for tuple (0, 0, 1)";
  wrong "claim(Monoid(Z, max, 7))" "the identity is not in the set";
  wrong "claim(Monoid(Z, max, 1))" "the identity is not neutral for Number 0";
  wrong "claim(Group(Bool, or, false))" "there is no inverse for Boolean true";
  wrong "claim(Monoid({1, 2}, fst, 1))" "the identity is not neutral for Number 2";
  wrong "claim(Field(Integer, +, 0, *, 1))" "there is no inverse of the multiplication for Number 2";
  wrong "claim(Ring(Bool, or, false, and, true))" "there is no inverse of the addition for Boolean true";
  wrong "claim(Semiring(Z, max, 0, add, 0))" "the multiplication is not distributive for tuple";
  wrong "claim(Semiring(Number, +, 0, -, 0))" "the multiplication is not associative for tuple";
  wrong "claim(Semiring({0, 1}, max, 0, max, 0))" "zero times it is not zero for Number 1";
  (* Only from one side *)
  let near = "near => fn((x, y), if(or(=(x, 0), =(y, 0)), 0, if(=(x, 1), y, x)))\nraen => fn((x, y), near(y, x))\n" in
  wrong (near ^ "claim(Semiring({0, 1, 2, 3}, max, 0, near, 1))") "the multiplication is not distributive for tuple";
  wrong (near ^ "claim(Semiring({0, 1, 2, 3}, max, 0, raen, 1))") "the multiplication is not distributive for tuple";
  wrong "claim(Field({0}, +, 0, *, 0))" "zero and one are the same";
  let v = types ^ vectors in
  wrong (v ^ "claim(Module((V, plus, (0, 1)), R, scale))") "the identity of the addition of vectors is not neutral for";
  wrong (v ^ "claim(VectorSpace(G, I, scale))") "there is no inverse of the multiplication of scalars for Number 2";
  wrong (v ^ "claim(Module(G, R, half))") "scaling by a sum is not the sum of the scaled vectors for";
  wrong (v ^ "claim(Module(G, R, twist))") "scaling by a product is not scaling twice for";
  wrong (v ^ "claim(Module(G, R, fn((r, p), (0, 0))))") "scaling by one changes tuple";
  wrong (v ^ "claim(Module((Integer, +, 0), R, *))") "scaling leaves the set for tuple";
  wrong "claim(Module((Number, +, 0), (Number, +, 0, *, 1), fn((r, v), *(r, v, v))))" "scaling a sum of vectors is not";
  no "claim(Module((Number, +), (Number, +, 0, *, 1), *))" "the group of vectors of `Module` takes 3 argument(s), got 2";
  no "claim(Module((Number, +, 0), Number, *))" "the ring of scalars of `Module` takes 5 argument(s), got 1";
  no "claim(Module((Number, +, 0), (Number, +, 0, *, 1), 2))" "`Module` expects a function, got Number 2";
  no "claim(VectorSpace(Number, *))" "`VectorSpace` takes 3 argument(s), got 2";
  (* The identity: op() and sum *)
  ok "claim(Monoid(Z, max, 0))\n[max(), sum(max, []), sum(max, [1, 3, 2])]" "[0, 0, 3]";
  ok "claim(Monoid((Z, max, 0)), let(f => max, f()))" "0";
  ok "claim(Abelian(Bool, xor, false))\nsum(xor, [true, true, true])" "true";
  ok "claim(Monoid(Z, max, low))\nlow => 0\nmax()" "0";
  ok "claim(Monoid(Z, max, 0))\nclaim(Monoid({0, 1}, max, 0))\nmax()" "0";
  ok (types ^ "claim(Field(Z, add, 0, mul, 1))\n[add(), mul(), sum(add, [3, 3]), sum(mul, [3, 3])]") "[0, 1, 1, 4]";
  ok (types ^ vectors ^ "s => fn((x, y), x(+, y))\nclaim(VectorSpace((V, plus, (0, 0)), (Number, s, 0, *, 1), scale))\n\
      [plus(), plus((1, 1), (2, 2), (3, 3)), sum(plus, [(1, 2), (3, 4)]), (s(), s(1, 2, 3))]")
    "[(0, 0), (6, 6), (4, 6), (0, 6)]";
  ok "e => fn(p, if(=(p, ()), 0, max(p)))\nclaim(Monoid(Z, e, 0))\n[e(), e(1, 2), sum(e, [1, 3, 2])]" "[0, 2, 3]";
  ok "claim(Monoid(Z, max, 0), let(f => fn(x, max(x, max())), sub(Z, fn(x, =(f(x), x)))))" "true";
  no "claim(Semigroup(Z, max))\nmax()" "takes 2 argument(s), got 0";
  no "claim(Semigroup(Z, max))\nsum(max, [1])" "`sum` needs a monoid";
  no "sum(max, [1])" "`sum` needs a monoid, and function fn((x, y), ...) is not one";
  no "claim(Monoid(Z, max, 0))\nclaim(Monoid({1, 2}, max, 1))\nmax()" "has more than one identity";
  no "claim(Monoid(Z, max, max()))" "circular dependency without a base case";
  no "claim(Monoid(Z, max, 0))\nsum(max, 3)" "expects a List, got Number 3";
  no "claim(Monoid(Z, max, 0))\nsum(max, [1, 9])" "`sum` needs a monoid, but the elements are not in the type of the claim";
  (* The type of the claim is not known here, so it is proven for no type. *)
  open_ "steps => fn(n, if(=(n, 0), 0, steps(n(-, 1))(+, 1)))\nT => if(steps(300)(=, 300), {0, 1}, {0, 1, 9})\n\
         claim(Semigroup(T, max))\nmax(1, 0, 0)"
    "3 arguments are folded, but `max` is not proven to be associative" "1";
  no "claim(Monoid({0, 1}, max, 0))\nclaim(Semigroup(Number, max))\nsum(max, [1, 9])"
    "`sum` needs a monoid, but the elements are not in the type of the claim";
  no "claim(Ring(Number, 1, 0, *, 1))" "`Ring` expects a function, got Number 1";
  no "claim(Ring(Number, +, 0))" "`Ring` takes 5 argument(s), got 3";
  let words = "S => {(0, 1), (1, 0), (0, 0), (1, 1)}\nf => fn((p, q), p)\n" in
  wrong (words ^ "claim(Semigroup(S, f))\nclaim(Abelian(S, f, (0, 1)))") "not neutral for tuple";
  no "claim(Semigroup(3, max))" "`Semigroup` expects a type or a set, got Number 3";
  no "claim(Semigroup(Z, 3))" "`Semigroup` expects a function, got Number 3";
  no "claim(Semigroup(Z))" "`Semigroup` takes 2 argument(s), got 1";
  no "claim(=(Semigroup(Z, max), false))" "unification of true and false fails";
  (* Open: rejected, as a false claim is. *)
  ok "claim(Semigroup(Number, max))\nmax(1, 3, 2)" "3";
  ok "P => fn(x, x(>, 0))\n[Magma(P, +), Monoid(P, +, 0), Magma(P, -)]" "[true, false, false]";
  let g = "g => fn((x, y), if(=(x(*, x), 2), 0, if(x(>, y), x, y)))\nclaim(Semigroup(Number, g))\n" in
  no "g => fn((x, y), if(=(x(*, x), 2), 0, if(x(>, y), x, y)))\nclaim(Monoid(fn(x, and(Number(x), not(<(x, 0)))), g, 0))\nsum(g, [1, 5])"
    "the claim Monoid is not proven: associativity, the identity is neutral";
  no (g ^ "g(1, 3, 2)") "the claim Semigroup is not proven: associativity; a `proof` of that, before this claim, can help";
  no "claim(Semigroup(Z, max))\nmax(1, 9, 2)" "3 arguments are folded, but they are not in the type of the claim";
  open_ "claim(Semigroup(Z, max))\nasync(read(\"in\"), fn(s, log(max(len(s), 1, 2))))" "they are not proven to be in the type" "";
  ok "claim(Semigroup(Z, max))\nasync(read(\"in\"), fn(s, log(max(mod(len(s), 2), 1, 2))))" "";
  let r, _ = run (defs ^ "Semigroup(Number, fn((x, y), if(=(x(*, x), 2), y(*, 2), x)))") in
  check "an undecided question is an error" (match r with Error m -> contains m "<repl>:6:1: cannot decide whether this is a Semigroup" | _ -> false) (fun () -> show r);
  (* Imported functions keep the mark, and a claim gives it in its body. *)
  let lib = Filename.temp_file "axm" ".axm" in
  let write src = let oc = open_out_bin lib in output_string oc (library_of src); close_out oc in
  let import = Printf.sprintf "import(\"%s\" => L)\nZ => {0, 1, 2}\n" lib in
  let max = "max => fn((x, y), if(x(>, y), x, y))\n" in
  write "let(max => fn((x, y), if(x(>, y), x, y)), claim(Semigroup({0, 1, 2}, max), export(max)))";
  passed (import ^ "get(L, \"max\")(1, 2, 0)") "2";
  write max;
  passed (import ^ "m => get(L, \"max\")\nclaim(Semigroup(Z, m))\nm(1, 2, 0)") "2";
  (* As lines of a session, only for the functions that the session defines. *)
  rejected (import ^ "m => get(L, \"max\")\nclaim(Semigroup(Z, m))\n1\nm(1, 2, 0)") arity;
  Sys.remove lib;
  (* A session can claim it later, and a claim that fails leaves no mark. *)
  let c = Check.session () in
  let rt, _ = recorder [] in
  let s = Interp.session (Interp.create rt) in
  let step src want =
    let v = Check.source c src in
    let r = Interp.eval_source s src in
    let ok =
      match want, v, r with
      | Ok w, (Passed | Warned _), Ok out -> out = w
      | Error w, Rejected i, Error m -> contains i.text w && contains m w
      | _ -> false
    in
    check ("session with claims: " ^ src) ok (fun () ->
        shown v ^ "\n     " ^ show (Result.map (String.concat ";") r))
  in
  step "s => fn((x, y), x(-, y))" (Ok []);
  step max (Ok []);
  step "claim(Semigroup({1, 2}, s))" (Error "leaves the set");
  step "s(1, 2, 3)" (Error arity);
  step "max(1, 2, 3)" (Error arity);
  step "claim(Semigroup({1, 2, 3}, max))" (Ok []);
  step "max(1, 2, 3)" (Ok [ "3" ]);
  step "claim(Semigroup({1, 2, 3}, max))\n1(+, true)" (Error "expects Number");
  step "max(1, 2, 3)" (Ok [ "3" ]);
  (* Random tables for an operation on three values. *)
  Random.init 12;
  let p = Printf.sprintf in
  let seen = Hashtbl.create 8 in
  for i = 1 to 2_000 do
    let op =
      match Random.int 6 with
      | 0 -> let a = Random.int 3 in Array.init 9 (fun i -> ((i / 3) + (i mod 3) + a) mod 3)
      | 1 -> Array.init 9 (fun i -> if Random.int 9 = 0 then Random.int 3 else Stdlib.max (i / 3) (i mod 3))
      | 2 -> let a = Array.init 3 (fun _ -> Random.int 3) in Array.init 9 (fun i -> a.(i / 3))
      | 3 -> Array.init 9 (fun i -> if i < 3 then i else if i mod 3 = 0 then i / 3 else Random.int 3)
      | _ -> let hi = if Random.int 4 = 0 then 4 else 3 in Array.init 9 (fun _ -> Random.int hi)
    in
    let f x y = if x > 2 || y > 2 then 9 else op.((3 * x) + y) in
    let e = Random.int 3 in
    let all = [ 0; 1; 2 ] in
    let for2 g = List.for_all (fun x -> List.for_all (g x) all) all in
    let magma = for2 (fun x y -> f x y < 3) in
    let semigroup = magma && for2 (fun x y -> List.for_all (fun z -> f (f x y) z = f x (f y z)) all) in
    let monoid = semigroup && List.for_all (fun x -> f x e = x && f e x = x) all in
    let group = monoid && List.for_all (fun x -> List.exists (fun y -> f x y = e) all) all in
    let abelian = group && for2 (fun x y -> f x y = f y x) in
    let name, args, truth =
      match i mod 5 with
      | 0 -> ("Magma", "", magma)
      | 1 -> ("Semigroup", "", semigroup)
      | 2 -> ("Monoid", p ", %d" e, monoid)
      | 3 -> ("Group", p ", %d" e, group)
      | _ -> ("Abelian", p ", %d" e, abelian)
    in
    let table = String.concat ", " (List.init 9 (fun i -> p "((%d, %d), %d)" (i / 3) (i mod 3) op.(i))) in
    let x = Random.int 3 and y = Random.int 3 and z = Random.int 3 in
    let call = if name = "Magma" then "0" else p "op(%d, %d, %d)" x y z in
    let src = p "T => map(%s, (_, 9))\nop => fn((x, y), T(x, y))\nclaim(%s({0, 1, 2}, op%s))\n%s" table name args call in
    let v, r, _ = both src in
    Hashtbl.replace seen (name, truth) ();
    let ok =
      match v, r with
      | Passed, Ok out ->
        truth && out = string_of_int (if name = "Magma" then 0 else f (f x y) z)
      | Rejected i, Error m -> (not truth) && m = Check.message i
      | _ -> false
    in
    check src ok (fun () -> p "%b, %s\n     interpreter: %s" truth (shown v) (show r))
  done;
  check "random structures of every kind" (Hashtbl.length seen >= 9) (fun () ->
      string_of_int (Hashtbl.length seen))

let restrictions () =
  let defs =
    "Positive => fn(x, and(Number(x), x(>, 0)))\nnonzero => fn((a, b), ≠(b, 0))\nNat => fn(x, and(Integer(x), not(<(x, 0))))\n\
     total => on(Monoid, fn((S, op, e), fn(xs, fold(op, e, xs))))\ninv => on(Positive, fn(x, 1(/, x)))\n\
     join => fn((x, y), fold(fn((l, c), [c] ++ l), y, fold(fn((l, c), [c] ++ l), [], x)))\nduo => fn((p, q), (join(fst(p), fst(q)), join(snd(p), snd(q))))\nD => (×(String, String), duo, ([], []))\n"
  in
  let ok src want = passed (defs ^ src) want in
  let no src why = rejected (defs ^ src) why in
  let open_ src what want = warned (defs ^ src) what want in
  let later body = Printf.sprintf "async(read(\"in\"), fn(s, log(%s)))" body in
  ok "inv(4)" "1/4";
  no "inv(0)" "Number 0 is not in the domain fn(x, ...)";
  no "inv(true)" "Boolean true is not in the domain";
  no "f => fn(x, inv(x(-, 1)))\nf(1)" "Number 0 is not in the domain";
  ok "on({1, 2}, neg)(2)" "-2";
  no "on({1, 2}, neg)(3)" "Number 3 is not in the domain map((1, true), (2, true))";
  ok "[on({1, 2}, neg)]" "[on(map((1, true), (2, true)), neg)]";
  ok "on({1}, on({1, 2}, neg))(1)" "-1";
  no "on({1, 2}, on({1}, neg))(2)" "Number 2 is not in the domain map((1, true))";
  ok "on({1}, map((1, 5)))(1)" "5";
  ok "[.(inv, succ)(1), lmap(inv, [1, 2]), 1(on(×(Number, Number), +), 2)]" "[1/2, [1, 1/2], 3]";
  no ".(inv, pred)(1)" "Number 0 is not in the domain";
  no "on(3, neg)" "`on` expects a type or a set, got Number 3";
  no "on(Number, 3)" "`on` expects a function, got Number 3";
  no "on(Number)" "`on` takes 2 argument(s), got 1";
  no "on(neg, neg)(1)" "`on` expects Boolean, got Number -1";
  no "on(fn(x, 1(/, x)), neg)(0)" "division by zero";
  ok "[→({1}, Number)(on({1}, neg)), →({1, 2}, Number)(on({1}, neg))]" "[true, false]";
  (* What is in the domain is known inside *)
  ok (later "on(Nat, fn(n, 1(/, n(+, 1))))(len(s))") "";
  let one src what =
    let v = verdict_of (prelude ^ "\n" ^ defs ^ src) in
    check ("one warning: " ^ src)
      (match v with Warned [ i ] -> contains i.text what | _ -> false) (fun () -> shown v)
  in
  List.iter
    (fun f -> one (later (f ^ "(len(s)(-, 3))")) "Number is not proven to be in the domain")
    [ "inv"; "on(diff(Number, {0}), fn(x, 1(/, x)))"; "on(inter(Integer, Positive), fn(x, 1(/, x)))";
      "on(fn(x, ≠(x, 0)), fn(x, 1(/, x)))" ];
  one (later "on(nonzero, /)(1, len(s)(-, 3))") "tuple (1, Number) is not proven to be in the domain fn((a, b), ...)";
  one (later "on(diff(List(Any), {([])}), head)(s)") "is not proven to be in the domain";
  open_ (later "if(≠(len(s), 4), inv(len(s)), inv(len(s)(-, 3)))") "Number is not proven to be in the domain" "";
  (* Recursion *)
  ok "loop => on(Number, fn(n, if(=(n, 0), 0, loop(n(-, 1)))))\nloop(100)" "0";
  let r, _ = run "loop => on(Number, fn(n, if(=(n, 0), 0, loop(n(-, 1)))))\nloop(30000)" in
  check "a tail call through on" (r = Ok "0") (fun () -> show r);
  ok ("fac => on(Nat, fn(n, if(=(n, 0), 1, n(*, fac(n(-, 1))))))\n" ^ later "fac(len(s))") "";
  no ("fac => on(Nat, fn(n, if(=(n, 0), 1, n(*, fac(n(-, 1))))))\n" ^ later "(fac(len(s)), 1(+, true))") "`+` expects Number";
  (* Structures *)
  ok "total(Number, +, 0)([1, 2, 3])" "6";
  ok "total(String, cat, \"\")([\"a\", \"b\"])" "\"ab\"";
  ok "[Semigroup(List(Number), cat), Monoid(List(List(Number)), cat, []), Magma(String, cat)]" "[true, true, true]";
  ok "Monoid(List(Number), cat, [1])" "false";
  no "total(Number, -, 0)([1])" "tuple (Number, -, 0) is not in the domain Monoid: it is not associative for tuple";
  no "total(Number, +, 1)([1])" "is not in the domain Monoid: the identity is not neutral for";
  no "total(Number, +)([1])" "`Monoid` takes 3 argument(s), got 2";
  no "total(3, +, 0)([1])" "`Monoid` expects a type or a set, got Number 3";
  let undecided = "is not proven to be in the domain Monoid: associativity, the identity is neutral" in
  no "total(D)([(\"a\", \"b\"), (\"c\", \"d\")])" undecided;
  no "u => total(D)([])\nproof(x => {1, 2}, =(u, u))\nu" undecided;
  no "MM => map((1, on(Monoid, fn((S, op, e), true))(D)))\nMM(1)" undecided;
  (* Not a set: whether the value is true is not known. *)
  no "MM => map((1, on(Monoid, fn((S, op, e), true))(D)))\n[MM(2), MM(1)]" "key 2 is not in the domain of the map";
  (* Nothing is proven from a structure that cannot be decided. *)
  let open_domain = "strange => on(fn(x, Monoid(D)), id)\n" in
  open_ (open_domain ^ "strange(1)") "Number 1 is not proven to be in the domain fn(x, ...)" "1";
  open_ "on(fn(x, =(neg, abs)), id)(1)" "Number 1 is not proven to be in the domain fn(x, ...)" "1";
  let r, _ = run (defs ^ open_domain ^ "sub({1, 2}, fn(x, snd(strange(x), true)))") in
  check "undecided inside a question" (match r with Error m -> contains m "cannot decide" | _ -> false) (fun () -> show r);
  rejected (defs ^ open_domain ^ "proof(x => {1, 2}, snd(strange(x), true))") "this proof has a gap";
  rejected (defs ^ "p => proof(x => {1, 2}, snd(u, true))\nu => total(D)([])\nu") "this proof has a gap";
  ok "G => on(Monoid, fn((S, op, e), fn(x, op(x, e))))\nproof(x => Number, =(G(Number, +, 0)(x), x))" "Theorem";
  rejected (defs ^ "proof(x => {1, 2}, =(on({1}, id)(x), x))") "this proof has a gap"

let inverses () =
  let defs =
    "NZ => diff(Number, {(0)})\nV => ×(Number, Number)\nplus => fn((p, q), (fst(p)(+, fst(q)), snd(p)(+, snd(q))))\n\
     xor => fn((x, y), ≠(x, y))\nBits => {true, false}\nU5 => {1, 2, 3, 4}\ntimes5 => fn((x, y), mod(x(*, y), 5))\n\
     cmul => fn((p, q), (fst(p)(*, fst(q))(-, snd(p)(*, snd(q))), fst(p)(*, snd(q))(+, snd(p)(*, fst(q)))))\n\
     solve => on(Field, fn((S, add, zero, mul, one), fn((a, b), mul(a, inverse(diff(S, {(zero)}), mul, one)(b)))))\n"
  in
  let ok src want = passed (defs ^ src) want in
  let no src why = rejected (defs ^ src) why in
  let open_ src what want = warned (defs ^ src) what want in
  let proves law =
    match split_at_commas law with
    | [ t; law ] -> ok (proof t law) "Theorem"
    | _ -> assert false
  in
  let later body = Printf.sprintf "async(read(\"in\"), fn(s, log(%s)))" body in
  ok "[inverse(Number, +, 0)(3), inverse(Integer, +, 0)(-3), inverse(NZ, *, 1)(4), inverse(V, plus, (0, 0))(1, 2)]"
    "[-3, 3, 1/4, (-1, -2)]";
  ok "lmap(inverse(U5, times5, 1), [1, 2, 3, 4])" "[1, 3, 2, 4]";
  ok "[inverse(Bits, xor, false)(true), inverse(List({}), cat, [])([])]" "[true, []]";
  ok "inverse(Number, fn((x, y), x(+, y)(-, 1)), 1)(5)" "-3";
  ok "[inverse(Number, +, 0)]" "[inverse(Number, +, 0)]";
  ok ".(inverse(Number, +, 0), succ)(1)" "-2";
  no "inverse(NZ, *, 1)(0)" "Number 0 is not in the domain";
  no "inverse(Integer, +, 0)(1(/, 2))" "Number 1/2 is not in the domain Integer";
  no "inverse(Number, *, 1)" "tuple (Number, *, 1) is not in the domain Group: there is no inverse for Number 0";
  no "inverse(Number, -, 0)" "is not in the domain Group: it is not associative for";
  no "inverse(Number, +)" "`inverse` takes 3 argument(s), got 2";
  no "inverse(3, +, 0)" "`Group` expects a type or a set, got Number 3";
  no "solve(Number, +, 0, *, 1)(3, 0)" "Number 0 is not in the domain";
  no "solve(Integer, +, 0, *, 1)(3, 1)" "is not in the domain Field: there is no inverse of the multiplication for Number 2";
  (* A group that is not proven, and an inverse that is not found *)
  no "inverse(diff(V, {(0, 0)}), cmul, (1, 0))((3, 4))" "is not proven to be in the domain Group: the operation stays in the set";
  let r, _ = run (defs ^ "inverse(×(Number, Bits), fn((p, q), (fst(p)(+, fst(q)), xor(snd(p), snd(q)))), (0, false))((3, true))") in
  check "an inverse that is not found"
    (match r with Error m -> contains m "is not proven to be in the domain Group: inverses" | _ -> false)
    (fun () -> show r);
  (* An argument that is not known *)
  ok (later "1(/, inverse(NZ, *, 1)(len(s)(+, 1)))") "";
  ok (later "1(/, inverse(Number, +, 0)(len(s)(+, 1)))") "";
  ok (later "on(fn(x, x(<, 0)), id)(inverse(Number, +, 0)(len(s)(+, 1)))") "";
  ok (later "on(fn(x, x(<, 2)), id)(inverse(NZ, *, 1)(len(s)(+, 1)))") "";
  open_ (later "inverse(NZ, *, 1)(len(s))") "Number is not proven to be in the domain" "";
  (* Laws *)
  proves "Number, fn(x, =(inverse(Number, +, 0)(x), neg(x)))";
  proves "NZ, fn(x, =(inverse(NZ, *, 1)(x), 1(/, x)))";
  proves "NZ, fn(x, =(inverse(diff(Number, {(0)}), *, 1)(x), 1(/, x)))";
  proves "V, fn(v, =(plus(v, inverse(V, plus, (0, 0))(v)), (0, 0)))";
  proves "×(Number, NZ), fn((a, b), =(solve(Number, +, 0, *, 1)(a, b), a(/, b)))";
  proves "Integer, fn(x, Integer(inverse(Integer, +, 0)(x)))";
  proves "U5, fn(x, =(times5(x, inverse(U5, times5, 1)(x)), 1))";
  proves "NZ, fn(x, =(on(Number, id)(x), x))";
  no "proof(x => Number, =(inverse(Number, +, 0)(x), x))" "the law does not hold for Number 1";
  no "proof((a => Number, b => NZ), =(solve(Number, +, 0, *, 1)(a, b), b(/, a)))" "the law does not hold for tuple";
  rejected (defs ^ "proof(x => Number, =(inverse(NZ, *, 1)(x)(*, x), 1))") "this proof has a gap";
  rejected (defs ^ "proof(x => Number, =(on(NZ, id)(x), x))") "this proof has a gap";
  no "proof(x => Number, not(sub(inter(Number, Integer, fn(y, =(y(+, y), x))), {})))" "the law does not hold for Number 1";
  (* Equal sets with different members are not mixed up *)
  no "[on(diff(Number, {(0)}), id)(1), on(diff(Number, {(1)}), id)(1)]" "Number 1 is not in the domain";
  no "f => fn(z, inverse(diff(Number, {(z)}), *, 1))\n[f(0)(1), f(2)(1)]" "is not in the domain Group"

(* injective, surjective and iso (section 16) *)
let between_sets () =
  let defs = "Two => {0, 1}\nBits => {true, false}\ndouble => fn(x, x(*, 2))\nhalf => fn(x, x(/, 2))\n" in
  let holds src = passed (defs ^ "claim(" ^ src ^ ")") "" in
  let wrong src why =
    passed (defs ^ src) "false";
    rejected (defs ^ "claim(" ^ src ^ ")") why
  in
  let open_ src what = rejected (defs ^ "claim(" ^ src ^ ")") what in
  holds "iso(Number, Number, double, half)";
  holds "iso(×(Number, Integer), ×(Integer, Number), swap, swap)";
  holds "iso(Two, Bits, map((0, false), (1, true)), map((false, 0), (true, 1)))";
  holds "iso({}, {}, id, id)";
  (* Functions are compared by their results. *)
  holds "iso(→(×(Two, Two), Two), →(Two, →(Two, Two)), fn(f, fn(a, fn(b, f(a, b)))), fn(h, fn((a, b), h(a)(b))))";
  wrong "injective(→(Two, Two), →(Two, Two), fn(f, fn(x, 0)))" "f gives the same for both parts of tuple";
  wrong "iso(Number, Number, double, id)" "the claim iso is false: g does not undo f for Number 1";
  wrong "iso(Two, {0, 1, 2}, id, fn(x, if(=(x, 2), 0, x)))" "f does not undo g for Number 2";
  wrong "iso(Two, {1}, id, id)" "f does not give a member of B for Number 0";
  wrong "iso(Integer, Integer, double, half)" "g does not give a member of A for Number 1";
  wrong "injective(Integer, {0, 1, 2}, fn(x, mod(x, 3)))" "f gives the same for both parts of tuple (0, 3)";
  wrong "surjective(Two, Two, fn(x, 0), id)" "f does not undo g for Number 1";
  (* What cannot be decided is an error, as a claim and as a value. *)
  open_ "injective(Number, Number, fn(x, x(*, x)(*, x)))" "the claim injective is not proven: different members give different results";
  let undecided src what =
    let _, r, _ = both src in
    check ("undecided: " ^ src) (match r with Error m -> contains m what | _ -> false) (fun () -> show r)
  in
  undecided "injective(Number, Number, fn(x, x(*, x)(*, x)))" "cannot decide whether this is injective: ";
  undecided "iso(Char, Number, code, char)" "cannot decide whether these are inverse functions: ";
  rejected "claim(iso(Number, Number, id))" "`iso` takes 4 argument(s), got 3";
  rejected "claim(iso(3, Number, id, id))" "`iso` expects a type or a set, got Number 3";
  rejected "claim(surjective(Number, Number, id, 3))" "`surjective` expects a function, got Number 3";
  (* As a domain, and for all groups at once *)
  let invert = "invert => on(iso, fn((A, B, f, g), (B, A, g, f)))\n" in
  passed (invert ^ "iso(invert(Number, Number, succ, pred))") "true";
  rejected (invert ^ "invert(Number, Number, succ, succ)") "is not in the domain iso: g does not undo f for Number 0";
  let group law = "proof((S, op, e) => Group, " ^ law ^ ")" in
  passed (group "sub(S, fn(a, iso(S, S, fn(x, op(a, x)), fn(x, op(inverse(S, op, e)(a), x)))))") "Theorem";
  passed (group "surjective(×(S, S), S, op, fn(x, (x, e)))") "Theorem";
  rejected (group "iso(S, S, inverse(S, op, e), id)") "the law does not hold for the structure ({0, 1, 2}";
  rejected (group "sub(S, fn(a, injective(S, S, fn(x, e))))") "the law does not hold for the structure ({0, 1}";
  rejected "proof((S, op, e) => Monoid, sub(S, fn(a, injective(S, S, fn(x, op(a, x))))))" "the law does not hold for the structure";
  (* The names are not reserved. *)
  passed "iso => fn((a, b), a(+, b))\nclaim(=(iso(1, 2), 3))\nfn(injective, injective(+, 1))(2)" "3"

(* Laws about Char, where a character stands for its code *)
let characters () =
  let defs =
    "Code => fn(n, and(Integer(n), not(n(<, 0)), n(<, 1114112), or(n(<, 55296), n(>, 57343))))\n\
     Points => fn(n, and(Integer(n), not(n(<, 0)), n(<, 1114112)))\n\
     Upper => fn(c, and(Char(c), code(c)(>, 64), code(c)(<, 91)))\n\
     Lower => fn(c, and(Char(c), code(c)(>, 96), code(c)(<, 123)))\n"
  in
  let holds t law = passed (defs ^ proof t law) "Theorem" in
  let open_ t law = rejected (defs ^ proof t law) "this proof has a gap" in
  let no t law why = rejected (defs ^ proof t law) ("the law does not hold for " ^ why) in
  let claim c = passed (defs ^ "claim(" ^ c ^ ")") "" in
  let warns c = rejected (defs ^ "claim(" ^ c ^ ")") "is not proven" in
  claim "iso(Char, Code, code, char)";
  claim "iso(Code, Char, char, code)";
  claim "iso(Upper, Lower, fn(c, char(code(c)(+, 32))), fn(c, char(code(c)(-, 32))))";
  claim "injective(Char, Number, code)";
  claim "iso(×(Char, Number), ×(Number, Char), swap, swap)";
  (* The surrogates are the code of no character. *)
  warns "iso(Char, Points, code, char)";
  warns "iso(Char, Integer, code, char)";
  warns "iso(Char, Char, fn(c, char(code(c)(+, 1))), fn(c, char(code(c)(-, 1))))";
  holds "Char" "fn(c, or(code(c)(<, 55296), code(c)(>, 57343)))";
  holds "Char" "fn(c, =(code(char(code(c))), code(c)))";
  open_ "Points" "fn(n, =(code(char(n)), n))";
  no "Char" "fn(c, ≠(code(c), 55295))" "Char";
  no "Char" "fn(c, ≠(code(c), 57344))" "Char";
  (* That there is a character is only true if its code is one. *)
  holds "Code" "fn(n, not(sub(inter(Char, fn(c, =(code(c), n))), {})))";
  no "Points" "fn(n, not(sub(inter(Char, fn(c, =(code(c), n))), {})))" "Number 55296";
  no "×(Integer, Integer)" "fn((n, m), not(sub(inter(Char, fn(c, =(code(c), n))), {})))" "tuple (-1, 0)";
  (* With characters written out, and other kinds of values *)
  holds "Char" "fn(c, or(=(c, 'a'), ≠(code(c), 97)))";
  no "Char" "fn(c, or(=(c, 'a'), ≠(code(c), 98)))" "Char 'b'";
  holds "diff(Char, {('a')})" "fn(c, ≠(code(c), 97))";
  holds "Upper" "fn(c, not(=(c, 'a')))";
  holds "×(Char, Char)" "fn((c, d), =(c(=, d), code(c)(=, code(d))))";
  no "Upper" "fn(c, code(c)(<, 90))" "Char 'Z'";
  holds "Char" "fn(c, ≠(c, code(c)))";
  holds "union(Char, Number)" "fn(x, or(Number(x), =(char(code(x)), x)))";
  holds "×(Char, Char)" "fn((c, d), or(≠(code(c), code(d)), =(c, d)))";
  (* Order and difference *)
  holds "×(Char, Char)" "fn((c, d), =(c(<, d), d(-, c)(>, 0)))";
  holds "×(Char, Char, Char)" "fn((c, d, e), =(e(-, d)(+, d(-, c)), e(-, c)))";
  holds "×(Char, Char, Char)" "fn((c, d, e), or(not(c(<, d)), not(d(<, e)), c(<, e)))";
  holds "×(Char, Char)" "fn((c, d), =(char(code(c)(+, d(-, c))), d))";
  holds "fn(c, and(Char(c), not(c(<, 'a')), not(c(>, 'z'))))" "fn(c, Lower(c))";
  no "×(Char, Char)" "fn((c, d), or(c(<, d), d(<, c)))" "tuple ('a', 'a')";
  let read f = Printf.sprintf {|async(read("in"), fn(s, log(lmap(fn(c, %s), s))))|} f in
  passed (read "c(-, 'a')") "";
  passed (read "1(/, c(-, 'a')(+, 2000000))") "";
  passed (read "c(<, 'b')") "";
  warned (read "1(/, c(-, 'b'))") "division by zero is possible" "";
  let fails f why =
    match both (read f) with
    | Warned is, Error _, _ when List.exists (fun (i : Check.issue) -> contains i.text why) is -> ()
    | v, r, _ -> check ("fails: " ^ f) false (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  in
  fails "c(-, 1)" "`-` is not defined for Char and Number 1";
  fails "1(<, c)" "`<` is not defined for Number 1 and Char";
  (* What is proven holds for characters at every edge, and for others. *)
  Random.init 43;
  let p = Printf.sprintf in
  let pick l = List.nth l (Random.int (List.length l)) in
  let edges = [ 0; 31; 32; 64; 65; 90; 91; 96; 97; 98; 122; 123; 55264; 55294; 55295; 57344; 57345; 57376; 1114079; 1114111 ] in
  let number () =
    let c = pick [ "c"; "d" ] in
    pick [ p "code(%s)" c; p "code(%s)(+, %d)" c (pick [ -32; -1; 1; 32 ]); string_of_int (pick edges); "d(-, c)"; "c(-, 'Z')"; p "mod(code(%s), 2)" c ]
  in
  let letter () = pick [ "c"; "d"; "'a'"; "'Z'"; p "char(%s)" (number ()); p "char(code(c)(+, %d))" (pick [ -32; 1; 32 ]) ] in
  let rec test d =
    match Random.int (if d = 0 then 4 else 7) with
    | 0 -> p "%s(%s, %s)" (letter ()) (pick [ "="; "<"; ">" ]) (letter ())
    | 1 -> p "=(%s, %s)" (number ()) (number ())
    | 2 -> p "%s(<, %s)" (number ()) (number ())
    | 3 -> p "%s(%s)" (pick [ "Char"; "Code"; "Upper"; "Lower" ]) (letter ())
    | 4 -> p "or(%s, %s)" (test (d - 1)) (test (d - 1))
    | 5 -> p "and(%s, %s)" (test (d - 1)) (test (d - 1))
    | _ -> p "not(%s)" (test (d - 1))
  in
  let law () =
    let a = test 1 and b = test 1 and k = pick [ 1; 32 ] in
    pick
      [ a; p "or(%s, not(%s))" a a; p "=(or(%s, %s), or(%s, %s))" a b b a;
        p "or(not(%s), %s)" a b; p "or(≠(code(c)(+, %d), code(d)), =(char(code(c)(+, %d)), d))" k k;
        p "=(=(c, d), =(code(c), code(d)))" ]
  in
  let proven = ref 0 and refuted = ref 0 in
  for _ = 1 to 400 do
    let t = pick [ "×(Char, Char)"; "×(Upper, Char)"; "×(Lower, Upper)"; "×(diff(Char, {('a')}), Char)" ] and body = law () in
    let defs = p "%sL => fn((c, d), %s)\nT => %s\n" defs body t in
    let src = defs ^ "proof(x => T, L(x))" in
    let v, r, _ = both src in
    agree src v r;
    match v with
    | Passed ->
      incr proven;
      let pairs = List.concat_map (fun x -> List.map (fun y -> p "(char(%d), char(%d))" x y) edges) edges in
      let each = List.map (fun v -> p "or(not(T%s), L%s)" v v) pairs in
      let session = Interp.session (Interp.create (fst (recorder []))) in
      let r = Result.map (String.concat "\n") (Interp.eval_source session (p "%sand(%s)" defs (String.concat ", " each))) in
      check ("proven: " ^ src) (r = Ok "true") (fun () -> match r with Ok s | Error s -> s)
    | Rejected i when not (is_gap i) -> incr refuted
    | Rejected _ | Warned _ -> ()
  done;
  check "generated laws about characters" (!proven > 80 && !refuted > 50) (fun () ->
      p "%d proven, %d refuted" !proven !refuted)

let all_structures () =
  let proves t law = passed (Printf.sprintf "proof((S, op, e) => %s, %s)" t law) "Theorem" in
  let open_ t law = rejected (Printf.sprintf "proof((S, op, e) => %s, %s)" t law) "this proof has a gap" in
  let no t law why = rejected (Printf.sprintf "proof((S, op, e) => %s, %s)" t law) ("the law does not hold for the structure " ^ why) in
  let all law = "sub(×(S, S), fn((x, y), " ^ law ^ "))" in
  let inv x = "inverse(S, op, e)(" ^ x ^ ")" in
  let triangle = "({(0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (2, 2)}, fn((p, q), (mod(fst(p)(+, snd(p)(*, fst(q))), 3), mod(snd(p)(*, snd(q)), 3))), (0, 1))" in
  (* Between structures *)
  passed "[sub(Semigroup, Magma), sub(Group, Monoid), sub(Abelian, Monoid), sub(Abelian, Group)]" "[true, true, true, true]";
  passed "[sub(Magma, Semigroup), sub(Monoid, Group), sub(Group, Abelian), <(Abelian, Group), <(Monoid, Group)]"
    "[false, false, false, true, false]";
  passed "[sub(Group, .(Semigroup, fn((S, op, e), (S, op)))), sub(Semigroup, .(Monoid, fn((S, op), (S, op, 0))))]" "[true, false]";
  passed "proof((G => Group, M => Monoid), and(Monoid(G), Monoid(M)))" "Theorem";
  rejected "proof((G => Group, M => Monoid), Group(M))" "this proof has a gap";
  (* Words *)
  proves "Monoid" (all "=(op(op(x, e), op(y, op(e, x))), op(x, op(y, x)))");
  proves "Monoid" "and(=(op(e, e), e), not(sub(S, {})))";
  proves "Monoid" (all "and(S(op(x, y)), has(S, e), has(×(S, S), (y, x)))");
  proves "Monoid" (all "=((op(x, e), [y]), (x, [op(e, y)]))");
  no "Monoid" (all "=(op(x, y), op(y, x))") triangle;
  no "Monoid" (all "=(op(x, x), x)") "({0, 1}, fn((x, y), mod(x(+, y), 2)), 0)";
  no "Monoid" "sub(S, fn(x, not(sub(inter(S, fn(y, =(op(x, y), e))), {}))))" "({0, 1}, fn((x, y), x(*, y)), 1)";
  open_ "Monoid" (all ("=(" ^ inv "x" ^ ", " ^ inv "x" ^ ")"));
  open_ "Monoid" (all "≠(x, 5)");
  passed "proof((S, op) => Semigroup, sub(×(S, S, S, S), fn((a, b, c, d), =(op(op(a, b), op(c, d)), op(a, op(op(b, c), d))))))" "Theorem";
  (* The elements of a semigroup may be functions, and it may be empty. *)
  rejected "proof((S, op) => Semigroup, sub(S, fn(x, =(x, x))))" "this proof has a gap";
  rejected "proof((S, op) => Magma, sub(×(S, S, S), fn((x, y, z), =(op(op(x, y), z), op(op(x, y), z)))))" "this proof has a gap";
  rejected "proof((S, op) => Semigroup, not(sub(S, {})))" "the law does not hold for the structure ({}, fn((x, y), x))";
  rejected "proof((S, op) => Semigroup, and(sub(S, fn(x, true)), not(sub(S, {}))))" "does not hold for the structure ({}, ";
  rejected "proof(x => Magma, Semigroup(x))" "the law does not hold for the structure ({0, 1}, fn((x, y), 1(-, x)))";
  (* Reduced words *)
  proves "Group" (all (Printf.sprintf "=(%s, op(%s, %s))" (inv "op(x, y)") (inv "y") (inv "x")));
  no "Group" (all (Printf.sprintf "=(%s, op(%s, %s))" (inv "op(x, y)") (inv "x") (inv "y"))) triangle;
  proves "Abelian" (all (Printf.sprintf "=(%s, op(%s, %s))" (inv "op(x, y)") (inv "x") (inv "y")));
  proves "Group" (all (Printf.sprintf "and(=(%s, x), =(op(op(x, y), %s), x), =(%s, e))" (inv (inv "x")) (inv "y") (inv "e")));
  no "Group" (all (Printf.sprintf "=(op(op(x, y), %s), y)" (inv "x"))) triangle;
  proves "Abelian" (all (Printf.sprintf "=(op(op(x, y), %s), y)" (inv "x")));
  proves "Abelian" (all "=(op(op(x, y), x), op(op(x, x), y))");
  no "Abelian" (all "=(op(op(x, y), x), op(op(y, y), x))") "({0, 1}, fn((x, y), mod(x(+, y), 2)), 0)";
  no "Abelian" (all "=(op(x, x), e)") "({0, 1, 2}, fn((x, y), mod(x(+, y), 3)), 0)";
  proves "Group" (all "not(sub(inter(S, fn(z, =(op(x, z), y))), {}))");
  proves "Group" (all "not(sub(inter(S, fn(z, =(op(z, x), y))), {}))");
  proves "Group" "Group(S, .(op, swap), e)";
  proves "Group" "Group(×(S, S), fn((p, q), (op(fst(p), fst(q)), op(snd(p), snd(q)))), (e, e))";
  proves "Abelian" "Abelian(S, .(op, swap), e)";
  no "Group" "Monoid(S, fn((x, y), x), e)" "({0, 1}, fn((x, y), mod(x(+, y), 2)), 0)";
  (* Generic algorithms *)
  let total = "total => on(Monoid, fn((S, op, e), fn(xs, fold(op, e, xs))))\n" in
  passed (total ^ "proof((S, op, e) => Monoid, sub(×(S, S), fn((x, y), =(total(S, op, e)([x, y, x]), op(x, op(y, x))))))") "Theorem";
  passed (total ^ "proof(G => Group, =(total(G)([]), fn((S, op, e), e)(G)))") "Theorem";
  rejected (total ^ "proof((S, op, e) => Monoid, sub(List(S), fn(xs, S(total(S, op, e)(xs)))))") "this proof has a gap";
  open_ "Monoid" "on(Group, fn((S, op, e), true))(S, op, e)";
  (* A number that is known *)
  let power = "power => fn((S, op, e), fn((x, n), if(=(n, 0), e, op(x, power(S, op, e)(x, n(-, 1))))))\n" in
  let powers t n =
    Printf.sprintf "%sproof((S, op, e) => %s, %s)" power t
      (all (Printf.sprintf "=(power(S, op, e)(op(x, y), %d), op(power(S, op, e)(x, %d), power(S, op, e)(y, %d)))" n n n))
  in
  passed (powers "Abelian" 5) "Theorem";
  rejected (powers "Group" 2) ("the law does not hold for the structure " ^ triangle);
  passed (power ^ "proof((S, op, e) => Monoid, sub(S, fn(x, =(power(S, op, e)(x, 3), op(x, op(x, x))))))") "Theorem";
let pick = "pick => fn((x, y, n), (if(n(<, 3), x, y), if(n(>, 3), x, y), if(=(n(+, 2, 3), 7), x, y), if(=(n(*, 3), 6), x, y)))\n" in
  passed (pick ^ "proof((S, op, e) => Monoid, sub(×(S, S), fn((x, y), =(pick(x, y, 2), (x, y, x, x)))))") "Theorem";
  passed (pick ^ "proof((S, op, e) => Monoid, sub(×(S, S), fn((x, y), =(pick(x, y, 3), (y, y, y, y)))))") "Theorem";
  proves "Group" "on(Monoid, fn((S, op, e), true))(S, op, e)";
  proves "Monoid" (all "=(on(S, id)(op(x, y)), op(x, y))");
  open_ "Group" "sub(S, fn(x, sub(inter(S, fn(y, =(op(x, y), x))), {(e)})))"

let all_rings () =
  let defs =
    "NZ => fn((S, zero), diff(S, {(zero)}))\nminus => fn((S, add, zero, mul, one), inverse(S, add, zero))\n\
     rec => fn((S, add, zero, mul, one), inverse(diff(S, {(zero)}), mul, one))\n\
     two => fn(f, fn((p, q), (f(fst(p), fst(q)), f(snd(p), snd(q)))))\n"
  in
  let law t body = Printf.sprintf "%sproof((S, add, zero, mul, one) => %s, %s)" defs t body in
  let proves t body = passed (law t body) "Theorem" in
  let open_ t body = rejected (law t body) "this proof has a gap" in
  let no t body why = rejected (law t body) ("the law does not hold for the structure " ^ why) in
  let modulo n = Printf.sprintf "({%s}, fn((x, y), mod(x(+, y), %d)), 0, fn((x, y), mod(x(*, y), %d)), 1)"
      (String.concat ", " (List.init n string_of_int)) n n in
  let all law = "sub(×(S, S), fn((x, y), " ^ law ^ "))" in
  let units law = "sub(×(NZ(S, zero), NZ(S, zero)), fn((x, y), " ^ law ^ "))" in
  let r = "(S, add, zero, mul, one)" in
  let neg x = "minus" ^ r ^ "(" ^ x ^ ")" and rec_ x = "rec" ^ r ^ "(" ^ x ^ ")" in
  (* Between structures *)
  passed "[sub(Field, Ring), sub(Ring, Semiring), sub(Field, Semiring), <(Field, Ring)]" "[true, true, true, true]";
  passed "[sub(Ring, Field), sub(Semiring, Ring), <(Ring, Field)]" "[false, false, false]";
  let part k t parts = Printf.sprintf "sub(%s, .(%s, fn((S, add, zero, mul, one), %s)))" k t parts in
  passed ("[" ^ part "Ring" "Abelian" "(S, add, zero)" ^ ", " ^ part "Ring" "Abelian" "(S, mul, one)" ^ "]") "[true, false]";
  passed ("[" ^ part "Semiring" "Monoid" "(S, mul, one)" ^ ", " ^ part "Semiring" "Group" "(S, add, zero)" ^ "]") "[true, false]";
  passed ("[" ^ part "Field" "Abelian" "(diff(S, {(zero)}), mul, one)" ^ ", " ^ part "Field" "Group" "(S, mul, one)" ^ "]") "[true, false]";
  (* The examples are what they are said to be. *)
  passed (Printf.sprintf "[Field%s, Field%s, Field%s, Ring%s, Field%s]" (modulo 2) (modulo 3) (modulo 5) (modulo 4) (modulo 4))
    "[true, true, true, true, false]";
  (* Sums of words *)
  let square = "mul(add(x, y), add(x, y))" in
  let sums a b = Printf.sprintf "=(%s, add(add(mul(x, x), add(%s, %s)), mul(y, y)))" square a b in
  List.iter (fun t -> proves t (all (sums "mul(x, y)" "mul(y, x)"))) [ "Semiring"; "Ring"; "Field" ];
  proves "Field" (all (sums "mul(x, y)" "mul(x, y)"));
  no "Ring" (all (sums "mul(x, y)" "mul(x, y)")) "({(0, 0, 0), ";
  no "Ring" (all "=(mul(x, y), mul(y, x))") "({(0, 0, 0), ";
  no "Field" "sub(S, fn(x, =(add(x, x), x)))" (modulo 2);
  no "Field" "sub(S, fn(x, =(add(x, x), zero)))" (modulo 3);
  no "Ring" "≠(zero, one)" "({0}, fn((x, y), 0), 0, fn((x, y), 0), 0)";
  proves "Field" "≠(zero, one)";
  no "Field" "≠(add(one, one), zero)" (modulo 2);
  open_ "Field" (Printf.sprintf "=(mul(add(one, one), %s), one)" (rec_ "add(one, one)"));
  proves "Semiring" "sub(S, fn(x, =(add(mul(zero, x), mul(x, one)), x)))";
  open_ "Semiring" (all (Printf.sprintf "=(%s, %s)" (neg "x") (neg "x")));
  proves "Ring" (all (Printf.sprintf "and(=(mul(%s, %s), mul(x, y)), =(add(x, %s), zero))" (neg "x") (neg "y") (neg "x")));
  no "Ring" (all (Printf.sprintf "=(mul(%s, y), mul(x, y))" (neg "x"))) (modulo 3);
  (* Fractions *)
  proves "Field" (units (Printf.sprintf "=(add(%s, %s), mul(add(x, y), %s))" (rec_ "x") (rec_ "y") (rec_ "mul(x, y)")));
  no "Field" (units (Printf.sprintf "=(%s, x)" (rec_ "x"))) (modulo 5);
  proves "Field" (units (Printf.sprintf "=(%s, x)" (rec_ (rec_ "x"))));
  open_ "Field" (Printf.sprintf "sub(S, fn(x, =(mul(x, %s), one)))" (rec_ "x"));
  open_ "Field" (units (Printf.sprintf "=(mul(add(x, y), %s), one)" (rec_ "add(x, y)")));
  open_ "Ring" (units (Printf.sprintf "=(%s, %s)" (rec_ "x") (rec_ "x")));
  (* Is it zero? *)
  let integral = all "or(≠(mul(x, y), zero), =(x, zero), =(y, zero))" in
  proves "Field" integral;
  no "Ring" integral (modulo 4);
  proves "Field" (units "≠(mul(x, mul(y, x)), zero)");
  no "Field" (units "≠(add(x, y), zero)") (modulo 2);
  proves "Ring" (all "or(≠(add(x, y), zero), =(add(y, x), zero))");
  proves "Ring" (all (Printf.sprintf "or(≠(add(x, y), zero), =(x, %s))" (neg "y")));
  no "Semiring" (all "or(≠(add(x, y), zero), =(x, zero))") (modulo 2);
  let less = "add(x, " ^ neg "y" ^ ")" in
  proves "Field" (all (Printf.sprintf "or(=(%s, zero), =(mul(%s, %s), one))" less less (rec_ less)));
  proves "Field" (Printf.sprintf "sub(×(NZ(S, zero), S), fn((a, b), not(sub(inter(S, fn(y, =(add(mul(a, y), b), zero))), {}))))");
  no "Field" "sub(×(S, S), fn((a, b), not(sub(inter(S, fn(y, =(mul(a, y), b))), {}))))" (modulo 2);
  no "Ring" (Printf.sprintf "sub(×(S, →(S, S)), fn((x, f), or(≠(add(x, %s), zero), =(f(x), zero))))" (neg "f(x)")) (modulo 2);
  no "Field" (units (Printf.sprintf "=(%s, %s)" (rec_ "x") (rec_ "y"))) (modulo 3);
  no "Ring" (all "≠(x, y)") (modulo 2);
  open_ "Ring" (all "or(≠(add(x, one), add(y, one)), =(x, y))");
  open_ "Field" (units "=(mul(x, inverse(diff(S, {(one)}), mul, one)(x)), one)");
  (* In a semiring `=` need not answer for functions. *)
  open_ "Semiring" (all "or(≠(x, zero), =(x, zero))");
  (* New structures *)
  proves "Ring" "Ring(S, add, zero, .(mul, swap), one)";
  let pairs t = t ^ "(×(S, S), two(add), (zero, zero), two(mul), (one, one))" in
  proves "Semiring" (pairs "Semiring");
  proves "Ring" (pairs "Ring");
  no "Field" (pairs "Field") (modulo 2);
  proves "Field" "VectorSpace((S, add, zero), (S, add, zero, mul, one), mul)";
  proves "Ring" "Module((S, add, zero), (S, add, zero, mul, one), mul)";
  proves "Field"
    "VectorSpace((×(S, S), two(add), (zero, zero)), (S, add, zero, mul, one), fn((r, p), (mul(r, fst(p)), mul(r, snd(p)))))";
  rejected "proof(x => VectorSpace, Module(x))" "this proof has a gap"

let random_subtypes () =
  Random.init 5;
  let p = Printf.sprintf in
  let type_, parse, type_of, w, values, show = random_types () in
  let yes = ref 0 and no = ref 0 and unknown = ref 0 in
  for _ = 1 to 4_000 do
    let a = type_ 2 in
    let b = type_ 2 in
    let ta = type_of a and tb = type_of b in
    (* The algebra agrees with asking each part. *)
    List.iter
      (fun v ->
        let at t = Subtype.holds w (parse (p "fn(x, has(%s, x))" t)) v in
        let both f = match at a, at b with Some x, Some y -> Some (f x y) | _ -> None in
        let same t want = if at t <> want then check (p "%s at %s" t (show v)) false (fun () -> "") in
        same (p "inter(%s, %s)" a b) (both ( && ));
        same (p "union(%s, %s)" a b) (both ( || ));
        same (p "diff(%s, %s)" a b) (both (fun x y -> x && not y));
        same (p "comp(%s)" a) (Option.map not (at a));
        let inside = at (p "fn(x, snd(on(%s, id)(x), true))" a) in
        check (p "on(%s, id) at %s" a (show v)) (inside = if at a = Some true then Some true else None) (fun () -> ""))
      [ values.(Random.int (Array.length values)) ];
    let outside = List.find_opt (fun v -> Subtype.holds w ta v = Some true && Subtype.holds w tb v <> Some true) (Array.to_list values) in
    match Subtype.sub w ta tb, outside with
    | Some true, Some v ->
      check (p "sub(%s, %s)" a b) false (fun () -> "proven, but not for " ^ show v)
    | Some true, None -> incr yes
    | Some false, _ -> incr no
    | None, _ -> incr unknown
  done;
  check "random subtypes of every kind" (!yes > 200 && !no > 200 && !unknown < 400) (fun () ->
      p "%d true, %d false, %d undecided" !yes !no !unknown)

(* Types that refer to each other. Inside a List they may do so freely. *)
let recursive_types () =
  Random.init 8;
  let pick a = a.(Random.int (Array.length a)) in
  let p = Printf.sprintf in
  let ctx = Interp.create (fst (recorder [])) in
  let rec body i d =
    let next () = pick [| "R0"; "R1"; "R2"; "defer(R0)"; "defer(R1)"; "Number" |] in
    match Random.int 10 with
    | 0 | 1 when d > 0 -> p "or(%s, %s)" (body i (d - 1)) (body i (d - 1))
    | 2 when d > 0 -> p "and(%s, %s)" (body i (d - 1)) (body i (d - 1))
    | 3 when d > 0 -> p "not(%s)" (body i (d - 1))
    | 4 when i > 0 -> p "R%d(x)" (Random.int i)
    | 5 -> pick [| "Number(x)"; "=(x, [])"; "=(x, 1)"; "=(len(x), 1)" |]
    | 6 | 7 -> p "×(%s, %s)(x)" (next ()) (next ())
    | _ -> p "List(%s)(x)" (next ())
  in
  let values =
    let rec grow n vs =
      if n = 0 then vs
      else
        let one = List.map (fun v -> Value.of_list [ v ]) vs in
        let two = List.map (fun v -> Value.(of_list [ v; Nil ])) vs in
        let pairs = List.concat_map (fun v -> Value.[ Tuple [ v; v ]; Tuple [ int 1; v ]; Tuple [ v; Nil ] ]) vs in
        grow (n - 1) (Subtype.distinct (vs @ one @ two @ pairs))
    in
    grow 3 Value.[ int 1; int 2; Nil; Bool true ]
  in
  let yes = ref 0 and no = ref 0 in
  for _ = 1 to 1_500 do
    let src = String.concat "\n" (List.init 3 (fun i -> p "R%d => fn(x, %s)" i (body i 2))) in
    let m = Value.new_module "." in
    List.iter
      (function
        | Ast.Bind (_, x, e) ->
          Hashtbl.replace m.binds x (Value.ready (Eval.eval ctx (Interp.env_of m) e))
        | _ -> ())
      (Parser.session "" src);
    let w = Builtins.predicates ctx in
    let r i = match (Hashtbl.find m.binds (p "R%d" i)).state with Done v -> v | _ -> assert false in
    List.iter
      (fun (i, j) ->
        let outside v = Subtype.holds w (r i) v = Some true && Subtype.holds w (r j) v = Some false in
        match Subtype.sub w (r i) (r j), List.find_opt outside values with
        | Some true, Some v ->
          check (p "%s\nsub(R%d, R%d)" src i j) false (fun () ->
              "proven, but not for " ^ Eval.show_value ctx v)
        | Some true, None -> incr yes
        | Some false, _ -> incr no
        | None, _ -> ())
      [ (0, 1); (1, 0); (1, 2); (2, 1) ]
  done;
  check "recursive types of both kinds" (!yes > 200 && !no > 200) (fun () ->
      p "%d true, %d false" !yes !no)

(* Types and sets are a Boolean algebra, ordered by `sub`. Equality of types
   cannot be decided, so both sides are asked about many values. *)
let laws () =
  Random.init 6;
  let p = Printf.sprintf in
  let type_, _, type_of, w, values, show = random_types () in
  let union = p "union(%s, %s)" and inter = p "inter(%s, %s)" in
  let comp = p "comp(%s)" and diff = p "diff(%s, %s)" in
  let proven = ref 0 and open_ = ref 0 in
  for _ = 1 to 1_000 do
    let a = type_ 1 in
    let b = type_ 1 in
    let c = type_ 1 in
    let equal law x y =
      let tx = type_of x and ty = type_of y in
      match List.find_opt (fun v -> Subtype.holds w tx v <> Subtype.holds w ty v) (Array.to_list values) with
      | Some v -> check (p "%s: %s = %s" law x y) false (fun () -> "not for " ^ show v)
      | None -> ()
    in
    List.iter
      (fun (name, op, other, neutral, absorbing) ->
        equal (name ^ " is commutative") (op a b) (op b a);
        equal (name ^ " is associative") (op (op a b) c) (op a (op b c));
        equal (name ^ " is idempotent") (op a a) a;
        equal (name ^ " distributes") (op a (other b c)) (other (op a b) (op a c));
        equal (name ^ " absorbs") (op a (other a b)) a;
        equal (name ^ " has an identity") (op neutral a) a;
        equal (name ^ " has an identity on the right") (op a neutral) a;
        equal (name ^ " has a zero") (op a absorbing) absorbing;
        equal (name ^ " of a complement") (op a (comp a)) absorbing;
        equal ("De Morgan for " ^ name) (comp (op a b)) (other (comp a) (comp b)))
      [ ("union", union, inter, "{}", "Any"); ("inter", inter, union, "Any", "{}") ];
    equal "comp twice" (comp (comp a)) a;
    equal "diff" (diff a b) (inter a (comp b));
    (* The order. An undecided answer breaks no law. *)
    let sub x y = Subtype.sub w (type_of x) (type_of y) in
    let below x y =
      match sub x y with
      | Some true -> incr proven
      | None -> incr open_
      | Some false -> check (p "sub(%s, %s)" x y) false (fun () -> "false")
    in
    let t = type_of a in
    check (p "sub(A, A) for %s" a) (Subtype.sub w t t = Some true) (fun () -> "not true");
    below (inter a b) a;
    below a (union a b);
    below (inter (inter a b) c) a;
    if sub a b = Some true then begin
      if sub b a = Some true then equal "sub both ways" a b;
      if sub b c = Some true then below a c
    end
  done;
  check "laws of the order" (!proven > 10 * !open_) (fun () ->
      p "%d proven, %d undecided" !proven !open_)

(* The forms that do not evaluate all their arguments, written as functions. *)
let own_forms = {|If  => fn((c, defer(a), defer(b)), get(map(true => a, false => b), c))
And => fn((a, defer(b)), and(a, b))
Or  => fn((a, defer(b)), or(a, b))
|}

let with_own_forms src =
  let letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' in
  let b = Buffer.create 1000 and n = String.length src in
  let rec go i =
    if i < n then begin
      let at (name, own) =
        let l = String.length name in
        if i + l < n && String.sub src i l = name && src.[i + l] = '(' && (i = 0 || not (letter src.[i - 1])) then Some (l, own)
        else None
      in
      match List.find_map at [ ("if", "If"); ("and", "And"); ("or", "Or") ] with
      | Some (l, own) -> Buffer.add_string b own; go (i + l)
      | None -> Buffer.add_char b src.[i]; go (i + 1)
    end
  in
  go 0;
  own_forms ^ Buffer.contents b

(* Parameters written defer(x). *)
let deferred () =
  let passed src = passed (own_forms ^ src) and warned src = warned (own_forms ^ src) in
  let rejected src = rejected (own_forms ^ src) in
  passed "If(true, 1, 1 / 0)" "1";
  rejected "If(false, 1, 1 / 0)" "division by zero";
  rejected "If(true, 1)" "function fn((c, defer(a), defer(b)), ...) takes 3 argument(s), got 2";
  (* The condition is known in the branches, also through other functions. *)
  passed "f => fn(x, If(x = 0, 0, 1 / x))\n(f(0), f(2))" "(0, 1/2)";
  passed "f => fn(xs, If(xs = [], 0, head(xs)))\nf([3])" "3";
  passed "f => fn(x, If(Or(x = 0, x = 1), 0, 1 / (x * (x - 1))))\nf(3)" "1/6";
  passed "f => fn(x, And(x ≠ 0, (1 / x) > 2))\nf(0)" "false";
  warned "f => fn(x, If(x = 1, 0, 1 / x))\nasync(read(\"in\"), fn(s, log(f(len(s)))))" "division by zero" "";
  passed "unless => fn((c, defer(a), defer(b)), If(c, b, a))\nf => fn(x, unless(x = 0, 1 / x, 0))\nf(4)" "1/4";
  (* The names of the function and of its call do not mix. *)
  passed "b => 7\nadd => fn((a, defer(x)), fn(b, (a + x) + b))\nf => fn((a, b), add(b, a * 10)(b))\nf(1, 2)" "14";
  passed "k => 5\ng => fn(defer(x), let(k => 1, x + k))\nh => fn(k, g(k))\nh(3)" "4";
  passed "g => fn(defer(x), let(a => b, b => 2, x + a))\nh => fn(a, g(a))\nh(3)" "5";
  (* It is computed when its name is used, and that may be never. *)
  passed "f => fn(defer(x), 5)\nf(1 / 0)" "5";
  rejected "f => fn(defer(x), [x])\nlet(y => f(1 / 0), 5)" "division by zero";
  passed "f => fn((c, defer(x)), if(c, x, f(true, x)))\nf(false, 3)" "3";
  rejected "p => (true, 1, 1 / 0)\nIf(p)" "division by zero";
  rejected "fn((c, a, b), If(c, a, b))(true, 1, 1 / 0)" "division by zero";
  passed "fn((c, a, defer(b)), If(c, a, b))(true, 1, 1 / 0)" "1";
  (* An operator that is claimed to be associative stops early as well. *)
  let claims = "Bool => {true, false}\nclaim(Monoid(Bool, And, true))\nclaim(Monoid(Bool, Or, false))\n" in
  passed (claims ^ "(And(false, true, (1 / 0) = 1), false And true And ((1 / 0) = 1), And(), Or(true, false, (1 / 0) = 1))")
    "(false, false, true, true)";
  rejected (claims ^ "And(true, true, (1 / 0) = 1)") "division by zero";
  passed (claims ^ "fold(And, true, [true, false])") "false";
  (* Recursion *)
  passed "f => fn(n, If(n = 0, 0, f(n - 1)))\nf(100)" "0";
  passed "sum_to => fn(n, If(n = 0, 0, n + sum_to(n - 1)))\nsum_to(10)" "55";
  passed "then => fn((a, defer(b)), effect(a, b))\ndown => fn(n, If(n = 0, ok(()), then(ok(()), down(n - 1))))\nasync(down(20), ok)" "";
  (* Laws. What is not used may fail. *)
  let bools = "Bool => {true, false}\nImplies => fn((p, defer(q)), If(p, q, true))\n" in
  List.iter
    (fun law -> passed (bools ^ "proof((a => Bool, b => Bool, c => Bool), " ^ law ^ ")") "Theorem")
    [ "And(a, b) = and(a, b)"; "And(a, b) = And(b, a)"; "Or(a, b) = or(b, a)"; "Implies(a, b) = or(not(a), b)";
      "Implies(a, Implies(b, c)) = Implies(And(a, b), c)"; "If(a, b, c) = if(a, b, c)" ];
  List.iter
    (fun law -> passed (bools ^ "proof(x => Number, " ^ law ^ ")") "Theorem")
    [ "Or(x = 0, (x / x) = 1)"; "If(x = 0, true, (x * (1 / x)) = 1)"; "Implies(x > 1, x > 0)"; "Or(true, (1 / x) = 1)" ];
  rejected (bools ^ "proof(x => Number, Implies(x > 0, x > 1))") "the law does not hold for";
  rejected "P => fn(x, (1 / x) = 1)\nproof(x => Number, Or(P(x), true))" "this proof has a gap";
  passed "P => fn(x, (1 / x) = 1)\nproof(x => Number, Or(true, P(x)))" "Theorem";
  let natural = "Natural => fn(n, Integer(n) and (n > -1))\nsum_to => fn(n, If(n = 0, 0, n + sum_to(n - 1)))\n" in
  passed (natural ^ "proof(n => Natural, (2 * sum_to(n)) = (n * (n + 1)))") "Theorem";
  rejected (natural ^ "proof(n => Natural, (3 * sum_to(n)) = (n * (n + 1)))") "the law does not hold for Number 1";
  (* Such a function gives a value where another one fails, so they differ. *)
  passed "And = And" "true";
  let types = "T => fn(defer(a), true)\nU => fn(a, true)\n" in
  List.iter (fun q -> rejected (types ^ q) "cannot decide whether two functions are equal") [ "T = U"; "U = T" ];
  passed (types ^ "(sub(T, U), sub(U, T), T(1 / 0))") "(true, true, true)";
  rejected "fn(defer(1), 2)" "`fn` expects a name";
  rejected "let(defer(x) => 1, x)" "`let` expects a name"

(* Mostly well-typed random programs, with functions, recursion and a file
   whose content the checker does not know. *)
(* With [library], a part of each program is in a file that it imports. With [own],
   it uses [own_forms]. *)
(* Part k of n checks every n-th program, from the k-th on. All parts generate all
   programs, so together they check the same ones as a single part. *)
let random ?(library = false) ?(own = false) ?(part = (1, 1)) times () =
  Random.init (if own then 12 else 7);
  let pick a = a.(Random.int (Array.length a)) in
  let p = Printf.sprintf in
  let rec num d vars =
    if Random.int 25 = 0 then any d vars
    else if d = 0 then pick [| "0"; "1"; "2"; "-3"; "7"; "n"; pick vars |]
    else
      let n () = num (d - 1) vars and l () = list (d - 1) vars and b () = bool (d - 1) vars in
      match Random.int 21 with
      | 19 when Random.bool () -> p "%s(-, %s)" (char (d - 1) vars) (char (d - 1) vars)
      | 19 -> p "code(%s)" (char (d - 1) vars)
      | 0 | 1 -> p "+(%s, %s)" (n ()) (n ())
      | 2 -> p "%s(*, %s)" (n ()) (n ())
      | 3 -> p "%s(-, %s)" (n ()) (n ())
      | 4 -> p "mod(%s, %s)" (n ()) (n ())
      | 5 -> p "len(%s)" (l ())
      | 6 -> p "head(%s)" (l ())
      | 7 -> p "if(%s, %s, %s)" (b ()) (n ()) (n ())
      | 8 -> p "fold(+, %s, %s)" (n ()) (l ())
      | 9 -> p "fact(mod(%s, 4))" (n ())
      | 10 -> p "fn(v, %s)(%s)" (num (d - 1) [| "v"; pick vars |]) (n ())
      | 11 -> p "get(map((0, %s), (1, %s), (_, %s)), %s)" (n ()) (n ()) (n ()) (n ())
      | 13 -> p "%s(/, %s)" (n ()) (n ())
      (* The same operations, guarded: often safe, but not always. *)
      | 14 -> let a = n () in p "if(=(%s, 0), %s, %s(/, %s))" a (n ()) (n ()) a
      | 15 -> let a = n () in p "if(>(%s, 1), div(%s, %s(-, 1)), %s)" a (n ()) a (n ())
      | 16 -> let a = l () in p "if(=(len(%s), 0), %s, head(%s))" a (n ()) a
      | 17 ->
        let a = pick vars in
        p "if(or(<(%s, 1), =(mod(%s, 2), 0)), 1, get(map((1, 2), (3, 4), (_, 1(/, %s))), %s))" a a a a
      | 18 -> p "get(map((0, %s), (1, %s), (2, 5)), mod(%s, 3))" (n ()) (n ()) (n ())
      | 12 -> p "match(map((\"ok\", neg), (\"err\", len)), %s)" (tag (d - 1) vars)
      | _ -> n ()
  and bool d vars =
    if Random.int 25 = 0 then any d vars
    else if d = 0 then pick [| "true"; "false" |]
    else
      let n () = num (d - 1) vars and b () = bool (d - 1) vars in
      match Random.int 9 with
      | 7 when Random.bool () ->
        let v () = pick [| "true"; "false"; b (); b (); n () |] in
        let m () = p "map((%s, %s), (_, %s))" (pick [| "0"; "1"; "n"; "(n)"; "ok" |]) (v ()) (v ()) in
        (* With a key that the checker does not know, it says nothing about the map. *)
        let s () = p "map(((%s), %s))" (pick [| "0"; "1"; "2"; "n"; "n(+, 1)" |]) (v ()) in
        let set () = if Random.bool () then m () else s () in
        let x = set () and y = set () in
        let x, y = if Random.bool () then (x, y) else (y, x) in
        p "%s(%s, %s)(%s)" (pick [| "union"; "inter"; "diff" |]) x y (n ())
      | 7 -> p "has(map((1, %s), (%s, true)), %s)" (b ()) (pick [| "0"; "n"; "[]"; "(n)" |]) (n ())
      | 8 ->
        let set () = p "map(((%s), %s))" (n ()) (b ()) in
        let t () = match Random.int 3 with 0 -> "Number" | 1 -> set () | _ -> p "inter(Number, %s)" (set ()) in
        p "%s(%s, %s)" (pick [| "sub"; "<"; ">" |]) (t ()) (t ())
      | 0 -> p "%s(<, %s)" (n ()) (n ())
      | 1 -> p "=(%s, %s)" (n ()) (n ())
      | 2 -> p "and(%s, %s)" (b ()) (b ())
      | 3 -> p "or(%s, %s)" (b ()) (b ())
      | 4 -> p "not(%s)" (b ())
      | 5 -> p "Even(%s)" (any (d - 1) vars)
      | _ -> p "Number(%s)" (any (d - 1) vars)
  and list d vars =
    if Random.int 25 = 0 then any d vars
    else if d = 0 then pick [| "[]"; "s"; "lmap(code, s)"; "\"ab\""; "[1, 2]"; "take(3, nat)" |]
    else
      let n () = num (d - 1) vars and l () = list (d - 1) vars in
      match Random.int 9 with
      | 0 -> p "[%s, %s]" (n ()) (n ())
      | 7 -> p "show(%s)" (any (d - 1) vars)
      | 8 -> p "[%s, defer(%s)]" (n ()) (n ())
      | 1 -> p "cat(%s, %s)" (l ()) (l ())
      | 2 -> p "tail(%s)" (l ())
      | 3 -> p "lmap(fn(v, %s), %s)" (num (d - 1) [| "v"; pick vars |]) (l ())
      | 4 -> p "filter(fn(v, %s), %s)" (bool (d - 1) [| "v" |]) (l ())
      | 5 -> p "take(mod(%s, 5), %s)" (n ()) (l ())
      | _ -> p "if(%s, %s, %s)" (bool (d - 1) vars) (l ()) (l ())
  and char d vars =
    match Random.int 5 with
    | 0 -> p "head(%s)" (list d vars)
    | 1 -> p "char(%s)" (num d vars)
    | 2 -> p "if(=(%s, 'a'), 'b', %s)" (pick [| "'a'"; "head(s)" |]) (pick [| "'a'"; "'c'"; "1" |])
    | 3 -> any (max 0 (d - 1)) vars
    | _ -> pick [| "'a'"; "'0'"; "char(98)" |]
  and tag d vars =
    match Random.int 3 with
    | 0 -> p "ok(%s)" (num d vars)
    | 1 -> p "err(%s)" (list d vars)
    | _ -> p "if(%s, ok(%s), err(\"no\"))" (bool d vars) (num d vars)
  and any d vars =
    match Random.int 6 with
    | 4 -> if d = 0 then "'a'" else char (d - 1) vars
    | 0 -> bool d vars
    | 1 -> list d vars
    | 2 -> tag d vars
    | 3 -> pick [| "neg"; "()"; "(1, 2)"; "nothing"; "M" |]
    | _ -> num d vars
  in
  let counts = Array.make 3 0 and fine = ref 0 and inside = ref 0 in
  let lib = Filename.temp_file "axm" ".axm" in
  for i = 1 to times do
    let mine = i mod snd part = fst part mod snd part in
    let vars = [| "n"; "m" |] in
    let src =
      if library then begin
        let text =
          p "%s\nn => 2\ns => \"xyz\"\nf => fn(n, %s)\ng => fn((h, n), %s)\nlater => fn((h, n), cat([n], defer(later(h, h(n)))))"
            prelude (num 2 [| "n" |]) (num 1 [| "h(n)"; "n"; "h(f(n))" |])
        in
        if mine then Out_channel.with_open_bin lib (fun oc -> output_string oc (library_of text));
        let own = [| "n"; "f(n)"; "f(0)"; p "g(fn(v, %s), n)" (num 1 [| "v"; "f(v)" |]); "g(f, n)"; "head(tail(later(f, n)))" |] in
        p "%s\nm => %s\nasync(read(\"in\"), fn(s, async(ok(%s), fn(m, effect(log(%s), log(%s))))))"
          (if mine then taking lib else "")
          (if Random.int 3 = 0 then num 1 own else "3")
          (num 1 (Array.append own [| "m"; "f(m)"; "f(len(s))" |]))
          (num 2 [| "m"; "f(m)"; "g(f, m)"; "f(len(s))" |])
          (any 1 (Array.append own [| "f(m)" |]))
      end
      else
      p "%s\nn => 2\ns => \"xyz\"\nm => %s\nf => fn(n, %s)\nasync(read(\"in\"), fn(s, async(ok(%s), fn(m, effect(log(%s), log(%s))))))"
        prelude
        (if Random.int 3 = 0 then num 2 [| "n" |] else "3")
        (num 2 [| "n" |]) (num 2 vars) (num 3 vars) (any 2 vars)
    in
    let files = [ ("in", pick [| ""; "a"; "data" |]) ] in
    let src =
      if not own then src
      else begin
        let src' = with_own_forms src in
        let result (_, r, trace) = (Result.map_error (fun _ -> ()) r, trace) in
        check ("the same with its own `if`: " ^ src) (result (both ~files src) = result (both ~files src')) (fun () -> "");
        src'
      end
    in
    if mine then
    match both ~files src with
    | v, r, _ ->
      if Result.is_ok r then incr fine;
      let k = match v with Rejected _ -> 0 | Warned _ -> 1 | Passed -> 2 in
      counts.(k) <- counts.(k) + 1;
      agree src v (Result.map (fun _ -> ()) r);
      foreseen src v (Result.map (fun _ -> ()) r);
      (match r with Error m when contains m "\n  inside " -> incr inside | _ -> ())
    | exception e -> check src false (fun () -> Printexc.to_string e)
  done;
  Sys.remove lib;
  check "random programs of every kind"
    (Array.for_all (fun n -> n > 100) counts && !fine > 100 && (!inside > 100) = library)
    (fun () ->
      p "%d rejected, %d warned, %d passed, %d ran, %d failed in the library" counts.(0) counts.(1)
        counts.(2) !fine !inside)

(* A call that takes too long to run. *)
exception Endless

(* Seconds of processor time, so that other processes make no difference. *)
let within seconds f =
  let old = Sys.signal Sys.sigvtalrm (Signal_handle (fun _ -> raise Endless)) in
  let timer value = ignore (Unix.setitimer ITIMER_VIRTUAL { it_interval = 0.; it_value = value }) in
  timer seconds;
  match f () with
  | v -> timer 0.; Sys.set_signal Sys.sigvtalrm old; Some v
  | exception Endless -> Sys.set_signal Sys.sigvtalrm old; None

(* Random recursion on numbers and lists that the checker does not know,
   followed by a certain error. The program may only be rejected if it really
   gets to that error. *)
let endings () =
  Random.init 8;
  let pick a = a.(Random.int (Array.length a)) in
  let p = Printf.sprintf in
  let other = function "a" -> "b" | _ -> "a" in
  let number x =
    let k = pick [| "1"; "1"; "2"; "3"; "0"; "1(/, 2)"; "0.5" |] in
    pick
      [| p "%s(-, %s)" x k; p "%s(-, %s)" x k; p "-(%s, 1)" x; p "pred(%s)" x; p "succ(%s)" x;
         p "%s(+, %s)" x k; p "+(%s, %s)" k x; p "div(%s, 2)" x; p "%s(/, 2)" x; x; other x;
         p "mod(%s, %s)" (other x) x; p "mod(%s, 3)" x; p "%s(-, %s)" x (other x); k |]
  in
  let test () =
    let x = pick [| "a"; "b" |] in
    match Random.int 8 with
    | 0 | 1 | 2 -> p "<(%s, %s)" x (pick [| "1"; "2"; "0" |])
    | 3 -> p ">(%s, %s)" x (pick [| "50"; "9"; "0" |])
    | 4 | 5 -> p "=(%s, %s)" x (pick [| "0"; "0"; "1"; "50" |])
    | 6 -> p "=(mod(%s, 2), 0)" x
    | _ -> "<(a, b)"
  in
  let list () = pick [| "xs"; "tail(xs)"; "tail(xs)"; "tail(tail(xs))"; "cat([1], xs)" |] in
  let rec again d =
    let f = pick [| "f"; "f"; "f"; "g" |] in
    let arg x = if d > 0 && Random.int 8 = 0 then again 0 else number x in
    let args = p "%s(%s, %s, %s)" f (arg "a") (arg "b") (list ()) in
    match Random.int 5 with
    | 0 -> p "+(1, %s)" args
    | 1 when d > 0 -> p "+(%s, %s)" args (again 0)
    | _ -> args
  in
  let rec body d =
    if d = 0 then again 1
    else
      let test = if Random.int 3 = 0 then "=(xs, [])" else test () in
      p "if(%s, %s, %s)" test
        (if Random.int 4 = 0 then body (d - 1) else pick [| "a"; "0"; "b" |])
        (body (d - 1))
  in
  let proven = ref 0 and open_ = ref 0 in
  for _ = 1 to 300 do
    let size () = pick [| "len(s)"; "len(s)"; "3"; "60"; "len(s)(+, 1)" |] in
    let src =
      p "f => fn((a, b, xs), %s)\ng => fn((a, b, xs), %s)\nasync(read(\"in\"), fn(s, log([f(%s, %s, s), 1(+, true)])))"
        (body (1 + Random.int 3)) (body (1 + Random.int 2)) (size ()) (size ())
    in
    let run n = within 2. (fun () -> both ~files:[ ("in", String.make n 'x') ] src) in
    match verdict_of src with
    | Rejected _ ->
      incr proven;
      List.iter
        (fun n ->
          match run n with
          | Some (v, (Error m as r), _) when not (contains m "too deep") -> agree src v (Result.map ignore r)
          | r ->
            check (p "ends for %d: %s" n src) false (fun () ->
                match r with Some (_, r, _) -> show r | None -> "no end in sight"))
        [ 0; 1; 2; 7; 12 ]
    | _ -> incr open_
  done;
  check "random recursion" (!proven > 60 && !open_ > 60) (fun () ->
      p "%d proven to end, %d not" !proven !open_)

(* The REPL keeps what was accepted, and forgets what was rejected. *)
let sessions () =
  let s = Check.session () in
  let step src want =
    let v = Check.source s src in
    let got = match v with Rejected _ -> "rejected" | Warned _ -> "warned" | Passed -> "passed" in
    check ("session: " ^ src) (got = want) (fun () -> shown v)
  in
  step "x => 1" "passed";
  step "y => x(+, true)" "rejected";
  step "y => x(+, 1)" "passed";
  step "f => fn(a, a(+, y))" "passed";
  step "f(true)" "rejected";
  step "claim(=(f(1), 3))" "passed";
  step "claim(=(f(1), 4))" "rejected";
  (* In a session an effect that fails is an answer, not an error. *)
  step {|async(read("in"), fn(s, s(+, 1)))|} "warned";
  let lib = Filename.temp_file "axm" ".axm" in
  let oc = open_out_bin lib in
  output_string oc (library_of "two => 2\nlen => fn(_, 7)\nhalf => fn(n, 1(/, n))");
  close_out oc;
  let import names = Printf.sprintf "import(\"%s\" => L(%s))\n" lib names in
  passed (import "len" ^ "len([])") "7";
  passed (import "two" ^ "len([])") "0";
  passed (import "two" ^ "len => L(\"len\")\nlen([])") "7";
  rejected (import "half" ^ "half(0)") "division by zero";
  warned (import "half" ^ "async(read(\"in\"), fn(s, log(half(len(s)))))") "division by zero is possible" "";
  (* A warning about a library comes once for each call. *)
  let v, _, _ =
    both (import "half" ^ "async(read(\"in\"), fn(s, effect(log(half(len(s))), log(half(len(s))))))")
  in
  (* One of three functions, two of which fail: each at its own call. *)
  let picked, _, _ =
    let oc = open_out_bin lib in
    output_string oc (library_of "two => 2\nlen => fn(_, 7)\nhalf => fn(n, 1(/, n))\npick => fn((h, n), h(n))");
    close_out oc;
    both (import "half, pick" ^ "async(read(\"in\"), fn(s, log(show(pick(if(len(s)(<, 3), fn(v, succ(true)), if(len(s)(<, 5), half, id)), 0)))))")
  in
  let place = Some { Ast.file = Interp.shown lib; line = 4; col = 15 } in
  check "a warning for each call to a library"
    (match v with
     | Warned [ a; b ] -> a.pos.line = 3 && b.pos.line = 3 && a.pos <> b.pos && a.inside = place && b.inside = place
     | _ -> false)
    (fun () -> shown v);
  check "each alternative of a library function has its own call"
    (match picked with
     | Warned is ->
       let calls = List.map (fun (i : Check.issue) -> (i.pos.col, i.inside)) is in
       calls = [ (34, place); (62, None) ]
     | _ -> false)
    (fun () -> shown picked);
  let s = Check.session () in
  let step src want =
    let got = match Check.source s src with Rejected _ -> "rejected" | Warned _ -> "warned" | Passed -> "passed" in
    check ("session: " ^ src) (got = want) (fun () -> got)
  in
  step "L" "rejected";
  step (import "two" ^ "two => 3") "rejected";
  (* The bindings of that input are gone. *)
  step "L" "rejected";
  step (import "two, len") "passed";
  step "claim(=(two(+, len([])), 9))" "passed";
  step (import "two, len") "passed";
  Sys.remove lib

(* Loops of more steps than the checker follows one by one. *)
let library =
  {|max      => fn((x, y), if(x(>, y), x, y))
reverse  => fn(xs, fold(fn((done, x), cat([x], done)), [], xs))
foldr    => fn((f, e, xs), fold(fn((acc, x), f(x, acc)), e, reverse(xs)))
all      => fn((p, xs), fold(and, true, lmap(p, xs)))
any      => fn((p, xs), fold(or, false, lmap(p, xs)))
range    => fn((a, b), if(a(>, b), [], cat([a], defer(range(a(+, 1), b)))))
iterate  => fn((f, x), cat([x], defer(iterate(f, f(x)))))
fst      => fn((x, _), x)
zip      => fn((xs, ys), if(or(=(xs, []), =(ys, [])), [], cat([(head(xs), head(ys))], defer(zip(tail(xs), tail(ys))))))
take_while => fn((p, xs), if(=(xs, []), [], let((x, head(xs)), if(p(x), cat([x], defer(take_while(p, tail(xs)))), []))))
|}

let long_loops () =
  let passed src = passed (library ^ src) and warned src = warned (library ^ src) in
  let rejected src = rejected (library ^ src) in
  let fails src want =
    let v, r, _ = both (prelude ^ "\n" ^ library ^ src) in
    let covers (i : Check.issue) = contains i.text want in
    check ("warned, and fails: " ^ src)
      (match v, r with
       | Warned is, Error m -> List.exists covers is && contains m want
       | Rejected i, Error m -> covers i && contains m want
       | _ -> false)
      (fun () -> shown v ^ "\n     interpreter: " ^ show r)
  in
  (* Lists *)
  passed "fold(+, 0, range(1, 5000))" "12502500";
  passed "fold(+, 0, lmap(fn(x, 1(/, x)), range(1, 5000)))(<, 100)" "true";
  passed "len(reverse(range(1, 20000)))" "20000";
  passed "len(filter(fn(x, =(mod(x, 2), 0)), range(1, 5000)))" "2500";
  passed "len(zip(range(1, 5000), iterate(succ, 1)))" "5000";
  passed "fold(+, 0, take_while(fn(x, x(<, 4000)), iterate(succ, 1)))" "7998000";
  passed "len(take(3000, iterate(succ, 1)))" "3000";
  passed "=(range(1, 3000), range(1, 3000))" "true";
  passed "List(Number)(range(1, 3000))" "true";
  passed "any(fn(x, =(x, 4000)), range(1, 5000))" "true";
  passed "foldr(+, 0, range(1, 5000))" "12502500";
  passed "len(fold(cat, [], lmap(fn(n, range(1, n)), range(1, 100))))" "5050";
  fails "fold(+, 0, range(1, 5000))\n1(+, true)" "`+` expects Number, got Boolean true";
  fails "fold(+, 0, lmap(fn(x, 1(/, x(-, 4000))), range(1, 5000)))" "division by zero";
  warned "fold(max, 0, lmap(fn(x, 1(/, x(-, 6000))), range(1, 5000)))" "division by zero is possible" "0";
  (* What comes at the end is seen, however long that takes. *)
  fails {|fold(+, 0, cat(range(1, 3000), ["a"]))|} {|`+` expects Number, got List "a"|};
  fails "len(lmap(succ, cat(range(1, 3000), [true])))" "`succ` expects Number, got Boolean true";
  fails "all(fn(x, x(<, 9)), cat(reverse(range(1, 3000)), [true]))" "`<` is not defined for Boolean true";
  rejected "len(lmap(succ, cat(range(1, 300), [true])))" "`succ` expects Number, got Boolean true";
  (* Recursion *)
  let steps = "steps => fn(n, if(=(n, 1), 0, 1(+, steps(if(=(mod(n, 2), 0), n(/, 2), n(*, 3)(+, 1))))))\n" in
  passed (steps ^ "fold(max, 0, lmap(steps, range(1, 1000)))") "178";
  fails "f => fn(n, if(=(n, 0), 1(/, 0), f(pred(n))))\nf(100)" "division by zero";
  (* Effects *)
  let loop last step = Printf.sprintf "loop => fn(n, if(=(n, 0), %s, effect(%s, defer(loop(pred(n))))))\n" last step in
  passed (loop "ok(())" "log(show(n))" ^ "loop(1000)") "";
  passed (loop "ok(())" "ok(1(/, n))" ^ "loop(1000)") "";
  passed (loop "ok(())" "log(show(n))" ^ {|async(read("in"), fn(s, loop(len(s))))|}) "";
  passed "loop => fn(n, if(=(n, 0), ok(()), async(ok(n), fn(x, loop(pred(x))))))\nloop(1000)" "";
  passed (loop "ok(5)" "ok(())" ^ {|async(loop(1000), fn(x, log(show(1(/, x)))))|}) "";
  fails (loop "ok(0)" "ok(())" ^ {|async(loop(1000), fn(x, log(show(1(/, x)))))|}) "division by zero";
  fails (loop "log(show(1(/, 0)))" "log(show(n))" ^ "loop(1000)") "division by zero";
  fails (loop "ok(())" "log(show(1(/, n(-, 5))))" ^ "loop(1000)") "division by zero";
  (* The 0 gets to the first argument after three rounds. *)
  fails
    ("loop => fn((n, a, b, c), if(=(n, 0), ok(()), effect(ok(1(/, a)), defer(loop(pred(n), b, c, if(=(n, 500), 0, 1))))))\n"
     ^ "loop(1000, 1, 1, 1)")
    "division by zero";
  (* An error right where the checker stops following each step. *)
  List.iter
    (fun n ->
      fails (Printf.sprintf "f => fn(n, if(=(n, %d), 1(/, 0), cat([n], defer(f(succ(n))))))\nlen(f(0))" n)
        "division by zero")
    [ 1999; 2000; 2001; 2002; 2003 ];
  for n = 97 to 103 do
    fails (loop "1(/, 0)" "ok(n)" ^ Printf.sprintf "loop(%d)" n) "division by zero"
  done;
  fails (loop {|err("end")|} "ok(n)" ^ "loop(1000)") "end";
  fails (loop "5" "ok(n)" ^ "loop(1000)") "expected ok, err or deferred, got Number 5"

(* Lists made in several steps, some longer than what is followed, with an error
   for one of the elements now and then. *)
let random_loops n =
  Random.init 41;
  let pick l = List.nth l (Random.int (List.length l)) in
  let p = Printf.sprintf in
  let rec list depth =
    let n = pick [ 5; 100; 2100; 3000 ] and k = pick [ 0; 3; 50; 2050; 2900 ] in
    if depth = 0 then pick [ p "range(1, %d)" n; p "take(%d, iterate(succ, 1))" n; p "reverse(range(0, %d))" n ]
    else
      let l = list (depth - 1) in
      let test () =
        pick [ p "fn(x, x(<, %d))" k; p "fn(x, x(>, %d))" k; "fn(x, =(mod(x, 2), 0))"; p "fn(x, not(=(x, %d)))" k ]
      in
      match Random.int 9 with
      | 0 | 1 | 2 ->
        let f =
          pick
            [ "succ"; p "fn(x, 1(/, x(-, %d)))" k; p {|fn(x, if(=(x, %d), "a", x))|} k; "fn(x, 1(/, x))"; "fn(x, [x])" ]
        in
        p "lmap(%s, %s)" f l
      | 3 -> p "filter(%s, %s)" (test ()) l
      | 4 -> p "take_while(%s, %s)" (test ()) l
      | 5 -> p "take(%d, %s)" n l
      | 6 -> p "cat(%s, %s)" l (pick [ "[1]"; "[true]"; "range(1, 10)" ])
      | 7 -> p "lmap(fst, zip(%s, %s))" l (list 0)
      | _ -> p "reverse(%s)" l
  in
  for _ = 1 to n do
    let use =
      pick
        [ "fold(+, 0, "; "fold(max, 0, "; "len("; "head("; "List(Number)("; "foldr(+, 0, "; "=([1], ";
          "all(fn(x, x(<, 9)), "; "fold(fn((a, b), 1(/, b)), 0, " ]
    in
    let src = library ^ use ^ list (Random.int 4) ^ ")" in
    let v, r, _ = both src in
    agree src v r;
    foreseen src v r;
    check ("followed to the end: " ^ src)
      (not (contains (shown v) "too long to follow"))
      (fun () -> shown v)
  done

(* examples/lib/group.axm, which is opened before each program. The program in
   examples/group.axm shows what holds; these are mostly the ways to fail. *)
let subgroups () =
  let library = Filename.concat (Sys.getcwd ()) "../examples/lib/group" in
  let defs =
    taking library ^ "\n"
    ^ {|Z6      => {0, 1, 2, 3, 4, 5}
plus6   => fn((x, y), mod(x(+, y), 6))
at      => fn((p, i), let(((a, b, c), p), get(map((0, a), (1, b), (2, c)), i)))
after   => fn((p, q), let(((a, b, c), q), (at(p, a), at(p, b), at(p, c))))
still   => (0, 1, 2)
Turns   => {(0, 1, 2), (1, 2, 0), (2, 0, 1)}
Flip    => {(0, 1, 2), (1, 0, 2)}
S3      => union(Turns, {(1, 0, 2), (0, 2, 1), (2, 1, 0)})
|}
  in
  let is src want = passed (defs ^ src) want in
  let no src want = rejected (defs ^ src) want in
  (* A subgroup has members of the group only, e, all products and inverses. *)
  is "Subgroup(Z6, plus6, 0)({0, 2, 4})" "true";
  is "Subgroup(Z6, plus6, 0)({0, 6})" "false";
  is "Subgroup(Z6, plus6, 0)({1, 3, 5})" "false";
  is "Subgroup(Integer, +, 0)(fn(n, and(Integer(n), not(n(<, 0)))))" "false";
  is "Subgroup(Number, +, 0)(Integer)" "true";
  is "Subgroup(S3, after, still)({(0, 1, 2), (1, 2, 0)})" "false";
  (* The functions work over a group only. *)
  no "Subgroup(Number, *, 1)({1})" "is not in the domain Group";
  no "coset({0, 1}, +, 0)({0})(0)" "is not in the domain Group";
  no "coset(Z6, plus6, 0)({0, 3})(7)(1)" "is not in the domain";
  (* Cosets. All of them have as many members as the subgroup. *)
  is "lmap(coset(Z6, plus6, 0)({0, 2, 4})(1), [0, 1, 2, 3, 4, 5, 6])"
    "[false, true, false, true, false, true, false]";
  is "sub(coset(Integer, +, 0)(Even)(1), Integer)" "true";
  is "same(coset(Integer, +, 0)(Even)(1), coset(Integer, +, 0)(Even)(2))" "false";
  is "same(coset(S3, after, still)(Flip)((1, 2, 0)), {(1, 2, 0), (2, 1, 0)})" "true";
  is "same(right_coset(S3, after, still)(Flip)((1, 2, 0)), {(1, 2, 0), (0, 2, 1)})" "true";
  (* Each law of an action can fail alone. *)
  is "Action(Integer, +, 0)({0, 1}, +)" "false";
  is "Action(Z6, plus6, 0)(Number, fn((g, x), 0))" "false";
  is "Action(S3, after, still)(S3, fn((g, x), after(x, g)))" "false";
  is "Action(S3, after, still)(S3, fn((g, x), after(x, inverse(S3, after, still)(g))))" "true";
  is "Action(S3, after, still)(S3, conjugate(S3, after, still))" "true";
  (* The orbits of conjugation are the classes, and a stabilizer is a subgroup. *)
  is "same(orbit(S3, after, still)(S3, conjugate(S3, after, still))((1, 2, 0)), {(1, 2, 0), (2, 0, 1)})"
    "true";
  is "orbit(Integer, +, 0)(Number, +)(1)(\"a\")" "false";
  is "Subgroup(S3, after, still)(stabilizer(S3, after, still)({0, 1, 2}, at)(0))" "true"

(* examples/lib/metric.axm. Again mostly the ways to fail, and what the checker
   leaves open. *)
let alphabets () =
  let library name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  let defs =
    Printf.sprintf "%s\nimport(\"%s\" => Groups(Action))\n" (taking (library "alphabet")) (library "group")
    ^ {|act   => fn(move, fn((n, c), move(c, n)))
abc   => rotate("abc")
Upto  => fn(n, fn(k, and(Integer(k), not(k(<, 0)), k(<, n))))
|}
  in
  let is src want = passed (defs ^ src) want in
  let no src want = rejected (defs ^ src) want in
  (* Along Unicode there is an end, and a gap for the surrogates. *)
  is "[offset('a', 2), offset('c', -2), offset('z', 1)]" "\"ca{\"";
  is "code(offset(char(0), 1114111))" "1114111";
  no "offset('a', -98)" "no character has the code -1";
  no "offset(char(1114111), 1)" "no character has the code 1114112";
  no "offset(char(55295), 1)" "no character has the code 55296";
  is "code(offset(char(55295), 2049))" "57344";
  no "offset('a', 1(/, 2))" "no character has the code";
  (* An alphabet has a letter, and none of them twice. *)
  is "lmap(Alphabet, [\"abc\", \"a\", \"\", \"aba\", \"abb\", [1, 2]])"
    "[true, true, false, false, false, false]";
  is "lmap(Alphabet, [lowercase, uppercase, digits, greek])" "[true, true, true, true]";
  is "lmap(len, [lowercase, uppercase, digits, greek])" "[26, 26, 10, 24]";
  no "rotate(\"aba\")" "is not in the domain";
  no "rotate(\"\")" "is not in the domain";
  no "Letters(\"aa\")" "is not in the domain";
  (* Around: in both directions, and any number of times. *)
  is "lmap(fn(n, abc('a', n)), [0, 1, 2, 3, 4, -1, -3, 3000001])" "\"abcabcab\"";
  is "rotate(\"a\")('a', 7)" "'a'";
  is "[rotate(greek)('ω', 1), rotate(greek)('ρ', 1), rotate(greek)('α', -1)]" "\"ασω\"";
  is "rotate(\"cab\")('c', 1)" "'a'";
  no "abc('d', 1)" "is not in the domain";
  no "rotate(greek)('ς', 1)" "is not in the domain";
  no "abc('a', 1(/, 2))" "is not in the domain";
  is "lmap(fn(c, if(Letters(lowercase)(c), rotate(lowercase)(c, 3), c)), \"hello, xyz\")"
    "\"khoor, abc\"";
  (* Letters and places *)
  is "[place(digits)('7'), place(greek)('ω')]" "[7, 23]";
  is "[letter(digits)(7), letter(greek)(23)]" "\"7ω\"";
  no "letter(digits)(10)" "is not in the domain";
  no "place(digits)('a')" "is not in the domain";
  (* What is proven about them as actions *)
  is "Action(Places(\"abc\"), turn(3), 0)(Letters(\"abc\"), act(abc))" "true";
  is "Action(Places(\"abc\"), turn(3), 0)(Letters(\"abc\"), fn((n, c), abc(c, n(+, 1))))" "false";
  is "Action(Places(\"abc\"), turn(3), 0)(Letters(\"abc\"), fn((n, c), abc(c, n(*, n))))" "false";
  is "Action(Integer, +, 0)(Upto(26), turn(26))" "true";
  is "Action(Integer, +, 0)(Upto(26), turn(25))" "false";
  is "and(sub(Places(digits), Upto(10)), sub(Upto(10), Places(digits)))" "true";
  is "sub(Places(lowercase), Upto(26))" "true";
  (* Not decided: every whole number on the letters themselves *)
  rejected (defs ^ "proof((c => Letters(\"abc\"), n => Integer), =(abc(c, n), abc(c, n(+, 3))))") "this proof has a gap"

let metrics () =
  let library = Filename.concat (Sys.getcwd ()) "../examples/lib/metric" in
  let defs = taking library ^ "\n" in
  let is src want = passed (defs ^ src) want in
  let no src want = rejected (defs ^ src) want in
  (* Each law can fail alone. *)
  is "Metric(Number, fn((x, y), \"a\"))" "false";
  is "Metric(Number, fn((x, y), 0))" "false";
  is "Metric(Number, fn((x, y), abs(x(-, y))(+, 1)))" "false";
  is "Metric({1, 2, 3}, fn((x, y), if(x(>, y), 2, if(=(x, y), 0, 1))))" "false";
  is "Metric({1, 2, 3}, fn((x, y), x(-, y)(*, x(-, y))))" "false";
  is "Metric({1, 2}, fn((x, y), x(-, y)(*, x(-, y))))" "true";
  is "Metric(Integer, number_distance)" "true";
  is "Metric({'a', 'b', 'z'}, char_distance)" "true";
  is "Metric(Char, char_distance)" "true";
  is "Metric({\"ab\", \"cb\", \"cd\", \"ax\"}, hamming)" "true";
  (* Hamming needs lists of the same length. *)
  is "[hamming(\"\", \"\"), hamming(\"ab\", \"ba\"), hamming([1, 2, 3], [1, 0, 3])]" "[0, 2, 1]";
  no "hamming(\"ab\", \"abc\")" "is not in the domain";
  is "[Word(Char, 2)(\"ab\"), Word(Char, 2)(\"abc\"), Word(Char, 2)([1, 2]), Word(Char, 2)(2)]"
    "[true, false, false, false]";
  (* The nearest: the first of several, and only for a metric. *)
  is "nearest(Number, number_distance)(5, [6, 4])" "map((\"just\", 6))";
  is "nearest(Number, number_distance)(5, [9, 4, 6])" "map((\"just\", 4))";
  is "nearest(Number, number_distance)(5, [])" "map((\"nothing\", ()))";
  is "nearest(Number, discrete)(5, [6, 5])" "map((\"just\", 5))";
  is "nearest(Char, char_distance)('d', \"ahez\")" "map((\"just\", 'e'))";
  no "nearest(Number, -)(5, [6, 4])" "is not in the domain";
  no "nearest(Integer, number_distance)(1, [1(/, 2)])" "is not in the domain";
  is "lmap(ball(Number, number_distance)(5, 1), [3, 4, 5, 6, 7])" "[false, true, true, true, false]";
  is "ball(Number, number_distance)(5, 1)(\"a\")" "false";
  no "ball(Number, number_distance)(5, -1)" "is not in the domain";
  (* In a graph. Inf is a distance too, but the way back has to be as long. *)
  let graphs =
    "V => [1, 2, 3, 4]\nS => {1, 2, 3, 4}\n\
     path => fn((u, v), =(abs(u(-, v)), 1))\n\
     pairs => fn((u, v), and(path(u, v), ≠(u(+, v), 5)))\n\
     arrow => fn((u, v), =(v, u(+, 1)))\n\
     Inf => map((\"inf\", ()))\n"
  in
  is (graphs ^ "[graph_distance(V, path)(1, 4), graph_distance(V, pairs)(1, 2), graph_distance(V, path)(3, 3)]") "[3, 1, 0]";
  is (graphs ^ "=(graph_distance(V, pairs)(1, 3), Inf)") "true";
  is (graphs ^ "Metric(S, graph_distance(V, path))") "true";
  is (graphs ^ "Metric(S, graph_distance(V, pairs))") "true";
  is (graphs ^ "Metric(S, graph_distance(V, arrow))") "false";
  is (graphs ^ "nearest(S, graph_distance(V, pairs))(1, [3, 4, 2])") "map((\"just\", 2))";
  is (graphs ^ "nearest(S, graph_distance(V, pairs))(1, [3, 4])") "map((\"just\", 3))";
  is (graphs ^ "filter(ball(S, graph_distance(V, path))(1, 2), V)") "[1, 2, 3]";
  is (graphs ^ "filter(ball(S, graph_distance(V, pairs))(1, 100), V)") "[1, 2]";
  is (graphs ^ "filter(ball(S, graph_distance(V, pairs))(1, Inf), V)") "[1, 2, 3, 4]";
  (* For all texts of one length, and for every length at once *)
  is "nearest(Word(Char, 3), hamming)(\"cat\", [\"dog\", \"cot\"])" "map((\"just\", \"cot\"))";
  is "Metric(Word(Char, 5), hamming)" "true";
  let every_length metric = "proof(n => fn(n, and(Integer(n), not(n < 0))), Metric(Word(" ^ metric ^ "))" in
  is (every_length "Char, n), hamming") "Theorem";
  is (every_length "Number, n), hamming") "Theorem";
  no (every_length "Number, n), fn((x, y), hamming(x, y) + 1)") "the law does not hold for Number 0";
  is "proof(_ => {0}, Metric(Word(Char, 1), hamming))" "Theorem";
  is "proof(_ => {0, 1, 2, 3}, Metric(Word(Char, 1), hamming))" "Theorem";
  is "proof(_ => {0}, Metric(Word({'a', 'b'}, 2), hamming))" "Theorem"

(* Laws about sums of squares, and about inverses. *)
let squares () =
  let p = Printf.sprintf in
  let law = proof in
  let holds t body = passed (law t body) "Theorem" in
  let open_ t body = rejected (law t body) "this proof has a gap" in
  let wrong t body v = rejected (law t body) ("the law does not hold for " ^ v) in
  let two = "×(Number, Number)" in
  holds "Number" "fn(x, x(*, x)(+, 1)(>, 0))";
  holds "Number" "fn(x, +(x(*, x), x, 1)(>, 0))";
  holds "Number" "fn(x, not(x(-, 1)(*, x(-, 1))(<, 0)))";
  holds "Number" "fn(x, neg(x(*, x))(<, 1))";
  holds "Number" "fn(x, or(=(x, 3), ≠(+(x(*, x), *(-6, x), 9), 0)))";
  holds two "fn((a, b), or(and(=(a, 0), =(b, 0)), ≠(a(*, a)(+, b(*, b)), 0)))";
  holds two "fn((a, b), or(and(=(a, 0), =(b, 0)), ≠(+(a(*, a), a(*, b), b(*, b)), 0)))";
  holds two "fn((a, b), not(*(2, a, b)(>, a(*, a)(+, b(*, b)))))";
  holds two "fn((a, b), or(=(a, b), *(2, a, b)(<, a(*, a)(+, b(*, b)))))";
  wrong "Number" "fn(x, x(-, 1(/, 3))(*, x(-, 1(/, 3)))(>, 0))" "Number 1/3";
  holds "Integer" "fn(x, x(-, 1(/, 3))(*, x(-, 1(/, 3)))(>, 0))";
  wrong "Number" "fn(x, not(x(*, x)(+, x)(<, 0)))" "Number -1/2";
  wrong two "fn((a, b), or(and(=(a, 0), =(b, 0)), ≠(a(*, a)(-, b(*, b)), 0)))" "tuple";
  open_ "Number" "fn(x, ≠(x(*, x), 2))";
  open_ "Number" "fn(x, *(x, x, x, x)(+, 1)(>, 0))";
  (* Inverses *)
  let nonzero = "diff(Number, {0})" and positive = "fn(x, and(Number(x), x(>, 0)))" in
  holds "Number" "fn(x, 1(/, x(*, x)(+, 1))(>, 0))";
  holds "Number" "fn(x, not(1(/, x(*, x)(+, 1))(>, 1)))";
  holds nonzero "fn(x, or(not(1(/, x)(<, 2)), 1(/, x)(<, 3)))";
  holds nonzero "fn(x, or(x(<, 0), 1(/, x)(>, 0)))";
  open_ nonzero "fn(x, not(x(*, x)(+, 1(/, x(*, x)))(<, 0)))";
  holds positive "fn(x, not(x(+, 1(/, x))(<, 2)))";
  wrong nonzero "fn(x, not(x(+, 1(/, x))(<, 2)))" "Number -1";
  wrong nonzero "fn(x, ≠(x(+, 1(/, x)), 2))" "Number 1";
  (* Random polynomials of degree 2. For p = ax² + bxy + cy² + dx + ey + f, the
     minors of its matrix say whether it is never negative, and never 0. *)
  Random.init 29;
  let pick a = a.(Random.int (Array.length a)) in
  let yes = ref 0 and no = ref 0 in
  for _ = 1 to 1_000 do
    let small () = Random.int 5 - 2 in
    let coefficients =
      if Random.bool () then Array.init 6 (fun _ -> small ())
      else
        (* m (rx + sy + t)² + n (uy + v)² + k *)
        let r = small () and s = small () and t = small () and u = small () and v = small () in
        let m = 1 + Random.int 2 and n = Random.int 3 and k = Random.int 3 - 1 in
        [| m * r * r; 2 * m * r * s; (m * s * s) + (n * u * u); 2 * m * r * t;
           (2 * m * s * t) + (2 * n * u * v); (m * t * t) + (n * v * v) + k |]
    in
    let a, b, c, d, e, f = Array.(get coefficients 0, get coefficients 1, get coefficients 2, get coefficients 3, get coefficients 4, get coefficients 5) in
    (* Twice the matrix is ((2a, b, d), (b, 2c, e), (d, e, 2f)). *)
    let xy = (4 * a * c) - (b * b) and xf = (4 * a * f) - (d * d) and yf = (4 * c * f) - (e * e) in
    let det = (2 * a * yf) - (b * ((2 * b * f) - (e * d))) + (d * ((b * e) - (2 * c * d))) in
    let never_negative = List.for_all (fun n -> n >= 0) [ a; c; f; xy; xf; yf; det ] in
    let never_zero =
      if xy > 0 then det > 0 else if a > 0 || c > 0 then xf > 0 || yf > 0 else f > 0
    in
    let poly = p "+(*(%d, x, x), *(%d, x, y), *(%d, y, y), *(%d, x), *(%d, y), %d)" a b c d e f in
    let body, true_ =
      pick [| (p "not(%s(<, 0))" poly, never_negative); (p "%s(>, 0)" poly, never_negative && never_zero) |]
    in
    let src = law two (p "fn((x, y), %s)" body) in
    let v, r, _ = both src in
    agree src v r;
    check ("degree 2: " ^ src) ((v = Check.Passed) = true_) (fun () -> shown v);
    if true_ then incr yes else incr no
  done;
  check "random squares of both kinds" (!yes > 200 && !no > 200) (fun () -> p "%d true, %d false" !yes !no);
  (* Random laws with quotients: what is proven holds for every pair tried. *)
  let numbers = List.map (fun (n, d) -> Q.of_ints n d) [ (-3, 1); (-1, 1); (-1, 2); (1, 3); (1, 1); (2, 1); (5, 2) ] in
  let rec term d =
    if d = 0 then
      pick [| ("x", fst); ("y", snd); ("1", fun _ -> Q.one); ("2", fun _ -> Q.of_int 2);
              ("1(/, x)", fun (x, _) -> Q.inv x); ("1(/, y)", fun (_, y) -> Q.inv y);
              ("1(/, x(*, x)(+, 1))", fun (x, _) -> Q.inv (Q.add (Q.mul x x) Q.one)) |]
    else
      let a, f = term (Random.int d) and b, g = term (d - 1) in
      let name, op = pick [| ("+", Q.add); ("-", Q.sub); ("*", Q.mul); ("*", Q.mul) |] in
      (p "%s(%s, %s)" name a b, fun v -> op (f v) (g v))
  in
  let rec test d =
    if d = 0 then
      let a, f = term (Random.int 3) and b, g = term 1 in
      pick [| (p "%s(<, %s)" a b, fun v -> Q.lt (f v) (g v)); (p "not(%s(<, %s))" a b, fun v -> Q.geq (f v) (g v));
              (p "≠(%s, %s)" a b, fun v -> not (Q.equal (f v) (g v))) |]
    else
      let a, f = test 0 and b, g = test (d - 1) in
      (p "or(%s, %s)" a b, fun v -> f v || g v)
  in
  let proven = ref 0 and refuted = ref 0 in
  for _ = 1 to 1_000 do
    let body, holds = test (Random.int 3) in
    let src = law "×(diff(Number, {0}), diff(Number, {0}))" (p "fn((x, y), %s)" body) in
    let v, r, _ = both src in
    agree src v r;
    match v with
    | Passed ->
      incr proven;
      let all = List.for_all (fun x -> List.for_all (fun y -> holds (x, y)) numbers) numbers in
      check ("proven: " ^ src) all (fun () -> "it is false for one of the pairs")
    | Rejected i when not (is_gap i) -> incr refuted
    | Rejected _ | Warned _ -> ()
  done;
  check "random laws with quotients" (!proven > 50 && !refuted > 200) (fun () ->
      p "%d proven, %d refuted" !proven !refuted)

(* Every law of examples/lib/hypercomplex.axm. Each is a program of its own,
   because one program with all of them is too long to follow. *)
let hypercomplex () =
  let lib = Filename.concat (Sys.getcwd ()) "../examples/lib/hypercomplex" in
  let import = taking lib ^ "\n" in
  let p = Printf.sprintf in
  let proven law = List.iter (fun a -> passed (import ^ p "claim(%s(%s))" law a) "") in
  let associative = [ "dual"; "complex"; "split_complex"; "quaternion" ] in
  List.iter (fun a -> proven "Ring" [ p "ring(%s)" a ]; proven "VectorSpace" [ p "space(%s)" a ]) associative;
  proven "commutative" [ "dual"; "complex"; "split_complex" ];
  proven "alternative" [ "quaternion"; "octonion" ];
  proven "composition" (associative @ [ "octonion" ]);
  proven "conjugates" (associative @ [ "octonion"; "sedenion" ]);
  passed (import ^ "[commutative(quaternion), commutative(octonion)]") "[false, false]";
  (* Sums of squares are not 0. *)
  proven "Field" [ "ring(complex)"; "ring(double(-2)(real))"; "ring(double(-1(/, 3))(real))" ];
  rejected (import ^ "claim(Field(ring(double(4)(real))))") "there is no inverse of the multiplication for";
  rejected (import ^ "claim(Field(ring(quaternion)))") "the multiplication is not commutative for";
  List.iter
    (fun a -> passed (import ^ p "proof(x => diff(members(%s), {(embed(%s)(0))}), ≠(norm_of(%s)(x), 0))" a a a) "Theorem")
    [ "complex"; "quaternion"; "octonion" ];
  passed (import ^ "[Field(ring(dual)), Field(ring(split_complex))]") "[false, false]";
  (* The named operations are folds, and the octonions have none. *)
  let units = "i => ((0, 1), (0, 0))\nj => ((0, 0), (1, 0))\nk => ((0, 0), (0, 1))\n" in
  passed (import ^ units ^ "[quaternion_mul(i, j, k), quaternion_mul()]") "[((-1, 0), (0, 0)), ((1, 0), (0, 0))]";
  passed (import ^ "complex_mul((0, 1), (0, 1), (0, 1))") "(0, -1)";
  rejected (import ^ units ^ "o => (i, j)\ntimes(octonion)(o, o, o)") "takes 2 argument(s), got 3";
  (* A number without an inverse. *)
  passed (import ^ "=([reciprocal(dual)((0, 1)), reciprocal(split_complex)((1, 1)), reciprocal(complex)((0, 0))], [nothing, nothing, nothing])")
    "true";
  passed (import ^ "reciprocal(quaternion)(((1, 1), (1, 1)))")
    "map((\"just\", ((1/4, -1/4), (-1/4, -1/4))))"

(* examples/lib/derivative.axm *)
let derivatives () =
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  let import = taking (lib "derivative") ^ "\n" in
  let defs =
    import
    ^ "cube => fn((S, add, zero, mul, one), fn(x, mul(x, mul(x, x))))\n\
       rec => fn((S, add, zero, mul, one, inv), inv)\n"
  in
  let holds src = passed (defs ^ src) "Theorem" and wrong src = rejected (defs ^ src) "the law does not hold for" in
  passed (defs ^ "[Ring(dual(numbers)), Ring(dual(dual(numbers)))]") "[true, true]";
  passed (defs ^ "Field(dual(numbers))") "false";
  holds "proof(R => Ring, Ring(dual(R)))";
  wrong "proof(R => Field, Field(dual(R)))";
  holds "proof(x => Number, =(derivative(cube)(numbers)(x), 3(*, x)(*, x)))";
  wrong "proof(x => Number, =(derivative(cube)(numbers)(x), 2(*, x)(*, x)))";
  holds "proof(x => Number, =(derivative(derivative(cube))(numbers)(x), 6(*, x)))";
  let in_ring rhs =
    "proof((S, add, zero, mul, one) => Ring, sub(S, fn(x, =(derivative(cube)(S, add, zero, mul, one)(x), "
    ^ rhs ^ "))))"
  in
  holds (in_ring "add(mul(x, x), add(mul(x, x), mul(x, x)))");
  wrong (in_ring "add(mul(x, x), mul(x, x))");
  (* (1/x)' x² = c, in every field: c is -1, and not 1 *)
  let in_field sum =
    "proof((S, add, zero, mul, one) => Field, sub(diff(S, {(zero)}), fn(x, =(add(mul(\
     rational_derivative(rec)(with_inverse(S, add, zero, mul, one))(x), mul(x, x)), one), "
    ^ sum ^ "))))"
  in
  holds (in_field "zero");
  wrong (in_field "one");
  rejected (defs ^ "rational_derivative(rec)(numbers_with_inverse)(0)") "Number 0 is not in the domain";
  rejected (defs ^ "whole(numbers)(1(/, 2))") "Number 1/2 is not in the domain";
  rejected (defs ^ "newton(cube)(0)") "division by zero";
  (* The same ring as the dual numbers of hypercomplex.axm. *)
  holds
    (Printf.sprintf "import(\"%s\" => H)\n" (lib "hypercomplex")
    ^ "(T, p, z, m, e) => dual(numbers)\n\
       proof((x => T, y => T), and(=(H(\"plus\")(H(\"dual\"))(x, y), p(x, y)), =(H(\"times\")(H(\"dual\"))(x, y), m(x, y))))")

(* examples/lib/geometry.axm *)
let geometry () =
  let library = Filename.concat (Sys.getcwd ()) "../examples/lib/geometry" in
  let defs = taking library ^ "\n" in
  let is src want = passed (defs ^ src) want in
  let no src want = rejected (defs ^ src) want in
  let law t body = defs ^ proof t body in
  let holds t body = passed (law t body) "Theorem" in
  let wrong t body = rejected (law t body) "the law does not hold for" in
  let two = "×(Point, Point)" and three = "×(Point, Point, Point)" in
  (* A line is written in one way only, whatever it was made from. *)
  is "[line((0, 0), (2, 2)), line((3, 3), (1, 1)), equation(-2, 2, 0)]" "[(1, -1, 0), (1, -1, 0), (1, -1, 0)]";
  is "[line((0, 2), (5, 2)), line((2, 0), (2, 5))]" "[(0, 1, 2), (1, 0, 2)]";
  is "[Line(1, 5, 2), Line(0, 1, 2), Line(2, 2, 2), Line(0, 0, 1), Line(0, 2, 1), Line(3)]"
    "[true, true, false, false, false, false]";
  no "equation(0, 0, 1)" "is not in the domain";
  no "line((1, 2), (1, 2))" "is not in the domain";
  no "bisector((1, 2), (1, 2))" "is not in the domain";
  is "[on_line((1, 1, 4))((1, 3)), on_line((1, 1, 4))((1, 2)), on_line((1, 1, 4))(\"a\")]" "[true, false, false]";
  (* Lines that meet, parallel lines, and one line twice. *)
  is "meet((1, 1, 4), (1, -1, 0))" "map((\"just\", (2, 2)))";
  is "[meet((1, 1, 4), (1, 1, 5)) = nothing, meet((0, 1, 4), (0, 1, 4)) = nothing]" "[true, true]";
  is "[parallel((1, 1, 4), (1, 1, 5)), parallel((1, 1, 4), (1, -1, 4)), perpendicular((1, 1, 4), (1, -1, 4))]"
    "[true, false, true]";
  is "[parallel_through((1, 1, 4), (0, 0)), perpendicular_through((1, 1, 4), (0, 0))]" "[(1, 1, 0), (1, -1, 0)]";
  is "[foot((1, 1, 4), (0, 0)), mirror((1, 1, 4))((0, 0))]" "[(2, 2), (4, 4)]";
  (* Circles. *)
  is "[circle((1, 1), (4, 5)), circle_on((0, 0), (6, 8))]" "[((1, 1), 25), ((3, 4), 25)]";
  is "[Circle((0, 0), 2), Circle((0, 0), 0), Circle((0, 0), -1), Circle(1)]" "[true, false, false, false]";
  is "lmap(in_circle((0, 0), 25), [(3, 3), (3, 4), (4, 4)])" "[true, false, false]";
  is "tangent((0, 0), 25)((3, 4))" "(1, 4/3, 25/3)";
  no "tangent((0, 0), 25)((3, 3))" "is not in the domain";
  no "circle((0, 0), (0, 0))" "is not in the domain";
  is "[common_points(((0, 0), 25), (1, 0, 4)), common_points(((0, 0), 25), (1, 0, 5)), common_points(((0, 0), 25), (1, 0, 6))]"
    "[2, 1, 0]";
  (* Triangles. *)
  is "[area((0, 0), (4, 0), (1, 3)), area((0, 0), (1, 3), (4, 0)), area((0, 0), (1, 1), (2, 2))]" "[6, -6, 0]";
  no "circumcentre((0, 0), (1, 1), (2, 2))" "is not in the domain";
  no "circle_through((0, 0), (1, 1), (2, 2))" "is not in the domain";
  is "[orthocentre((0, 0), (4, 0), (0, 3)), circumcentre((0, 0), (4, 0), (0, 3))]" "[(0, 0), (2, 3/2)]";
  is "congruent(((0, 0), (4, 0), (0, 3)), ((1, 1), (1, 5), (4, 1)))" "true";
  is "congruent(((0, 0), (4, 0), (0, 3)), ((1, 1), (4, 1), (1, 5)))" "false";
  (* Turns. *)
  is "[turn((1, 1))((1, 0)), turn((2, 2))((1, 0)), turn((0, 1))((1, 2)), turn((1, 0))((1, 2))]"
    "[(0, 1), (0, 1), (-1, -2), (1, 2)]";
  no "turn((0, 0))" "is not in the domain";
  (* Theorems, and what is close to them but wrong. *)
  holds two "fn((u, v), (dot(u, v) = 0) = (norm(plus(u, v)) = (norm(u) + norm(v))))";
  wrong two "fn((u, v), norm(plus(u, v)) = (norm(u) + norm(v)))";
  let thales centre =
    "fn((p, q, x), or(p = q, on_circle(circle(" ^ centre ^ ", p))(x) = (dot(minus(p, x), minus(q, x)) = 0)))"
  in
  holds three (thales "midpoint(p, q)");
  wrong three (thales "q");
  let triangles body = "fn((p, q, r), or(collinear(p, q, r), " ^ body ^ "))" in
  holds three (triangles "centroid(p, q, r) = along(circumcentre(p, q, r), orthocentre(p, q, r), 1/3)");
  wrong three (triangles "centroid(p, q, r) = midpoint(circumcentre(p, q, r), orthocentre(p, q, r))");
  wrong three (triangles "centroid(p, q, r) = circumcentre(p, q, r)");
  holds two "fn((p, q), or(p = q, mirror(bisector(p, q))(p) = q))";
  wrong two "fn((p, q), or(p = q, mirror(line(p, q))(p) = q))";
  (* A tangent has one point in common with its circle. *)
  holds two "fn((m, p), or(m = p, common_points(circle(m, p), perpendicular_through(line(m, p), p)) = 1))";
  (* A turn keeps the area, and a mirror changes its sign. *)
  let areas move sign =
    Printf.sprintf "fn((w, p, q, r), area(%s(p), %s(q), %s(r)) = %s(area(p, q, r)))" move move move sign
  in
  holds "×(Direction, Point, Point, Point)" (areas "turn(w)" "id");
  holds "×(Line, Point, Point, Point)" (areas "mirror(w)" "neg");
  wrong three "fn((p, q, r), let(m => mirror((0, 1, 0)), area(m(p), m(q), m(r)) = area(p, q, r)))"

(* Laws about every function of a type that is not finite *)
let every_function () =
  let holds given claim = passed (Printf.sprintf "proof((%s), %s)" given claim) "Theorem" in
  let wrong ?(why = "the law does not hold for") given claim = rejected (Printf.sprintf "proof((%s), %s)" given claim) why in
  let gap = wrong ~why:"this proof has a gap" in
  let f = "f => functions(Number, Number)" and g = "g => functions(Number, Number)" and xs = "xs => List(Number)" in
  let all = String.concat ", " in
  holds (all [ f; "x => Number" ]) "f(x) = f(x)";
  holds (all [ f; g; "x => Number" ]) "(f(x) + g(x)) = (g(x) + f(x))";
  holds (all [ f; "x => Number"; "y => Number"; "x = y" ]) "f(x) = f(y)";
  holds (all [ f; "x => Number" ]) "f(x + x) = f(2 * x)";
  holds (all [ f; "x => Number"; "f(x) > 1" ]) "f(x) > 0";
  (* What the result is, also if it is a pair, a list or another function *)
  holds "f => functions(Number, Integer), x => Number" "Integer(f(x))";
  holds "f => functions(Number, {1, 2}), x => Number" "f(x) > 0";
  holds "f => functions(Number, ×(Number, Number)), x => Number" "f(x) = (fst(f(x)), snd(f(x)))";
  holds "f => functions(Number, List(Number)), x => Number" "len(f(x) ++ f(x)) = (2 * len(f(x)))";
  holds "f => functions(Number, functions(Number, Number)), x => Number" "f(x)(x) = f(x)(x + 0)";
  holds "f => functions(×(Number, Number), Number), x => Number, y => Number" "f(x, y) = f(x, y + 0)";
  (* Lists, where induction goes on with the same function *)
  holds (all [ f; xs ]) "len(lmap(f, xs)) = len(xs)";
  holds (all [ f; xs; "ys => List(Number)" ]) "lmap(f, xs ++ ys) = (lmap(f, xs) ++ lmap(f, ys))";
  holds (all [ f; g; xs ]) "lmap(f, lmap(g, xs)) = lmap(fn(x, f(g(x))), xs)";
  holds (all [ "p => functions(Number, {true, false})"; xs ]) "not(len(xs) < len(filter(p, xs)))";
  passed
    "let(map2 => fn((f, xs), if(xs = [], [], [f(head(xs))] ++ map2(f, tail(xs)))), \
     proof((f => functions(Number, Number), xs => List(Number)), map2(f, xs) = lmap(f, xs)))"
    "Theorem";
  (* Two functions, or two values, that may be different *)
  wrong (all [ f; g; "x => Number" ]) "f(x) = g(x)";
  wrong (all [ f; g; "x => Number" ]) "f(g(x)) = g(f(x))";
  wrong (all [ f; "x => Number"; "y => Number"; "x < y" ]) "f(x) < f(y)";
  gap (all [ f; "x => Number" ]) "f(x) = f(x + 1)";
  gap (all [ f; "x => Number"; "y => Number" ]) "f(x) = f(y)";
  gap "f => functions(×(Number, Number), Number), x => Number, y => Number" "f(x, y) = f(y, x)";
  wrong (all [ f; g; xs ]) "lmap(f, lmap(g, xs)) = lmap(g, lmap(f, xs))";
  (* Nothing is known where the function need not have a value. *)
  gap "f => functions(Integer, Number), x => Number" "f(x) = f(x)";
  gap "f => functions(diff(Number, {0}), Number), x => Number" "f(x) = f(x)";
  holds "f => functions(diff(Number, {0}), Number), x => Number, x ≠ 0" "f(x) = f(x)"

(* Laws in which another law is about all values, sub(T, p), as a condition or as
   what is proven. *)
let every_value () =
  let defs =
    "Accuracy => fn(e, and(Number(e), e > 0)), Approx => functions(Accuracy, Number), \
     near => fn(e, fn((a, x), and(not(e < (a - x)), not(e < (x - a))))), \
     same => fn((x, y), sub(×(Accuracy, Accuracy), fn((d, e), near(d + e)(x(d), y(e))))), \
     Regular => fn(x, and(Approx(x), same(x, x))), rational => fn(q, fn(e, q)), \
     add => fn((x, y), fn(e, x(e / 2) + y(e / 2))), \
     Positive => fn(f, sub(Accuracy, fn(e, f(e) > 0))), "
  in
  let law given claim = Printf.sprintf "let(%sproof((%s), %s))" defs given claim in
  let holds given claim = passed (law given claim) "Theorem" in
  let wrong given claim = rejected (law given claim) "the law does not hold for" in
  let gap given claim = rejected (law given claim) "this proof has a gap" in
  let x = "x => Approx" and xy = "x => Approx, y => Approx" and regular = "x => Regular, y => Regular" in
  (* The condition is used for one value *)
  holds (x ^ ", Positive(x)") "x(1) > 0";
  holds (x ^ ", d => Accuracy, Positive(x)") "Positive(fn(e, x(e / 2) + x(e + d)))";
  holds (xy ^ ", d => Accuracy, same(x, y)") "near(2 * d)(x(d), y(d))";
  gap (xy ^ ", d => Accuracy, same(x, y)") "near(d)(x(d), y(d))";
  gap (xy ^ ", d => Accuracy, same(x, y)") "x(d) = y(d)";
  wrong (x ^ ", Positive(x)") "x(1) > 1";
  wrong x "Positive(x)";
  (* and for a value that shows that two others are apart *)
  holds (xy ^ ", same(x, y)") "same(y, x)";
  holds (xy ^ ", z => Approx, same(x, y), same(y, z)") "same(x, z)";
  holds "q => Number, r => Number, same(rational(q), rational(r))" "not(q < r)";
  wrong (xy ^ ", z => Approx, same(x, y)") "same(x, z)";
  gap xy "same(x, x)";
  wrong xy "same(x, y)";
  wrong xy "or(same(x, y), same(y, x))";
  wrong x "not(same(x, x))";
  gap x "or(Positive(x), sub(Accuracy, fn(e, not(x(e) > 0))))";
  (* A type without values: every law holds for all of them. *)
  holds x "sub(fn(e, and(Accuracy(e), e < 0)), fn(e, x(1) > 0))";
  wrong (x ^ ", sub(fn(e, and(Accuracy(e), e < 0)), fn(e, x(1) > 0))") "x(1) > 0";
  (* A quotient of functions, and functions of its classes *)
  holds regular "Regular(add(x, y))";
  gap regular "same(add(x, y), x)";
  let real claim = law "x => Real, y => Real, z => Real" claim |> fun law -> Printf.sprintf "let(%sReal => Regular / same, real => class(Real), plus => lift(×(Real, Real), fn((x, y), real(add(x, y)))), %s)" defs law in
  passed (real "plus(plus(x, y), z) = plus(x, plus(y, z))") "Theorem";
  rejected (real "plus(x, y) = plus(x, z)") "this proof has a gap";
  rejected (Printf.sprintf "let(%sReal => Regular / same, lift(Real, fn(x, x(1))))" defs) "gives the same result for equal classes";
  rejected (Printf.sprintf "let(%sApprox / same)" defs) "reflexivity";
  (* A theorem for all values, as a step *)
  let near_enough = "close => proof((x => Regular, d => Accuracy, e => Accuracy), near(d + e)(x(d), x(e / 2) + 0), (0 < (e / 2))), " in
  let by claim = Printf.sprintf "let(%s%sproof((x => Regular), %s, (sub(×(Accuracy, Accuracy), fn((d, e), close(x, d, e))))))" defs near_enough claim in
  passed (by "same(x, fn(e, x(e / 2)))") "Theorem";
  rejected (by "same(x, fn(e, x(e / 2) + 1))") "";
  (* A theorem about a function, for one that is made from others. Its condition
     has to be shown too. *)
  let made h steps =
    Printf.sprintf
      "let(%spos => proof((g => Approx, sub(Accuracy, fn(e, 0 < g(e)))), 0 < (g(1) * g(2)), (0 < g(1), 0 < g(2))), \
       h => fn(x, fn(e, %s)), proof((x => Approx), 0 < (h(x)(1) * h(x)(2)), (%spos(h(x)))))"
      defs h steps
  in
  let shown = "sub(Accuracy, fn(e, 0 < h(x)(e))), " in
  passed (made "(x(e) * x(e)) + 1" shown) "Theorem";
  rejected (made "x(e) * x(e)" "") "";
  rejected (made "x(e) * x(e)" shown) "";
  (* A condition of a theorem can be shown by the condition of the law, or by the
     claim of another theorem that is a step. *)
  let chain given claim steps =
    Printf.sprintf
      "let(%sTwice => fn(f, sub(Accuracy, fn(e, (2 * f(e)) > 0))), Sum => fn(f, sub(Accuracy, fn(e, (f(e) + f(e)) > 0))), \
       up => fn(f, fn(e, f(e) + 1)), \
       twice => proof((f => Approx, Positive(f)), Twice(f)), \
       sum => proof((f => Approx, Twice(f)), Sum(f)), \
       proof((x => Approx, y => Approx%s), %s, (%s)))"
      defs given claim steps
  in
  passed (chain ", Positive(up(x))" "Twice(up(x))" "Approx(up(x)), twice(up(x))") "Theorem";
  passed (chain ", Positive(up(x))" "Sum(up(x))" "Approx(up(x)), twice(up(x)), sum(up(x))") "Theorem";
  (* It has to be about the same value, and steps do not show each other. *)
  rejected (chain ", Positive(x)" "Sum(y)" "twice(x), sum(y)") "the law does not hold for";
  rejected (chain ", Positive(up(y))" "Sum(up(x))" "Approx(up(x)), Approx(up(y)), twice(up(y)), sum(up(x))") "";
  rejected (chain "" "Twice(x)" "sum(x), twice(x)") "the law does not hold for";
  (* The claim can be a part of what a theorem says, or what a function gives, and
     it can be shown by several steps. It does not matter how long a recursive
     function runs. *)
  let words claim steps =
    Printf.sprintf
      "let(%sNat => fn(n, and(Integer(n), not(n < 0))), Small => fn(r, and(r > 0, r < 9)), \
       go => fn((x, n), if(n = 0, x, go((x + 1) / 2, n - 1))), \
       ran => proof((n => Nat, x => Accuracy, x < 9), and(go(x, n) > 0, go(x, n) < 9)), \
       whole => proof((a => Accuracy), Nat(div(a, 1))), \
       run => fn(x, go(1, div(x, 1))), later => fn(x, fn(e, run(x + e))), \
       ran_on => proof((x => Accuracy), and(run(x) > 0, run(x) < 9), (whole(x), ran(div(x, 1), 1))), \
       proof((x => Accuracy, y => Accuracy), %s, (%s)))"
      defs claim steps
  in
  passed (words "run(x) > 0" "whole(x), ran(div(x, 1), 1)") "Theorem";
  passed (words "Small(run(x))" "ran_on(x)") "Theorem";
  passed (words "and(run(y) < 9, run(x) > 0)" "ran_on(x), ran_on(y)") "Theorem";
  passed (words "Positive(later(x))" "sub(Accuracy, fn(e, ran_on(x + e)))") "Theorem";
  passed (words "Approx(later(x))" "sub(Accuracy, fn(e, Number(run(x + e))))") "Theorem";
  rejected (words "run(x) > 1" "ran_on(x)") "";
  rejected (words "run(y) < 1" "ran_on(x)") "";
  rejected (words "sub(Accuracy, fn(e, later(x)(e) < 8))" "sub(Accuracy, fn(e, ran_on(x + e)))") "";
  (* A law about classes, from what is proven about their members *)
  let turns claim =
    Printf.sprintf
      "let(Mod => Integer / fn((a, b), mod(a - b, 5) = 0), in => class(Mod), Marks => functions(Mod, {true, false}), \
       member => proof((S => Marks, n => Integer, S(in(n))), or(S(in(n)), n = 0)), \
       proof((S => Marks, x => Mod, S(x)), %s, member))" claim
  in
  passed (turns "or(S(x), x = in(0))") "Theorem";
  rejected (turns "S(in(0))") "";
  (* claim(f(x) = false, ...) does not say f(x). *)
  let denied claim =
    Printf.sprintf
      "let(high => fn(x, x > 100), some => fn(x, x > 99), thm => proof((x => Number, high(x)), some(x)), \
       proof((x => Number, not(high(x))), claim(%s, thm(x), some(x))))" claim
  in
  rejected (denied "=(high(x), false)") "";
  rejected (denied "high(x)") "";
  (* What is proven about the members, for a law about their classes. A step in
     a function that is lifted says that its result is a member. *)
  let squares =
    "Pair => ×(Number, Number), like => fn((p, q), and(fst(p) = fst(q), 0 = 0)), P => Pair / like, \
     fine => proof((p => Pair), Pair((fst(p), 0))), "
  in
  passed (Printf.sprintf "let(%sf => lift(P, fn(p, claim(fine(p), class(P)((fst(p), 0))))), proof((x => P), f(f(x)) = f(x)))" squares) "Theorem";
  rejected (Printf.sprintf "let(%slift(P, fn(p, claim(fine(p), snd(p)))))" squares) "`lift`"

(* examples/lib/real.axm, and what its theorems need from the prover. The library
   is proven again for each program that takes it, so these are few. *)
let reals () =
  let lib = Filename.concat (Sys.getcwd ()) "../examples/lib/real" in
  let defs = taking lib ^ "\ntiny => 1 / 1000000000000\nroot2 => sqrt(rational(2))\n" in
  let inverse x = Printf.sprintf "match(map(\"just\" => fn(y, y(1 / 1000)), \"nothing\" => fn((), \"too near 0\")), inverse(1 / 10)(%s))" x in
  let values =
    [ (* The square shows that a root is as near as it was asked to be. *)
      ("let(r => root2(1 / 1000), h => 1 / 1000, and(((r - h) * (r - h)) < 2, 2 < ((r + h) * (r + h))))", "true");
      ("[root(2, 1), root(0, 1)]", "[3/4, 0]");
      ("rational(1 / 3)(tiny)", "1/3");
      ("equal_within(tiny)(multiply(root2, root2), rational(2))", "true");
      ("equal_within(tiny)(root2, rational(1414 / 1000))", "false");
      ("[less_within(tiny)(rational(1), root2), less_within(tiny)(root2, rational(1)), less_within(tiny)(root2, root2)]", "[true, false, false]");
      ("[less_within(1)(rational(1), rational(5 / 4)), equal_within(1)(rational(1), rational(5 / 4))]", "[false, true]");
      ("equal_within(tiny)(subtract(root2, root2), rational(0))", "true");
      ("limit(fn(e, rational(3 + (e / 2))))(1)", "13/4");
      (inverse "rational(4)", "1/4");
      (inverse "rational(-4)", "-1/4");
      (inverse "rational(1 / 20)", "\"too near 0\"");
      ("equal_within(tiny)(sqrt(rational(-4)), rational(0))", "true") ]
  in
  let tuple parts = "(" ^ String.concat ", " parts ^ ")" in
  passed (defs ^ tuple (List.map fst values)) (tuple (List.map snd values));
  (* The theorems are steps too, and say no more than is true. *)
  let sum near_enough steps =
    Printf.sprintf "%sproof((a => Number, b => Number, x => Number, y => Number, near(1)(a, x), near(1)(b, y)), near(%s)(a + b, x + y)%s)" defs near_enough steps
  in
  passed (sum "2" ", add_near(a, b, x, y, 2)") "Theorem";
  rejected (sum "1" "") "the law does not hold for";
  (* An inequality between products, together with another one *)
  let holds src = passed src "Theorem" in
  holds "proof((p => Number, q => Number, a => Number, b => Number, not(p < (q * a)), not((q * a) < (q * b))), not(p < (q * b)))";
  holds "proof((a => Number, b => Number, x => Number, not(((a * x) - (a * b)) < 0), not((a * b) < (b * b))), not((a * x) < (b * b)))";
  rejected "proof((p => Number, q => Number, a => Number, b => Number, not(p < (q * a)), not((q * a) < (q * b))), p > (q * b))" "the law does not hold for"

(* examples/lib/real_laws.axm. It takes some seconds to prove, so this is one program. *)
let real_laws () =
  let lib = Filename.concat (Sys.getcwd ()) "../examples/lib/real_laws" in
  passed
    (taking lib
     ^ "\ntwo => plus(one, one)\n\
        [two = one, two = plus(two, zero), plus(one, negative(one)) = zero, times(two, zero) = zero, times(two, one) = plus(one, one), \
         times(two, real(fn(e, 1 / 2))) = one, times(two, times(two, two)) = times(times(two, two), two), \
         times(two, plus(two, one)) = plus(times(two, two), two), \
         less(one, two), less(two, one), at_most(one, one), less(zero, real(fn(e, e))), at_most(zero, times(two, two))]")
    "[false, true, true, true, true, true, true, true, true, false, true, false, true]"

(* examples/lib/real_inverse.axm. It takes most of a minute to prove. *)
let real_inverse () =
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "real_inverse")
     ^ "\n\
        [recip(fn(e, 2), 1)(1 / 10), recip(fn(e, 0 - 4), 1)(1 / 10), times_inverse = times_inverse, zero_or_away = times_inverse]")
    "[1/2, -1/4, true, false]"

(* examples/lib/real_sqrt.axm *)
let real_sqrt () =
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed (taking (lib "real_sqrt") ^ "\n[square_root_squared = square_root_squared, square_root_nonneg = square_root_squared]") "[true, false]"

(* examples/lib/real_complete.axm. The least upper bound of the fractions with a
   square below 2 is the root of 2. *)
let real_complete () =
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "real_complete")
     ^ "\nroot2 => sup(fn(q, or(q < 0, (q * q) < 2)), 0, 2)(1 / 100)\n\
        [(root2 * root2) < 2, 2 < ((root2 + (1 / 100)) * (root2 + (1 / 100))), complete = complete, complete = least_upper_bound]")
    "[true, true, true, false]"

(* examples/lib/real_exp.axm. The sums of the series for 1 and -1 *)
let real_exp () =
  Trial.max_heavy := 2;
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "real_exp")
     ^ "\ne => exp(fn(d, 1))(1 / 1000)\n\
        [2718 < (1000 * e), (1000 * e) < 2719, exp(fn(d, 0))(1), exponential_zero = exponential_zero, exponential_zero = exponential_is]")
    "[true, true, 1, true, false]"

(* examples/lib/exp_sum.axm. The groups `reals` and `real_exp` try the laws of the
   libraries that it imports. *)
let exp_sum () =
  Trial.max_heavy := 2;
  Trial.elsewhere := [ "real.axm"; "induction.axm"; "exp_series.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "exp_sum") ^ "\n[corner(1, 2, 4, 4) = 13, corner(1, 2, 4, 4) = corner(3, 0, 4, 4), corner_is = corner_is]")
    "[true, true, true]"

(* examples/lib/exp_add.axm. Here the laws of all libraries that it imports are
   tried by other groups. *)
let exp_add () =
  Trial.max_heavy := 2;
  Trial.elsewhere := [ "real.axm"; "real_laws.axm"; "induction.axm"; "exp_series.axm"; "exp_sum.axm"; "real_exp.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "exp_add") ^ "\n[exponential_plus = exponential_plus, exponential_plus = exp_add]")
    "[true, false]"

(* examples/lib/wave_series.axm. The groups `reals` and `real_exp` try the laws of
   the libraries that it imports. *)
let wave_series () =
  Trial.max_heavy := 2;
  Trial.elsewhere := [ "real.axm"; "induction.axm"; "exp_series.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "wave_series")
     ^ "\n[wave(fn(k, 1), 2, 4) = (1 + 2 + 2 + (4 / 3)), wave(fn(k, if(k = 1, 1, 0)), 7, 5), wave_within = wave_within, wave_within = tail]")
    "[true, 7, true, false]"

(* examples/lib/real_sin.axm. sin(1) = 0.8414..., cos(1) = 0.5403... *)
let real_sin () =
  Trial.max_heavy := 2;
  Trial.elsewhere := [ "real.axm"; "real_laws.axm"; "induction.axm"; "exp_series.axm"; "wave_series.axm"; "real_exp.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "real_sin")
     ^ "\ns => sin(fn(d, 1))(1 / 10000)\nc => cos(fn(d, 1))(1 / 10000)\n\
        [841 < (1000 * s), (1000 * s) < 842, 540 < (1000 * c), (1000 * c) < 541, sine_zero = sine_zero, sine_zero = cosine_zero]")
    "[true, true, true, true, true, false]"

(* examples/lib/wave_sum.axm. The groups `exp_sum` and `wave_series` try the laws
   of the libraries that it imports. *)
let wave_sum () =
  Trial.max_heavy := 2;
  Trial.elsewhere := [ "real.axm"; "induction.axm"; "exp_series.axm"; "exp_sum.axm"; "wave_series.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "wave_sum") ^ "\n[pair_near = pair_near, pair_near = at_once]")
    "[true, false]"

(* examples/lib/sin_add.axm *)
let sin_add () =
  Trial.max_heavy := 2;
  Trial.elsewhere :=
    [ "real.axm"; "real_laws.axm"; "induction.axm"; "exp_series.axm"; "exp_sum.axm"; "wave_series.axm"; "wave_sum.axm"; "real_exp.axm"; "exp_add.axm"; "real_sin.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "sin_add") ^ "\n[sine_plus = sine_plus, cosine_minus = cosine_minus, sine_plus = cosine_plus]")
    "[true, true, false]"

(* examples/lib/sin_square.axm *)
let sin_square () =
  Trial.max_heavy := 2;
  Trial.elsewhere :=
    [ "real.axm"; "real_laws.axm"; "induction.axm"; "exp_series.axm"; "exp_sum.axm"; "wave_series.axm"; "wave_sum.axm"; "real_exp.axm"; "exp_add.axm"; "real_sin.axm"; "sin_add.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "sin_square") ^ "\n[sign(3), sine_cosine = sine_cosine, sine_cosine = square_sum]")
    "[-1, true, false]"

(* examples/lib/cos_signs.axm *)
let cos_signs () =
  Trial.max_heavy := 2;
  Trial.elsewhere :=
    [ "real.axm"; "real_laws.axm"; "induction.axm"; "exp_series.axm"; "exp_sum.axm"; "wave_series.axm"; "wave_sum.axm"; "real_exp.axm"; "exp_add.axm"; "real_sin.axm"; "sin_add.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "cos_signs") ^ "\n[cosine_one = cosine_one, cosine_one = cosine_two]")
    "[true, false]"

(* examples/lib/trig_bounds.axm *)
let trig_bounds () =
  Trial.max_heavy := 2;
  Trial.elsewhere :=
    [ "real.axm"; "real_laws.axm"; "induction.axm"; "exp_series.axm"; "exp_sum.axm"; "wave_series.axm"; "wave_sum.axm"; "real_exp.axm"; "exp_add.axm"; "real_sin.axm"; "sin_add.axm"; "cos_signs.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "trig_bounds") ^ "\n[sin_big = sin_big, sin_big = cos_above]")
    "[true, false]"

(* examples/lib/slope.axm *)
let slope () =
  Trial.max_heavy := 2;
  Trial.elsewhere :=
    [ "real.axm"; "real_laws.axm"; "induction.axm"; "exp_series.axm"; "exp_sum.axm"; "wave_series.axm"; "wave_sum.axm"; "real_exp.axm"; "exp_add.axm"; "real_sin.axm"; "sin_add.axm"; "cos_signs.axm"; "trig_bounds.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "slope") ^ "\n[cos_drop = cos_drop, cos_drop = cos_falls]")
    "[true, false]"

(* examples/lib/bisect.axm *)
let bisect () =
  Trial.max_heavy := 2;
  Trial.elsewhere :=
    [ "real.axm"; "real_laws.axm"; "induction.axm"; "exp_series.axm"; "exp_sum.axm"; "wave_series.axm"; "wave_sum.axm"; "real_exp.axm"; "exp_add.axm"; "real_sin.axm"; "sin_add.axm"; "cos_signs.axm"; "trig_bounds.axm"; "slope.axm" ];
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  passed
    (taking (lib "bisect") ^ "\n[mid_low = mid_low, mid_low = mid_high]")
    "[true, false]"

(* examples/lib/induction.axm. What it gives is only true with P(0), and if each
   P(k) gives the next one. *)
let climbing () =
  let lib = Filename.concat (Sys.getcwd ()) "../examples/lib/induction" in
  let defs = taking lib ^ "\npower => fn(n, if(n = 0, 1, 2 * power(n - 1)))\n" in
  let next = "next => proof((k => Nat, k < power(k)), (k + 1) < power(k + 1))\n" in
  let up = next ^ "up => proof((n => {1}), Climbs(fn(k, k < power(k))), sub(Nat, fn(k, next(k))))\n" in
  passed (defs ^ up ^ "proof((n => Nat), n < power(n), (up(1), climb(fn(k, k < power(k)), n)))") "Theorem";
  rejected (defs ^ "proof((P => Prop, n => Nat, Climbs(P)), P(n), climb(P, n))") "the law does not hold";
  rejected (defs ^ "proof((P => Prop, n => Nat, P(0)), P(n), climb(P, n))") ""

(* examples/lib/quantum.axm *)
let quantum () =
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  let defs =
    taking (lib "quantum") ^ "\nTwo => ×(State, State)\nPairs => states(two_qubits)\n"
  in
  let is src want = passed (defs ^ src) want and no src want = rejected (defs ^ src) want in
  let law t body = defs ^ proof t body in
  let holds t body = passed (law t body) "Theorem" in
  let wrong t body = rejected (law t body) "the law does not hold for" in
  is "claim(VectorSpace(vectors(qubit)), 1)" "1";
  (* The same numbers as the complex numbers of hypercomplex.axm. *)
  passed
    (defs ^ Printf.sprintf "import(\"%s\" => H)\n" (lib "hypercomplex")
    ^ "proof((x => Amplitude, y => Amplitude), and(mul(x, y) = H(\"complex_mul\")(x, y), \
       add(x, y) = H(\"complex_add\")(x, y), conj(x) = H(\"conjugate\")(H(\"complex\"))(x), \
       size2(x) = H(\"norm_of\")(H(\"complex\"))(x)))")
    "Theorem";
  (* The first value of an inner product is conjugated, the second is not. *)
  is "[braket(scale(i, up), up), braket(up, scale(i, up))]" "[(0, -1), (0, 1)]";
  is "[(bra(up) . ket(down))((1, 0)), (bra(up) . ket(up))((2, 3))]" "[(0, 0), (2, 3)]";
  wrong "Two" "fn((x, y), braket(x, y) = braket(y, x))";
  (* Probabilities, also for states of any length. *)
  is "[probability(up, plus(up, down)), probability(down, plus(up, scale((0, 2), down)))]" "[1/2, 4/5]";
  is "[expectation(spin(3, 0, 4))(up), expectation(X)(plus(up, down)), expectation(Y)(up)]" "[4, 1, 0]";
  no "probability(up, ((0, 0), (0, 0)))" "is not in the domain";
  holds "Nonzero" "fn(x, probability(x, x) = 1)";
  holds "Nonzero" "fn(x, (probability(up, x) + probability(down, x)) = 1)";
  wrong "Nonzero" "fn(x, probability(up, x) = probability(down, x))";
  (* The Pauli matrices. i times a Hermitian operator is not Hermitian. *)
  holds "State" "fn(x, commutator(X, Y)(x) = scale((0, 2), Z(x)))";
  wrong "State" "fn(x, commutator(X, Y)(x) = scale(i, Z(x)))";
  wrong "State" "fn(x, commutator(X, Y)(x) = scale((0, -2), Z(x)))";
  wrong "Two" "fn((x, y), let(A => fn(v, scale(i, v)), braket(x, A(y)) = braket(A(x), y)))";
  (* Two qubits. *)
  holds "Two" "fn((x, y), both(X, Y)(tensor(x, y)) = tensor(X(x), Y(y)))";
  holds "Two" "fn((x, y), not(entangled(tensor(x, y))))";
  is "[entangled((up, down)), entangled((down, down)), entangled((up, scale(real(-1), down)))]" "[true, false, true]";
  is "controlled(Z)(tensor(down, down)) = tensor(down, scale(real(-1), down))" "true";
  is "states(pairs(two_qubits))(((up, down), (down, up)))" "true";
  (* No cloning. A machine that is right for |0> and |1> alone exists. *)
  let machine rest = "fn((p, q), not(and(p = tensor(up, up), q = tensor(down, down)" ^ rest ^ ")))" in
  holds "×(Pairs, Pairs)"
    (machine ", let(r => plus(up, down), sum_in(two_qubits)(p, q) = tensor(r, r))");
  wrong "×(Pairs, Pairs)" (machine "")

(* examples/lib/algebraic.axm *)
let algebraic () =
  let p = Printf.sprintf in
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  let defs =
    taking (lib "algebraic")
    ^ "\nQ2 => adjoin(rationals, 2)\nQ23 => adjoin(Q2, (3, 0))\nQ235 => adjoin(Q23, ((5, 0), (0, 0)))\n"
  in
  let is src want = passed (defs ^ src) want and no src want = rejected (defs ^ src) want in
  let values =
    [ ("lmap(fn(x, root(rationals)(x) = nothing), [2, 1/2, 8, 4/3, -1, -4])", "[true, true, true, true, true, true]");
      ("lmap(fn((x, r), root(rationals)(x) = just(r)), [(0, 0), (1, 1), (4/9, 2/3), (50/2, 5)])", "[true, true, true, true]");
      ("let(n => 123456789012345678901234567890, [root(rationals)(n * n) = just(n), root(rationals)((n * n) + 1) = nothing])", "[true, true]");
      ("[lift(Q2, (3, 0))((1, 2)), number_in(Q23)(1/2)]", "[((1, 2), (0, 0)), ((1/2, 0), (0, 0))]");
      ("let((F, up, r) => with_root(rationals, 9), [r, up(2)])", "[3, 2]");
      ("let((F, up, r) => with_root(rationals, 7), [r, up(2), times(F)(r, r)])", "[(0, 1), (2, 0), (7, 0)]");
      ("[root(Q2)((1/2, 0)) = just((0, 1/2)), root(Q23)(((6, 0), (0, 0))) = just(((0, 0), (0, 1)))]", "[true, true]");
      ("[root(Q2)((0, 0)) = just((0, 0)), root(Q2)((3, -2)) = just((-1, 1)), root(Q2)((-3, 2)) = nothing]", "[true, true, true]");
      ("lmap(floor(rationals), [0, 1, 3/2, -1, -3/2, 1024, -1024, 1023])", "[0, 1, 1, -1, -2, 1024, -1024, 1023]");
      ("lmap(floor(Q2), [(0, 1), (0, -1), (0, 1000), (0, -1000)])", "[1, -2, 1414, -1415]");
      ("let(one => number_in(Q23)(1), x => (one, one), root(Q235)(times(Q235)(x, x)) = just(x))", "true") ]
  in
  let tuple parts = "(" ^ String.concat ", " parts ^ ")" in
  is (tuple (List.map fst values)) (tuple (List.map snd values));
  (* What can be added. *)
  no "adjoin(rationals, 9/4)" "is not in the domain";
  no "adjoin(rationals, -2)" "is not in the domain";
  no "adjoin(rationals, 0)" "is not in the domain";
  no "adjoin(Q2, (3, 2))" "is not in the domain";
  no "adjoin(Q2, 3)" "is not in the domain";
  no "over(Q2)((1, 0), (0, 0))" "is not in the domain";
  no "with_root(rationals, -9)" "is not in the domain";
  (* near(F)(x, e) is a real number of lib/real.axm. *)
  is
    (p "import(\"%s\" => R, R(\"equal_within\")(1 / 1000000)(fn(e, near(Q2)((1, 1), e)), R(\"add\")(R(\"rational\")(1), R(\"sqrt\")(R(\"rational\")(2)))))"
       (lib "real"))
    "true";
  (* False laws are rejected. *)
  let wrong src = rejected (defs ^ src) "the law does not hold for" in
  wrong "proof((x => ×(Number, Number)), times(Q2)(x, x) = (1, 0))";
  wrong "proof((x => ×(Number, Number), y => ×(Number, Number)), minus(Q2)(x, y) = minus(Q2)(y, x))";
  (* Random numbers a + b√2 + c√3 + d√6, computed here without the library. *)
  Random.init 85;
  let small () = Q.of_ints (Random.int 13 - 6) (1 + Random.int 3) in
  let number () = Array.init 4 (fun _ -> small ()) in
  let times x y =
    let q = Q.of_int in
    let r = Array.make 4 Q.zero in
    let square = [| 1; 2; 3; 6 |] in
    for i = 0 to 3 do
      for j = 0 to 3 do
        (* √2 √6 = 2√3, and so on: what both have in common comes out. *)
        let k = i lxor j in
        r.(k) <- Q.add r.(k) (Q.mul (q square.(i land j)) (Q.mul x.(i) y.(j)))
      done
    done;
    r
  in
  let float x = Q.to_float x.(0) +. (Q.to_float x.(1) *. sqrt 2.) +. (Q.to_float x.(2) *. sqrt 3.) +. (Q.to_float x.(3) *. sqrt 6.) in
  let text x = let t i = Q.to_string x.(i) in p "((%s, %s), (%s, %s))" (t 0) (t 1) (t 2) (t 3) in
  let session = Interp.session (Interp.create (fst (recorder []))) in
  ignore (Interp.eval_source session defs);
  for _ = 1 to 150 do
    let x = number () and y = number () in
    let apart = abs_float (float x -. float y) > 1e-9 and nonzero = abs_float (float x) > 1e-9 in
    let size = if float x < 0. then Array.map Q.neg x else x in
    let claims =
      [ p "times(Q23)(%s, %s) = %s" (text x) (text y) (text (times x y));
        p "root(Q23)(%s) = just(%s)" (text (times x x)) (text size) ]
      @ (if apart then [ p "less(Q23)(%s, %s) = %b" (text x) (text y) (float x < float y) ] else [])
      @ if nonzero then [ p "times(Q23)(%s, over(Q23)(%s, %s)) = %s" (text x) (text y) (text x) (text y) ] else []
    in
    List.iter
      (fun src ->
        let r = Interp.eval_source session src in
        check src (r = Ok [ "true" ]) (fun () -> match r with Ok s -> String.concat " " s | Error e -> e))
      claims
  done

(* examples/lib/linear.axm *)
let linear () =
  let p = Printf.sprintf in
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  let defs =
    Printf.sprintf
      "%s\nQ => (Number, +, 0, *, 1)\n\
       F => ({0, 1, 2, 3, 4}, fn((x, y), mod(x + y, 5)), 0, fn((x, y), mod(x * y, 5)), 1)\n\
       B => ({0, 1}, fn((x, y), mod(x + y, 2)), 0, *, 1)\n"
      (taking (lib "linear"))
  in
  let is src want = passed (defs ^ src) want and no src want = rejected (defs ^ src) want in
  let law t body = defs ^ proof t body in
  let holds t body = passed (law t body) "Theorem" in
  let wrong t body = rejected (law t body) "the law does not hold for" in
  let four = "×(Number, Number, Number, Number)" in
  (* What a matrix is. *)
  is "lmap(Matrix(Number), [[[1, 2], [3, 4]], [[1, 2], [3]], [], [[]], [[true]]])" "[true, false, false, false, false]";
  is "lmap(Square(Number), [[[1, 2], [3, 4]], [[1, 2]]])" "[true, false]";
  is "transpose([[1, 2, 3], [4, 5, 6]])" "[[1, 4], [2, 5], [3, 6]]";
  holds four "fn((a, b, c, d), transpose(transpose([[a, b], [c, d]])) = [[a, b], [c, d]])";
  no "transpose([[1, 2], [3]])" "is not in the domain";
  no "pseudo_inverse([])" "is not in the domain";
  (* Elimination, also with a column of zeros first and in other fields. *)
  is "row_reduce(Q)([[0, 0, 2], [0, 3, 6]])" "([[0, 1, 0], [0, 0, 1]], [2, 3])";
  is "row_reduce(Q)([[0, 0]])" "([], [])";
  is "row_reduce(F)([[2, 1], [4, 2]])" "([[1, 3]], [1])";
  is "[rank(Q)([[1, 1], [1, -1]]), rank(B)([[1, 1], [1, 1]]), rank(Q)([[0]])]" "[2, 1, 0]";
  no "rank(Integer, +, 0, *, 1)([[2]])" "is not in the domain";
  is "mat_inverse(Q)([[0, 1], [2, 0]]) = just([[0, 1/2], [1, 0]])" "true";
  is "mat_inverse(F)([[1, 2], [3, 4]]) = just([[3, 1], [4, 2]])" "true";
  is "mat_inverse(Q)([[0, 1], [0, 2]]) = nothing" "true";
  no "mat_inverse(Q)([[1, 2]])" "is not in the domain";
  (* The pseudo-inverse. *)
  is "pseudo_inverse([[1, 1], [0, 1]])" "[[1, -1], [0, 1]]";
  is "pseudo_inverse([[0, 0, 0], [0, 0, 0]])" "[[0, 0], [0, 0], [0, 0]]";
  is "[Penrose([[1, 1]], [[1/2], [1/2]]), Penrose([[1, 1]], [[1], [0]]), Penrose([[1, 1]], [[1/2, 1/2]])]"
    "[true, false, false]";
  let inverse s =
    p "fn((a, b, c, d), let(s => (a * d) - (b * c), or(s = 0, \
       Penrose([[a, b], [c, d]], [[d / s, %s / s], [neg(c) / s, a / s]]))))" s
  in
  holds four (inverse "neg(b)");
  wrong four (inverse "b");
  (* Equations. *)
  is "mat_apply([[1, 2], [3, 4]], [1, 1])" "[3, 7]";
  no "mat_apply([[1, 2]], [1])" "is not in the domain";
  no "least_squares([[1, 2]], [1, 2])" "is not in the domain";
  is "[least_squares([[1, 1]], [4]), least_squares([[1], [1]], [1, 2])]" "[[2, 2], [3/2]]";
  is "[solvable([[1, 1]], [4]), solvable([[1], [1]], [1, 2])]" "[true, false]";
  is "[fit(0, [(0, 1), (1, 3), (2, 5)]), fit(1, [(0, 1), (1, 3), (2, 4)])]" "[[3], [7/6, 3/2]]";
  is "fit(2, [(0, 1), (1, 3), (2, 4)])" "[1, 5/2, -1/2]";
  no "fit(-1, [(0, 1)])" "is not in the domain";
  (* No line is better than the best one, and one that is not the best can be. *)
  let best l =
    p "fn((p, q, r, a, b), let(X => [[1, 0], [1, 1], [1, 2]], m => [p, q, r], \
       not(squared_error(X, [a, b], m) < squared_error(X, mat_apply(%s, m), m))))" l
  in
  let five = "×(Number, Number, Number, Number, Number)" in
  holds five (best "[[5/6, 1/3, -1/6], [-1/2, 0, 1/2]]");
  wrong five (best "[[1, 0, 0], [-1, 1, 0]]");
  (* Random matrices, many of them with dependent rows. The four conditions are
     computed here again, without the library. *)
  Random.init 81;
  let matrix rows columns f = Array.init rows (fun r -> Array.init columns (f r)) in
  let times a b =
    matrix (Array.length a) (Array.length b.(0)) (fun r c ->
        Array.fold_left Q.add Q.zero (Array.mapi (fun k x -> Q.mul x b.(k).(c)) a.(r)))
  in
  let flip a = matrix (Array.length a.(0)) (Array.length a) (fun r c -> a.(c).(r)) in
  let same a b = Array.for_all2 (Array.for_all2 Q.equal) a b in
  let text a =
    let row r = "[" ^ String.concat ", " (Array.to_list (Array.map Q.to_string r)) ^ "]" in
    "[" ^ String.concat ", " (Array.to_list (Array.map row a)) ^ "]"
  in
  (* The matrix with this many columns in a text such as [[1, 1/2], [0, 3]] *)
  let read columns s =
    let part = String.map (function '[' | ']' | ',' -> ' ' | c -> c) s in
    let all = Array.of_list (List.filter (( <> ) "") (String.split_on_char ' ' part)) in
    matrix (Array.length all / columns) columns (fun r c -> Q.of_string all.((r * columns) + c))
  in
  let entry _ _ = Q.of_ints (Random.int 7 - 3) (1 + Random.int 3) in
  let session = Interp.session (Interp.create (fst (recorder []))) in
  ignore (Interp.eval_source session defs);
  for _ = 1 to 150 do
    let rows = 1 + Random.int 4 and columns = 1 + Random.int 4 and inner = 1 + Random.int 3 in
    let a = times (matrix rows inner entry) (matrix inner columns entry) in
    let src = p "pseudo_inverse(%s)" (text a) in
    let r = Result.map (String.concat "\n") (Interp.eval_source session src) in
    let ok =
      match r with
      | Error _ -> false
      | Ok s ->
        let b = read rows s in
        let ab = times a b and ba = times b a in
        Array.length b = columns && same (times ab a) a && same (times ba b) b && same (flip ab) ab && same (flip ba) ba
    in
    check src ok (fun () -> match r with Ok s | Error s -> s)
  done

(* examples/lib/infinitesimal.axm: laws for all fractions, and what is no law. *)
let infinitesimals () =
  let lib = Filename.concat (Sys.getcwd ()) "../examples/lib/infinitesimal" in
  let defs = taking lib ^ "\nsquare => fn(v, v times v)\n" in
  let wrong src = rejected (defs ^ src) "the law does not hold for" in
  (* In one program, because each import checks the laws of the library again. *)
  passed
    (defs
    ^ "claim(\
         proof((a => Number, b => Number), (embed(a) minus embed(b)) = embed(a - b)),\
         proof(a => Number, near(embed(a) plus epsilon, embed(a))),\
         proof(x => Number, near(steepness(epsilon)(fn(v, v times square(v)))(x), embed(3 * x * x))),\
         epsilon less one)")
    "true";
  wrong "proof(a => Number, epsilon less embed(a))";
  wrong "proof(a => Number, near(embed(a) plus one, embed(a)))";
  wrong "proof(x => Number, near(steepness(epsilon)(square)(x), embed(3 * x)))";
  wrong "proof(x => Number, near(steepness(epsilon)(size)(x), one))"

(* examples/lib/series.axm: laws for all polynomials of a few coefficients, and
   the claims of examples/string_theory.axm with something wrong in them. *)
let series () =
  let lib name = Filename.concat (Sys.getcwd ()) ("../examples/lib/" ^ name) in
  let defs = taking (lib "series") ^ "\n" in
  let is src want = passed (defs ^ src) want and no src want = rejected (defs ^ src) want in
  let law n body =
    let t = String.concat ", " (List.init n (fun _ -> "Number")) in
    let xs = String.concat ", " (List.init n (fun i -> String.make 1 (Char.chr (97 + i)))) in
    defs ^ proof ("×(" ^ t ^ ")") (Printf.sprintf "fn((%s), %s)" xs body)
  in
  let holds n body = passed (law n body) "Theorem" in
  let wrong n body = rejected (law n body) "the law does not hold for" in
  holds 9 "(([a, b, c] times [d, e, f]) times [g, h, i]) = ([a, b, c] times ([d, e, f] times [g, h, i]))";
  holds 6 "([a, b, c] times [d, e, f]) = ([d, e, f] times [a, b, c])";
  holds 6 "([a, b] times ([c, d] plus [e, f])) = (([a, b] times [c, d]) plus ([a, b] times [e, f]))";
  holds 3 "([1] times [a, b, c]) = [a, b, c]";
  holds 6 "slope([a, b, c] times [d, e, f]) = (([a, b, c] times slope([d, e, f])) plus (slope([a, b, c]) times [d, e, f]))";
  wrong 6 "slope([a, b, c] times [d, e, f]) = (slope([a, b, c]) times slope([d, e, f]))";
  wrong 4 "([a, b] times [c, d]) = [a * c, b * d]";
  holds 3 "slope(integral([a, b, c], 7)) = [a, b, c]";
  no "reciprocal([0, 1])" "division by zero";
  no "reciprocal([])" "`head` of an empty list";
  no "to_power([1], 1 / 2)" "is not in the domain";
  no "coefficient([1], -1)" "is not in the domain";
  no "monomial(1, -1)" "is not in the domain";
  (* A series that is given by its own reciprocal: f = 1 + x/f. *)
  is "take(6, let(f => cat([1], defer(reciprocal(f))), f))" "[1, 1, -1, 2, -5, 14]";
  (* Over other rings: the numbers modulo 2, and a function for every ring. *)
  is "(T, p, z, m, e) => series({0, 1}, fn((x, y), mod(x + y, 2)), 0, *, 1)\nm(m([1, 1], [1, 1]), [1, 1])" "[1, 1, 1, 1]";
  is
    (Printf.sprintf "import(\"%s\" => D)\nf => fn((S, add, zero, mul, one), fn(x, mul(x, mul(x, x))))\n\
                     D(\"derivative\")(f)(series(Number, +, 0, *, 1))([1, 1])" (lib "derivative"))
    "[3, 6, 3]";
  (* The dimensions of a string, and its algebra. *)
  let energy = "bosonic => fn(D, (D - 2) * (-1 / 24))\n" in
  is (energy ^ "proof(D => Number, ((bosonic(D) + 1) = 0) = (D = 26))") "Theorem";
  no (energy ^ "proof(D => Number, ((bosonic(D) + 1) = 0) = (D = 25))") "the law does not hold for";
  let jacobi extra =
    "bracket => fn((c, x, y), let((a, m, _) => x, (b, n, _) => y,\n\
    \  (a * b * (m - n), m + n, if((m + n) = 0, a * b * c * " ^ extra ^ ", 0))))\n\
     third => fn((c, x, y, z), let((_, _, r) => bracket(c, bracket(c, x, y), z), r))\n\
     proof((c => Number, l => Integer, m => Integer, n => Integer), let(\n\
    \  (x, y, z) => ((1, l, 0), (1, m, 0), (1, n, 0)),\n\
    \  (third(c, x, y, z) + third(c, y, z, x) + third(c, z, x, y)) = 0))"
  in
  is (jacobi "((m * m * m) - m)") "Theorem";
  no (jacobi "(m * m)") "the law does not hold for"

(* Types that are a number or one of a few other values. *)
let infinities () =
  let defs =
    "max => fn((x, y), if(x(>, y), x, y))\nmin => fn((x, y), if(x(<, y), x, y))\n\
     Inf => map((\"inf\", ()))\nNegInf => map((\"neginf\", ()))\n\
     Up => union(Number, {(Inf)})\nExtended => union(Number, {(Inf), (NegInf)})\n\
     Length => union(fn(x, and(Number(x), not(x(<, 0)))), {(Inf)})\n\
     Steps => union(fn(x, and(Integer(x), not(x(<, 0)))), {(Inf)})\n\
     near => fn((x, y), if(=(x, Inf), y, if(=(y, Inf), x, min(x, y))))\n\
     plus => fn((x, y), if(or(=(x, Inf), =(y, Inf)), Inf, x(+, y)))\n\
     join => fn((x, y), if(or(=(x, Inf), =(y, Inf)), Inf, if(=(x, NegInf), y, if(=(y, NegInf), x, max(x, y)))))\n\
     meet => fn((x, y), if(or(=(x, NegInf), =(y, NegInf)), NegInf, near(x, y)))\n"
  in
  let holds src = passed (defs ^ src) "Theorem" and claimed src = passed (defs ^ "claim(" ^ src ^ ", 1)") "1" in
  let wrong src why = rejected (defs ^ src) why in
  let false_ src why = rejected (defs ^ "claim(" ^ src ^ ", 1)") why in
  let open_ src = rejected (defs ^ src) "this proof has a gap" in
  holds "proof(x => Up, =(near(x, Inf), x))";
  holds "proof(x => Up, =(plus(x, Inf), Inf))";
  holds "proof(x => Up, or(=(x, Inf), Number(x)))";
  holds "proof(x => Up, ≠(x, NegInf))";
  holds "proof(x => Up, and(Up(x), Extended(x), ≠(x, (x, x)), ≠(x, true)))";
  holds "proof((x => Up, y => Number), ≠(plus(near(x, y), 1), Inf))";
  holds "proof((p => ×(Up, Up), z => Up), =(near(near(p), z), near(fst(p), near(snd(p), z))))";
  (* A condition next to the numbers counts, and so does one on both parts. *)
  holds "proof(x => Length, ≠(plus(x, 1), 0))";
  holds "proof(x => Steps, or(=(x, Inf), Integer(x(/, 2)), Integer(x(+, 1)(/, 2))))";
  holds "proof((x, y) => inter(×(Up, Up), fn((x, y), =(x, y))), =(plus(x, 1), plus(y, 1)))";
  (* Other values than tagged ones *)
  holds "proof(x => union(Number, {true, false}), or(=(x, true), =(x, false), =(x(-, x), 0)))";
  holds "proof(x => union(Number, {[]}), if(=(x, []), true, =(x(+, 0), x)))";
  holds "proof(x => union(Number, {()}), if(=(x, ()), true, =(x(+, 0), x)))";
  holds "proof(x => union(Number, {(1, 2)}), or(Number(x), =(x, (1, 2))))";
  holds "proof(x => union(Number, {(just(1)), (just(2))}), or(Number(x), =(x, just(1)), =(x, just(1(+, 1)))))";
  wrong "proof(x => union(Number, {(just(1)), (just(2))}), or(Number(x), =(x, just(1))))" "just";
  wrong "proof(x => Up, ≠(x, Inf))" "the law does not hold for Map map((\"inf\", ()))";
  wrong "proof(x => Up, =(plus(x, 1), x))" "the law does not hold for Number 0";
  wrong "proof(x => Up, or(=(x, Inf), x(<, 1000003)))" "the law does not hold for Number";
  wrong "proof((x => Up, y => Up), or(Number(x), Number(y)))" "the law does not hold for tuple (map((\"inf\", ())), map((\"inf\", ())))";
  (* For Inf this is an error, so there is no answer. *)
  open_ "proof(x => Up, =(x(+, 0), x))";
  claimed "Monoid(Up, near, Inf)";
  claimed "Monoid(Extended, join, NegInf)";
  claimed "Monoid(Extended, meet, Inf)";
  claimed "Semiring(Extended, join, NegInf, meet, Inf)";
  claimed "Semiring(Up, near, Inf, plus, 0)";
  claimed "Semiring(Length, near, Inf, plus, 0)";
  claimed "Semiring(Steps, near, Inf, plus, 0)";
  false_ "Monoid(Up, near, 0)" "the identity is not neutral for";
  false_ "Group(Up, plus, 0)" "there is no inverse for Map map((\"inf\", ()))";
  false_ "Semigroup(Number, fn((x, y), Inf))" "the operation leaves the set for";
  (* Too many forms to look at: no answer. *)
  let six = "Six => union(Number, {(just(1)), (just(2)), (just(3)), (just(4)), (just(5))})\n" in
  rejected (defs ^ six ^ "proof((x => Six, y => Six, z => Six), or(≠(x, y), ≠(y, z), =(x, z)))") "this proof has a gap";
  (* Generated: what is proven holds for every value that is tried. *)
  Random.init 65;
  let pick l = List.nth l (Random.int (List.length l)) in
  let p = Printf.sprintf in
  let rec term d =
    if d = 0 then pick [ "x"; "y"; "x"; "y"; "Inf"; "NegInf"; "0"; "1" ]
    else
      match Random.int 6 with
      | 0 -> term 0
      | 1 -> p "if(=(%s, %s), %s, %s)" (term 0) (term 0) (term (d - 1)) (term (d - 1))
      | _ -> p "%s(%s, %s)" (pick [ "join"; "meet" ]) (term (d - 1)) (term (d - 1))
  in
  let rec test d =
    match Random.int (if d = 0 then 2 else 5) with
    | 0 | 1 -> p "=(%s, %s)" (term 1) (term 2)
    | 2 -> p "or(%s, %s)" (test (d - 1)) (test (d - 1))
    | 3 -> p "and(%s, %s)" (test (d - 1)) (test (d - 1))
    | _ -> p "not(%s)" (test (d - 1))
  in
  let law () =
    let a = term 1 and b = term 1 and c = term 1 in
    pick
      [ test 2; test 2; p "=(join(%s, %s), join(%s, %s))" a b b a;
        p "=(meet(%s, join(%s, %s)), join(meet(%s, %s), meet(%s, %s)))" a b c a b a c;
        p "or(=(join(%s, %s), %s), =(meet(%s, %s), %s))" a b a a b a ]
  in
  let values = [ "Inf"; "NegInf"; "0"; "1"; "-1"; "2"; "1(/, 2)"; "7" ] in
  let proven = ref 0 and refuted = ref 0 in
  for _ = 1 to 300 do
    let t = pick [ "×(Extended, Extended)"; "×(Extended, Number)"; "×(Up, Extended)" ] and body = law () in
    let src = p "%sL => fn((x, y), %s)\nT => %s\nproof(x => T, L(x))" defs body t in
    let v, r, _ = both src in
    agree src v r;
    match v with
    | Passed ->
      incr proven;
      let pairs = List.concat_map (fun x -> List.map (fun y -> p "(%s, %s)" x y) values) values in
      let each = List.map (fun v -> p "or(not(T%s), L%s)" v v) pairs in
      let session = Interp.session (Interp.create (fst (recorder []))) in
      let r =
        Result.map (String.concat "\n")
          (Interp.eval_source session (p "%sL => fn((x, y), %s)\nT => %s\nand(%s)" defs body t (String.concat ", " each)))
      in
      check ("proven: " ^ src) (r = Ok "true") (fun () -> match r with Ok s | Error s -> s)
    | Rejected i when not (is_gap i) -> incr refuted
    | Rejected _ | Warned _ -> ()
  done;
  check "generated laws with infinities" (!proven > 80 && !refuted > 80) (fun () ->
      p "%d proven, %d refuted" !proven !refuted)

(* Laws about lists whose elements, or whose length, are not known. *)
let unknown_lists () =
  let p = Printf.sprintf in
  let defs =
    "app => fn((xs, ys), if(=(xs, []), ys, cat([head(xs)], app(tail(xs), ys))))\n\
     size => fn(xs, if(=(xs, []), 0, 1 + size(tail(xs))))\n\
     rev => fn(xs, get(map(([], []), (_, cat(rev(tail(xs)), [head(xs)]))), xs))\n\
     zip => fn((xs, ys), if(or(=(xs, []), =(ys, [])), [], cat([(head(xs), head(ys))], defer(zip(tail(xs), tail(ys))))))\n\
     Nat => fn(n, and(Integer(n), not(n < 0)))\nInf => map((\"inf\", ()))\nUp => union(Number, {(Inf)})\n\
     Word => fn((a, n), fn(xs, and(List(a)(xs), =(len(xs), n))))\nBool => {true, false}\n"
  in
  let law t body = defs ^ proof t body in
  let ok t body = passed (law t body) "Theorem" in
  let no t body why = rejected (law t body) why in
  let open_ t body = rejected (law t body) "this proof has a gap" in
  let numbers = "×(Number, Number, Number)" and lists = "×(List(Number), List(Number), List(Number))" in
  (* Lists of unknown elements *)
  ok numbers "fn((a, b, c), =([a, b] ++ [c], [a, b, c]))";
  ok numbers "fn((a, b, c), =(app([a], [b, c]), [a, b, c]))";
  ok numbers "fn((a, b, c), =(rev([a, b, c]), [c, b, a]))";
  ok numbers "fn((a, b, c), =(fold(+, 0, [a, b, c]), +(c, b, a)))";
  ok numbers "fn((a, b, c), =(lmap(fn(x, 2 * x), [a, b, c]), [a + a, b + b, c + c]))";
  ok numbers "fn((a, b, c), =(=(filter(fn(x, x > 0), [a, b, c]), []), not(or(a > 0, b > 0, c > 0))))";
  ok numbers "fn((a, b, c), and(=(take(2, [a, b, c]), [a, b]), =(split([a, b, c], 1), ([a], [b, c]))))";
  ok numbers "fn((a, b, c), =(zip([a, b], [b, c]), [(a, b), (b, c)]))";
  ok "×(Char, Char)" "fn((c, d), =(=(\"a\" ++ [c], ['a', d]), =(c, d)))";
  ok "×(Char, Bool)" "fn((c, b), ≠([c], [b]))";
  ok "Number" "fn(x, List(Number)([x, 1]))";
  no "Number" "fn(x, List(Integer)([x, 1]))" "Number 1/2";
  no numbers "fn((a, b, c), =(rev([a, b, c]), [a, b, c]))" "the law does not hold";
  no numbers "fn((a, b, c), ≠([a, b], [b, 31337]))" "31337";
  (* Unknown lists *)
  ok "List(Number)" "fn(xs, and(=(xs ++ [], xs), =([] ++ xs, xs)))";
  ok lists "fn((x, y, z), =((x ++ y) ++ z, x ++ (y ++ z)))";
  ok "×(String, String)" "fn((x, y), =(len(x ++ y), len(x) + len(y)))";
  ok "×(Number, List(Number))" "fn((x, xs), and(=(head([x] ++ xs), x), =(tail([x] ++ xs), xs), =(len([x] ++ xs), len(xs) + 1)))";
  ok "List(Number)" "fn(xs, or(=(xs, []), =([head(xs)] ++ tail(xs), xs)))";
  ok "List(Number)" "fn(xs, =(=(len(xs), 0), =(xs, [])))";
  ok "List(Nat)" "fn(xs, or(=(xs, []), not(head(xs) < 0)))";
  ok "List(Up)" "fn(xs, or(=(xs, []), =([head(xs)] ++ tail(xs), xs)))";
  ok "List(List(Number))" "fn(xs, or(=(xs, []), =([head(xs)] ++ tail(xs), xs)))";
  ok "×(List(Number), List(Number))" "fn((x, y), =(=(x ++ y, []), and(=(x, []), =(y, []))))";
  ok "×(List(Number), List(Number), Number, Number)" "fn((x, y, a, b), =(=(x ++ [a] ++ y, x ++ [b] ++ y), =(a, b)))";
  no "×(List(Number), List(Number))" "fn((x, y), =(x ++ y, y ++ x))" "([0], [1])";
  no "List(Number)" "fn(xs, =(len(xs), 7))" "the law does not hold";
  (* Of a known length *)
  ok "Word(Number, 2)" "fn(xs, =(size(xs), 2))";
  ok "Word(Number, 3)" "fn(xs, =(rev(rev(xs)), xs))";
  ok "Word(Char, 2)" "fn(xs, =([head(xs), head(tail(xs))], xs))";
  no "Word(Number, 3)" "fn(xs, =(len(xs), 2))" "[0, 0, 0]";
  (* By induction, see [list_induction] *)
  ok "List(Number)" "fn(xs, =(size(xs), len(xs)))";
  ok "List(Number)" "fn(xs, =(app(xs, []), xs))";
  (* This needs another law first. *)
  open_ "List(Number)" "fn(xs, =(rev(rev(xs)), xs))";
  (* Not every length is tried. *)
  open_ "List(Number)" "fn(xs, ≠(len(xs), 700))";
  (* `head` fails for [], and functions cannot be compared. *)
  open_ "List(Number)" "fn(xs, =([head(xs)] ++ tail(xs), xs))";
  open_ "List(Any)" "fn(xs, =(xs, xs))";
  (* A law that fails for some values is not proven, also if the part that fails
     does not matter for the answer. What comes after the answer is not looked at. *)
  open_ "Number" "fn(n, or(=(1(/, n), 0), true))";
  open_ "Number" "fn(n, or(=(fact(n), 0), true))";
  open_ "List(Number)" "fn(xs, or(xs < 0, true))";
  open_ "Any" "fn(x, or(len(x) < 3, true))";
  ok "Number" "fn(n, or(true, =(1(/, n), 0)))";
  ok "Any" "fn(x, or(=(x, 0), true))";
  ok "Any" "fn(x, or(and(Number(x), x < 0), true))";
  ok "Any" "fn(x, or(not(Number(x)), x < 0, true))";
  (* Generated: what is proven holds for the lists that are tried here. *)
  Random.init 53;
  let pick l = List.nth l (Random.int (List.length l)) in
  let rec list d =
    match if d = 0 then Random.int 4 else Random.int 10 with
    | 0 -> "xs"
    | 1 -> "ys"
    | 2 -> pick [ "[]"; "[1]"; "[0, 1]" ]
    | 3 -> p "[%s]" (number 0)
    | 4 | 5 -> p "cat(%s, %s)" (list (d - 1)) (list (d - 1))
    | 6 -> let l = list (d - 1) in p "if(=(%s, []), %s, tail(%s))" l (list 0) l
    | 7 -> p "take(%d, %s)" (Random.int 3) (list (d - 1))
    | 8 -> p "snd(split(%s, %d))" (list (d - 1)) (Random.int 3)
    | _ -> p "if(%s, %s, %s)" (test 0) (list (d - 1)) (list (d - 1))
  and number d =
    match Random.int (if d = 0 then 3 else 5) with
    | 0 -> "a"
    | 1 -> string_of_int (Random.int 3)
    | 2 -> p "len(%s)" (list d)
    | 3 -> let l = list (d - 1) in p "if(=(%s, []), %s, head(%s))" l (number 0) l
    | _ -> p "(%s + %s)" (number (d - 1)) (number (d - 1))
  and test d =
    match Random.int 5 with
    | 0 | 1 -> p "=(%s, %s)" (list d) (list d)
    | 2 -> p "=(%s, %s)" (number d) (number d)
    | 3 -> p "(%s < %s)" (number d) (number d)
    | _ -> p "not(%s)" (test d)
  in
  let law () =
    let x = list 1 and y = list 1 in
    pick
      [ test 2; p "or(%s, %s)" (test 1) (test 1); p "=(len(cat(%s, %s)), len(%s) + len(%s))" x y y x;
        p "=(cat(take(2, %s), snd(split(%s, 2))), %s)" x x x; p "or(%s, %s, %s)" (test 1) (test 1) (test 1);
        p "=(=(%s, %s), =(%s, %s))" x y y x; p "=(=(cat(%s, [a]), cat(%s, [a])), =(%s, %s))" x y x y;
        p "or(=(%s, []), =(cat([head(%s)], tail(%s)), %s))" x x x x ]
  in
  let words = [ "[]"; "[0]"; "[1]"; "[0, 1]"; "[1, 1]"; "[2, 0, 1]"; "[1(/, 2), 3, 0, 0]" ] in
  let values = List.concat_map (fun x -> List.concat_map (fun y -> List.map (fun a -> p "L(%s, %s, %s)" x y a) [ "0"; "1"; "5" ]) words) words in
  let proven = ref 0 and refuted = ref 0 in
  for _ = 1 to 400 do
    let body = law () in
    let src = p "L => fn((xs, ys, a), %s)\nproof(x => ×(List(Number), List(Number), Number), L(x))" body in
    let v, r, _ = both src in
    agree src v r;
    match v with
    | Passed ->
      incr proven;
      let session = Interp.session (Interp.create (fst (recorder []))) in
      let r =
        Result.map (String.concat "\n")
          (Interp.eval_source session (p "L => fn((xs, ys, a), %s)\nand(%s)" body (String.concat ", " values)))
      in
      check ("proven: " ^ src) (r = Ok "true") (fun () -> match r with Ok s | Error s -> s)
    | Rejected i when not (is_gap i) -> incr refuted
    | Rejected _ | Warned _ -> ()
  done;
  check "generated laws about lists" (!proven > 80 && !refuted > 80) (fun () ->
      p "%d proven, %d refuted" !proven !refuted)

(* Laws about whole numbers from some number up, by induction. *)
let induction () =
  let p = Printf.sprintf in
  let defs =
    "Nat => fn(n, and(Integer(n), not(n < 0)))\nPos => fn(n, and(Integer(n), n > 0))\n\
     sum_to => fn(n, if(n = 0, 0, n + sum_to(n - 1)))\n\
     squares => fn(n, if(n = 0, 0, (n * n) + squares(n - 1)))\n\
     cubes => fn(n, if(n = 0, 0, (n * n * n) + cubes(n - 1)))\n\
     factorial => on(Nat, fn(n, if(n = 0, 1, n * factorial(n - 1))))\n\
     pow2 => fn(n, if(n = 0, 1, 2 * pow2(n - 1)))\n\
     pw => fn((x, n), if(n = 0, 1, x * pw(x, n - 1)))\n\
     geo => fn((x, n), if(n = 0, 0, geo(x, n - 1) + pw(x, n - 1)))\n\
     digits => fn(n, if(n = 0, 0, (2 * digits(div(n, 2))) + mod(n, 2)))\n\
     acc => fn((a, n), if(n = 0, a, acc(a + n, n - 1)))\n\
     even => fn(n, if(n = 0, true, odd(n - 1)))\nodd => fn(n, if(n = 0, false, even(n - 1)))\n\
     fib => fn(n, if(n < 2, n, fib(n - 1) + fib(n - 2)))\n\
     halves => fn(n, if(n = 0, 0, (1 / 2) + halves(n - 1)))\n\
     lost => fn(n, lost(n) + 1)\nhole => fn(n, if(n = 0, 0, hole(n - 1) + (1 / (n - 3))))\n\
     jump => fn(n, if(n = 0, 0, if(n = 1, jump(1) + 1, jump(n - 2))))\n"
  in
  let law t body = defs ^ proof t body in
  let ok t body = passed (law t body) "Theorem" in
  let open_ ?(why = "this proof has a gap") t body = rejected (law t body) why in
  (* n / 2 is a whole number where mod(n, 2) is 0. *)
  let halving = "twos => fn(n, if(mod(n, 2) = 1, 0, 1 + twos(n / 2)))\n" in
  let ok_twos t body = passed (halving ^ law t body) "Theorem" in
  ok_twos "Pos" "fn(n, twos(n) = twos(n))";
  ok_twos "Pos" "fn(n, twos(2 * n) = (1 + twos(n)))";
  ok_twos "Pos" "fn(n, twos(n) > -1)";
  ok_twos "Nat" "fn(n, twos((3 * n) + 1) = twos((3 * n) + 1))";
  rejected (halving ^ law "Pos" "fn(n, twos(2 * n) = twos(n))") "the law does not hold for";
  (* twos(0) never ends, and twos(1 / 2) is not known to. *)
  rejected (halving ^ law "Nat" "fn(n, twos(n) = twos(n))") "this proof has a gap";
  rejected (halving ^ law "Number" "fn(n, twos(n) = twos(n))") "this proof has a gap";
  (* That a result is 0 or more is found without a law for it, so a call can
     stand in the argument of another one. *)
  let nested = "bits => fn(n, if(n < 1, 0, mod(n, 2) + bits(div(n, 2))))\nodd_part => fn(n, if(n < 1, 0, if(mod(n, 2) = 0, odd_part(div(n, 2)), n)))\n\
                exact => fn(n, if(n < 1, 0, if(mod(n, 2) = 0, 1 + exact(div(n, 2)), 0)))\ndown => fn(n, if(n < 1, 0, down(n - 1) - 1))\n" in
  let ok_nested s = passed (defs ^ nested ^ s) "Theorem" in
  ok_nested "proof((n => Nat, mod(n, 8) = 5), Nat(bits(n)))";
  ok_nested "proof((n => Pos, mod(n, 2) = 0), exact(n) > 0)";
  ok_nested "proof(n => Nat, (pow2(exact(n)) * odd_part(n)) = n)";
  ok_nested
    "let(positive => proof(n => Nat, Nat(odd_part(bits(div(n, 8))) + bits(div(n, 2)))), \
     same => proof((x => Nat, y => Nat, x = y), exact(x) = exact(y)), \
     sum => fn(n, odd_part(bits(div(n, 8))) + bits(div(n, 2))), \
     proof(n => Nat, exact(sum(n)) = exact(sum(n)), (positive(n), same(sum(n), sum(n)))))";
  (* A call inside a call is followed as far as there is only one way to go. *)
  ok_nested "proof(n => Pos, exact(8 * n) = (3 + exact(n)))";
  ok_nested "proof((n => Nat, mod(n, 4) = 1), exact(n + 1) = 1)";
  ok_nested
    "let(part => fn(n, div(n + 1, pow2(exact(n + 1)))), \
     proof((n => Nat, mod(n, 8) = 5), exact(part(n) + 1) = exact(part(n) + 1)))";
  (* If that is not enough, one more call is looked into, case by case. *)
  ok_nested "proof((n => Nat, mod(n, 2) = 1), (exact(n + 1) = 1) = (mod(n, 4) = 1))";
  ok_nested "proof((n => Nat, mod(n, 8) = 5, exact(n - 5) = 3), mod(n, 16) = 13)";
  rejected (defs ^ nested ^ "proof((n => Nat, mod(n, 8) = 5, exact(n - 5) = 4), mod(n, 16) = 13)") "";
  (* Calls with arguments that have to be equal give the same. *)
  ok_nested "proof((n => Pos, m => Pos, (2 * n) = (3 * m)), exact(2 * n) = exact(3 * m))";
  ok_nested "proof(n => Nat, exact(3 * n) = exact(n))";
  rejected (defs ^ nested ^ "proof((n => Pos, m => Pos, (2 * n) = (3 * m)), exact(2 * n) = exact(6 * m))") "the law does not hold for";
  rejected (defs ^ nested ^ "proof(n => Nat, exact(6 * n) = exact(n))") "the law does not hold for";
  rejected (defs ^ nested ^ "proof(n => Nat, down(n) > -1)") "the law does not hold for";
  rejected ("lost_half => fn(n, lost_half(n / 2) + 1)\n" ^ law "Pos" "fn(n, lost_half(2 * n) = lost_half(2 * n))") "this proof has a gap";
  ok "Nat" "fn(n, (2 * sum_to(n)) = (n * (n + 1)))";
  ok "Nat" "fn(n, (6 * squares(n)) = (n * (n + 1) * ((2 * n) + 1)))";
  ok "Nat" "fn(n, (4 * cubes(n)) = (n * n * (n + 1) * (n + 1)))";
  ok "Nat" "fn(n, fact(n) > 0)";
  ok "Nat" "fn(n, factorial(n) = fact(n))";
  ok "Nat" "fn(n, Integer(fact(n)))";
  ok "Nat" "fn(n, pow2(n) > n)";
  ok "Nat" "fn(n, pow2(n + 1) = (2 * pow2(n)))";
  ok "Pos" "fn(n, not(sum_to(n) < n))";
  ok "Nat" "fn(n, halves(n) = (n / 2))";
  (* With other variables, that may change on the way *)
  ok "×(Number, Nat, Nat)" "fn((x, a, b), pw(x, a + b) = (pw(x, a) * pw(x, b)))";
  ok "×(Number, Number, Nat)" "fn((x, y, n), pw(x * y, n) = (pw(x, n) * pw(y, n)))";
  ok "×(Number, Nat)" "fn((x, n), (geo(x, n) * (x - 1)) = (pw(x, n) - 1))";
  ok "×(Number, Nat)" "fn((a, n), acc(a, n) = (a + sum_to(n)))";
  ok "×(Number, Nat)" "fn((a, n), acc(a, n) = (a + acc(0, n)))";
  (* It uses the law for every smaller number, not only for n - 1. *)
  ok "Nat" "fn(n, digits(n) = n)";
  ok "Nat" "fn(n, even(n) = (mod(n, 2) = 0))";
  ok "Nat" "fn(n, not(fib(n) < 0))";
  (* A wrong law is rejected only with a counterexample. *)
  rejected (law "Nat" "fn(n, (3 * sum_to(n)) = (n * (n + 1)))") "the law does not hold for Number 1";
  rejected (law "Nat" "fn(n, even(n))") "the law does not hold for Number 1";
  open_ "Nat" "fn(n, ≠(pow2(n), 1267650600228229401496703205376))"
    ~why:"induction on n: proven for n = 0, but not the step from n - 1 to n";
  (* True, but it takes another law first. *)
  open_ "Nat" "fn(n, cubes(n) = (sum_to(n) * sum_to(n)))" ~why:"induction on n";
  open_ "Nat" "fn(n, acc(0, n) = sum_to(n))" ~why:"induction on n";
  (* There is no lowest number. *)
  open_ "Integer" "fn(n, (2 * sum_to(n)) = (n * (n + 1)))";
  open_ "Number" "fn(n, (2 * sum_to(n)) = (n * (n + 1)))";
  (* What has no result, or none for some n, proves nothing. *)
  open_ "Nat" "fn(n, lost(n) = (lost(n) + 1))";
  open_ "Nat" "fn(n, hole(n) = hole(n))";
  open_ "Nat" "fn(n, or(hole(n) = 0, true))";
  let v = verdict_of (prelude ^ "\n" ^ law "{0, 2, 4}" "fn(n, jump(n) = 0)") in
  check "recursion that ends for these numbers" (v = Passed) (fun () -> shown v);
  (* Generated: what is proven holds for the first numbers. *)
  Random.init 57;
  let pick l = List.nth l (Random.int (List.length l)) in
  let small () = string_of_int (Random.int 4 - 1) in
  let step () =
    pick
      [ "f(n - 1) + n"; "2 * f(n - 1)"; "f(n - 1) + 1"; "f(n - 1) + (n * n)"; "n * f(n - 1)"; "f(n - 1) - n"; "0 - f(n - 1)";
        "f(div(n, 2)) + 1"; "f(div(n, 2)) + mod(n, 2)"; "f(n - 1) + (2 * n) + 1"; "abs(f(n - 1) - 1)";
        "if(f(n - 1) > n, 0, f(n - 1) + 1)"; "f(n - 1) + (1 / 2)"; "f(n - 1) * f(n - 1)" ]
  in
  let law () =
    let c = small () and d = small () in
    pick
      [ p "f(n) = ((%s * n) + %s)" c d; p "f(n) > (%s * n)" c; p "not(f(n) < %s)" c; "(2 * f(n)) = (n * (n + 1))";
        p "f(n) = (n * n * %s)" c; "Integer(f(n))"; p "or(n = 0, f(n) > %s)" c; "f(n) = f(n + 1)"; "not(f(n + 1) < f(n))";
        p "f(n) = ((n * n) + (%s * n) + %s)" c d; p "f(n) < (n + %s)" c; "f(n) = mod(n, 2)" ]
  in
  let proven = ref 0 and refuted = ref 0 in
  for _ = 1 to 400 do
    let low = Random.int 2 in
    let f = p "f => fn(n, if(n = %d, %s, %s))" low (small ()) (step ()) and body = law () in
    let src = p "%s\nL => fn(n, %s)\nproof(x => fn(n, and(Integer(n), not(n < %d))), L(x))" f body low in
    match verdict_of src with
    | Passed ->
      incr proven;
      let session = Interp.session (Interp.create (fst (recorder []))) in
      let all = String.concat ", " (List.init 12 (fun i -> p "L(%d)" (i + low))) in
      let r = Result.map (String.concat "\n") (Interp.eval_source session (p "%s\nL => fn(n, %s)\nand(%s)" f body all)) in
      check ("proven: " ^ src) (r = Ok "true") (fun () -> match r with Ok s | Error s -> s)
    | Rejected i when not (is_gap i) -> incr refuted
    | Rejected _ | Warned _ -> ()
  done;
  check "generated laws with recursion" (!proven > 40 && !refuted > 80) (fun () ->
      p "%d proven, %d refuted" !proven !refuted)

(* Laws about lists of any length, by induction on the length. *)
let list_induction () =
  let p = Printf.sprintf in
  let defs =
    "Nat => fn(n, and(Integer(n), not(n < 0)))\nNums => List(Number)\nTwo => ×(List(Number), List(Number))\n\
     size => fn(xs, if(xs = [], 0, 1 + size(tail(xs))))\n\
     app => fn((xs, ys), if(xs = [], ys, [head(xs)] ++ app(tail(xs), ys)))\n\
     rev => fn(xs, if(xs = [], [], rev(tail(xs)) ++ [head(xs)]))\n\
     onto => fn((xs, done), if(xs = [], done, onto(tail(xs), [head(xs)] ++ done)))\n\
     total => fn(xs, if(xs = [], 0, head(xs) + total(tail(xs))))\n\
     map2 => fn((f, xs), if(xs = [], [], [f(head(xs))] ++ map2(f, tail(xs))))\n\
     fmap => fn(f, fn(xs, if(xs = [], [], [f(head(xs))] ++ fmap(f)(tail(xs)))))\n\
     up_to => fn(n, if(n = 0, [], up_to(n - 1) ++ [n]))\n\
     copies => fn((n, x), if(n = 0, [], [x] ++ copies(n - 1, x)))\n\
     sum_to => fn(n, if(n = 0, 0, n + sum_to(n - 1)))\n\
     evens => fn(xs, if(xs = [], true, and(mod(head(xs), 2) = 0, evens(tail(xs)))))\n\
     zip2 => fn((xs, ys), if(or(xs = [], ys = []), [], [(head(xs), head(ys))] ++ zip2(tail(xs), tail(ys))))\n\
     lost => fn(xs, lost(xs) ++ [1])\nhole => fn(xs, if(xs = [], 0, (1 / head(xs)) + hole(tail(xs))))\n\
     twice => fn(f, fn(xs, if(xs = [], [], [f(head(xs)), f(head(xs))] ++ twice(f)(tail(xs)))))\n\
     same => fn(xs, if(xs = [], [], [head(xs)] ++ same(tail(xs))))\n"
  in
  let law t body = defs ^ proof t body in
  let ok t body = passed (law t body) "Theorem" in
  let open_ ?(why = "this proof has a gap") t body = rejected (law t body) why in
  ok "Nums" "fn(xs, size(xs) = len(xs))";
  ok "Two" "fn((xs, ys), app(xs, ys) = (xs ++ ys))";
  ok "Two" "fn((xs, ys), size(xs ++ ys) = (size(xs) + size(ys)))";
  ok "Two" "fn((xs, ys), rev(xs ++ ys) = (rev(ys) ++ rev(xs)))";
  ok "×(Nums, Number)" "fn((xs, a), rev(xs ++ [a]) = ([a] ++ rev(xs)))";
  ok "Nums" "fn(xs, len(rev(xs)) = len(xs))";
  ok "String" "fn(s, len(rev(s)) = len(s))";
  ok "Nums" "fn(xs, same(xs) = xs)";
  ok "Two" "fn((xs, ys), not(len(zip2(xs, ys)) > len(xs)))";
  ok "List(Nat)" "fn(xs, not(total(xs) < 0))";
  (* The other list changes on the way. *)
  ok "Two" "fn((xs, ys), onto(xs, ys) = (rev(xs) ++ ys))";
  (* Built-in functions that go through a list *)
  ok "Nums" "fn(xs, total(xs) = fold(+, 0, xs))";
  ok "Two" "fn((xs, ys), fold(+, 0, xs ++ ys) = (fold(+, 0, xs) + fold(+, 0, ys)))";
  ok "Two" "fn((xs, ys), fold(*, 1, xs ++ ys) = (fold(*, 1, xs) * fold(*, 1, ys)))";
  ok "×(Number, Nums)" "fn((a, xs), fold(fn((n, x), n + 1), a, xs) = (a + len(xs)))";
  ok "Nums" "fn(xs, lmap(id, xs) = xs)";
  ok "Nums" "fn(xs, len(lmap(fn(x, x > 1), xs)) = len(xs))";
  ok "Nums" "fn(xs, lmap(fn(x, x + 1), lmap(fn(x, 2 * x), xs)) = lmap(fn(x, (2 * x) + 1), xs))";
  ok "Two" "fn((xs, ys), lmap(fn(x, 2 * x), xs ++ ys) = (lmap(fn(x, 2 * x), xs) ++ lmap(fn(x, 2 * x), ys)))";
  ok "×(Number, Nums)" "fn((k, xs), fold(+, 0, lmap(fn(x, k * x), xs)) = (k * fold(+, 0, xs)))";
  ok "×(Number, Nums)" "fn((k, xs), map2(fn(x, k * x), xs) = lmap(fn(x, x * k), xs))";
  ok "Nums" "fn(xs, not(len(filter(fn(x, x > 0), xs)) > len(xs)))";
  ok "Nums" "fn(xs, fold(+, 0, filter(fn(x, x > 0), xs)) > -1)";
  ok "List(Integer)" "fn(xs, evens(lmap(fn(x, 2 * x), xs)))";
  ok "List(List(Number))" "fn(xs, len(fold(cat, [], xs)) = fold(+, 0, lmap(len, xs)))";
  (* A list made from a number *)
  ok "Nat" "fn(n, len(up_to(n)) = n)";
  ok "Nat" "fn(n, fold(+, 0, up_to(n)) = sum_to(n))";
  ok "×(Nat, Number)" "fn((n, x), total(copies(n, x)) = (n * x))";
  (* A wrong law is rejected only with a counterexample. *)
  rejected (law "Nums" "fn(xs, rev(xs) = xs)") "the law does not hold for List [1, 2]";
  rejected (law "Two" "fn((xs, ys), rev(xs ++ ys) = (rev(xs) ++ rev(ys)))") "the law does not hold for tuple ([0], [1])";
  rejected (law "Nums" "fn(xs, not(total(xs) < 0))") "the law does not hold for List [-1]";
  (* True, but it takes another law first. *)
  open_ "Nums" "fn(xs, rev(rev(xs)) = xs)"
    ~why:"induction on xs: proven for xs = [], but not the step to one more element";
  open_ "String" "fn(s, rev(s) = onto(s, []))" ~why:"induction on s: proven for s = []";
  open_ "Nums" "fn(xs, fold(fn((n, x), n + 1), 0, xs) = len(xs))" ~why:"induction on xs";
  (* What has no result, or none for some lists, proves nothing. *)
  open_ "Nums" "fn(xs, lost(xs) = (lost(xs) ++ [1]))";
  open_ "Nums" "fn(xs, hole(xs) = hole(xs))";
  open_ "Nums" "fn(xs, or(hole(xs) = 0, true))";
  open_ "Nums" "fn(xs, len(lmap(fn(x, 1 / x), xs)) = len(xs))";
  open_ "Nums" "fn(xs, len(filter(fn(x, (1 / x) > 0), xs)) < (len(xs) + 1))";
  open_ "Nums" "fn(xs, or(fold(fn((a, x), a / x), 1, xs) = 0, true))";
  (* `=` may not compare the elements. *)
  open_ "List(fn(x, true))" "fn(xs, lmap(id, xs) = xs)";
  (* For all types: a recursive function that does what lmap does is lmap. *)
  passed (defs ^ "claim(Functor(Axm, Axm, List, fmap))") "";
  passed (defs ^ "claim(Functor(Axm, Axm, List, fn(f, fn(xs, map2(f, xs)))))") "";
  passed (defs ^ "claim(NatTrans(Axm, Axm, (List, fmap), (List, fn(f, fn(xs, lmap(f, xs)))), fn(a, id)))") "";
  passed (defs ^ "claim(NatTrans(Axm, Axm, (List, fmap), (List, fmap), fn(a, same)))") "";
  rejected (defs ^ "claim(Functor(Axm, Axm, List, twice))") "fmap does not keep the identity";
  rejected (defs ^ "claim(NatTrans(Axm, Axm, (List, fmap), (List, fmap), fn(a, rev)))") "naturality";
  (* Generated: what is proven holds for the lists that are tried here. *)
  Random.init 59;
  let pick l = List.nth l (Random.int (List.length l)) in
  let small () = string_of_int (Random.int 4 - 1) in
  let number_step () =
    pick
      [ "head(xs) + f(tail(xs))"; "f(tail(xs)) + 1"; "2 * f(tail(xs))"; "(head(xs) * head(xs)) + f(tail(xs))";
        "f(tail(xs)) - head(xs)"; "0 - f(tail(xs))"; "if(head(xs) > 0, 1 + f(tail(xs)), f(tail(xs)))";
        "head(xs)"; "if(tail(xs) = [], 1, f(tail(tail(xs))))"; "len(xs) + f(tail(xs))"; "head(xs) * f(tail(xs))";
        "abs(f(tail(xs)) - 1)"; "1 / head(xs)" ]
  and list_step () =
    pick
      [ "[head(xs)] ++ f(tail(xs))"; "f(tail(xs)) ++ [head(xs)]"; "[2 * head(xs)] ++ f(tail(xs))"; "f(tail(xs))";
        "[head(xs), head(xs)] ++ f(tail(xs))"; "[0] ++ f(tail(xs))"; "if(head(xs) > 0, [head(xs)] ++ f(tail(xs)), f(tail(xs)))";
        "[len(xs)] ++ f(tail(xs))"; "[head(xs)] ++ f(f(tail(xs)))"; "tail(xs)"; "tail(f(tail(xs)))";
        "lmap(fn(x, x + 1), f(tail(xs)))"; "f(tail(xs)) ++ f(tail(xs))" ]
  in
  let number_law () =
    let c = small () and d = small () in
    pick
      [ "f(xs ++ ys) = (f(xs) + f(ys))"; "f(xs) = fold(+, 0, xs)"; p "f(xs) = ((%s * len(xs)) + %s)" c d;
        p "f(xs) > %s" c; "f(xs ++ ys) = f(ys ++ xs)"; p "f([%s] ++ xs) = (f(xs) + %s)" c d; "not(f(xs) > len(xs))";
        "f(lmap(fn(x, 2 * x), xs)) = (2 * f(xs))"; "f(xs) = f(xs ++ [0])"; "f(xs) = f(filter(fn(x, x > 0), xs))";
        "f(xs) = fold(fn((a, x), a + x), 0, xs)"; "f(xs ++ [a]) = (f(xs) + a)"; "f(xs) = f(lmap(id, xs))" ]
  and list_law () =
    let c = small () in
    pick
      [ "f(xs ++ ys) = (f(xs) ++ f(ys))"; "f(xs ++ ys) = (f(ys) ++ f(xs))"; "f(xs) = xs"; "len(f(xs)) = len(xs)";
        "not(len(f(xs)) > len(xs))"; p "len(f(xs)) = (%s * len(xs))" c; "f(xs) = lmap(fn(x, 2 * x), xs)";
        "f(f(xs)) = f(xs)"; "f(xs) = filter(fn(x, x > 0), xs)"; "fold(+, 0, f(xs)) = fold(+, 0, xs)";
        "f(xs ++ [a]) = ([a] ++ f(xs))"; "f(lmap(fn(x, 3 * x), xs)) = lmap(fn(x, 3 * x), f(xs))"; "f(xs) = []";
        p "f([a] ++ xs) = ([%s * a] ++ f(xs))" c ]
  in
  let words = [ "[]"; "[0]"; "[1]"; "[0, 1]"; "[1, 1]"; "[2, 0, 1]"; "[1(/, 2), 3, 0, 0]"; "[-1, 2, -3, 1, 5]" ] in
  let values =
    List.concat_map
      (fun x -> List.concat_map (fun y -> List.map (fun a -> p "L(%s, %s, %s)" x y a) [ "0"; "3" ]) words) words
  in
  let proven = ref 0 and refuted = ref 0 in
  for _ = 1 to 400 do
    let f, body =
      if Random.bool () then (p "f => fn(xs, if(xs = [], %s, %s))" (pick [ "0"; "0"; "1"; small () ]) (number_step ()), number_law ())
      else (p "f => fn(xs, if(xs = [], %s, %s))" (pick [ "[]"; "[]"; "[]"; "[1]" ]) (list_step ()), list_law ())
    in
    let src = p "%s\nL => fn((xs, ys, a), %s)\nproof(x => ×(List(Number), List(Number), Number), L(x))" f body in
    match verdict_of src with
    | Passed ->
      incr proven;
      let session = Interp.session (Interp.create (fst (recorder []))) in
      let r =
        Result.map (String.concat "\n")
          (Interp.eval_source session (p "%s\nL => fn((xs, ys, a), %s)\nand(%s)" f body (String.concat ", " values)))
      in
      check ("proven: " ^ src) (r = Ok "true") (fun () -> match r with Ok s | Error s -> s)
    | Rejected i when not (is_gap i) -> incr refuted
    | Rejected _ | Warned _ -> ()
  done;
  check "generated laws about recursion over lists" (!proven > 40 && !refuted > 80) (fun () ->
      p "%d proven, %d refuted" !proven !refuted)

(* S / r, class and lift. *)
let quotients () =
  let clock body =
    "cong => fn(n, fn((x, y), mod(x - y, n) = 0))\nZ12 => Integer / cong(12)\nhour => class(Z12)\n\
     plus => lift(×(Z12, Z12), fn((a, b), hour(a + b)))\ntimes => lift(×(Z12, Z12), fn((a, b), hour(a * b)))\n" ^ body
  in
  let ok body = passed (clock body) and no body = rejected (clock body) in
  ok "(hour(17) = hour(5), hour(17) = hour(6), hour(-7) = hour(5))" "(true, false, true)";
  ok "((hour(9) plus hour(5)) = hour(2), (hour(9) times hour(5)) = hour(9))" "(true, true)";
  ok "(hour(5)(17), hour(5)(6), hour(5)(\"a\"), hour(5)(1 / 2), hour(5)(hour(5)))" "(true, false, false, false, false)";
  ok "(Z12(hour(3)), Z12(5), Z12(neg), Z12(class(Integer / cong(6))(3)))" "(true, false, false, false)";
  (* Three ways to write it, also with a relation that is written in another way *)
  ok "and(Z12 = quotient(Integer, cong(12)), Z12 = /(Integer, cong(12)), Z12 = (Integer / fn((x, y), mod(y - x, 12) = 0)))"
    "true";
  ok "[Z12 = (Integer / cong(6)), Z12 = Integer, Integer = Z12, Z12 = ({1} / =)]" "[false, false, false, false]";
  ok "class(Integer / fn((x, y), mod(y - x, 12) = 0))(3) = hour(15)" "true";
  ok "class(Integer / cong(6))(3) = hour(3)" "false";
  (* A class is no other value. *)
  ok "(hour(5) = 5, hour(5) = cong(12), hour(5) = fn(x, and(Integer(x), cong(12)(5, x))), hour(5) = map(5 => true), hour ≠ hour(5))"
    "(false, false, false, false, true)";
  ok "((hour(1), [hour(2)]) = (hour(13), [hour(14)]), just(hour(1)) = just(hour(13)))" "(true, true)";
  (* Keys *)
  ok "map(hour(5) => \"five\", hour(3) => \"three\", _ => \"?\")(hour(17))" "\"five\"";
  ok "let(m => map(hour(5) => 1, 5 => 2, _ => 3), (m(hour(17)), m(5), m(hour(4)), m(17), m(neg)))" "(1, 2, 3, 3, 3)";
  ok "({hour(1), hour(2)} = {hour(14), hour(13)}, {hour(1)}(hour(13)), {hour(1)}(hour(2)), {hour(1)}(1))" "(true, true, false, false)";
  ok "map((hour(1), 2) => 3)(hour(13), 2)" "3";
  no "map(hour(5) => 1, hour(17) => 2)" "is bound twice in one map";
  no "map(hour(5) => 1)(hour(6))" "is not in the domain of the map";
  rejected "map(fn(x, x) => 1)" "function fn(x, ...) cannot be a map key";
  (* A set of classes is a type. *)
  ok "(has({hour(1)}, hour(13)), has({hour(1)}, hour(2)), has({hour(1), 5}, 5), has({hour(1)}, 1), has({(hour(1), 2)}, (hour(13), 2)))"
    "(true, false, true, false, true)";
  ok "(sub({hour(1), hour(2)}, Z12), sub({hour(1), 2}, Z12), sub(Z12, {hour(1)}), has(diff(Z12, {hour(0)}), hour(12)))"
    "(true, false, false, false)";
  no "has({hour(1), neg}, 1)" "cannot be a map key";
  (* The member stays inside. *)
  no "show(hour(5))" "`show` expects a number";
  no "hour(5) + 1" "`+` expects Number";
  no "hour(\"a\")" "is not in the domain Integer";
  no "hour(1 / 2)" "is not in the domain Integer";
  no "3 plus hour(4)" "is not in the domain";
  no "hour(3) plus class(Integer / cong(6))(4)" "is not in the domain";
  (* The duty of the relation *)
  rejected "Number / <" "is not in the domain Equivalence: it is not reflexive for";
  rejected "Number / fn((x, y), not(x > y))" "it is not symmetric for";
  rejected "quotient(Number, fn((x, y), abs(x - y) < 1))" "it is not transitive for";
  rejected "Number / 5" "`quotient` expects a relation, got Number 5";
  rejected "5 / Number" "`/` expects Number, got function Number";
  rejected "class(Number)" "`class` expects a quotient, got function Number";
  let ratio r body =
    "Pairs => ×(Integer, fn(n, and(Integer(n), n > 0)))\nRatio => Pairs / fn((p, q), let((a, b) => p, (c, d) => q, " ^ r
    ^ "))\nratio => class(Ratio)\nvalue => lift(Ratio, fn((a, b), a / b))\n" ^ body
  in
  passed (ratio "(a * d) = (b * c)" "(ratio(2, 4) = ratio(1, 2), value(ratio(2, 4)))") "(true, 1/2)";
  passed (ratio "(a / b) = (c / d)" "(ratio(2, 4) = ratio(1, 2), value(ratio(2, 4)))") "(true, 1/2)";
  (* The duty of the function *)
  ok "lift(Z12, fn(x, mod(x, 4)))(hour(23))" "3";
  no "lift(Z12, fn(x, mod(x, 5)))" "stand for the same argument, but this function gives different results for them";
  no "lift(Z12, id)" "different results";
  no "lift(×(Z12, Z12), fn((a, b), div(a + b, 12)))" "different results";
  ok "lift(×(Z12, Number), fn((a, n), (hour(a), n)))(hour(13), 5) = (hour(1), 5)" "true";
  no "lift(×(Z12, Number), fn((a, n), a + n))" "different results";
  ok "lift(×(×(Z12, Z12), Z12), fn((p, c), hour(fst(p) + snd(p) + c)))((hour(1), hour(2)), hour(9)) = hour(0)" "true";
  ok "lift(Z12, class(Integer / cong(4)))(hour(23)) = class(Integer / cong(4))(3)" "true";
  no "lift(Z12, class(Integer / cong(5)))" "different results";
  ok "lift(Z12, fn(x, hour(x) plus hour(1)))(hour(12)) = hour(1)" "true";
  no "lift(Integer, neg)" "`lift` expects a quotient, or a product with a quotient in it, got function Integer";
  no "lift(Z12, 5)" "`lift` expects a function, got Number 5";
  (* It is wrong, but that is not found. *)
  let first body = rejected (ratio "(a / b) = (c / d)" body) "`lift`: it is not proven that this function gives the same result" in
  first "let(up => lift(Ratio, fst), (up(ratio(2, 4)), up(ratio(1, 2))))";
  no "lift(Z12, fn(x, let(f => fn(n, if(n = 0, 0, f(n - 1))), f(abs(x)))))(hour(3))" "`lift`: it is not proven";
  (* Finite sets *)
  passed "Q => {0, 1, 2, 3} / fn((x, y), mod(x - y, 2) = 0)\n\n(class(Q)(0) = class(Q)(2), lift(Q, fn(x, (x * 2) - (x * 2)))(class(Q)(3)))"
    "(true, 0)";
  rejected "Q => {0, 1, 2, 3} / fn((x, y), mod(x - y, 2) = 0)\nlift(Q, id)" "0 and 2 stand for the same argument";
  (* A quotient of a quotient *)
  ok "let(q => class(Z12 / fn((a, b), a = b)), q(hour(1)) = q(hour(13)))" "true";
  no "Z12 / fn((a, b), or(a = b, a = hour(0), b = hour(0)))" "it is not transitive for tuple (class(";
  (* Laws about all classes *)
  ok "Ring(Z12, plus, hour(0), times, hour(1))" "true";
  ok "[Group(Z12, times, hour(1)), Field(Z12, plus, hour(0), times, hour(1)), Monoid(Z12, plus, hour(1)), Group({hour(0), hour(4), hour(8)}, plus, hour(0)), Group({hour(0), hour(4)}, plus, hour(0))]"
    "[false, false, false, true, false]";
  (* Only a function that is written with fn can be claimed, as for other operations. *)
  ok "let(also => fn((g, h), g plus h), claim(Semigroup(Z12, also), (hour(5) also hour(6) also hour(7)) = hour(6)))" "true";
  ok "proof(c => diff(Z12, {hour(0)}), c ≠ hour(12))" "Theorem";
  no "proof(c => diff(Z12, {hour(0)}), c ≠ hour(1))" "the law does not hold for class(";
  no "proof(c => inter(Z12, fn(c, (c plus c) = hour(0))), c = hour(0))" "the law does not hold for class(";
  ok "proof((c => Z12, n => Number), (c, n + 0) = (c plus hour(12), n))" "Theorem";
  no "proof((c => Z12, n => Number), (c, n) = (c, n + 1))" "the law does not hold for tuple (class(";
  ok "[sub(Z12, Integer), sub(Z12, Z12), functions(Z12, Z12)(fn(c, c plus hour(1))), functions(Z12, Integer)(fn(c, c))]"
    "[false, true, true, false]";
  ok "[iso(Z12, Z12, fn(c, c plus hour(1)), fn(c, c plus hour(11))), injective(Z12, Z12, fn(c, c times hour(5))), injective(Z12, Z12, fn(c, c times hour(4)))]"
    "[true, true, false]";
  (* Inverses *)
  ok "let(i => inverse(Z12, plus, hour(0)), (i(hour(3)) = hour(9), i(hour(0)) = hour(0)))" "(true, true)";
  no "inverse(Z12, plus, hour(0))(3)" "is not in the domain";
  no "inverse(Z12, times, hour(1))" "is not in the domain Group";
  ok "proof(c => Z12, (c plus inverse(Z12, plus, hour(0))(c)) = hour(0))" "Theorem";
  ok "let(W => ×(Z12, Integer), f => fn((p, q), (fst(p) plus fst(q), snd(p) + snd(q))), \
      (Group(W, f, (hour(0), 0)), inverse(W, f, (hour(0), 0))(hour(3), 4) = (hour(9), -4)))" "(true, true)";
  passed (clock "async(read(\"in\"), fn(s, log(show(inverse(Z12, plus, hour(0))(hour(len(s))) = hour(8)))))") "";
  let mod5 body =
    "Q => {0, 1, 2, 3, 4} / fn((x, y), mod(x - y, 5) = 0)\nc => class(Q)\nadd => lift(×(Q, Q), fn((a, b), c(mod(a + b, 5))))\n\
     mul => lift(×(Q, Q), fn((a, b), c(mod(a * b, 5))))\n" ^ body
  in
  passed (mod5 "Field(Q, add, c(0), mul, c(1))") "true";
  passed (mod5 "inverse(diff(Q, {(c(0))}), mul, c(1))(c(3)) = c(2)") "true";
  (* Turns modulo a whole turn: Number / Integer *)
  passed "R => Number / fn((a, b), Integer(a - b))\nt => class(R)\nadd => lift(×(R, R), fn((a, b), t(a + b)))\n[Abelian(R, add, t(0)), (t(1 / 2) add t(1 / 2)) = t(0)]"
    "[true, true]";
  passed "R => Number / fn((a, b), Integer(a - b))\nt => class(R)\nadd => lift(×(R, R), fn((a, b), t(a + b)))\ninverse(R, add, t(0))(t(1 / 3)) = t(2 / 3)" "true";
  (* It is wrong, but that is not found. *)
  rejected "R => Number / fn((a, b), Integer(a - b))\nt => class(R)\nlift(×(R, R), fn((a, b), t(a * b)))(t(0), t(1 / 2)) = t(0)" "it is not proven that this function";
  (* Laws about members *)
  ok "proof(x => Integer, hour(x) = hour(x + 12))" "Theorem";
  no "proof(x => Integer, hour(x) = hour(x + 6))" "the law does not hold for";
  ok "proof(x => Integer, and(Z12(hour(x)), hour(x)(x), hour(x) ≠ 5))" "Theorem";
  ok "proof((x => Integer, y => Integer), (hour(x) plus hour(y)) = (hour(y) plus hour(x)))" "Theorem";
  ok "(sub(hour(3), Integer), functions(Integer, Z12)(hour))" "(true, true)";
  (* With conditions, and with steps *)
  ok "proof((x => Z12, x = hour(3)), (x plus x) = hour(6))" "Theorem";
  no "proof((x => Z12, x = hour(3)), (x plus x) = hour(7))" "(3)";
  ok "proof(x => Z12, (x plus (x plus hour(0))) = (x plus x), (x plus hour(0)) = x)" "Theorem";
  no "proof(x => Z12, (x plus hour(0)) = x, x = hour(0))" "the claim at ";
  (* In functions, with values that are not known *)
  passed "f => fn((x, y), 1 + (x / y))\nf(6, 3)" "3";
  passed "f => fn((s, r), s / r)\nclass(f(Integer, fn((x, y), true)))(4)(7)" "true";
  passed "f => fn((s, r, x, y), let(q => class(s / r), q(x) = q(y)))\nf(Integer, fn((x, y), true), 4, 7)" "true";
  let sum n = Printf.sprintf "sum_to => fn((n, acc), if(n = 0, acc, sum_to(n - 1, acc plus hour(n))))\nsum_to(%d, hour(0)) = hour(%d)" n (n * (n + 1) / 2) in
  ok (sum 20) "true";
  ok (sum 200) "true";
  passed (clock "async(read(\"in\"), fn(s, log(show(hour(len(s)) = hour(4)))))") "";
  passed (clock "async(read(\"in\"), fn(s, log(show(map(hour(len(s)) => 1, _ => 2)(hour(4))))))") "";
  (* lift(Integer / cong(n), fn(x, k x mod m)) is right only if m divides k n. *)
  for n = 2 to 9 do
    for m = 2 to 9 do
      let k = 1 + Random.int 5 in
      let src = Printf.sprintf "lift(Integer / cong(%d), fn(x, mod(%d * x, %d)))(class(Integer / cong(%d))(1))" n k m n in
      if k * n mod m = 0 then ok src (string_of_int (k mod m)) else no src "different results"
    done
  done;
  (* a c + b = d c + e for all classes c modulo n, if n divides a - d and b - e *)
  let decided = ref 0 in
  for _ = 1 to 60 do
    let n = 2 + Random.int 6 and r () = Random.int 9 - 4 in
    let a = r () and b = r () in
    let d = if Random.bool () then a + (n * (Random.int 3 - 1)) else r () in
    let e = if Random.bool () then b + (n * (Random.int 3 - 1)) else r () in
    let src =
      Printf.sprintf
        "cong => fn(n, fn((x, y), mod(x - y, n) = 0))\nQ => Integer / cong(%d)\nc => class(Q)\nadd => lift(×(Q, Q), fn((a, b), c(a + b)))\n\
         mul => lift(×(Q, Q), fn((a, b), c(a * b)))\nclaim(proof(x => Q, ((c(%d) mul x) add c(%d)) = ((c(%d) mul x) add c(%d))), 1)"
        n a b d e
    in
    let holds = (a - d) mod n = 0 && (b - e) mod n = 0 in
    let v, _, _ = both (prelude ^ "\n" ^ src) in
    (match v with Rejected i when is_gap i -> () | Warned _ -> () | _ -> incr decided);
    check ("a law about classes: " ^ src) (match v with Passed -> holds | Rejected _ -> not holds | Warned _ -> true) (fun () -> shown v)
  done;
  check "laws about classes are decided" (!decided = 60) (fun () -> string_of_int !decided)

(* Equations between products, and what follows from them *)
let products () =
  let law vars given body =
    let vars = List.map (fun x -> x ^ " => Number") (split_at_commas vars) in
    Printf.sprintf "proof((%s), %s)" (String.concat ", " (vars @ given)) body
  in
  let ok vars given body = passed (law vars given body) "Theorem"
  and no vars given body = rejected (law vars given body) "the law does not hold for" in
  ok "a, b, c" [ "a ≠ 0"; "(a * b) = (a * c)" ] "b = c";
  no "a, b, c" [ "(a * b) = (a * c)" ] "b = c";
  ok "a, b, c, d, x, y" [ "d ≠ 0"; "(a * d) = (b * c)"; "(c * y) = (d * x)" ] "(a * y) = (b * x)";
  no "a, b, c, d, x, y" [ "(a * d) = (b * c)"; "(c * y) = (d * x)" ] "(a * y) = (b * x)";
  ok "x, y" [ "(x * y) = 1" ] "(x * x * y * y) = 1";
  ok "x, y" [ "(x * y) = 1" ] "x ≠ 0";
  (* Of real numbers: a sum of squares is 0 only if each is. *)
  ok "a, b, x" [ "a ≠ 0"; "(((a * a) + (b * b)) * x) = 0" ] "x = 0";
  (* Points of the projective line *)
  let two = "Two => fn(v, and(×(Number, Number)(v), v ≠ (0, 0)))\nray => fn((v, w), (fst(v) * snd(w)) = (snd(v) * fst(w)))\n" in
  passed (two ^ "claim(Equivalence(Two, ray), 1)") "1";
  rejected (two ^ "claim(Equivalence(×(Number, Number), ray), 1)") "it is not transitive for";
  (* The field of the fractions, made from pairs of whole numbers *)
  let ratio ?(below = "n ≠ 0") ?(product = "ratio(a * c, b * d)") body =
    Printf.sprintf
      "Pairs => ×(Integer, fn(n, and(Integer(n), %s)))\nRatio => Pairs / fn((p, q), (fst(p) * snd(q)) = (snd(p) * fst(q)))\nratio => class(Ratio)\n\
       plus => lift(×(Ratio, Ratio), fn((p, q), let((a, b) => p, (c, d) => q, ratio((a * d) + (b * c), b * d))))\n\
       times => lift(×(Ratio, Ratio), fn((p, q), let((a, b) => p, (c, d) => q, %s)))\nzero => ratio(0, 1)\none => ratio(1, 1)\n%s"
      below product body
  in
  List.iter
    (fun below ->
      let ok body v = passed (ratio ~below body) v in
      ok "claim(Field(Ratio, plus, zero, times, one), 1)" "1";
      ok "claim(Group(diff(Ratio, {zero}), times, one), 1)" "1";
      ok "((ratio(1, 2) plus ratio(1, 3)) = ratio(5, 6), (ratio(2, 3) times ratio(3, 4)) = ratio(1, 2))" "(true, true)";
      ok "(inverse(Ratio, plus, zero)(ratio(1, 2)) = ratio(-1, 2), inverse(diff(Ratio, {zero}), times, one)(ratio(3, 4)) = ratio(4, 3))"
        "(true, true)")
    [ "n ≠ 0"; "n > 0" ];
  rejected (ratio "claim(Group(Ratio, times, one), 1)") "the claim Group is false: there is no inverse for";
  rejected (ratio ~product:"ratio(a * c, 2 * b * d)" "claim(Monoid(Ratio, times, one), 1)") "the identity is not neutral";
  (* It is not found that this one is wrong. *)
  rejected (ratio ~product:"ratio(a + c, b * d)" "1") "it is not proven that this function gives the same result";
  rejected (ratio "lift(Ratio, fn((a, b), a + b))") "different results";
  (* The solution has to be made of members: 1 / 3 is no whole number. *)
  let whole body =
    "W => ×(Integer, Integer) / fn((p, q), fst(p) = fst(q))\nc => class(W)\n\
     times => lift(×(W, W), fn((p, q), c(fst(p) * fst(q), 0)))\n" ^ body
  in
  passed (whole "claim(Monoid(W, times, c(1, 0)), 1)") "1";
  rejected (whole "claim(Group(diff(W, {c(0, 0)}), times, c(1, 0)), 1)") "there is no inverse for";
  (* What is proven holds for all small numbers. *)
  let names = [ "a"; "b"; "c"; "d" ] in
  let one_of xs = List.nth xs (Random.int (List.length xs)) in
  let proven = ref 0 in
  for _ = 1 to 150 do
    let product () = [ Random.int 4; Random.int 4 ] in
    let side () = (one_of [ 1; 1; 2; -1 ], product ()) in
    let equation () = (side (), side ()) in
    let given = [ equation (); equation () ] and apart = Random.int 4 and goal = equation () in
    let text (k, vs) = Printf.sprintf "(%d * %s)" k (String.concat " * " (List.map (List.nth names) vs)) in
    let equal_text (l, r) = Printf.sprintf "%s = %s" (text l) (text r) in
    let src = law "a, b, c, d" (Printf.sprintf "%s ≠ 0" (List.nth names apart) :: List.map equal_text given) (equal_text goal) in
    let value xs (k, vs) = List.fold_left (fun p v -> p * List.nth xs v) k vs in
    let holds xs (l, r) = value xs l = value xs r in
    let small = [ -2; -1; 0; 1; 2 ] in
    let all = List.fold_left (fun xss _ -> List.concat_map (fun xs -> List.map (fun x -> x :: xs) small) xss) [ [] ] names in
    let fails xs = List.nth xs apart <> 0 && List.for_all (holds xs) given && not (holds xs goal) in
    let wrong = List.exists fails all in
    let v, _, _ = both (prelude ^ "\n" ^ src) in
    if v = Passed then incr proven;
    check ("products: " ^ src) (match v with Passed -> not wrong | _ -> true) (fun () -> shown v)
  done;
  check "laws about products are proven" (!proven > 10) (fun () -> string_of_int !proven)

(* size(S) *)
let sizes () =
  let ok body n = passed body (string_of_int n) in
  ok "size({})" 0;
  ok "size({1, 2, 3})" 3;
  ok "size(map(1 => true, 2 => false))" 1;
  ok "size(union({1, 2}, {2, 3}))" 3;
  ok "size(×({1, 2, 3}, {true, false}))" 6;
  ok "size(fn(n, and(Integer(n), n > 0, n < 5)))" 4;
  ok "size(functions({1, 2, 3}, {0, 1}))" 8;
  ok "size(functions({}, {0, 1}))" 1;
  ok "size({} / =)" 0;
  (* The name can still be used for something else. *)
  ok "let(size => fn(x, 7), size(3))" 7;
  rejected "size(5)" "`size` expects a type or a set, got Number 5";
  let maybe body =
    let v, interp, _ = both (prelude ^ "\n" ^ body) in
    check ("size: " ^ body)
      (match v, interp with Warned _, Error text -> contains text "it is not seen to be finite" | _ -> false)
      (fun () -> shown v)
  in
  maybe "size(Integer)";
  maybe "size(Number / =)";
  maybe "size(Integer / fn((x, y), abs(x) = abs(y)))";
  (* Classes of finite sets, compared with the classes that are counted here *)
  for _ = 1 to 40 do
    let n = 1 + Random.int 8 and m = 1 + Random.int 6 and k = Random.int 5 in
    let xs = List.init n Fun.id in
    let set = "{" ^ String.concat ", " (List.map string_of_int xs) ^ "}" in
    let expected = List.length (List.sort_uniq compare (List.map (fun x -> k * x mod m) xs)) in
    ok (Printf.sprintf "size(%s / fn((x, y), mod(%d * (x - y), %d) = 0))" set k m) expected
  done;
  (* Of infinite sets *)
  for n = 1 to 12 do
    ok (Printf.sprintf "size(Integer / fn((x, y), mod(x - y, %d) = 0))" n) n
  done;
  ok "size(Number / fn((x, y), (x < 0) = (y < 0)))" 2;
  let three = "Q => Integer / fn((x, y), mod(x - y, 3) = 0)\nc => class(Q)\n" in
  ok (three ^ "size(×(Q, Q))") 9;
  ok (three ^ "size(diff(Q, {c(0)}))") 2;
  ok (three ^ "size({c(0), c(1)})") 2

(* A proven law is known to the proofs after it. *)
let lemmas () =
  let p = Printf.sprintf in
  let defs =
    [ "Nat => fn(n, and(Integer(n), not(n < 0)))"; "Nums => List(Number)"; "Two => ×(List(Number), List(Number))";
      "sum_to => fn(n, if(n = 0, 0, n + sum_to(n - 1)))"; "cubes => fn(n, if(n = 0, 0, (n * n * n) + cubes(n - 1)))";
      "acc => fn((a, n), if(n = 0, a, acc(a + n, n - 1)))"; "pow2 => fn(n, if(n = 0, 1, 2 * pow2(n - 1)))";
      "pw => fn((x, n), if(n = 0, 1, x * pw(x, n - 1)))"; "fib => fn(n, if(n < 2, n, fib(n - 1) + fib(n - 2)))";
      "size => fn(xs, if(xs = [], 0, 1 + size(tail(xs))))"; "rev => fn(xs, if(xs = [], [], rev(tail(xs)) ++ [head(xs)]))";
      "onto => fn((xs, done), if(xs = [], done, onto(tail(xs), [head(xs)] ++ done)))";
      "total => fn(xs, if(xs = [], 0, head(xs) + total(tail(xs))))"; "known => fn(x, or(x = (), Theorem(x)))"; "lost => fn(n, lost(n) + 1)" ]
  in
  let claimed law =
    match split_at_commas law with
    | t :: body -> p "claim(%s)" (proof t (String.concat ", " body))
    | [] -> assert false
  in
  let program ?(last = "1") laws = String.concat "\n" (defs @ List.map claimed laws @ [ last ]) in
  let ok laws = passed (program laws) "1" in
  let open_ ?(why = "this proof has a gap") laws = rejected (program laws) why in
  let sums = "Nat, fn(n, (2 * sum_to(n)) = (n * (n + 1)))"
  and squares = "Nat, fn(n, cubes(n) = (sum_to(n) * sum_to(n)))"
  and reversed = "Two, fn((xs, ys), rev(xs ++ ys) = (rev(ys) ++ rev(xs)))"
  and twice = "Nums, fn(xs, rev(rev(xs)) = xs)" in
  ok [ sums; squares ];
  ok [ reversed; twice ];
  (* The laws before it can be in any order. *)
  let functions = "let(twos => fn(n, if(n < 1, 0, if(mod(n, 2) = 0, 1 + twos(div(n, 2)), 0))), Pos => fn(n, Nat(n) and (n > 0)), " in
  let doubled = "proof(k => Pos, twos(2 * k) = (1 + twos(k)))" and odd = "proof(k => Nat, twos((2 * k) + 1) = 0)"
  and low = "proof(k => Nat, twos(k) > -1)" in
  let with_laws laws law = String.concat "\n" (defs @ [ functions ^ "claim(" ^ String.concat ", " (laws @ [ law; "1))" ]) ]) in
  List.iter
    (fun laws ->
      passed (with_laws laws "proof(k => Nat, twos((12 * k) + 4) = (2 + twos((3 * k) + 1)))") "1")
    [ [ doubled; odd; low ]; [ doubled; low; odd ]; [ odd; doubled; low ]; [ odd; low; doubled ]; [ low; doubled; odd ]; [ low; odd; doubled ] ];
  passed (with_laws [ doubled; low ] "proof((k => Pos, twos(8 * k) = 3), twos(k) = 0)") "1";
  passed (with_laws [ doubled; low ] "proof(q => Nat, twos((24 * q) + 16) > 2)") "1";
  rejected (with_laws [ doubled; low ] "proof((n => Pos, m => Pos), twos(n * m) = (twos(n) + twos(m)))") "all 12 uses of the laws before it were taken";
  (* A Theorem as a step does not count. *)
  let steps = "(double((12 * q) + 8), double((6 * q) + 4), double((3 * q) + 2), low((3 * q) + 2))" in
  passed
    (String.concat "\n"
       (defs @ [ p "%slet(double => %s, low => %s, claim(%s, %s, proof(q => Nat, twos((24 * q) + 16) > 2, %s), 1)))"
                  functions doubled low doubled low steps ]))
    "1";
  (* A law that is more general, for one value of a variable *)
  ok [ "×(Number, Nat), fn((a, n), acc(a, n) = (a + sum_to(n)))"; "Nat, fn(n, acc(0, n) = sum_to(n))" ];
  ok [ "Two, fn((xs, ys), onto(xs, ys) = (rev(xs) ++ ys))"; "Nums, fn(xs, rev(xs) = onto(xs, []))" ];
  ok [ "×(Number, Nums), fn((a, xs), fold(fn((n, x), n + 1), a, xs) = (a + len(xs)))";
       "Nums, fn(xs, fold(fn((n, x), n + 1), 0, xs) = len(xs))" ];
  ok [ "×(Number, Nat, Nat), fn((x, a, b), pw(x, a + b) = (pw(x, a) * pw(x, b)))";
       "×(Number, Nat), fn((x, n), pw(x, 2 * n) = (pw(x, n) * pw(x, n)))" ];
  ok [ "Two, fn((xs, ys), size(xs ++ ys) = (size(xs) + size(ys)))"; "Two, fn((xs, ys), size(xs ++ ys) = size(ys ++ xs))" ];
  ok [ "Two, fn((xs, ys), total(xs ++ ys) = (total(xs) + total(ys)))"; "Nums, fn(xs, total(rev(xs)) = total(xs))" ];
  ok [ reversed; "×(Nums, Nums, Nums), fn((xs, ys, zs), rev(xs ++ ys ++ zs) = (rev(zs) ++ rev(ys) ++ rev(xs)))" ];
  (* More than one law, one after the other *)
  ok [ reversed; twice; "Two, fn((xs, ys), rev(rev(xs) ++ rev(ys)) = (ys ++ xs))" ];
  ok [ "Nat, fn(n, pow2(n) > 0)"; "Nat, fn(n, pow2(n + 1) = (2 * pow2(n)))"; "Nat, fn(n, not(fib(n) < 0))";
       "Nat, fn(n, fib(n) < pow2(n))" ];
  (* A claim about a structure uses them too. *)
  passed (program ~last:"claim(iso(Nums, Nums, rev, rev))\n1" [ reversed; twice ]) "1";
  (* In the other order the first is not proven, and what is not proven is not used. *)
  open_ [ squares; sums ] ~why:"induction on n: proven for n = 0, but not the step from n - 1 to n";
  open_ [ twice; reversed ] ~why:"induction on xs: proven for xs = [], but not the step to one more element";
  open_ [ twice; "Nums, fn(xs, rev(rev(rev(xs))) = rev(xs))" ];
  (* It holds for its own type only, and for what it says only. *)
  open_ [ "{0, 1, 2, 3}, fn(n, (2 * sum_to(n)) = (n * (n + 1)))"; squares ];
  open_ [ "fn(n, and(Integer(n), n > 5)), fn(n, or(false, (2 * sum_to(n)) = (n * (n + 1))))"; squares ];
  open_ [ "Nat, fn(n, or(n > 3, (2 * sum_to(n)) = (n * (n + 1))))"; squares ];
  open_ [ sums; "Integer, fn(n, (2 * sum_to(n)) = (n * (n + 1)))" ];
  (* At n = 0 this asks for sum_to(-1), which has no result. *)
  open_ [ sums; "Nat, fn(n, (2 * sum_to(n - 1)) = (n * (n - 1)))" ];
  open_ [ sums; "Integer, fn(n, sum_to(n) = sum_to(n))" ];
  open_ [ sums; "Integer, fn(n, or(sum_to(n) = 0, true))" ];
  open_ [ sums; "Nat, fn(n, (lost(n) + sum_to(n)) = (lost(n) + 1 + sum_to(n)))" ];
  rejected (program [ reversed; "Two, fn((xs, ys), rev(xs ++ ys) = (rev(xs) ++ rev(ys)))" ])
    "the law does not hold for tuple ([0], [1])";
  (* What is proven where k is 0 does not hold for other k. *)
  let for_zero last =
    String.concat "\n"
      (defs
       @ [ "kept => fn((k, n), if(n = 0, k, kept(k, n - 1)))";
           "g => fn(k, claim(known(if(k = 0, proof(n => Nat, kept(k, n) = 0), ())), \
            claim(known(proof(n => Nat, (kept(k, n) + 0) = 0)), 1)))"; last ])
  in
  passed (for_zero "g(0)") "1";
  rejected (for_zero "g(0) + g(1)") "the law does not hold for Number 0";
  (* Generated: what is proven after other laws holds for the values that are tried here. *)
  Random.init 60;
  let pick l = List.nth l (Random.int (List.length l)) in
  let shuffled l = List.map snd (List.sort compare (List.map (fun x -> (Random.bits (), x)) l)) in
  let numbers =
    ( [ "f(n - 1) + n"; "2 * f(n - 1)"; "f(n - 1) + 1"; "f(n - 1) + (n * n)"; "f(n - 1) - n"; "0 - f(n - 1)";
        "f(n - 1) + g(n)"; "g(n) + f(n - 1)"; "f(n - 1) + (2 * n) + 1"; "abs(f(n - 1) - 1)" ],
      [ "g(n) = (n * n)"; "g(n) = n"; "(2 * g(n)) = (n * (n + 1))"; "(2 * f(n)) = (n * (n + 1))"; "f(n) = g(n)";
        "f(n) = (g(n) * g(n))"; "f(n) = (2 * g(n))"; "not(g(n) < 0)"; "not(f(n) < 0)"; "g(n) > 0"; "not(f(n) < g(n))";
        "f(n + k) = (f(n) + f(k))"; "g(n + k) = (g(n) * g(k))"; "g(2 * n) = (g(n) * g(n))"; "g(n) = g(0)";
        "f(n + k) = f(k + n)"; "(f(n) + g(k)) > -1"; "g(n + 1) > g(n)"; "f(g(n)) = f(n)" ],
      (fun step -> p "fn(n, if(n = 0, %s, %s))" (pick [ "0"; "0"; "1" ]) step),
      "×(Nat, Nat)", "(n, k)",
      List.concat_map (fun n -> List.map (fun k -> p "L((%d, %d))" n k) [ 0; 1; 2; 3 ]) [ 0; 1; 2; 3; 4 ] )
  and lists =
    ( [ "[head(xs)] ++ f(tail(xs))"; "f(tail(xs)) ++ [head(xs)]"; "[2 * head(xs)] ++ f(tail(xs))"; "f(tail(xs))";
        "[head(xs), head(xs)] ++ f(tail(xs))"; "g(tail(xs)) ++ [head(xs)]"; "f(tail(xs)) ++ [2 * head(xs)]" ],
      [ "f(xs ++ ys) = (f(xs) ++ f(ys))"; "f(xs ++ ys) = (f(ys) ++ f(xs))"; "g(xs ++ ys) = (g(xs) ++ g(ys))";
        "g(xs ++ ys) = (g(ys) ++ g(xs))"; "f(f(xs)) = xs"; "g(g(xs)) = xs"; "f(g(xs)) = g(f(xs))"; "f(g(xs)) = xs";
        "len(f(xs)) = len(xs)"; "len(g(f(xs))) = len(xs)"; "f(xs) = g(xs)"; "total(f(xs)) = total(xs)";
        "total(xs ++ ys) = (total(xs) + total(ys))"; "total(f(xs)) = (2 * total(xs))"; "total(g(xs)) = total(f(xs))";
        "f(f(xs) ++ g(ys)) = (g(f(ys)) ++ f(f(xs)))" ],
      (fun step -> p "fn(xs, if(xs = [], [], %s))" step),
      "Two", "(xs, ys)",
      List.concat_map
        (fun x -> List.map (fun y -> p "L((%s, %s))" x y) [ "[]"; "[1]"; "[2, 0, 1]" ])
        [ "[]"; "[0]"; "[3]"; "[1, 2]"; "[1, 1]"; "[-1, 2, -3]" ] )
  in
  let as_g = String.map (function 'f' -> 'g' | c -> c) in
  let lemmas_of own t vars laws =
    let session = Check.session () in
    let line src = Check.source session src in
    List.iter (fun d -> check ("defined: " ^ d) (line d = Passed) (fun () -> d)) (defs @ own);
    let rec go i missing = function
      | [] -> Some (List.rev missing)
      | law :: rest -> (
        match line (p "claim(proof(%s => %s, %s))" vars t law) with
        | Passed -> go (i + 1) missing rest
        | Rejected i when not (is_gap i) -> None
        | Rejected _ | Warned _ -> go (i + 1) (i :: missing) rest)
    in
    go 0 [] laws
  in
  let proven = ref 0 and only_after = ref 0 in
  for i = 1 to 24 do
    let steps, laws, func, t, vars, values = if i mod 2 = 0 then numbers else lists in
    let own_steps = List.filter (fun s -> not (contains s "g(")) steps in
    let own = [ p "g => %s" (func (as_g (pick own_steps))); p "f => %s" (func (pick steps)) ] in
    let alone = List.filter_map (fun l -> Option.map (fun w -> (l, w = [])) (lemmas_of own t vars [ l ])) laws in
    let laws = shuffled alone in
    match lemmas_of own t vars (List.map fst laws) with
    | None -> check "no law is rejected because of other laws" false (fun () -> String.concat "\n" own)
    | Some open_laws ->
      List.iteri
        (fun i (law, by_itself) ->
          if not (List.mem i open_laws) then begin
            incr proven;
            if not by_itself then incr only_after;
            let session = Interp.session (Interp.create (fst (recorder []))) in
            let src =
              p "%s\nL => fn(%s, %s)\nand(%s)" (String.concat "\n" (defs @ own)) vars law (String.concat ", " values)
            in
            let r = Result.map (String.concat "\n") (Interp.eval_source session src) in
            check ("proven: " ^ src) (r = Ok "true") (fun () -> match r with Ok s | Error s -> s)
          end
          else if by_itself then check "other laws do not get in the way" false (fun () -> String.concat "\n" (law :: own)))
        laws
  done;
  check "generated laws after other laws" (!proven > 80 && !only_after > 5) (fun () ->
      p "%d proven, %d of them only after others" !proven !only_after)

(* proof((x => T, p), claim, steps), and the Theorem that it gives *)
(* What is assumed needs no proof, but every theorem that uses it says so. *)
let assumptions () =
  let nat = "Nat => fn(n, and(Integer(n), not(n < 0)))\n" in
  let sums =
    nat ^ "sum_to => fn(n, if(n = 0, 0, n + sum_to(n - 1)))\ncubes => fn(n, if(n = 0, 0, (n * n * n) + cubes(n - 1)))\n"
  in
  let square = sums ^ "square => assumption(n => Nat, cubes(n) = (sum_to(n) * sum_to(n)))\n" in
  let later = "(cubes(n) + 1) = ((sum_to(n) * sum_to(n)) + 1)" in
  let note = "this is an assumption, not an axiom: nothing proves it" and gap = "this proof has a gap" in
  let one = "Theorem with 1 assumption" in
  warned (square ^ "square") note "Assumption";
  warned (square ^ "Theorem(square)") note "true";
  warned (square ^ "square(3)") note "true";
  warned (square ^ "assumptions(square) = [square]") note "true";
  (* A value shows that it is false, or there is a proof. *)
  rejected (sums ^ "assumption(n => Nat, (3 * sum_to(n)) = (n * (n + 1)))") "this assumption is false: the law does not hold for Number 1";
  rejected "assumption((n => Integer, n > 1), n ≠ 4)" "this assumption is false: the law does not hold for Number 4";
  rejected "assumption((), 1 = 2)" "this assumption is false";
  rejected "assumption((), Group(Number, *, 1))" "this assumption is false: ";
  passed (sums ^ "assumption(n => Nat, (2 * sum_to(n)) = (n * (n + 1)))") "Theorem";
  passed "assumption((), Group(Number, +, 0))" "Theorem";
  passed "assumptions(assumption(n => Integer, (n + n) = (2 * n)))" "[]";
  (* So a proof does not become weaker by an assumption that was not needed. *)
  passed (sums ^ "sums => assumption(n => Nat, (2 * sum_to(n)) = (n * (n + 1)))\nproof(n => Nat, cubes(n) = (sum_to(n) * sum_to(n)))") "Theorem";
  (* It is used only where it is named, and so is what follows from it. *)
  let named = Printf.sprintf "proof(n => Nat, %s, square)" later in
  rejected (square ^ Printf.sprintf "proof(n => Nat, %s)" later) gap;
  warned (square ^ named) note one;
  warned (square ^ Printf.sprintf "proof(n => Nat, %s, square(n))" later) note one;
  rejected (square ^ Printf.sprintf "next => %s\nproof(n => Nat, %s)" named later) gap;
  rejected (square ^ Printf.sprintf "next => %s\nproof(n => Nat, %s)" named "cubes(n) = (sum_to(n) * sum_to(n))") gap;
  warned (square ^ Printf.sprintf "next => %s\nassumptions(proof(n => Nat, %s, next)) = [square]" named "((2 * cubes(n)) + 2) = ((2 * (sum_to(n) * sum_to(n))) + 2)") note "true";
  (* Also if a step is a function that gives the theorem *)
  warned (square ^ Printf.sprintf "pick => fn(n, square)\nassumptions(proof(n => Nat, %s, let(t => square, t)(n)))" later) note "[Assumption]";
  (* What does not need it says nothing about it. *)
  let spare = "this proof does not need the assumption on line " in
  warned (square ^ "proof(n => Nat, (n + 1) > 0, square)") spare "Theorem";
  warned (square ^ "proof(n => Nat, (n + 1) > 0, square(n))") spare "Theorem";
  warned (square ^ "assumptions(proof((), (355 / 113) > 3, square))") spare "[]";
  (* A theorem that needs an assumption is not the same as one that does not. *)
  let proven = "proof(n => Nat, cubes(n) = (sum_to(n) * sum_to(n)), (2 * sum_to(n)) = (n * (n + 1)))" in
  warned (square ^ proven ^ " = square") note "false";
  warned (square ^ "square = square") note "true";
  warned (square ^ "proof(n => Nat, cubes(n) = (sum_to(n) * sum_to(n)), square) = square") "" "true";
  (* The function does not have to be one that the checker can follow. *)
  let goldbach =
    "Big => fn(n, and(Integer(n), n > 1))\nfound => fn((n, d), if(d < 2, false, or(mod(n, d) = 0, found(n, d - 1))))\n\
     prime => fn(n, and(n > 1, not(found(n, n - 1))))\npair => fn((n, k), if(k < 2, false, or(and(prime(k), prime(n - k)), pair(n, k - 1))))\n\
     two_primes => fn(n, pair(n, n - 2))\ngoldbach => assumption(n => Big, two_primes(2 * n))\n"
  in
  warned (goldbach ^ "proof(n => Big, two_primes((2 * n) + 2), goldbach(n + 1))") note one;
  warned (square ^ goldbach ^ Printf.sprintf "assumptions(proof(n => Nat, %s, (goldbach, square))) = [square]" later) spare "true";
  warned (goldbach ^ "proof((n => Big, n > 7), two_primes((2 * n) - 4), goldbach(n - 2))") note one;
  rejected (goldbach ^ "proof(n => Big, two_primes((2 * n) + 2))") gap;
  rejected (goldbach ^ "proof(n => Big, two_primes((2 * n) + 2), goldbach(n))") gap;
  rejected (goldbach ^ "proof(n => Big, two_primes((2 * n) + 4), goldbach(n + 1))") gap;
  rejected (goldbach ^ "proof(n => Big, two_primes((2 * n) - 2), goldbach(n - 1))") "";
  rejected (goldbach ^ "proof(n => Big, prime((2 * n) + 2), goldbach(n + 1))") "";
  rejected (goldbach ^ "proof(n => Big, pair((2 * n) + 2, 2 * n), goldbach(n + 1))") gap;
  let even = goldbach ^ "all => assumption((n => Big, k => Big, n = (2 * k)), two_primes(n))\n" in
  warned (even ^ "proof(n => Big, two_primes((2 * n) + 2), all((2 * n) + 2, n + 1))") note one;
  rejected (even ^ "proof(n => Big, two_primes((2 * n) + 2), all((2 * n) + 2, n))") gap;
  (* The laws of a structure *)
  let defs = "S => diff(Number, {-1})\nop => fn((x, y), x + y + (x * y))\n" in
  let closed = defs ^ "closed => assumption((x => S, y => S), op(x, y) ≠ -1)\n"
  and group = defs ^ "group => assumption((), Group(S, op, 0))\n" in
  warned (closed ^ "proof((), Group(S, op, 0), closed)") note one;
  rejected (closed ^ "proof((), Group(S, op, 0))") gap;
  warned (group ^ "proof((), Monoid(S, op, 0), group)") note one;
  warned (group ^ "proof((x => S, y => S), op(x, y) ≠ -1, group)") note one;
  (* A claim has to be proven, and an assumption is no proof. *)
  rejected (closed ^ "claim(Group(S, op, 0), op(1, 2, 3))") "the claim Group is not proven";
  rejected (group ^ "claim(Group(S, op, 0), op(1, 2, 3))") "the claim Group is not proven";
  rejected (group ^ "monoid => proof((), Monoid(S, op, 0), group)\nclaim(Monoid(S, op, 0), sum(op, [1, 2, 3]))") "the claim Monoid is not proven";
  rejected (group ^ "inverse(S, op, 0)(1)") "is not proven to be in the domain Group";
  (* Written in the claim itself, an assumption gives what it says, with its warning. *)
  let assumed = defs ^ "claim(assumption((), Group(S, op, 0)), " in
  warned (assumed ^ "op(1, 2, 3))") note "23";
  warned (assumed ^ "1 op 2 op 3)") note "23";
  warned (assumed ^ "sum(op, [1, 2, 3]))") note "23";
  warned (assumed ^ "op())") note "0";
  warned (defs ^ "claim(assumption((), Group(S, op, 0)))\nop(1, 2, 3)") note "23";
  rejected (assumed ^ "op(1, -1, 2))") "";
  rejected "minus => fn((x, y), x - y)\nclaim(assumption((), Semigroup(Number, minus)), minus(10, 3, 2))" "this assumption is false";
  (* Only there: outside, the function takes two arguments. *)
  rejected (defs ^ "claim(assumption((), Group(S, op, 0)), 1)\nop(1, 2, 3)") "";
  (* It cannot be a step where the checker reads a function. *)
  rejected (square ^ Printf.sprintf "proof(n => Nat, sub(Nat, fn(n, claim(square(n), %s))))" later) "";
  (* The claims next to it *)
  let p = "P => fn(x, ≠(x(*, x)(*, x), 27000000))\n" in
  rejected (p ^ "claim(assumption(x => Number, P(x)), =(P(300), false), 1)") "this assumption is false: the law does not hold for Number 300";
  (* A function that claims it does not hide it from a proof. *)
  rejected (square ^ "g => fn(n, claim(square(n), n))\nproof(n => Nat, g(n) = n)") gap;
  (* How it is written *)
  rejected "assumption(x => Number, x = x, x = x)" "`assumption` takes conditions and a claim";
  rejected "assumption => 1" "`assumption` is reserved";
  rejected "assumption(Number, fn(x, x = x))" "as in assumption(x => Number, f(x))";
  rejected "assumptions(1)" "`assumptions` expects a Theorem, got Number 1"

let theorems () =
  let defs =
    "S => diff(Number, {-1})\nNZ => diff(Number, {0})\nop => fn((x, y), x + y + (x * y))\n\
     Nat => fn(n, and(Integer(n), not(n < 0)))\nadd => fn((a, b), if(a = 0, b, 1 + add(a - 1, b)))\n\
     sum_to => fn(n, if(n = 0, 0, n + sum_to(n - 1)))\ncubes => fn(n, if(n = 0, 0, (n * n * n) + cubes(n - 1)))\n\
     product => proof((a => NZ, b => NZ), (a * b) ≠ 0)\n\
     closed => proof((x => S, y => S), op(x, y) ≠ -1, product(x + 1, y + 1))\n\
     is_plus => proof((a => Nat, b => Nat), add(a, b) = (a + b))\n"
  in
  let ok s = passed (defs ^ s) "Theorem" and gives s v = passed (defs ^ s) v in
  let wrong s why = rejected (defs ^ s) why in
  let gap s = wrong s "this proof has a gap" in
  (* The three parts *)
  ok "proof(n => Integer, (n + n) = (2 * n))";
  ok "proof((n => Integer), (n + n) = (2 * n), ())";
  ok "proof((x => Number, y => Number, x < y, y < x), false)";
  ok "proof((x, y) => ×(Number, Number), (x * y) = (y * x))";
  ok "proof(((x, y) => ×(Number, Number), x > y), (x - y) > 0)";
  ok "proof((n => Integer, k => Integer, n = ((2 * k) + 1)), mod(n * n, 2) = 1)";
  ok "proof((S, op, e) => Group, op(e, e) = e)";
  ok "proof((), 1 = 1)";
  ok "proof((1 = 1, 2 = 2), 3 = 3)";
  ok "proof((), Nat = fn(n, and(Integer(n), n > -1)))";
  ok "let(n => 5, proof(n => Integer, (n + n) = (2 * n)))";
  wrong "proof(n => Integer, n > 3)" "the law does not hold for Number";
  wrong "proof((), 1 = 2)" "the claim is false";
  wrong "proof((n => Integer, m => fn(x, x = n)), m = n)" "the type of a variable cannot use another one, and this uses `n`";
  wrong "proof((n => Integer, n => Number), n = n)" "parameter `n` appears twice";
  wrong "proof(((x, y) => ×(Number, Number), z => Number), x = z)" "stand alone in a proof";
  wrong "proof(1)" "`proof` takes an assumption, a claim and steps, as in proof((x => Number, x > 0), x > -1)";
  wrong "proof(Number, fn(x, (x + 0) = x))" "a function is no claim; name its values in the assumption";
  wrong "proof => 1" "`proof` is reserved";
  gives "let(assume => 3, assume + 1)" "4";
  (* Steps *)
  let even = "proof((n => Integer, mod(n * n, 2) = 0), mod(n, 2) = 0" in
  gap (even ^ ")");
  ok (even ^ ", or(mod(n, 2) = 0, mod(n, 2) = 1))");
  wrong (even ^ ", mod(n, 2) = 1)") "the law does not hold for Number 0: the claim at 21:";
  gap "proof(n => Nat, cubes(n) = (sum_to(n) * sum_to(n)))";
  ok "proof(n => Nat, cubes(n) = (sum_to(n) * sum_to(n)), (2 * sum_to(n)) = (n * (n + 1)))";
  ok "proof(n => Nat, cubes(n) = (sum_to(n) * sum_to(n)), proof(k => Nat, (2 * sum_to(k)) = (k * (k + 1))))";
  wrong "proof((), 1 = 1, 1 = 2)" "a step of this proof is false";
  wrong "proof((), 1 = 1, 7)" "a step of a proof is a claim or a Theorem, got Number 7";
  (* A theorem as a step *)
  gap "proof((x => S, y => S), op(x, y) ≠ -1)";
  ok "closed";
  ok "proof((a => Nat, b => Nat), add(a, b) = add(b, a), is_plus)";
  gap "proof((x => Number, y => Number), op(x, y) ≠ -1, product(x + 1, y + 1))";
  gap "let(t => proof(n => Integer, (n + n) = (2 * n)), proof(x => Number, (x + x) = (2 * x), t(x)))";
  wrong "let(t => proof((n => Integer, n < n), 1 = 2), proof(n => Integer, n > 3, or(n > 3, t(n))))" "the law does not hold for";
  gap "let(t => proof((n => Integer, n < n), 1 = 2), proof((n => Integer, mod(n * n, 2) = 0), mod(n, 2) = 0, t(n)))";
  gap "let(t => proof((n => Integer, mod(n * n, 2) = 0), mod(n, 2) = 0, t(n)), t)";
  wrong
    "let(t => proof((n => Integer, mod(n * n, 2) = 0), mod(n, 2) = 0, u), \
     u => proof((n => Integer, mod(n * n, 2) = 0), mod(n, 2) = 0, t), t)"
    "circular dependency";
  (* A property that the program proves *)
  wrong "proof((), Group(S, op, 0))" "this proof has a gap: the operation stays in the set";
  ok "proof((), Group(S, op, 0), closed)";
  gap "proof((), Group(S, op, 0), product)";
  wrong "proof((), Group(Number, *, 1))" "the claim Group is false: there is no inverse for Number 0";
  ok "proof((), Group(Number, +, 0))";
  let assoc =
    "proof((a => Nat, b => Nat, c => Nat), add(add(a, b), c) = add(a, add(b, c)), \
     (is_plus(a, b), is_plus(b, c), is_plus(a + b, c), is_plus(a, b + c)))"
  in
  ok ("proof((), Monoid(Nat, add, 0), " ^ assoc ^ ")");
  (* What is proven above it is known without a step, as before. *)
  ok "proof((), Monoid(Nat, add, 0))";
  rejected
    "Nat => fn(n, and(Integer(n), not(n < 0)))\nadd => fn((a, b), if(a = 0, b, 1 + add(a - 1, b)))\n\
     proof((), Monoid(Nat, add, 0))"
    "this proof has a gap: associativity";
  (* One value for which two functions differ *)
  let far = "W => fn(x, and(Number(x), ((x * x * x) - x) ≠ 1030200))\nf => fn((a, b), a - b)\ng => fn((a, b), b - a)\n" in
  ok (far ^ "proof((), Number ≠ W, 101)");
  ok (far ^ "proof((), W ≠ Number, (101))");
  ok (far ^ "proof((), f ≠ g, (1, 2))");
  ok (far ^ "(fn(n, proof((), Number ≠ W, n + 1)))(100)");
  ok "proof((), 1 ≠ 2, 3 ≠ 4)";
  gap (far ^ "proof((), Number ≠ W)");
  wrong (far ^ "proof((), Number ≠ W, 100)") "both functions give Boolean true for Number 100";
  wrong (far ^ "proof((), f ≠ g, (2, 2))") "both functions give Number 0 for tuple (2, 2)";
  wrong (far ^ "proof((), f ≠ f, (1, 2))") "both functions give Number -1 for tuple (1, 2)";
  wrong (far ^ "proof((), f ≠ g, 1)") "takes 2 argument(s), got 1";
  wrong "proof((), fn(x, 1 / x) ≠ id, 0)" "division by zero";
  wrong "proof((), 1 ≠ 2, 3)" "a step of a proof is a claim or a Theorem, got Number 3";
  wrong "proof((), Number = Integer, 1 / 2)" "a step of a proof is a claim or a Theorem, got Number 1/2";
  gives (far ^ "proof((), f ≠ g, (1, 2)) = proof((), f ≠ g, (2, 1))") "true";
  warned (defs ^ {|async(read("in"), fn(s, log(Theorem(proof((), id ≠ succ, len(s))))))|}) "this proof has a gap" "";
  (* The value *)
  gives "Theorem(product)" "true";
  gives "[Theorem(fn(x, true)), Theorem(()), Theorem(true)]" "[false, false, false]";
  gives "product(2, 3)" "true";
  wrong "product(0, 3)" "this theorem is not about tuple (0, 3)";
  let t = "proof(n => Integer, (n + n) = (2 * n))" in
  gives (t ^ " = proof(m => Integer, (m + m) = (2 * m))") "true";
  gives (t ^ " = proof(m => Integer, (2 * m) = (m + m))") "false";
  gives (t ^ " = proof(m => Number, (m + m) = (2 * m))") "false";
  gives (t ^ " = fn(n, true)") "false";
  gives (even ^ ", or(mod(n, 2) = 0, mod(n, 2) = 1)) = " ^ even ^ ", or(mod(n, 2) = 1, mod(n, 2) = 0))") "true";
  gives ("claim(" ^ t ^ ", 5)") "5";
  gives "export(product)(\"product\")(2, 3)" "true";
  (* Something that is only known when the program runs *)
  warned {|async(read("in"), fn(s, log(Theorem(proof(x => {(s)}, len(x) = 4)))))|} "this proof has a gap" ""

let steps () =
  let p = Printf.sprintf in
  let defs =
    "Nat => fn(n, and(Integer(n), not(n < 0)))\nTwo => ×(Integer, Integer)\nReals => ×(Number, Number)\n\
     sum_to => fn(n, if(n = 0, 0, n + sum_to(n - 1)))\ncubes => fn(n, if(n = 0, 0, (n * n * n) + cubes(n - 1)))\n\
     rev => fn(xs, if(xs = [], [], rev(tail(xs)) ++ [head(xs)]))\nlost => fn(n, lost(n) + 1)\n\
     above => fn(n, claim(n > 0, n))\n"
  in
  let given = function
    | "Integer" -> "n => Integer"
    | "Nat" -> "n => Nat"
    | "Two" -> "n => Integer, k => Integer"
    | "Reals" -> "x => Number, y => Number"
    | "List(Number)" -> "xs => List(Number)"
    | t -> t
  in
  let law ?(when_ = []) t body = defs ^ p "proof((%s), %s)" (String.concat ", " (given t :: when_)) body in
  let ok ?when_ t body = passed (law ?when_ t body) "Theorem" in
  let open_ ?(why = "this proof has a gap") ?when_ t body = rejected (law ?when_ t body) why in
  let wrong ?when_ t body why = rejected (law ?when_ t body) why in
  (* What is given *)
  ok "Integer" ~when_:[ "n > 3" ] "n > 2";
  ok "Reals" ~when_:[ "x < y"; "y < x" ] "false";
  ok "Two" ~when_:[ "n = ((2 * k) + 1)" ] "not(mod(n * n, 2) = 0)";
  ok "Integer" ~when_:[ "mod(n, 2) = 1" ] "mod(n * n, 2) = 1";
  ok "Integer" ~when_:[ "mod(n, 3) = 2" ] "mod(n * n, 3) = 1";
  ok "Reals" ~when_:[ "x = (y + 1)" ] "(x * x) = ((y * y) + (2 * y) + 1)";
  ok "Integer" ~when_:[ "n > 0" ] "above(n) = n";
  wrong "Integer" ~when_:[ "n > 3" ] "n > 4" "the law does not hold for Number 4";
  wrong "Integer" ~when_:[ "mod(n, 2) = 1" ] "mod(n, 4) = 1" "the law does not hold for Number";
  (* Steps *)
  ok "Integer" "(n + 1) > n, (n * n) > -1";
  open_ "Integer" ~when_:[ "mod(n * n, 2) = 0" ] "mod(n, 2) = 0";
  ok "Integer" ~when_:[ "mod(n * n, 2) = 0" ] "mod(n, 2) = 0, or(mod(n, 2) = 0, mod(n, 2) = 1)";
  ok "Two" ~when_:[ "(n * n) = (2 * k * k)" ] "mod(n, 2) = 0, (mod(n * n, 2) = 0, or(mod(n, 2) = 0, mod(n, 2) = 1))";
  let cubes step = "cubes(n) = (sum_to(n) * sum_to(n)), " ^ step in
  ok "Nat" (cubes "(2 * sum_to(n)) = (n * (n + 1))");
  ok "Two" ~when_:[ "n > k" ] "true, (n - k) > 0";
  ok "Two" "claim(or(n > k, not(n > k)), true)";
  (* A step that contradicts what is given, in a proof by contradiction *)
  ok "Integer" ~when_:[ "mod(n * n, 2) = 0"; "mod(n, 2) = 1" ] "false";
  ok "Integer" ~when_:[ "mod(n * n, 2) = 0"; "mod(n, 2) = 1" ] "false, mod(n * n, 2) = 1";
  (* A step that is false for some value, or not proven *)
  wrong "Integer" "(n + 1) > n, n > 0" "the law does not hold for Number 0: the claim at 19:";
  wrong "Integer" ~when_:[ "n > 3" ] "n > 1, n > 4" "the law does not hold for Number 4: the claim at 19:";
  wrong "Nat" (cubes "(2 * sum_to(n)) = (n * (n + 2))") "the law does not hold for Number 1: the claim at 19:";
  wrong "Integer" "not(claim(false, true))" "the claim at 19:";
  open_ "Nat" "false, lost(n) = lost(n)" ~why:"is not proven";
  open_ "Nat" "n = (n + 1), lost(n) = (lost(n) + 1)" ~why:"is not proven";
  open_ "Nat" ~when_:[ "lost(n) = 1" ] "false";
  open_ "Integer" "above(n) = n";
  (* A claim in a function is no step. *)
  ok "List(Number)" "lmap(fn(x, claim((x + 1) > x, x)), xs) = xs";
  open_ "List(Number)" "len(lmap(fn(x, claim(x > 0, x)), xs)) = len(xs)";
  (* A step is no proof of itself, or of the law for other values. *)
  open_ "Integer" "true, ≠(n * n * n, 1000000000000000)" ~why:"the claim at 19:";
  open_ "Integer" "≠(n * n * n, 1000000000000000), ≠(n * n * n, 1000000000000000)" ~why:"the claim at 19:";
  open_ "Nat" "true, sum_to(n - 1) = sum_to(n - 1)" ~why:"the claim at 19:";
  (* Lists, and laws that are known *)
  passed
    (defs
     ^ "claim(proof((xs => List(Number), ys => List(Number)), rev(xs ++ ys) = (rev(ys) ++ rev(xs))))\n\
        claim(proof(xs => List(Number), len(rev(rev(xs))) = len(xs), rev(rev(xs)) = xs))\n1")
    "1";
  (* Generated: a law that is proven holds, and so do its steps. *)
  Random.init 61;
  let pick l = List.nth l (Random.int (List.length l)) in
  let term () =
    pick [ "n"; "k"; "n + k"; "n - k"; "2 * k"; "(2 * k) + 1"; "n * n"; "n * k"; "k * k"; "mod(n, 2)"; "mod(n * n, 2)";
           "mod(n, 3)"; "mod(k, 2)"; "div(n, 2)"; "abs(n)"; "0"; "1"; "2"; "n + 1"; "(n * n) - (k * k)"; "mod(n + k, 2)";
           "sum_to(abs(n))"; "above((n * n) + 1)" ]
  in
  let rec condition fuel =
    match Random.int (if fuel = 0 then 5 else 8) with
    | 0 | 1 | 2 -> p "(%s) = (%s)" (term ()) (term ())
    | 3 -> p "(%s) < (%s)" (term ()) (term ())
    | 4 -> p "(%s) > (%s)" (term ()) (term ())
    | 5 -> p "or(%s, %s)" (condition 0) (condition 0)
    | 6 -> p "and(%s, %s)" (condition 0) (condition 0)
    | _ -> p "not(%s)" (condition 0)
  in
  let rec body fuel =
    match Random.int (if fuel = 0 then 1 else 6) with
    | 0 -> condition 1
    | 1 | 2 | 3 -> p "or(not(%s), %s)" (condition 1) (body (fuel - 1))
    | 4 -> p "claim(%s, %s)" (condition 1) (body (fuel - 1))
    | _ -> p "and(%s, %s)" (body (fuel - 1)) (body (fuel - 1))
  in
  (* A step that follows is found more often if it says what is given. *)
  let law () =
    match Random.int 3 with
    | 0 -> body 3
    | 1 ->
      let c = condition 0 and d = condition 0 in
      p "or(not(%s), not(%s), claim(%s, %s))" c d (pick [ c; d; condition 0 ]) (pick [ c; d; body 1 ])
    | _ ->
      let c = condition 0 in
      p "or(not(%s), claim(or(%s, not(%s)), %s))" c (condition 0) (condition 0) (body 1)
  in
  let numbers = [ -3; -2; -1; 0; 1; 2; 3; 4 ] in
  let values = List.concat_map (fun n -> List.map (fun k -> p "L((%d, %d))" n k) numbers) numbers in
  let proven = ref 0 and refuted = ref 0 in
  for _ = 1 to 400 do
    let body = law () in
    let src = p "%sL => fn((n, k), %s)\nproof(x => Two, L(x))" defs body in
    match verdict_of src with
    | Passed ->
      incr proven;
      let session = Interp.session (Interp.create (fst (recorder []))) in
      let r =
        Result.map (String.concat "\n")
          (Interp.eval_source session (p "%sL => fn((n, k), %s)\nand(%s)" defs body (String.concat ", " values)))
      in
      check ("proven: " ^ src) (r = Ok "true") (fun () -> match r with Ok s | Error s -> s)
    | Rejected i when not (is_gap i) -> incr refuted
    | Rejected _ | Warned _ -> ()
  done;
  check "generated laws with steps" (!proven > 60 && !refuted > 80) (fun () -> p "%d proven, %d refuted" !proven !refuted)

(* Does Trial find a value for which a law is false, also in types that call
   themselves and in types of functions? *)
let trials () =
  let ctx = Interp.create (fst (recorder [])) in
  let m = Value.new_module "." in
  List.iter
    (function
      | Ast.Bind (_, x, e) -> Hashtbl.replace m.binds x (Value.ready (Eval.eval ctx (Interp.env_of m) e))
      | _ -> ())
    (Parser.session ""
       "Tree => fn(x, or(Number(x), List(defer(Tree))(x)))\n\
        depth => fn(t, if(Number(t), 0, fold(fn((n, u), max(n, 1 + depth(u))), 0, t)))\n\
        max => fn((x, y), if(x > y, x, y))");
  let value src = Eval.eval ctx (Interp.env_of m) (Parser.file "" src) in
  let w = Builtins.predicates ctx in
  let finds t law =
    let before = !Trial.wrong and laws = !Trial.laws in
    let a = value t and b = value law in
    Subtype.trying w (fun trial -> trial.law w a b);
    let found = List.compare_lengths !Trial.wrong before > 0 in
    Trial.wrong := before;
    Trial.laws := laws;
    found
  in
  List.iter
    (fun (t, false_law, true_law) ->
      check ("a trial finds that this is false: " ^ t ^ ", " ^ false_law) (finds t false_law) (fun () -> "it does not");
      check ("a trial finds nothing here: " ^ t ^ ", " ^ true_law) (not (finds t true_law)) (fun () -> "it does"))
    [ ("Number", "fn(x, (x * x) > x)", "fn(x, (x * x) > -1)"); ("Number", "fn(x, (1 / x) ≠ 0)", "fn(x, x = x)");
      ("Tree", "fn(t, depth(t) < 3)", "fn(t, depth(t) > -1)");
      ("×(Number, Number → Number)", "fn((x, f), f(x + 1) = f(x))", "fn((x, f), Number(f(x)))");
      ("inter(×(Number, Number), fn((x, y), and((x + y) = 1000, (x - y) = 10)))", "fn((x, y), x ≠ 505)", "fn((x, y), x = 505)") ]

(* For all, inside for all. *)
let nested () =
  let p = Printf.sprintf in
  let defs =
    "Nat => fn(n, and(Integer(n), not(n < 0)))\nBelow => fn(n, fn(m, and(Nat(m), m < n)))\n\
     Word => fn((a, n), fn(xs, and(List(a)(xs), len(xs) = n)))\nNums => List(Number)\n\
     Longer => fn(xs, fn(ys, and(List(Number)(ys), len(ys) > len(xs))))\n\
     total => fn(xs, if(xs = [], 0, head(xs) + total(tail(xs))))\nrev => fn(xs, if(xs = [], [], rev(tail(xs)) ++ [head(xs)]))\n\
     plus => fn((xs, ys), if(or(xs = [], ys = []), [], [head(xs) + head(ys)] ++ plus(tail(xs), tail(ys))))\n\
     apart => fn((xs, ys), if(or(xs = [], ys = []), 0, if(head(xs) = head(ys), 0, 1) + apart(tail(xs), tail(ys))))\n\
     Commutes => fn((T, op), sub(×(T, T), fn((x, y), op(x, y) = op(y, x))))\n"
  in
  let law t body = defs ^ proof t body in
  let ok t body = passed (law t body) "Theorem" in
  let open_ t body = rejected (law t body) "this proof has a gap" in
  let wrong t body why = rejected (law t body) why in
  ok "Nat" "fn(n, sub(Nat, fn(m, not((n + m) < n))))";
  ok "Nat" "fn(n, sub(Below(n), fn(m, not((m + 1) > n))))";
  ok "Nat" "fn(n, sub(Below(n), fn(m, sub(Below(m), fn(k, k < n)))))";
  ok "Nat" "fn(n, and(sub(Below(n), fn(m, m < n)), n > -1))";
  ok "Nat" "fn(n, sub(×(Word(Number, n), Word(Number, n)), fn((x, y), plus(x, y) = plus(y, x))))";
  ok "Nat" "fn(n, sub(×(Word(Number, n), Word(Number, n)), fn((x, y), total(plus(x, y)) = (total(x) + total(y)))))";
  ok "Nat" "fn(n, sub(Word(Char, n), fn(x, len(rev(x)) = n)))";
  ok "Nat" "fn(n, sub(Word(Char, n), fn(x, apart(x, x) = 0)))";
  ok "Nat" "fn(n, sub(×(Word(Char, n), Word(Char, n), Word(Char, n)), fn((x, y, z), not(apart(x, z) > (apart(x, y) + apart(y, z))))))";
  ok "Nums" "fn(xs, sub(Longer(xs), fn(ys, ≠(ys, xs))))";
  (* Through a function, with an operation that is given *)
  ok "Nat" "fn(n, Commutes(Word(Number, n), plus))";
  ok "Nat" "fn(n, Commutes(Below(n), +))";
  (* A length that is given, longer than what is tried one by one *)
  ok "×(Word(Char, 20), Word(Char, 20))" "fn((x, y), apart(x, y) = apart(y, x))";
  (* It holds for this length only, so the law for every length is no proof of it. *)
  open_ "Word(Number, 20)" "fn(x, or(≠(len(rev(x)), 21), total(x) = 0))";
  (* Wrong laws *)
  wrong "Nat" "fn(n, sub(Nat, fn(m, (n + m) > n)))" "the law does not hold for Number 0";
  wrong "Nat" "fn(n, sub(Below(n), fn(m, (m + 1) < n)))" "the law does not hold for Number 1";
  wrong "Nat" "fn(n, sub(Word(Number, n), fn(x, rev(x) = x)))" "the law does not hold for Number 2";
  wrong "Nat" "fn(n, Commutes(Word(Number, n), fn((x, y), x)))" "the law does not hold for Number 1";
  wrong "Nat" "fn(n, sub(×(Word(Number, n), Word(Number, n + 1)), fn((x, y), total(x) = total(y))))" "the law does not hold for Number 0";
  Random.init 62;
  let pick l = List.nth l (Random.int (List.length l)) in
  let types =
    [ ("Word(Number, n)", `List); ("Word(Number, n)", `List); ("Word(Number, n + 1)", `List); ("Word(Number, 2)", `List); ("Nums", `List);
      ("Below(n)", `Number); ("Nat", `Number); ("Below(n + 2)", `Number) ]
  in
  let number x = function
    | `Number -> pick [ x; x ^ " + 1"; "2 * " ^ x; "mod(" ^ x ^ ", 2)" ]
    | `List -> pick [ "len(" ^ x ^ ")"; "total(" ^ x ^ ")"; "len(rev(" ^ x ^ "))"; "total(rev(" ^ x ^ "))"; "apart(" ^ x ^ ", " ^ x ^ ")" ]
  in
  let body (_, s) (_, t) =
    let a = number "x" s and b = number "y" t in
    let compared () = p "(%s) %s (%s)" (pick [ a; b; "n"; "0" ]) (pick [ "="; "<"; ">" ]) (pick [ a; b; "n"; "n + 1"; "2" ]) in
    let own =
      match s, t with
      | `List, `List ->
        [ "apart(x, y) = apart(y, x)"; "plus(x, y) = plus(y, x)"; "not(apart(x, y) > n)"; "len(plus(x, y)) = n"; "len(plus(x, y)) = len(x)";
          "(apart(x, y) = 0) = (x = y)"; "total(plus(x, y)) = (total(x) + total(y))"; "len(x) = len(y)"; "≠(x, y)";
          "rev(plus(x, y)) = plus(rev(x), rev(y))"; "total(x ++ y) = (total(y) + total(x))"; "len(x ++ y) = (2 * n)" ]
      | _ -> [ p "not(%s)" (compared ()); "(x = y) = (y = x)"; "or(x = y, ≠(x, y))" ]
    in
    pick [ pick own; pick own; compared (); p "or(%s, %s)" (compared ()) (compared ()); p "or(not(%s), %s)" (compared ()) (compared ());
           p "not(%s)" (compared ()) ]
  in
  let values = function
    | `Number -> [ "0"; "1"; "2"; "3"; "5" ]
    | `List -> [ "[]"; "[0]"; "[1]"; "[-2]"; "[0, 1]"; "[1, 0]"; "[2, 2]"; "[-1, 3]"; "[1, 2, 3]"; "[1, 0, 3]" ]
  in
  let proven = ref 0 and refuted = ref 0 in
  for _ = 1 to 250 do
    let s = pick types and t = pick types in
    let body = body s t in
    let src = p "%sproof(n => Nat, sub(×(%s, %s), fn((x, y), %s)))" defs (fst s) (fst t) body in
    match verdict_of src with
    | Passed ->
      incr proven;
      let session = Interp.session (Interp.create (fst (recorder []))) in
      let all =
        List.concat_map (fun n -> List.concat_map (fun x -> List.map (fun y -> p "L((%s, %s, %s))" n x y) (values (snd t))) (values (snd s)))
          [ "0"; "1"; "2"; "3" ]
      in
      let r =
        Result.map (String.concat "\n")
          (Interp.eval_source session
             (p "%sL => fn((n, x, y), or(not(%s(x)), not(%s(y)), %s))\nand(%s)" defs (fst s) (fst t) body (String.concat ", " all)))
      in
      check ("proven: " ^ src) (r = Ok "true") (fun () -> match r with Ok s | Error s -> s)
    | Rejected i when not (is_gap i) -> incr refuted
    | Rejected _ | Warned _ -> ()
  done;
  check "generated laws inside laws" (!proven > 40 && !refuted > 40) (fun () -> p "%d proven, %d refuted" !proven !refuted)

(* The rules of the kernel, one by one: what is right passes, and what is wrong
   does not. Records gives it the reasons of the prover. *)
let kernel () =
  let report = check in
  let open Kernel in
  let q = Q.of_int and half = Q.of_ints 1 2 in
  let c k = [ ([], q k) ] in
  (* k * x + n, for the variable x with number i *)
  let line ?(i = 0) k n = ([ (i, 1) ], q k) :: c n in
  let check_that name right ?(whole = fun _ -> false) conditions steps finish =
    let answer = Kernel.check ~whole conditions { steps; finish } in
    report ("kernel: " ^ name) (Result.is_ok answer = right) (fun () ->
        match answer with Ok () -> "it is accepted" | Error why -> why)
  in
  let right name = check_that name true and wrong name = check_that name false in
  let whole _ = true in
  let sum ?(less = Q.zero) parts = Combine (List.map (fun (k, i) -> (c k, i)) parts, less) in
  (* What is false for all numbers *)
  let holds = [ (Zero, [], false); (Zero, c 1, true); (Zero, c (-1), true); (Negative, [], true); (Negative, c 1, true);
                (Negative, c (-1), false); (Not_positive, [], false); (Not_positive, c 1, true); (Not_positive, c (-1), false);
                (Zero, line 1 1, false); (Negative, line 1 1, false); (Not_positive, line 1 1, false) ] in
  List.iteri (fun n (r, p, no) -> check_that (Printf.sprintf "false %d" n) no [ (r, p) ] [] (False 0)) holds;
  let halves = ([], half) :: line 1 0 in
  right "x + 1/2 = 0 for a whole x" ~whole [ (Zero, halves) ] [] (False 0);
  wrong "x + 1/2 = 0" [ (Zero, halves) ] [] (False 0);
  wrong "2 * x + 1 = 0 for a whole x, not divided" ~whole [ (Zero, line 2 1) ] [] (False 0);
  wrong "x / 2 + 1/2 = 0 for a whole x" ~whole [ (Zero, [ ([ (0, 1) ], half); ([], half) ]) ] [] (False 0);
  wrong "no such fact" [ (Zero, c 1) ] [] (False 1);
  wrong "no such fact, below 0" [ (Zero, c 1) ] [] (False (-1));
  wrong "a fact that comes later" [ (Zero, line 1 0) ] [ sum [ (1, 2) ]; sum [ (0, 0) ] ] (False 1);
  (* x < 0 and x > 0; x <= 0 and x >= 0; x <= 0 and x > 0 *)
  let both r r' = [ (r, line 1 0); (r', line (-1) 0) ] in
  right "x < 0, x > 0" (both Negative Negative) [ sum [ (1, 0); (1, 1) ] ] (False 2);
  right "x <= 0, x > 0" (both Not_positive Negative) [ sum [ (1, 0); (1, 1) ] ] (False 2);
  right "x < 0, x >= 0" (both Negative Not_positive) [ sum [ (1, 0); (1, 1) ] ] (False 2);
  wrong "x <= 0, x >= 0" (both Not_positive Not_positive) [ sum [ (1, 0); (1, 1) ] ] (False 2);
  wrong "0 times x < 0" (both Negative Negative) [ sum [ (0, 0); (0, 1) ] ] (False 2);
  wrong "a negative multiple of x < 0" [ (Negative, line 1 0); (Negative, line 1 1) ] [ sum [ (1, 0); (-1, 1) ] ] (False 2);
  wrong "a negative multiple of x + 1 <= 0" [ (Not_positive, line 1 1); (Zero, line 1 5) ] [ sum [ (-1, 0); (1, 1) ] ] (False 2);
  right "a negative multiple of x + 1 = 0" [ (Zero, line 1 1); (Zero, line 1 5) ] [ sum [ (-1, 0); (1, 1) ] ] (False 2);
  (* With x = - 2, this would give 6 <= 0. *)
  wrong "x times x - 1 <= 0" [ (Not_positive, line 1 (-1)); (Zero, line 1 2) ]
    [ Combine ([ (line 1 0, 0); (line (-1) 3, 1) ], Q.zero) ] (False 2);
  (* x = 2 and x * x = 5 *)
  let square = [ ([ (0, 2) ], Q.one); ([], q (-5)) ] in
  right "x times x - 2 = 0" [ (Zero, line 1 (-2)); (Zero, square) ]
    [ Combine ([ (c 1, 1); (line (-1) (-2), 0) ], Q.zero) ] (False 2);
  wrong "less a negative number" [ (Not_positive, line 1 0) ] [ sum [] ~less:(q (-1)) ] (False 1);
  wrong "0 <= -1 is no equation" [] [ sum [] ~less:Q.one ] (False 0);
  wrong "1/x + 1/2 = 0 for a whole x" ~whole [ (Zero, [ ([ (0, -1) ], Q.one); ([], half) ]) ] [] (False 0);
  wrong "x * x > 0" [ (Zero, line 1 0) ] [ Square (line 1 0); Combine ([ (line 1 0, 0); (c 1, 1) ], Q.zero) ] (False 2);
  right "x * x + 1 <= 0" [ (Not_positive, [ ([ (0, 2) ], Q.one); ([], Q.one) ]) ] [ Square (line 1 0); sum [ (1, 0); (1, 1) ] ] (False 2);
  wrong "x * x - 1 <= 0" [ (Not_positive, [ ([ (0, 2) ], Q.one); ([], q (-1)) ]) ] [ Square (line 1 0); sum [ (1, 0); (1, 1) ] ] (False 2);
  (* 0 < x < 1 *)
  let inside = [ (Negative, line (-1) 0); (Negative, line 1 (-1)) ] in
  let rounded = [ Round 0; Round 1; sum [ (1, 2); (1, 3) ] ] in
  right "0 < x < 1 for a whole x" ~whole inside rounded (False 4);
  wrong "0 < x < 1" inside rounded (False 4);
  wrong "0 < x < 2 for a whole x" ~whole [ (Negative, line (-1) 0); (Negative, line 1 (-2)) ] rounded (False 4);
  wrong "0 <= x <= 0 for a whole x" ~whole [ (Not_positive, line (-1) 0); (Not_positive, line 1 0) ] rounded (False 4);
  right "1/4 <= x <= 3/4 for a whole x" ~whole
    [ (Not_positive, ([], Q.of_ints 1 4) :: line (-1) 0); (Not_positive, ([], Q.of_ints (-3) 4) :: line 1 0) ] rounded (False 4);
  wrong "1/4 <= x / 2 <= 3/4 for a whole x" ~whole
    [ (Not_positive, [ ([ (0, 1) ], Q.neg half); ([], Q.of_ints 1 4) ]); (Not_positive, [ ([ (0, 1) ], half); ([], Q.of_ints (-3) 4) ]) ]
    rounded (False 4);
  wrong "a negative multiple of what was rounded" ~whole [ (Zero, line 1 0) ] [ Round 0; sum [ (1, 0); (-1, 1) ] ] (False 2);
  (* x * x <= 0 and x = 1 *)
  let at r p = [ (r, p); (Zero, line 1 (-1)) ] and x2 k = ([ (0, 2) ], q k) in
  let root l = [ Root (0, l); sum [ (1, 1); (-1, 2) ] ] in
  right "2 * x * x <= 0, x = 1" (at Not_positive [ x2 2 ]) (root (line 1 0)) (False 3);
  right "2 * x * x = 0, x = 1" (at Zero [ x2 2 ]) (root (line 1 0)) (False 3);
  wrong "- x * x <= 0, x = 1" (at Not_positive [ x2 (-1) ]) (root (line 1 0)) (False 3);
  wrong "x * x - 1 <= 0, x = 1" (at Not_positive (x2 1 :: c (-1))) (root (line 1 0)) (False 3);
  wrong "x * x <= 0, so x + 1 = 0" (at Not_positive [ x2 1 ]) (root (line 1 1)) (False 3);
  wrong "x * x < 0 gives no root" (at Negative [ x2 1 ]) (root (line 1 0)) (False 3);
  wrong "a root of 0" [ (Zero, []) ] [ Root (0, []) ] (False 1);
  (* x <= 0, x >= 0 and x = 1 *)
  let meet a b = [ (a, line 1 0); (b, line (-1) 0); (Zero, line 1 (-1)) ] in
  let met = [ Both (0, 1); sum [ (1, 2); (-1, 3) ] ] in
  right "x <= 0, x >= 0, x = 1" (meet Not_positive Not_positive) met (False 4);
  wrong "x < 0 and x >= 0 do not meet" (meet Negative Not_positive) met (False 4);
  wrong "x <= 0 and x > 0 do not meet" (meet Not_positive Negative) met (False 4);
  wrong "x <= 0, x >= -1, x = 1" [ (Not_positive, line 1 0); (Not_positive, line (-1) (-1)); (Zero, line 1 (-1)) ] met (False 4);
  (* 2 * x + 1 = 0, with y = x + x, and y = - 1; then y + 1/2 = 0 *)
  let y = 1 in
  let named = [ Name (y, line 2 0) ] in
  right "a name" ~whole [ (Zero, ([], half) :: line 2 0) ]
    (named @ [ Combine ([ (c 1, 0); (c 1, 1) ], Q.zero) ]) (False 2);
  wrong "a name for a fraction" [ (Zero, ([], half) :: line 2 0) ]
    (named @ [ Combine ([ (c 1, 0); (c 1, 1) ], Q.zero) ]) (False 2);
  wrong "a name for x / 2" ~whole [ (Zero, line 1 (-1)) ]
    [ Name (y, [ ([ (0, 1) ], half) ]); Combine ([ ([ ([], half) ], 0); (c 1, 1) ], Q.zero) ] (False 2);
  wrong "a name is a whole number, but half of x is not" ~whole [ (Zero, line 1 (-1)) ]
    [ Name (y, line 1 0); Combine ([ ([ ([], half) ], 0); ([ ([], half) ], 1) ], Q.zero) ] (False 2);
  wrong "a name for 1/2" ~whole [] [ Name (y, [ ([], half) ]) ] (False 0);
  wrong "a name that is taken" ~whole [ (Zero, line ~i:y 1 (-1)) ] [ Name (y, c 2); sum [ (1, 0); (-1, 1) ] ] (False 2);
  wrong "a name used twice" ~whole [] [ Name (y, c 2); Name (y, c 3); sum [ (1, 0); (-1, 1) ] ] (False 2);
  wrong "a name for itself" ~whole [] [ Name (y, line ~i:y 1 1) ] (False 0);
  (* 1 <= 2 * x <= 1 in two cases: x <= 0 or x >= 1 *)
  let odd = [ (Not_positive, line (-2) 1); (Not_positive, line 2 (-1)) ] in
  let case ?(k = 2) i = { steps = [ sum [ (k, 2); (1, i) ] ]; finish = False 3 } in
  right "cases" ~whole odd [] (Split (line (-1) 0, case 0, case 1));
  wrong "cases of a fraction" odd [] (Split (line (-1) 0, case 0, case 1));
  wrong "cases of x / 2" ~whole [ (Not_positive, line (-1) 1); (Not_positive, line 1 (-1)) ] []
    (Split ([ ([ (0, 1) ], Q.neg half) ], case 0, case 1));
  wrong "cases, the first one wrong" ~whole odd [] (Split (line (-1) 0, case 1, case 1));
  wrong "cases, the second one wrong" ~whole odd [] (Split (line (-1) 0, case 0, case 0));
  wrong "cases, one that can be" ~whole [ (Not_positive, line (-2) 1); (Not_positive, line 2 (-2)) ] []
    (Split (line (-1) 0, case 0, case 1));
  wrong "cases, a fact of the other case" ~whole odd [] (Split (line (-1) 0, case 0, { (case 1) with finish = False 4 }))

(* Laws that the kernel runs itself. With reasons that are wrong, it must not
   accept any. *)
let kernel_laws () =
  let ctx = Interp.create (fst (recorder [])) in
  let m = Value.new_module "." in
  let value src = Eval.eval ctx (Interp.env_of m) (Parser.file "" src) in
  let w = Builtins.predicates ctx in
  let answer refute t law = Kernel_law.check (Laws.shape w) ~definitions:Laws.definitions ~same:w.same ~recursive:(Subtype.recursive w) ~facts:(fun () -> []) ~refute (value t) (value law) in
  let nonsense ~whole:_ conditions = Some { Kernel.steps = []; finish = False (List.length conditions - 1) } in
  let law yes (t, law) =
    let name = Printf.sprintf "the kernel runs: %s, %s" t law in
    let r = answer Laws.refute t law in
    check name (Result.is_ok r = yes) (fun () -> match r with Ok () -> "it is accepted" | Error why -> why);
    check (name ^ ", without reasons") (yes || answer (fun ~whole:_ _ -> None) t law <> Ok ()) (fun () -> "it is accepted");
    check (name ^ ", with wrong reasons") (yes || answer nonsense t law <> Ok ()) (fun () -> "it is accepted")
  in
  let n = "Number" and i = "Integer" and nn = "product(Number, Number)" and ii = "product(Integer, Integer)" in
  List.iter (law true)
    [ (n, "fn(x, ((x * x) + x + 1) > 0)"); (i, "fn(n, (2 * n) ≠ 1)"); (nn, "fn((x, y), ((x + y) * (x - y)) = ((x * x) - (y * y)))");
      (n, "fn(x, abs(x) > -1)"); (n, "fn(x, if(x < 0, -(0, x), x) = abs(x))"); (nn, "fn((x, y), or(x < y, x = y, x > y))");
      (i, "fn(n, mod((2 * n * n) + 1, 2) = 1)"); (i, "fn(n, n = ((5 * div(n, 5)) + mod(n, 5)))"); (i, "fn(n, n = (mod(n, -5) - (5 * div(n, -5))))");
      (n, "fn(x, and(mod(x, 3) < 3, mod(x, 3) > -1))"); (n, "Number"); (i, "Number"); (i, "fn(n, Integer((n / 2) + (n / 2)))");
      ("fn(x, and(Number(x), mod(x, 2) = 0))", "fn(x, Integer(x / 2))"); ("diff(Number, {0})", "fn(x, (x / x) = 1)");
      ("diff(Number, {0})", "fn(x, ((1 / x) > 0) = (x > 0))"); ("fn(x, and(Number(x), x > 1))", "fn(x, (1 / x) < 1)");
      (nn, "fn((x, y), or(not(and(x > 0, y > 0)), (x * y) > 0))"); (nn, "fn((x, y), or((x * y) ≠ 0, x = 0, y = 0))");
      ("{1, 2, 3}", "fn(x, (x * x) < 10)"); ("{1, 2}", "{1, 2, 3}"); ("product({1, 2}, {3, 4})", "fn((x, y), x < y)");
      ("{true, false}", "fn(b, not(not(b)) = b)"); ("Char", "fn(c, code(c) > -1)"); ("Char", "fn(c, c = c)");
      (* No character is a surrogate. *)
      ("Char", "fn(c, code(c) ≠ 55296)"); ("Char", "fn(c, or(code(c) < 55296, code(c) > 57343))"); ("Char", "fn(c, char(code(c)) = c)");
      ("fn(x, or(Number(x), x = ()))", "fn(x, or(x = (), Number(x)))"); (n, "fn(x, map((0, true), (_, x ≠ 0))(x))");
      (n, "fn(x, (x(+, 1)) = (x + 1))"); (n, "fn(x, (x(-, 1, 2)) = (x - 3))"); (nn, "fn(p, p = swap(swap(p)))");
      (n, "fn(x, fn(y, (y + x) > y)((x * x) + 1) = (x > 0))"); (n, "fn(x, (x, 1) ≠ (x, 2))"); (n, "fn(x, [x, 1] ≠ [x])");
      (i, "fn(n, or(n < 1, n > 0))"); (n, "fn(x, on(Number, fn(y, y = y))(x))"); (n, "fn(x, List(Number)([x, 1]))");
      (ii, "fn((n, m), Integer((n * m) + 1))"); ("{}", "fn(x, false)"); ("fn(x, and(Number(x), x < 0, x > 0))", "fn(x, false)");
      ("diff(Number, {0})", "fn(x, ((1 / x) * (1 / x)) > 0)"); (nn, "fn((x, y), or(not(y > 0), x = 0, (x * x * y) > 0))"); (n, "fn(x, x ≠ (x, 1))");
      (n, "fn(x, claim(x = x, true))");
      ("product({0, 1}, {0, 1})", "fn(p, map(((0, 0), 0), ((0, 1), 1), ((1, 0), 1), ((1, 1), 0))(p) = map(((0, 0), 0), (_, map(((1, 1), 0), (_, 1))(p)))(p))");
      ("{1, 2}", "fn(x, map((1, 5), (2, 6))(x) = (x + 4))"); ("{1, 2}", "fn(x, map((1, x), (_, 7)) = map((1, x), (_, 5 + 2)))");
      ("{{1}, {1, 2}}", "fn(s, s(1))"); ("{1, 2}", "fn(x, map((1, x)) ≠ map((1, x), (_, x)))");
      ("Number", "fn(x, match(map((\"just\", fn(y, y + 1)), (_, 0)), just(x)) = (x + 1))");
      ("Number", "fn(x, and(Tagged(just(x)), just(x) ≠ ok(x), just(x) = just(x), just(x) ≠ x))"); ("Number", "fn(x, tag(just(x)) = \"just\")");
      ("{just(1), nothing}", "fn(m, or(m = just(1), tag(m) = \"nothing\"))"); ("Number", "fn(x, sub({1, 2}, fn(y, (y * x * x) > -1)))");
      ("Number", "fn(x, sub(fn(y, and(Number(y), y > x)), fn(y, (y + 1) > x)))"); ("Number", "fn(x, inter(Number, fn(y, y > x))(x + 1))");
      ("→({0, 1}, {0, 1})", "fn(f, or(f(0) = f(1), f(0) = f(f(0)), f(f(0)) = 0))"); ("→({0, 1}, {0, 1})", "fn(f, f(f(f(0))) = f(0))");
      ("→({0, 1}, {0, 1})", "→({0, 1}, Number)"); ("product(→(Number, Number), →(Number, Integer))", "fn((f, g), →(Number, Number)(.(f, g)))");
      ("→(Number, Number)", "fn(f, (f(1) + f(2)) = (f(2) + f(1)))"); ("Number", "fn(x, →(Number, Number)(fn(y, x + y)))");
      ("Number", "fn(x, not(sub(inter(Number, fn(y, (x + y) = 0)), {})))");
      ("{0, 1, 2}", "fn(x, not(sub(inter({0, 1, 2}, fn(y, mod(x + y, 3) = 0)), {})))");
      ("diff(Number, {0})", "fn(x, not(sub(inter(Number, fn(y, (x * y) = 1)), {})))"); ("Number", "fn(x, (x + inverse(Number, +, 0)(x)) = 0)");
      ("Integer", "fn(x, inverse(Integer, +, 0)(x) = -(0, x))"); ("Number", "fn(x, inverse(Number, +, 0)(inverse(Number, +, 0)(x)) = x)");
      ("{0}", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(x, sub(Q, fn(c, or(c = class(Q)(0), c = class(Q)(1), c = class(Q)(2))))))");
      ("Integer", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(n, class(Q)(n) = class(Q)(n + 3)))");
      ("Integer", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(n, class(Q)(n)(n + 6)))");
      ("{0}", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(x, sub(Q, fn(c, (lift(Q, fn(a, mod(a, 3)))(c) < 3)))))");
      ("{65, 66}", "fn(n, char(n) = map((65, 'A'), (66, 'B'))(n))") ];
  List.iter (law false)
    [ (n, "fn(x, ((x * x) + (2 * x) + 1) > 0)"); (n, "fn(x, (2 * x) ≠ 1)"); (nn, "fn((x, y), ((x + y) * (x + y)) = ((x * x) + (y * y)))");
      (n, "fn(x, abs(x) > 0)"); (n, "fn(x, if(x < 0, x, x) = abs(x))"); (nn, "fn((x, y), or(x < y, x > y))");
      (i, "fn(n, mod(n * (n + 1), 3) = 0)"); (i, "fn(n, n = ((5 * div(n, 5)) + mod(n, 4)))"); (n, "fn(x, mod(x, 3) < 2)"); (n, "fn(x, mod(x, 3) > 0)");
      (i, "fn(n, mod(n, 3) > 0)"); (n, "Integer"); (i, "fn(n, Integer(n / 2))"); (n, "fn(x, or(Integer(x), Integer(x + (1 / 2))))");
      (n, "fn(x, (x / x) = 1)"); ("diff(Number, {0})", "fn(x, (1 / x) > 0)"); ("fn(x, and(Number(x), x < 1))", "fn(x, or(x = 0, (1 / x) > 1))");
      ("diff(Number, {0})", "fn(x, (1 / x) ≠ x)"); (nn, "fn((x, y), or(not(and(x < 0, y < 0)), (x * y) < 0))"); (nn, "fn((x, y), or((x * y) ≠ 0, x = 0))");
      (n, "fn(x, (x * x * x) > -1)"); ("{1, 2, 3}", "fn(x, (x * x) < 9)"); ("{1, 2, 3}", "{1, 2}"); ("product({1, 2}, {2, 4})", "fn((x, y), x < y)");
      ("{true, false}", "fn(b, b)"); ("{true, false}", "fn(b, not(b))"); ("Char", "fn(c, code(c) > 0)"); ("fn(_, true)", "fn(x, or(x = (), Number(x)))"); ("fn(_, true)", n);
      ("fn(_, true)", "fn(x, not(Integer(x)))"); ("fn(_, true)", "fn(x, not(Char(x)))"); ("fn(_, true)", "fn(x, not(product(Number, Number)(x)))"); ("fn(_, true)", "fn(x, x ≠ 7)");
      ("fn(x, x ≠ 1)", "fn(x, or(not(Number(x)), x ≠ 2))"); ("fn(_, true)", "fn(x, x ≠ true)");
      (n, "fn(x, map((0, false), (_, true))(x))"); (n, "fn(x, map((0, true))(x))"); (n, "fn(x, (x(-, 1, 2)) = (x - 2))"); (nn, "fn(p, p = swap(p))");
      (n, "fn(x, (x, 1) = (1, x))"); (n, "fn(x, x)"); (n, "fn(x, and(true, x))"); (n, "fn((x, y), true)"); (n, "fn(x, and(true, (1 / 0) = x))");
      (n, "fn(x, on(Integer, fn(y, true))(x))"); (n, "fn(x, List(Integer)([x, 1]))"); (n, "fn(x, fn(f, f(f, x))(fn((f, y), f(f, y))) = x)"); ("diff(Number, {0})", "fn(x, (1 / x) = 1)"); (i, "fn(n, div(n, 2) = div(n, 3))");
      (i, "fn(n, div(n, 2) = div(n + 1, 2))"); ("fn(_, true)", "fn(x, or(Number(x), not(Char(x))))"); ("Char", "fn(c, code(c) < 1)");
      ("Char", "fn(c, code(c) < 55296)"); ("Char", "fn(c, code(c) > 57343)");
      (n, "fn(x, claim(x = 1, true))"); (n, "fn(x, product(Number, Integer)((x, x)))"); ("{1}", "map((1, false), (_, true))"); (n, "fn(x, Number((x, 1)))");
      ("product({0, 1}, {0, 1})", "fn(p, map(((0, 0), 0), ((0, 1), 1), ((1, 0), 1), ((1, 1), 0))(p) = 1)");
      ("{1, 2}", "fn(x, map((1, 5), (2, 7))(x) = (x + 4))"); ("{1, 2, 3}", "fn(x, map((1, true), (2, x > 1))(x))");
      ("{1, 2, 3}", "fn(x, map((1, x), (2, 6))(x) > 0)"); ("{1, 2}", "fn(x, map((1, x)) = map((1, 1)))");
      ("Number", "fn(x, map((1, x)) ≠ map((1, 7)))"); ("fn(_, true)", "fn(x, x ≠ {1, 2})"); ("fn(_, true)", "fn(x, x ≠ just(1))");
      ("{{1}, {1, 2}}", "fn(s, s(2))"); ("Number", "fn(x, match(map((\"just\", fn(y, y + 1)), (_, 0)), ok(x)) = (x + 1))");
      ("Number", "fn(x, just(x) = just(1))"); ("Number", "fn(x, just(x) ≠ just(1))"); ("{just(1), nothing}", "fn(m, tag(m) = \"just\")");
      ("Number", "fn(x, sub({1, 2}, fn(y, (y * x * x) > 0)))"); ("Number", "fn(x, sub(fn(y, and(Number(y), y > x)), fn(y, y > (x + 1))))");
      ("Number", "fn(x, not(sub({1, 2}, fn(y, (y * x) > 0))))"); ("Number", "fn(x, inter(Number, fn(y, y > x))(x))");
      ("→({0, 1}, {0, 1})", "fn(f, f(f(0)) = f(0))"); ("→({0, 1}, {0, 1})", "fn(f, f(f(0)) = 0)"); ("→({0, 1}, {0, 1})", "fn(f, f(0) = f(1))");
      ("→({0, 1}, {0, 1})", "fn(f, f(2) = f(2))"); ("→({0, 1}, {0, 1})", "→({0, 1}, {0})");
      ("fn(_, true)", "fn(f, or(→({0}, {0})(f), not(→({0}, {0, 1})(f))))");
      ("product(→(Number, Number), →(Number, Integer))", "fn((f, g), →(Number, Integer)(.(f, g)))");
      ("product(→(Number, Number), →(Number, Number))", "fn((f, g), .(f, g)(1) = .(g, f)(1))"); ("→(Number, Number)", "fn(f, f(1) = f(2))");
      ("Number", "fn(x, →(Number, Integer)(fn(y, x + y)))"); ("Number", "fn(x, not(sub(inter(Number, fn(y, (x * y) = 1)), {})))");
      ("Integer", "fn(x, not(sub(inter(Integer, fn(y, (2 * y) = x)), {})))"); ("Number", "fn(x, not(sub(inter(Number, fn(y, (y * y) = x)), {})))");
      ("{0, 1, 2}", "fn(x, not(sub(inter({0, 1}, fn(y, mod(x + y, 3) = 0)), {})))");
      ("Number", "fn(x, not(sub(inter(fn(y, y > 0), fn(y, (x + y) = 0)), {})))"); ("Number", "fn(x, inverse(Number, +, 0)(x) = x)");
      ("Number", "fn(x, inverse(Integer, +, 0)(x) = -(0, x))");
      ("{0}", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(x, sub(Q, fn(c, or(c = class(Q)(0), c = class(Q)(1))))))");
      ("Integer", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(n, class(Q)(n) = class(Q)(n + 2)))");
      ("Integer", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(n, class(Q)(n)(n + 5)))");
      ("Number", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(n, class(Q)(n) = class(Q)(n + 3)))");
      ("{0}", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(x, sub(Q, fn(c, (lift(Q, fn(a, mod(a, 3)))(c) < 2)))))");
      ("{65, 66}", "fn(n, char(n) = 'A')"); ("{-1, 65}", "fn(n, char(n) = char(n))"); ("{1 / 2, 65}", "fn(n, char(n) = char(n))");
      ("{1, 2}", "fn(x, not(map((1, false))(x)))"); ("{1}", "fn(x, map((1, x)) = map((1, x), (2, x)))");
      ("{1}", "fn(x, map((1, x)) = map((1, x), (_, x)))"); ("Number", "fn(x, not(sub(inter(Number, fn(y, (x + y) = 0)), {1})))");
      ("fn(_, true)", "fn(x, or(Number(x), x ≠ {1}))"); ("{1}", "fn(x, map((1, x), (1, 2))(x) > 0)");
      ("Integer", "let(Q => Integer / fn((a, b), true), fn(n, class(Q)(n)(n / 2)))"); ("Integer", "fn(n, char(n) = char(n))");
      ("Number", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(x, class(Q)(x) = class(Q)(x)))");
      ("Number", "let(Q => Integer / fn((a, b), mod(a - b, 3) = 0), fn(x, lift(×(Q, Integer), fn((a, n), 0))((class(Q)(0), x)) = 0))");
      ("{0, 1, 2}", "fn(x, or(x < 2, inverse({0, 1}, fn((a, b), mod(a + b, 2)), 0)(x) = 0))") ];
  (* A quotient, an inverse or a lift that the prover says is right, though it
     may not be: (7000, S, r) is S / r, (7001, S, op, e) is inverse(S, op, e) and
     (7002, a, f) is lift(a, f). The kernel uses them only if it checks their law
     itself: r is an equivalence, (S, op, e) a group, f the same on equal classes. *)
  let told f =
    let is n m = match w.constant m with Some (`Num q) -> Q.equal q (Q.of_int n) | _ -> false in
    match w.constant f with
    | Some (`Tuple [ m; s; r ]) when is 7000 m -> Kernel_law.Quotient (s, r)
    | Some (`Tuple [ m; s; op; e ]) when is 7001 m -> Inverse_in (s, op, e)
    | Some (`Tuple [ m; a; g ]) when is 7002 m -> Lift (a, g)
    | _ -> Laws.shape w f
  in
  let told_law yes (t, law) =
    let r = Kernel_law.check told ~definitions:Laws.definitions ~same:w.same ~recursive:(Subtype.recursive w) ~facts:(fun () -> []) ~refute:Laws.refute (value t) (value law) in
    check ("the kernel checks what it is told: " ^ law) (Result.is_ok r = yes) (fun () -> match r with Ok () -> "it is accepted" | Error why -> why)
  in
  let mod2 = "Integer / fn((a, b), mod(a - b, 2) = 0)" in
  List.iter (told_law true)
    [ ("Integer", "let(q => (7000, Integer, fn((a, b), mod(a - b, 2) = 0)), fn(x, not(q(x))))");
      ("Integer", "let(i => (7001, Integer, +, 0), fn(x, (x + i(x)) = 0))");
      ("Integer", "let(Q => " ^ mod2 ^ ", l => (7002, Q, fn(x, mod(x, 2))), fn(x, l(class(Q)(x)) = mod(x, 2)))") ];
  List.iter (told_law false)
    [ (* not symmetric *)
      ("Integer", "let(q => (7000, Integer, fn((a, b), not(a > b))), fn(x, not(q(x))))");
      (* 1 is no identity for + *)
      ("Integer", "let(i => (7001, Integer, +, 1), fn(x, (x + i(x)) = 1))");
      (* 0 and 2 are in one class, and x differs for them *)
      ("Integer", "let(Q => " ^ mod2 ^ ", l => (7002, Q, fn(x, x)), fn(x, l(class(Q)(x)) = x))");
      (* a lift on a quotient that is not one *)
      ("Integer", "let(q => (7000, Integer, fn((a, b), not(a > b))), l => (7002, q, fn(x, 0)), fn(x, l(x) = 0))") ]

(* Laws about all structures of a kind, such as all groups, and about all types. *)
let kernel_structures () =
  let ctx = Interp.create (fst (recorder [])) in
  let w = Builtins.predicates ctx in
  let definitions =
    [ "Types => (fn((o, h, c, i), o))(Axm)";
      "Or2 => fn(a, fn(m, and(Tagged(m), match(map((\"left\", {1}), (\"right\", a)), m))))";
      "either => fn(f, fn(m, match(map((\"left\", left), (\"right\", fn(x, right(f(x))))), m)))";
      "F1 => fn((x, F, fmap), Functor(Axm, Axm, F, fn(f, if(x = 1, fmap(f), 0))))";
      "N1 => fn((x, F, fmap, G, gmap, e), NatTrans(Axm, Axm, (F, fmap), (G, gmap), fn(a, if(x = 1, e(a), 0))))" ]
  in
  let answer t law =
    let src = Printf.sprintf "let(%s, (%s, %s))" (String.concat ", " definitions) t law in
    match Eval.eval ctx (Interp.env_of (Value.new_module ".")) (Parser.file "" src) with
    | Tuple [ t; law ] ->
      Kernel_law.check (Laws.shape w) ~definitions:Laws.definitions ~same:w.same ~recursive:(Subtype.recursive w) ~facts:(fun () -> []) ~refute:Laws.refute t law
    | _ -> assert false
  in
  List.iter
    (fun (t, law) ->
      let r = answer t law in
      check (Printf.sprintf "the kernel follows: %s, %s" t law) (Result.is_ok r) (fun () -> match r with Ok () -> "" | Error why -> why))
    [ ("Group", "fn((S, op, e), inverse(S, op, e)(e) = e)");
      ("Group", "fn((S, op, e), sub(×(S, S), fn((x, y), inverse(S, op, e)(op(x, y)) = op(inverse(S, op, e)(y), inverse(S, op, e)(x)))))");
      ("Group", "fn((S, op, e), sub(×(S, S, S), fn((x, y, z), op(op(x, y), z) = op(x, op(y, z)))))");
      ("Group", "fn((S, op, e), Monoid(S, op, e))");
      ("Group", "fn((S, op, e), Group(S, fn((x, y), op(y, x)), e))");
      ("Group", "fn((S, op, e), sub(×(S, S), fn((x, y), S(op(x, y)))))");
      ("Monoid", "fn((S, op, e), Semigroup(S, op))");
      ("Monoid", "fn((S, op, e), sub(S, fn(x, op(e, op(x, e)) = x)))");
      ("Semigroup", "fn((S, op), Semigroup(S, fn((x, y), op(y, x))))");
      ("Semigroup", "fn((S, op), sub(×(S, S, S), fn((x, y, z), op(op(x, y), z) = op(x, op(y, z)))))");
      ("Magma", "fn((S, op), sub(×(S, S), fn((x, y), S(op(x, y)))))");
      ("Abelian", "fn((S, op, e), sub(×(S, S), fn((x, y), op(x, y) = op(y, x))))");
      ("Abelian", "fn((S, op, e), Group(S, op, e))");
      ("Abelian", "fn((S, op, e), sub(×(S, S), fn((x, y), op(op(x, y), inverse(S, op, e)(x)) = y)))");
      ("×(Group, Group)", "fn((g, h), (fn((S, op, e), (fn((T, o, i), Group(×(S, T), fn((p, q), (op(fst(p), fst(q)), o(snd(p), snd(q)))), (e, i))))(h)))(g))");
      ("Semiring", "fn((S, a, z, m, o), sub(×(S, S, S), fn((x, y, w), m(x, a(y, w)) = a(m(x, y), m(x, w)))))");
      ("Semiring", "fn((S, a, z, m, o), Monoid(S, a, z))");
      ("Ring", "fn((S, a, z, m, o), Abelian(S, a, z))");
      ("Ring", "fn((S, a, z, m, o), sub(S, fn(x, m(inverse(S, a, z)(o), x) = inverse(S, a, z)(x))))");
      ("Ring", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), or(x ≠ z, m(x, y) = z))))");
      ("Ring", "fn((S, a, z, m, o), sub(S, fn(x, or(x = z, x ≠ z))))");
      ("Ring", "fn((S, a, z, m, o), Semiring(S, a, z, m, o))");
      ("Field", "fn((S, a, z, m, o), Ring(S, a, z, m, o))");
      ("Field", "fn((S, a, z, m, o), o ≠ z)");
      ("Field", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), m(x, y) = m(y, x))))");
      ("Field", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), or(x = z, y = z, m(x, y) ≠ z))))");
      ("Field", "fn((S, a, z, m, o), Group(diff(S, {z}), m, o))");
      ("Field", "fn((S, a, z, m, o), sub(diff(S, {z}), fn(x, m(x, inverse(diff(S, {z}), m, o)(x)) = o)))");
      ("Field", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), or(x = z, m(m(x, y), inverse(diff(S, {z}), m, o)(x)) = y))))");
      ("Field", "fn((S, a, z, m, o), sub(S, fn(x, or(x = z, inverse(diff(S, {z}), m, o)(x) ≠ z))))");
      ("Types", "fn(a, sub(→(a, a), fn(f, sub(a, fn(x, a(f(f(x))))))))");
      ("×(Types, Types)", "fn((a, b), sub(×(→(a, b), a), fn((f, x), b(f(x)))))");
      ("Types", "fn(a, sub(a, fn(x, len([x, x]) = 2)))");
      ("Types", "fn(a, sub(Or2(a), fn(m, Or2(a)(m))))");
      ("{1}", "fn(x, F1(x, Or2, either))");
      ("{1}", "fn(x, F1(x, List, fn(f, fn(xs, lmap(f, xs)))))");
      ("{1}", "fn(x, F1(x, fn(a, ×(a, Number)), fn(f, fn((y, n), (f(y), n)))))");
      ("{1}", "fn(x, N1(x, List, fn(f, fn(xs, lmap(f, xs))), List, fn(f, fn(xs, lmap(f, xs))), fn(a, fn(xs, xs ++ xs))))");
      ("{1}", "fn(x, N1(x, fn(a, a), fn(f, f), Or2, either, fn(a, right)))");
      ("Tagged", "fn(m, match(map((\"a\", fn(x, true)), (_, fn(x, true))), m))");
      ("Tagged", "fn(m, Tagged(m))");
      ("Field", "fn((S, a, z, m, o), sub(diff(S, {z}), fn(x, (fn(i, a(i, i) = m(a(o, o), i)))(inverse(diff(S, {z}), m, o)(x)))))");
      ("Number", "fn(x, (fn(y, y + x) .. fn(y, x * y))(1) = (x * (1 + x)))");
      ("{1}", "fn(x, sub(fn(n, and(Number(n), (x / n) > 0)), fn(n, n > 0)))");
      ("{1}", "fn(x, Types({x}))") ];
  (* Each of these is false, or an error, for some structure or some type. *)
  List.iter
    (fun (t, law) ->
      check (Printf.sprintf "the kernel does not accept: %s, %s" t law) (Result.is_error (answer t law)) (fun () -> "it is accepted"))
    [ ("Monoid", "fn((S, op, e), Group(S, op, e))");
      ("Semigroup", "fn((S, op), sub(S, fn(x, x = x)))");
      ("Semigroup", "fn((S, op), sub(×(S, S), fn((x, y), op(x, y) = op(x, y))))");
      ("Semigroup", "fn((S, op), sub(×(S, S), fn((x, y), op(x, y) = op(y, x))))");
      ("Magma", "fn((S, op), Semigroup(S, op))");
      ("Magma", "fn((S, op), sub(×(S, S), fn((x, y), op(x, y) = op(x, y))))");
      ("Group", "fn((S, op, e), Abelian(S, op, e))");
      ("Group", "fn((S, op, e), sub(×(S, S), fn((x, y), inverse(S, op, e)(op(x, y)) = op(inverse(S, op, e)(x), inverse(S, op, e)(y)))))");
      ("Group", "fn((S, op, e), sub(S, fn(x, op(x, x) = e)))");
      ("Group", "fn((S, op, e), sub(S, fn(x, inverse(S, op, e)(x) = x)))");
      ("Group", "fn((S, op, e), sub(S, fn(x, x = e)))");
      ("Group", "fn((S, op, e), sub(S, fn(x, or(x = e, x ≠ e))))");
      ("Group", "fn((S, op, e), sub(S, fn(x, or(x = e, op(x, x) ≠ e))))");
      ("Group", "fn((S, op, e), not(Number(e)))");
      ("Group", "fn((S, op, e), sub(S, fn(x, not(Tagged(x)))))");
      ("Group", "fn((S, op, e), sub(S, Number))");
      ("Group", "fn((S, op, e), S(1))");
      ("Group", "fn((S, op, e), Ring(S, op, e, op, e))");
      ("Group", "fn((S, op, e), Group(S, fn((x, y), op(x, inverse(S, op, e)(y))), e))");
      ("Abelian", "fn((S, op, e), sub(S, fn(x, op(x, x) = x)))");
      ("Monoid", "fn((S, op, e), sub(×(S, S), fn((x, y), op(x, y) = op(y, x))))");
      ("Monoid", "fn((S, op, e), sub(S, fn(x, inverse(S, op, e)(x) = x)))");
      ("Monoid", "fn((S, op, e), sub(S, fn(x, op(x, inverse(S, op, e)(x)) = e)))");
      ("Abelian", "fn((S, op, e), sub(S, fn(x, inverse(S, fn((x, y), op(op(x, y), x)), e)(x) = inverse(S, op, e)(x))))");
      ("×(Group, Group)", "fn((g, h), (fn((S, op, e), (fn((T, o, i), e = i))(h)))(g))");
      ("×(Group, Group)", "fn((g, h), (fn((S, op, e), (fn((T, o, i), sub(S, T)))(h)))(g))");
      ("×(Group, Group)", "fn((g, h), (fn((S, op, e), (fn((T, o, i), e ≠ i))(h)))(g))");
      ("×(Group, Group)", "fn((g, h), (fn((S, op, e), (fn((T, o, i), sub(S, fn(x, S(o(x, x))))))(h)))(g))");
      ("Semiring", "fn((S, a, z, m, o), Ring(S, a, z, m, o))");
      ("Semiring", "fn((S, a, z, m, o), sub(S, fn(x, or(x = z, x ≠ z))))");
      ("Semiring", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), m(x, y) = m(y, x))))");
      ("Ring", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), m(x, y) = m(y, x))))");
      ("Ring", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), or(x = z, y = z, m(x, y) ≠ z))))");
      ("Ring", "fn((S, a, z, m, o), o ≠ z)");
      ("Ring", "fn((S, a, z, m, o), Field(S, a, z, m, o))");
      ("Ring", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), or(x = y, x ≠ y))))");
      ("Ring", "fn((S, a, z, m, o), sub(S, fn(x, or(x = z, a(x, x) ≠ z))))");
      ("Ring", "fn((S, a, z, m, o), sub(S, fn(x, m(x, x) = x)))");
      ("Ring", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), or(m(x, y) ≠ z, m(y, x) = z))))");
      ("Field", "fn((S, a, z, m, o), a(o, o) ≠ z)");
      ("Field", "fn((S, a, z, m, o), a(o, a(o, o)) = z)");
      ("Field", "fn((S, a, z, m, o), Group(S, m, o))");
      ("Field", "fn((S, a, z, m, o), sub(S, fn(x, m(x, inverse(diff(S, {z}), m, o)(x)) = o)))");
      ("Field", "fn((S, a, z, m, o), sub(diff(S, {z}), fn(x, a(x, o) ≠ z)))");
      ("Field", "fn((S, a, z, m, o), sub(diff(S, {z}), fn(x, inverse(diff(S, {z}), m, o)(x) = x)))");
      ("Field", "fn((S, a, z, m, o), sub(×(diff(S, {z}), diff(S, {z})), fn((x, y), diff(S, {z})(a(x, y)))))");
      ("Field", "fn((S, a, z, m, o), sub(diff(S, {z}), fn(x, S(inverse(diff(S, {o}), m, o)(x)))))");
      ("Field", "fn((S, a, z, m, o), sub(S, fn(x, or(x = z, x = o))))");
      ("Types", "fn(a, sub(a, fn(x, x = x)))");
      ("Types", "fn(a, sub(a, fn(x, [x] = [x])))");
      ("Types", "fn(a, sub(a, Number))");
      ("Types", "fn(a, not(sub(a, {})))");
      ("Types", "fn(a, sub(a, fn(x, not(Number(x)))))");
      ("Types", "fn(a, sub(→(a, a), fn(f, sub(a, fn(x, f(x) = x)))))");
      ("×(Types, Types)", "fn((a, b), sub(a, b))");
      ("×(Types, Types)", "fn((a, b), sub(→(a, b), fn(f, sub(a, fn(x, a(f(x)))))))");
      ("Types", "fn(a, sub(Or2(a), fn(m, tag(m) = \"left\")))");
      ("Types", "fn(a, sub(Or2(a), fn(m, match(map((\"left\", fn(x, true))), m))))");
      ("{1}", "fn(x, F1(x, List, fn(f, fn(xs, []))))");
      ("{1}", "fn(x, F1(x, List, fn(f, fn(xs, if(xs = [], [], lmap(f, tail(xs)))))))");
      ("{1}", "fn(x, F1(x, Or2, fn(f, fn(m, left(1)))))");
      ("{1}", "fn(x, F1(x, fn(a, ×(a, a)), fn(f, fn((y, z), (f(z), f(y))))))");
      ("{1}", "fn(x, F1(x, fn(a, →(a, Number)), fn(f, fn(g, g))))");
      ("{1}", "fn(x, N1(x, List, fn(f, fn(xs, lmap(f, xs))), fn(a, a), fn(f, f), fn(a, head)))");
      ("{1}", "fn(x, N1(x, Or2, either, fn(a, a), fn(f, f), fn(a, fn(m, match(map((\"left\", id), (\"right\", id)), m)))))");
      ("{1}", "fn(x, N1(x, fn(a, a / fn((x, y), x = y)), fn(f, id), fn(a, a), fn(f, f), fn(a, id)))");
      ("Tagged", "fn(m, match(map((\"a\", fn(x, true))), m))");
      ("Tagged", "fn(m, match(map((\"a\", fn(x, true)), (_, fn(x, false))), m))");
      ("Tagged", "fn(m, Number(match(map((_, id)), m)))");
      ("Field", "fn((S, a, z, m, o), sub(diff(S, {z}), fn(x, (fn(i, a(i, o) = m(a(o, o), i)))(inverse(diff(S, {z}), m, o)(x)))))");
      ("Field", "fn((S, a, z, m, o), sub(diff(S, {z}), fn(x, (fn(i, m(i, i) = i))(inverse(diff(S, {z}), m, o)(x)))))");
      ("Field", "fn((S, a, z, m, o), sub(diff(S, {z}), fn(x, x = o)))");
      ("Field", "fn((S, a, z, m, o), sub(S, fn(x, or(a(x, o) ≠ z, x = z))))");
      ("Field", "fn((S, a, z, m, o), sub(S, fn(x, or(a(x, o) ≠ z, x = o))))");
      ("Field", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), or(m(x, y) ≠ z, and(x = z, y = z)))))");
      ("Field", "fn((S, a, z, m, o), a(o, o) = z)");
      ("Field", "fn((S, a, z, m, o), Magma(diff(S, {z}), a))");
      ("Field", "fn((S, a, z, m, o), S(on(diff(S, {z}), fn(x, x))(z)))");
      ("Field", "fn((S, a, z, m, o), diff(Number, S)(1))");
      ("Field", "fn((S, a, z, m, o), diff(S, {z})(1))");
      ("Ring", "fn((S, a, z, m, o), sub(diff(S, {z}), fn(x, S(inverse(diff(S, {z}), m, o)(x)))))");
      ("Semiring", "fn((S, a, z, m, o), sub(S, fn(x, S(inverse(S, a, z)(x)))))");
      ("Monoid", "fn((S, op, e), sub(S, fn(x, S(inverse(S, op, e)(x)))))");
      ("Group", "fn((S, op, e), sub(S, fn(x, S(inverse(S, op, x)(x)))))");
      ("Group", "fn((S, op, e), not(S(1)))");
      ("Group", "fn((S, op, e), sub(→(S, Number), fn(f, sub(S, fn(x, f(x) = f(e))))))");
      ("×(Group, Group)", "fn((g, h), (fn((S, op, e), (fn((T, o, i), S(op(i, e))))(h)))(g))");
      ("Transitive", "fn((S, rel), sub(×(S, S), fn((x, y), S(rel(x, y)))))");
      ("Types", "fn(a, sub(→(a, Number), fn(f, sub(×(a, a), fn((x, y), f(x) = f(y))))))");
      ("{1}", "fn(x, Types(x))");
      ("{1}", "fn(x, Types(map((1, x))))");
      ("{1}", "fn(x, sub(fn(xs, and(List(Number)(xs), len(lmap(fn(y, x / y), xs)) > 0)), fn(xs, head(xs) ≠ 0)))");
      ("{1}", "fn(x, and(not(sub(inter({x}, fn(y, sub(fn(n, (1 / (y - x)) > n), {}))), {})), x = 2))");
      ("Number", "fn(x, (fn(y, y + x) .. fn(y, x * y))(1) = (x + x))");
      ("Tagged", "fn(m, or(m = map((\"a\", 1)), match(map((\"a\", fn(x, false)), (_, fn(x, true))), m)))");
      ("×(Tagged, String)", "fn((m, s), match(map((s, fn(x, false)), (_, fn(x, true))), m))");
      ("Field", "fn((S, a, z, m, o), sub(×(S, S), fn((x, y), or(a(x, y) ≠ z, x = z, a(y, o) = z))))");
      ("Tagged", "fn(m, match(map((\"a\", fn(x, true)), (\"b\", fn(x, true))), m))");
      ("{1}", "fn(x, sub(fn(y, and(Number(y), head(lmap(fn(n, x / n), [1, y])) = 1)), fn(y, y ≠ 0)))") ]

(* `axm check` gives what is proven to the kernel. Running a file does not. *)
let kernel_check () =
  let verdict ~kernel src =
    Out_channel.with_open_bin (Lazy.force temp) (fun oc -> output_string oc src);
    Check.file ~kernel (Lazy.force temp)
  in
  let texts = function Check.Passed -> [] | Warned is -> List.map (fun (i : Check.issue) -> i.text) is | Rejected i -> [ "rejected: " ^ i.text ] in
  let gives src ~plain ~checked =
    List.iter
      (fun (kernel, want) ->
        let got = texts (verdict ~kernel src) in
        check (Printf.sprintf "with%s the kernel: %s" (if kernel then "" else "out") src)
          (List.length got = List.length want && List.for_all2 contains got want)
          (fun () -> "got: " ^ String.concat "; " got))
      [ (false, plain); (true, checked); (false, plain) ]
  in
  let hidden = "the kernel cannot follow the proof yet: a recursive function" in
  let pascal =
    "let(choose => on(×(Number, Integer), fn((n, k), if(k < 0, 0, if(k = 0, 1, (choose(n - 1, k - 1) * n) / k)))), claim(proof((n => Number, k => {0, 1, 2, 3, 4, 5, 6}), choose(n + 1, k) = (choose(n, k) + choose(n, k - 1))), "
  in
  gives "claim(proof(x => Number, (x + x) = (2 * x)), 1)" ~plain:[] ~checked:[];
  gives "claim(Group(Number, +, 0), 1)" ~plain:[] ~checked:[];
  (* A theorem with conditions that needs a step, and one that needs another
     theorem, are steps themselves. *)
  let squares =
    "let(Nonneg => fn(q, and(Number(q), not(q < 0))), \
     positive => proof((u => Nonneg, v => Nonneg), not((u * v) < 0)), \
     more => proof((r => Nonneg, s => Nonneg, not(r < s)), not((r * r) < (s * s)), (positive(r, r - s), positive(s, r - s))), \
     less => proof((r => Nonneg, s => Nonneg, (r * r) < (s * s)), r < s, more), "
  in
  gives (squares ^ "proof((r => Nonneg, s => Nonneg, not(r < s)), not(((r * r) + 1) < (s * s)), more(r, s)))") ~plain:[] ~checked:[];
  gives (squares ^ "proof((r => Nonneg, s => Nonneg, (r * r) < (s * s)), r < (s + 1), less(r, s)))") ~plain:[] ~checked:[];
  (* A function that counts the steps of another one: only its results are whole. *)
  gives
    "let(Nat => fn(n, and(Integer(n), not(n < 0))), Pos => fn(e, and(Number(e), e > 0)), \
     width => fn((w, n), if(n = 0, w, width(w / 2, n - 1))), \
     halvings => fn((w, k), if(or(not(1 < w), k = 0), 0, 1 + halvings(w / 2, k - 1))), \
     proof((k => Nat, w => Pos, not((k + 1) < w)), not(1 < width(w, halvings(w, k)))))" ~plain:[] ~checked:[];
  (* A result of a recursive function, and a function, as the argument of an unknown one *)
  let sets =
    "let(Nat => fn(n, and(Integer(n), not(n < 0))), Test => functions(Number, {true, false}), F => functions(Number, Number), Set => functions(F, {true, false}), \
     go => fn((c, x, n), if(n = 0, x, go(c, if(c(x + n), x + n, x), n - 1))), \
     Has => fn((T, p), sub(F, fn(f, or(not(T(f)), p < f(0))))), "
  in
  gives (sets ^ "proof((n => Nat, c => Test, x => Number, c(x)), c(go(c, x, n))))") ~plain:[] ~checked:[];
  gives (sets ^ "proof((T => Set, f => F, Has(T, 1), T(f)), 0 < f(0)))") ~plain:[] ~checked:[];
  gives (sets ^ "proof((T => Set, Has(T, 1)), Has(T, 0)))") ~plain:[] ~checked:[];
  gives (sets ^ "proof((T => Set, Has(T, 0)), Has(T, 1)))") ~plain:[ "rejected: " ] ~checked:[ "rejected: " ];
  gives (sets ^ "proof((T => Set, f => F, g => F, T(f)), T(g)))") ~plain:[ "rejected: " ] ~checked:[ "rejected: " ];
  (* A function that is only about 0, 1, 2, ..., asked by a recursive one *)
  let first =
    "let(Nat => fn(n, and(Integer(n), not(n < 0))), Test => functions(Nat, {true, false}), \
     first => fn((c, k, n), if(k = 0, n, if(c(n), n, first(c, k - 1, n + 1)))), "
  in
  gives (first ^ "is => proof((k => Nat, c => Test, n => Nat), not(first(c, k, n) < n)), proof((k => Nat, c => Test, n => Nat, c(n + k)), c(first(c, k, n)), is))") ~plain:[] ~checked:[];
  gives (first ^ "proof((k => Nat, c => Test, n => Nat), c(first(c, k, n))))") ~plain:[ "rejected: " ] ~checked:[ "rejected: " ];
  (* A step that is easy to prove without what is known about recursive functions *)
  let terms =
    "let(Nat => fn(n, and(Integer(n), not(n < 0))), Nonneg => fn(q, and(Number(q), not(q < 0))), \
     term => fn((q, k), if(k = 0, 1, (term(q, k - 1) * q) / k)), series => fn((q, k), if(k = 0, 0, series(q, k - 1) + term(q, k - 1))), \
     tn => proof((q => Number, k => Nat), Number(term(q, k))), sn => proof((q => Number, k => Nat), Number(series(q, k)), tn), "
  in
  gives
    (terms ^ "proof((b => Nat, n => Nat, series(b, n) < term(b, n)), not(b < 0), (sn(b, n), tn(b, n), Nonneg(b))))") ~plain:[] ~checked:[];
  gives
    (terms ^ "proof((b => Nat, n => Nat, series(b, n) < term(b, n)), 0 < b, (sn(b, n), tn(b, n), 0 < b)))") ~plain:[ "rejected: " ] ~checked:[ "rejected: " ];
  (* What follows from an assumption is checked too. *)
  let slow = "let(Nat => fn(n, and(Integer(n), not(n < 0))), up => fn(n, if(n = 0, 0, (n * n * n) + up(n - 1))), to => fn(n, if(n = 0, 0, n + to(n - 1))), " in
  let note = "this is an assumption, not an axiom" in
  gives (slow ^ "law => assumption(n => Nat, up(n) = (to(n) * to(n))), next => proof(n => Nat, (up(n) + 1) = ((to(n) * to(n)) + 1), law), proof(n => Nat, (up(n) + 2) = ((to(n) * to(n)) + 2), next(n)))")
    ~plain:[ note ] ~checked:[ note ];
  let search = "let(Big => fn(n, and(Integer(n), n > 1)), has => fn((n, d), if(d < 2, false, or(mod(n, d) = 0, has(n, d - 1)))), " in
  gives (search ^ "odd => assumption(n => Big, not(has((n * n * n * n * n * n) + 1091, 7))), proof(n => Big, has((n * n) + 1, n + 1) = has(1 + (n * n), 1 + n)))") ~plain:[ "rejected: this assumption is false" ] ~checked:[ "rejected: " ];
  gives "claim(Functor(Axm, Axm, List, fn(f, fn(xs, lmap(f, xs)))), 1)" ~plain:[] ~checked:[];
  gives (pascal ^ "1))") ~plain:[] ~checked:[ hidden ];
  (* Next to other warnings, in the order of the program *)
  gives (pascal ^ "map((1, 1), (2, 1 / 0))(1)))") ~plain:[ "division by zero" ] ~checked:[ hidden; "division by zero" ];
  (* `axm check --strict` counts the proofs that the kernel does not follow, and
     only those: a division that may be by zero is still only a warning. *)
  let not_followed src n =
    let got = Check.not_followed (verdict ~kernel:true src) in
    check (Printf.sprintf "%d not followed: %s" n src) (got = n) (fun () -> Printf.sprintf "got %d" got)
  in
  not_followed (pascal ^ "1))") 1;
  not_followed (pascal ^ "map((1, 1), (2, 1 / 0))(1)))") 1;
  not_followed "claim(proof(x => Number, (x + x) = (2 * x)), 1)" 0;
  not_followed "map((1, 1), (2, 1 / 0))(1)" 0;
  (* What is rejected stays that way. *)
  gives "claim(proof(x => Number, (x + x) = (3 * x)), 1)" ~plain:[ "rejected: " ] ~checked:[ "rejected: " ];
  gives (pascal ^ "1 / 0))") ~plain:[ "rejected: division by zero" ] ~checked:[ "rejected: division by zero" ]

(* Lists of any length, recursive functions and recursive types. The laws that
   are false come with a value for which running them does not give `true`. *)
let kernel_induction () =
  let new_ctx () = Interp.create (fst (recorder [])) in
  let ctx = new_ctx () in
  let value ?(ctx = ctx) src = Eval.eval ctx (Interp.env_of (Value.new_module ".")) (Parser.file "" src) in
  let w = Builtins.predicates ctx in
  let functions =
    [ "Nat => fn(n, and(Integer(n), not(n < 0)))"; "size => fn(xs, if(xs = [], 0, 1 + size(tail(xs))))";
      "app => fn((xs, ys), if(xs = [], ys, [head(xs)] ++ app(tail(xs), ys)))"; "rev => fn(xs, if(xs = [], [], rev(tail(xs)) ++ [head(xs)]))";
      "onto => fn((xs, done), if(xs = [], done, onto(tail(xs), [head(xs)] ++ done)))"; "total => fn(xs, if(xs = [], 0, head(xs) + total(tail(xs))))";
      "map2 => fn((f, xs), if(xs = [], [], [f(head(xs))] ++ map2(f, tail(xs))))";
      "fmap => fn(f, fn(xs, if(xs = [], [], [f(head(xs))] ++ fmap(f)(tail(xs)))))"; "up_to => fn(n, if(n = 0, [], up_to(n - 1) ++ [n]))";
      "copies => fn((n, x), if(n = 0, [], [x] ++ copies(n - 1, x)))"; "sum_to => fn(n, if(n = 0, 0, n + sum_to(n - 1)))";
      "evens => fn(xs, if(xs = [], true, and(mod(head(xs), 2) = 0, evens(tail(xs)))))";
      "zip2 => fn((xs, ys), if(or(xs = [], ys = []), [], [(head(xs), head(ys))] ++ zip2(tail(xs), tail(ys))))"; "lost => fn(xs, lost(xs) ++ [1])";
      "hole => fn(xs, if(xs = [], 0, (1 / head(xs)) + hole(tail(xs))))";
      "twice => fn(f, fn(xs, if(xs = [], [], [f(head(xs)), f(head(xs))] ++ twice(f)(tail(xs)))))";
      "same => fn(xs, if(xs = [], [], [head(xs)] ++ same(tail(xs))))"; "last_a => fn(n, if(n = 0, 'a', if(n < 0, 0, last_a(n - 1))))";
      "letter => fn(n, if(n = 0, 'a', n + size([])))"; "forever => fn(n, forever(n + 1))"; "up => fn(n, if(n > 10, 0, up(n + 1)))";
      "down => fn(n, if(n = 0, 0, down(n - 2)))"; "mixed => fn(n, if((0 - n) < 0, mixed(n - 1) ++ [n], ['a']))"; "pos => fn(x, x > 0)";
      "inv => fn(x, (1 / x) > 0)"; "Down => fn(n, and(Integer(n), or((0 - n) < 0, n = 0)))"; "bad => fn(n, if(n = 0, 'a', bad(n - 1) + 1))";
      "mix => fn(n, if(n < 0, 'a', if(n = 0, 0, mix(n - 1) + 1)))"; "frac => fn(n, if(n = 0, 1 / 2, frac(n - 1)))";
      "zeno => fn(x, if(x = 0, 0, zeno(x / 2)))"; "around => fn(t, if(Number(t), 0, around((snd(t), fst(t)))))";
      "first_a => fn(n, if(n = 0, 'a', if(n = 1, 0, first_a(n - 1) + 1)))"; "Tree => fn(t, or(Number(t), ×(Tree, Tree)(t)))";
      "mirror => fn(t, if(Number(t), t, (mirror(snd(t)), mirror(fst(t)))))"; "leaves => fn(t, if(Number(t), 1, leaves(fst(t)) + leaves(snd(t))))";
      "even => fn(n, if(n = 0, true, if(n = 1, false, even(n - 2))))" ]
  in
  let names e = Printf.sprintf "let(%s, %s)" (String.concat ", " functions) e in
  let answer refute t law =
    match value (names (Printf.sprintf "(%s, %s)" t law)) with
    | Tuple [ t; law ] -> Kernel_law.check (Laws.shape w) ~definitions:Laws.definitions ~same:w.same ~recursive:(Subtype.recursive w) ~facts:(fun () -> []) ~refute t law
    | _ -> assert false
  in
  List.iter
    (fun (t, law) ->
      let r = answer Laws.refute t law in
      check (Printf.sprintf "the kernel follows: %s, %s" t law) (Result.is_ok r) (fun () -> match r with Ok () -> "" | Error why -> why))
    [ ("List(Number)", "fn(xs, size(xs) = len(xs))"); ("×(List(Number), List(Number))", "fn((xs, ys), app(xs, ys) = (xs ++ ys))");
      ("×(List(Number), List(Number))", "fn((xs, ys), size(xs ++ ys) = (size(xs) + size(ys)))");
      ("×(List(Number), List(Number))", "fn((xs, ys), rev(xs ++ ys) = (rev(ys) ++ rev(xs)))");
      ("×(List(Number), Number)", "fn((xs, a), rev(xs ++ [a]) = ([a] ++ rev(xs)))"); ("List(Number)", "fn(xs, len(rev(xs)) = len(xs))");
      ("String", "fn(s, len(rev(s)) = len(s))"); ("List(Number)", "fn(xs, same(xs) = xs)");
      ("×(List(Number), List(Number))", "fn((xs, ys), not(len(zip2(xs, ys)) > len(xs)))"); ("List(Nat)", "fn(xs, not(total(xs) < 0))");
      ("×(List(Number), List(Number))", "fn((xs, ys), onto(xs, ys) = (rev(xs) ++ ys))"); ("List(Number)", "fn(xs, total(xs) = fold(+, 0, xs))");
      ("×(List(Number), List(Number))", "fn((xs, ys), fold(+, 0, xs ++ ys) = (fold(+, 0, xs) + fold(+, 0, ys)))");
      ("×(List(Number), List(Number))", "fn((xs, ys), fold(*, 1, xs ++ ys) = (fold(*, 1, xs) * fold(*, 1, ys)))");
      ("×(Number, List(Number))", "fn((a, xs), fold(fn((n, x), n + 1), a, xs) = (a + len(xs)))"); ("List(Number)", "fn(xs, lmap(id, xs) = xs)");
      ("List(Number)", "fn(xs, len(lmap(fn(x, x > 1), xs)) = len(xs))");
      ("List(Number)", "fn(xs, lmap(fn(x, x + 1), lmap(fn(x, 2 * x), xs)) = lmap(fn(x, (2 * x) + 1), xs))");
      ("×(List(Number), List(Number))", "fn((xs, ys), lmap(fn(x, 2 * x), xs ++ ys) = (lmap(fn(x, 2 * x), xs) ++ lmap(fn(x, 2 * x), ys)))");
      ("×(Number, List(Number))", "fn((k, xs), fold(+, 0, lmap(fn(x, k * x), xs)) = (k * fold(+, 0, xs)))");
      ("×(Number, List(Number))", "fn((k, xs), map2(fn(x, k * x), xs) = lmap(fn(x, x * k), xs))");
      ("List(Number)", "fn(xs, not(len(filter(fn(x, x > 0), xs)) > len(xs)))"); ("List(Number)", "fn(xs, fold(+, 0, filter(fn(x, x > 0), xs)) > -1)");
      ("List(Integer)", "fn(xs, evens(lmap(fn(x, 2 * x), xs)))");
      ("List(List(Number))", "fn(xs, len(fold(cat, [], xs)) = fold(+, 0, lmap(len, xs)))"); ("Nat", "fn(n, len(up_to(n)) = n)");
      ("Nat", "fn(n, fold(+, 0, up_to(n)) = sum_to(n))"); ("×(Nat, Number)", "fn((n, x), total(copies(n, x)) = (n * x))");
      ("Tree", "fn(t, mirror(mirror(t)) = t)"); ("Tree", "fn(t, leaves(mirror(t)) = leaves(t))"); ("Tree", "fn(t, Tree(mirror(t)))");
      ("List(Number)", "fn(xs, (xs = []) = (len(xs) = 0))"); ("×(List(Number), List(Number))", "fn((xs, ys), (xs = ys) = (ys = xs))");
      ("List(Number)", "fn(xs, or(xs = [], xs = ([head(xs)] ++ tail(xs))))");
      ("×(Nat, List(Number))", "fn((n, xs), (take(n, xs) ++ snd(split(xs, n))) = xs)");
      ("×(Integer, Integer)", "fn((n, k), or(n < 0, sum_to(n) = ((n * (n + 1)) / 2)))");
      ("×(Nat, List(Number))", "fn((n, xs), not(len(take(n, xs)) > n))"); ("Number", "fn(x, map((x, 1), (x + 1, 2))(x) = 1)");
      ("fn((x, y), and(not(Number(x)), x = y))", "fn((x, y), not(Number(y)))");
      ("×(List(Number), List(fn(x, or(Number(x), x = ()))))", "fn((xs, ys), or(xs ≠ ys, List(Number)(ys)))");
      ("List(Number)", "fn(xs, or(xs = [], (len(tail(xs)) + 1) = len(xs)))"); ("Nat", "fn(n, mix(n) = n)");
      ("List(Number)", "fn(xs, or(len(xs) < 2, tail(xs) ≠ []))");
      ("fn(xs, and(List(Number)(xs), List(Number)(filter(pos, xs))))", "fn(xs, not(len(filter(pos, xs)) > len(xs)))");
      ("×(List(Number), List(Number), List(Number))", "fn((xs, ys, zs), or(xs ≠ (ys ++ xs ++ zs), ys = []))") ];
  let rejects (t, law) =
    check (Printf.sprintf "the kernel does not accept: %s, %s" t law) (answer Laws.refute t law <> Ok ()) (fun () -> "it is accepted")
  in
  List.iter
    (fun (t, law, v) ->
      let name = Printf.sprintf "the kernel does not accept: %s, %s" t law in
      let is_true f = match value ~ctx:(new_ctx ()) (names (Printf.sprintf "(%s)(%s)" f v)) with Bool b -> b | _ -> false | exception (Ast.Error _ | Stack_overflow) -> false in
      check (name ^ ", for a value of this type") (is_true t) (fun () -> v);
      check (name ^ ", which is false") (not (is_true law)) (fun () -> v);
      check (name ^ ", without reasons") (answer (fun ~whole:_ _ -> None) t law <> Ok ()) (fun () -> "it is accepted");
      rejects (t, law))
    [ ("List(Number)", "fn(xs, size(xs) = (len(xs) + 1))", "[]"); ("List(Number)", "fn(xs, rev(xs) = xs)", "[1, 2]");
      ("List(Number)", "fn(xs, len(xs) < 3)", "[1, 2, 3]"); ("List(Number)", "fn(xs, or(xs = [], total(xs) ≠ 0))", "[0]");
      ("×(List(Number), List(Number))", "fn((xs, ys), (xs ++ ys) = (ys ++ xs))", "([1], [2])"); ("Nat", "fn(n, sum_to(n) = (n * n))", "2");
      ("Nat", "fn(n, sum_to(n) = (1 + ((n * (n + 1)) / 2)))", "0"); ("List(Number)", "fn(xs, fold(+, 0, xs) = fold(*, 1, xs))", "[]");
      ("List(Number)", "fn(xs, filter(fn(x, x > 0), xs) = xs)", "[0]"); ("List(Number)", "fn(xs, lmap(fn(x, x + 1), xs) = xs)", "[0]");
      ("×(List(Number), List(Number))", "fn((xs, ys), fold(-, 0, xs ++ ys) = (fold(-, 0, xs) + fold(-, 1, ys)))", "([], [])");
      ("List(Number)", "fn(xs, List(fn(x, x > 0))(xs))", "[0]"); ("List(Number)", "fn(xs, len(filter(fn(x, x > 0), xs)) = len(xs))", "[0]");
      ("List(Integer)", "evens", "[1]"); ("×(List(Number), List(Number))", "fn((xs, ys), len(zip2(xs, ys)) = len(xs))", "([1], [])");
      ("List(Number)", "fn(xs, head(xs) = head(xs))", "[]"); ("List(Number)", "fn(xs, hole(xs) = hole(xs))", "[0]");
      ("List(Number)", "fn(xs, len(lmap(fn(x, 1 / x), xs)) = len(xs))", "[0]"); ("Integer", "fn(n, len(take(n, [1])) < 2)", "-1");
      ("List(Number)", "fn(xs, fold(+, just(1), xs) ≠ 0)", "[1]"); ("List(Number)", "fn(xs, len(filter(id, xs)) > -1)", "[1]");
      ("fn((x, y), and(Number(x), Number(y), head(lmap(fn(z, 1 / z), [x, y])) = 1))", "fn((x, y), y ≠ 0)", "(1, 0)");
      ("fn((x, y), and(Number(x), Number(y), head(filter(fn(z, (1 / z) > 0), [x, y])) = 1))", "fn((x, y), y ≠ 0)", "(1, 0)");
      ("fn((x, xs), and(List(Number)(xs), fold(+, x, xs) = x))", "fn((x, xs), Number(x))", "('a', [])");
      ("fn((x, xs), and(List(Number)(xs), fold(cat, x, lmap(fn(y, [y]), xs)) = x))", "fn((x, xs), List(Number)(x))", "(1, [])");
      ("fn(n, and(Nat(n), last_a(n) = 'a'))", "fn(n, last_a(n) = 0)", "0");
      ("fn(n, and(Nat(n), letter(n) = letter(n)))", "fn(n, letter(n) = n)", "0");
      ("fn(n, and(Nat(n), or(n = 0, letter(n) = n)))", "fn(n, (letter(n) + 0) = n)", "0"); ("Nat", "fn(n, down(2 * n) = n)", "1");
      ("×(List(Number), List(Number))", "fn((xs, ys), (xs = ys) = (len(xs) = len(ys)))", "([1], [2])");
      ("×(List(Number), List(Number), List(Number))", "fn((xs, ys, zs), (xs = ys) = (xs = zs))", "([1], [1], [2])");
      ("×(List(Number), List(Number))", "fn((xs, ys), or(xs = ys, tail([1] ++ xs) = ys))", "([1], [2])");
      ("×(Number, List(Number))", "fn((x, xs), or(xs = [], ([x] ++ tail(xs)) = xs))", "(1, [2])");
      ("List(Number)", "fn(xs, or(xs = [], len(tail(xs)) = len(xs)))", "[1]"); ("List(Number)", "fn(xs, or(xs = [], len(tail(xs)) = 0))", "[1, 2]");
      ("List(Number)", "fn(xs, filter(fn(x, x > 0), [1, 0] ++ xs) = ([1, 0] ++ filter(fn(x, x > 0), xs)))", "[]");
      ("List(List(Number))", "fn(xs, fold(cat, [1], xs) = (fold(cat, [], xs) ++ [1]))", "[[2]]");
      ("×(Nat, List(Number))", "fn((n, xs), len(snd(split(xs, n))) = n)", "(1, [])");
      ("×(Nat, List(Number))", "fn((n, xs), or(n > len(xs), len(snd(split(xs, n))) = n))", "(1, [1])");
      ("List(Number)", "fn(xs, tail(xs) = tail(xs))", "[]");
      ("List(fn(x, or(Number(x), x = ())))", "fn(xs, rev([()] ++ tail([1] ++ xs)) = rev([1] ++ xs))", "[]");
      ("×(List(Number), List(fn(x, or(Number(x), x = ()))))", "fn((xs, ys), or(xs ≠ ys, ys = [()]))", "([], [])");
      ("fn(x, true)", "fn(x, fst((x, id)) = snd((x, id)))", "1"); ("Tree", "fn(t, mirror(t) = t)", "(1, 2)");
      ("Tree", "fn(t, leaves(t) < 3)", "((1, 2), 3)");
      ("fn(n, and(Nat(n), first_a(n) = first_a(n)))", "fn(n, and(first_a(n) ≠ 'a', first_a(n + 2) > 0))", "0");
      ("Nat", "fn(n, bad(n) = bad(n))", "1");
      ("fn((n, k), and(Integer(k), or(-(0, k) < 0, true), Nat(n), mix(k) = mix(k)))", "fn((n, k), and(mix(n) = mix(n), k > -1))", "(0, -1)");
      ("Down", "fn(n, Integer(frac(n)))", "0"); ("Down", "fn(n, List(Number)(mixed(n)))", "0");
      ("fn(xs, and(List(Number)(xs), len(take(1, filter(inv, xs))) = 1))", "fn(xs, len(filter(inv, xs)) > -1)", "[1, 0]");
      ("×(List(Number), List(Number), List(Number))", "fn((xs, ys, zs), or(xs = ys, xs ≠ zs))", "([], [1], [])");
      ("fn((x, y, z), and(x ≠ y, x = z))", "fn(_, false)", "(1, 2, 1)"); ("fn((x, y), true)", "fn((x, y), or(x = y, x ≠ y))", "(id, succ)");
      ("×(List(Number), List(Number), List(Number), List(Number))", "fn((xs, ys, zs, ws), or((len(xs) + len(ys)) > 0, (len(zs) + len(ws)) ≠ 1, (xs ++ ys) = (zs ++ ws)))", "([], [], [1], [])");
      ("fn(xs, and(List(Number)(xs), List(Number)(filter(pos, xs))))", "fn(xs, len(filter(pos, xs)) = len(xs))", "[0]");
      ("Number", "fn(x, filter(fn(y, y > 0), [x]) = [x])", "0");
      ("×(Nat, List(Number))", "fn((n, xs), or(n = 0, not(n < len(xs)), len(snd(split(xs, n))) = n))", "(1, [1, 1, 1])") ];
  (* With the help of what is proven before *)
  let pair (t, law) = Printf.sprintf "(%s, %s)" t law and read = function Value.Tuple [ t; law ] -> (t, law) | _ -> assert false in
  let nums = "List(Number)" and twice = "fn(xs, rev(rev(xs)) = xs)" in
  let helped ?(forget = false) ?(t = nums) ?(law = twice) name yes facts =
    let all = match value (names (Printf.sprintf "[%s]" (String.concat ", " (List.map pair ((t, law) :: facts))))) with
      | Cons _ as l -> List.map read (Option.get (w.cells l))
      | _ -> assert false
    in
    if forget then Laws.theorems := [];
    let (t, law), facts = (List.hd all, fun () -> List.tl all) in
    let r = Kernel_law.check (Laws.shape w) ~definitions:Laws.definitions ~same:w.same ~recursive:(Subtype.recursive w) ~facts:(fun () -> [ facts () ]) ~refute:Laws.refute t law in
    check ("the kernel, " ^ name) (Result.is_ok r = yes) (fun () -> match r with Ok () -> "it is accepted" | Error why -> why)
  in
  let at_end = "fn((xs, a), rev(xs ++ [a]) = ([a] ++ rev(xs)))" in
  helped "a law without the fact that it needs" false [];
  helped "a law with this fact" true [ ("×(List(Number), Number)", at_end) ];
  let two_lists = "fn((xs, ys), rev(xs ++ ys) = (rev(ys) ++ rev(xs)))" in
  helped "a law with a fact about two lists" true [ ("×(List(Number), List(Number))", two_lists) ];
  helped "a law with a fact about too few lists" false [ ("×(List(Number), {[]})", two_lists) ];
  helped "a law with a fact about too few values" false [ ("×(List(Number), {0})", at_end) ];
  helped "a fact about nothing" false ~law:"fn(xs, size(xs) = 0)" [ ("{}", "fn(x, false)"); ("{0}", "fn(x, x = 0)") ];
  let thm = "let(t => proof((n => Nat), sum_to(n) = ((n * (n + 1)) / 2)), fn(n, claim(t(%s), true, (2 * sum_to(%s)) = (n * (n + 1)))))" in
  let with_theorem at = Scanf.format_from_string thm "%s%s" |> fun f -> Printf.sprintf f at "n" in
  helped "a law with a theorem" true ~t:"Nat" ~law:(with_theorem "n") [];
  let signs = "let(t => proof((k => Integer), or(not(k < 0), mix(k) = 'a')), fn((n, k), claim(t(k), true, %s)))" in
  (* The cases with k < 0 come last. *)
  let late = "fn((n, k), and(Integer(k), or(-(0, k) < 0, true), Nat(n)))" in
  let with_signs law = Printf.sprintf (Scanf.format_from_string signs "%s") law in
  helped "a law with a theorem by cases" true ~t:late ~law:(with_signs "or(k > -1, mix(k) = 'a')") [];
  helped "a theorem of which more is taken than it says" false ~t:late ~law:(with_signs "and(mix(n) = mix(n), or(k > -1, mix(k) ≠ 'a'))") [];
  helped "a theorem about something else" false ~t:"Nat" ~law:(with_theorem "n - 1") [];
  helped "a theorem that the kernel did not accept" false ~forget:true ~t:"Nat" ~law:(with_theorem "n") [];
  (* These do not end for some value. *)
  List.iter rejects
    [ ("Integer", "fn(n, sum_to(n) = sum_to(n))"); ("List(Number)", "fn(xs, lost(xs) = lost(xs))"); ("Nat", "fn(n, down(n) = 0)");
      ("Number", "fn(n, up_to(n) = up_to(n))"); ("Integer", "fn(n, or(n > 5, even(n), even(n - 1)))"); ("Nat", "fn(n, or(forever(n) = 1, true))");
      ("List(Number)", "fn(xs, lost(xs) = [])"); ("Integer", "fn(n, up(n) = 1)"); ("fn(x, and(Number(x), not(x < 0)))", "fn(x, zeno(x) = 0)");
      ("Tree", "fn(t, around(t) = 0)") ]

(* With names of groups as arguments, only those run. The slow ones come first, so
   that none of them is left alone at the end. *)
let () =
  let parts n name run = List.init n (fun k -> (name, run (k + 1, n))) in
  groups
    (parts 6 "random" (fun part -> random ~part 30_000)
    @ parts 2 "random_library" (fun part -> random ~library:true ~part 6_000)
    @ [ ("exp_sum", exp_sum); ("real_exp", real_exp); ("exp_add", exp_add); ("wave_series", wave_series); ("real_sin", real_sin); ("wave_sum", wave_sum); ("sin_add", sin_add); ("sin_square", sin_square); ("cos_signs", cos_signs); ("trig_bounds", trig_bounds); ("slope", slope); ("bisect", bisect); ("random_deferred", random ~own:true 1_500); ("recursive_types", recursive_types); ("induction", induction); ("lemmas", lemmas);
      ("fixtures", fixtures); ("obligations", obligations); ("many_laws", many_laws); ("infix", infix); ("ranges", ranges); ("proofs", proofs);
      ("contradictions", contradictions); ("claims_together", claims_together); ("infinities", infinities); ("subtypes", subtypes);
      ("laws_of_types", laws_of_types); ("membership", membership); ("polynomials", polynomials);
      ("comparisons", comparisons); ("integers", integers); ("solutions", solutions); ("claims", claims);
      ("categories", categories); ("functions", functions); ("axm", axm); ("restrictions", restrictions);
      ("inverses", inverses); ("quotients", quotients); ("sizes", sizes); ("between_sets", between_sets); ("characters", characters); ("all_structures", all_structures); ("all_rings", all_rings);
      ("random_subtypes", random_subtypes); ("laws", laws);
      ("endings", endings); ("sessions", sessions); ("subgroups", subgroups); ("metrics", metrics);
      ("alphabets", alphabets); ("unknown_lists", unknown_lists);
      ("list_induction", list_induction); ("steps", steps); ("nested", nested); ("theorems", theorems); ("assumptions", assumptions); ("products", products); ("trials", trials); ("kernel", kernel); ("kernel_laws", kernel_laws); ("kernel_induction", kernel_induction); ("kernel_structures", kernel_structures); ("kernel_check", kernel_check);
      ("squares", squares); ("hypercomplex", hypercomplex); ("derivatives", derivatives);
      ("geometry", geometry); ("quantum", quantum); ("reals", reals); ("real_laws", real_laws); ("real_inverse", real_inverse); ("real_sqrt", real_sqrt); ("real_complete", real_complete); ("climbing", climbing); ("every_function", every_function); ("every_value", every_value); ("series", series); ("linear", linear); ("algebraic", algebraic); ("long_loops", long_loops);
      ("infinitesimals", infinitesimals);
      ("random_loops", fun () -> random_loops 250); ("deferred", deferred) ]);
  finish "check"

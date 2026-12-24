(* The checker's three answers, each compared with a real run.

   A rejected program must fail in the interpreter, with the same error in the
   same place. A program that gets a warning must still run. Every program in
   the other two suites is checked for the first property too: see
   Support.agree. *)
open Axm
open Support

let prelude = {|Any    = fn(_, true)
Even   = fn(x, and(Number(x), =(mod(x,2), 0)))
Unit   = fn(x, not(≠(x, ())))
Maybe  = fn(a, fn(m, and(Tagged(m), match(map(nothing, Unit, just, a, _, fn(_, false)), m))))
Effect = fn(a, fn(m, and(Tagged(m), match(map(err, String, ok, a, deferred, fn(_, true), _, fn(_, false)), m))))
M      = map(double, fn(x, x(*)(2)), inc, fn(x, x(+)(1)))
fact   = fn(n, get(map(0, 1, _, n(*)(fact(n(-)(1)))), n))
count  = fn(n, if(=(n, 0), "done", count(pred(n))))
nat    = cat([0], defer(lmap(succ, nat)))
|}

let temp = Filename.temp_file "axm" ".axm"

(* Check and run a file. The checker never sees what the files contain. *)
let both ?(files = [ ("in", "data") ]) src =
  let oc = open_out_bin temp in
  output_string oc src;
  close_out oc;
  let rt, trace = recorder files in
  let verdict = Check.file temp in
  let out = ref [] in
  let r = Interp.run_file (Interp.create rt) ~print:(fun s -> out := s :: !out) temp in
  (verdict, Result.map (fun () -> String.concat ";" (List.rev !out)) r, trace ())

let shown (v : Check.verdict) =
  match v with
  | Passed -> "passed"
  | Warned is -> "warned: " ^ String.concat " | " (List.map Check.message is)
  | Rejected i -> "rejected: " ^ Check.message i

let rejected ?files src want =
  let v, r, trace = both ?files (prelude ^ "\n" ^ src) in
  let ok =
    match v, r with
    | Rejected i, Error m ->
      let same = Ast.error_message i.pos i.stem in
      contains i.text want
      && String.length m >= String.length same
      && String.sub m 0 (String.length same) = same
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

let fixtures () =
  (* The line between rejected and warned: the bad value is never looked up,
     so the program works. *)
  warned {|map(1, "one", 2, 1(+)(true))(1)|} "`+` expects Number, got Boolean true" {|"one"|};
  rejected {|map(1, "one", 2, 1(+)(true))(2)|} "`+` expects Number, got Boolean true";

  passed "" "";
  (* Operators and argument counts *)
  rejected "1(+)(true)" "`+` expects Number, got Boolean true";
  rejected {|1(<)("a")|} "`<` is not defined for Number 1 and List \"a\"";
  rejected "x = 1\ny = x(cat)([2])" "`cat` expects a List";
  rejected "and(true, 1)" "`and` expects Boolean";
  rejected "M(double)(1, 2)(+)(true)" "`*` expects Number";
  rejected "fn((a, b), a)(1, 2, 3)" "takes 2 argument(s), got 3";
  rejected ".(swap, neg)(3)" "`swap` takes 2 argument(s), got 1";
  rejected "1(2)" "is a value";
  rejected "1(/)(0)" "division by zero";
  rejected "head([])" "of an empty list";
  rejected "sum(-, [1])" "`sum` needs a monoid";
  passed "fst(divmod(7, 2))" "3";
  passed "and(false, 1(+)(true))" "false";
  passed "if(true, 1, 1(+)(true))" "1";
  passed "+(head([1, true]), 1)" "2";

  (* Maps, tags and modules *)
  rejected "get(map(1, 2), 3)" "key 3 is not in the domain";
  rejected "map(1, 2, 1, 3)" "key 1 is bound twice";
  rejected "M(\"double\")" "key \"double\" is not in the domain";
  rejected "M(triple)" "`triple` is not bound";
  rejected {|match(map(ok, neg), err("no"))|} "key err is not in the domain";
  rejected "match(map(ok, neg), 1)" "expected a tagged value";
  rejected "sub(set(double, triple), domain(M)) = true" "unification of false and true fails";
  rejected "1(+)(1) = 3" "unification of 2 and 3 fails";
  rejected "import(\"no such module\")" "cannot load module";
  passed "match(map(ok, neg), ok(1))" "-1";

  (* Predicates stay total *)
  passed {|Even("a")|} "false";
  passed "Maybe(Even)(5)" "false";
  passed "Effect(Even)(defer(ok(3)))" "true";
  passed {|List(Even)([2, "a", 4])|} "false";

  (* Functions: only a call can fail *)
  warned "f = fn(x, +(x, true))" "`+` expects Number, got Boolean true" "";
  rejected "f = fn(x, +(x, true))\nf(1)" "`+` expects Number, got Boolean true";
  warned "f = fn(x, if(Number(x), x(+)(1), +(head(x), true)))\nf(1)" "`+` expects Number" "2";
  passed "f = fn(x, if(Number(x), x(+)(1), 0))\nf(1)" "2";
  passed "f = fn(xs, get(map([], 0, _, head(xs)), xs))\nf([7])" "7";
  passed "twice = fn(f, .(f, f))\ntwice(neg)(1)\ntwice(tail)([1,2,3])" "1;[3]";
  warned "d = defer(head(1))" "`head` expects a List, got Number 1" "";
  rejected "d = defer(head(1))\nforce(d)" "`head` expects a List, got Number 1";

  (* Recursion *)
  passed "fact(5)" "120";
  rejected "fact(5)(+)(true)" "`+` expects Number, got Boolean true";
  passed "take(3, filter(Even, nat))" "[0, 2, 4]";
  rejected "take(3, lmap(fn(n, cat(n, [1])), nat))" "`cat` expects a List, got Number 0";
  rejected "a = b\nb = a" "circular dependency";
  passed "count(200000)" {|"done"|};
  (* The loop is too long to follow, so for the checker it might never end.
     What comes after it is not certain to run. *)
  (let v, r, _ = both (prelude ^ "\ncount(200000)\n1(+)(true)") in
   check "after a long loop" (match v, r with Warned _, Error _ -> true | _ -> false)
     (fun () -> shown v ^ " / " ^ show r));

  (* Effects. What a file contains is not known, only that it is text. *)
  rejected {|main = async(read("in"), fn(s, log(s(+)(1))))|} "`+` expects Number, got List";
  rejected {|main = async(defer(ok("a")), fn(n, log(n(+)(1))))|} "`+` expects Number, got List \"a\"";
  rejected {|main = effect(log("x"), err("stop"))|} "main: stop";
  rejected "main = 1" "`main` must be an effect";
  rejected {|cat(read("in"), "x")|} "only a description";
  passed {|main = async(read("in"), fn(s, log(len(s)(+)(1))))|} ""

let subtypes () =
  passed "<(String, List(Any))" "true";
  passed "<(Char, Number)" "true";
  passed "sub(String, List(Any))" "true";
  passed "sub(Even, Number)" "true";
  passed "sub(Number, Even)" "false";
  passed "sub(List(Even), List(Number))" "true";
  passed "sub(List(Number), String)" "false";
  passed "sub(Even, Any)" "true";
  passed "<(Even, Even)" "false";
  passed ">(Number, Even)" "true";
  rejected "sub(Number, Even) = true" "unification of false and true fails";
  rejected "<(List(Any), String) = true" "unification of false and true fails";
  (* The witness for `strict` is the one in the spec. *)
  let ctx = Interp.create (fst (recorder [])) in
  let type_ src =
    let m = { Value.dir = "."; binds = Hashtbl.create 1; names = [] } in
    match Parser.program "" src with
    | [ Expr e ] -> Eval.eval ctx (Interp.env_of m) e
    | _ -> assert false
  in
  let w =
    Subtype.witness (Builtins.predicates ctx) (type_ "List(fn(_, true))") (type_ "String")
  in
  check "String < List(Any): the witness is [55296]"
    (match w with Some v -> Eval.show_value ctx v = "[55296]" | None -> false)
    (fun () -> match w with Some v -> Eval.show_value ctx v | None -> "none");
  (* Neither provable nor refutable: an error, not a guess. *)
  let r, _ = run "P = fn(x, and(Number(x), >(x, 1000000)))\nQ = fn(x, and(Number(x), >(x, 999999)))\nsub(P, Q)" in
  check "undecided" (match r with Error m -> contains m "cannot decide whether" | _ -> false)
    (fun () -> show r)

(* Mostly well-typed random programs, with functions, recursion and a file
   whose content the checker does not know. *)
let random () =
  Random.init 7;
  let pick a = a.(Random.int (Array.length a)) in
  let p = Printf.sprintf in
  let rec num d vars =
    if Random.int 25 = 0 then any d vars
    else if d = 0 then pick [| "0"; "1"; "2"; "-3"; "7"; "n"; pick vars |]
    else
      let n () = num (d - 1) vars and l () = list (d - 1) vars and b () = bool (d - 1) vars in
      match Random.int 14 with
      | 0 | 1 -> p "+(%s, %s)" (n ()) (n ())
      | 2 -> p "%s(*)(%s)" (n ()) (n ())
      | 3 -> p "%s(-)(%s)" (n ()) (n ())
      | 4 -> p "mod(%s, %s)" (n ()) (n ())
      | 5 -> p "len(%s)" (l ())
      | 6 -> p "head(%s)" (l ())
      | 7 -> p "if(%s, %s, %s)" (b ()) (n ()) (n ())
      | 8 -> p "fold(+, %s, %s)" (n ()) (l ())
      | 9 -> p "fact(mod(%s, 4))" (n ())
      | 10 -> p "fn(v, %s)(%s)" (num (d - 1) [| "v"; pick vars |]) (n ())
      | 11 -> p "get(map(0, %s, 1, %s, _, %s), %s)" (n ()) (n ()) (n ()) (n ())
      | 12 -> p "match(map(ok, neg, err, len), %s)" (tag (d - 1) vars)
      | _ -> n ()
  and bool d vars =
    if Random.int 25 = 0 then any d vars
    else if d = 0 then pick [| "true"; "false" |]
    else
      let n () = num (d - 1) vars and b () = bool (d - 1) vars in
      match Random.int 7 with
      | 0 -> p "%s(<)(%s)" (n ()) (n ())
      | 1 -> p "=(%s, %s)" (n ()) (n ())
      | 2 -> p "and(%s, %s)" (b ()) (b ())
      | 3 -> p "or(%s, %s)" (b ()) (b ())
      | 4 -> p "not(%s)" (b ())
      | 5 -> p "Even(%s)" (any (d - 1) vars)
      | _ -> p "Number(%s)" (any (d - 1) vars)
  and list d vars =
    if Random.int 25 = 0 then any d vars
    else if d = 0 then pick [| "[]"; "s"; "\"ab\""; "[1, 2]"; "take(3, nat)" |]
    else
      let n () = num (d - 1) vars and l () = list (d - 1) vars in
      match Random.int 7 with
      | 0 -> p "[%s, %s]" (n ()) (n ())
      | 1 -> p "cat(%s, %s)" (l ()) (l ())
      | 2 -> p "tail(%s)" (l ())
      | 3 -> p "lmap(fn(v, %s), %s)" (num (d - 1) [| "v"; pick vars |]) (l ())
      | 4 -> p "filter(fn(v, %s), %s)" (bool (d - 1) [| "v" |]) (l ())
      | 5 -> p "take(mod(%s, 5), %s)" (n ()) (l ())
      | _ -> p "if(%s, %s, %s)" (bool (d - 1) vars) (l ()) (l ())
  and tag d vars =
    match Random.int 3 with
    | 0 -> p "ok(%s)" (num d vars)
    | 1 -> p "err(%s)" (list d vars)
    | _ -> p "if(%s, ok(%s), err(\"no\"))" (bool d vars) (num d vars)
  and any d vars =
    match Random.int 5 with
    | 0 -> bool d vars
    | 1 -> list d vars
    | 2 -> tag d vars
    | 3 -> pick [| "neg"; "()"; "(1, 2)"; "nothing"; "_"; "M" |]
    | _ -> num d vars
  in
  let counts = Array.make 3 0 and fine = ref 0 in
  for _ = 1 to 30_000 do
    let vars = [| "n"; "m" |] in
    let src =
      p "%s\nn = 2\ns = \"xyz\"\nm = %s\nf = fn(n, %s)\nmain = async(read(\"in\"), fn(s, async(ok(%s), fn(m, effect(log(%s), log(%s))))))"
        prelude
        (if Random.int 3 = 0 then num 2 [| "n" |] else "3")
        (num 2 [| "n" |]) (num 2 vars) (num 3 vars) (any 2 vars)
    in
    let files = [ ("in", pick [| ""; "a"; "data" |]) ] in
    match both ~files src with
    | v, r, _ ->
      if Result.is_ok r then incr fine;
      let k = match v with Rejected _ -> 0 | Warned _ -> 1 | Passed -> 2 in
      counts.(k) <- counts.(k) + 1;
      agree src v (Result.map (fun _ -> ()) r)
    | exception e -> check src false (fun () -> Printexc.to_string e)
  done;
  check "random programs of every kind"
    (Array.for_all (fun n -> n > 100) counts && !fine > 100)
    (fun () -> p "%d rejected, %d warned, %d passed, %d ran" counts.(0) counts.(1) counts.(2) !fine)

(* The REPL keeps what was accepted, and forgets what was rejected. *)
let sessions () =
  let s = Check.session () in
  let step src want =
    let v = Check.source s src in
    let got = match v with Rejected _ -> "rejected" | Warned _ -> "warned" | Passed -> "passed" in
    check ("session: " ^ src) (got = want) (fun () -> shown v)
  in
  step "x = 1" "passed";
  step "y = x(+)(true)" "rejected";
  step "y = x(+)(1)" "passed";
  step "f = fn(a, a(+)(y))" "passed";
  step "f(true)" "rejected";
  step "f(1) = 3" "passed";
  step "f(1) = 4" "rejected";
  (* In a session an effect that fails is an answer, not an error. *)
  step {|async(read("in"), fn(s, s(+)(1)))|} "warned"

let () =
  fixtures (); subtypes (); sessions (); random ();
  Sys.remove temp;
  finish "check"

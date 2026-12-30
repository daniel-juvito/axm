open Axm
open Support

let defs = {|
double => fn(x, x(*, 2))
square => fn(x, x(*, x))
inc    => fn(x, x(+, 1))
max    => fn((x,y), get(map((true, x), (false, y)), x(>, y)))
fact   => fn(n, get(map((0, 1), (_, n(*, fact(n(-, 1))))), n))
M      => map(("double", double), ("inc", inc))
|}
let prints = prints ~defs
let fails = fails ~defs

let values () =
  prints "1(+)" "1";
  prints "1(neg)" "-1";
  prints "3(neg)(abs)" "3";
  prints "(1, 2)(=, (1, 2))" "true";
  prints "(1, 2)(=, 1, 2)" "false";
  prints "(1, 2)(+)" "3";
  fails "1(neg, 2)" "`neg` expects Number";
  prints "10(-, 3, 2)" "5";
  prints "[1](cat, [2],[3])" "[1, 2, 3]";
  prints "true(and, false)(or, true)" "true";
  prints "inter()" "U";
  prints "inter({1,2}, inter())" "map((1, true), (2, true))";
  prints "inter({1,2}, {2,3})" "map((2, true))";
  prints "union({1}, {2})" "map((1, true), (2, true))";
  prints "<({1}, {1,2})" "true";
  prints "<({1}, {1})" "false";
  prints "1(/, 3)(*, 3)" "1";
  prints "1(/, 2)" "1/2";
  prints "0.1(+, 0.2)(=, 0.3)" "true";
  prints "divmod(-7, 2)" "(-4, 1)";
  prints "show(-1024)" "\"-1024\"";
  prints "show(6(/, 4))" "\"3/2\"";
  prints "show(1, true)" "\"(1, true)\"";
  prints "show()" "\"()\"";
  prints "show(\"\")" "\"[]\"";
  prints "show([defer(1(+, 1)), (3, [false])])" "\"[2, (3, [false])]\"";
  prints "lmap(show, [1, 23])" "[\"1\", \"23\"]";
  prints "=(show(\"Hi\"), show(['H', 'i']))" "true";
  prints "show('\\n')" {|"'\\n'"|};
  prints {|show("say \"it's\"")|} {|"\"say \\\"it's\\\"\""|};
  prints "'\\''" "'\\''";
  prints "['a', 98]" "['a', 98]";
  prints "['a', 'b']" "\"ab\"";
  prints "lmap(char, [72, 105])" "\"Hi\"";
  prints "lmap(code, \"Hi\")" "[72, 105]";
  prints "=(\"Hi\", [72, 105])" "false";
  prints "map(('a', 1), (97, 2))('a')" "1";
  prints "map(('a', 1), (97, 2))(97)" "2";
  prints "[char(0)(=, char(0)), code(char(1114111)), code(char(55295)), code(char(57344))]" "[true, 1114111, 55295, 57344]";
  prints "sub(inter(Char, Number), {})" "true";
  prints "sub({'a', 'b'}, Char)" "true";
  prints "sub(Char, {'a', 'b'})" "false";
  prints "sub(String, List(Number))" "false";
  fails "'a'(+, 1)" "`+` expects Number, got Char 'a'";
  prints "['a'(<, 'b'), 'b'(<, 'a'), 'a'(<, 'a'), 'a'(>, 'b'), 'b'(>, 'a')]" "[true, false, false, false, true]";
  prints "['c'(-, 'a'), 'a'(-, 'c'), 'a'(-, 'a'), char(57344)(-, char(55295))]" "[2, -2, 0, 2049]";
  prints "'c'(-, 'a', 1)" "1";
  fails "'c'(-, 1)" "`-` is not defined for Char 'c' and Number 1";
  fails "1(-, 'c')" "`-` is not defined for Number 1 and Char 'c'";
  fails "'c'(<, 1)" "`<` is not defined for Char 'c' and Number 1";
  fails "'c'(>, \"a\")" "`>` is not defined for Char 'c' and List";
  fails "char(1(/, 2))" "no character has the code 1/2";
  fails "char(1114112)" "no character has the code 1114112";
  fails "char(57343)" "no character has the code 57343";
  fails "char(\"a\")" "`char` expects Number, got List";
  fails "code(\"a\")" "`code` expects Char, got List";
  fails "show(_)" "`_` is not a value";
  fails "show(inc)" "`show` expects a number, a Char, a Boolean, or a tuple or list of these, got function";
  fails "show([1, map((1, 2))])" "got Map";
  fails "log({1, 2})" "`log` expects a number, a Char, a Boolean, or a tuple or list of these, got Map";
  fails "log([97, inc])" "`log` expects a number, a Char, a Boolean, or a tuple or list of these, got function";
  fails "show([1, log(\"x\")])" "only a description";
  prints "divmod(7, -2)" "(-3, 1)";
  prints "=(ok(1), map((\"ok\", 1)))" "true";
  prints "1(≠, 1)" "false";
  prints ".(+, duplicate(2))(5)" "10";
  prints ".(cat, split(2))([1,2,3])" "[1, 2, 3]";
  prints ".(max, swap)(1, 2)" "2";
  prints ".(neg, .())(1)" "-1";
  prints ".(fn(p, p), swap)(1, 2)" "(2, 1)";
  prints "{\"x\"}\nx => 1" "map((\"x\", true))";
  prints "set(\"x\")\nx => 1" "map((\"x\", true))";
  prints "M(\"double\")(4)" "8";
  prints "get(M, \"inc\")(4)" "5";
  prints "if(true, 1, 1(/, 0))" "1";
  prints "map(((0,0), 5), ((0,1), 6))(0, 1)" "6";
  prints "k => 3\nmap(((k), 1))(3)" "1";
  prints "domain(M)" "map((\"double\", true), (\"inc\", true))";
  prints {|"a\nb"|} {|"a\nb"|};
  prints {|cat("é", "∘")|} {|"é∘"|};
  prints "η => 1\nη" "1";
  prints "fact(20)" "2432902008176640000";
  prints "force(defer(fn((), 4)))" "4";
  prints "nat => cat([0], defer(lmap(inc, nat)))\nlen(take(300, nat))" "300";
  prints "lmap(inc, [1,2,3])" "[2, 3, 4]";
  prints "ones => cat([1], defer(ones))\ntake(3, ones)" "[1, 1, 1]";
  (* Printing an infinite list stops. *)
  (let r, _ = run (defs ^ "nat => cat([0], defer(lmap(inc, nat)))\nnat") in
   check "infinite list" (match r with Ok s -> contains s "[0, 1, 2" && contains s ", ...]" | _ -> false)
     (fun () -> show r));
  (* and/or stop at the first deciding argument, however they are called. *)
  prints "and(true, false, 1(/, 0))" "false";
  prints "or(false, true, 1(/, 0))" "true";
  prints "and((false, 1(/, 0)))" "false";
  prints "true(or, 1(/, 0), 1)" "true";
  prints "true(and, false, 1(/, 0))" "false";
  prints "false(and, 1(/, 0))(or, true)" "true";
  prints "both => and\nboth(false, 1(/, 0))" "false";
  prints "fn(op, op(false, 1(/, 0)))(and)" "false";
  prints "and(false, defer(1(/, 0)))" "false";
  prints "and(true, defer(true))" "true";
  prints "loop => fn(n, loop(n))\nand(false, loop(1))" "false";
  prints "fold(and, true, [true, false])" "false";
  prints "sum(or, [false, true])" "true";
  fails "and(true, 1(/, 0))" "division by zero";
  fails "and(1(/, 0), false)" "division by zero";
  fails "and(true, 1)" "`and` expects Boolean";
  fails "and(1)" "`and` expects Boolean";
  fails "true(and, 1)" "`and` expects Boolean";
  fails "and(false, typo)" "`typo` is not bound";
  prints "=(log(\"x\"), 1)" "false";
  fails "=(log(\"x\"), log(\"x\"))" "two effects are equal";
  (* Values are lazy and cached, keys are eager. *)
  prints "map((1, 5), (2, 1(/, 0)))(1)" "5";
  prints "get(map((1, 5), (2, 1(/, 0))), 1)" "5";
  fails "map((1, 5), (1(/, 0), 6))" "division by zero";
  fails "get(map((1, 5), (1(/, 0), 6)), 1)" "division by zero";
  fails "get(map((1, 5), (1, 6)), 1)" "key 1 is bound twice";
  prints "nat => cat([0], defer(lmap(inc, nat)))\ntake(3, filter(fn(n, =(mod(n,2), 0)), nat))" "[0, 2, 4]";
  prints "nat => cat([0], defer(lmap(inc, nat)))\nget(map(([], 0), (_, 1)), nat)" "1";
  prints "count => fn(n, get(map((0, \"done\"), (_, count(pred(n)))), n))\ncount(200000)" {|"done"|};
  prints "count => fn(n, if(=(n, 0), \"done\", count(pred(n))))\ncount(200000)" {|"done"|};
  prints "tag(nothing)" "\"nothing\"";
  prints "tag(defer(1))" "\"deferred\"";
  prints "get(map((\"just\", 1), (\"nothing\", 0)), tag(just(3)))" "1"

let errors () =
  fails "claim(=(1(+, 1), 3))" "unification of 2 and 3 fails";
  fails "fix(fn(s, s(+, 1)))" "circular dependency";
  fails "f => fn(n, f(n)(+, 1))\nf(0)" "recursion is too deep";
  fails "f => fn(n, cat([n], f(n)))\nf(0)" "recursion is too deep";
  fails "if(true, 1, typo)" "`typo` is not bound";
  fails "M(triple)" "`triple` is not bound";
  fails "map((1, 2), (1, 3))" "key 1 is bound twice";
  fails ".(max, neg)(1)" "takes 2 argument(s), got 1";
  fails "max(1, 3, 2)" "takes 2 argument(s), got 3";
  fails "max()" "takes 2 argument(s), got 0";
  fails "-()" "`-` takes 2 argument(s), got 0";
  prints "-(3, 2, 1)" "0";
  prints "[≠(3, 2, 1), ≠(3, 2, 3), ≠(1, 2)]" "[true, false, true]";
  fails "+(1, true)" "`+` expects Number";
  fails "1(/, 0)" "division by zero";
  fails "head([])" "empty list";
  fails "1(2)" "is a value";
  fails "=(double, inc)" "cannot decide whether two functions are equal";
  fails {|cat(read("in"), "x")|} "only a description";
  fails {|force(log("x"))|} "only a description";
  (* A call always wins: x(op) is a lookup if x is a function or a map. *)
  prints "Number(×)" "false";
  prints "1(+, 2)" "3";
  prints "fn(x, 7)(+)" "7";
  prints "fn(f, fn(g, (f, g)))(.)(3)" "(., 3)";
  prints "map((1, true), (_, false))(<)" "false";
  prints "f => fn(x, if(=(x, 1), 2, fn(y, 5)))\nf(1)(+, 3)" "5";
  fails "neg(.)(abs)" "`neg` expects Number, got operator .";
  (* {1}(union) is false, and false({2}) is {2}(false): a set or a map can be
     the op of a seed too *)
  prints "{1}(union)({2})" "false";
  fails "{1}(union)(3)" "Boolean false is a value";
  prints "3(map(_ => 7))" "7";
  prints "[1, 2](map(_ => 0))" "0";
  prints "3({1, 3})" "true";
  prints "false({2})" "false";
  prints "{1}(<)" "false";
  fails "map((1, 2))(=, map((1, 2)))" "is not in the domain of the map";
  prints "get({1}, union)" "false";
  fails "ok(1)(effect, ok(2))" "is not in the domain of the map";
  fails {|log("x")(effect, log("y"))|} "is not in the domain of the map";
  fails "proof(1)" "`proof` takes an assumption, a claim and steps";
  fails "proof(x => {1}, 2(x))" "this proof has a gap";
  fails "proof(x => {1, 2}, =(x, 1))" "the law does not hold for Number 2";
  fails "×(Number, 3)" "`product` expects a type or a set, got Number 3"

(* The syntax decisions documented in GRAMMAR.md. *)
let grammar () =
  prints "z =>\n\n 1\nz" "1";
  prints "[1, -- one\n 2]" "[1, 2]";
  prints "-1" "-1";
  prints "+(-1, 2)" "1";
  prints "1--1" "1";
  prints "map((\"ok\", 1))" "map((\"ok\", 1))";
  prints "x => 9\nmap((\"x\", 1))" "map((\"x\", 1))";
  prints "x => 9\nmap(((x), 1))" "map((9, 1))";
  prints "map((\"f\", fn(x, x)))(\"f\")(3)" "3";
  prints "fn(_, 7)(1)" "7";
  prints "fn((x, y), y)" "fn((x, y), ...)";
  fails "fn(1, 2)" "expects a name";
  fails "fn(x)" "`fn` takes 2 argument(s)";
  fails "fn => 1" "`fn` is reserved";
  fails "fn(map, 1)" "`map` is reserved";
  prints "fn((_, y), y)(1, 2)" "2";
  (* If its value uses nothing that comes later, let((p, value), body) is
     fn(p, body)(value). *)
  prints "let((x, 5), x(*, x))" "25";
  prints "let(((q, r), divmod(27, 10)), q(+, r))" "9";
  prints "let((x, 2), (y, x(+, 1)), x(*, y))" "6";
  prints "let(((a, b), (1, 2)), (c, a(+, b)), ((d, _), (c, a)), [a, b, c, d])" "[1, 2, 3, 3]";
  prints "let((p, (1, 2)), p)" "(1, 2)";
  prints "let(((), ()), 5)" "5";
  prints "let((x, 1), x)(+, 3)" "4";
  prints "let((f, inc), f)(1)" "2";
  prints "x => 1\nlet((y, x(+, 1)), (x, 5), y)(+, x)" "7";
  prints "x => 1\nlet((x, 2), let((x, 3), x)(+, x))(+, x)" "6";
  prints "let((x, 1), fn(y, x(+, y)))(2)" "3";
  prints "k => 1\nlet((M, map((\"k\", 5))), M(\"k\"))" "5";
  prints "let((_, 1), 5)" "5";
  prints "let((x, defer(1(/, 0))), 5)" "5";
  prints "claim(=(let((x, 2), x(*, 3)), 6))" "";
  prints "f => fn(n, let((m, n(-, 1)), if(=(n, 0), 0, f(m))))\nf(200000)" "0";
  fails "let((_, 1(/, 0)), 5)" "division by zero";
  (* All names of one let see each other. *)
  prints "let((y, x(+, 1)), (x, 2), y)" "3";
  prints "let((a, q(+, r)), ((q, r), divmod(27, 10)), a)" "9";
  prints "let((fact, fn(n, if(=(n, 0), 1, n(*, fact(n(-, 1)))))), fact(5))" "120";
  prints "let((even, fn(n, if(=(n, 0), true, odd(n(-, 1))))), (odd, fn(n, if(=(n, 0), false, even(n(-, 1))))), even(100001))" "false";
  prints "f => fn(n, let((go, fn((k, acc), if(=(k, 0), acc, go(k(-, 1), acc(+, k))))), go(n, 0)))\n\n(f(10), f(100000))" "(55, 5000050000)";
  prints "f => fn(n, let((b, a(-, 1)), (a, n), if(=(n, 0), 0, f(b))))\nf(200000)" "0";
  prints "fn(x, let((y, z(+, x)), (z, let((w, v(+, x)), (v, 1), w)), y))(5)" "11";
  prints "let((xs, cat([1], defer(lmap(inc, xs)))), take(3, xs))" "[1, 2, 3]";
  prints "let((double, inc), (M, map((\"double\", 5))), M(\"double\"))" "5";
  prints "k => fn(x, let((f, fn(y, g(y))), (g, fn(y, y(+, x))), f))\n\n(k(1)(1), k(2)(1))" "(2, 3)";
  prints "k => fn(x, let((T, fn(v, U(v))), (U, fn(v, =(v, x))), T))\n\n(=(k(1), k(1)), =(k(1), k(2)))" "(true, false)";
  prints "k => fn(x, let((U, fn(v, =(v, x))), (a, b), (b, 1), let((x, 5), (c, d), (d, 1), fn(v, U(v)))))\n=(k(1), k(2))" "false";
  fails "let((x, x(+, 1)), x)" "circular dependency without a base case: x -> x";
  fails "x => 1\nlet((x, x(+, 1)), x)" "circular dependency without a base case: x -> x";
  fails "let((x, 1), (y, y), x)" "circular dependency without a base case: y -> y";
  fails "let((x, 1), (y, z), x)" "`z` is not bound";
  fails "let((y, x), (x, 1(/, 0)), 5)" "division by zero";
  fails "let((x, 1), (x, x(+, 1)), x)" "`x` is bound twice: unification of 1 and 2 fails";
  prints "let((x, 1), (x, 1), x)" "1";
  fails "let((x, 1), ((x, y), (1, 2)), x)" "`x` is bound twice in one `let`";
  fails "let((c, a), ((a, b), (1, 2, 3)), c)" "(a, b) takes 2 argument(s), got 3";
  prints "let((same, =(1, 2)), same)" "false";
  prints "let((first, fn(xs, let((none, =(xs, [])), if(none, 0, head(xs))))), [first([7, 8]), first([])])" "[7, 0]";
  fails "let((a, 1), (a(+, 1), 2), a)" "`let` expects a name here; claims stand in claim(=(a, b), body)";
  fails "let(((a, 1), (1, 1)), a)" "`let` expects a name here";
  prints "let((x, 1), (x, 2))" "(1, 2)";
  (* a => b is (a, b) *)
  prints "[1 => 2, 1 ↦ 2, (1 => 2), 1=>2]" "[(1, 2), (1, 2), (1, 2), (1, 2)]";
  prints "map(1 => \"a\", (1, 2) => \"b\", _ => \"c\")" "map((1, \"a\"), ((1, 2), \"b\"), (_, \"c\"))";
  prints "k => 1\nmap(\"k\" => 2, (k) ↦ 3, \"ok\" => map(1 => 2))" "map((\"k\", 2), (1, 3), (\"ok\", map((1, 2))))";
  prints "let(y => x(+, 1), x => 2, (a, b) => (y, x), [a, b])" "[3, 2]";
  prints "let((x => 1), x)" "1";
  prints "{1 => 2}(1, 2)" "true";
  prints "p => (1 => 2)\np" "(1, 2)";
  prints "1 => 2" "(1, 2)";
  prints "=(1 => 2, (1, 2))" "true";
  prints "[(1 => 2) => 3, 1 => (2 => 3)]" "[((1, 2), 3), (1, (2, 3))]";
  prints "[((1, 2))]" "[(1, 2)]";
  prints "[=(1, 2), =(>(2, 1), true)]" "[false, true]";
  List.iter (fun s -> fails s "a => b => c could mean two things") [ "1 => 2 => 3"; "p => 1 => 2"; "[1 ↦ 2 => 3]"; "map(1 => 2 => 3)" ];
  fails "map(1 =>)" "expected an expression, found `)`";
  fails "[=> 1]" "expected an expression, found `=>`";
  fails "fn(x => x)" "`fn` takes 2 argument(s), got 1";
  (* claim *)
  let top = "top => fn((x, y), if(x(>, y), x, y))\n" and arity = "takes 2 argument(s), got 3" in
  prints (top ^ "claim(=(top(1, 3), 3), top(2, 1))") "2";
  fails (top ^ "claim(=(top(1, 3), 1), top(2, 1))") "unification of 3 and 1 fails";
  prints "claim(1(<, 2), =(1, 1, 1), =(1), =(), 5)" "5";
  fails "claim(1(<, 2), 2(<, 1), 5)" "unification of false and true fails";
  fails "claim(=(1, 1, 2), 5)" "unification of 1 and 2 fails";
  fails "claim(7, 5)" "unification of 7 and true fails";
  prints "claim(proof(x => Number, =(x(+, x), x(*, 2))), 4)" "4";
  fails "claim(proof(x => Number, =(x(*, x), x)), 4)" "the law does not hold for Number";
  prints "claim(=(1, 1), fn(x, x))(3)" "3";
  prints "claim(=(1, 1), claim(=(2, 2), =(1, 2)))" "false";
  prints "f => fn(n, claim(n(>, 0), n))\nf(1)" "1";
  fails "f => fn(n, claim(n(>, 0), n))\nf(0)" "unification of false and true fails";
  prints "f => fn(n, claim(not(=(n, 0.5)), if(=(n, 0), 0, f(n(-, 1)))))\nf(100000)" "0";
  (* In the body the function folds, and nowhere else. *)
  let top_folds = top ^ "claim(Semigroup(Number, top), " in
  prints (top_folds ^ "top(1, 3, 2))") "3";
  prints (top_folds ^ "=(top(1, 3, 2), 3), top(4, 5, 6))") "6";
  prints (top ^ "claim(=(Semigroup(Number, top), true), top(1, 3, 2))") "3";
  prints (top_folds ^ "let((m, top), m(1, 3, 2)))") "3";
  prints (top_folds ^ "top)(1, 3, 2)") "3";
  fails (top_folds ^ "top(1, 3, 2))\nmax(1, 3, 2)") arity;
  fails (top ^ "g => fn(x, top(x, 1, 2))\nclaim(Semigroup(Number, top), g(1))") arity;
  fails (top_folds ^ "let((top, fn((x, y), x)), top(1, 3, 2)))") arity;
  fails (top_folds ^ "top())") "takes 2 argument(s), got 0";
  prints (top ^ "k => top\nclaim(Semigroup(Number, top), [=(top, k), =(k, top)])") "[true, true]";
  prints (top ^ "f => fn((T, op), claim(Semigroup(T, op), op(1, 3, 2)))\nf(Number, top)") "3";
  prints "add => fn((x, y), x(+, y))\nclaim(Monoid(Number, add, 0), (add(), add(1, 2, 3), sum((add, [1, 2]))))" "(0, 6, 3)";
  prints (top ^ "claim(Monoid({0, 1, 2}, top, 0), claim(Semigroup(Number, top), (top(), top(7, 8, 9))))") "(0, 9)";
  fails (top ^ "claim(Monoid({0, 1}, top, 0), Monoid({1, 2}, top, 1), top())") "has more than one identity";
  fails "s => fn((x, y), x(-, y))\nclaim(Semigroup(Number, s), 1)" "the claim Semigroup is false";
  prints "claim(Semigroup(Number, +), +(1, 2, 3))" "6";
  prints "f => fn((op, n), if(=(n, 0), op(1, 2, 3), claim(Semigroup(Integer, op), f(op, n(-, 1)))))\nf(fn((x, y), x(+, y)), 50)" "6";
  List.iter (fun s -> fails s "`claim` takes claims and then a body") [ "claim()"; "x => claim(1)"; "[claim(1)]" ];
  fails "claim(1)" "unification of 1 and true fails";
  fails "claim(x, _, 1)" "`x` is not bound";
  fails "claim => 1" "`claim` is reserved";
  fails "f => claim" "`claim` is syntax";
  fails "P => 1\nlet(open(P, x), x)" "`open` takes the path of a file";
  fails "let(open(\"p\"), 1)" "`open` is an effect and binds no names";
  fails "let(((a, b), (1, 2, 3)), a)" "takes 2 argument(s), got 3";
  fails "let(((x, x), (1, 2)), x)" "parameter `x` appears twice";
  fails "let((1, 2), 3)" "`let` expects a name here";
  fails "let((map, 2), 3)" "`map` is reserved";
  fails "let((x, 1), (let, 2), 3)" "`let` is reserved";
  fails "let => 1" "`let` is reserved";
  fails "fn(let, 1)" "`let` is reserved";
  fails "f => let" "`let` is syntax";
  List.iter (fun s -> fails s "`let` takes pairs of a name and its value, and then a body")
    [ "let()"; "let(1)"; "let((x, 1))"; "let(x, 1)"; "let(x, 1, x)"; "let((x, 1), y, 2, x)"; "let((x, 1, 2), x)"; "let([x, 1], x)" ];
  (* open and import; with files in [modules] *)
  List.iter (fun s -> fails s "`open` takes the path of a file") [ "open()"; "open(\"p\", x)"; "x => open(1, 2)" ];
  fails "async(open(5), log)" "`open` expects a String";
  List.iter
    (fun s -> fails s "`import` takes files and then a body")
    [ "import()"; "import(\"m\")"; "x => import(\"m\")"; "import(cat(\"m\", \"n\"))"; "import(1, 2)"; "1 + import(\"m\" => M)";
      "import(\"m\" => M, 1, 2)"; "1 + import((\"m\", M))"; "import((\"m\", M, N), 1)" ];
  fails "x => \"m\"\nimport(x => M, 1)" "`import` expects the path of a file as a text";
  List.iter
    (fun s -> fails s "`import` gives a file a name, and then takes names from it")
    [ "import(\"m\" => (f, g), 1)"; "import(\"m\" => (f), 1)"; "import(\"m\" => 1, 1)"; "import(\"m\" => M(), 1)"; "import(\"m\" => M(f)(g), 1)" ];
  fails "import(\"m\" => M(_), 1)" "`import` has no form for all names";
  fails "import(\"m\" => _, 1)" "`import` gives a file a name";
  fails "import(\"m\" => M(1), 1)" "`import` takes only names from a file";
  fails "import(\"m\" => M(*), 1)" "`import` takes only names from a file";
  fails "import(\"m\" => map, 1)" "`map` is reserved";
  fails "import(\"m\" => M(let), 1)" "`let` is reserved";
  List.iter
    (fun s -> fails s "`f` is bound twice in one `import`; take one of them through its file, as in let(other => M(\"f\"), ...)")
    [ "import(\"m\" => M(f, f), 1)"; "import(\"m\" => M(f), \"n\" => N(f), 1)"; "import(\"m\" => f(f), 1)"; "import(\"m\" => f, \"n\" => f, 1)" ];
  fails "import => 1" "`import` is reserved";
  fails "f => import" "`import` is syntax";
  fails "open => 1" "`open` is reserved";
  fails "f => open" "`open` is syntax";
  prints "{}" "map()";
  prints "((1))" "1";
  (* D5: a line that starts with `(` is never taken for a call, or for a new
     statement, unless an empty line makes it clear. *)
  fails "inc\n(1)" "cannot start with `(`";
  fails "inc -- comment\n(1)" "cannot start with `(`";
  fails "inc\n-- comment\n(1)" "cannot start with `(`";
  fails "f => inc\n   (1)" "cannot start with `(`";
  prints "inc\n\n(1)" "1";
  prints "inc\n \n(1)" "1";
  prints "(1)" "1";
  prints "inc(\n1)" "2";
  prints "f =>\n(inc)\nf(1)" "2";
  (* D3: `_` only inside a name. *)
  prints "a_b_1 => 3\na_b_1" "3";
  prints "a__b => 3\na__b" "3";
  fails "_a => 1" "may only be used inside a name";
  fails "a_ => 1" "may only be used inside a name";
  fails "__ => 1" "may only be used inside a name";
  fails "fn(_a, 1)" "may only be used inside a name";
  (* D4 *)
  fails "1(!=)(2)" "unexpected character `!`";
  fails "[1, 2,]" "expected an expression";
  fails "(1" "expected `)`";
  fails "\"abc" "unterminated";
  fails "'ab'" "exactly one character";
  fails "1 2" "expected end of line";
  fails "map => 1" "`map` is reserved";
  fails "let(true => 1, 2)" "`let` expects a name here";
  fails "let(+ => 1, 2)" "`let` expects a name here";
  fails "x = 1" "`x` is not bound; `=` only compares, and a name gets its value in let(x => ..., body)";
  prints "1(+, 1) = 2" "true";
  fails "claim(=(+, 1))" "unification of + and 1 fails";
  List.iter (fun s -> fails s "`map` takes pairs of a key and its value")
    [ "map(1, 2)"; "map((1, 2), 3)"; "map((1, 2, 3))"; "map([1, 2])"; "map(())"; "p => (1, 2)\nmap(p)" ];
  prints "map(((1, 2), 3), (_, map((1, 2))))" "map(((1, 2), 3), (_, map((1, 2))))";
  prints "k => 1\n[map((\"k\", 2)), map(((k), 2))]" "[map((\"k\", 2)), map((1, 2))]";
  fails "map((_, 1), (_, 2))" "appears twice";
  fails "fn((x, x), x)" "parameter `x` appears twice";
  fails "claim(=(g(x), x))" "`g` is not bound";
  fails "1 # 2" "unexpected character"

(* a op b op c is op(a, b, c), for an associative op. *)
let infix () =
  prints "1+2" "3";
  prints "5 + -1" "4";
  prints "2 * (3 + 1)" "8";
  prints "2 * (3(+, 1))" "8";
  prints "double(1) + square(3) + fact(3)" "17";
  prints "\"a\" cat \"b\" cat show(1)" "\"ab1\"";
  (* ++ is cat, and never two + *)
  prints "[1]++[2]++[3]" "[1, 2, 3]";
  prints "[1](++, [2])" "[1, 2]";
  prints "[++, cat]" "[cat, cat]";
  prints "sum(++, [[1], [2, 3]])" "[1, 2, 3]";
  prints "let(cat => 1, [cat] ++ [2])" "[1, 2]";
  prints "nat => [0] ++ defer(lmap(inc, nat))\ntake(3, nat)" "[0, 1, 2]";
  prints "2 + +(1)" "3";
  prints "1(+, +(2))" "3";
  fails "2 ++(1)" "`cat` expects a List, got Number 2";
  fails "[1] ++ [2] + 3" "`+` after `++` needs brackets, as in (a ++ b) + c";
  prints "[1](++, [2]) ++ [3]" "[1, 2, 3]";
  prints "1(<, 2) and 2(<, 3) and =(1, 1)" "true";
  prints "false and 1(/, 0)(>, 1)" "false";
  prints "true or (=(1(/, 0), 1) and true)" "true";
  prints "(double . inc)(5)" "12";
  prints "(double .. inc)(5)" "11";
  prints "(double..inc..inc)(5)" "12";
  prints "ok(1) effect ok(2)" "map((\"ok\", 2))";
  prints "Number(5) and (Number . neg)(5)" "true";
  fails "n * n" "`n` is not bound";
  (* With pairs, keys, lets and lines *)
  prints "map(1 + 1 => 2 * 3)(2)" "6";
  prints "map((1 + 1 => 2 * 3))(2)" "6";
  prints "{1 + 1, 3}(2)" "true";
  prints "let(x => 1 + 2, y => x * x, x + y)" "12";
  prints "let((x, y) => (1, 2), x + y)" "3";
  prints "x => 1 + 2\nx * x" "9";
  prints "x ↦ 1 + 2\nx * x" "9";
  prints "(1 +\n 2\n + 3)" "6";
  prints "fn((op, a), a op a op a)(+, 3)" "9";
  prints "nat => [0] cat defer(lmap(inc, nat))\ntake(3, nat)" "[0, 1, 2]";
  prints "f => fn(n, if(=(n, 0), 0, n + f(n + -1)))\nf(50000)" "1250025000";
  (* A function of the program *)
  let top = "claim(Semigroup(Number, max), " in
  prints (top ^ "3 max 5)") "5";
  prints (top ^ "3 max 5 max 4)") "5";
  prints (top ^ "(3 max 5) + 1)") "6";
  prints (top ^ "fn((op, a, b), a op b)(max, 1, 2))") "2";
  prints "claim(Monoid(Number, f, 0), 1 f 2 f 3)\nf => fn((x, y), x + y + (x * y))" "23";
  prints "3 max 5" "5";
  fails "3 max 5 max 4" "`max` is not known to be associative or transitive, so a max b max c needs brackets, as in (a max b) max c; or claim Semigroup(T, max) or Transitive(T, max), or write foldl(max) or foldr(max)";
  fails "claim(Semigroup(Number, f), 1 f 2)\nf => fn((x, y), x(-, y))" "is not associative";
  (* Two values need no law *)
  prints "[8 - 3, 6 / 4, 7 mod 5, -1 - -1]" "[5, 3/2, 2, 0]";
  prints "[1 < 2, 1 > 2, 1 ≠ 2, 1 = 2]" "[true, false, true, false]";
  prints "(Number × String)((1, \"a\"))" "true";
  prints "(Number → Number)(neg)" "true";
  prints "Char < Number" "false";
  prints "Integer sub Number" "true";
  prints "fn((op, a), a op a)(-, 3)" "0";
  prints "let(cat => fn((a, b), a), 1 cat 2)" "1";
  prints "n => 5\nn - 1" "4";
  prints "(1 + 2) = 3" "true";
  prints "1(+, 2) < 4" "true";
  prints "x => 1\nclaim(x = 1, x < 2)" "true";
  fails "x => 1\nclaim(x = 2, x)" "unification of 1 and 2 fails";
  fails "k => 5\n1 k 2" "Number 5 is a value";
  (* Relations *)
  prints "x => 5\n[1 < x < 10, 1 < x < 3, 10 > x > 1 > 0, x = 5 = 5, 1 = 1 = 2]" "[true, false, true, true, false]";
  prints "[<(1, 2, 3), >(1, 2, 3), sub({1}, {1, 2}, Number)]" "[true, false, true]";
  prints "'a' < 'b' < 'c'" "true";
  prints "{1} < {1, 2} < Integer < Number" "true";
  prints "same => =\n1 same 1 same 1" "true";
  prints "fn((op, a), a op a op a)(<, 3)" "false";
  let le = "le => fn((x, y), not(x > y))\n" in
  prints (le ^ "claim(Transitive(Number, le), [1 le 2 le 2, 1 le 3 le 2, le(1, 2, 3, 0)])") "[true, false, false]";
  fails (le ^ "1 le 2 le 3") "or claim Semigroup(T, le) or Transitive(T, le)";
  fails (le ^ "le(1, 2, 3)") "takes 2 argument(s), got 3";
  fails "near => fn((x, y), abs(x - y) < 2)\nclaim(Transitive(Number, near), 1 near 2)" "the claim Transitive is false: it is not transitive for";
  prints "Transitive(Number, ≠)" "false";
  let both = "eq => fn((x, y), x = y)\nB => {true, false}\nclaim(Semigroup(B, eq), Transitive(B, eq), " in
  prints (both ^ "false eq true)") "false";
  fails (both ^ "false eq true eq false)") "is claimed to be both associative and transitive";
  fails "1 < 2 < true" "`<` is not defined for";
  prints "1 < 0 < true" "false";
  fails "k => 5\n1 k 2 k 3" "`k` is not known to be associative or transitive";
  fails "7 mod 5 mod 2" "as in (a mod b) mod c";
  (* - and / are right actions, folded from the left; → folds from the right,
     and × is the flat product *)
  prints "[1 - 2 - 3, 1 / 2 / 3, 8(-, 3, 2), 12(/, 3, 2)]" "[-4, 1/6, 3, 2]";
  prints "[(Number × Number × Number)((1, 2, 3)), ((Number × Number) × Number)((1, 2, 3))]" "[true, false]";
  prints "(Number → Number → Number)(fn(x, fn(y, x + y)))" "true";
  prints "=(Number → Number → Number, Number → (Number → Number), Number -> Number -> Number)" "true";
  prints "=(Number → Number → Number, (Number → Number) → Number)" "false";
  (* a relation asks about all pairs: ≠ says that all differ *)
  prints "[1 ≠ 2 ≠ 3, 1 ≠ 2 ≠ 1, 1 /= 2 /= 3, 1(≠, 2, 1), 2 /= 2]" "[true, false, true, false, false]";
  fails "1 / 2 / 0" "division by zero";
  fails "1 × 2 × 3" "`product` expects a type or a set";
  (* a seed is the first argument *)
  prints "[1(<, 2, 3), 1(<, 3, 2), 2(=, 2, 2)]" "[true, false, true]";
  fails "big => fn((x, y), if(x > y, x, y))\n1(big, 3, 2)" "takes 2 argument(s), got 3";
  (* foldl and foldr make a function of two arguments chainable *)
  prints "sub => fn((x, y), x - y)\n[foldl(sub)(10, 3, 2), foldr(sub)(10, 3, 2), foldl(sub)(4)]" "[5, 9, 4]";
  prints "l => foldl(fn((x, y), x - y))\nr => foldr(fn((x, y), x - y))\n[10 l 3 l 2, 10 r 3 r 2, 10(l, 3, 2)]" "[5, 9, 5]";
  fails "foldl(max)()" "needs at least one argument";
  fails "avg => fn((x, y), (x + y) / 2)\n1 avg 2 avg 3" "`avg` is not known to be associative or transitive";
  prints "avg => fn((x, y), (x + y) / 2)\nfoldl(avg)(1, 2, 3)" "9/4";
  fails "1 < 2 = true" "`=` after `<` needs brackets, as in (a < b) and (b = c)";
  (* Two operators *)
  fails "1 + 2 * 3" "`*` after `+` needs brackets, as in (a + b) * c";
  fails "true and false or true" "`or` after `and` needs brackets";
  prints "2 * 3(+, 1)" "8";
  prints "2(+, 3) * 1" "5";
  fails "5 -1" "-1 is a number here; write a - 1, with a space";
  (* Commas that are missing *)
  fails "[1 x 2]" "a comma may be missing";
  fails "{double inc}" "expected `}`, found `inc`";
  fails "[1 2]" "expected `]`, found `2`";
  fails "1 if 2" "expected end of line";
  fails "1 +" "expected an expression"

let effects () =
  let case ?files src want trace =
    let r, t = run ?files src in
    check src (r = Ok want && t = trace) (fun () ->
        Printf.sprintf "got  %s [%s]\n     want %s [%s]" (show r) t want trace)
  in
  let unit = "map((\"ok\", ()))" in
  case {|effect(log("a"), log("b"))|} unit "log a;log b";
  case {|effect(log("a"), log("b"))|} unit "log a;log b";
  case {|async(read("in"), fn(s, write("out", cat(s, "!"))))|} unit "read in;write out data!";
  case {|effect(read("gone"), log("b"))|} {|map(("err", "no such file: gone"))|} "read gone";
  case {|async(read("gone"), fn(s, log(s)))|} {|map(("err", "no such file: gone"))|} "read gone";
  case "async(defer(1(+, 1)), fn(n, log(n)))" unit "log 2";
  case {|fst(1, log("a"))|} "1" "";
  (* `log` looks at the value, not at how it was made. *)
  case "log(['H', 'i'])" unit "log Hi";
  case "log([72, 105])" unit "log [72, 105]";
  case {|log(lmap(fn(c, char(code(c)(-, 32))), "hi"))|} unit "log HI";
  case {|log("")|} unit "log ";
  case "log([defer('H'), 'i'])" unit "log Hi";
  case {|log(cat("n = ", show(27)))|} unit "log n = 27";
  case {|log(show("Hi"))|} unit {|log "Hi"|};
  case "log(['H', 1(/, 2)])" unit "log ['H', 1/2]";
  case "log('H')" unit "log 'H'";
  case {|log(["ab", "c"])|} unit {|log ["ab", "c"]|};
  case "log([['a', 'b'], ['c']])" unit {|log ["ab", "c"]|};
  case {|log((show(5), true))|} unit {|log ("5", true)|};
  case "log(())" unit "log ()";
  case "nat => fn(n, cat([n], defer(nat(n(+, 1)))))\nlog(take(3, nat(-1)))" unit "log [-1, 0, 1]";
  case "log([-1, defer(1(+, 1))])" unit "log [-1, 2]";
  (* Effects are never cached; pure values are. *)
  case "a => log(\"a\")\neffect(a, a)" unit "log a;log a";
  case "a => log(\"a\")\neffect(a, a, a)" unit "log a;log a;log a";
  case "a => defer(log(\"a\"))\nasync(effect(a, a), ok)" unit "log a;log a";
  case "a => effect(log(\"a\"), log(\"b\"))\neffect(a, a)" unit "log a;log b;log a;log b";
  case "a => async(read(\"in\"), fn(s, log(s)))\neffect(a, a)" unit "read in;log data;read in;log data";
  case "m => map((\"k\", log(\"a\")))\neffect(m(\"k\"), m(\"k\"))" unit "log a;log a";
  case ".(fn(e, effect(e, e)), log)(\"a\")" unit "log a;log a";
  case "a => read(\"gone\")\neffect(a, a)" {|map(("err", "no such file: gone"))|} "read gone";
  case "loop => fn(n, if(=(n,0), ok(n), effect(log(n), defer(loop(pred(n))))))\neffect(loop(2), ok(()))"
    "map((\"ok\", 0))" "log 2;log 1"

(* effect is a monoid over effects that are ok, err, deferred or I/O. Two
   effects are the same when running them gives the same result and the same
   trace. *)
let effect_laws () =
  let outcome e =
    let e = {|named => effect(log("n"), read("in"))|} ^ "\nwhole => " ^ e in
    (* Error positions differ between groupings; the message must not. *)
    let message m =
      match String.rindex_opt m ':' with
      | Some i -> String.sub m i (String.length m - i)
      | None -> m
    in
    let r, t = run (e ^ "\nmain => async(whole, fn(v, ok(force(v))))\nmain") in
    (Result.map_error message r, t)
  in
  let same a b =
    let ra, ta = outcome a and rb, tb = outcome b in
    check (a ^ " == " ^ b) (ra = rb && ta = tb) (fun () ->
        Printf.sprintf "%s [%s]\n     %s [%s]" (show ra) ta (show rb) tb)
  in
  (* Named, so the same effect value is shared by both sides of an effect. *)
  let vs =
    [ "named"; "ok(())"; "ok(1)"; "ok(2)"; {|err("a")|}; {|err("b")|};
      "defer(ok(()))"; "defer(ok(3))"; {|defer(err("c"))|}; "ok(defer(()))";
      "defer(ok(1(/, 0)))"; "defer(1(/, 0))"; "map((\"deferred\", ok(4)))";
      "defer(defer(ok(5)))"; {|log("x")|}; {|read("in")|}; {|read("gone")|};
      {|defer(log("y"))|} ]
  in
  let seq = Printf.sprintf "effect(%s, %s)" in
  List.iter
    (fun a ->
      same (seq "ok(())" a) a;
      same (seq "effect()" a) a;
      same (seq a "ok(())") a;
      List.iter
        (fun b ->
          List.iter
            (fun c ->
              same (seq (seq a b) c) (seq a (seq b c));
              same (Printf.sprintf "effect(%s, %s, %s)" a b c) (seq a (seq b c)))
            vs)
        vs)
    vs;
  let gives src want trace =
    let r, t = outcome src in
    check src (r = Ok want && t = trace) (fun () -> show r ^ " [" ^ t ^ "]")
  in
  gives "effect(named, named)" {|map(("ok", "data"))|} "log n;read in;log n;read in";
  gives {|effect(ok(1), log("x"))|} "map((\"ok\", 1))" "log x";
  gives {|effect(read("in"), log("x"))|} {|map(("ok", "data"))|} "read in;log x";
  gives {|effect(log("x"), err("a"), log("y"))|} {|map(("err", "a"))|} "log x";
  gives {|effect(err("a"), log("x"), err("b"))|} {|map(("err", "a"))|} "";
  (* An err on the left stops a broken deferred part, in either grouping. *)
  gives {|effect(err("a"), effect(defer(1(/, 0)), ok(1)))|} {|map(("err", "a"))|} ""

(* ...and in constant memory. The first step stays reachable through the name
   `head` for the whole run, so any link from one step to the next would show. *)
let loop_memory () =
  let heap () = (Gc.quick_stat ()).heap_words * (Sys.word_size / 8) / 1024 in
  let measure name step =
    Gc.compact ();
    let before = heap () and peak = ref 0 in
    let alarm = Gc.create_alarm (fun () -> peak := max !peak (heap ())) in
    let r, _ =
      run ("loop => fn(n, if(=(n,0), ok(()), " ^ step
           ^ "))\nhead => loop(1000000)\nasync(head, ok)")
    in
    Gc.delete_alarm alarm;
    (* The alarm only rings after a major collection, and a run that needs
       little memory may have none. *)
    peak := max !peak (heap ());
    let grown = !peak - before in
    check ("memory of a million steps, " ^ name)
      (Result.is_ok r && grown < 8192)
      (fun () -> Printf.sprintf "%s, grew by %d KB" (show r) grown)
  in
  let next = "defer(loop(pred(n)))" in
  measure "with a value" ("effect(async(ok(n), ok), " ^ next ^ ")");
  measure "with ()" ("effect(async(ok(n), fn(x, ok(()))), " ^ next ^ ")");
  measure "without I/O" ("effect(ok(n), " ^ next ^ ")");
  measure "only defer" next;
  measure "through async" "async(ok(n), fn(x, loop(pred(x))))"

(* Effect loops run in constant stack space: a million steps, in every shape a
   loop can take. *)
let long_loops () =
  let gives name body want =
    let src = "loop => fn(n, " ^ body ^ ")\nasync(loop(1000000), ok)" in
    let r, _ = run src in
    check ("a million steps, " ^ name) (r = Ok want) (fun () -> show r)
  in
  let step = "async(ok(n), ok)" and next = "defer(loop(pred(n)))" in
  let until last body = Printf.sprintf "if(=(n,0), %s, %s)" last body in
  gives "each with a value" (until "ok(())" ("effect(" ^ step ^ ", " ^ next ^ ")")) "map((\"ok\", 1))";
  gives "each with ()" (until "ok(7)" ("effect(async(ok(n), fn(x, ok(()))), " ^ next ^ ")")) "map((\"ok\", 7))";
  gives "ending in err" (until {|err("end")|} ("effect(" ^ step ^ ", " ^ next ^ ")")) {|map(("err", "end"))|};
  gives "through async" (until "ok(7)" "async(ok(n), fn(x, loop(pred(x))))") "map((\"ok\", 7))";
  gives "without I/O" (until "ok(())" ("effect(ok(n), " ^ next ^ ")")) "map((\"ok\", 1))";
  gives "nested on the left" (until "ok(7)" ("effect(" ^ next ^ ", " ^ step ^ ")")) "map((\"ok\", 1000000))";
  (* Pure code can wait for a long pure sequence too. *)
  let r, _ = run "loop => fn(n, if(=(n,0), ok(()), effect(ok(n), defer(loop(pred(n))))))\n\n=(loop(1000000), ok(1))" in
  check "a million steps, compared with =" (r = Ok "true") (fun () -> show r)

(* Calls that wait for another one are not on the stack of the interpreter. *)
let deep_recursion () =
  let down body = "f => fn(n, if(=(n, 0), " ^ body ^ "))\n" in
  prints (down "0, n(+, f(pred(n)))" ^ "f(990000)") "490050495000";
  prints (down "[], cat([n], f(pred(n)))" ^ "len(f(100000))") "100000";
  prints (down "true, and(true, f(pred(n)))" ^ "f(100000)") "true";
  prints (down "true, and((true, f(pred(n))))" ^ "f(100000)") "true";
  prints (down "false, or(false, false, f(pred(n)))" ^ "f(100000)") "false";
  prints (down "false, false(or, f(pred(n)))" ^ "f(100000)") "false";
  prints (down "true, if(f(pred(n)), true, false)" ^ "f(100000)") "true";
  prints (down "succ, f(pred(n))" ^ "g => fn(n, if(=(n, 0), 7, f(0)(g(pred(n)))))\ng(100000)") "100007";
  prints (down "fn(x, x), fn(x, succ(f(pred(n))(x)))" ^ "f(100000)(5)") "100005";
  prints (down "0, max(f(pred(n)), n)" ^ "f(100000)") "100000";
  prints "fix(fn(self, fn(n, if(=(n, 0), 0, succ(self(pred(n)))))))(100000)" "100000";
  (* Several calls that wait, one after another. *)
  prints (down "0, 1(+, 1(+, f(pred(n))))(+, f(0))" ^ "f(100000)") "200000";
  prints "fib => fn(n, if(<(n, 2), n, fib(pred(n))(+, fib(n(-, 2)))))\nfib(15)" "610";
  (* What is written can be nested as deep. *)
  prints (down "0, (1, f(pred(n)))" ^ "len(show(f(100000)))") "500001";
  prints (down "0, [f(pred(n))]" ^ "len(show(f(100000)))") "200001";
  let r, _ = run (down "0, (1, f(pred(n)))" ^ "f(300000)") in
  check "a value nested 300,000 deep is written"
    (match r with Ok s -> String.length s = 1_500_001 | Error _ -> false)
    (fun () -> match r with Ok s -> string_of_int (String.length s) | Error m -> m);
  fails "x => map((1, x))\nx" "recursion is too deep";
  (* Questions about types are answered the same however deep the program is. *)
  let small = "small => fn(x, <(succ(x), 5))\n" in
  prints (small ^ down "sub({1,2}, small), and(true, f(pred(n)))" ^ "f(100000)") "true";
  prints (small ^ down "sub({1,7}, small), or(false, f(pred(n)))" ^ "f(100000)") "false";
  (* A missing base case still ends, and says where. *)
  let ends name src where limit =
    let r, _ = run src in
    let want = Printf.sprintf "%s: recursion is too deep (over %d nested calls)" where limit in
    check ("recursion without an end, " ^ name)
      (match r with Error m -> contains m want | Ok _ -> false)
      (fun () -> show r)
  in
  ends "an argument" "f => fn(n, n(+, f(succ(n))))\nf(0)" "1:19" 1_000_000;
  ends "a function" "f => fn(n, f(n)(0))\nf(0)" "1:12" 1_000_000;
  ends "a condition" "f => fn(n, if(f(n), 1, 2))\nf(0)" "1:15" 1_000_000;
  ends "a list" "f => fn(n, [n, f(n)])\nf(0)" "1:16" 1_000_000;
  ends "and" "f => fn(n, and(true, f(n)))\nf(0)" "1:22" 1_000_000;
  ends "with a question in every call" (small ^ "f => fn(n, and(sub({1,2}, small), f(succ(n))))\nf(0)") "2:20" 1_000_000;
  (* Through the entries of a map, the interpreter itself is recursive. *)
  ends "an entry" "f => fn(n, succ(map((1, f(n)))(1)))\nf(0)" "1:22" 10_000;
  ends "fix" "fix(fn(self, fn(n, succ(self(n)))))(0)" "1:25" 1_000_000;
  (* An error leaves nothing behind that waits. *)
  let session = Interp.session (Interp.create (fst (recorder []))) in
  let enter src = Interp.eval_source session src in
  ignore (enter "f => fn(n, succ(f(n)))\ng => fn(n, if(=(n, 0), 0, succ(g(pred(n)))))\n");
  let first = enter "f(0)\n" in
  let after = enter "g(900000)\n" in
  check "deep calls after an error in the REPL" (Result.is_error first && after = Ok [ "900000" ])
    (fun () -> match after with Ok _ -> "no error at first" | Error m -> m)

let laws () =
  let holds src =
    let r, _ = run src in
    check src (Result.is_ok r) (fun () -> show r)
  in
  let p = Printf.sprintf in
  List.iter
    (fun (op, vs) ->
      List.iter
        (fun a ->
          holds (p "claim(=(%s(%s(), %s), %s))" op op a a);
          holds (p "claim(=(%s(%s, %s()), %s))" op a op a);
          List.iter (fun b ->
              List.iter (fun c ->
                  holds (p "claim(=(%s(%s(%s,%s),%s), %s(%s,%s(%s,%s))))" op op a b c op a op b c))
                vs)
            vs)
        vs)
    [ ("+", [ "0"; "1"; "-2" ]); ("*", [ "0"; "1"; "3" ]);
      ("and", [ "true"; "false" ]); ("or", [ "true"; "false" ]);
      ("cat", [ "[]"; "[1]"; {|"ab"|} ]);
      ("union", [ "{}"; "{1}"; "map((1, 2), (3, 4))" ]);
      ("inter", [ "{1,2}"; "{2}"; "{}" ]) ]

let modules () =
  let project ?(args = []) ?(convert = true) files =
    let dir = Filename.temp_file "axm" "" in
    Sys.remove dir;
    Sys.mkdir dir 0o755;
    List.iter
      (fun (name, src) ->
        let path = Filename.concat dir name in
        let parent = Filename.dirname path in
        if not (Sys.file_exists parent) then Sys.mkdir parent 0o755;
        let oc = open_out path in
        output_string oc (if convert then as_file name src else src);
        close_out oc)
      files;
    let rt, trace = recorder [] in
    let out = ref [] in
    let r =
      Interp.run_file ~args (Interp.create rt) ~print:(fun s -> out := s :: !out)
        (Filename.concat dir "main.axm")
    in
    agree (String.concat "\n" (List.map snd files))
      (Check.file ~args (Filename.concat dir "main.axm")) r;
    (r, String.concat ";" (List.rev !out), trace ())
  in
  let shown r = match r with Ok () -> "ok" | Error e -> e in
  let good name files want =
    let r, out, _ = project files in
    check name (r = Ok () && out = want) (fun () -> shown r ^ " / " ^ out)
  in
  let bad name files want log =
    let r, _, t = project files in
    check name (match r with Error e -> contains e want && t = log | _ -> false)
      (fun () -> shown r ^ " / " ^ t)
  in
  good "relative imports"
    [ ("main.axm", "import(\"lib/a\" => L)\n[L(\"f\")(1), L(\"B\")(\"g\")(1)]");
      ("lib/a.axm", "import(\"../b\" => B)\nf => fn(x, B(\"g\")(x)(+, 1))");
      ("b.axm", "g => fn(x, x(*, 10))") ]
    "[11, 10]";
  good "circular imports"
    [ ("main.axm", "import(\"a\" => A)\nA(\"even\")(10)");
      ("a.axm", "import(\"b\" => B)\nk => B(\"one\")\neven => fn(n, if(=(n,0), true, B(\"odd\")(pred(n))))");
      ("b.axm", "import(\"a\" => A)\none => 1\ntwo => A(\"k\")(+, 1)\nodd => fn(n, if(=(n,0), false, A(\"even\")(pred(n))))") ]
    "true";
  bad "circular values"
    [ ("main.axm", "import(\"a\" => A, A(\"x\"))");
      ("a.axm", "import(\"b\" => B)\nx => B(\"y\")");
      ("b.axm", "import(\"a\" => A)\ny => A(\"x\")") ]
    "circular dependency" "";
  (* A proof in a module is checked on import, as a claim is. *)
  let wrong = "proof(x => Number, =(x(*, x), x))" in
  bad "a false proof in a module"
    [ ("main.axm", "import(\"lib\" => L)\nlog(\"no\")"); ("lib.axm", "a => 1\n" ^ wrong) ]
    "lib.axm:3:7: the law does not hold for Number" "";
  bad "a false proof behind another module"
    [ ("main.axm", "import(\"a\" => A)\nlog(\"no\")"); ("a.axm", "import(\"b\" => B)"); ("b.axm", wrong) ]
    "b.axm:1:7: the law does not hold for Number" "";
  bad "a false proof about a function of the module"
    [ ("main.axm", "import(\"lib\" => L, L)"); ("lib.axm", "proof(x => Number, =(f(x), x))\nf => fn(x, x(+, 1))") ]
    "lib.axm:3:7: the law does not hold for Number" "";
  bad "a proof that holds, and one with a gap"
    [ ("main.axm", "import(\"lib\" => L)\nL(\"a\")");
      ("lib.axm", "a => 1\nproof(x => Number, =(x(+, a), a(+, x)))\nproof(x => Integer, x(*, x)(*, x)(≠, x(+, 1)))") ]
    "lib.axm:4:1: this proof has a gap" "";
  bad "a wrong value in a library, of a name that is not exported"
    [ ("main.axm", "import(\"lib\" => L)\nL(\"a\")"); ("lib.axm", "let(a => 1, b => 1(/, 0), export(a))") ] "lib.axm:1:18: division by zero" "";
  bad "a name of a library that is not exported"
    [ ("main.axm", "import(\"lib\" => L(b))\nb"); ("lib.axm", "let(a => 1, b => 2, export(a))") ] "the Theory does not export \"b\"" "";
  bad "a function of the module that is called proof"
    [ ("main.axm", "import(\"lib\" => L)\nL(\"a\")"); ("lib.axm", "let(a => 1, proof => fn((x, y), ()), export(a))") ]
    "lib.axm:1:13: `proof` is reserved" "";
  bad "a false proof in a module read at run time"
    [ ("main.axm", "async(open(cat(\"li\", \"b\")), fn(m, log(\"no\")))"); ("lib.axm", wrong) ]
    "the law does not hold for Number" "";
  (* open in a let *)
  let lib = [ ("lib.axm", "two => 2\ninc => fn(x, x(+, 1))\nhalf => fn(n, 1(/, n))") ] in
  good "import: inside a function and a let"
    (("main.axm", "[let(x => import(\"lib\" => L(inc, two), inc(two)), x), fn(two, import(\"lib\" => L(inc), let(a => inc(two), (two, a))))(7)]") :: lib)
    "[3, (7, 8)]";
  (* a => b is the pair (a, b) *)
  good "import: pairs" (("main.axm", "import((\"lib\", L), (\"lib\", M(inc, two)), [inc(two), L(\"two\")])") :: lib) "[3, 2]";
  good "import: a pair as the body" (("main.axm", "[import(\"lib\" => L(two), two => 1), import((\"lib\", L(inc)), (\"a\", inc(1)))]") :: lib)
    "[(2, 1), (\"a\", 2)]";
  good "import: pairs on a line" (("main.axm", "import((\"lib\", L), (\"lib\", M(inc)))\ninc(L(\"two\"))") :: lib) "3";
  good "import: a pair as the body on a line" (("main.axm", "import(\"lib\" => L(inc), ((\"a\", inc(1))))") :: lib) "(\"a\", 2)";
  bad "let: an error in a library"
    (("main.axm", "import(\"lib\" => L(half))\nlet((b, half(a)), (a, 0), b)") :: lib)
    "main.axm:3:9: division by zero\n  inside " "";
  good "let: files that import each other"
    [ ("main.axm", "import(\"a\" => A)\nA(\"f\")(1)");
      ("a.axm", "f => fn(x, import(\"b\" => B(two), let((y, two), y(+, x))))\ng => fn(x, let((z, w), (w, x), z))");
      ("b.axm", "import(\"a\" => A)\ntwo => A(\"g\")(2)") ]
    "3";
  bad "a missing static import is found in a branch that never runs"
    [ ("main.axm", "if(true, 1, import(\"gone\" => G, 2))") ]
    "main.axm:1:20: cannot load module" "";
  (* import *)
  let lib = [ ("lib.axm", "two => 2\ninc => fn(x, x(+, 1))\nlen => fn(_, 7)"); ("plain.axm", "map(\"a\" => 1)"); ("one.axm", "1");
              ("adds.axm", "fn(n, let(f => fn(x, x(+, n)), export(f)))") ] in
  let takes name src want = good ("import: " ^ name) (("main.axm", src) :: lib) want in
  let closed name src want = bad ("import: " ^ name) (("main.axm", src) :: lib) want "" in
  takes "the file under a name" "import(\"lib\" => L, [L(\"inc\")(L(\"two\")), len([1])])" "[3, 1]";
  takes "names from it" "import(\"lib\" => L(two, inc), [inc(two), len([1]), L(\"two\")])" "[3, 1, 2]";
  takes "in any order" "import(\"lib\" => L(inc, two), [inc(two), len([1])])" "[3, 1]";
  takes "a name that is built in" "import(\"lib\" => L(len), len([1]))" "7";
  takes "the value of the body" "1 + import(\"lib\" => L(two), two)" "3";
  takes "a pair as the body" "import(\"lib\" => L(two), (two => 1))" "(2, 1)";
  takes "a file that is no Theory" "import(\"plain\" => P, P(\"a\"))" "1";
  takes "another name in a let" "import(\"lib\" => L(two), let(two2 => L(\"two\"), two => 5, (two, two2)))" "(5, 2)";
  takes "the inner one counts" "import(\"lib\" => L(two), import(\"plain\" => L, L(\"a\") + two))" "3";
  takes "a file twice" "import(\"lib\" => A(two), \"lib\" => B, (two, B(\"two\"), A = B))" "(2, 2, true)";
  takes "a file that is a number" "import(\"one\" => one, one)" "1";
  takes "a file that is a function" "import(\"adds\" => K, let(A => K(1), B => K(2), [A(\"f\")(1), B(\"f\")(1)]))" "[2, 3]";
  takes "a line of a session" "import(\"lib\" => L(two, inc))\ninc(two)" "3";
  closed "a name that is not there" "import(\"lib\" => L(tow), 1)" "main.axm:1:19: the Theory does not export \"tow\"";
  closed "a name that is not there, through the file" "import(\"lib\" => L, L(\"tow\"))" "main.axm:1:20: the Theory does not export \"tow\"";
  closed "a file that is not there" "import(\"gone\" => G, 1)" "main.axm:1:8: cannot load module";
  closed "names from a map" "import(\"plain\" => P(a), a)" "main.axm:1:21: names in brackets need a Theory, the value of export(...), got Map";
  closed "names from a file with parameters" "import(\"adds\" => A(f), f(1))" "names in brackets need a Theory";
  closed "arguments next to the path" "import(\"adds\"(1) => A(f), f(1))" "main.axm:1:8: `import` gives what is in the file; call it in a let";
  good "import: names go on through a file"
    [ ("main.axm", "import(\"a\" => A(x, y), x(+, y))"); ("a.axm", "import(\"b\" => B(x), let(y => 1, export(x, y)))"); ("b.axm", "x => 2") ]
    "3";
  good "import: files that take names from each other"
    [ ("main.axm", "import(\"a\" => A(f, g), [f(1), g(1)])");
      ("a.axm", "import(\"b\" => B(g), let(f => fn(x, x(+, 1)), export(f, g)))");
      ("b.axm", "import(\"a\" => A(f), let(g => fn(x, f(f(x))), export(f, g)))") ]
    "[2, 3]";
  (* An error in a library is reported at the call that led there. *)
  let lib =
    [ ("lib.axm",
       "half => fn(n, 10(/, n))\n\
        outer => fn(n, half(n)(+, 1))\n\
        each => fn((h, n), h(n))\n\
        after => fn((h, n), let((x, h(1)), half(n)))\n\
        later => fn((h, n), cat([n], defer(later(h, h(n)))))\n\
        two => fn(x, fn(y, x(/, y)))\n\
        try => fn((h, n), if(sub({1}, fn(v, h(v)(>, 0))), half(n), 0))\n\
        record => fn(n, map((\"a\", half(n))))\n\
        assumes => fn(m, claim(Semigroup(Number, fn((v, w), if((v * v) < 0, m(2), 0))), m(2)))\n\
        limited => fn((h, n), on(fn(v, h(v)), half)(n))\n\
        find => fn((m, k), m(k))\n\
        pick => fn((h, n), h(n))") ]
  in
  let user = "import(\"lib\" => L(half, outer, each, after, later, two, try, record, assumes, limited, find, pick))\n" in
  let blames name src at place =
    let r, _, _ = project (("main.axm", user ^ src) :: lib) in
    let want = Printf.sprintf "/main.axm:%s: division by zero\n  inside " at in
    check ("blame: " ^ name)
      (match r with
       | Error e -> contains e want && String.ends_with ~suffix:("/lib.axm:" ^ place) e
       | Ok () -> false)
      (fun () -> shown r)
  in
  blames "a call" "half(0)" "3:1" "2:15";
  blames "the last call in this file" "f => fn(n, half(n))\nf(0)" "3:12" "2:15";
  blames "calls between functions of the library are left out" "outer(0)" "3:1" "2:15";
  blames "a function that the library gets" "each(half, 0)" "3:1" "2:15";
  blames "a call in a function that the library calls" "each(fn(n, half(n)), 0)" "3:12" "2:15";
  blames "after a function from here has returned" "after(fn(v, succ(v)), 0)" "3:1" "2:15";
  blames "a built-in that calls the library" "[head(lmap(half, [1, 0])),\nhead(tail(lmap(half, [1, 0])))]" "4:11" "2:15";
  blames "after deep calls" "f => fn(n, if(=(n, 0), 0, succ(f(pred(n)))))\nhalf(mod(f(20000), 2))" "4:1" "2:15";
  blames "inside deep calls" "f => fn(n, if(=(n, 0), half(0), succ(f(pred(n)))))\n\nf(20000)" "3:24" "2:15";
  blames "after an argument" "f => fn(n, if(=(n, 0), 0, succ(f(pred(n)))))\nd => after(fn(v, half(f(v))), 0)\nd" "4:6" "2:15";
  blames "a value that is computed later" "xs => later(half, 10)\nn => head(tail(tail(xs)))\n[head(tail(xs)), head(tail(later(half, 0)))]" "5:28" "2:15";
  blames "a deferred value" "x => defer(half(0))\nx(+, 1)" "3:12" "2:15";
  blames "a value in a map" "r => record(0)\nr(\"a\")" "3:6" "2:15";
  blames "a second argument" "g => two(1)\ng(0)" "4:1" "7:20";
  blames "after a question about a type" "try(fn(v, succ(v)), 0)" "3:1" "2:15";
  blames "a continuation" "async(ok(0), half)" "3:1" "2:15";
  blames "a claim" "claim(=(half(0), 1), 1)" "3:9" "2:15";
  blames "after a domain that cannot be decided" "limited(fn(v, =(fn(x, 1), fn(x, 2))), 0)" "3:1" "2:15";
  let r, _, _ = project (("main.axm", user ^ "find(map((1, fn(n, half(n))(0))), 5)") :: lib) in
  check "blame: after a value that is tried and fails"
    (match r with Error e -> contains e "/main.axm:3:1: key 5 is not in the domain of the map\n  inside " | _ -> false)
    (fun () -> shown r);
  blames "a value that failed before" "assumes(map((1, true), (2, half(0))))" "3:28" "2:15";
  let stays name files want =
    let r, _, _ = project files in
    check ("blame: " ^ name)
      (match r with Error e -> contains e want && not (contains e "inside") | Ok () -> false)
      (fun () -> shown r)
  in
  stays "an error in this file" (("main.axm", user ^ "each(fn(n, 1(/, n)), 0)") :: lib)
    "/main.axm:3:12: division by zero";
  stays "a library that fails on its own" [ ("main.axm", "import(\"lib\" => L(x))\nx"); ("lib.axm", "x => 1(/, 0)") ]
    "/lib.axm:2:6: division by zero";
  stays "a library that fails, after a call" [ ("main.axm", "f => fn(x, x)\nimport(\"lib\" => L)\nf(L(\"x\"))"); ("lib.axm", "x => 1(/, 0)") ]
    "/lib.axm:2:6: division by zero";
  (* A file is one expression. *)
  let one name src want =
    let r, _, _ = project ~convert:false [ ("main.axm", src) ] in
    check ("file: " ^ name) (match r with Error e -> contains e want | Ok () -> false) (fun () -> shown r)
  in
  one "empty" "-- nothing\n" "main.axm:2:1: a file is one expression, and this one is empty";
  one "two expressions" "1\n2" "main.axm:2:1: a file is one expression, which ends above";
  one "a binding" "x => 1\n-- a comment\n\nx" "main.axm:4:1: a file is one expression, which ends above";
  one "an old binding" "x = 1\n\nx" "main.axm:3:1: a file is one expression, which ends above; put names in let(x => ..., body)";
  one "an old binding on its own" "x = 1" "main.axm:1:1: `x` is not bound; `=` only compares, and a name gets its value in let(x => ..., body)";
  one "import alone" "import(\"lib\" => L)\n" "main.axm:1:1: `import` takes files and then a body";
  good "file: comments and empty lines around it" [ ("main.axm", "\n-- one\n\n1(+, 1) -- two\n\n-- three\n") ] "2";
  good "file: names in claims in names"
    [ ("main.axm", "let(x => 1, claim(=(x, 1), let(y => x(+, 1), claim(=(y, 2), [x, y]))))") ] "[1, 2]";
  (* What a library exports *)
  good "file: the empty Theory" [ ("main.axm", "import(\"lib\" => L, L)"); ("lib.axm", "export()") ] "export()";
  good "file: only `export` gives a Theory"
    [ ("main.axm", "import(\"a\" => A, \"b\" => B, (Theory(A), Theory(B), A = B))");
      ("a.axm", "let(x => 1, export(x))"); ("b.axm", "map(\"x\" => 1)") ] "(true, false, false)";
  good "file: with parameters"
    [ ("main.axm", "import(\"lib\" => L, let(A => L(1), B => L(2), [A(\"f\")(1), B(\"f\")(1)]))");
      ("lib.axm", "fn(n, let(f => fn(x, x(+, n)), export(f)))") ]
    "[2, 3]";
  good "file: a function keeps the mark of its claim"
    [ ("main.axm", "import(\"lib\" => L(top), top(1, 3, 2))");
      ("lib.axm", "let(top => fn((x, y), if(x(>, y), x, y)), claim(Semigroup(Number, top), export(top)))") ]
    "3";
  bad "circular imports without a map of names"
    [ ("main.axm", "import(\"a\" => A, A)"); ("a.axm", "import(\"b\" => B, B(1))"); ("b.axm", "fn(x, import(\"a\" => A, A))") ]
    "circular import: the value of" "";
  (* Running a file *)
  let runs ?(args = []) src want log =
    let r, out, t = project ~args [ ("main.axm", src) ] in
    check ("run: " ^ src)
      (match r with Ok () -> out = want && t = log | Error e -> contains e want && t = log)
      (fun () -> shown r ^ " / " ^ out ^ " / " ^ t)
  in
  runs ~args:[ "a"; "b c" ] "fn(args, args)" "[\"a\", \"b c\"]" "";
  runs "fn(args, args)" "[]" "";
  runs ~args:[ "a" ] "fn(args, log(head(args)))" "" "log a";
  runs ~args:[ "a" ] "on(List(String), len)" "1" "";
  runs ~args:[ "a" ] "1" "1" "";
  runs "fn(args, err(\"use: x\"))" "err: use: x" "";
  runs "err(\"no\")" "err: no" "";
  runs "ok(5)" "" "";
  runs "log(\"x\")" "" "log x";
  runs "[log(\"x\")](=, 1)" "false" "";
  runs "fn((a, b), a)" "not of a list of texts" "";
  runs "fn((), 1)" "not of a list of texts" "";
  runs "Monoid" "not of a list of texts" "";
  runs "div" "not of a list of texts" "";
  runs "on(Monoid, fn(m, 1))" "not of a list of texts" "";
  bad "open is an effect"
    [ ("main.axm",
       "load => fn(n, open(cat(\"p/\", n)))\n\
        effect(async(load(\"one\"), fn(m, log(m(\"v\")))), async(load(\"bad\"), fn(m, log(m(\"v\")))))");
      ("p/one.axm", "v => 1"); ("p/bad.axm", "v => 1(/, 0)") ]
    "division by zero" "log 1";
  (* `open` is not cached either: the file is read each time. *)
  let dir = Filename.temp_file "axm" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o755;
  let file name = Filename.concat dir name in
  let save name src =
    let oc = open_out (file name) in
    output_string oc src;
    close_out oc
  in
  save "p.axm" "map(\"v\" => 1)";
  save "main.axm"
    "let(name => \"p\", show => async(open(cat(name)), fn(m, log(m(\"v\")))),\n\
     effect(show, write(\"p\", \"map(\\\"v\\\" => 2)\"), show))";
  let rt, trace = recorder [] in
  let rt = { rt with write = (fun _ s -> save "p.axm" s; Ok ()) } in
  let r = Interp.run_file (Interp.create rt) ~print:ignore (file "main.axm") in
  check "open reads the file again" (r = Ok () && trace () = "log 1;log 2") (fun () ->
      shown r ^ " / " ^ trace ())

(* The names of a let mean the same as those of a file, in any order. *)
let random_lets () =
  Random.init 23;
  let pick a = a.(Random.int (Array.length a)) in
  let p = Printf.sprintf in
  let numbers = [| "a"; "b"; "c" |] and functions = [| "f"; "g" |] in
  (* A function only calls one with a smaller number, so that all runs end. *)
  let rec num ?(calls = true) ?(numbers = numbers) d own =
    let num = num ~calls ~numbers in
    if d = 0 || Random.int 4 = 0 then
      if Random.int 3 = 0 then string_of_int (Random.int 4) else pick (Array.append own numbers)
    else
      match Random.int 7 with
      | 0 | 1 -> p "%s(%s, %s)" (num (d - 1) own) (pick [| "+"; "-"; "*" |]) (num (d - 1) own)
      | 2 -> p "if(=(%s, %s), %s, %s)" (num 0 own) (num 0 own) (num (d - 1) own) (num (d - 1) own)
      | 3 | 4 when calls -> p "%s(%s)" (pick functions) (num (d - 1) own)
      | 5 -> p "let((u, w(+, 1)), (w, %s), u)" (num (d - 1) own)
      | _ -> p "6(/, %s)" (num (d - 1) own)
  in
  let shuffle l = List.map snd (List.sort compare (List.map (fun x -> (Random.bits (), x)) l)) in
  let fine = ref 0 and wrong = ref 0 in
  for _ = 1 to 1_000 do
    let func name =
      let num d = num ~calls:false d [| "n" |] in
      (name, p "fn(n, if(n(<, 1), %s, %s))" (num 1)
         (if Random.bool () then p "%s(n(-, 1))" (pick functions) else num 2))
    in
    let claim = if Random.int 4 = 0 then [ (num 1 [||] ^ "(+, 0)", num 1 [||]) ] else [] in
    (* Any number may use any other, or only one with a later name. *)
    let free = Random.int 4 = 0 in
    let own =
      List.mapi
        (fun i x -> (x, num ~numbers:(if free then numbers else Array.append [| "1" |] (Array.sub numbers (i + 1) (2 - i))) 2 [||]))
        (Array.to_list numbers)
    in
    let names = List.map func (Array.to_list functions) @ own in
    let body = num 2 [||] in
    let file =
      String.concat "\n"
        (shuffle
           (List.map (fun (l, r) -> l ^ " => " ^ r) names
           @ List.map (fun (l, r) -> p "claim(=(%s, %s))" l r) claim))
      ^ "\n" ^ body
    in
    let pairs l = String.concat ", " (List.map (fun (x, e) -> p "(%s, %s)" x e) l) in
    let claimed = List.map (fun (l, r) -> p "=(%s, %s)" l r) claim in
    let body = if claim = [] then body else p "claim(%s, %s)" (String.concat ", " claimed) body in
    let entries = pairs (shuffle names) in
    let a, _ = run file in
    let same src =
      let b, _ = run src in
      let ok = match a, b with Ok x, Ok y -> x = y | Error _, Error _ -> true | _ -> false in
      check ("a let as a file: " ^ src) ok (fun () -> p "file %s\n     let  %s" (show a) (show b))
    in
    same (p "let(%s, %s)" entries body);
    same (p "fn(a, let(%s, %s))(9)" entries body);
    incr (if Result.is_ok a then fine else wrong)
  done;
  check "random lets: both outcomes are common" (!fine > 100 && !wrong > 100) (fun () ->
      p "%d fine, %d wrong" !fine !wrong)

let sessions () =
  let rt, _ = recorder [] in
  let s = Interp.session (Interp.create rt) in
  let step src want =
    let r = Interp.eval_source s src in
    let got = match r with Ok l -> Some (String.concat ";" l) | Error _ -> None in
    check ("session: " ^ src) (got = want) (fun () ->
        match r with Ok l -> String.concat ";" l | Error e -> e)
  in
  step "x => 1" (Some "");
  step "x => 2" None;
  step "x" (Some "1");
  step "y => 1(/, 0)" None;
  step "y => x(+, 1)" (Some "");
  step "y" (Some "2");
  (* A claim without a body is for the lines after it. *)
  step "top => fn((a, b), if(a(>, b), a, b))" (Some "");
  step "top(1, 3, 2)" None;
  step "claim(Semigroup(Number, top))\ntop(1, 3, 2)" (Some "3");
  step "top(4, 5, 6)" (Some "6");
  step "claim(=(top(1, 2), 1))" None;
  List.iter
    (fun (src, want) ->
      check ("incomplete: " ^ src) (Lexer.incomplete src = want) (fun () -> "wrong"))
    [ ("f(1,", true); ("f(1)", false); ("\"(", false); ("", false) ]

let examples () =
  let go name =
    let rt, trace = recorder [] in
    let r = Interp.run_file (Interp.create rt) ~print:ignore ("../examples/" ^ name) in
    check (name ^ " passes the checker") (Check.file ("../examples/" ^ name) = Passed)
      (fun () -> "it does not");
    (r, trace ())
  in
  let show (r, t) () = (match r with Ok () -> "ok" | Error e -> e) ^ " / " ^ t in
  let r = go "tour.axm" in
  check "tour.axm" (r = (Ok (), "log tour.axm: every claim holds")) (show r);
  let r = go "combinatorics.axm" in
  check "combinatorics.axm" (r = (Ok (), "log 10 choose 3 is 120")) (show r);
  let r = go "graph.axm" in
  check "graph.axm" (r = (Ok (), "log graph.axm: every claim holds")) (show r);
  let r = go "derivative.axm" in
  check "derivative.axm" (r = (Ok (), "log derivative.axm: every claim holds")) (show r);
  let r = go "infinitesimal.axm" in
  check "infinitesimal.axm" (r = (Ok (), "log infinitesimal.axm: every claim holds")) (show r);
  let r = go "geometry.axm" in
  check "geometry.axm" (r = (Ok (), "log geometry.axm: every claim holds")) (show r);
  let r = go "quantum.axm" in
  check "quantum.axm" (r = (Ok (), "log quantum.axm: every claim holds")) (show r);
  let r = go "linear.axm" in
  check "linear.axm" (r = (Ok (), "log linear.axm: every claim holds")) (show r);
  let r = go "algebraic.axm" in
  check "algebraic.axm" (r = (Ok (), "log algebraic.axm: every claim holds")) (show r);
  let r = go "series.axm" in
  check "series.axm" (r = (Ok (), "log series.axm: every claim holds")) (show r);
  let r = go "string_theory.axm" in
  check "string_theory.axm" (r = (Ok (), "log string_theory.axm: every claim holds")) (show r);
  let r = go "hello.axm" in
  check "hello.axm"
    (r = (Error "err: no such file: no-such-file", "log hello, axm;read no-such-file"))
    (show r)

(* examples/lib/bernoulli.axm against the usual recurrence, with B(1) = 1/2:
   the sum of C(n+1, k) B(k) for k from 0 to n is n + 1. *)
let bernoulli () =
  let last = 60 in
  let b = Array.make (last + 1) Q.zero in
  for n = 0 to last do
    let sum = ref Q.zero in
    for k = 0 to n - 1 do
      sum := Q.add !sum (Q.mul (Q.of_bigint (Z.bin (Z.of_int (n + 1)) k)) b.(k))
    done;
    b.(n) <- Q.sub Q.one (Q.div !sum (Q.of_int (n + 1)))
  done;
  let rt, _ = recorder [] in
  let s = Interp.session (Interp.create rt) in
  let eval = Interp.eval_source s in
  check "bernoulli: import" (Result.is_ok (eval (taking "../examples/lib/bernoulli")))
    (fun () -> "it fails");
  Array.iteri
    (fun n want ->
      let r = eval (Printf.sprintf "bernoulli(%d)" n) in
      check (Printf.sprintf "bernoulli(%d)" n) (r = Ok [ Q.to_string want ]) (fun () ->
          match r with Ok l -> String.concat ";" l | Error e -> e))
    b;
  (* von Staudt and Clausen *)
  let is_prime p = p > 1 && not (List.exists (fun d -> p mod d = 0) (List.init (p - 2) (( + ) 2))) in
  for k = 1 to last / 2 do
    let n = 2 * k in
    let sum = ref b.(n) in
    for d = 1 to n do
      if n mod d = 0 && is_prime (d + 1) then sum := Q.add !sum (Q.of_ints 1 (d + 1))
    done;
    check (Printf.sprintf "von Staudt-Clausen for %d" n) (Z.equal (Q.den !sum) Z.one)
      (fun () -> Q.to_string !sum)
  done;
  List.iter
    (fun x ->
      check ("bernoulli(" ^ x ^ ") is an error") (Result.is_error (eval ("bernoulli(" ^ x ^ ")")))
        (fun () -> "it has a value"))
    [ "-1"; "1(/, 2)"; "'a'"; "[]" ]

(* examples/lib/derivative.axm against the derivatives of random functions,
   worked out here by the rules for the coefficients of a polynomial. *)
let derivatives () =
  Random.init 39;
  let p = Printf.sprintf in
  let rt, _ = recorder [] in
  let s = Interp.session (Interp.create rt) in
  let eval = Interp.eval_source s in
  let is src want =
    let r = eval src in
    check src (r = Ok [ want ]) (fun () -> match r with Ok l -> String.concat ";" l | Error e -> e)
  in
  check "derivative: import" (Result.is_ok (eval (taking "../examples/lib/derivative")))
    (fun () -> "it fails");
  let number q = p "(%s(/, %s))" (Z.to_string (Q.num q)) (Z.to_string (Q.den q)) in
  let at coefficients x = List.fold_right (fun c acc -> Q.add (Q.of_int c) (Q.mul acc x)) coefficients Q.zero in
  let slope coefficients = List.mapi (fun i c -> i * c) coefficients |> List.tl in
  (* c0 + x(c1 + x(c2 + ...)) *)
  let body coefficients =
    List.fold_right (fun c acc -> p "add(c(%d), mul(x, %s))" c acc) coefficients "zero"
  in
  let ring = "S, add, zero, mul, one" in
  let random_polynomial () = List.init (2 + Random.int 4) (fun _ -> Random.int 13 - 6) in
  for _ = 1 to 40 do
    let f = random_polynomial () and g = random_polynomial () in
    let x = Q.of_ints (Random.int 21 - 10) (1 + Random.int 5) in
    let poly = p "fn((%s), let(c => whole(%s), fn(x, %s)))" ring ring (body f) in
    is (p "%s(numbers)(%s)" poly (number x)) (Q.to_string (at f x));
    is (p "derivative(%s)(numbers)(%s)" poly (number x)) (Q.to_string (at (slope f) x));
    if List.length f > 2 then
      is (p "derivative(derivative(%s))(numbers)(%s)" poly (number x)) (Q.to_string (at (slope (slope f)) x));
    let quotient =
      p "fn((%s, inv), let(c => whole(%s), fn(x, mul(%s, inv(%s)))))" ring ring (body f) (body g)
    in
    let below = at g x in
    let src = p "rational_derivative(%s)(numbers_with_inverse)(%s)" quotient (number x) in
    if Q.equal below Q.zero then
      check (src ^ " is an error") (Result.is_error (eval src)) (fun () -> "it has a value")
    else
      is src
        (Q.to_string
           (Q.div
              (Q.sub (Q.mul (at (slope f) x) below) (Q.mul (at f x) (at (slope g) x)))
              (Q.mul below below)))
  done;
  for n = -20 to 20 do
    is (p "whole(dual(numbers))(%d)" n) (p "(%d, 0)" n);
    is
      (p "whole({0, 1, 2, 3, 4}, fn((x, y), mod(x(+, y), 5)), 0, fn((x, y), mod(x(*, y), 5)), 1)(%d)" n)
      (string_of_int (((n mod 5) + 5) mod 5))
  done

(* examples/lib/polynomial.axm and infinitesimal.axm. Random expressions in ε are
   also worked out here with a small number in the place of ε. It is so small that
   the sign of the result is the one for ε. *)
let infinitesimals () =
  Random.init 41;
  let p = Printf.sprintf in
  let rt, _ = recorder [] in
  let s = Interp.session (Interp.create rt) in
  let eval = Interp.eval_source s in
  let is src want =
    let r = eval src in
    check src (r = Ok [ want ]) (fun () -> match r with Ok l -> String.concat ";" l | Error e -> e)
  in
  let fails src why =
    check (src ^ " is an error")
      (match eval src with Error e -> contains e why | Ok _ -> false)
      (fun () -> match eval src with Ok l -> String.concat ";" l | Error e -> e)
  in
  let import name lib = check (name ^ ": import") (Result.is_ok (eval (taking ~name ("../examples/lib/" ^ lib)))) (fun () -> "it fails") in
  import "Infinitesimals" "infinitesimal";
  check "polynomial: import" (Result.is_ok (eval "import(\"../examples/lib/polynomial\" => P)")) (fun () -> "it fails");
  let number q = p "(%s / %s)" (Z.to_string (Q.num q)) (Z.to_string (Q.den q)) in

  (* Polynomials: a common factor is found, and division gives the rest. *)
  let list () = List.init (Random.int 5) (fun _ -> Random.int 9 - 4) in
  let text l = "P(\"trim\")([" ^ String.concat ", " (List.map string_of_int l) ^ "])" in
  for _ = 1 to 60 do
    let a = text (list ()) and b = text (list ()) and g = text (list () @ [ 1 ]) in
    let times x y = p "P(\"times\")(%s, %s)" x y in
    is (p "let((d, r) => P(\"divide\")(%s, %s), and((P(\"plus\")(%s, r)) = %s, len(r) < len(%s)))" a g (times "d" g) a g) "true";
    is
      (p "let(c => P(\"common\")(%s, %s), or(c = [], and(P(\"leading\")(c) = 1, snd(P(\"divide\")(c, %s)) = [], \
          snd(P(\"divide\")(%s, c)) = [], snd(P(\"divide\")(%s, c)) = [])))"
         (times a g) (times b g) g (times a g) (times b g))
      "true"
  done;
  fails "P(\"divide\")([1], [])" "division by zero";

  (* Random expressions *)
  let small = Q.inv (Q.of_bigint (Z.pow (Z.of_int 10) 200)) in
  let rec term d =
    if d = 0 then
      if Random.bool () then ("epsilon", small)
      else let q = Q.of_ints (Random.int 9 - 4) (1 + Random.int 3) in (p "embed(%s)" (number q), q)
    else
      let a, x = term (d - 1) and b, y = term (Random.int d) in
      match Random.int 4 with
      | 0 -> (p "(%s plus %s)" a b, Q.add x y)
      | 1 -> (p "(%s minus %s)" a b, Q.sub x y)
      | 3 when not (Q.equal y Q.zero) -> (p "(%s times reciprocal(%s))" a b, Q.div x y)
      | _ -> (p "(%s times %s)" a b, Q.mul x y)
  in
  let at v = p "let((p, q) => %s, P(\"value\")(p, %s) / P(\"value\")(q, %s))" v (number small) (number small) in
  let finite = ref 0 and infinite = ref 0 in
  for _ = 1 to 150 do
    let a, x = term (Random.int 4) and b, y = term (Random.int 4) and c, _ = term 2 in
    is (p "Hyper(%s)" a) "true";
    is (p "(%s) = %s" (at a) (number x)) "true";
    is (p "[%s less %s, %s = %s]" a b a b) (p "[%b, %b]" (Q.lt x y) (Q.equal x y));
    is (p "(%s times (%s plus %s)) = ((%s times %s) plus (%s times %s))" a b c a b a c) "true";
    is (p "((%s plus %s) plus %s) = (%s plus (%s plus %s))" a b c a b c) "true";
    is (p "((%s times %s) times %s) = (%s times (%s times %s))" a b c a b c) "true";
    (* The standard part is so near that nothing else can be meant. *)
    let bound = Q.of_bigint (Z.pow (Z.of_int 10) 50) in
    if Q.lt (Q.abs x) bound then begin
      incr finite;
      is (p "match(map(\"just\" => fn(s, abs(s - %s) < (1 / %s)), \"nothing\" => fn((), false)), standard(%s))"
            (number x) (Q.to_string bound) a) "true"
    end
    else begin incr infinite; is (p "standard(%s) = nothing" a) "true" end
  done;
  check "finite and infinite numbers" (!finite > 50 && !infinite > 10) (fun () -> p "%d and %d" !finite !infinite);
  fails "reciprocal(zero)" "division by zero";
  is "[Hyper(([1], [])), Hyper(([2], [2])), Hyper(([1, 0], [1])), Hyper(([0, 1], [0, 1])), Hyper(5), Hyper(epsilon)]"
    "[false, false, false, false, false, true]";

  (* Slopes of random polynomials *)
  let at coefficients x = List.fold_right (fun c acc -> Q.add (Q.of_int c) (Q.mul acc x)) coefficients Q.zero in
  for _ = 1 to 40 do
    let f = List.init (2 + Random.int 4) (fun _ -> Random.int 13 - 6) in
    let x = Q.of_ints (Random.int 21 - 10) (1 + Random.int 5) in
    let body = List.fold_right (fun c acc -> p "(embed(%d) plus (v times %s))" c acc) f "zero" in
    let slope = at (List.tl (List.mapi (fun i c -> i * c) f)) x and here = at f x in
    is (p "slope(fn(v, %s))(%s) = just(%s)" body (number x) (number slope)) "true";
    (* |f|, which has a corner where f is 0 with a slope that is not *)
    let want =
      if not (Q.equal here Q.zero) then p "just(%s)" (number (if Q.sign here < 0 then Q.neg slope else slope))
      else if Q.equal slope Q.zero then "just(0)" else "nothing"
    in
    is (p "slope(fn(v, size(%s)))(%s) = %s" body (number x) want) "true"
  done;
  is "slope(size)(0) = nothing" "true";
  is "slope(fn(v, v times size(v)))(0) = just(0)" "true";
  is "slope(fn(v, if(v less zero, zero, one)))(0) = nothing" "true"

(* examples/lib/series.axm against polynomials multiplied and divided here, and
   products over all n against the counts by divisors. *)
let series () =
  Random.init 46;
  let p = Printf.sprintf in
  let rt, _ = recorder [] in
  let s = Interp.session (Interp.create rt) in
  let eval = Interp.eval_source s in
  let is src want =
    let r = eval src in
    check src (r = Ok [ want ]) (fun () -> match r with Ok l -> String.concat ";" l | Error e -> e)
  in
  List.iter
    (fun lib ->
      check ("series: import " ^ lib) (Result.is_ok (eval (taking ~name:(String.capitalize_ascii lib) ("../examples/lib/" ^ lib)))) (fun () -> "it fails"))
    [ "series"; "prelude" ];
  let size = 12 in
  let at f n = if n < Array.length f then f.(n) else Q.zero in
  let sum n f = List.fold_left Q.add Q.zero (List.init n f) in
  let product f g = Array.init size (fun n -> sum (n + 1) (fun k -> Q.mul (at f k) (at g (n - k)))) in
  let reciprocal f =
    let g = Array.make size Q.zero in
    for n = 0 to size - 1 do
      let rest = sum n (fun k -> Q.mul (at f (n - k)) g.(k)) in
      g.(n) <- Q.div (Q.sub (if n = 0 then Q.one else Q.zero) rest) (at f 0)
    done;
    g
  in
  let text f = p "[%s]" (String.concat ", " (Array.to_list (Array.map Q.to_string f))) in
  let source f =
    p "[%s]" (String.concat ", " (Array.to_list (Array.map (fun q -> p "%s / %s" (Z.to_string (Q.num q)) (Z.to_string (Q.den q))) f)))
  in
  let random () = Array.init (Random.int 6) (fun _ -> Q.of_ints (Random.int 13 - 6) (1 + Random.int 3)) in
  for _ = 1 to 60 do
    let f = random () and g = random () in
    is (p "terms(%d, %s times %s)" size (source f) (source g)) (text (product f g));
    is (p "terms(%d, %s minus %s)" size (source f) (source g))
      (text (Array.init size (fun n -> Q.sub (at f n) (at g n))));
    if not (Q.equal (at f 0) Q.zero) then begin
      let r = reciprocal f in
      is (p "terms(%d, reciprocal(%s))" size (source f)) (text r);
      is (p "terms(%d, to_power(%s, -3))" size (source f)) (text (product r (product r r)));
      (* infinite times infinite *)
      is (p "terms(%d, reciprocal(%s) times reciprocal(%s))" size (source f) (source f)) (text (product r r))
    end
  done;
  (* The product of 1/(1 - x^n)^d for all n: n p(n) is d times the sum of
     sigma(k) p(n - k), where sigma adds the divisors. *)
  let counts d last =
    let a = Array.make (last + 1) Z.one in
    let sigma k = List.fold_left (fun t i -> if k mod i = 0 then t + i else t) 0 (List.init k succ) in
    for n = 1 to last do
      let t = ref Z.zero in
      for k = 1 to n do t := Z.add !t (Z.mul (Z.of_int (sigma k)) a.(n - k)) done;
      a.(n) <- Z.divexact (Z.mul (Z.of_int d) !t) (Z.of_int n)
    done;
    p "[%s]" (String.concat ", " (Array.to_list (Array.map Z.to_string a)))
  in
  check "series: product" (Result.is_ok (eval "every => product_all(lmap(fn(n, [1] minus monomial(1, n)), iterate(succ, 1)))"))
    (fun () -> "it fails");
  List.iter (fun d -> is (p "terms(31, to_power(every, %d))" (-d)) (counts d 30)) [ 1; 8; 24 ];
  is "coefficient(reciprocal((([1] minus [0, 1]) times ([1] minus monomial(1, 5))) times ([1] minus monomial(1, 10))), 50)" "36";
  is "coefficient(reciprocal([1, -1, -1]), 100)" "573147844013817084101"

(* Random programs: whatever happens must be a value or an axm error, never
   an OCaml exception. Recursion is left out so that every program ends. *)
let random () =
  Random.init 1;
  let atoms =
    [| "1"; "0"; "-2"; "2"; "true"; "false"; "\"ab\""; "[]"; "[1,2]"; "()";
       "(1,2)"; "+"; "*"; "-"; "/"; "."; ".."; "<"; ">"; "≠"; "="; "∅"; "{1}";
       "x"; "ok"; "err"; "just"; "nothing"; "tag"; "defer"; "force"; "id"; "cat";
       "union"; "inter"; "and"; "effect"; "fn"; "async"; "log"; "read"; "write"; "neg";
       "not"; "divmod"; "fst"; "swap"; "get"; "domain"; "sub"; "head"; "tail";
       "len"; "take"; "split"; "lmap"; "filter"; "duplicate"; "match"; "fold"; "sum"; "Number"; "Tagged"; "List"; "map"; "set"; "if" |]
  in
  let rec gen d =
    if d = 0 || Random.int 4 = 0 then atoms.(Random.int (Array.length atoms))
    else
      let args = List.init (Random.int 4) (fun _ -> gen (d - 1)) in
      gen (d - 1) ^ "(" ^ String.concat "," args ^ ")"
  in
  let fine = ref 0 in
  for _ = 1 to 30_000 do
    let src = "x => 1\n" ^ gen 3 in
    match run src with
    | Ok _, _ -> incr fine
    | Error _, _ -> ()
    | exception e -> check src false (fun () -> Printexc.to_string e)
  done;
  check "random programs reach evaluation" (!fine > 1000) (fun () -> string_of_int !fine)

(* Equal types can replace each other: every builtin function gives the same
   result for both, or fails for both. *)
let substitution () =
  ignore (Interp.create (fst (recorder [])));
  let names table = List.of_seq (Hashtbl.to_seq_keys table) in
  let functions = List.sort_uniq compare (names Eval.builtins @ names Eval.symbols) in
  let others =
    [ "1"; "[]"; "[1, 2]"; "(1, 2)"; "{1, 2}"; {|map((2, "x"))|}; "map((2, true), (_, false))";
      "map((\"a\", true))"; "Number"; "neg"; "fn(x, x(2))" ]
  in
  let result m src =
    let r = Interp.eval_source (Interp.session (Interp.create (fst (recorder [])))) ("A => " ^ m ^ "\n" ^ src) in
    match r with
    | Error _ -> "error"
    | Ok l ->
      let s = String.concat ";" l in
      (* Printing a function shows how it was written. *)
      if List.exists (contains s) [ "map("; "fn("; "function"; "List("; "Number"; "String"; "Char" ] then "a function"
      else s
  in
  List.iter
    (fun (a, b) ->
      check (Printf.sprintf "=(%s, %s)" a b)
        (result "1" (Printf.sprintf "=(%s, %s)" a b) = "true") (fun () -> "not equal");
      let same src =
        let x = result a src and y = result b src in
        if x <> y then
          check (Printf.sprintf "%s for %s and %s" src a b) false (fun () -> x ^ " and " ^ y)
      in
      List.iter
        (fun f ->
          same (Printf.sprintf "%s(A)" f);
          List.iter
            (fun o ->
              List.iter
                (fun call -> same call; same (call ^ "(2)"))
                [ Printf.sprintf "%s(A, %s)" f o; Printf.sprintf "%s(%s, A)" f o ])
            others)
        functions)
    [ ("String", "List(Char)"); ("List({1, 2})", "List(map((1, true), (2, true), (_, false)))");
      ("union(Number, String)", "union(String, Number)"); ("List(defer(Number))", "List(Number)") ]

(* `=` is reflexive, symmetric and transitive, and always gives a Boolean. *)
let equality () =
  let values =
    [ "0"; "1"; "2(/, 2)"; "true"; "'a'"; "\"a\""; "['a']"; "[]"; "()"; "(1, 2)"; "{1}"; "map((1, true))";
      "map((1, true), (_, false))"; "Number"; "String"; "List(Char)"; "ok(1)"; "defer(1)"; "nothing" ]
  in
  let same a b =
    match run (Printf.sprintf "=(%s, %s)" a b) with
    | Ok "true", _ -> Some true
    | Ok "false", _ -> Some false
    | r, _ -> check (Printf.sprintf "=(%s, %s)" a b) (Result.is_error r) (fun () -> show r); None
  in
  let table = List.map (fun a -> (a, List.map (fun b -> (b, same a b)) values)) values in
  let at a b = List.assoc b (List.assoc a table) in
  let law name ok = check name ok (fun () -> "the law fails") in
  List.iter
    (fun a ->
      law ("=(x, x) for " ^ a) (at a a = Some true);
      (* A tuple is read as the list of arguments: =((1, 2)) is =(1, 2). *)
      if a <> "(1, 2)" then prints (Printf.sprintf "=(%s)" a) "true";
      List.iter
        (fun b ->
          law (Printf.sprintf "= is symmetric for %s and %s" a b) (at a b = at b a);
          if at a b = Some true then
            List.iter
              (fun c -> law (Printf.sprintf "= is transitive for %s, %s and %s" a b c) (at a c = at b c))
              values)
        values)
    values;
  (* `_` is a pattern, not a value. *)
  List.iter
    (fun src -> fails src "`_` is not a value")
    [ "_"; "=(_, 10)"; "=(_, _)"; "x => _"; "[1, _]"; "(1, _)"; "{_}"; "neg(_)"; "_(1)"; "defer(_)"; "fn(x, _)";
      "map((1, _))"; "map((_, _))"; "map((1, 2))(_)"; "get(map((1, 2)), _)"; "if(true, 1, _)" ]

(* Parameters written defer(x) *)
let waiting () =
  let own = {|If => fn((c, defer(a), defer(b)), get(map(true => a, false => b), c))
And => fn((a, defer(b)), If(a, b, false))
Or => fn((a, defer(b)), If(a, true, b))
|} in
  let prints src = prints (own ^ src) and fails src = fails (own ^ src) in
  prints "[If(true, 1, 1 / 0), And(false, 1 / 0), false And (1 / 0), Or((true, 1 / 0))]" "[1, false, false, true]";
  fails "If(false, 1, 1 / 0)" "division by zero";
  prints "If" "fn((c, defer(a), defer(b)), ...)";
  prints "fn(defer(x), 1)" "fn(defer(x), ...)";
  prints "false(And, 1 / 0)" "false";
  prints "defer(And)(false, 1 / 0)" "false";
  prints "fn((defer(f), x), f(x, 1 / 0))(And, false)" "false";
  (* The value is computed once, and the place of an error is the argument. *)
  prints "twice => fn(defer(a), a + a)\ng => fn(n, If(n = 0, 1, twice(g(n - 1))))\ng(200) = (g(100) * g(100))" "true";
  fails "f => fn((c, defer(a)), a)\nf(1,\n  2 / 0)" "15:3: division by zero";
  (* Loops through such arguments need no space, and other calls may be deep. *)
  prints "f => fn(n, If(n = 0, 0, f(n - 1)))\nf(1500000)" "0";
  prints "f => fn(n, Or(n = 0, f(n - 1)))\nf(1500000)" "true";
  prints "f => fn(n, If(n = 0, 0, 1 + f(n - 1)))\nf(300000)" "300000";
  prints "f => fn((n, defer(rest)), If(n = 0, rest, f(n - 1, rest)))\nf(200000, 5)" "5";
  prints "f => fn((a, defer(b)), b)\nlet(x => f(1, defer(1 / 0)), 5)" "5"

let () =
  values (); equality (); waiting (); errors (); grammar (); infix (); effects (); effect_laws (); loop_memory (); long_loops (); deep_recursion (); laws (); modules ();
  random_lets ();
  sessions (); examples (); bernoulli (); derivatives (); infinitesimals (); series (); substitution (); random ();
  finish "interp"

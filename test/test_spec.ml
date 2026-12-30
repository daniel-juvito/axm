(* The examples of SPEC.md.

   [holds] and [rejects] take text copied from the spec; a check makes sure
   the text really occurs there, ignoring spacing and comments. An example
   `lhs = rhs` runs as a claim: the program is rejected unless both sides
   unify. [derived] covers facts the spec states in other words. *)
open Support

let squeeze s =
  let line l =
    let rec cut i =
      if i + 1 >= String.length l then l
      else if l.[i] = '-' && l.[i + 1] = '-' then String.sub l 0 i
      else cut (i + 1)
    in
    cut 0
  in
  let s = String.concat "" (List.map line (String.split_on_char '\n' s)) in
  String.concat "" (String.split_on_char ' ' s)

let spec = squeeze (Result.get_ok (Axm.Interp.read_file "../SPEC.md"))

let quoted src =
  check ("quoted from SPEC.md: " ^ src) (contains spec (squeeze src)) (fun () ->
      "this text is not in the spec")

(* In the spec, a = b on a line of its own says that both are equal. A program
   says that with claim(=(a, b)). *)
let as_claims src =
  let line s =
    match equation s with Some (a, b) -> Printf.sprintf "claim(=(%s, %s))" a b | None -> s
  in
  String.concat "\n\n" (List.map line (statements src))

let run src = run (as_claims src)
let fails ?(defs = "") src want = fails ~defs:(as_claims defs) (as_claims src) want

let accept defs src =
  let r, _ = run (defs ^ "\n\n" ^ src) in
  check src (Result.is_ok r) (fun () -> show r)

let holds ?(defs = "") src = quoted src; accept defs src
let rejects ?(defs = "") src why = quoted src; fails ~defs src why
let derived ?(defs = "") src = accept defs src

(* Definitions, themselves quoted from the spec. *)
let math = {|Math  =>  let(
           double  =>  fn(x, x(*, 2)),
           square  =>  fn(x, x(*, x)),
           inc     =>  fn(x, x(+, 1)),
           export(double, square, inc)
         )|}
let max = "max  =>  fn((x,y), get(map((true, x), (false, y)), x(>, y)))"
let naturals = "naturals  =>  cat([0], defer(lmap(inc, naturals)))"
let fact = {|fact  =>  fn(n, get(map(
           (0,  1),
           (_,  n(*, fact(n(-, 1))))
         ), n))|}
let fact_fix = {|fact  =>  fix(fn(self, fn(n, get(map(
           (0,  1),
           (_,  n(*, self(n(-, 1))))
         ), n))))|}
let lmap = {|lmap  =>  fn((f,xs), get(map(
           ([],  []),
           (_,   cat([f(head(xs))], defer(lmap(f, tail(xs)))))
         ), xs))|}
let filter = {|filter  =>  fn((f,xs), get(map(
             ([],   []),
             (_,    get(map(
                     (true,   cat([head(xs)], defer(filter(f, tail(xs))))),
                     (false,  filter(f, tail(xs)))
                   ), f(head(xs))))
           ), xs))|}

(* The spec names these functions without a module prefix in places. *)
let names = math ^ "\ndouble => Math(\"double\")\nsquare => Math(\"square\")\ninc => Math(\"inc\")"

let split_on sep s =
  let n = String.length sep in
  let rec go from i acc =
    if i + n > String.length s then List.rev (String.sub s from (String.length s - from) :: acc)
    else if String.sub s i n = sep then go (i + n) (i + n) (String.sub s from (i - from) :: acc)
    else go from (i + 1) acc
  in
  go 0 0 []

(* The code block of the spec that starts with this line, and the path in it. *)
let block first =
  let text = Result.get_ok (Axm.Interp.read_file "../SPEC.md") in
  let blocks = List.filteri (fun i _ -> i mod 2 = 1) (split_on "```" text) in
  match List.find_opt (fun b -> String.starts_with ~prefix:("\n" ^ first) b) blocks with
  | Some b -> b
  | None -> check ("a block in SPEC.md: " ^ first) false (fun () -> "it is not there"); ""

(* The files of section 14, as they are written there. *)
let files () =
  let dir = Filename.temp_file "axm" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o755;
  Sys.mkdir (Filename.concat dir "lib") 0o755;
  let write name src =
    Out_channel.with_open_bin (Filename.concat dir name) (fun oc -> output_string oc src)
  in
  List.iter (fun name -> write name (block ("-- " ^ name))) [ "lib/numbers.axm"; "lib/power.axm" ];
  let go ?(args = []) src want log =
    write "main.axm" src;
    let path = Filename.concat dir "main.axm" in
    let rt, trace = recorder [] in
    let out = ref [] in
    let r = Axm.Interp.run_file ~args (Axm.Interp.create rt) ~print:(fun s -> out := s :: !out) path in
    let got = match r with Ok () -> String.concat ";" !out | Error e -> e in
    check ("a file: " ^ src) (contains got want && trace () = log && (r = Ok ()) = (Axm.Check.file ~args path = Axm.Check.Passed))
      (fun () -> got ^ " / " ^ trace ())
  in
  let import = {|import("lib/power" => P, P(Number, *, 1)("four")(3))|} in
  quoted import;
  go import "81" "";
  go (block "import(\"lib/power\" => K") "81" "";
  write "one.axm" "1";
  let import = {|import("one" => one, one)|} in
  quoted import;
  go import "1" "";
  write "lib/math.axm" ("let(" ^ math ^ ", Math)");
  go (block "import(\n  \"lib/numbers\"") "6" "";
  write "a.axm" "let(max => fn((x, y), x), export(max))";
  write "b.axm" "let(max => fn((x, y), y), export(max))";
  go (block "import(\n  \"a\"") "1" "";
  Sys.mkdir (Filename.concat dir "plugins") 0o755;
  write "plugins/hello.axm" "let(title => \"hi\", export(title))";
  go (match String.split_on_char '\n' (String.trim (block "load  =>")) with
      | load :: rest -> Printf.sprintf "let(%s, %s)" load (String.concat "\n" rest)
      | [] -> "")
    "" "log hi";
  go {|import("lib/numbers" => N(max), max(1, 9, 3))|} "9" "";
  go {|import("lib/numbers" => N(twice), 1)|} "the Theory does not export \"twice\"" "";
  go {|import("lib/power" => P, P)|} "not of a list of texts" "";
  let hello = block "-- axm hello.axm Ani" in
  go ~args:[ "Ani" ] hello "" "log hello, Ani";
  go hello "err: give a name" ""

let () =
  files ();
  List.iter quoted [ math; max; naturals; fact; fact_fix; lmap; filter ];

  (* The five asked for by name. *)
  derived "1(+, 2, 3) = 6";
  holds "1(+, 2)(*, 3) = 9";
  derived "+() = 0";
  derived ~defs:names "..(square, double, inc)(3) = 19";
  derived ~defs:fact "fact(3) = 6";

  (* 1. Calling convention *)
  holds "1(+, 2) = 3";
  holds "1(+, 2, 3) = 6";
  holds "1(+) = 1";
  holds "10(-, 3, 2)   = 5";
  holds "1(<, 2, 3)    = true";
  holds "1(neg)        = -1";
  holds "3(neg)(abs)   = 3";
  holds "1(+, 2)(+, 3) = 6";
  holds {|"a"(cat, "b") = "ab"|};

  (* An argument list is a tuple *)
  holds "+(1, 2)              =  +((1, 2))";
  holds "fst(divmod(7, 2))    =  3";
  holds "fn(p, p)(1, 2)       =  (1, 2)";
  holds "(1,2)(=, (1,2))      =  true";
  holds "(1,2)(=, 1, 2)       =  false";
  derived "fn(p, p)() = ()";
  derived "fn((), 5)(()) = 5";
  derived "+(()) = +()";
  derived "=((1, 1)) = =(1, 1)";
  derived "fn((a, b), +(a, b))((1, 2)) = 3";
  derived "map(((0,0), 5), ((0,1), 6))((0, 1)) = map(((0,0), 5), ((0,1), 6))(0, 1)";
  derived "1(+, 2, 3) = 1(+, 2, 3)";
  derived "fn((a, b), +(a, b))(defer((1, 2))) = 3";
  derived "+(defer((1, 2))) = 3";

  (* 2. Evaluation strategy *)
  holds "x  =>  y(+, 1)\ny  =>  2";
  derived "x => y(+, 1)\ny => 2\nx(+) = 3";
  fails "a => b\nb => a" "circular dependency without a base case: a -> b -> a";
  holds ~defs:(names ^ "\n" ^ naturals) "take(5, naturals)  =  [0,1,2,3,4]";
  (* The same with lmap written in axm, exactly as in section 12. *)
  holds ~defs:(names ^ "\n" ^ lmap ^ "\n" ^ naturals) "take(5, naturals)  =  [0,1,2,3,4]";
  let m = {|m  =>  map((1, "one"), (2, 1(/, 0)))|} in
  holds m;
  holds ~defs:m {|get(m, 1)  =  "one"|};
  rejects ~defs:m "get(m, 2)" "division by zero";

  holds "and(false, 1(/, 0))    =  false";
  holds "or(true, 1(/, 0))      =  true";
  holds "false(and, 1(/, 0))    =  false";

  (* 3. Operators *)
  derived "*() = 1";
  derived ".() = id";
  derived "..() = id";
  derived "and() = true";
  derived "or() = false";
  derived "cat() = []";
  derived "union() = ∅";
  derived "+(7) = 7";
  holds ~defs:max "1(max, 3)(max, 2)  =  3";

  holds "=(=(1, 2), false)    =  true";
  holds "=(1, =(2, false))    =  false";
  fails "{(=)}" "relation = cannot be a map key";
  holds {|union(map((1, "a")), map((1, "b")))(1)  =  "a"|};
  holds "-(10, 3)       =  7";
  holds "10(-, 3)       =  7";
  holds "10(-, 3, 2)    =  5";
  holds "-(8, 3, 2)     =  3";
  holds "/(12, 3, 2)    =  2";
  rejects "-(3)" "`-` takes 2 argument(s), got 1";
  holds "≠(1, 2, 3)     =  true";
  holds "≠(1, 2, 1)     =  false";
  prints "=(false, false, false)" "true";

  (* 4. Composition *)
  holds ~defs:names "..(square, double, inc)(3)  =  19";
  derived ~defs:names ".(square, inc)(3) = 16";
  holds ".(neg, abs)(-3)                =  -3";
  holds ".(cat, split(2))([1,2,3])      =  [1,2,3]";
  holds ".(+, neg)(3)                   =  -3";
  rejects ".(swap, neg)(3)" "`swap` takes 2 argument(s), got 1";

  (* 5. Bindings *)
  holds "x  =>  1\ny  =>  x(+, 1)";
  derived "x => 1\ny => x(+, 1)\nz => y(*, x)\n\n(x, y, z) = (1, 2, 2)";
  (* 3. Infix *)
  holds "1 + 2 + 3            =  6";
  holds "[1] cat [2] cat [3]  =  [1, 2, 3]";
  holds "\"ab\" ++ \"c\"        =  \"abc\"";
  holds "[1] ++ [2] ++ [3]  =  [1, 2, 3]";
  holds "++()               =  []";
  holds "=(++, cat)         =  true";
  holds "(neg . abs)(3)       =  -3";
  holds "(neg .. abs)(3)      =  3";
  holds "{1} union {2}        =  {1, 2}";
  holds "1 + (2 * 3)    =  7";
  holds "(1 + 2) * 3    =  9";
  rejects "1 + 2 * 3" "`*` after `+` needs brackets";
  holds ~defs:max "claim(Semigroup(Number, max), 3 max 5 max 4)  =  5";
  holds "8 - 3                =  5";
  holds "7 mod 5              =  2";
  holds "(Number × String)((1, \"a\"))  =  true";
  holds "1 < 2 < 3            =  true";
  holds "1 < 5 < 3            =  false";
  prints "2 = 2 = 2" "true";
  holds "<(1, 2, 3)           =  true";
  holds "{1} < {1, 2} < Number  =  true";
  holds "8 - 3 - 2            =  3";
  holds "12 / 3 / 2           =  2";
  holds "Number → Number → Number  =  Number → (Number → Number)";
  holds "(Number -> Number)(neg)   =  true";
  holds "(Number × Number × Number)((1, 2, 3))   =  true";
  holds "((Number × Number) × Number)((1, 2, 3)) =  false";
  holds "1 ≠ 2 ≠ 3            =  true";
  holds "1 ≠ 2 ≠ 1            =  false";
  holds "1 /= 2               =  true";
  holds "not(1 = 1 = 2)       =  true";
  rejects "7 mod 5 mod 2" "`mod` is not known to be associative or transitive";
  holds "let(minus => foldl(fn((x, y), x - y)), 10 minus 3 minus 2)  =  5";
  holds "let(minus => foldr(fn((x, y), x - y)), 10 minus 3 minus 2)  =  9";
  let avg = "avg  =>  fn((x, y), (x + y) / 2)" in
  quoted avg;
  rejects ~defs:avg "1 avg 2 avg 3" "`avg` is not known to be associative or transitive";
  let le = "le  =>  fn((x, y), not(x > y))" in
  quoted le;
  holds ~defs:le "claim(Transitive(Number, le), 1 le 2 le 2)    =  true";
  holds ~defs:le "claim(Transitive(Number, le), le(1, 2, 2))    =  true";
  holds ~defs:le "claim(Transitive(Number, le), 1 le 3 le 2)    =  false";
  let cong = "cong  =>  fn((x, y), mod(x - y, 12) = 0)" in
  quoted cong;
  holds ~defs:cong "Equivalence(Integer, cong)    =  true";
  (* Actions of a monoid, from the right and from the left *)
  List.iter holds
    [ "RightAction(Number, (Number, +, 0), -)                      =  true";
      "RightAction(Number, (inter(Number, fn(x, x ≠ 0)), *, 1), /) =  true";
      "RightAction(Number, (Number, *, 1), -)                      =  false";
      "LeftAction(List(Number), (List(Number), cat, []), cat)      =  true" ];
  holds ~defs:cong "claim(Equivalence(Integer, cong), 1 cong 13 cong 25)    =  true";
  holds "Equivalence(Number, <)    =  false";
  holds "Equivalence(Number, fn((x, y), not(x > y)))        =  false";
  holds "Equivalence(Number, fn((x, y), abs(x - y) < 1))    =  false";
  let kernel = "kernel  =>  fn(f, fn((x, y), f(x) = f(y)))" in
  quoted kernel;
  holds ~defs:kernel "Equivalence(List(Number), kernel(len))    =  true";
  holds ~defs:kernel "kernel(len)([1, 2], [5, 6])    =  true";
  (* Quotients *)
  let defs =
    [ "congruent  =>  fn(n, fn((x, y), mod(x - y, n) = 0))"; "Z12  =>  Integer / congruent(12)";
      "hour  =>  class(Z12)"; "plus  =>  lift(×(Z12, Z12), fn((a, b), hour(a + b)))" ]
  in
  List.iter quoted defs;
  let defs = String.concat "\n" defs in
  holds ~defs "(hour(17) = hour(5))    =  true";
  holds ~defs "(hour(17) = hour(6))    =  false";
  holds ~defs "Z12(hour(5))           =  true";
  holds ~defs "Z12(5)                =  false";
  holds ~defs "hour(5)(17)     =  true";
  holds ~defs "hour(5)(6)      =  false";
  holds ~defs "hour(5)(\"a\")    =  false";
  holds ~defs "map(hour(5) => \"five\", hour(3) => \"three\")(hour(17))    =  \"five\"";
  holds ~defs "((hour(9) plus hour(5)) = hour(2))    =  true";
  holds ~defs "lift(Z12, fn(x, mod(x, 4)))(hour(23))    =  3";
  quoted "lift(Z12, fn(x, mod(x, 5)))";
  fails ~defs "lift(Z12, fn(x, mod(x, 5)))" "stand for the same argument";
  fails ~defs "show(hour(5))" "`show` expects";
  derived ~defs "(hour(5) = fn(x, and(Integer(x), mod(x - 5, 12) = 0))) = false";
  let times = "times  =>  lift(×(Z12, Z12), fn((a, b), hour(a * b)))" in
  quoted times;
  let defs = defs ^ "\n" ^ times in
  holds ~defs "Ring(Z12, plus, hour(0), times, hour(1))    =  true";
  holds ~defs "Field(Z12, plus, hour(0), times, hour(1))    =  false";
  holds ~defs "proof(h => Z12, (h plus h) = (hour(2) times h))";
  rejects ~defs "proof(h => Z12, (h plus h) = h)" "the law does not hold for class(";
  holds ~defs "(inverse(Z12, plus, hour(0))(hour(3)) = hour(9))    =  true";
  holds ~defs "Group({hour(0), hour(6)}, plus, hour(0))    =  true";
  holds ~defs "has({hour(0), hour(6)}, hour(18))    =  true";
  List.iter holds
    [ "size({1, 2, 3})    =  3"; "size(×({1, 2, 3}, {true, false}))    =  6";
      "size(functions({1, 2, 3}, {0, 1}))    =  8";
      "size({0, 1, 2, 3, 4, 5} / fn((x, y), mod(x - y, 3) = 0))    =  3";
      "size(Integer / fn((x, y), mod(x - y, 12) = 0))    =  12" ];
  fails "size(Integer)" "it is not seen to be finite";
  let ratio =
    [ "Pairs  =>  ×(Integer, fn(n, and(Integer(n), n > 0)))";
      "Ratio  =>  Pairs / fn((p, q), (fst(p) * snd(q)) = (snd(p) * fst(q)))"; "ratio  =>  class(Ratio)" ]
  in
  List.iter quoted ratio;
  holds ~defs:(String.concat "\n" ratio) "(ratio(2, 4) = ratio(1, 2))    =  true";
  holds ~defs:(String.concat "\n" ratio) "lift(Ratio, fn((a, b), a / b))(ratio(2, 4))    =  1/2";
  derived "=(=(false, true), false) = true";
  rejects "x  =>  1\nx  =>  2" "unification of 1 and 2 fails";
  holds "=(neg, neg)    =  true";
  rejects "=(neg, abs)" "cannot decide whether two functions are equal";
  prints "=()" "true";
  prints "=(5)" "true";
  prints "=(false)" "true";
  rejects "=(_, 10)" "`_` is not a value";
  holds "fn((_, y), y)";
  derived "fn((_, y), y)(1, 2) = 2";
  (* `show` *)
  holds "show(27)                      =  \"27\"";
  holds "show(-1(/, 3))                =  \"-1/3\"";
  holds "show([1, 2, 3])               =  \"[1, 2, 3]\"";
  holds "cat(\"n = \", show(27))         =  \"n = 27\"";
  holds "\"n = \" ++ show(27) ++ \"!\"     =  \"n = 27!\"";
  holds {|show("Hi")                    =  "\"Hi\""|};
  holds {|show(["ab", "c"])             =  "[\"ab\", \"c\"]"|};
  derived "show(\"\") = \"[]\"";
  (* `let` *)
  holds "let((x, 5), x(*, x))                      =  25";
  holds "let(((q, r), divmod(27, 10)), q(+, r))    =  9";
  holds "let((x, 2), (y, x(+, 1)), x(*, y))          =  6";
  derived "let((x, 2), (y, x(+, 1)), x(*, y)) = let((x, 2), let((y, x(+, 1)), x(*, y)))";
  derived "let((x, 5), x(*, x)) = fn(x, x(*, x))(5)";
  holds "let((x, defer(1(/, 0))), 5)";
  derived "let((x, defer(1(/, 0))), 5) = 5";
  rejects "let((x, 1(/, 0)), 5)" "division by zero";
  holds "let((y, x(+, 1)), (x, 2), y)                =  3";
  accept "" "first  =>  fn(xs, let((none, =(xs, [])), if(none, 0, head(xs))))\nfirst([7, 8]) = 7\nfirst([]) = 0";
  holds ~defs:"max => fn((x, y), if(x(>, y), x, y))\n" "fold3  =>  fn((T, op), claim(Semigroup(T, op), op(1, 3, 2)))";
  accept "max => fn((x, y), if(x(>, y), x, y))\nfold3  =>  fn((T, op), claim(Semigroup(T, op), op(1, 3, 2)))\n" "fold3(Number, max) = 3";
  holds "=(1 => \"one\", (1, \"one\"))  =  true";
  holds "let(x => 2, y => x(+, 1), x(*, y))  =  6";
  holds "map(1 => \"one\", _ => \"other\")(5)  =  \"other\"";
  rejects "1 => 2 => 3" "a => b => c could mean two things";
  rejects "let((x, x(+, 1)), x)" "circular dependency without a base case";
  rejects "let((x, 1), (x, 2), x)" "unification of 1 and 2 fails";
  holds {|let(
  (even,  fn(n, if(=(n, 0), true, odd(n(-, 1))))),
  (odd,   fn(n, if(=(n, 0), false, even(n(-, 1))))),
  even(10)
)|};
  holds {|let(
  (max, fn((x,y), if(x(>, y), x, y))),
  claim(
    Semigroup(Number, max),
    =(max(1, 3), 3),
    max(1, 3, 2)
  )
)|};

  (* 6. Built-in functions *)
  holds "duplicate(2, 3)  =  (3, 3)";
  derived "duplicate(2)(3) = (3, 3)";
  holds "split([1,2,3,4], 2)  =  ([1,2], [3,4])";
  derived "divmod(7, 2) = (div(7, 2), mod(7, 2))";
  derived "div(7, 2) = fst(divmod(7, 2))";
  derived "mod(7, 2) = snd(divmod(7, 2))";
  holds "divmod(7, 2)     =  (3, 1)";
  holds "divmod(-7, 2)    =  (-4, 1)";
  holds "divmod(7, -2)    =  (-3, 1)";
  holds "divmod(-7, -2)   =  (4, 1)";
  (* The defining property, fractions included. *)
  List.iter
    (fun x ->
      List.iter
        (fun y ->
          let p = Printf.sprintf in
          let defs = p "x => %s\ny => %s\nq => div(x, y)\nm => mod(x, y)" x y in
          derived ~defs "+(*(y, q), m) = x";
          derived ~defs "or(>(m, 0), =(m, 0)) = true";
          derived ~defs "m(<, abs(y)) = true";
          derived ~defs "mod(q, 1) = 0")
        [ "2"; "-2"; "3"; "-0.5"; "0.7" ])
    [ "0"; "7"; "-7"; "6"; "-6"; "2.5"; "-2.5" ];
  derived "swap(1, 2) = (2, 1)";
  holds "get(map((1,2)), 1)   =  2";
  rejects "get(map((1,2)), 3)" "key 3 is not in the domain";

  (* 7. Everything is a map *)
  holds "{1, 2, 3}  =  map((1,true), (2,true), (3,true))";
  holds "code('a')  =  97";
  holds {|"abc"      =  ['a', 'b', 'c']|};
  holds {|""         =  []|};
  derived "map() = ∅";
  rejects {|map((1, "a"), (1, "b"))|} "key 1 is bound twice";
  holds "1(/, 3)(*, 3)    =  1";
  holds "0.1(+, 0.2)      =  0.3";
  derived "fn((x,y), +(x, y))(1, 2) = 3";
  derived "fn((), 5)() = 5";

  (* 8. Types, as plain predicates *)
  let even = "Even      =>  fn(x, and(Number(x), =(mod(x,2), 0)))" in
  let positive = "Positive  =>  fn(x, and(Number(x), >(x, 0)))" in
  let any = "Any       =>  fn(_, true)" in
  List.iter quoted [ even; positive; any ];
  holds ~defs:even {|Even("a")      =  false|};
  holds ~defs:even "Even(3)        =  false";
  holds ~defs:positive "Positive(neg)  =  false";
  holds ~defs:even "get(Even, 3)      =  false";
  derived ~defs:positive "get(Positive, 3) = true";
  derived {|cat() = ""|};
  holds {|head("abc")  =  'a'|};
  holds {|tail("abc")  =  "bc"|};
  holds {|len("abc")   =  3|};

  (* x : T means T(x) = true, for Maybe and the others as well *)
  let unit = {|Unit    =>  fn(x, not(≠(x, ())))|} in
  let maybe = {|Maybe   =>  fn(a, fn(m, and(Tagged(m), match(map(
             ("nothing",  Unit),
             ("just",     a),
             (_,        fn(_, false))
           ), m))))|} in
  let either = {|Either  =>  fn((e, a), fn(m, and(Tagged(m), match(map(
             ("left",     e),
             ("right",    a),
             (_,        fn(_, false))
           ), m))))|} in
  let effect = {|Effect  =>  fn(a, fn(m, and(Tagged(m), match(map(
             ("err",      String),
             ("ok",       a),
             ("deferred", fn(_, true)),
             (_,        fn(_, false))
           ), m))))|} in
  List.iter quoted [ unit; maybe; either; effect ];
  let maybe_type = unit ^ "\n\n" ^ maybe in
  let defs =
    String.concat "\n\n" [ even; positive; unit; maybe; either; any;
        "String => List(Char)";
        "Range => fn((a, b), fn(x, and(Number(x), <(a, x), <(x, b))))";
        "OneOrTwo  =>  map((1, true), (2, true), (_, false))";
        "Vec => fn(n, fn(xs, and(List(Any)(xs), =(len(xs), n))))"; effect ]
  in
  holds ~defs "Maybe(Even)(just(2))    =  true";
  holds ~defs "Maybe(Even)(just(3))    =  false";
  holds ~defs "Maybe(Even)(nothing)    =  true";
  holds ~defs "Maybe(Even)(ok(2))      =  false";
  derived ~defs "get(Maybe(Even), just(2)) = true";
  derived ~defs "Maybe(Maybe(Even))(just(just(3))) = false";
  derived ~defs "Either(Even, Positive)(left(-2)) = true";
  derived ~defs "Either(Even, Positive)(right(-2)) = false";
  derived ~defs "Either(Even, Positive)(just(2)) = false";
  derived ~defs {|Effect(Even)(err("no")) = true|};
  holds ~defs "Maybe(Even)(5)          =  false";
  holds ~defs "Effect(Even)(ok(3))     =  false";
  holds ~defs "Effect(Even)(defer(ok(2)))  =  true";
  derived ~defs "Effect(Even)(defer(ok(3))) = true";
  derived ~defs {|Effect(Even)(read("in")) = true|};
  derived ~defs {|Effect(Even)(effect(log("x"), ok(2))) = true|};
  derived ~defs "Effect(Even)(err(5)) = false";
  (* Char *)
  List.iter holds
    [ "code('H')      =  72"; "char(72)       =  'H'"; "'H'(=, 72)     =  false"; "Char('a')      =  true";
      "Char(97)       =  false"; {|Char("a")      =  false|} ];
  derived "Char(neg) = false";
  derived {|List(Char)("a") = true|};
  List.iter holds [ "'a'(<, 'b')      =  true"; "'c'(-, 'a')      =  2"; "'a'(-, 'c')      =  -2" ];
  rejects "'c'(-, 1)" "`-` is not defined for Char 'c' and Number 1";
  rejects "char(-1)" "no character has the code -1";
  rejects "char(55296)" "no character has the code 55296";
  let upper = "upper  =>  fn(c, let((n, code(c)), if(and(n(>, 96), n(<, 123)), char(n(-, 32)), c)))" in
  quoted upper;
  holds ~defs:upper {|lmap(upper, "Hi!")  =  "HI!"|};
  (* String < List(Any), checked value by value: every String is a list, and
     some list is not a String. Deciding it for all values needs Stage 2. *)
  List.iter
    (fun d ->
      List.iter
        (fun v ->
          derived ~defs:(d ^ "\n" ^ any)
            (Printf.sprintf "or(not(String(%s)), List(Any)(%s)) = true" v v))
        [ {|"abc"|}; {|""|}; "[97, 98]"; "['a', 98]"; "[-1]"; "[true]"; "5"; "()"; "neg"; "ok(1)"; {|log("x")|} ];
      derived ~defs:(d ^ "\n" ^ any) {|String("abc") = List(Any)("abc")|};
      holds ~defs:(d ^ "\n" ^ any) "String([0])     =  false";
      holds ~defs:(d ^ "\n" ^ any) "List(Any)([0])  =  true")
    [ "String => List(Char)"; "" ];
  derived ~defs {|String("abc") = true|};
  derived ~defs "String([-1]) = false";
  derived ~defs "List(Even)([2, 4]) = true";
  derived ~defs {|List(Even)([2, "a", 1(+, 1)]) = false|};
  derived ~defs "List(Any)([]) = true";
  (* Total: a Boolean for every kind of value, never an error, and x : T is
     T(x) whether written T(x) or get(T, x). *)
  List.iter
    (fun t ->
      List.iter
        (fun v ->
          let r, trace = run (defs ^ "\n\n" ^ t ^ "(" ^ v ^ ")") in
          let r', _ = run (defs ^ "\n\nget(" ^ t ^ ", (" ^ v ^ "))") in
          check (t ^ "(" ^ v ^ ") is total")
            ((r = Ok "true" || r = Ok "false") && r = r' && trace = "")
            (fun () -> show r ^ " / " ^ show r' ^ " [" ^ trace ^ "]"))
        [ "0"; "-3"; "1(/, 2)"; "true"; {|"a"|}; "[]"; "[1, true]"; "()"; "(1, 2)";
          "map()"; "{1}"; "map((1, 2), (3, 4))"; "map((_, 1))"; "map((\"k\", 1))"; "union"; "neg"; "=";
          "Even"; "fn((a, b), a)"; "1(+)"; "..(neg, abs)"; "ok(1)"; "err(1)"; "just(neg)";
          "nothing"; "left(())"; "right([2])"; "ok(ok(1))"; "defer(5)"; "defer(ok(1))";
          {|log("x")|}; {|read("in")|}; {|effect(log("x"), ok(1))|}; "tag(ok(1))"; "inter()" ])
    [ "Number"; "Tagged"; "Theory"; "Any"; "Even"; "Positive"; "Unit"; "Char"; "String"; "List(Even)";
      "List(Any)"; "Vec(2)"; "Maybe(Even)"; "Maybe(Maybe(Even))"; "Either(Even, String)";
      "Effect(Even)"; "Effect(Unit)"; "OneOrTwo"; "Range(1, 5)"; "map((1, true), (2, true), (_, false))" ];
  holds "{1, 2}(1)    =  true";
  rejects "if(5, 1, 2)" "key 5 is not in the domain";
  holds "if(5, true, true)    =  false";
  holds "{1, 2}(5)    =  false";
  holds "{}(5)        =  false";
  rejects "map((1, \"a\"))(5)" "key 5 is not in the domain";
  rejects "map((1, true), (2, false))(5)" "key 5 is not in the domain";
  holds "has(map((1, true), (2, false)), 5)  =  false";
  holds "=({1, 2}, map((1, true), (2, true), (_, false)))  =  false";
  holds ~defs:"OneOrTwo  =>  map((1, true), (2, true), (_, false))" "OneOrTwo(5)  =  false";

  (* Subtyping between predicates *)
  let any_even = even ^ "\n" ^ any in
  holds ~defs:any_even "sub(Even, Number)    =  true";
  holds ~defs:any_even "sub(String, List(Any))  =  true";
  holds ~defs:any_even "sub(Number, Even)    =  false";
  holds ~defs:any_even "<(String, List(Any)) =  true";
  let types = any ^ "\nVec => fn(n, fn(xs, and(List(Any)(xs), =(len(xs), n))))\n\
                     OneOrTwo  =>  map((1, true), (2, true), (_, false))" in
  List.iter (holds ~defs:types)
    [ "=(Vec(3), Vec(3))  =  true"; "=(Vec(3), Vec(4))  =  false"; "=(String, List(Char))  =  true";
      "=(OneOrTwo, fn(x, or(=(x, 1), =(x, 2))))  =  false";
      "=(OneOrTwo, map((1, true), (2, true), (3, false), (_, false)))  =  false" ];
  rejects "=(fn(x, and(Number(x), x(>, 0))), fn(x, and(x(>, 0), Number(x))))" "cannot decide";
  let tree = "Tree  =>  fn(a, fn(x, or(a(x), List(defer(Tree(a)))(x))))" in
  quoted tree;
  List.iter (holds ~defs:tree)
    [ "sub(Tree(Integer), Tree(Number))  =  true"; "sub(Tree(Number), Tree(Integer))  =  false";
      "sub(List(defer(Number)), List(Number))  =  true" ];
  quoted {|map((1, "one"), (2, 1(+, true)))(1)|};
  quoted {|map((1, "one"), (2, 1(+, true)))(2)|};
  (* Type algebra *)
  derived ~defs:any_even "sub(Even, union(Even, String)) = true";
  holds "diff({1, 2, 3}, {2})  =  {1, 3}";
  holds ~defs:"OneOrTwo  =>  map((1, true), (2, true), (_, false))" "inter(Number, OneOrTwo)(3)  =  false";
  List.iter holds
    [ "inter(Number, {1, 2})(3)  =  false"; "comp({1, 2})(3)  =  true";
      "union(map((1, false), (_, true)), {1})(1)  =  true";
      "union({1}, map((1, false), (_, true)))(1)  =  true";
      "union(map((1, false)), map((1, true)))(1)  =  true";
      "union(map((\"debug\", false)), map((\"debug\", true)))(\"debug\")  =  true";
      "map((\"debug\", true), (\"fast\", true))(\"slow\")  =  false"; "ok(true)(\"err\")  =  false";
      "map((\"double\", 2))(\"double\")  =  2";
      "let((k, 5), map((k, \"five\"), (\"k\", \"a text\")))  =  map((5, \"five\"), (\"k\", \"a text\"))";
      "inter({1}, map((1, false)))(1)  =  false";
      "diff({1}, map((1, false)))  =  {1}";
      "has({1, 2}, 5)   =  false"; "has(Number, 5)   =  true";
      "List({1, 2})([1, 2, 1])  =  true"; "<({1}, {1, 2})       =  true";
      "<({1, 2}, Number)    =  true"; "<(Number, {1, 2})    =  false";
      "<({}, Number)        =  true"; "sub({}, {})          =  true";
      "<({}, {})            =  false" ];
  rejects ~defs:any "sub({Number}, Any)" "cannot be a map key";
  rejects ~defs:any "sub({[Number]}, Any)" "cannot decide";
  holds ~defs:"OneOrTwo  =>  map((1, true), (2, true), (_, false))" "sub(OneOrTwo, Number)  =  true";
  (* Operations that need a proof: checked in test_check.ml *)
  List.iter quoted
    [ "if(=(len(s), 0), 0, 1(/, len(s)))"; "get(map(([], 0), (_, head(s))), s)";
      "1(/, len(s)(+, 1))"; "1(/, len(s))" ];

  (* 9. Dependent types, as functions returning predicates *)
  let vec = any ^ "\nVec => fn(n, fn(xs, and(List(Any)(xs), =(len(xs), n))))" in
  holds ~defs:vec "get(Vec(3), [1,2,3])   =  true";
  holds ~defs:vec "get(Vec(3), [1,2])     =  false";
  holds ~defs:vec "get(Vec(3), 5)         =  false";
  let body = "fn(x, and(Number(x), <(a, x), <(x, b)))" in
  quoted ("Range(a,b)   =  " ^ body);
  let range = "Range => fn((a, b), " ^ body ^ ")" in
  holds ~defs:range "Range(1, 5)(1)    =  false";
  holds ~defs:range "Range(1, 5)(2)    =  true";
  holds ~defs:range "Range(1, 5)(5)    =  false";
  holds ~defs:range {|Range(1, 5)("a")  =  false|};
  derived ~defs:range "Range(1, 5)(9(/, 2)) = true";
  derived ~defs:range "Range(1, 5)(neg) = false";
  derived ~defs:range "Range(5, 1)(3) = false";
  let empty = "Empty        =>  fn(xs, not(≠(xs, [])))" in
  let non_empty = "diff(T, Empty)" in
  List.iter quoted [ empty; "NonEmpty(T)  =  " ^ non_empty ];
  let defs = empty ^ "\nNonEmpty => fn(T, " ^ non_empty ^ ")" in
  derived ~defs {|NonEmpty(String)("a") = true|};
  derived ~defs {|NonEmpty(String)("") = false|};
  derived ~defs "NonEmpty(List(Number))([1]) = true";
  let matrix = "fn(xs, and(List(Vec(m))(xs), =(len(xs), n)))" in
  quoted ("Matrix(n,m)  =  " ^ matrix);
  let all = vec ^ "\n" ^ range ^ "\nMatrix => fn((n, m), " ^ matrix ^ ")" in
  derived ~defs:all "Matrix(2, 3)([[1, 2, 3], [4, 5, 6]]) = true";
  derived ~defs:all "Matrix(2, 3)([[1, 2], [4, 5]]) = false";
  derived ~defs:all "Matrix(2, 3)([1, 2]) = false";
  holds ~defs:all "sub(Range(1, 5), Range(0, 9))  =  true";
  holds ~defs:all "sub(Range(0, 9), Range(1, 5))  =  false";
  holds ~defs:all "sub(Vec(3), Vec(2))            =  false";
  holds ~defs:all "<(Vec(3), List(Any))           =  true";
  holds ~defs:all "sub(Matrix(2, 3), Vec(2))      =  true";
  fails ">(1)" "`>` takes 2 argument(s), got 1";

  (* 11. Pattern matching *)
  derived {|get(map((1, "one"), (2, "two"), (_, "other")), 2) = "two"|};
  derived {|get(map((1, "one"), (2, "two"), (_, "other")), 9) = "other"|};
  derived {|get(map(([], "empty"), (_, "non-empty")), []) = "empty"|};
  derived {|get(map(([], "empty"), (_, "non-empty")), [1]) = "non-empty"|};
  derived "fact => fn(n, if(=(n,0), 1, n(*, fact(n(-, 1)))))\nfact(3) = 6";

  (* 12. Recursion *)
  derived ~defs:fact "fact(0) = 1";
  derived ~defs:fact_fix "fact(3) = 6";
  let gcd = "gcd  =>  fn((a, b), if(=(b, 0), a, gcd(b, mod(a, b))))" in
  quoted gcd;
  derived ~defs:gcd "gcd(48, 18) = 6";
  quoted "count  =>  fn(n, if(=(n, 0), \"done\", count(pred(n))))";
  quoted "[count(200000), 1(+, true)]    -- rejected";
  derived ~defs:lmap "lmap(succ, [1,2,3]) = [2,3,4]";
  derived ~defs:filter "filter(fn(x, x(>, 1)), [1,2,3]) = [2,3]";
  holds ~defs:(names ^ "\n" ^ filter ^ "\n" ^ naturals)
    "take(5, naturals)  =  [0,1,2,3,4]";
  derived ~defs:(names ^ "\n" ^ filter ^ "\n" ^ naturals)
    "take(2, filter(fn(n, n(>, 3)), naturals)) = [4, 5]";
  holds "+(1, 2, 3, 4)   =  10";
  holds "*(1, 2, 3, 4)   =  24";
  let fold = {|fold  =>  fn((op, acc, xs), get(map(
           ([],  acc),
           (_,   fold(op, op(acc, head(xs)), tail(xs)))
         ), xs))|} in
  let sum = "sum   =>  fn((op, xs), fold(op, op(), xs))" in
  List.iter quoted [ fold; sum ];
  List.iter
    (fun d ->
      let defs = d ^ "\n" ^ sum in
      holds ~defs "fold(+, 0, [1, 2, 3, 4])  =  10";
      derived ~defs "fold(-, 10, [3, 2]) = 5";
      derived ~defs "sum(+, [1,2,3]) = 6";
      derived ~defs "sum(+, []) = 0";
      derived ~defs "sum(cat, [[1],[2],[3]]) = [1,2,3]";
      derived ~defs "sum(union, [{1},{2}]) = {1,2}";
      derived ~defs {|sum(effect, [ok(1), err("a"), err("b")]) = err("a")|};
      derived ~defs "sum(.., [succ, neg])(1) = -2";
      derived ~defs "fold(effect, ok(()), [ok(1), ok(())]) = ok(1)")
    [ ""; fold ];
  (* The built-in sum also checks that op is a monoid. *)
  holds "sum(+, [1, 2, 3])        =  6";
  holds "sum(cat, [[1], [2]])     =  [1, 2]";
  rejects "sum(=, [2, 2, 2])" "`sum` needs a monoid, and relation = is not one";
  rejects "sum(-, [3, 2])" "`sum` needs a monoid, and function - is not one";
  fails "sum(=, [])" "`sum` needs a monoid";
  fails "+([1,2,3])" "`+` expects Number, got List";

  (* 13. Effects *)
  derived "ok(1) = map((\"ok\", 1))";
  derived {|err("no") = map(("err", "no"))|};
  derived "effect() = ok(())";
  holds "effect(ok(1), ok(()))      =  ok(1)";
  holds "effect(ok(1), ok(2))       =  ok(2)";
  holds {|effect(ok(1), err("no"))   =  err("no")|};
  holds {|effect(err("a"), err("b")) =  err("a")|};
  derived "effect(defer(ok(1)), ok(7)) = ok(7)";

  (* 14. Modules *)
  holds ~defs:math "Math(\"double\")(3)    =  6";
  holds ~defs:math "Math(\"square\")(4)    =  16";
  holds ~defs:math "Theory(Math)                      =  true";
  holds "Theory(map((\"a\", 1)))             =  false";
  holds "let(a => 1, export(a)(\"a\"))       =  1";
  holds "let(a => 1, export(a) = map((\"a\", 1)))         =  false";
  holds "let(a => 1, b => 2, export(a, b) = export(b, a))  =  true";
  rejects "let(yes => true, export(yes))(\"no\")" "the Theory does not export \"no\"";
  holds ~defs:(math ^ "\nMathInterface  =>  set(\"double\", \"square\", \"inc\")")
    "sub(MathInterface, domain(Math))  =  true";
  holds ~defs:(math ^ "\nStdlib => map((\"Math\", Math), (\"Other\", 0))") "Stdlib(\"Math\")(\"double\")(3)  =  6";

  (* 17. Constants *)
  List.iter
    (fun src ->
      quoted src;
      match String.split_on_char '=' src with
      | [ a; b ] -> derived (String.concat " = " [ b; a ])
      | _ -> assert false)
    [ "0       =  +()"; "1       =  *()"; "true    =  and()"; "false   =  or()";
      "[]      =  cat()"; "∅       =  union()"; "id      =  .()" ];
  derived "id(3) = 3";
  prints "id(+)" "+";

  let countdown = {|countdown  =>  fn(n, if(=(n, 0),
                ok(()),
                effect(log(n), defer(countdown(n(-, 1))))
              ))|} in
  quoted countdown;
  let r, trace = run (countdown ^ "\ncountdown(3)") in
  check "countdown(3)" (r = Ok "map((\"ok\", ()))" && trace = "log 3;log 2;log 1") (fun () ->
      show r ^ " [" ^ trace ^ "]");

  (* 13. Safe division *)
  let safe_div = {|safe_div  =>  fn((x, y), if(=(y, 0),
               err("division by zero"),
               ok(x(/, y))
             ))|} in
  quoted safe_div;
  holds ~defs:safe_div {|safe_div(10, 0)  =  err("division by zero")|};
  holds ~defs:safe_div "safe_div(10, 5)  =  ok(2)";

  (* 13. match, and the functors of section 16 built on it *)
  let m = "match  =>  fn((m, r), m(tag(r))(r(tag(r))))" in
  let maybe = {|fmap_Maybe  =>  fn(f, fn(m, match(map(
                 ("just",    .(just,f)),
                 ("nothing", fn((), nothing))
               ), m)))|} in
  let eff = {|fmap_Effect  =>  fn(f, fn(e, match(map(
                  ("ok",       .(ok,f)),
                  ("err",      err),
                  ("deferred", fn(d, async(d, .(ok,f))))
                ), e)))|} in
  List.iter quoted [ m; maybe; eff ];
  let handlers = {|h => map(("ok", fn(v, v(+, 1))), ("err", fn(m, m)), ("deferred", fn(f, force(f))))|} in
  (* Once with the built-in and once with the definition in the spec. *)
  List.iter
    (fun d ->
      let defs = String.concat "\n" [ d; maybe; eff; handlers ] in
      derived ~defs "match(h, ok(1)) = 2";
      derived ~defs {|match(h, err("no")) = "no"|};
      derived ~defs "match(h, defer(5)) = 5";
      derived ~defs "d => defer(5)\nt => tag(d)\nh(t)(d(t)) = 5";
      derived ~defs "match(map((\"ok\", neg), (_, fn(x, 0))), left(3)) = 0";
      derived ~defs "fmap_Maybe(succ)(just(1)) = just(2)";
      derived ~defs "fmap_Maybe(succ)(nothing) = nothing";
      derived ~defs "fmap_Effect(succ)(ok(1)) = ok(2)";
      derived ~defs {|fmap_Effect(succ)(err("no")) = err("no")|};
      prints ~defs "fmap_Effect(succ)(defer(1))" "map((\"ok\", 2))";
      prints ~defs {|fmap_Effect(len)(read("in"))|} "map((\"ok\", 4))";
      fails ~defs "match(map((\"ok\", neg)), nothing)" "key \"nothing\" is not in the domain";
      fails ~defs "match(h, 1)" "expected a tagged value")
    [ ""; m ];

  (* 3, 10 and 15. Laws and structures. *)
  let bool = "Bool => {true, false}" in
  let two = "Two  =>  fn(x, =(x, 2))" in
  quoted two;
  holds ~defs:two "Two(1(+, 1))  =  true";
  holds ~defs:bool "sub(Bool, fn(x, =(or(x, false), x)))  =  true";
  holds ~defs:bool "sub(Bool, fn(x, =(or(x, true), x)))   =  false";
  let integer = "Integer   =>  fn(x, and(Number(x), =(mod(x,1), 0)))" in
  let law = "law  =>  fn((x,y), or(not(x(<, y)), not(y(<, x(+, 1)))))" in
  List.iter quoted [ integer; law ];
  List.iter holds
    [ "[1](cat, [2])  =  [1, 2]"; "Number(×)    =  false"; "fn(x, 7)(+)  =  7";
      ".(neg, abs)(3)     =  -3"; "union({1}, {2})    =  {1, 2}" ];
  holds ~defs:"Even => fn(x, and(Number(x), =(mod(x,2), 0)))" "<(Even, Number)    =  true";
  holds "{1}(union, {2})    =  false";
  holds "=(×, product)  =  true";
  holds "=(→, functions)  =  true";
  List.iter (holds ~defs:"Bool => {true, false}")
    [ "→(Number, Number)(neg)                             =  true"; "→(Number, Bool)(neg)                               =  false";
      "→(Number, Number)(fn(x, 1(/, x)))                  =  false";
      "→(diff(Number, {0}), Number)(fn(x, 1(/, x)))       =  true";
      "→(×(Number, Number), Number)(+)                    =  true"; "→({1, 3}, Number)(map((1, 2), (3, 4)))  =  true";
      "sub(→(Number, Integer), →(Integer, Number))  =  true"; "sub(→(Number, Number), →(Number, Integer))   =  false";
      "proof((f => →(Bool, Bool), x => Bool), =(f(f(f(x))), f(x)))" ];
  rejects ~defs:"Bool => {true, false}" "proof((f => →(Bool, Bool), x => Bool), =(f(f(x)), x))" "the law does not hold for";
  List.iter (holds ~defs:bool) [ "×(Number, Bool)(1, true)  =  true"; "×(Number, Bool)(1, 2)     =  false" ];
  List.iter holds
    [ "×(Number, Number, Number)(1, 2, 3)       =  true";
      "×(×(Number, Number), Number)((1, 2), 3)  =  true";
      "×(×(Number, Number), Number)(1, 2, 3)    =  false" ];
  let pairs = "Pairs  =>  fn(a, fn(x, or(a(x), ×(defer(Pairs(a)), defer(Pairs(a)))(x))))" in
  quoted pairs;
  List.iter (holds ~defs:pairs)
    [ "Pairs(Number)((1, 2), 3)            =  true"; "sub(Pairs(Integer), Pairs(Number))  =  true" ];
  holds ~defs:bool "proof(x => Bool, =(or(x, false), x))";
  rejects ~defs:bool "proof(x => Bool, =(or(x, true), x))" "the law does not hold for Boolean false";
  let square = "square  =>  fn(x, x(*, x))" in
  (* A law that contradicts a claim next to it *)
  let far = "P  =>  fn(x, ≠(x(*, x)(*, x), 27000000))" in
  quoted far;
  quoted "claim(proof(x => Number, P(x)), =(P(300), false), 1)";
  fails ~defs:far "claim(proof(x => Number, P(x)), =(P(300), false), 1)" "the law does not hold for Number 300";
  fails ~defs:far "proof(x => Number, P(x))" "this proof has a gap";
  fails ~defs:far "proof(x => Number, P(x))\nP(300) = false" "the law does not hold for Number 300";
  fails ~defs:far "P(300) = false\nproof(x => Number, P(x))" "the law does not hold for Number 300";
  holds "proof((x => Number, y => Number, z => Number), =(x(*, y(+, z)), x(*, y)(+, x(*, z))))";
  let goldbach =
    "divides => fn((n, d), if(d < 2, false, or(mod(n, d) = 0, divides(n, d - 1))))\nprime => fn(n, and(n > 1, not(divides(n, n - 1))))\n\
     pair => fn((n, k), if(k < 2, false, or(and(prime(k), prime(n - k)), pair(n, k - 1))))\ntwo_primes => fn(n, pair(n, n - 2))\n\
     Big => fn(n, and(Integer(n), n > 1))\ngoldbach => assumption(n => Big, two_primes(2 * n))\n\
     next => proof(n => Big, two_primes((2 * n) + 2), goldbach(n + 1))"
  in
  holds ~defs:goldbach "assumptions(next) = [goldbach]";
  holds "assumptions(proof(n => Integer, (n + n) = (2 * n))) = []";
  let assumed = "S   => diff(Number, {-1})\nop  => fn((x, y), x + y + (x * y))" in
  quoted assumed;
  holds ~defs:assumed "claim(assumption((), Group(S, op, 0)), op(1, 2, 3))    =  23";
  rejects ~defs:square "proof((x => Number, y => Number), =(square(x(+, y)), square(x)(+, square(y))))"
    "the law does not hold for tuple (1, 2)";
  holds "Monoid(Number, *, 1)       =  true";
  let max_ = "max  =>  fn((x,y), if(x(>, y), x, y))" in
  holds ~defs:max_ "proof((x => Number, y => Number, z => Number), =(max(max(x,y),z), max(x,max(y,z))))";
  rejects "proof((x => Number, y => Number), or(x(<, y), y(<, x)))" "the law does not hold for tuple (0, 0)";
  holds ~defs:law "proof(x => ×(Integer, Integer), law(x))";
  holds ~defs:(integer ^ "\n" ^ law) "proof(x => ×(Integer, Integer), law(x))";
  List.iter holds
    [ "Integer(3)              =  true"; "Integer(1(/, 2))        =  false";
      "<(Integer, Number)      =  true"; "sub(Char, Number)       =  false";
      "Semigroup(Integer, fn((x,y), mod(x(+, y), 5)))    =  true" ];
  let odd = "Odd  =>  fn(x, and(Number(x), =(mod(x,2), 1)))" in
  let defs = "Even => fn(x, and(Number(x), =(mod(x,2), 0)))\n" ^ odd in
  quoted odd;
  holds ~defs "proof(x => Integer, or(Even(x), Odd(x)))";
  rejects ~defs "proof(x => Number, or(Even(x), Odd(x)))" "the law does not hold for Number 1/2";
  rejects ~defs:law "proof(x => ×(Number, Number), law(x))" "the law does not hold for tuple (0, 1/2)";
  derived ~defs:(integer ^ "\n" ^ law) "[Integer(1(/, 2)), law(0, 1), law(0, 1(/, 2))] = [false, true, false]";
  holds ~defs:max "max(1, 3)          =  3";
  let up =
    [ "Inf   =>  map((\"inf\", ()))"; "Up    =>  union(Number, {(Inf)})";
      "near  =>  fn((x,y), if(=(x, Inf), y, if(=(y, Inf), x, if(x(<, y), x, y))))";
      "plus  =>  fn((x,y), if(or(=(x, Inf), =(y, Inf)), Inf, x(+, y)))" ]
  in
  List.iter quoted up;
  let up = String.concat "\n" up in
  holds ~defs:up "proof(x => Up, =(near(x, Inf), x))";
  rejects ~defs:up "proof(x => Up, =(plus(x, 1), x))" "the law does not hold for Number 0";
  derived ~defs:up "=(plus(Inf, 1), Inf) = true";
  holds ~defs:up "Semiring(Up, near, Inf, plus, 0)  =  true";
  quoted "proof(x => Up, =(x(+, 0), x))";
  let extended =
    [ "NegInf    =>  map((\"neginf\", ()))"; "Extended  =>  union(Number, {(NegInf)})";
      "join      =>  fn((x,y), if(=(x, NegInf), y, if(=(y, NegInf), x, max(x, y))))";
      "emax      =>  fn(p, if(=(p, ()), NegInf, join(p)))" ]
  in
  List.iter quoted extended;
  List.iter (holds ~defs:(String.concat "\n" (max :: extended)))
    [ "emax()      =  NegInf"; "emax(1, 3)  =  3" ];
  holds ~defs:max "1(foldl(max), 3, 2)  =  3";
  fails ~defs:max "1(max, 3, 2)" "takes 2 argument(s), got 3";
  derived "[10(-, 3)(-, 2), 10(-, 3(-, 2))] = [5, 9]";
  (* Without a claim that it is associative, a function does not fold. *)
  fails ~defs:max "max(1, 3, 2)" "takes 2 argument(s), got 3";
  holds ~defs:max "Semigroup(Number, max)  =  true";
  holds ~defs:max "claim(Semigroup(Number, max), max(1, 3, 2))  =  3";
  rejects ~defs:max "claim(Semigroup(Number, max), max())" "takes 2 argument(s), got 0";
  List.iter (holds ~defs:(String.concat "\n" (max :: extended)))
    [ "Semigroup(Extended, join)       =  true"; "Monoid(Extended, emax, NegInf)  =  true" ];
  derived ~defs:(String.concat "\n" (max :: extended @ [ "Semigroup(Extended, join) = true" ]))
    "emax(1, NegInf, 3, 2) = 3";
  let xor = "xor => fn((x, y), ≠(x, y))\nBool => {true, false}" in
  holds ~defs:xor "Abelian(Bool, xor, false)  =  true";
  rejects ~defs:xor "Group(Bool, or, false)     =  true" "there is no inverse for Boolean true";
  holds ~defs:max "Semigroup(Number, max)     =  true";
  derived ~defs:(String.concat "\n" (max :: extended))
    "[Extended(NegInf), Extended(3), Extended([]), Number(NegInf)] = [true, true, false, false]\n\
     [emax(NegInf, 3), emax(3, NegInf), emax(1, 3)] = [3, 3, 3]\n\
     emax(NegInf, NegInf) = NegInf\n\
     sub(Number, Extended) = true";
  let copied =
    [ "xor => fn((x, y), ≠(x, y))";
      "assoc  =>  fn((T, op), sub(×(T, T, T), fn((x,y,z), =(op(op(x,y),z), op(x,op(y,z))))))";
      "Magma      =>  fn((S, op), sub(×(S, S), fn((x,y), has(S, op(x,y)))))";
      "commutes  =>  fn((S, op), sub(×(S, S), fn((x,y), =(op(x,y), op(y,x)))))";
      "Semigroup  =>  fn((S, op), and(Magma(S, op), assoc(S, op)))";
      "Monoid     =>  fn((S, op, e), and(Semigroup(S, op), has(S, e), neutral(S, op, e)))";
      "Group      =>  fn((S, op, e), and(Monoid(S, op, e), inverses(S, op, e)))";
      "Abelian    =>  fn((S, op, e), and(Group(S, op, e), commutes(S, op)))";
      "neutral   =>  fn((S, op, e), sub(S, fn(x, and(=(op(e,x), x), =(op(x,e), x)))))";
      "inverses  =>  fn((S, op, e), sub(S, fn(x, not(sub(inter(S, fn(y, =(op(x,y), e))), {})))))";
      "Semiring   =>  fn((S, add, zero, mul, one), and(\n                Monoid(S, add, zero), commutes(S, add), Monoid(S, mul, one),\n                distributes(S, add, mul), absorbs(S, zero, mul)))";
      "Ring       =>  fn((S, add, zero, mul, one), and(\n                Semiring(S, add, zero, mul, one), Abelian(S, add, zero)))";
      "Field      =>  fn((S, add, zero, mul, one), and(\n                Ring(S, add, zero, mul, one), Abelian(diff(S, {(zero)}), mul, one)))";
      "distributes  =>  fn((S, add, mul), sub(×(S, S, S), fn((x,y,z), and(\n                  =(mul(x, add(y,z)), add(mul(x,y), mul(x,z))),\n                  =(mul(add(x,y), z), add(mul(x,z), mul(y,z)))))))";
      "absorbs      =>  fn((S, zero, mul), sub(S, fn(x, and(=(mul(zero,x), zero), =(mul(x,zero), zero)))))";
      "semigroup       =>  fn((S, op, e), (S, op))";
      "additive        =>  fn((S, add, zero, mul, one), (S, add, zero))";
      "multiplicative  =>  fn((S, add, zero, mul, one), (S, mul, one))" ]
  in
  let modules =
    [ "Module       =>  fn((G, R, scale), and(Abelian(G), Ring(R), scaling(G)(R)(scale)))";
      "VectorSpace  =>  fn((G, R, scale), and(Module(G, R, scale), Field(R)))";
      "scaling  =>  fn((M, plus, origin), fn((S, add, zero, mul, one), fn(scale, and(\n\
      \              sub(×(S, M),    fn((r,v),   has(M, scale(r,v)))),\n\
      \              sub(×(S, M, M), fn((r,v,w), =(scale(r, plus(v,w)), plus(scale(r,v), scale(r,w))))),\n\
      \              sub(×(S, S, M), fn((r,s,v), =(scale(add(r,s), v), plus(scale(r,v), scale(s,v))))),\n\
      \              sub(×(S, S, M), fn((r,s,v), =(scale(mul(r,s), v), scale(r, scale(s,v))))),\n\
      \              sub(M, fn(v, =(scale(one,v), v)))))))" ]
  and pairs =
    [ "V      =>  ×(Number, Number)";
      "plus   =>  fn((p, q), (fst(p)(+, fst(q)), snd(p)(+, snd(q))))";
      "scale  =>  fn((r, p), (r(*, fst(p)), r(*, snd(p))))" ]
  in
  List.iter quoted (copied @ modules @ pairs);
  let defs =
    String.concat "\n" (bool :: copied)
  in
  quoted "(Bool, or, false, and, true)    : Semiring";
  quoted "(Bool, xor, false, and, true)   : Field";
  let ring = "[Field(Number, +, 0, *, 1), Ring(Integer, +, 0, *, 1), Field(Integer, +, 0, *, 1)] = [true, true, false]" in
  (* The definitions in the spec, and what is built in. *)
  derived ~defs ring;
  derived ring;
  holds "Field(Number, +, 0, *, 1)  =  true";
  rejects "Field(Integer, +, 0, *, 1) =  true" "there is no inverse of the multiplication for Number 2";
  holds "proof(x => Number, or(=(x, 0), =(x(/, x), 1)))";
  List.iter holds
    [ "proof(x => Number, +(x(*, x), x, 1)(>, 0))";
      "proof((a => Number, b => Number), not(*(2, a, b)(>, a(*, a)(+, b(*, b)))))";
      "proof(x => Number, 1(/, x(*, x)(+, 1))(>, 0))";
      "proof(x => Number, or(not(x(>, 0)), not(x(+, 1(/, x))(<, 2))))" ];
  rejects "proof(x => Number, x(-, 1(/, 3))(*, x(-, 1(/, 3)))(>, 0))" "the law does not hold for Number 1/3";
  let complex =
    [ "C      =>  ×(Number, Number)";
      "cplus  =>  fn((x, y), let((a, b) => x, (c, d) => y, (a(+, c), b(+, d))))";
      "cmul   =>  fn((x, y), let((a, b) => x, (c, d) => y, (a(*, c)(-, b(*, d)), a(*, d)(+, b(*, c)))))" ]
  in
  List.iter quoted complex;
  holds ~defs:(String.concat "\n" complex) "Field(C, cplus, (0, 0), cmul, (1, 0))  =  true";
  List.iter (derived ~defs)
    [ "Semiring(Bool, or, false, and, true) = true"; "Ring(Bool, or, false, and, true) = false";
      "Field(Bool, xor, false, and, true) = true"; "Group(Bool, or, false) = false";
      "Monoid((Bool, or, false)) = true"; ".(Semigroup, semigroup)(Bool, or, false) = true";
      ".(Abelian, additive)(Bool, xor, false, and, true) = true";
      ".(Monoid, multiplicative)(Bool, xor, false, and, true) = true";
      "add => fn((x,y), mod(x(+, y), 4))\nmul => fn((x,y), mod(x(*, y), 4))\nZ => {0, 1, 2, 3}\n\
       [Ring(Z, add, 0, mul, 1), Field(Z, add, 0, mul, 1)] = [true, false]" ];

  let pairs = String.concat "\n" pairs in
  let spaces =
    "zero2 => (0, 0)\nN => (Number, +, 0, *, 1)\nI => (Integer, +, 0, *, 1)\nhalf => fn((r, p), (r(*, fst(p)), snd(p)))\n\
     [VectorSpace((V, plus, zero2), N, scale), Module((V, plus, zero2), I, scale), \
     VectorSpace((V, plus, zero2), I, scale), Module((V, plus, zero2), N, half)] = [true, true, false, false]"
  in
  derived ~defs:(String.concat "\n" (defs :: modules @ [ pairs ])) spaces;
  derived ~defs:pairs spaces;
  let space = "VectorSpace((V, plus, (0, 0)), (Number, +, 0, *, 1), scale)   =  true" in
  holds ~defs:pairs space;
  holds ~defs:pairs "Module((V, plus, (0, 0)), (Integer, +, 0, *, 1), scale)       =  true";
  rejects ~defs:pairs "VectorSpace((V, plus, (0, 0)), (Integer, +, 0, *, 1), scale)  =  true"
    "there is no inverse of the multiplication of scalars for Number 2";
  List.iter (holds ~defs:(pairs ^ "\n" ^ space))
    [ "plus()                        =  (0, 0)"; "plus((1, 2), (3, 4), (5, 6))  =  (9, 12)";
      "sum(plus, [(1, 2), (3, 4)])   =  (4, 6)" ];
  let nat = "max  =>  fn((x, y), if(x(>, y), x, y))\nNat  =>  fn(x, and(Integer(x), not(<(x, 0))))" in
  let monoid = "Monoid(Nat, max, 0)  =  true" in
  quoted nat;
  holds ~defs:nat monoid;
  List.iter (holds ~defs:(nat ^ "\n" ^ monoid))
    [ "sum(max, [1, 3, 2])      =  3"; "sum(max, [])             =  0" ];
  let join = String.concat "\n" (max :: extended @ [ "Monoid(Extended, join, NegInf) = true" ]) in
  quoted "claim(Monoid(Extended, join, NegInf), ...)";
  derived ~defs:join "[join(), sum(join, []), sum(join, [2, NegInf, 3])] = [NegInf, NegInf, 3]";
  (* Generic algorithms *)
  let positive = "Positive  =>  fn(x, and(Number(x), x(>, 0)))\ninverted  =>  on(Positive, fn(x, 1(/, x)))" in
  quoted positive;
  derived ~defs:positive "inverted(4) = 1(/, 4)";
  rejects ~defs:positive "inverted(0)" "Number 0 is not in the domain";
  let total = "total  =>  on(Monoid, fn((S, op, e), fn(xs, fold(op, e, xs))))\n\
power  =>  on(Monoid, fn((S, op, e), fn((x, n), get(map(\n\
\            (0,  e),\n\
\            (_,  op(x, power(S, op, e)(x, n(-, 1))))\n\
\          ), n))))" in
  quoted total;
  List.iter (holds ~defs:total)
    [ "total(Number, +, 0)([1, 2, 3])         =  6"; "power(Number, *, 1)(2, 10)             =  1024";
      "power(List(Number), cat, [])([1], 3)   =  [1, 1, 1]" ];
  rejects ~defs:total "total(Number, -, 0)([1, 2, 3])"
    "tuple (Number, -, 0) is not in the domain Monoid: it is not associative";
  let parts = "additive        =>  fn((S, add, zero, mul, one), (S, add, zero))\n\
               multiplicative  =>  fn((S, add, zero, mul, one), (S, mul, one))" in
  quoted parts;
  List.iter (holds ~defs:(total ^ "\n" ^ parts))
    [ "total(additive(Number, +, 0, *, 1))([1, 2, 3])        =  6";
      "total(multiplicative(Number, +, 0, *, 1))([2, 3, 4])  =  24" ];
  let nonzero = "NonZero  =>  diff(Number, {(0)})" in
  quoted nonzero;
  derived "[inverse(Number, +, 0)(3)] = [neg(3)]";
  quoted "inverse(Number, +, 0)(3)  =  -3";
  derived ~defs:nonzero "inverse(NonZero, *, 1)(4) = 1(/, 4)";
  rejects ~defs:nonzero "inverse(NonZero, *, 1)(0)" "Number 0 is not in the domain";
  rejects "inverse(Number, *, 1)" "tuple (Number, *, 1) is not in the domain Group: there is no inverse for Number 0";
  let solve = "solve  =>  on(Field, fn((S, add, zero, mul, one), fn((a, b),\n\
\            mul(a, inverse(diff(S, {(zero)}), mul, one)(b)))))" in
  quoted solve;
  let five = "plus5   =>  fn((x, y), mod(x(+, y), 5))\ntimes5  =>  fn((x, y), mod(x(*, y), 5))" in
  quoted five;
  let defs = String.concat "\n" [ nonzero; solve; five ] in
  derived ~defs "solve(Number, +, 0, *, 1)(3, 4) = 3(/, 4)";
  holds ~defs "solve({0, 1, 2, 3, 4}, plus5, 0, times5, 1)(3, 4)  =  2";
  holds ~defs "proof((a => Number, b => NonZero), =(solve(Number, +, 0, *, 1)(a, b)(*, b), a))";
  let parts = "semigroup       =>  fn((S, op, e), (S, op))" in
  quoted parts;
  derived ~defs:parts "sub(Monoid, .(Semigroup, semigroup)) = true";
  derived "<(Abelian, Group) = true";
  derived "<(Group, Monoid) = true";
  derived "<(Semigroup, Magma) = true";
  derived "sub(Group, Abelian) = false";
  let law = "proof((S, op, e) => Group, sub(×(S, S), fn((x, y),\n\
\  =(inverse(S, op, e)(op(x, y)),\n\
\    op(inverse(S, op, e)(y), inverse(S, op, e)(x))))))" in
  quoted law;
  holds law;
  quoted "proof((S, op, e) => Group, Group(S, .(op, swap), e))";
  derived "proof((S, op, e) => Group, Group(S, .(op, swap), e))";
  let pairs = "pairs  =>  fn(op, fn((p, q), (op(fst(p), fst(q)), op(snd(p), snd(q)))))" in
  quoted pairs;
  quoted "proof((S, op, e) => Group, Group(×(S, S), pairs(op), (e, e)))";
  derived ~defs:pairs "proof((S, op, e) => Group, Group(×(S, S), pairs(op), (e, e)))";
  rejects "proof((S, op) => Semigroup, sub(×(S, S), fn((x, y), =(op(x, y), op(y, x)))))"
    "the law does not hold for the structure ({0, 1}, fn((x, y), x))";
  derived "sub(Ring, .(Abelian, fn((S, add, zero, mul, one), (S, add, zero)))) = true";
  derived "[<(Field, Ring), <(Ring, Semiring)] = [true, true]";
  let law = "proof((S, add, zero, mul, one) => Field, sub(×(S, diff(S, {(zero)})), fn((a, b),\n\
\  =(mul(solve(S, add, zero, mul, one)(a, b), b), a))))" in
  holds ~defs:solve law;
  let integral = "integral  =>  fn((S, add, zero, mul, one), sub(×(S, S), fn((x, y),\n\
\               or(≠(mul(x, y), zero), =(x, zero), =(y, zero)))))" in
  quoted integral;
  holds ~defs:integral "proof(x => Field, integral(x))";
  rejects ~defs:integral "proof(x => Ring, integral(x))"
    "the law does not hold for the structure ({0, 1, 2, 3}, fn((x, y), mod(x(+, y), 4)), 0, fn((x, y), mod(x(*, y), 4)), 1)";
  derived "[Monoid(List(Number), cat, []), Monoid(String, cat, \"\")] = [true, true]";
  (* 16. Category theory *)
  let from s = String.concat "\n" s in
  let category = {|Category  =>  fn((Obj, Hom, comp, id), and(
  sub(Obj, fn(a, has(Hom(a, a), id(a)))),
  sub(×(Obj, Obj, Obj), fn((a, b, c),
    sub(×(Hom(b, c), Hom(a, b)), fn((f, g), has(Hom(a, c), comp(f, g)))))),
  sub(×(Obj, Obj), fn((a, b),
    sub(Hom(a, b), fn(f, and(=(comp(id(b), f), f), =(comp(f, id(a)), f)))))),
  sub(×(Obj, Obj, Obj, Obj), fn((a, b, c, d),
    sub(×(Hom(c, d), Hom(b, c), Hom(a, b)), fn((f, g, h),
      =(comp(comp(f, g), h), comp(f, comp(g, h)))))))))|} in
  quoted category;
  let orders =
    from
      [ "under   =>  fn((a, b), if(>(a, b), {}, {()}))"; "before  =>  fn((a, b), if(<(a, b), {()}, {}))";
        "only    =>  fn((f, g), ())" ]
  and one = "one_object  =>  fn((T, op, e), ({()}, fn((a, b), T), op, fn(a, e)))" in
  quoted orders;
  quoted one;
  holds ~defs:orders "Category({1, 2, 3}, under, only, fn(a, ()))   =  true";
  rejects ~defs:orders "Category({1, 2, 3}, before, only, fn(a, ()))  =  true"
    "the identity is not a morphism from Number 1 to itself";
  holds ~defs:one "Category(one_object(Number, +, 0))  =  true";
  holds ~defs:one "Category(one_object(Number, *, 1))  =  true";
  rejects ~defs:one "Category(one_object(Number, -, 0))  =  true"
    "the identity is not neutral for Number 1";
  let sets =
    from
      [ "below    =>  fn(n, fn(x, and(Integer(x), not(<(x, 0)), <(x, n))))";
        "FinSet   =>  ({1, 2}, fn((a, b), →(below(a), below(b))), ., fn(a, id))"; "Same     =>  (fn(a, a), fn(f, f))" ]
  in
  quoted sets;
  holds ~defs:sets "Category(FinSet)                                       =  true";
  holds ~defs:sets "NatTrans(FinSet, FinSet, Same, Same, fn(a, id))        =  true";
  rejects ~defs:sets "NatTrans(FinSet, FinSet, Same, Same, fn(a, fn(x, 0)))  =  true" "η is not natural for";
  let near = "near => fn((a, b), if(<(abs(-(a, b)), 2), {()}, {}))" in
  List.iter
    (fun defs ->
      derived ~defs:(from (defs @ [ orders; one; near ]))
        "[Category({1, 2, 3}, under, only, fn(a, ())), Category({1, 2, 3}, before, only, fn(a, ())), \
         Category({1, 2, 3}, near, only, fn(a, ())), Category(one_object(Number, +, 0)), \
         Category(one_object(Number, *, 1)), Category(one_object(Number, -, 0)), Category(one_object(Number, *, 0))] \
         = [true, false, false, true, true, false, false]")
    [ []; [ category ] ];
  let between =
    [ "injective   =>  fn((A, B, f), and(→(A, B)(f),\n\
      \                 sub(×(A, A), fn((x, y), or(≠(f(x), f(y)), =(x, y))))))";
      "surjective  =>  fn((A, B, f, g), and(→(A, B)(f), →(B, A)(g),\n\
      \                 sub(B, fn(y, =(f(g(y)), y)))))";
      "iso         =>  fn((A, B, f, g), and(surjective(A, B, f, g), surjective(B, A, g, f)))" ]
  and doubled = "double => fn(x, x(*, 2))\nhalf => fn(x, x(/, 2))\nEven => fn(x, and(Number(x), =(mod(x,2),0)))" in
  List.iter quoted between;
  List.iter (holds ~defs:doubled)
    [ "injective(Integer, Integer, double)         =  true"; "surjective(Integer, Even, double, half)     =  true";
      "iso(Integer, Even, double, half)            =  true";
      "iso({true, false}, {0, 1}, fn(b, if(b, 1, 0)), fn(n, =(n, 1)))  =  true" ];
  rejects "injective(Number, Number, fn(x, x(*, x)))   =  true" "f gives the same for both parts of tuple (1, -1)";
  rejects ~defs:doubled "surjective(Integer, Integer, double, half)  =  true"
    "g does not give a member of A for Number 1";
  let points = "Code  => fn(n, and(Integer(n), not(n(<, 0)), n(<, 1114112), or(n(<, 55296), n(>, 57343))))" in
  quoted points;
  holds ~defs:points "iso(Char, Code, code, char)  =  true";
  holds "proof(c => Char, =(char(code(c)), c))";
  let lists = "Lists  => ×(List(Number), List(Number))" in
  quoted lists;
  holds ~defs:(lists ^ "\n") "proof((xs, ys) => Lists, len(xs ++ ys) = (len(xs) + len(ys)))";
  holds "proof((a => Number, b => Number, c => Number), ([a, b] ++ [c]) = [a, b, c])";
  rejects ~defs:lists "proof((xs, ys) => Lists, (xs ++ ys) = (ys ++ xs))" "the law does not hold for tuple ([0], [1])";
  holds "proof(xs => List(Number), or(xs = [], ([head(xs)] ++ tail(xs)) = xs))";
  let rev = "rev  => fn(xs, if(xs = [], [], rev(tail(xs)) ++ [head(xs)]))" in
  quoted rev;
  holds ~defs:(rev ^ "\n") "proof((a => Number, b => Number, c => Number), rev([a, b, c]) = [c, b, a])";
  let numbers = "Numbers  => List(Number)" in
  quoted numbers;
  let defs = rev ^ "\n" ^ numbers ^ "\n" in
  holds ~defs "proof((xs => Numbers, ys => Numbers), rev(xs ++ ys) = (rev(ys) ++ rev(xs)))";
  holds ~defs "proof(xs => Numbers, len(rev(xs)) = len(xs))";
  holds ~defs "proof((k => Number, xs => Numbers), fold(+, 0, lmap(fn(x, k * x), xs)) = (k * fold(+, 0, xs)))";
  rejects ~defs "proof(xs => Numbers, rev(xs) = xs)" "the law does not hold for List [1, 2]";
  quoted "proof(xs => Numbers, rev(rev(xs)) = xs)";
  fails ~defs "proof(xs => Numbers, rev(rev(xs)) = xs)" "this proof has a gap: induction on xs";
  rejects "proof(x => Number, or(1(/, x) = 0, true))" "this proof has a gap";
  quoted "P => fn(x, 1(/, x) = 0)";
  rejects ~defs:"P => fn(x, 1(/, x) = 0)" "proof(x => Number, or(P(x), true))" "this proof has a gap";
  let natural = "Natural  => fn(n, and(Integer(n), not(n < 0)))" and sum_to = "sum_to   => fn(n, if(n = 0, 0, n + sum_to(n - 1)))" in
  let pow = "pow      => fn((x, n), if(n = 0, 1, x * pow(x, n - 1)))" in
  let cubes = "cubes  => fn(n, if(n = 0, 0, (n * n * n) + cubes(n - 1)))" in
  List.iter quoted [ natural; sum_to; pow; cubes ];
  let defs = String.concat "\n" [ natural; sum_to; pow; cubes; "" ] in
  holds ~defs "proof(n => Natural, (2 * sum_to(n)) = (n * (n + 1)))";
  holds ~defs "proof((x => Number, a => Natural, b => Natural), pow(x, a + b) = (pow(x, a) * pow(x, b)))";
  rejects ~defs "proof(n => Natural, (3 * sum_to(n)) = (n * (n + 1)))" "the law does not hold for Number 1";
  rejects ~defs "proof(n => Natural, cubes(n) = (sum_to(n) * sum_to(n)))"
    "this proof has a gap: induction on n: proven for n = 0, but not the step from n - 1 to n";
  let after = [ "proof(n => Natural, (2 * sum_to(n)) = (n * (n + 1)))"; "proof(n => Natural, cubes(n) = (sum_to(n) * sum_to(n)))" ] in
  List.iter quoted after;
  prints ~defs (Printf.sprintf "claim(%s, 1)" (String.concat ", " after)) "1";
  holds "proof(x => Number, or(true, 1(/, x) = 0))";
  holds "proof((n => Integer, k => Integer, n = ((2 * k) + 1)), not(mod(n * n, 2) = 0))";
  rejects "proof((n => Integer, n > 3), n > 4)" "the law does not hold for Number 4";
  holds "proof((x => Number, y => Number, x < y, y < x), false)";
  holds
    ~defs:
      (natural
       ^ "\nWord   => fn((a, n), fn(xs, and(List(a)(xs), len(xs) = n)))\n\
          plus   => fn((xs, ys), if(or(xs = [], ys = []), [],\n            [head(xs) + head(ys)] ++ plus(tail(xs), tail(ys))))")
    "proof(n => Natural, sub(×(Word(Number, n), Word(Number, n)),\n  fn((x, y), plus(x, y) = plus(y, x))))";
  holds ~defs
    "proof(n => Natural, \n  cubes(n) = (sum_to(n) * sum_to(n)), (2 * sum_to(n)) = (n * (n + 1)))";
  let far_type = "W  => fn(x, and(Number(x), ((x * x * x) - x) ≠ 1030200))" in
  quoted far_type;
  rejects ~defs:far_type "Number = W" "cannot decide whether two functions are equal";
  holds ~defs:(far_type ^ "\n") "proof((), Number ≠ W, 101)";
  rejects ~defs:far_type "proof((), Number ≠ W, 100)"
    "both functions give Boolean true for Number 100, so that does not show a difference";
  let three =
    "S        => diff(Number, {-1})\nNonZero  => diff(Number, {0})\nop       => fn((x, y), x + y + (x * y))\n\n\
     product  => proof((a => NonZero, b => NonZero), (a * b) ≠ 0)\n\
     closed   => proof((x => S, y => S), op(x, y) ≠ -1, product(x + 1, y + 1))"
  in
  quoted three;
  holds "proof((n => Integer, mod(n * n, 2) = 0),\n  mod(n, 2) = 0,\n  or(mod(n, 2) = 0, mod(n, 2) = 1))";
  holds "proof((n => Integer, n > 3), (2 * n) > 7)";
  rejects "proof((n => Integer, mod(n * n, 2) = 0), mod(n, 2) = 0)" "this proof has a gap";
  holds ~defs:(three ^ "\n") "proof((), Group(S, op, 0), closed)";
  rejects ~defs:three "proof((), Group(S, op, 0))" "this proof has a gap: the operation stays in the set";
  holds "proof((S, op, e) => Group, iso(S, S, inverse(S, op, e), inverse(S, op, e)))";
  (* The definitions in the spec, and what is built in. *)
  List.iter
    (fun more ->
      derived ~defs:(from (more @ [ doubled ]))
        "Z4 => {0, 1, 2, 3}\ntwice => fn(x, mod(x(*, 2), 4))\nturn => fn(x, mod(x(+, 3), 4))\n\
         [injective(Integer, Even, double), injective(Integer, {0}, double), injective(Z4, Z4, twice), \
         injective(Z4, Z4, turn), surjective(Integer, Even, double, half), surjective(Integer, Integer, double, half), \
         surjective(×(Number, Number), Number, fst, fn(y, (y, 0))), surjective(Z4, Z4, twice, id), \
         iso(Integer, Even, double, half), iso(Number, Number, double, half), iso(Number, Number, double, id), \
         iso({0, 1}, Z4, id, id), iso(Z4, Z4, turn, fn(x, mod(x(+, 1), 4)))] \
         = [true, false, false, true, true, false, true, false, true, true, false, false, true]")
    [ []; between ];
  let functor_ = {|Functor     =>  fn((C, D, F, fmap), and(Category(C), Category(D), functorial(C)(D)(F, fmap)))
functorial  =>  fn((Obj, Hom, comp, id), fn((Obj2, Hom2, comp2, id2), fn((F, fmap), and(
  sub(Obj, fn(a, has(Obj2, F(a)))),
  sub(×(Obj, Obj), fn((a, b), sub(Hom(a, b), fn(f, has(Hom2(F(a), F(b)), fmap(f)))))),
  sub(Obj, fn(a, =(fmap(id(a)), id2(F(a))))),
  sub(×(Obj, Obj, Obj), fn((a, b, c),
    sub(×(Hom(b, c), Hom(a, b)), fn((f, g), =(fmap(comp(f, g)), comp2(fmap(f), fmap(g)))))))))))|}
  and natural = {|NatTrans  =>  fn((C, D, F, G, η), and(
  Functor(C, D, fst(F), snd(F)), Functor(C, D, fst(G), snd(G)), natural(C)(D)(F)(G)(η)))
natural   =>  fn((Obj, Hom, comp, id), fn((Obj2, Hom2, comp2, id2), fn((F, fmap), fn((G, gmap), fn(η, and(
  sub(Obj, fn(a, has(Hom2(F(a), G(a)), η(a)))),
  sub(×(Obj, Obj), fn((a, b), sub(Hom(a, b), fn(f,
    =(comp2(η(b), fmap(f)), comp2(gmap(f), η(a)))))))))))))|}
  and monoids = "Add  =>  one_object(Number, +, 0)\nMul  =>  one_object(Number, *, 1)"
  and functors =
    from
      [ "same   =>  (fn(a, a), fn(f, f))"; "top    =>  (fn(a, 3), fn(f, f))";
        "Order  =>  ({1, 2, 3}, under, only, fn(a, ()))" ]
  in
  List.iter quoted [ functor_; natural; monoids; functors ];
  let defs = from [ orders; one; monoids; functors ] in
  holds ~defs "Functor(Add, Add, fn(a, a), fn(x, x(*, 3)))  =  true";
  holds ~defs "Functor(Mul, Mul, fn(a, a), fn(x, x(*, x)))  =  true";
  rejects ~defs "Functor(Add, Add, fn(a, a), fn(x, x(+, 3)))  =  true"
    "fmap does not keep the identity of tuple ()";
  holds ~defs "NatTrans(Order, Order, same, top, fn(a, ()))  =  true";
  rejects ~defs "NatTrans(Order, Order, top, same, fn(a, ()))  =  true"
    "η does not give a morphism for Number 1";
  List.iter
    (fun more ->
      derived ~defs:(from (more @ [ defs ]))
        "Down => (Order, Order, fn(a, 4(-, a)), fn(f, f))\nI => (Add, Add, same, same)\n\
         [Functor(Add, Add, fn(a, a), fn(x, x(*, 3))), Functor(Add, Add, fn(a, a), fn(x, x(+, 3))), \
         Functor(Mul, Mul, fn(a, a), fn(x, x(*, x))), Functor(Add, Add, fn(a, a), fn(x, x(*, x))), Functor(Down), \
         NatTrans(Order, Order, same, top, fn(a, ())), NatTrans(Order, Order, top, same, fn(a, ())), \
         NatTrans(Add, Add, same, same, fn(a, 7)), NatTrans(Add, Add, same, (fn(a, a), fn(x, x(*, 2))), fn(a, 7))] \
         = [true, false, true, false, false, true, false, true, false]")
    [ []; [ category; functor_; natural ] ];
  let types = "maybe  =>  (Maybe, fmap_Maybe)" in
  quoted types;
  holds "Category(Axm)  =  true";
  let with_maybe = String.concat "\n\n" [ maybe_type; maybe; "same   =>  (fn(a, a), fn(f, f))"; types ] in
  List.iter (holds ~defs:with_maybe)
    [ "Functor(Axm, Axm, Maybe, fmap_Maybe)             =  true";
      "Functor(Axm, Axm, fn(a, ×(a, a)), fn(f, fn((x, y), (f(x), f(y)))))  =  true";
      "Functor(Axm, Axm, fn(a, →(Number, a)), fn(f, fn(g, .(f, g))))       =  true";
      "NatTrans(Axm, Axm, same, maybe, fn(a, just))                                    =  true" ];
  rejects ~defs:with_maybe "Functor(Axm, Axm, Maybe, fn(f, fn(m, nothing)))  =  true"
    "fmap does not keep the identity of Map map((0, true), (1, true))";
  rejects ~defs:with_maybe "NatTrans(Axm, Axm, same, maybe, fn(a, fn(x, if(Number(x), nothing, just(x)))))  =  true"
    "η is not natural for";
  let list = "fmap_List   =>  fn(f, fn(xs, lmap(f, xs)))" in
  quoted list;
  derived ~defs:list "fmap_List(succ)([1, 2]) = [2, 3]";
  let eta = "η  =>  fn(A, fn(xs, get(map(\n        ([],  nothing),\n        (_,   just(head(xs)))\n      ), xs)))" in
  quoted eta;
  let pair = "list  =>  (List, fmap_List)" in
  quoted pair;
  let defs = from [ with_maybe; ""; list; ""; pair; ""; eta ] in
  holds ~defs "Functor(Axm, Axm, List, fmap_List)             =  true";
  let recursive = "fmap_rec  => fn(f, fn(xs, if(xs = [], [], [f(head(xs))] ++ fmap_rec(f)(tail(xs)))))" in
  quoted recursive;
  holds ~defs:(recursive ^ "\n") "Functor(Axm, Axm, List, fmap_rec)  =  true";
  holds ~defs "NatTrans(Axm, Axm, list, maybe, η)             =  true";
  rejects ~defs "Functor(Axm, Axm, List, fn(f, fn(xs, [])))     =  true" "fmap does not keep the identity of";
  rejects ~defs "NatTrans(Axm, Axm, list, same, fn(a, head))    =  true" "η does not give a morphism for";
  derived ~defs:(from [ list; maybe; eta ])
    "[η(Number)(fmap_List(succ)([1, 2])), η(Number)(fmap_List(succ)([]))] = \
     [fmap_Maybe(succ)(η(Number)([1, 2])), fmap_Maybe(succ)(η(Number)([]))]";
  (* The opposite category, Hom functors and Yoneda *)
  let opposite = "opposite  =>  fn((Obj, Hom, comp, id),\n                (Obj, fn((a, b), Hom(b, a)), fn((f, g), comp(g, f)), id))"
  and homs =
    from
      [ "homfrom  =>  fn((C, a), let(((Obj, Hom, comp, id), C),\n               (fn(b, Hom(a, b)), fn(f, fn(g, comp(f, g))))))";
        "homto    =>  fn((C, r), let(((Obj, Hom, comp, id), C),\n               (fn(b, Hom(b, r)), fn(f, fn(g, comp(g, f))))))" ]
  and evs = "ev  =>  fn(x, fn(f, f(x)))"
  and monoid = from [ "keep  =>  fn((x, y), if(x = 0, y, x))"; "Keep  =>  one_object({0, 1, 2}, keep, 0)" ] in
  List.iter quoted [ opposite; homs; evs; monoid ];
  let defs = from [ sets; orders; one; "Order  =>  ({1, 2, 3}, under, only, fn(a, ()))"; opposite; homs; evs; monoid ] in
  List.iter (holds ~defs)
    [ "Category(opposite(FinSet))                      =  true";
      "Category(opposite(Order))                       =  true";
      "Category(opposite(Axm))                         =  true";
      "Functor(FinSet, opposite(opposite(FinSet)), fn(a, a), fn(f, f))  =  true";
      "let(((H, hmap), homfrom(FinSet, 2)), Functor(FinSet, Axm, H, hmap))              =  true";
      "let(((H, hmap), homto(FinSet, 2)), Functor(opposite(FinSet), Axm, H, hmap))      =  true";
      "let(((D, dmap), homto(Axm, Number)), Functor(opposite(Axm), Axm, D, dmap))       =  true";
      "proof((x => Number, f => →(Number, Number)), x(f) = ev(x)(f))";
      "NatTrans(Axm, Axm, homfrom(Axm, Number), Same, fn(R, ev(3)))   =  true";
      "proof(x => Number, ev(x)(id) = x)";
      "proof((x => Number, y => Number, ev(x)(id) = ev(y)(id)), x = y)";
      "let(((H, hmap), homfrom(Keep, ())),\n  NatTrans(Keep, Axm, (H, hmap), (H, hmap), fn(a, fn(x, keep(x, 1)))))   =  true";
      "let(((H, hmap), homfrom(Keep, ())),\n  NatTrans(Keep, Axm, (H, hmap), (H, hmap), fn(a, fn(x, keep(1, x)))))   =  false";
      "sub(→({0, 1, 2}, {0, 1, 2}), fn(η,\n  or(not(sub(×({0, 1, 2}, {0, 1, 2}), fn((m, x), η(keep(m, x)) = keep(m, η(x))))),\n     sub({0, 1, 2}, fn(x, η(x) = keep(x, η(0)))))))   =  true";
      "let(((H, hmap), homfrom(Keep, ())), Functor(Keep, Axm, H, hmap))     =  true";
      "let(((H, hmap), homfrom(Keep, ())), sub({0, 1, 2}, fn(m, hmap(m)(0) = m)))   =  true" ];
  derived ~defs "[keep(1, 2), keep(2, 1), keep(keep(1, 2), 0)] = [1, 2, 1]";
  (* Without opposite, Hom(-, r) is not a functor, and a transformation that
     does not treat all types alike is not natural. *)
  derived ~defs
    "let(((D, dmap), homto(FinSet, 2)), Functor(FinSet, Axm, D, dmap)) = false";
  derived ~defs
    "sub(→({0, 1, 2}, {0, 1, 2}), fn(η, or(not(sub(×({0, 1, 2}, {0, 1, 2}), fn((m, x), η(keep(m, x)) = keep(m, η(x))))), η(0) = 0))) = false";
  derived ~defs "[ev(2)(fn(x, x(*, 5))), 2(fn(x, x(*, 5))), ev([1, 2])(len)] = [10, 10, 2]";
  (* A fold reads a word *)
  let act = "act  =>  fn(op, fn((x, w), fold(op, x, w)))" in
  quoted act;
  rejects "2(fn((s, a), s / a), 0)" "division by zero";
  holds "10(foldl(fn((s, a), s - a)), 3, 2)       =  5";
  List.iter (holds ~defs:act)
    [ "proof((op => →(×(Number, Number), Number), x => Number), act(op)(x, []) = x)";
      "proof((op => →(×(Number, Number), Number), x => Number, u => List(Number), v => List(Number)),\n  act(op)(x, u ++ v) = act(op)(act(op)(x, u), v))";
      "proof((op => →(×(Number, Number), Number), x => Number, a => Number, b => Number),\n  x(foldl(op), a, b) = act(op)(x, [a, b]))" ];
  derived ~defs:act "[act(-)(10, [3, 2]), 10(-, 3, 2), act(fn((s, c), s + 1))(0, \"abc\"), act(+)(7, [])] = [5, 5, 3, 7]";
  (* A set or a map as the op of a seed *)
  List.iter holds
    [ "3(map(_ => 7))     =  7"; "3({1, 3})          =  true"; "false({2})         =  false";
      "{1}(union)({2})    =  false" ];
  finish "spec"

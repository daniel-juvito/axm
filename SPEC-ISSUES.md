# Contradictions in SPEC.md

Places where the spec disagrees with itself. `SPEC-v0.md` is the original text; `SPEC.md` contains the decisions made since, with the files that its sections moved to (`CORE.md`, `CHECKER.md`, `LIBRARY.md`, `RATIONALE.md` and the end of `ROADMAP.md`). Numbers never change, so they can be cited.

"Now" is what the interpreter does until a decision is made; it is not a claim that this is the right reading.

## Decided

| # | Contradiction in `SPEC-v0.md` | Decision, now in `SPEC.md` |
|---|---|---|
| 1 | `effect(e, ok(())) = e` did not follow from the definition of `effect` | The first `err` wins; otherwise the last `ok` value that is not `()`. Sequencing a deferred effect gives a deferred effect, because associativity fails otherwise: `effect(err("a"), effect(defer(bad), e))` would run `bad` (section 13) |
| 2 | The `lmap` of section 12 made `naturals` of section 2 fail | `lmap` defers its tail (section 12) |
| 5 | `map(a, b)` meant both a function and a one-entry map | `fn(x, body)` writes a function, `map(...)` is data only (section 7) |
| 7 | Evaluation was eager, but branches of a match must not be | Map values are lazy and cached, keys are eager (sections 2 and 7) |
| 3 | `=(x,y,z)` was both "all the same" and a pairwise fold | All the same. `=` is an exception to the fold rule (section 3) |
| 4 | `+(x) = x`, but `.(+, neg)` was an arity error | Composition has no arity rule: `.(f, g)(x)` is valid exactly when `f(g(x))` is (sections 4 and 8). The old example `.(+, split(2))` became `.(cat, split(2))`, because `+` cannot add two lists |
| 6 | `Number = fn(x, true)` contained everything | `Number` is primitive (section 8) |
| 8 | Section 12 used a deferred value without `force` | A pure deferred value is forced when its value is needed; I/O never is (section 2) |
| 9 | `_` was "only for unification", but also a map key | `_` matches anything, wherever a pattern is written. It is not a value (section 5) |
| 10 | `async` claimed to run in parallel, `effect` is sequential | `effect` is sequential. Parallel effects get their own operation in Stage 5 (sections 13 and 18) |
| 11 | Every operator was a monoid, but `-` and `<` are not | `- / < > ≠` are binary functions, not operators (section 3) |
| 12 | `id` was both the identity function and "identity element of" | `id` is only `fn(x, x)`. The identity element is `op()` (sections 3, 10, 15 to 17) |
| 13 | Matching on a tag returned the handler without applying it | `match(handlers, r)` applies it. The error example, `fmap_Maybe` and `fmap_Effect` use it (sections 13 and 16) |
| 14 | The `split` formula had one list too many | The formula now agrees with the example (section 6) |
| 23 | `=` was in the table of monoids but is not associative | `=` is a relation: still variadic, `=()` is `true`, but `sum(=, xs)` is an error (sections 3, 5 and 15) |
| 17 | Type rules used `type(x)`, which does not exist | `x : T` means `T(x) = true`. Overloading and the type rules are stated with `x : A` (sections 3 and 8) |
| 18 | `Maybe(a) = map(nothing, (), just, a)` was called a type, but is not a map to Boolean | Every type is a predicate. That map lists the constructors; `Maybe`, `Either` and `Effect` are predicates defined with `match` (sections 8 and 13) |
| 24 | A type predicate could fail outside its domain instead of answering | Every type predicate is total: outside its domain it is `false`. `x : T` is exactly `T(x) = true`. For this, `and` and `or` stop evaluating at the deciding argument, and `Number`, `Tagged` and `List(a)` are primitive (sections 2, 8, 9 and 13) |
| 25 | A deferred effect was not an `Effect(a)` | `deferred` is the third constructor of `Effect(a)`. The predicate accepts it without looking inside (section 13) |
| 26 | `List` was both a type and a function from types to types | Only `List(a)` exists; the type of all lists is `List(Any)` (sections 7 and 8) |
| 27 | A finite set was called a type, but `{1, 2}(5)` is an error | A set is data. As a type it is written `map(1, true, 2, true, _, false)` (section 8). A module interface is a set, not a type (section 14). The first part is replaced by issue 32 |
| 16 | `Char` was defined with `Range`, which leaves out both ends; and `Range` used `>(a)`, although `>` takes exactly two arguments | `Range` still leaves out both ends, now written `fn(x, and(Number(x), <(a, x), <(x, b)))` (section 9). `Char` is a total predicate of its own (section 8), see 46 |
| 28 | The spec did not say how strict type checking is. `get` "requires a proof", but a proof of everything needs annotations, which the grammar does not have | Only a program that certainly fails is rejected. What may fail is a warning and still runs. No annotation syntax in Stage 2 (section 8) |
| 15 | `safe_div(10, 0)` was matched on `err`, but its definition demanded a proof that the divisor is not zero, so the call could never compile | `safe_div` returns `err` for a zero divisor. The proof is asked for by the operations themselves: `/`, `div`, `mod`, `divmod`, `head`, `tail` and `get`. Without a proof there is a warning (sections 8 and 13) |
| 30 | `Matrix(n,m)` used `shape`, which is not defined anywhere | A matrix is a list of `n` rows, each a `Vec(m)` (section 9) |
| 31 | `NonEmpty(T) = diff(T, cat())` took a type and a value, because `cat()` is the empty list | `NonEmpty(T) = diff(T, Empty)`, where `Empty` is the type of the empty list (section 9). `inter`, `union`, `diff` and `comp` work on types (section 8) |
| 32 | Issue 27 made a set data and not a type, so `<({1, 2}, Number)` and `inter(Number, {1, 2})` were errors | A set is read as `fn(x, has(S, x))` wherever a type is needed. Looking up a missing key is still an error. Its members must be values that `=` can compare: not functions, and not bare names (section 8) |
| 33 | The table in section 3 listed `=` on types as type equality, but `=(Vec(3), Vec(3))` was an error | `=` on two functions that are types is `sub` in both directions, and an error if that cannot be decided or if it is not proven that both are total. Maps are still compared by their contents, so that equal values can replace each other. `sub` opens types written with `defer`, coinductively (section 8) |
| 19 | A proposition was called a type, but `P = =(1(+)(1), 2)` is just `true`, so `get(P, proof(P))` looked something up in a Boolean. `proof(P) = ...` had the law on the right in section 3 and the evidence in section 10 | A law is a type, and "for all x in T" is `sub(T, law)`. `proof(x: T, law(x))` is rejected with a counterexample if there is one, passes only when proven (`T` is finite, or the law is in a decidable fragment, starting with linear arithmetic), and is rejected with a gap otherwise. Samples never prove anything. Laws with several variables are about tuples (section 10) |
| 20 | The chain `VectorSpace < Module < Field` said that every vector space is a field, and `Monoid(T,op)` had the members of `T` as its members | A structure is a tuple such as `(S, op, e)`, and `Monoid` is the type of those tuples. Being a Field is a condition on the scalars of a vector space (section 15) |
| 21 | `(Bool, or, and)` was marked as a Ring, but `or` has no inverse for `true` | `(Bool, xor, and)` is the example of a Ring, and `(Bool, or, and)` of a Semiring, which is new (section 15) |
| 34 | "No proofs, no operator" did not say what a function without proofs can do, and chains already worked for any function | An operator is an ordinary function. A plain call and a chain need no proof. `op(x, y, z)` is a fold only if the module that defines `op` claims `Semigroup(T, op) = true`; without the claim it stays an error, and a claim that is not proven is rejected (at first it was a warning). `op()` is `op` applied to `()` (section 3) |
| 35 | `max() = -∞`, but `-∞` is not a Number, so `max` broke the law it was the example for | `(Number, max)` is a semigroup and `max()` is an error. A separate type can add `-∞`; `Number` stays as it is (section 3) |
| 36 | `x(op)(y)` meant `op(x, y)`, but also a call of `x` if `x` is a function. So `A(×)(B)` was not a product, and `{1}(union)({2})` depended on whether the set has the key `union` | A call always wins. If `x` is a function or a map, `x(op)` is `get(x, op)`. `op(x, y)` is written in front for functions, types, sets, maps and effects (section 1) |
| 37 | `{1, 2}(5)` was an error (issues 27 and 32), so a set was not the predicate that it stands for | A map in which every value is `true` is a set, and answers `false` for what is not in it. Other maps, and maps with a bare name as a key, still need the key (section 8) |
| 38 | `Integer` was used in laws but was not a type of the language, so every program had to define it | `Integer` is built in, and means `fn(x, and(Number(x), =(mod(x,1), 0)))` (section 8) |
| 39 | `op()` was a plain call, so it was an error for every `op = fn((x, y), ...)`, and `sum` could not use a monoid that a program defines | A claim such as `Monoid(T, op, e) = true` makes `op()` give `e` (section 3), and `sum` accepts `op` (section 15) |
| 40 | `Category(Obj, Mor, .)` did not say from which object to which a morphism goes, `Functor` was placed under `Category` as if it were one, and `fmap(f)` was an error because `fmap` took two arguments | A category is `(Obj, Hom, comp, id)`. A functor is a morphism between categories. `fmap` takes one argument at a time (section 16) |
| 41 | The morphisms of axm's own category are functions, but there was no type of the functions from `A` to `B`, and `=` on two functions is an error, so no law about them could hold | `functions(A, B)`, also written `→`, is that type (section 10). Inside the laws of `Category`, `Functor` and `NatTrans`, morphisms of such a type are equal if they give equal results for every member of `A` (section 16) |
| 42 | “axm IS a Category” could not be claimed, because the objects would need a type of all types, which would contain itself | `Axm` is a built-in name for this category. Its objects are not a type, and only the claims `Category`, `Functor` and `NatTrans` can use them. A law about all types is proven with symbols in place of the types and functions (section 16) |
| 43 | `List` was called a functor and `head` a natural transformation, but neither could be proven, because lists have no longest length | Two lists made with `lmap` from the same unknown list are compared element by element, and `Functor(Axm, Axm, List, fmap_List)` is proven (section 16) |
| 44 | Section 15 said that a generic algorithm declares which structure it requires, but there was no way to do so: with `total = fn((S, op, e), fn(xs, fold(op, e, xs)))`, `total(Number, -, 0)` gave a result | `on(A, f)` is `f` restricted to `A` (section 6), so `on(Monoid, ...)` is an algorithm over monoids. `Monoid(List(T), cat, [])` is known to be true (section 15) |
| 45 | `solve` in section 15 was meant for any Field, but used `/`, which only takes Numbers. A structure `(S, op, e)` does not contain the inverses | `inverse(S, op, e)` gives them (section 15). They follow from the structure, because in a group every value has exactly one inverse |
| 46 | A Char was the number of its code point, so `'a' = 97` and `[72, 105]` was the String `"Hi"`. A list of small numbers could then not be told from text, and `log` and `show` had to choose one reading for both | Char is a kind of value of its own, isomorphic to the whole numbers 0..1114111 without the surrogates, and not equal to them (section 8). `code` and `char` are the two directions. `Char < Number` no longer holds |
| 47 | Section 14 had no way to use the names of a module without the module, except a binding `x = M(x)` for each | `open(M, x, y)` and `open(M)` were notation for those bindings. Issue 52 replaces them (section 14) |
| 48 | An error inside an imported file was reported there, and the call that caused it was not mentioned | The message starts with the last call in the program, and then gives the place in the module (section 14) |
| 49 | `=` meant three things: a definition, a claim and a comparison. A file was a list of lines, with `main` and the last lines as special cases, and could not take a parameter | A file is one expression. `=` only compares, `:` in a `let` gives a name its value, `claim` states what must hold, and a library ends in a map of its exports (sections 5, 7 and 14) |
| 50 | A bare name as a key, or as the one argument of a map, was the name itself: `M(double)`. So in `let(m: map(k: 1, "x": 2), f: fn(k, m(k)), f("x"))` the parameter `k` was passed over without a message, and the answer was 1 | A bare name is always a variable. A key that is a text has quotes, `M("double")`, and `export(x, y)` writes each name of a library once. There is no separate kind of value for names, so `ok(true)` is the set `{"ok"}`, and a set of texts is a type (sections 3, 7 and 14) |
| 51 | A library was a map, and a map in which every value is `true` is a set. So a misspelled name of a library that exports only `true` gave `false` and no error, and `union` could join two libraries by accident | `export(x, y)` gives a Theory, a kind of value of its own, which is not equal to a map with the same contents. A name that it does not export is always an error. The name is not "module", because `Module` is a structure of algebra (section 14) |
| 52 | `import("m")` was a value and `import(path)` an effect, and `open(M)` took names that the file did not show. A new version of a library could then replace a name in a program | `import("m": M(f, g), body)` names files, lists what it takes, and is a `let`. `open(path)` is always the effect (section 14) |
| 53 | A program could not write a function that works like `if` or `and`, because all arguments of a function were evaluated first | A parameter written `defer(x)` waits until `x` is used. `if` stays a special form (section 2) |
| 22 | `filter` was eager beside a lazy `lmap` | `filter` defers its tail (section 12) |

All Stage 1 contradictions found so far are decided. The rest belong to later stages.

## Later stages

**29. A strict mode.** Rejecting everything that is not proven would need annotation syntax. It is not part of Stage 2; if it is ever wanted, it is a separate decision. *(Undecided)*

## Gaps in the original spec

The spec was silent on these. All but N6 are now in `SPEC.md`.

| | Decision | Section |
|---|---|---|
| N1 | Numbers are exact fractions | 8 |
| N2 | Division is Euclidean: `mod` is never negative | 6 |
| N3 | A repeated key in one `map(...)` is an error, even with equal values | 7 |
| N4 | `union` and `inter` keep the left value. Boolean answers are joined with `or` and `and` | 3, 8 |
| N5 | I/O effects are never cached; only pure values are. This includes `open`, which reads the file again | 2, 13 |
| N6 | The REPL prints at most 100 newly computed elements of a list. This is not part of the language | - |
| N7 | An argument list is a tuple: `f(a, b)` is `f((a, b))` and `f()` is `f(())` | 1 |
| N8 | Operators do not accept a list in place of arguments. `sum` is defined with `fold` | 12, 15 |
| N9 | Comparing two different functions is an error | 5 |

**Known limit.** The built-in `sum` checks that its operator is a monoid. The definition in section 15 cannot check that by itself, because `=()` is `true` and not an error. A program that binds its own `sum` to that definition gets `false` from `sum(=, [2, 2, 2])` until Stage 2 or later checks the requirement.

**Total, except for lists without an end.** `List(a)` answers `false` at the first element that is not an `a`. If there is none and the list is infinite, it never answers.

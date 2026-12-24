# Contradictions in SPEC.md

Places where the spec disagrees with itself. `SPEC-v0.md` is the original text; `SPEC.md` contains the decisions made since. Numbers never change, so they can be cited.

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
| 9 | `_` was "only for unification", but also a map key | `_` matches anything, wherever a pattern is written (section 5) |
| 10 | `async` claimed to run in parallel, `effect` is sequential | `effect` is sequential. Parallel effects get their own operation in Stage 5 (sections 13 and 18) |
| 11 | Every operator was a monoid, but `-` and `<` are not | `- / < > ≠` are binary functions, not operators (section 3) |
| 12 | `id` was both the identity function and "identity element of" | `id` is only `fn(x, x)`. The identity element is `op()` (sections 3, 10, 15 to 17) |
| 13 | Matching on a tag returned the handler without applying it | `match(handlers, r)` applies it. The error example, `fmap_Maybe` and `fmap_Effect` use it (sections 13 and 16) |
| 14 | The `split` formula had one list too many | The formula now agrees with the example (section 6) |
| 23 | `=` was in the table of monoids but is not associative | `=` is a relation: still variadic, `=()` is still `_`, but `sum(=, xs)` is an error (sections 3, 5 and 15) |
| 17 | Type rules used `type(x)`, which does not exist | `x : T` means `T(x) = true`. Overloading and the type rules are stated with `x : A` (sections 3 and 8) |
| 18 | `Maybe(a) = map(nothing, (), just, a)` was called a type, but is not a map to Boolean | Every type is a predicate. That map lists the constructors; `Maybe`, `Either` and `Effect` are predicates defined with `match` (sections 8 and 13) |
| 24 | A type predicate could fail outside its domain instead of answering | Every type predicate is total: outside its domain it is `false`. `x : T` is exactly `T(x) = true`. For this, `and` and `or` stop evaluating at the deciding argument, and `Number`, `Tagged` and `List(a)` are primitive (sections 2, 8, 9 and 13) |
| 25 | A deferred effect was not an `Effect(a)` | `deferred` is the third constructor of `Effect(a)`. The predicate accepts it without looking inside (section 13) |
| 26 | `List` was both a type and a function from types to types | Only `List(a)` exists; the type of all lists is `List(Any)` (sections 7 and 8) |
| 27 | A finite set was called a type, but `{1, 2}(5)` is an error | A set is data. As a type it is written `map(1, true, 2, true, _, false)` (section 8). A module interface is a set, not a type (section 14). The first part is replaced by issue 32 |
| 16 | `Char` was defined with `Range`, which leaves out both ends; and `Range` used `>(a)`, although `>` takes exactly two arguments | `Range` still leaves out both ends, now written `fn(x, and(Number(x), <(a, x), <(x, b)))` (section 9). `Char` is a total predicate of its own, without surrogates (section 8) |
| 28 | The spec did not say how strict type checking is. `get` "requires a proof", but a proof of everything needs annotations, which the grammar does not have | Only a program that certainly fails is rejected. What may fail is a warning and still runs. No annotation syntax in Stage 2 (section 8) |
| 15 | `safe_div(10, 0)` was matched on `err`, but its definition demanded a proof that the divisor is not zero, so the call could never compile | `safe_div` returns `err` for a zero divisor. The proof is asked for by the operations themselves: `/`, `div`, `mod`, `divmod`, `head`, `tail` and `get`. Without a proof there is a warning (sections 8 and 13) |
| 30 | `Matrix(n,m)` used `shape`, which is not defined anywhere | A matrix is a list of `n` rows, each a `Vec(m)` (section 9) |
| 31 | `NonEmpty(T) = diff(T, cat())` took a type and a value, because `cat()` is the empty list | `NonEmpty(T) = diff(T, Empty)`, where `Empty` is the type of the empty list (section 9). `inter`, `union`, `diff` and `comp` work on types (section 8) |
| 32 | Issue 27 made a set data and not a type, so `<({1, 2}, Number)` and `inter(Number, {1, 2})` were errors | A set is read as `fn(x, has(S, x))` wherever a type is needed. Looking up a missing key is still an error. Its members must be values that `=` can compare: not functions, and not bare names (section 8) |
| 33 | The table in section 3 listed `=` on types as type equality, but `=(Vec(3), Vec(3))` was an error | `=` on two functions that are types is `sub` in both directions, and an error if that cannot be decided or if one of them is found not to be total. Maps are still compared by their contents, so that equal values can replace each other. `sub` opens types written with `defer`, coinductively (section 8) |
| 22 | `filter` was eager beside a lazy `lmap` | `filter` defers its tail (section 12) |

All Stage 1 contradictions found so far are decided. The rest belong to later stages.

## Later stages

**19. Propositions (section 10).** `P = =(1(+)(1), 2)` evaluates to `true`, so `get(P, proof(P))` is a lookup in a Boolean, not in a type. *(Stage 4)*

**20. Module and VectorSpace (section 15).** The chain `VectorSpace < Module < Field` says every vector space is a field. The definitions above it do not, and the spec's own `Vec2` example is not a field. *(Stage 4)*

**21. `(Bool, or, and)` is marked as a Ring (section 15).** A Ring needs `(T, +)` to be an Abelian Group, but `or` has no inverse for `true`. Exclusive or would work. *(Stage 4)*

**29. A strict mode.** Rejecting everything that is not proven would need annotation syntax. It is not part of Stage 2; if it is ever wanted, it is a separate decision. *(Undecided)*

## Gaps in the original spec

The spec was silent on these. All but N6 are now in `SPEC.md`.

| | Decision | Section |
|---|---|---|
| N1 | Numbers are exact fractions | 8 |
| N2 | Division is Euclidean: `mod` is never negative | 6 |
| N3 | A repeated key in one `map(...)` is an error, even with equal values | 7 |
| N4 | `union` and `inter` keep the left value. Boolean answers are joined with `or` and `and`, except under a bare name | 3, 8 |
| N5 | I/O effects are never cached; only pure values are. This includes a dynamic `import`, which reads the file again | 2, 13 |
| N6 | The REPL prints at most 100 newly computed elements of a list. This is not part of the language | - |
| N7 | An argument list is a tuple: `f(a, b)` is `f((a, b))` and `f()` is `f(())` | 1 |
| N8 | Operators do not accept a list in place of arguments. `sum` is defined with `fold` | 12, 15 |
| N9 | Comparing two different functions is an error | 5 |

**Known limit.** The built-in `sum` checks that its operator is a monoid. The definition in section 15 cannot check that by itself, because `=()` is `_` and not an error. A program that binds its own `sum` to that definition gets `false` from `sum(=, [2, 2, 2])` until Stage 2 or later checks the requirement.

**Total, except for lists without an end.** `List(a)` answers `false` at the first element that is not an `a`. If there is none and the list is infinite, it never answers.

## Never added to the spec

After the final spec was written, the last exchange in the source chat raised gradual proving: ordinary functions need no proof, and proving a structure unlocks its properties. The reply offered to add it, and the chat ended there. It fits badly with section 3's "No proofs, no operator", so it needs a decision before Stage 4.

In Stage 1 no proofs exist, so any two-argument function can be used in a chain, such as `1(max)(3)(max)(2)`. `max()` and `max(1, 3, 2)` are errors.

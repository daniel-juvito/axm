# Roadmap

## Core v1 (December 2026)

Main is now the small core of [CORE.md](CORE.md): `fn`, tuples and `defer`, the atoms of [AXIOMS.md](AXIOMS.md), and a kernel of about 510 lines that checks proofs by evaluating them on unknowns. The trusted OCaml is about 980 lines; before, all 19,500 lines were. The old implementation, with everything below, is on the branch `v0`.

- [x] Evaluator, trusted operations, and the prelude in axm
- [x] Derived Number, Char, Bool and maps (`lib/derived/`), compared with the fast forms in CI
- [x] Kernel rules 1 to 7 (CORE.md section 4)
- [x] Laws about the 2-adic valuation, checked by the kernel (`examples/valuation.axm`)
- [x] Kernel rule 6: induction on a whole measure ≥ 0 or a lexicographic tuple, and stop Theorems `R(f(x))`, so that proofs are total
- [x] A library of natural numbers (`lib/nat.axm`): `mul`, powers `powk`, and inequalities, with their laws proved. Its stop Theorems use `NatQ`, which costs the kernel two cases for each call that is not opened, not three
- [x] Exact Growth and its corollaries as in the Lean file, with the upper bound `2^L · iter · m^O ≤ n · (3m + 1)^O` and `iter · 2^L ≤ n · 4^O` (`examples/exact_growth.axm`). Not yet: when the upper bound is reached (`cor2_upper_eq_iff`)
- [x] Kernel rule 3: products of unknowns, `1/x`, and every contradiction between linear inequalities, found by a search that is not trusted (`lib/farkas.ml`). A search for false claims runs in CI (`test/fuzz_kernel.ml`)
- [ ] Rule 6 for lists and other data: induction on the `given` (a list can be infinite, since it is lazy)
- [x] Structures (`lib/structures.axm`): `Semigroup`, `Monoid`, `Group`, `Abelian`, `Semiring`, `Ring`, `Field`, `Module`, `Action`, `Hom`, `Iso`, `Equivalence` and `Order` as laws of a tuple. Proved: numbers with `+` and `*` as a field, whole numbers as a ring, natural numbers as a semiring, `max` and `min`, the plane as a space over the numbers, Bool as a field and pairs of it as a space over that field, and whole numbers modulo `n` with `+` for every `n > 0`
- [x] Unknown functions, and laws as Theorems that are given (rule 5): theorems about every group at once, such as `cancel` of `lib/group.axm`, used for whole numbers, for a quotient, and for the numbers modulo `n` for every `n`
- [x] Groups and quotients (`lib/group.axm`, `lib/quotient.axm`, `lib/finite.axm`), for one structure at a time: subgroups, cosets, normal subgroups, actions, orbits, counting, and quotients as a set with a relation. Proved: whole numbers modulo 12 as a group and a ring up to that relation, and its isomorphism to the remainders 0 .. 11; by looking at every member, the symmetries of a triangle and their quotient by the turns
- [ ] What groups and quotients still need: a quotient of a group that is not known; Lagrange and orbit-stabilizer for every finite group (induction on lists); and, now that the kernel has products, fractions as pairs of whole numbers, and `*` on whole numbers modulo `n`
- [ ] `lib/nat.axm` and `examples/exact_growth.axm` with `*` instead of `mul`, which needs fewer lemmas
- [x] Real numbers (`lib/real.axm`, `examples/real.axm`): functions from an accuracy to a fraction, with sums, products, `1/x`, limits, square roots and comparisons. Proved for all fractions: each result is as exact as is asked for, `√q · √q` and `q` are the same real number, and `√q` is a real number. No axioms
- [x] Laws of every real number: sums and products of real numbers are real numbers, and commutative up to `Same`; sums are associative, and `Same` is an equivalence that sums respect
- [x] The real numbers are an ordered commutative ring up to `Same` (`lib/real_laws.axm`, the `real_laws` of `v0`): products respect `Same`, are associative and distribute over sums, and `Le` is a total order that sums and products respect. No change to the kernel
- [x] The real numbers are an ordered field up to `Same` (`lib/real_inverse.axm`): a real number that an accuracy shows not to be 0 has an inverse, and only one
- [x] Every real number that is not negative is the square of exactly one real number that is not negative, `sqrt` of it (`lib/real_sqrt.axm`), and `sqrt` respects `Same`
- [x] Least upper bounds and limits (`lib/real_complete.axm`). Real numbers X(n) that are at most n + m from X(m), for all n and m, have exactly one limit. Real numbers have a least upper bound when a function says of each fraction if it is an upper bound, and gives a greater member where it is not
- [ ] The least upper bound of every bounded set, which `v0` has as `complete`. There the question if q is an upper bound, which is about all members, is itself a function to Bool, and the core has no such function. Also not there: a function that only says yes or no, without a greater member. A proof can be given that law, but the kernel cannot use a Theorem in its place yet, because the law is given a law itself
- [x] π is a real number (`lib/series.axm`, `lib/pi.axm`): twice the place between 1 and 2 where the sums of cos change sign. That they fall there is proved from the series, so the formulas for `sin(x + y)` and `cos(x + y)` of `v0` are not needed. No change to the kernel
- [x] `sin` and `cos` as functions on every real number (`lib/real_sin.axm`). No change to the kernel
- [x] `cos(π / 2) = 0` up to `Same` (`lib/cos_pi.axm`). No change to the kernel
- [x] `exp` as a function on every real number (`lib/real_exp.axm`, on `lib/series.axm`). No change to the kernel
- [ ] Port the other libraries of `v0`: `exp(x + y) = exp(x) · exp(y)`, and the formulas for sums of `sin` and `cos`
- [ ] The REPL
- [ ] axm built in axm: the parser and the desugaring in axm, and proofs of the laws of the fast forms

The stages below describe the `v0` implementation.

The five stages come from section 18 of the spec, which is at the end of this file with its time estimates and deliverables. The parts above it track progress.

## Stage 1 — Core Interpreter (done)

- [x] Calling convention: a seed, `x(op, a, b)` = `op(x, a, b)` with the rule of D16, and `x(op)` = `op(x)` (D21)
- [x] Variadic monoid operators with built-in identity
- [x] Immutable bindings, topological evaluation order
- [x] Maps as the one data structure
- [x] Pattern matching via `get` with `_` wildcard
- [x] Composition `.` and `..`
- [x] Recursion via `fix` and `defer`
- [x] Parameters written `defer(x)`, whose arguments are computed when they are used
- [x] Effect monoid — `ok`, `err`, `deferred`
- [x] Basic I/O via named deferred effects
- [x] Module system — `export`, Theory, `import`, `open`, filesystem
- [x] REPL and file execution

Limits of this stage:

- Mistakes in types are reported when the code runs, unless the Stage 2 checker finds them first. Unbound names and missing static imports are reported before anything runs.
- Effects run one at a time. An effect loop runs in constant stack space and constant memory, unless work is left to do after the recursive call, as in `effect(defer(loop(n)), step)`.
- A million calls may wait for another call, as in `n(+, sum_to(pred(n)))`. Calls in tail position do not wait. Recursion through a built-in function, an entry of a map or a deferred value may nest 10,000 deep.

No contradiction known so far stands in the way of Stage 2. The open ones in `SPEC-ISSUES.md` belong to Stages 3 and 4.

## Stage 2 — Type Checker

- [x] Basic type inference — resolve types of expressions
- [x] The content of a deferred `Effect(a)`
- [x] Monoid operator domain checking
- [x] Arity checking for calls, composed or not
- [x] Overloading dispatch by domain type
- [x] `String < List(Any)`, `Integer < Number` subtyping
- [x] `get` domain proof — simple cases (literal keys)
- [x] Module interface checking
- [x] Tagged union dispatch — `ok`, `err`, `deferred`
- [x] Type error messages

Limits of this stage:

- Only certain failures are rejected (issue 28 in `SPEC-ISSUES.md`). Nothing is said about values the checker knows nothing about.
- Exact values are followed for a limited number of steps: 2,000 cells of a list, 300 steps of an effect, 40 nested calls, and less when the whole program takes much work. After that a loop is followed with approximate values, and errors are reported as warnings, because the program might never get there. Stage 3 proves for some recursion that it ends. An effect loop that leaves more to do after every round, as in `effect(defer(loop(n)), step)`, is too long to follow, and a warning says so.
- A module imported at run time, `open(path)`, is not checked.
- `sub` and `<` prove what follows from the definitions of the types. Anything else needs a witness, or is an error.

## Stage 3 — Dependent Types

- [x] Types that depend on values — `Vec(n)`, `Matrix(n,m)`, `Range(a,b)` — compared by `sub` and `<`
- [x] `get` domain proof
- [x] Proof that a divisor is not zero, and that the list given to `head` and `tail` is not empty
- [x] Type-level computation — types are functions, so they are computed like any value: `=(Vec(1(+, 2)), Vec(3))`; recursive types in `sub`
- [x] Termination checking for `fix` — structural recursion, and numbers that go down or up to a bound
- [x] Refinement types — `inter(Number, Positive)`, and `union`, `diff` and `comp` on types
- [x] Finite sets as types, on either side of `sub` and `<` (issue 32)

What is not proven is a warning, or an error if it is a law (section 8 of the spec). Limits so far:

- Proofs come from conditions on one value: its bounds, whether it is whole, a few numbers it cannot be, and the length of a list. A condition that compares two unknown values, such as `a(<, b)`, proves nothing.
- Recursion is proven to end from the arguments of direct calls. A bound that is itself an unknown argument, as in counting `i` up to `n`, recursion into the elements of a nested list, and a function that is passed on and called elsewhere are not covered. Nothing is said about recursion that is not proven to end.
- A module imported at run time is not checked, and neither is a condition on a value that comes from it.

## Stage 4 — Proof Checker

- [x] `product(A, B, ...)`, the type of tuples, also written `×`
- [x] `proof(x: T, law(x))` — rejected with a counterexample or a gap, passed when proven (issue 19 in `SPEC-ISSUES.md`)
- [x] A law that contradicts a claim next to it is rejected (issue 51)
- [x] Claims about the parameters of a function that no value makes true together give a warning, also texts and a `claim` inside another (issue 51)
- [x] Proof by checking every member of a finite type
- [x] Proof of equations between polynomials, such as distributivity on `Number`
- [x] Proof by linear arithmetic on `Number`, such as `Semigroup(Number, max)`
- [x] Proof by linear arithmetic on whole numbers, with `div` and `mod` by a constant
- [x] Proofs about a type with numbers and a few other values, such as `union(Number, {(Inf)})`
- [x] `Integer`, a built-in type
- [x] User-defined operators are ordinary functions: `op(x, y, z)` is a fold in the body of `claim(Semigroup(T, op), ...)`, and an error without the claim
- [x] Structures with one operation — Magma, Semigroup, Monoid, Group, Abelian
- [x] Inverses: an equation is solved, such as `x + y = 0`
- [x] Structures with two operations — Semiring, Ring, Field
- [x] Module and VectorSpace
- [x] `op()` is the identity that a claim gives, and `sum` accepts every function that is claimed to be a monoid
- [x] `on(A, f)`, a function restricted to a type, so that a generic algorithm says which structures it works over
- [x] `inverse(S, op, e)`, the inverses of a group, and algorithms over any Field
- [x] Laws about all semigroups, monoids and groups at once
- [x] Laws about all semirings, rings and fields at once
- [x] Category, Functor and NatTrans, proven if there are finitely many objects
- [x] `functions(A, B)`, the type of the functions from `A` to `B`, also written `→`, whose members are equal as morphisms if they give equal results
- [x] `Axm`, axm itself as a category, with laws about all types and functions proven with symbols
- [x] `List` and `Maybe` as functors, `head` as a natural transformation
- [x] `injective(A, B, f)`, `surjective(A, B, f, g)` and `iso(A, B, f, g)`, where `g` is given as a witness
- [x] `Equivalence(S, r)`, that a relation is reflexive, symmetric and transitive
- [x] Quotient types `S / r`, with `class` and `lift` (issue 27)
- [x] Laws about the members of a quotient: `modulo(12)` is proven to be a ring, `examples/lib/quotient.axm`
- [x] What follows from equations between products: fractions as pairs with `a * d = b * c` are proven to be a field
- [x] `size(S)`, how many members a finite set has, also of classes. `index`, `lagrange` and `orbit_stabilizer` in `examples/lib/quotient.axm` count for one group
- [x] `code` and `char` undo each other, so that `Char` is proven to be isomorphic to its code points
- [x] Laws about lists with unknown elements or of unknown length, without induction
- [x] A law that fails for some values is not proven, also where the failing part does not matter for the answer
- [x] Proof by induction on a whole number with a lower bound, tried by `proof` on its own
- [x] Proof by induction on a list, such as for functors with a recursive `fmap`
- [x] A proven law can be used by the laws after it
- [x] Steps in a proof (issue 52)
- [x] For all inside for all: laws about lists of `n` elements for every `n`, such as `Metric(Word(Char, n), hamming)`
- [x] `proof(assumption, claim, steps)`, which gives a `Theorem` that other proofs can use (issue 91)
- [x] One value as the step that proves `f ≠ g` (issue 91)
- [x] A claimed law that is not proven is rejected, as if it does not compile, and theorems of the program help its claims (issue 99)
- [x] `assumption(conditions, claim)`: a `Theorem` that nothing proves, with a warning, and `assumptions(thm)`, which lists what a theorem needs. Written in a `claim`, it lets `op(1, 2, 3)` fold on what is assumed
- [x] A library of theorems, `examples/lib/theorems.axm`, apart from what is taken as true, which section 10 of the spec lists (issue 98)
- [ ] A small kernel that checks every proof again (issue 91). In the tests, it checks the arithmetic, and it runs laws about numbers, tuples, lists, finite sets, maps, functions, quotients, all structures of a kind (such as every group) and all types, also with induction and with theorems that it checked before. It follows 99% of what counts as proven in the tests. `axm check` uses it too, and warns about a proof that it cannot follow. Once axm is released, such a proof is rejected, so the kernel first has to follow the ones that are left

## Stage 5 — Production Runtime

- [ ] Compiler to native code or WASM
- [ ] Concurrent scheduler, with a separate operation for running effects in parallel
- [ ] Performance optimization — lazy thunks, map internals
- [ ] Standard library — Math, List, String, Effect, IO, and `sort` over any order
- [ ] Package manager — modules, versioning, dependencies
- [ ] Tooling — formatter, LSP, debugger

## Using axm for axm

Pieces written in axm itself. They do not belong to one stage.

- [x] A small library in axm, `examples/lib/prelude.axm`, with helpers for lists, `Maybe`, text and structures. The checker proves its laws, such as that `List` is a functor. `sort` comes later (Stage 5).
- [x] A library for subgroups, cosets, actions and orbits, `examples/lib/group.axm`, that works over every group. Quotient groups are in `examples/lib/quotient.axm`.
- [x] Graphs and combinatorics (issue 46): `examples/lib/graph.axm`, `matrix.axm` and `combinatorics.axm`. Formal power series are in `examples/lib/series.axm`, over any ring. Their laws are proven for polynomials with a few coefficients, not for infinite series, which `=` cannot decide.
- [x] Distances, `examples/lib/metric.axm`: `Metric(S, d)`, and `nearest` and `ball` for every metric. The laws are proven for numbers, Chars, pairs of numbers, finite sets, and with `hamming` for all texts of one length, whatever the length is. The distance in a finite graph is one of them, with `Inf` where there is no way.
- [x] Moving characters, `examples/lib/alphabet.axm`: `offset` along Unicode and `rotate` around in an alphabet. For the ten digits it is proven that the numbers modulo 10 act on them. For 24 or 26 letters it is proven that the whole numbers act on the places and that letters and places match one to one, but `Action` on the letters itself is not decided.
- [x] Hypercomplex numbers, `examples/lib/hypercomplex.axm`: one construction gives the complex, dual and split-complex numbers, the quaternions, the octonions and the sedenions, with their laws (issue 40). The complex numbers are proven to be a Field, through sums of squares (issue 29).
- [x] Exact derivatives, `examples/lib/derivative.axm`: `derivative(f)` for functions written for every ring, also applied twice, and `rational_derivative(f)` for functions that divide (issue 39). The rules for sums, products and quotients are proven for all rings or fields. The chain rule is proven for single functions only. `sin`, `exp` and limits wait for the real numbers.
- [x] Infinitesimals, `examples/lib/infinitesimal.axm`: the field of fractions of polynomials in ε, in a form where `=` is right, with its order, standard parts, and slopes that find corners and jumps (issue 41). It is proven that ε is less than every positive fraction, and that fractions keep their sums, products and order. That these numbers are a `Field` is tested, but not proven: that needs laws about the product and the common divisor of polynomials of any length. √ε and infinite series are not in it.
- [x] Plane geometry, `examples/lib/geometry.axm`: points, lines, circles, triangles, mirrors and turns, with squares of distances. Theorems about all points are proven as equations, among them Pythagoras, Thales, the Euler line and six of the points of the nine-point circle. Lengths, angles in degrees, and the points where a circle meets a line wait for the real numbers.
- [x] Quantum mechanics of qubits, `examples/lib/quantum.axm`: bra and ket as maps, inner products, the Pauli matrices and their commutators, exact probabilities, two qubits, the Bell state against the CHSH inequality, and no cloning. The inner product is a part of issue 45. The laws are proven for all states of one or two qubits. Not in it: the notation `<x|y>`, position and momentum, the uncertainty relation, and time evolution, which waits for the real numbers.
- [x] Linear equations, `examples/lib/linear.axm`: row reduction, rank and inverse over any field, the pseudo-inverse, least squares and the polynomial that fits points best. The four conditions of Penrose are tested on many matrices, but it is not proven that `pseudo_inverse` meets them for every matrix. For one fixed set of places it is proven that the best line has the smallest error, whatever is measured. The singular value decomposition waits for algebraic numbers (issue 85).
- [x] Square roots without rounding, `examples/lib/algebraic.axm`: the numbers `a + b√d` over any field that it made before, with their order, their own square roots, and fractions near them (the first stage of issue 85). The laws of a ring are proven for every fraction `d`. That the order is right is proven for `a + br` with a fraction `r`, because a proof cannot speak about `√2` itself. Not proven: that such a ring is a `Field`, because that needs `a² ≠ db²`, so `mat_inverse` does not take it yet. Next: roots of any polynomial, and then the singular value decomposition.
- [x] The exact part of string theory, `examples/string_theory.axm`: 26 and 10 dimensions, the number of states at each level, and the Jacobi identity of the Virasoro algebra. What comes from physics is listed there as an assumption.
- [x] Real numbers as functions from an accuracy to a fraction, `examples/lib/real.axm`: sums, products, `1/x`, square roots and limits, as exact as is asked for (issue 35). It is proven for all fractions that each result is near enough, and the type `Real` in `examples/lib/real_laws.axm`, a quotient of these functions, has sums that meet the laws of an Abelian group, and products that meet the laws of a commutative ring, and an order that fits them, as theorems. Every number other than 0 has an inverse, `examples/lib/real_inverse.axm`. Every number that is not below 0 is the square of its root, `examples/lib/real_sqrt.axm`. Every bounded set has a least upper bound, `examples/lib/real_complete.axm`, so `Real` is a complete ordered field. The exponential function gives a real number for each real number, `examples/lib/real_exp.axm`, and `exp(x + y) = exp(x) * exp(y)`, `examples/lib/exp_add.axm`. `sin` and `cos` give real numbers too, `examples/lib/real_sin.axm`, and `sin(x + y)` and `cos(x + y)` are what they should be, `examples/lib/sin_add.axm`, and `sin(x)² + cos(x)² = 1`, `examples/lib/sin_square.axm`, and `cos(1) ≥ 0`, `cos(2) ≤ 0` in `examples/lib/cos_signs.axm`, bounds on `sin` and `cos` over ranges in `examples/lib/trig_bounds.axm`, how fast `cos` falls between 1 and 2 in `examples/lib/slope.axm`, and one step of the bisection in `examples/lib/bisect.axm`. Next: `π`, as twice the zero of `cos` between 1 and 2. The real numbers are not made an axiom.
- [ ] Small programs with effects, such as Collatz with its results written to a file, or a summary of the output of `dune test`. They try out effects and strings.
- [ ] A small evaluator for arithmetic expressions. A full interpreter in axm that replaces the one in OCaml is not planned.
- [x] Exact probability and statistics, `examples/lib/statistics.axm`: finite distributions as lists of pairs (outcome, probability), expectation, variance, conditional probability, and the mean, variance and median of a list. Random sampling and continuous distributions are not in it.
- [x] Well-known distributions, `examples/lib/distributions.axm`: binomial, hypergeometric and geometric, and `permutation_test` in `statistics.axm` for whether two groups differ (issue 44). The geometric one has no last outcome, so it is a distribution up to a number of tries, or a list without an end. The normal and Poisson distributions and Student's t wait for the real numbers.

The programs live in `examples/`, and CI runs them, so that they keep working.

- [x] CI that runs `dune test` and every program in `examples/`
- [ ] Once the pieces above exist, `examples/` becomes material for the documentation: small programs, one for each feature, still run by CI

---

## 18. Implementation Roadmap

### Stage 1 — Core Interpreter
*~3-6 months, one developer. Delivers a working, usable language.*

**Scope:**
- Calling convention: a seed, `x(op, a, b)` = `op(x, a, b)` with the rule of D16, and `x(op)` = `op(x)` (D21)
- Infix `a op b`, and `a op b op c` for associative operators, relations, right actions, folds from the right and `×`
- Variadic monoid operators with built-in identity
- Immutable bindings, topological evaluation order
- Maps as the one data structure
- Pattern matching via `get` with `_` wildcard
- Composition `.` and `..`
- Recursion via `fix` and `defer`
- Effect monoid — `ok`, `err`, `deferred`
- Basic I/O via named deferred effects
- Module system — `export`, Theory, `import`, `open`
- REPL and file execution

**Not included:** type checking, proof verification

**Deliverable:** an interpreter in Haskell, OCaml, or Rust. Prototype axm programs run correctly.

---

### Stage 2 — Type Checker
*~6-12 months. Delivers compile-time safety.*

**Scope:**
- Basic type inference — resolve types of expressions
- The content of a deferred `Effect(a)`
- Monoid operator domain checking
- Arity checking for calls, composed or not
- Overloading dispatch by domain type
- `String < List(Any)`, `Integer < Number` subtyping
- `get` domain proof — simple cases (literal keys)
- Module interface checking
- Tagged union dispatch — `ok`, `err`, `deferred`
- Type error messages

**Not included:** dependent types, proof verification, algebraic structure checking

**Deliverable:** type-safe axm programs. Common errors caught at compile time.

---

### Stage 3 — Dependent Types
*~1-2 years. Delivers a serious type system.*

**Scope:**
- Types that depend on values — `Vec(n)`, `Matrix(n,m)`
- `get` requires compile-time domain proof
- `/`, `div`, `mod`, `head`, `tail` — proof that the divisor is not zero, that the list is not empty
- Type-level computation
- Termination checking for `fix` — structural recursion
- Refinement types — `inter(Number, Positive)`

**Not included:** full proof verification, algebraic structure checking

**Deliverable:** dependent types catch entire classes of runtime errors. Programs carry compile-time correctness guarantees.

---

### Stage 4 — Proof Checker
*~2-5 years. Delivers a proof assistant.*

**Scope:**
- `proof(x: T, law(x))` — finite types, polynomials, and linear arithmetic
- `op(x, y, z)` for ordinary functions that are claimed to be a semigroup
- Algebraic structures as tuples — Semigroup, Group, Semiring, Ring, Field, Module, VectorSpace
- `op()` and `sum` for ordinary functions that are claimed to be a monoid
- Generic algorithms over algebraic structures
- Category, Functor, NatTrans
- `injective`, `surjective` and `iso`, for functions between two sets

**Deliverable:** axm becomes a full proof assistant. Programs are provably correct by construction. Equivalent to a cleaner, more unified Lean.

---

### Stage 5 — Production Runtime
*~ongoing. Delivers a production-ready language.*

**Scope:**
- Compiler to native code or WASM
- Concurrent scheduler, with a separate operation for running effects in parallel
- Performance optimization — lazy thunks, map internals
- Standard library — Math, List, String, Effect, IO
- Package manager — modules, versioning, dependencies
- Tooling — formatter, LSP, debugger

---

### Pragmatic Path

A useful axm ships after Stage 2 — without dependent types or proof verification, but with:

```
✓  calling convention and chaining
✓  variadic monoid operators
✓  immutable bindings
✓  maps, sets, pattern matching
✓  composition
✓  effects, async, errors
✓  modules and import
✓  basic types and overloading
```

This is already a genuinely novel, expressive, safe language — unlike anything currently mainstream.

### Closest Existing Languages for Bootstrapping

| Language | Relevance |
|----------|-----------|
| Haskell | Closest in spirit — lazy, pure, typeclasses ≈ monoids |
| Lean | Closest to the full vision — proof assistant + programming |
| Agda | Dependent types, proof assistant |
| Idris | Dependent types + effects |

An axm Stage 1 interpreter could be prototyped as a Haskell DSL in weeks.

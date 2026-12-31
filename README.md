# axm

> *One axiom. Everything follows.*

axm ("axiom") is a small functional language derived from one question: what if `1` and `+` are both functions?

```
1(+, 2, 3)              -- 6
..(square, double)(3)   -- 18, given square and double

let(
  fact: fn(n, get(map(0: 1, _: n(*, fact(n(-, 1)))), n)),
  fact(5)               -- 120
)
```

This repository holds the spec, an interpreter and a type checker in OCaml. Stages 1 to 3 are done. Stage 4, the proof checker, has started: `proof(assumption, claim, steps)` proves laws about finite types, polynomials, linear arithmetic and lists, and finds proofs by induction on whole numbers and lists. A proven law can be used by the laws after it, and a proof can have steps. A law can be about lists of every length at once, such as `hamming` as a distance between texts of `n` characters. A proof gives a `Theorem`, a value that other proofs and files can use.

## Build and run

You need OCaml 4.14 or later, dune 3.0 or later, and zarith.

```
opam install dune zarith
dune build
dune test
sh test/examples.sh    # run every program in examples/

dune exec bin/main.exe                       # REPL
dune exec bin/main.exe examples/tour.axm     # check and run a file
dune exec bin/main.exe file.axm a b          # with the arguments a and b
dune exec bin/main.exe check examples/tour.axm    # only check it, with the kernel
dune exec bin/main.exe check --strict examples/tour.axm    # and fail if the kernel cannot follow a proof
```

`dune test` runs the groups of `test/test_check.ml` at the same time, one for each processor. To run only some of them, name them: `cd test && ../_build/default/test/test_check.exe laws steps`. CI runs the slow groups in a job of their own; they are listed in `.github/workflows/ci.yml`.

A file is checked before it runs. A program that certainly fails is rejected; code that may fail gives a warning and the program still runs. A division, `head` or `get` that is not proven safe is such a warning. A law that the program claims, such as `claim(Group(S, op, e))`, must be proven, by the checker or by a `proof` in the program. Otherwise the program is rejected.

`axm check` also gives everything that counts as proven to the kernel, a separate part that checks proofs. A proof that the kernel cannot follow yet is a warning, and with `axm check --strict` it is an error, so that CI can require that the kernel follows every proof. This takes longer, so running a file does not do it. `test/examples.sh` checks every library with `--strict`.

A file is one expression. Running it checks its claims and then looks at its value: an effect is run, a function is called with the arguments as a list of texts, and anything else is printed. A library ends in `export(x, y)`, which gives a Theory with those names. `examples/hello.axm` ends in an error on purpose, to show `err` stopping a sequence.

While the tests run, every law that the prover calls proven is tried with random members of its type, and one that is false for some value fails the tests. The output says, for each group, how many laws were tried, and how many had no value to try.

CI runs the build, the tests and the examples on every pull request and on every push to `main`. A new example that fails on purpose must be listed in `test/examples.sh`. `examples/lib/prelude.axm` is a small library, and `examples/prelude.axm` shows what it gives. In the same way `examples/lib/group.axm` has subgroups, cosets, actions and orbits, shown in `examples/group.axm`. `examples/lib/quotient.axm` has the numbers modulo `n` and quotient groups. `examples/clock.axm` shows them, and quotient types in general: the hours of a clock. `examples/fractions.axm` makes the field of the fractions from pairs of whole numbers. `examples/counting.axm` counts classes, cosets and orbits. `examples/lib/hypercomplex.axm` has the complex, dual and split-complex numbers, the quaternions, the octonions and the sedenions, and `examples/hypercomplex.axm` shows them.

`examples/theorem.axm` proves that an operation of its own makes a group, with a theorem as a step.

`examples/assumption.axm` assumes something that nobody has proven, and shows which theorems depend on it.

`examples/lib/theorems.axm` has theorems that are ready to use, each with its proof: about sums and reversed lists, sums from 1 to `n`, powers and factorials. A program that imports a function from it can use what is proven about that function. `examples/theorems.axm` proves other laws with them.

`examples/lib/combinatorics.axm` counts and lists choices, `examples/lib/graph.axm` searches finite graphs, and `examples/lib/matrix.axm` multiplies matrices over any semiring. `examples/combinatorics.axm` and `examples/graph.axm` show them.

`examples/lib/metric.axm` has distances between numbers, characters, texts of one length, points and the vertices of a graph, with `Metric(S, d)` for the laws of a distance, and a search for the nearest that works for all of them. `examples/metric.axm` shows it.

`examples/lib/alphabet.axm` moves characters: `offset(c, n)` along all of Unicode, and `rotate(alphabet)(c, n)` around in an alphabet, which is any text without a repeated character. The small and capital Latin letters, the digits and the Greek letters are ready to use. `examples/alphabet.axm` shows it.

`examples/lib/derivative.axm` computes exact derivatives with dual numbers, for functions that are written for every ring: `derivative(f)`, `rational_derivative(f)` for functions that also divide, and Newton's method. `examples/derivative.axm` shows it.

`examples/lib/infinitesimal.axm` has numbers with an ε that is more than 0 and less than every positive fraction, with exact sums, products, inverses and `<`. The slope of a function is then what its definition says, and corners such as that of `|x|` at 0, and jumps, are found. `examples/infinitesimal.axm` shows it. It is built on `examples/lib/polynomial.axm`, which has polynomials with division and the greatest common divisor.

`examples/lib/geometry.axm` has points, lines, circles, triangles and moves of the plane, all exact: midpoints, bisectors, tangents, the circle through three points, mirrors and turns. It works with squares of distances, because `Number` has no roots. `examples/geometry.axm` shows it, and proves theorems such as those of Pythagoras, Thales and Euler for all points.

`examples/lib/quantum.axm` has the quantum mechanics of qubits, with exact complex numbers: `ket(y)` and `bra(x)` as maps, `braket(x, y)` for `<x|y>`, the Pauli matrices, probabilities, and entangled pairs. States do not need length 1, so no roots are needed. `examples/quantum.axm` shows it, and proves for all states that `[X, Y] = 2iZ` and that a qubit cannot be copied.

`examples/lib/linear.axm` solves linear equations exactly: elimination, rank and inverse over any field, and over the numbers the pseudo-inverse and least squares, so that `fit(1, points)` is the best line through measurements. `examples/linear.axm` shows it, and proves for three measurements at fixed places that every other line has a larger error.

`examples/lib/algebraic.axm` has square roots without rounding. `adjoin(rationals, 2)` is the field of the numbers `a + b√2`, and `adjoin` works on its own results too, so that `√2 + √3` and `√(2 + √2)` are exact numbers that can be compared. `examples/algebraic.axm` shows it, finds the golden ratio among singular values, and proves that `√2` is not a fraction.

`examples/lib/series.axm` has formal power series, as lists of coefficients that may go on forever: products, `reciprocal`, `to_power`, infinite products, slopes and integrals, over the numbers or over any ring. `examples/series.axm` counts with them. `examples/string_theory.axm` builds on them: why strings need 26 or 10 dimensions, their numbers of states, and the Virasoro algebra. It says which parts are assumed from physics.

## Documents

| File | Contents |
|---|---|
| `CORE.md` | The rules of the language, on one page |
| `SPEC.md` | The language in full, sections 1 to 8 and 11 to 14 |
| `CHECKER.md` | What `axm check` answers, what needs a proof, and proofs (sections 9 and 10, and parts of 6, 8 and 12) |
| `LIBRARY.md` | Structures, laws, categories, and functions written in axm (sections 15 and 16, and parts of 12 and 13) |
| `RATIONALE.md` | Why axm is the way it is (section 17 and the origin) |
| `SPEC-v0.md` | The original spec, unchanged |
| `GRAMMAR.md` | The grammar the parser accepts, with decisions marked |
| `SPEC-ISSUES.md` | Contradictions in the spec, the decisions made, and what is still open |
| `ROADMAP.md` | The five stages and their status, with section 18 of the spec |

## Code

| Path | Contents |
|---|---|
| `lib/lexer.ml`, `lib/parser.ml`, `lib/ast.ml` | Source to syntax tree |
| `lib/value.ml`, `lib/eval.ml` | Values and the evaluator |
| `lib/effects.ml` | Suspended values and the loop that runs effects |
| `lib/builtins.ml` | Operators and functions |
| `lib/interp.ml` | Files, imports, static checks, REPL sessions |
| `lib/subtype.ml` | Proofs and witnesses for `sub` and `<` between types |
| `lib/poly.ml` | Polynomials, for laws about numbers |
| `lib/linear.ml` | Whether conditions on numbers can hold together |
| `lib/reason.ml` | Why conditions on numbers cannot hold, written down for the kernel |
| `lib/kernel.ml` | Checks those reasons, without any code of the prover |
| `lib/kernel_law.ml` | Runs a law for all values, and only leaves out a case for a reason that the kernel accepts |
| `lib/proven.ml` | Gives the kernel what counts as proven, for `axm check` and for the tests |
| `lib/structure.ml` | The laws of Semigroup, Group and the like, and claims about them |
| `lib/check.ml` | The checker: rejected, warned or passed |
| `lib/range.ml` | What the checker knows about a number |
| `lib/descent.ml` | Proof that recursion ends |
| `test/test_check.ml` | The checker's answers, compared with real runs |
| `test/test_spec.ml` | The examples in `SPEC.md`, as tests |
| `test/test_interp.ml` | Everything else |
| `test/trial.ml` | Tries random values for every law that counts as proven, while the other tests run |
| `test/records.ml` | Gives the kernel every such reason while the other tests run, and wrong ones that it must reject |
| `test/laws.ml` | Gives the kernel every law that counts as proven while the other tests run, and changed ones. Counts those that it cannot follow yet |
| `test/examples.sh` | Runs every program in `examples/` with the real binary, and checks `examples/lib/` |
| `examples/lib/real.axm` | Real numbers such as √2, as exact as is asked for, with sums, products, roots and limits. `examples/real.axm` uses them |
| `examples/lib/real_laws.axm` | The type `Real`, with the laws of sums, products and order as theorems |
| `examples/lib/real_inverse.axm` | `1/x` in `Real`: `x * (1/x) = 1` for every `x` other than 0, as theorems |
| `examples/lib/real_sqrt.axm` | `√x` in `Real`: it is not below 0, and `√x * √x = x` for every `x` that is not below 0, as theorems |
| `examples/lib/real_complete.axm` | `Real` is complete: every bounded set has a least upper bound, as a theorem |
| `examples/lib/real_exp.axm` | `exp` in `Real`: its value is a real number, the same for every way to write `x`, and `exp(0) = 1`, as theorems. The series for fractions is in `examples/lib/exp_series.axm` |
| `examples/lib/exp_add.axm` | `exp(x + y) = exp(x) * exp(y)` for all real numbers, as a theorem. What it needs for fractions is in `examples/lib/exp_sum.axm` |
| `examples/lib/real_sin.axm` | `sin` and `cos` in `Real`: their values are real numbers, the same for every way to write `x`, `sin(0) = 0` and `cos(0) = 1`, as theorems. The series for fractions are in `examples/lib/wave_series.axm` |
| `examples/lib/sin_add.axm` | `sin(x + y) = sin(x) * cos(y) + cos(x) * sin(y)` and `cos(x + y) = cos(x) * cos(y) - sin(x) * sin(y)` for all real numbers, as theorems, and `(-a) * b = -(a * b)` in `Real`. What it needs for fractions is in `examples/lib/wave_sum.axm` |
| `examples/lib/sin_square.axm` | `sin(x)² + cos(x)² = 1` for all real numbers, as a theorem. For fractions, the series for `-q` are those of `sin(-q) = -sin(q)` and `cos(-q) = cos(q)` |
| `examples/lib/cos_signs.axm` | `cos(1) ≥ 0` and `cos(2) ≤ 0`, as theorems, where `π / 2` is looked for. After `n` terms of the series, the rest is at most `2 · bⁿ / n!` |
| `examples/lib/trig_bounds.axm` | Bounds for all fractions in a range, as theorems: `sin(a) ≥ 2/5` and `cos(a) ≥ -1` for `1 ≤ a ≤ 2`, and `sin(h) ≥ h - h³/3`, `1 - h²/2 - h⁴/12 ≤ cos(h) ≤ 1` for `0 ≤ h ≤ 1` |
| `examples/lib/slope.axm` | How fast `cos` falls between 1 and 2, as a theorem: `cos(a + h) + h/4 ≤ cos(a)` for fractions `1 ≤ a ≤ 2` and `0 ≤ h ≤ 1/8`, from `cos(a + h) = cos(a)cos(h) - sin(a)sin(h)` |
| `examples/lib/bisect.axm` | One step of the search for `π / 2`, as theorems: at the middle `m`, the first `n` terms `x` of the series for `cos(m)` decide whether `cos(m) ≥ 0`, `cos(m) ≤ 0`, or `cos(m - s) ≥ 0 ≥ cos(m + s)` |
| `examples/lib/induction.axm` | Induction as a theorem, for proofs that are too long for the checker to do by itself |
| `examples/lib/statistics.axm` | Exact probability and statistics, with dice and Bayes in `examples/statistics.axm` |
| `examples/lib/distributions.axm` | The binomial, hypergeometric and geometric distributions, with coins, cards and dice in `examples/distributions.axm` |
| `examples/permutation_test.axm` | Whether two groups differ or it is chance, with `permutation_test` of `examples/lib/statistics.axm` |

## License

[MIT](LICENSE)

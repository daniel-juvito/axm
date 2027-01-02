# axm

> *One axiom. Everything follows.*

axm ("axiom") is a small functional language derived from one question: what if `1` and `+` are both functions?

```
1(+, 2, 3)              -- 6
let(
  fact: fn(n, if(n = 0, 1, n * fact(n - 1))),
  fact(5)               -- 120
)
```

This repository holds the spec and an implementation in OCaml. Main is the small core of [CORE.md](CORE.md): everything is built from `fn`, tuples and `defer`, plus the atoms of [AXIOMS.md](AXIOMS.md), and a kernel checks proofs by evaluating them on unknowns. The trusted part is about 980 lines of OCaml. The older, larger implementation (the checker of stages 2 to 4, structures, real numbers, the REPL) is on the branch `v0`.

## Build and run

You need OCaml 4.14 or later, dune 3.0 or later, and zarith.

```
opam install dune zarith        # or: apt-get install ocaml-nox ocaml-dune libzarith-ocaml-dev
dune build
dune test

dune exec bin/main.exe examples/tour.axm            # run a file
dune exec bin/main.exe file.axm a b                 # a file whose value is a function gets ["a", "b"]
dune exec bin/main.exe check examples/valuation.axm # check its proofs and claims with the kernel
```

A file is one expression. If its value is an effect, such as `log("hi")`, the host carries it out; otherwise the value is printed. `axm check` gives every `proof` and `claim` of the file to the kernel and prints `proved`, `assumed` or `NOT proved`, with the case that failed.

`dune test` runs the rules of the core, the fast forms against their derived definitions (`test/differential.axm`), proofs that the kernel must accept and claims that it must reject (`test/kernel/`), a search for false claims that the kernel accepts (`test/fuzz_kernel.ml`), and every example.

## Documents

| File | Contents |
|---|---|
| `CORE.md` | The core: its forms, how it evaluates, what everything else is, the kernel, what is trusted |
| `AXIOMS.md` | What is trusted without proof, and the differential tests |
| `SPEC.md` | The language in full as designed; not all of it is on the core yet (branch `v0`) |
| `CHECKER.md` | What `axm check` answers, what needs a proof, and proofs (sections 9 and 10, and parts of 6, 8 and 12) |
| `LIBRARY.md` | Structures, laws, categories, and functions written in axm (sections 15 and 16, and parts of 12 and 13) |
| `RATIONALE.md` | Why axm is the way it is (section 17 and the origin) |
| `SPEC-v0.md` | The original spec, unchanged |
| `GRAMMAR.md` | The grammar the parser accepts, with decisions marked |
| `SPEC-ISSUES.md` | Contradictions in the spec, the decisions made, and what is still open |
| `ROADMAP.md` | The five stages and their status, with section 18 of the spec |

## Code

| Path | Contents | Trusted |
|---|---|---|
| `lib/eval.ml` | Terms, values, the evaluator and the trusted operations of AXIOMS.md | yes |
| `lib/kernel.ml` | The kernel: proofs checked by evaluation on unknowns | yes |
| `lib/farkas.ml` | The search for a contradiction in inequalities; the kernel checks its answer | no |
| `lib/syntax.ml`, `lib/lexer.ml`, `lib/parser.ml` | Source to syntax tree | no |
| `lib/desugar.ml` | Syntax tree to the core terms | no |
| `lib/run.ml` | The prelude, the loader of files, how values are shown, the host of effects | no |
| `lib/check.ml` | `axm check`: finds the proofs of a file and asks the kernel | no |
| `lib/prelude.axm` | The names every program sees, in axm | no |
| `lib/nat.axm` | Multiplication, powers and inequalities of natural numbers, with their laws proved by the kernel | no |
| `lib/structures.axm` | Algebraic structures as tuples (`Monoid`, `Group`, `Ring`, `Field`, `Hom`, `Iso`, ...), their laws up to a relation or up to `=`, numbers as a field, and Bool and remainders proved to follow them, with laws of products and `1/x` | no |
| `lib/finite.axm` | Finite sets as lists of their members, where "for all" and "there is" are computed | no |
| `lib/group.axm` | Subgroups, cosets, actions, orbits and counting, for one group at a time | no |
| `lib/quotient.axm` | Quotients as a set with a relation: functions that respect it, structures up to it, and the ring of whole numbers modulo 12 | no |
| `lib/real.axm` | Real numbers as functions from an accuracy to a fraction: sums, products, `1/x`, limits and square roots, proved to be as exact as is asked for, without axioms | no |
| `lib/real_laws.axm` | The laws of all real numbers: with their products and order they are an ordered commutative ring | no |
| `lib/real_inverse.axm` | `1/x` for every real number that is not 0, so that they are an ordered field | no |
| `lib/real_sqrt.axm` | The square root of every real number that is not negative, and that there is only one | no |
| `lib/real_complete.axm` | The least upper bound of real numbers, when a function says which fractions are upper bounds, and the limit of real numbers that come near to each other | no |
| `lib/series.axm` | The series of cos, sin and the like, for fractions: how large the rest is after n terms, and how near the sums for two near numbers are | no |
| `lib/pi.axm` | π, as twice the place between 1 and 2 where the sums of cos are 0, proved to be a real number | no |
| `lib/real_sin.axm` | `sin(x)` and `cos(x)` for every real number x, proved to be real numbers, and the same ones for every function that stands for x | no |
| `lib/cos_pi.axm` | `cos(π / 2) = 0`, as real numbers | no |
| `lib/real_exp.axm` | `exp(x)` for every real number x, proved to be a real number, the same one for every function for x | no |
| `lib/derived/` | Number, Char, Bool and maps derived from the core, for the differential tests | no |
| `bin/main.ml` | The command `axm` | no |
| `second/` | A second kernel in Go, written from CORE.md and not from the OCaml code, to compare answers ([second/README.md](second/README.md)) | no |
| `test/` | The tests | |
| `examples/` | Programs | |

## License

[MIT](LICENSE)

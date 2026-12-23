# Roadmap

The five stages come from section 18 of `SPEC.md`. Time estimates and deliverables are there; this file tracks progress.

## Stage 1 — Core Interpreter (done)

- [x] Calling convention `x(op)(args...)` as foldl
- [x] Variadic monoid operators with built-in identity
- [x] Immutable bindings, topological evaluation order
- [x] Maps as the one data structure
- [x] Pattern matching via `get` with `_` wildcard
- [x] Composition `.` and `..`
- [x] Recursion via `fix` and `defer`
- [x] Effect monoid — `ok`, `err`, `deferred`
- [x] Basic I/O via named deferred effects
- [x] Module system — maps, `import`, filesystem
- [x] REPL and file execution

Limits of this stage:

- No type checking. Mistakes in types are reported when the code runs. Unbound names and missing static imports are reported before anything runs.
- Effects run one at a time. An effect loop runs in constant stack space and constant memory, unless work is left to do after the recursive call, as in `effect(defer(loop(n)), step)`.
- Evaluation may nest 10,000 calls deep. Calls in tail position do not count.

Before Stage 2, decide issues 24 and 25 in `SPEC-ISSUES.md`: what a predicate answers outside its domain, and whether a deferred effect is an `Effect(a)`.

## Stage 2 — Type Checker

- [ ] Basic type inference — resolve types of expressions
- [ ] `Number` as a primitive type, with `Char` and `String` built on it
- [ ] Monoid operator domain checking
- [ ] Arity checking for calls, composed or not
- [ ] Overloading dispatch by domain type
- [ ] `String < List`, `Char = Number` subtyping
- [ ] `get` domain proof — simple cases (literal keys)
- [ ] Module interface checking
- [ ] Tagged union dispatch — `ok`, `err`, `deferred`
- [ ] Type error messages

## Stage 3 — Dependent Types

- [ ] Types that depend on values — `Vec(n)`, `Matrix(n,m)`
- [ ] `get` requires compile-time domain proof
- [ ] `safe_div` — proof that divisor ≠ 0
- [ ] Type-level computation
- [ ] Termination checking for `fix` — structural recursion
- [ ] Refinement types — `inter(Number, Positive)`

## Stage 4 — Proof Checker

- [ ] Monoid law verification — compiler checks user proofs
- [ ] User-defined operators with full certification
- [ ] Algebraic structure hierarchy — Semigroup, Group, Ring, Field
- [ ] Generic algorithms over algebraic structures
- [ ] Module and VectorSpace
- [ ] Category, Functor, NatTrans

## Stage 5 — Production Runtime

- [ ] Compiler to native code or WASM
- [ ] Concurrent scheduler, with a separate operation for running effects in parallel
- [ ] Performance optimization — lazy thunks, map internals
- [ ] Standard library — Math, List, String, Effect, IO
- [ ] Package manager — modules, versioning, dependencies
- [ ] Tooling — formatter, LSP, debugger

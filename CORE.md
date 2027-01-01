# axm: the core

> **Every value can be called.**

The meaning of axm is three forms, `fn`, tuples and `defer`, plus the atoms of [AXIOMS.md](AXIOMS.md): numbers, characters and Booleans. Everything else is written in terms of these, either by the parser or in the prelude ([`lib/prelude.axm`](lib/prelude.axm)). The syntax is in [GRAMMAR.md](GRAMMAR.md). In this file `a  =  b` on a line says that both sides are equal.

An atom or a tuple is not a function; it is a *seed* (rule 5). That is why the slogan is "every value can be called", and the table in rule 5 says what a call means for each kind of value. Before December 2026 the slogan was "everything is a function".

## 1. The core

```ebnf
e       = atom | name
        | "fn" "(" pattern "," e ")"
        | "(" ")" | "(" e "," e { "," e } ")"     (* a tuple; (e) is e *)
        | "defer" "(" e ")"
        | e "(" e ")" ;                            (* a call; f(a, b) is f((a, b)) *)
pattern = param | "(" ")" | "(" param "," param { "," param } ")" ;
param   = name | "_" | "defer" "(" name ")" ;
atom    = number | char | "true" | "false" ;
```

The trusted operations of [AXIOMS.md](AXIOMS.md) come with it: arithmetic on numbers, `atom_eq` on atoms, `if` on a Bool, and `Tuple(x)`, `size(t)`, `at(t, i)`, which look at a tuple.

## 2. Evaluation

1. **Eager.** `(a, b)` computes `a`, then `b`. `f(a)` computes `f`, then `a`.
2. **`defer(e)` waits.** Its value is a suspension that keeps its environment. When it is forced, its value is kept, so it is computed at most once.
3. **Forced where it is used.** A suspension is forced when it is called, taken apart by a pattern, used by a trusted operation, compared, or the condition of an `if`. Kept in a tuple, or passed to a function, it is not forced.
4. **A parameter `defer(x)`.** When the pattern of a function has `defer(x)` at place i and the argument is written as a tuple, part i of the argument is not computed and arrives as `defer(...)` (D19).
5. **A call**, by the value that is called:

   | called | `v(a)` |
   |---|---|
   | `fn` | the pattern must fit `a` (the same number of parts); then the body |
   | atom or tuple | a seed (D21): `v(op, a, b)` is `op(v, a, b)`, and `v(op)` is `op(v)` |
   | map | the value of the key `a` (section 3, the row `map`) |
   | suspension | it is forced, and called again |

6. **Failing.** An evaluation gives a value, an error with a message (a pattern that does not fit, a key that is not there, division by zero), or does not stop.
7. **Tail calls** take no room, so a loop is a function that calls itself.

## 3. What everything else is

| Form | In the core | Where |
|---|---|---|
| `a: b` | `(a, b)` | parser |
| `a op b`, `a op b op c` | `op(a, b)`, `op(a, b, c)` (D16) | parser |
| `and(a, b, c)`, `or(a, b, c)` | `and(a, and(b, c))`, so that it still stops early | parser |
| `let(x: v, body)`, no recursion | `fn(x, body)(v)` (D13) | evaluator, below |
| `let(x: v, body)`, recursive | `fn(x, body)(fix(fn(x, v)))` | evaluator, below |
| several names | one tuple: `let(x: v, y: w, body)` is `fn((x, y), body)(fix(fn(p, (v, w))))`, with `x` and `y` in `v` and `w` written `at(p, 0)` and `at(p, 1)` | evaluator, below |
| `fix` | `fn(F, fn(s, F(defer(s(s))))(fn(s, F(defer(s(s))))))`, so `fix(F)` is `F(defer(fix(F)))` | not written by a program |
| `if(c, a, b)` | the eliminator of Bool; only one branch is computed (AXIOMS.md) | trusted |
| `and`, `or`, `not` | `and: fn((a, defer(b)), if(a, b, false))` | prelude |
| `map(k: v, ..., _: d)` | the pairs `((k, defer(v)), ...)` and the default `defer(d)`; a call looks the key up with `=`, and a value is computed once, when it is looked up | trusted fast form, `lib/derived/map.axm` |
| a map whose values are all `true` | a key that is not there gives `false` (PR 10) | the same |
| `get(M, k)` | `M(k)` | parser |
| `{a, b}`, `set(a, b)` | `map(a: true, b: true)` | parser |
| `[a, b]`, `[]` | `(a, defer((b, defer(()))))`, `()` | parser |
| `"ab"` | `['a', 'b']` | parser |
| `=`, `≠` | atoms by the trusted `atom_eq`, tuples part by part, maps by content; two functions are an error | prelude |
| a type `T(x)` | a function to Bool; `Number`, `Char`, `Bool`, `Tuple`, `Map` are trusted, the rest (`Integer`, `Natural`, `List`, `String`) is the prelude | prelude |
| `- / div mod divmod` | `x - y = x + neg(y)`, `x / y = x * inv(y)`, `div(x, y) = sign(y) * floor(x / abs(y))`, `mod(x, y) = x - (y * div(x, y))` | prelude |
| `ok(x)`, `err(e)`, `log(m)`, `read(p)`, `then(e, k)` | `map("ok": x)` and so on: data, which the host carries out | prelude, `lib/run.ml` |
| `open(expr)` | the effect `map("open": expr)` | parser |
| `import("m": M(f, g), body)` | `let(M: (the file m), f: at(M, 0)("f"), g: at(M, 0)("g"), body)`; the loader reads the file before it runs (D14) | parser, loader |
| `export(x, y)` | a Theory: the pair `(map("x": x, "y": y), [the Theorems of the file])` | parser |
| `claim(c, body)` | `body` when it runs; `axm check` asks the kernel to accept `c` | evaluator, kernel |
| `proof(given, c, steps)`, `proof(given, c, steps, measure)` | a Theorem; when it runs, `fn(vars, if(T(x), if(p, c, true), true))` (D18); only the kernel says it is proved; the measure is for induction (rule 6) | evaluator, kernel |
| `assumption(given, c)` | the same, marked as assumed | the same |
| Group, Monoid, Ring, ... | definitions in a library, not axioms; not on main yet (branch `v0`) | - |

**`let` and `fix`.** The evaluator does not build `fix`: it binds all names of a `let` at once, and computes each value once, in the order written, before the body. That is the fast form of the row above, with one difference that only makes an error earlier: in the core, `let(x: x + 1, x)` does not stop, and the evaluator says that the value is circular.

**Lists and tuples.** A list is nested pairs, so `(1, ())` and `[1]` are the same value. The REPL of `v0` showed them apart; now a tuple whose last part is a list is shown as a list.

## 4. The kernel

`axm check [--strict] FILE` evaluates the file and gives every `proof` and `claim` in it to the kernel ([`lib/kernel.ml`](lib/kernel.ml)). The kernel evaluates the claim with the variables as unknowns, with the evaluator of section 2 and nothing else. A number is then a linear form over unknowns. When a question is not decided by what is known, the kernel splits the case in two, adds the answer to each as a fact, and evaluates again. The proof is accepted when every case gives `true`. These are its seven rules:

1. **Open definitions**: names, `fn` applied to an argument, `at` and patterns, `defer`. This is the evaluator itself.
2. **Split cases** on a Bool that is not decided; in each case the answer is a fact. A tuple that is not known, when its size or a part is asked, is split the same way into three cases: `()`, a pair `(h, t)` of two new unknowns, or a tuple of another size, whose size is then a new whole number that is not 0 or 2.
3. **Arithmetic** of the ordered field of numbers, with `floor(k + y) = k + floor(y)` for a whole number `k`, `floor(y)` between the floors of the least and the most that `y` can be, and a whole number `x` is `c q + r` with `0 ≤ r < c` (so `mod(n, 8) = 5` becomes `n = 8 q + 5`). A number is the same value however it was computed, so `f(b)` and `f((b - 1) + 1)` are one call. An inequality that is a fact is used with a rest whose bounds are known: from `a < b` and `d ≥ 0`, `a < b + d`.
4. **Rewrite** with an equation that is a fact.
5. **Use a Theorem** in the steps as a fact, when the kernel has accepted it.
6. **Induction, and calls that stop.** A proof may use itself in its steps, as `T(e)` or `if(c, T(e), true)`, where its **measure** at `e` is below its measure at its variables. A call that is not opened (below) stops when a **stop Theorem** says so, and then nothing else is needed.
   - The measure is a whole number ≥ 0, or a tuple of them compared lexicographically: `(a, b) < (c, d)` when `a < c`, or `a = c` and `b < d`. It is the variables, in the order of `given`, or the fourth part of `proof`, as in `proof(n: Natural, Natural(up(n)), (), if(n < 10, 10 - n, 0))`. Where the proof uses itself, the kernel proves that the measure is whole and ≥ 0 and that it goes down.
   - **Induction on a condition.** The fourth part may also be one of the conditions of the proof, a call `P(a)`, as in `proof(xs: List, Natural(len(xs)), (), List(xs))`. The proof may then use itself at `e` when `P(a)` at `e` is a call that was made inside the call `P(a)` at the variables. That condition is true, so its computation ends; a call made inside it ends in fewer steps, and the number of steps is the measure. `ones: (1, defer(ones))` is a tuple, but `List(ones)` never ends, so no proof is about it. The call must be made inside `P`: a call in a deferred argument, as in `and(a, P(t))`, is made only after `P` has returned its value, so `List` in the prelude is written with `if`.
   - Calls made while a condition of the proof is computed at the variables stop, because the condition ends; so do the calls made while `R(f(e))` is computed for a stop Theorem. Where such a call is not opened, it is not opened again later in the case: it is the same unknown.
   - A stop Theorem is a proof whose claim is `R(f(x))`, with `x` its variables: `v2_stops: proof(n: Natural, Natural(v2(n)))`. It says that for every `x` of its `given`, `f(x)` stops and `R` holds of its value. The kernel computes `f(x)` itself and then `R`, so an `R` that does not look at its argument proves nothing.
   - The kernel uses the stop Theorems of the file for every call `f(e)` that it does not open, when the facts decide that the `given` holds at `e`; then `R(f(e))` is a fact. While a stop Theorem is proved, it is used in the same way where its measure goes down: this is how `v2_stops` proves itself.
   - Theorems never use each other in a circle: a stop Theorem is used only once it is proved without the ones that use it, and `axm check` finds that order.
7. **Axioms** only from AXIOMS.md. An `assumption` is marked, and never proved; a proof that uses one is "proved, from assumptions".

A step that is not a Theorem is proved first, under the same conditions, and is then a fact. The order of the proofs in a file does not matter.

**A call inside a call of the same function** whose way the facts do not decide is not opened: its value stays unknown, as in `v2(3 q + 2)`. That is how the kernel stops opening a recursive definition forever.

**What a proof says.** Every case that the kernel accepts is an evaluation that ends, for every value in the case, except at the calls that it does not open. So a proof is **total** when every such call stops by rule 6: for every value of the variables where `given` is true, the claim gives `true`. `axm check` then says `proved`. When some call is not known to stop, the proof is **partial**: it says only that where the claim gives a value, that value is `true`, and the kernel may have taken such a call to be a number. `axm check` says `partial` and names the call; with `--strict`, a partial proof fails. Calls nested more than 10,000 deep are an error in the kernel, so a call that does not stop on a known value is found and rejected, not taken as unknown.

## 5. What is trusted

| Part | File | Trusted | Lines |
|---|---|---|---|
| the evaluator and the trusted operations | `lib/eval.ml` | yes | ±440 |
| the kernel | `lib/kernel.ml` | yes | ±540 |
| lexer, parser, desugaring | `lib/lexer.ml`, `lib/parser.ml`, `lib/desugar.ml` | no: the kernel reads the core terms, not the text | ±500 |
| loader, host of effects, showing values, `axm check` | `lib/run.ml`, `lib/check.ml`, `bin/main.ml` | no, but `lib/check.ml` decides the order in which Theorems use each other (no circles), and that is trusted | ±260 |
| the prelude, the derived definitions | `lib/prelude.axm`, `lib/derived/` | no: axm, opened by the kernel | - |

Besides these, AXIOMS.md, zarith and the OCaml compiler are trusted. The kernel cannot check itself; what can be done is to keep this list short and easy to read. When axm is built in axm, the parser and the desugaring can move into axm, and the laws of the fast forms can be proved; the kernel will still be run by something that is trusted.

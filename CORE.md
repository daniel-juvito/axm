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
| `proof(given, c, steps)` | a Theorem; when it runs, `fn(vars, if(T(x), if(p, c, true), true))` (D18); only the kernel says it is proved | evaluator, kernel |
| `assumption(given, c)` | the same, marked as assumed | the same |
| Group, Monoid, Ring, ... | definitions in a library, not axioms; not on main yet (branch `v0`) | - |

**`let` and `fix`.** The evaluator does not build `fix`: it binds all names of a `let` at once, and computes each value once, in the order written, before the body. That is the fast form of the row above, with one difference that only makes an error earlier: in the core, `let(x: x + 1, x)` does not stop, and the evaluator says that the value is circular.

**Lists and tuples.** A list is nested pairs, so `(1, ())` and `[1]` are the same value. The REPL of `v0` showed them apart; now a tuple whose last part is a list is shown as a list.

## 4. The kernel

`axm check FILE` evaluates the file and gives every `proof` and `claim` in it to the kernel ([`lib/kernel.ml`](lib/kernel.ml)). The kernel evaluates the claim with the variables as unknowns, with the evaluator of section 2 and nothing else. A number is then a linear form over unknowns. When a question is not decided by what is known, the kernel splits the case in two, adds the answer to each as a fact, and evaluates again. The proof is accepted when every case gives `true`. These are its seven rules:

1. **Open definitions**: names, `fn` applied to an argument, `at` and patterns, `defer`. This is the evaluator itself.
2. **Split cases** on a Bool that is not decided; in each case the answer is a fact.
3. **Arithmetic** of the ordered field of numbers, with `floor(k + y) = k + floor(y)` for a whole number `k`, and a whole number `x` is `c q + r` with `0 ≤ r < c` (so `mod(n, 8) = 5` becomes `n = 8 q + 5`).
4. **Rewrite** with an equation that is a fact.
5. **Use a Theorem** in the steps as a fact, when the kernel has accepted it.
6. **Induction**: not yet.
7. **Axioms** only from AXIOMS.md. An `assumption` is marked, and never proved; a proof that uses one is "proved, from assumptions".

A step that is not a Theorem is proved first, under the same conditions, and is then a fact. The order of the proofs in a file does not matter.

**A call inside a call of the same function** whose way the facts do not decide is not opened: its value stays unknown, as in `v2(3 q + 2)`. That is how the kernel stops opening a recursive definition forever.

**What a proof says.** The kernel does not prove that a call stops, and it takes an unknown call that is used in arithmetic to be a number. So a proof says: for every value of the variables where the claim gives a value, that value is `true`. Where a call does not stop, the claim says nothing. Proving that calls stop needs rule 6.

## 5. What is trusted

| Part | File | Trusted | Lines |
|---|---|---|---|
| the evaluator and the trusted operations | `lib/eval.ml` | yes | ±400 |
| the kernel | `lib/kernel.ml` | yes | ±300 |
| lexer, parser, desugaring | `lib/lexer.ml`, `lib/parser.ml`, `lib/desugar.ml` | no: the kernel reads the core terms, not the text | ±500 |
| loader, host of effects, showing values, `axm check` | `lib/run.ml`, `lib/check.ml`, `bin/main.ml` | no | ±220 |
| the prelude, the derived definitions | `lib/prelude.axm`, `lib/derived/` | no: axm, opened by the kernel | - |

Besides these, AXIOMS.md, zarith and the OCaml compiler are trusted. The kernel cannot check itself; what can be done is to keep this list short and easy to read. When axm is built in axm, the parser and the desugaring can move into axm, and the laws of the fast forms can be proved; the kernel will still be run by something that is trusted.

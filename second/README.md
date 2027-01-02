# The second kernel

A second program that checks the proofs of axm files, written in Go. It was written from [CORE.md](../CORE.md) and [AXIOMS.md](../AXIOMS.md), and not from the code of `lib/kernel.ml` or `lib/eval.ml`, so that a mistake in one is not copied into the other. When the two disagree about a proof, at least one of them is wrong, or one is weaker.

It shares with the first one only the files in axm: the prelude and the libraries. It has its own lexer, parser, evaluator and kernel, and needs no library but the standard one of Go.

```
cd second && go build -o /tmp/second . && cd ..
/tmp/second -v examples/valuation.axm      # proved, partial, assumed, assuming or NOT proved
second/compare.sh                          # both kernels on every file (after dune build)
second/fuzz/fuzz.py ./_build/default/bin/main.exe /tmp/second 0-20 40    # random claims
second/fuzz/laws.py ./_build/default/bin/main.exe /tmp/second 1 60        # about unknown functions, with seed 1
```

`assuming` is what the first kernel calls "proved, from assumptions".

CI runs `compare.sh` too. A difference is a warning there and does not fail, while the first kernel still gets new rules.

## How it differs

The rules are those of CORE.md, section 4. What is done in another way:

| | `lib/kernel.ml` | here |
|---|---|---|
| Inequalities | one fact and a rest whose bounds are known | all facts at once, by Fourier-Motzkin elimination (`facts.go`) |
| Equations between whole numbers | `x = c q + r` | solved as Diophantine equations, so `2 n + 4 m = 7` is impossible |
| A fact such as `Natural(v2(n))` | is evaluated, with two or three cases | an answer that would make it false is not possible, so there is no other case |
| A call that is not opened | stays unknown | is looked at again when more facts are known |

A number is a sum of products of unknowns, as in the first kernel, and `1/x` is an unknown `y` with `x y = 1`. Like the first kernel, it does not take an unknown tuple apart, and it does not know what follows from a product of two inequalities. It has fixed limits (`kernel.go`): more cases or more unknowns than that are "NOT proved".

| File | Contents | Trusted |
|---|---|---|
| `number.go` | Fractions, and sums of atoms | yes |
| `eval.go` | Values, the evaluator, the trusted operations | yes |
| `facts.go` | The facts of a case, and what follows from them | yes |
| `kernel.go` | Cases, Theorems, stop Theorems, the order of proofs | yes |
| `syntax.go`, `main.go` | Text to terms, and the command | no |

It is longer than the first kernel, because it does more with inequalities. It is a check on the first one and does not replace it.

## Random claims

`fuzz/fuzz.py` makes random claims, asks both kernels, and computes each claim itself at many values. It reports a claim that a kernel proves and that is false, or an error, at one of these values. `fuzz/laws.py` does the same for Theorems about an unknown function with random laws: it tries each on functions that have these laws, and uses it for a function that may not have them. With no such report, nothing is proved: it says only that no hole was found.

## Known differences

- Where a law is proved for the place where a Theorem is used, each call in it must be known to stop. Otherwise the proof is not accepted, also not as a partial one.
- The second kernel proves some claims that the first one cannot decide, as in `test/proved.axm`, and the other way round.

## What it found

`atom_eq(n, 1)` for an `n` of unknown kind is an error when `n` is a tuple, a map or a function. The first kernel took it to be `false`, so it proved `proof((n: Any, Tuple(n)), not(atom_eq(n, 1)))`, until #172. `test/refuted.axm` has four such proofs.

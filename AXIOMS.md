# Axioms

These are the only things axm trusts without proof. They change only by a pull request to this repository: a program cannot add an axiom (an `assumption` is marked, and is never proved).

Each kind of atom is sugar for something that could be derived from `fn`, tuples and `defer` (CORE.md). The fast form is trusted, the derived one is not, and the two are linked by an isomorphism, not an equality. `lib/derived/` has the derived definitions, and CI compares them.

The names on the left are those of the trusted operations in [`lib/eval.ml`](lib/eval.ml); the prelude gives them their usual names.

## Number

An exact fraction, a rational number (zarith).

| Trusted | Prelude name |
|---|---|
| a literal such as `-7` or `0.25` | |
| `num_add(x, y)` | `+` |
| `num_neg(x)` | `neg` |
| `num_mul(x, y)` | `*` |
| `num_inv(x)`, an error at 0 | `inv` |
| `num_less(x, y)` | `<` |
| `atom_eq(x, y)` | `=` on numbers |
| `num_floor(x)` | `floor` |
| `Number(x)` | `Number` |

The kernel uses the laws of an ordered field for these (sums, products, `x * inv(x) = 1` where `x ≠ 0`, and the order), and that `floor(x)` is a whole number with `floor(x) ≤ x < floor(x) + 1`. From the last one: `floor(k + y) = k + floor(y)` for a whole number `k`, and every whole number `x` is `c q + r` for one whole `q` and one `r` with `0 ≤ r < c`.

Derived, so not trusted: `x - y = x + neg(y)`, `x / y = x * inv(y)`, `div(x, y) = sign(y) * floor(x / abs(y))` (Euclidean), `mod(x, y) = x - (y * div(x, y))`, so `divmod(-7, 2) = (-4, 1)`, and `Integer(x) = and(Number(x), floor(x) = x)`.

The derived numbers (`lib/derived/number.axm`): a natural number is a list of bits, least first; an integer is a sign and a natural; a fraction is an integer and a natural that is not 0.

## Char

A Unicode scalar value: 0 to 10FFFF hexadecimal, without D800 to DFFF.

| Trusted | Prelude name |
|---|---|
| a literal such as `'a'` | |
| `char_code(c)` | `code` |
| `code_char(n)`, an error outside the range | `char` |
| `atom_eq(c, d)` | `=` on characters |
| `Char(x)` | `Char` |

Laws: `char(code(c)) = c`, and `code(char(n)) = n` for every `n` in the range. Characters are ordered by `code`.

Derived (`lib/derived/char.axm`): a character is the number of its code.

## Bool

`true` and `false`.

| Trusted | Prelude name |
|---|---|
| `if(c, a, b)`, a special form | `if` |
| `atom_eq(a, b)` | (`=` on Booleans is written with `if`) |
| `Bool(x)` | `Bool` |

Laws: `if(true, a, b) = a`, `if(false, a, b) = b`, and the branch that is not taken is not computed. `if(c, ...)` with a `c` that is not a Bool is an error, so `if(5, true, true)` is an error.

Derived (`lib/derived/bool.axm`): a Church choice, `true` as `fn((defer(a), defer(b)), a)`. The isomorphism is `b ↦ fn((defer(x), defer(y)), if(b, x, y))`, and back `f ↦ f(true, false)`.

## Structure

| Trusted | Law |
|---|---|
| `Tuple(x)` | true for tuples, `()` included |
| `size(t)` | `size((a, b, c)) = 3` |
| `at(t, i)` | `at((a, b, c), 1) = b` |
| `Map(x)` | true for maps |
| a map called with a key | the value of the first pair whose key is the same, or the default; for a map whose values are all `true`, `false` |
| `entries(m)` | `(the pairs of m, (true, default))`, or `(false, ())` when there is no default |
| `error(text)` | stops with this message |

Keys are compared as data: atoms by kind and value, tuples part by part. Derived (`lib/derived/map.axm`): a map is its pairs and its default, with a lookup that compares keys with `=`.

A Theory needs nothing more here: it is a pair.

## The differential tests

`test/differential.axm` runs in CI. For each fast operation it checks the law of the isomorphism, `iso(fast_op(x, y)) = derived_op(iso(x), iso(y))`, on chosen values: 0, ±1, numbers above 2^64, fractions, negative divisors, and the characters D7FF, E000 and 10FFFF. A difference fails CI.

This is a test, not a proof. The kernel never uses its result: a claim passes only when it is proved, never from samples. A green test says only that no difference was found. Proving these laws, in axm, is for later ("axm built in axm").

# axm: checker, kernel and proofs

> **On main.** This file describes the checker of the branch `v0`. On main, proofs are checked by the kernel of [CORE.md](CORE.md), section 4.


How `axm check` answers a program (rejected, warning, passed), what needs a proof, and how proofs are written and checked. The language itself is in [CORE.md](CORE.md) and [SPEC.md](SPEC.md).

Section numbers are those of [SPEC.md](SPEC.md), so a reference such as "section 10" still finds its place. A section that is split between files keeps its number in each, and [SPEC.md](SPEC.md) says at the old place where each part is now.

---

## 6. Built-in Functions

### `get` Requires a Domain Proof

```
get(M, k)  =  M(k)    where k ∈ domain(M)
```

`k` must be in the domain of `M` — passing a key outside that domain is a type error:

```
get(map((1,2)), 1)   =  2    -- 1 ∈ domain  ✓
get(map((1,2)), 3)   =  ✗    -- TYPE ERROR: 3 ∉ domain
```

The checker looks for the proof in the code around the call, and gives a warning when it finds none (section 8).

---

## 8. Types

### Checking a Program

A program is checked before it runs. There are three answers:

| Answer | Meaning | What happens |
|--------|---------|--------------|
| rejected | running it certainly fails | it is not run |
| warning | some code would fail if it were reached, or fails for some of the values it may get | it runs |
| passed | nothing to report | it runs |

`axm check` gives every proof to a second, separate checker as well, the *kernel*. A proof that the kernel cannot follow yet is a warning, for example of a law about some recursive functions. Running a file does not ask the kernel, so it does not give this warning.

A rejected program really fails: running it anyway gives the same error, unless something else, such as a missing file, fails first. So code that may never run is not a reason to reject:

```
map((1, "one"), (2, 1(+, true)))(1)    -- warning: key 2 cannot be evaluated, but nobody asks for it
map((1, "one"), (2, 1(+, true)))(2)    -- rejected
```

### Operations that Need a Proof

Some functions are only defined for part of their type:

| Operation | Needs |
|-----------|-------|
| `x(/, y)`, `div(x, y)`, `mod(x, y)`, `divmod(x, y)` | `y` is not zero |
| `head(xs)`, `tail(xs)` | `xs` is not empty |
| `get(M, k)` | `k ∈ domain(M)`, unless `M` is a set |
| `on(A, f)(x)` | `x` is in `A` |
| `inverse(S, op, e)` | `(S, op, e)` is a Group |
| `inverse(S, op, e)(x)` | `x` is in `S` |
| `quotient(S, r)`, also written `S / r` | `Equivalence(S, r)` |
| `class(S / r)(x)` | `x` is in `S` |
| `lift(A, f)` | `f` gives the same result for equal classes (section 15) |

The checker proves this from the code around the call: from conditions, from the branches of a `get`, and from what functions such as `len` and `mod` return. With `s` the content of a file:

```
if(=(len(s), 0), 0, 1(/, len(s)))    -- passed: the divisor is not 0 in this branch
get(map(([], 0), (_, head(s))), s)       -- passed: s is not [] in this branch
1(/, len(s)(+, 1))                   -- passed: len(s) is never negative
1(/, len(s))                         -- warning: division by zero is possible
1(/, 0)                              -- rejected
```

There are two kinds of needs in this table. That something is a structure, that `r` is an equivalence relation and that `f` can be lifted are laws. A law must be proven, by the checker or by a `proof` in the program (section 10), and without a proof the program is rejected. The others are about one value, as in a division. What is not proven there is a warning, not a rejection, because the program may work. The proof is asked for where a call is reached, with the values it gets there. `fn((x, y), x(/, y))` alone gives no warning; a call that may pass zero does.

Inside `f`, the checker uses that the argument of `on(A, f)` is in `A`. So `on(Positive, fn(x, 1(/, x)))` never divides by zero, and a call that may pass 0 gets one warning, at the call.

If a program passes, none of these operations fails when it runs. This does not cover modules read by `open` and values that depend on them, because the checker cannot see those files. It is not a proof that the program is free of other errors. Where the checker knows nothing about a value, it stays silent about wrong types. A long loop is followed step by step at first, and then with approximate values that cover all the rounds that are left. An error in one of those rounds is a warning, and so is an error after them:

```
fold(+, 0, range(1, 5000))                          -- passes
fold(+, 0, cat(range(1, 3000), ["a"]))              -- a warning: `+` expects Number
```

Where even that is not possible, a warning says that the rest is not checked.

### Type Rules

Three rules cover everything:

**Rule 1 — Seed must match an operator domain:**
```
x(op, args...)   requires   A(x) and B(args) for some (A, B) ∈ domain(op)
```

This is for an `x` that is not a function or a map. For those, `x(op, args...)` is a call (section 1).

**Rule 2 — Composition requires what the call requires:**
```
.(f, g)(x)       requires   g(x) ∈ domain(f)
```

**Rule 3 — Unification requires matching types:**
```
=(x, y)          requires   T(x) and T(y) for some (T, T) ∈ domain(=)
```

---

## 9. Dependent Types

A dependent type is a type that depends on a value — a map from values to types:

```
Vec(n)       =  fn(xs, and(List(Any)(xs), =(len(xs), n)))
Vec(3)       =  the set of all lists of length 3

Matrix(n,m)  =  fn(xs, and(List(Vec(m))(xs), =(len(xs), n)))    -- n rows of length m
Range(a,b)   =  fn(x, and(Number(x), <(a, x), <(x, b)))    -- both ends excluded
Empty:        fn(xs, not(≠(xs, [])))
NonEmpty(T)  =  diff(T, Empty)
```

`Vec` itself is a map from Number to Type:

```
Vec  =  map((0, Vec(0)), (1, Vec(1)), (2, Vec(2)), ...)
```

Type checking remains map lookup:

```
get(Vec(3), [1,2,3])   =  true   ✓
get(Vec(3), [1,2])     =  false  ✗
get(Vec(3), 5)         =  false  ✗
```

`sub` and `<` compare such types by their bounds and lengths:

```
sub(Range(1, 5), Range(0, 9))  =  true
sub(Range(0, 9), Range(1, 5))  =  false    -- 5 is in the first, not in the second
sub(Vec(3), Vec(2))            =  false
<(Vec(3), List(Any))           =  true
sub(Matrix(2, 3), Vec(2))      =  true     -- a matrix is a list of rows
```

What counts is a comparison of `x` or `len(x)` with a number that does not depend on `x`, or of `x` with `[]`, or of `mod(x, 1)` with 0, written with `<`, `>`, `=` or `≠`, and combined with `and`, `or` and `not`. Laws about numbers count too: equations between polynomials, and linear arithmetic (section 10). Any other condition is not looked into, so a question that depends on it may end in "cannot decide".

`Range(a, b)` leaves out both ends:

```
Range(1, 5)(1)    =  false
Range(1, 5)(2)    =  true
Range(1, 5)(5)    =  false
Range(1, 5)("a")  =  false
```

---

## 10. Proofs

A law is a type: a predicate that says something about its argument. That it holds for every `x` in `T` is `sub(T, law)`. There is no separate logic:

```
Two:  fn(x, =(x, 2))
Two(1(+, 1))  =  true        -- 1 + 1 is a member of Two

sub(Bool, fn(x, =(or(x, false), x)))  =  true
sub(Bool, fn(x, =(or(x, true), x)))   =  false    -- not for false
```

A claim without a variable, such as `=(1(+, 1), 2)`, is a Boolean, and evaluating it decides it.

### Logic is Type Algebra

| Logic | axm | Meaning |
|-------|-----|---------|
| `P(x) ∧ Q(x)` | `inter(P, Q)` | both hold |
| `P(x) ∨ Q(x)` | `union(P, Q)` | at least one holds |
| `¬P(x)` | `comp(P)` | P does not hold |
| `∀x ∈ T. P(x)` | `sub(T, P)` | P holds for all of T |
| `∀x. P(x) ⟹ Q(x)` | `sub(P, Q)` | Q holds wherever P does |
| `∃x ∈ T. P(x)` | a value of `inter(T, P)` | the witness is the proof |

That a type has a member does not make it true: `{2}` has one, and so does `comp({2})`.

### `proof`

`proof(assumption, claim, steps)` proves a claim:

```
proof((n: Integer, n > 3), (2 * n) > 7)    -- passed
```

- The assumption has the variables, each with its type, and then the conditions. `n: Integer` says that `n` is any member of `Integer`. If there is nothing to assume, it is `()`.
- The claim has to be true for all these values.
- The steps show the way to the claim. They may be left out, and are explained below.

So `proof(x: T, law(x))` asks the checker to prove `sub(T, law)`, and conditions only leave out values. The answers are as strict as in section 8:

| Answer | When |
|--------|------|
| rejected | there is a counterexample: a value for which the conditions are true and the claim is `false`. The error shows it |
| rejected, with a gap | there is no counterexample, but no proof either. The error says how far the proof came |
| passed | the claim is proven |

```
proof(x: Bool, =(or(x, false), x))    -- passed
proof(x: Bool, =(or(x, true), x))     -- rejected: the law does not hold for Boolean false
```

Only if the types or the claim use something that is not known before the program runs, a gap is a warning. It is an error when the program gets there.

The value of a proof is a `Theorem`. It is not `true`: that would not say what is proven. See "Theorems" below. To get a Boolean, use `sub`.

A `proof` among the claims of a library is checked when the library is imported, like the other claims. If it is rejected, so is the program that imports it.

A claim about a structure (section 15), such as `claim(Group(S, op, e), body)`, has the same answers: passed if it is proven, rejected with a counterexample, and rejected as well if there is neither. The same holds wherever a program uses that something is a structure: in `op(x, y, z)` and `sum` (section 3), in a function that asks for a structure, such as `on(Group, f)`, and in `S / r` and `lift` (section 15). So a program never uses a law that is not proven.

The checker cannot prove everything that is true. Then the program gives the proof, before the claim:

```
S:        diff(Number, {-1})
NonZero:  diff(Number, {0})
op:       fn((x, y), x + y + (x * y))

product:  proof((a: NonZero, b: NonZero), (a * b) ≠ 0)
closed:   proof((x: S, y: S), op(x, y) ≠ -1, product(x + 1, y + 1))

claim(Group(S, op, 0), op(1, 2, 3))    =  23
```

Without `closed` this claim is rejected: "the claim Group is not proven: the operation stays in the set". Every theorem that is proven before a claim helps it. It does not have to be named there.

There are six ways to prove a law:

- **It follows from the definitions**, as for `sub` in section 8.
- **`T` is finite.** Every member is checked. These types are finite: a set, a map with `_` mapped to `false`, a product of finite types, the functions from one finite type to another, an `or` or `union` of them, and an `and` or `inter` with a finite part. `x` equal to one of a few numbers is such a part, and so is a whole number `x` between two bounds that are at most 8 apart. Up to 10,000 members are checked; a larger type counts as infinite.
- **It is about polynomials.** The next part explains this.
- **It is linear arithmetic:** `+`, `-`, multiplication by a constant, comparisons, `div` and `mod` by a constant, and `and`, `or`, `not` and `if`.
- **It is about lists** whose elements or length are not known. See below.
- **By induction** on a whole number that has a lowest value. See below.

A character in a law stands for its code, a whole number that is not a surrogate. `code` gives that number, and `char(n)` is followed if it is proven that `n` is the code of a character. So this is proven too:

```
proof(c: Char, =(char(code(c)), c))    -- passed
```

If `T` has numbers and a few other values, such as `union(Number, {(Inf)})`, the law is proven for each of them.

A law must have an answer for every value of `T`. If a part of it fails for some value, and `and` or `or` gets as far as that part, the law is not proven, even if the other parts would settle the answer:

```
proof(x: Number, or(1(/, x) = 0, true))    -- rejected, a gap: it is an error for 0
proof(x: Number, or(true, 1(/, x) = 0))    -- passed: 1/x is never evaluated
```

The same holds if the part that fails is inside another function whose definition is known. A type that is not known, such as a parameter, is taken to have an answer for every value:

```
P: fn(x, 1(/, x) = 0)

proof(x: Number, or(P(x), true))    -- rejected, a gap: P(0) is an error
```

Trying some values and finding no counterexample is not a proof. It is a gap, no matter how many were tried.

The values that are tried include those that the other claims of the same `claim` are about: the numbers, characters, texts and Booleans written there, tuples and lists of them, arithmetic on two such numbers, and names with such a value. So a law that contradicts a claim next to it is rejected, also when the checker would not have found the counterexample alone:

```
P:  fn(x, ≠(x(*, x)(*, x), 27000000))    -- false for 300 only

claim(proof(x: Number, P(x)), 1)                     -- rejected, a gap
claim(proof(x: Number, P(x)), =(P(300), false), 1)    -- rejected: the law does not hold for Number 300
```

The order of the two claims does not matter. The law is evaluated for such a value, and it is rejected only if it is `false` there. So a claim that is itself not proven never makes another one false.

A `Number` can be a fraction, and a law can hold for whole numbers only. What is proven for all of `Number` holds for whole numbers too. Some laws need the numbers to be whole:

```
law:  fn((x,y), or(not(x(<, y)), not(y(<, x(+, 1)))))    -- nothing between x and x + 1

proof(x: ×(Integer, Integer), law(x))    -- passed
proof(x: ×(Number, Number), law(x))      -- rejected: (0, 1/2)
```

### Laws about Polynomials

What `+`, `-`, `*` and division by a constant make out of numbers is a polynomial. Two polynomials are equal for all numbers only if they have the same coefficients, so such an equation can always be decided. The law is run once with variables in place of the numbers, and the two sides are compared:

```
square:  fn(x, x(*, x))

proof((x: Number, y: Number, z: Number), =(x(*, y(+, z)), x(*, y)(+, x(*, z))))      -- passed
proof((x: Number, y: Number), =(square(x(+, y)), square(x)(+, square(y))))    -- rejected: not for (1, 2)
```

The functions that the law calls are followed, so a law about `square` is one about `x(*, x)`. Equations can be joined with `and`, `or` and `not`. A type with only numbers in it works like `Number`: what holds for all numbers holds for these too. A counterexample has to be in the type.

Very large polynomials are not followed: those of a degree above 32 or with more than 500 terms. These leave a gap, unless a counterexample is found.

### Laws with Comparisons

Where a law compares two numbers, or has an `if` on them, it is followed for each answer that the comparison can have. In each case the earlier answers are known, so a case that contradicts itself is left out. For linear arithmetic this decides, on `Number` and on `Integer`:

```
max:  fn((x,y), if(x(>, y), x, y))

proof((x: Number, y: Number, z: Number), =(max(max(x,y),z), max(x,max(y,z))))    -- passed
proof((x: Number, y: Number), or(x(<, y), y(<, x)))                             -- rejected: not for (0, 0)
```

What a type says about its numbers counts too: `x(+, y)` is positive if `x` and `y` are, and even if both are even.

`div(x, n)` and `mod(x, n)` with a constant `n` belong to linear arithmetic. The quotient is a whole number `q`, and `mod(x, n)` is `x - n * q`, which is at least 0 and less than `abs(n)`. So these are proven too:

```
Odd:  fn(x, and(Number(x), =(mod(x,2), 1)))

proof(x: Integer, or(Even(x), Odd(x)))    -- passed
proof(x: Number, or(Even(x), Odd(x)))     -- rejected: not for 1/2
Semigroup(Integer, fn((x,y), mod(x(+, y), 5)))    =  true
```

A product is 0 if one of its factors is, and its sign follows from theirs. So it is proven that `x(*, x)` is never negative.

A sum of squares is never negative either, and it is 0 only if every square is. In a comparison of degree 2 the checker finds the squares itself, by completing them, as in `x² + x + 1 = (x + 1/2)² + 3/4`:

```
proof(x: Number, +(x(*, x), x, 1)(>, 0))                                     -- passed
proof((a: Number, b: Number), not(*(2, a, b)(>, a(*, a)(+, b(*, b)))))     -- passed: a² + b² - 2ab = (a - b)²
proof(x: Number, x(-, 1(/, 3))(*, x(-, 1(/, 3)))(>, 0))                      -- rejected: not for 1/3
```

Apart from that, a product of two variables is taken as a number about which nothing is known: `x(*, y)(<, x(*, y)(+, 1))` is proven, but that `*(x, x, x, x)(+, 1)` is positive is not, because its degree is 4. That `x(*, x)` is never 2 is not proven either: it is true because no fraction is the root of 2, and not because of squares. Each comparison is looked at on its own, and a law with too many cases is not proven. These leave a gap.

A division is followed where the divisor is known not to be 0. To compare, the fractions are cleared first, so `x + 1/x < 2` becomes `x² + 1 < 2x` for a positive `x`:

```
proof(x: Number, or(=(x, 0), =(x(/, x), 1)))                          -- passed
proof(x: Number, 1(/, x(*, x)(+, 1))(>, 0))                           -- passed
proof(x: Number, or(not(x(>, 0)), not(x(+, 1(/, x))(<, 2))))          -- passed
```

### Laws about Types with Other Values

A type can have a few values next to its numbers, as `Extended` in section 3 does. A law about it is proven for the numbers and for each of these values on its own:

```
Inf:   map(("inf", ()))
Up:    union(Number, {(Inf)})
near:  fn((x,y), if(=(x, Inf), y, if(=(y, Inf), x, if(x(<, y), x, y))))
plus:  fn((x,y), if(or(=(x, Inf), =(y, Inf)), Inf, x(+, y)))

proof(x: Up, =(near(x, Inf), x))    -- passed
proof(x: Up, =(plus(x, 1), x))      -- rejected: it holds for Inf, but not for 0
Semiring(Up, near, Inf, plus, 0)  =  true
```

The law must have an answer for each value. `x(+, 0)` is an error if `x` is `Inf`, so `proof(x: Up, =(x(+, 0), x))` has a gap. For several variables every combination is looked at, up to 100. If there are more, the law is not proven, unless it follows without looking at them one by one.

### Laws about Lists

A list in a law may have elements that are not known, or a length that is not known. It is treated as a word: single elements, with unknown lists between them. `++` joins two words, so these are decided:

```
Lists:  ×(List(Number), List(Number))

proof((xs, ys): Lists, len(xs ++ ys) = (len(xs) + len(ys)))               -- passed
proof((a: Number, b: Number, c: Number), ([a, b] ++ [c]) = [a, b, c])    -- passed
proof((xs, ys): Lists, (xs ++ ys) = (ys ++ xs))                          -- rejected: not for ([0], [1])
```

Where the law asks for the first element of an unknown list, or whether it is `[]`, it is followed for both answers: the list is `[]`, or an element and the rest.

```
proof(xs: List(Number), or(xs = [], ([head(xs)] ++ tail(xs)) = xs))    -- passed
```

`len`, `head`, `tail`, `cat`, `take` and `split` are known for unknown lists. For `lmap`, `filter` and `fold`, and for functions that call themselves, a law about lists of any length is proven by induction (see below). If the length is known, they are followed to the end:

```
rev:  fn(xs, if(xs = [], [], rev(tail(xs)) ++ [head(xs)]))

proof((a: Number, b: Number, c: Number), rev([a, b, c]) = [c, b, a])    -- passed
```

`List(T)` has finite lists only, so a law about it says nothing about infinite ones.

### Proof by Induction

A law about a function that calls itself is proven by induction, if one of its variables is a whole number with a lower bound, or a list. There is nothing to write for it:

```
Natural:  fn(n, and(Integer(n), not(n < 0)))
sum_to:   fn(n, if(n = 0, 0, n + sum_to(n - 1)))
pow:      fn((x, n), if(n = 0, 1, x * pow(x, n - 1)))

proof(n: Natural, (2 * sum_to(n)) = (n * (n + 1)))                         -- passed
proof((x: Number, a: Natural, b: Natural), pow(x, a + b) = (pow(x, a) * pow(x, b)))    -- passed
proof(n: Natural, (3 * sum_to(n)) = (n * (n + 1)))                         -- rejected: not for 1
```

The law is proven for `n`, where it may be used for every smaller number of the type, and for all values of the other variables. For the lowest `n` there is nothing smaller, so there it has to hold by itself. This is strong induction, so it also works for a function that halves `n` with `div(n, 2)`.

For a list `xs`, the induction is on its length: the law may be used for every shorter list. `lmap`, `filter` and `fold` go through a list, so laws about them are proven in the same way:

```
Numbers:  List(Number)

proof((xs: Numbers, ys: Numbers), rev(xs ++ ys) = (rev(ys) ++ rev(xs)))    -- passed
proof(xs: Numbers, len(rev(xs)) = len(xs))                                     -- passed
proof((k: Number, xs: Numbers),
  fold(+, 0, lmap(fn(x, k * x), xs)) = (k * fold(+, 0, xs)))                      -- passed
proof(xs: Numbers, rev(xs) = xs)                                               -- rejected: not for [1, 2]
```

The functions in the law must have a result for all these numbers and lists. The checker proves that too, in the same way. Otherwise `lost: fn(n, lost(n) + 1)` would prove `lost(n) = (lost(n) + 1)`.

The checker also finds out if all results are whole numbers, and if they are 0 or more. So a call can stand in the argument of another one, as in `v2(v2(n))` for a `v2` that only ends if its argument is not negative, without a law such as `v2(n) > -1` before it.

A call is followed as long as there is only one way for it to go. So `v2(8 * n)` is `3 + v2(n)`, and `v2(n + 1)` is 1 if `mod(n, 4)` is 1. Two calls with arguments that have to be equal give the same, as `v2(2 * n) = v2(3 * m)` if `2 * n` is `3 * m`. If that is not enough for a proof, the calls that are left are looked into once more, case by case:

```
v2: fn(n, if(n < 1, 0, if(mod(n, 2) = 0, 1 + v2(div(n, 2)), 0)))

proof(n: Natural, v2(3 * n) = v2(n))                                       -- passed
proof((n: Natural, mod(n, 2) = 1), (v2(n + 1) = 1) = (mod(n, 4) = 1))      -- passed
```

If the induction does not succeed, that says nothing about the law. The error says how far it came:

```
cubes:  fn(n, if(n = 0, 0, (n * n * n) + cubes(n - 1)))

proof(n: Natural, cubes(n) = (sum_to(n) * sum_to(n)))
-- rejected: this proof has a gap: induction on n: proven for n = 0, but not the step from n - 1 to n
```

This law is true, but the step needs another law: that `sum_to(n)` is `n * (n + 1) / 2`.

`Integer` and `Number` have no lowest value, so there is no induction on them.

### Laws That Use Other Laws

A law that is proven with `proof` is known to the proofs after it. So prove first what the other law needs:

```
claim(
  proof(n: Natural, (2 * sum_to(n)) = (n * (n + 1))),                          -- passed
  proof(n: Natural, cubes(n) = (sum_to(n) * sum_to(n))),                       -- passed
  ...)

claim(
  proof((xs: Numbers, ys: Numbers), rev(xs ++ ys) = (rev(ys) ++ rev(xs))),  -- passed
  proof(xs: Numbers, rev(rev(xs)) = xs),                                       -- passed
  ...)
```

There is nothing to write for it. The law may be used for all values of its type, such as `rev(tail(xs))` for `xs` and `[head(xs)]` for `ys` here. They are found by looking for the calls in the law, such as `rev(xs ++ ys)`, among the calls in the new one. A law without a call to a function that calls itself is not kept, because the checker knows such things without it. All others are kept, up to 1,000. For a new law only those are looked at that are about a function it uses, and at most 20 of them: first the laws in which it uses every function, and of these the last ones. If that does not lead to a proof, it is tried again without the laws that speak of a function that the new law has nothing to do with.

In each case of a proof, the laws before it are used 12 times at most. They take turns, so a law that fits many calls leaves room for the others, in whatever order they were proven. If there was more to use, the error says `all 12 uses of the laws before it were taken`. A law that is given as a step, such as `double((3 * k) + 1)` for a Theorem `double`, is used without that limit.

The order matters. In the other order, both laws about `rev` still hold, but the first has a gap, and the program is rejected. That way a law can never be used in its own proof.

A claim about a structure, such as `claim(iso(Numbers, Numbers, rev, rev))`, uses the laws before it too. It also gives its own laws to what comes after it. So `claim(Monoid(Numbers, app, []))`, for an `app` that the program defines, says that `app(xs, []) = xs` and that `app` is associative, and `app(rev(xs), []) = rev(xs)` follows without another proof.

As a value, `iso(Numbers, Numbers, rev, rev)` does not, because what a program gives should not depend on the proofs in it.

### Steps in a Proof

In the steps and the claim the conditions are known. An equation such as `n = ((2 * k) + 1)` gives `n` a value there:

```
proof((n: Integer, k: Integer, n = ((2 * k) + 1)), not(mod(n * n, 2) = 0))    -- passed
proof((n: Integer, n > 3), n > 4)                                               -- rejected: not for 4
```

A proof by contradiction claims `false`. If it is proven, the conditions are never true together:

```
proof((x: Number, y: Number, x < y, y < x), false)    -- passed
```

So conditions that cannot be true prove any claim. The checker does not warn about that. A condition inside a claim is written `or(not(p), q)`.

If the checker does not find a proof, a step can show the way:

```
proof((n: Integer, mod(n * n, 2) = 0), mod(n, 2) = 0)
-- rejected: this proof has a gap

proof((n: Integer, mod(n * n, 2) = 0),
  mod(n, 2) = 0,
  or(mod(n, 2) = 0, mod(n, 2) = 1))      -- passed
```

More than one step are written in brackets. Each step is proven first, from the assumption and the steps before it, and by induction if it needs that. After that it is known in what follows. No step needs a reason: the checker looks for it. A step can take the place of a law of its own:

```
proof(n: Natural,
  cubes(n) = (sum_to(n) * sum_to(n)),
  (2 * sum_to(n)) = (n * (n + 1)))       -- passed
```

- A step that is not proven leaves a gap, and the error says where the step is.
- A step that is false for some value rejects the proof. The message has the value and the place of the step.
- A `claim` may stand in the claim or the steps of a proof too. If it holds for the variables of the proof, it is a step. If it is inside a function, such as `f` in `lmap(f, xs)`, it must hold wherever the function is called, and leaves a gap if that is not proven.

### For All, Inside For All

A type in a law can depend on a value that the law is about. Then `sub` stands inside the law:

```
Word:   fn((a, n), fn(xs, and(List(a)(xs), len(xs) = n)))    -- the lists of n elements
plus:   fn((xs, ys), if(or(xs = [], ys = []), [],
            [head(xs) + head(ys)] ++ plus(tail(xs), tail(ys))))

proof(n: Natural, sub(×(Word(Number, n), Word(Number, n)),
  fn((x, y), plus(x, y) = plus(y, x))))                           -- passed: for every n
```

The checker reads this as one law about `n`, `x` and `y`, where what the types say is given: `len(x) = n` and `len(y) = n`. So `n` is `len(x)`, and what is left is a law about two lists with `len(y) = len(x)`. That one is proven by induction on `x`.

The law may be inside a function, such as `Metric` in `examples/lib/metric.axm`, which has four of them:

```
proof(n: Natural, Metric(Word(Char, n), hamming))    -- passed
```

A law about lists of one given length, such as `Metric(Word(Char, 3), hamming)`, is also proven if it holds for every length. If it does not, that says nothing about length 3, so it is never a reason to reject the law.

### Two Functions That Differ

`=` on two functions or types is an error if the checker cannot decide it (section 3). To prove that they differ, one value is enough. It is the step:

```
W:  fn(x, and(Number(x), ((x * x * x) - x) ≠ 1030200))

Number = W                       -- ERROR: cannot decide whether two functions are equal
proof((), Number ≠ W, 101)       -- passed: 101 is a Number, and not in W
proof((), Number ≠ W, 100)
-- rejected: both functions give Boolean true for Number 100, so that does not show a difference
```

Both functions are called with the value, and must give different results. For functions of several values it is a tuple: `proof((), f ≠ g, (1, 2))`. What `Number = W` gives does not change, because `=` does not look for theorems.

### Theorems

A theorem can be a step of another proof. `product(x + 1, y + 1)` is what `product` says about `x + 1` and `y + 1`. Then it only has to be proven that both are in the types of `product`:

```
S:        diff(Number, {-1})
NonZero:  diff(Number, {0})
op:       fn((x, y), x + y + (x * y))

product:  proof((a: NonZero, b: NonZero), (a * b) ≠ 0)
closed:   proof((x: S, y: S), op(x, y) ≠ -1, product(x + 1, y + 1))
```

Without values, the whole theorem is the step. A program proves a property of its own operation in this way:

```
proof((), Group(S, op, 0), closed)     -- a Theorem
proof((), Group(S, op, 0))
-- rejected: this proof has a gap: the operation stays in the set
```

A `Theorem` is a value, so `export(product)` makes it available to other files.

The library `examples/lib/theorems.axm` has theorems about lists, sums and powers. What a library proves about its functions is known in the program that imports them, without a step:

```
import("lib/theorems.axm": Theorems(Nat, sum_to),
  let(pyramid: fn(n, if(n = 0, 0, sum_to(n) + pyramid(n - 1))),
    proof(n: Nat, pyramid(n) = ((n * (n + 1) * (n + 2)) / 6))))    -- a Theorem
```

These theorems are not axioms. Each has a proof in the library, and it is checked with every import.

- Only `proof` and `assumption` make one. `Theorem(x)` asks whether `x` is one, as `Theory(x)` does for a Theory.
- It keeps its assumption. A theorem that assumes something impossible says nothing: `proof((n: Integer, n < n), 1 = 2)` is a `Theorem`, but it cannot show that `1 = 2`.
- Two theorems are equal if they say the same. The names of the variables and the steps do not matter. `(n + n) = (2 * n)` and `(2 * n) = (n + n)` are not the same.
- `=` and claims do not look for theorems. What a program gives does not depend on the proofs in it.

### Assumptions

What nobody has proven can be assumed. `assumption(conditions, claim)` is written as `proof` is, but without steps:

```
Big:       fn(n, and(Integer(n), n > 1))
goldbach:  assumption(n: Big, two_primes(2 * n))
-- warning: this is an assumption, not an axiom: nothing proves it
```

| The checker finds | What happens |
|---|---|
| a proof | it is a theorem like any other, without a warning |
| a counterexample | rejected: `this assumption is false: the law does not hold for Number 4` |
| neither | accepted, with the warning |

The value is a `Theorem`, written `Assumption` when it is printed, so it can be a step of a proof. The theorem that comes out of it keeps the assumption, also if there are other theorems between them. It is printed as `Theorem with 1 assumption`, and `assumptions` gives the list:

```
next:  proof(n: Big, two_primes((2 * n) + 2), goldbach(n + 1))

assumptions(next)                                      =  [goldbach]
assumptions(proof(n: Integer, (n + n) = (2 * n)))    =  []
```

- An assumption, and a theorem that needs one, is only used where a proof names it as a step. What is proven without assumptions still helps by itself. So no proof depends on an assumption without showing it.
- An assumption that a proof names but does not need is left out of the list, and the checker says so: `this proof does not need the assumption on line 2`. If `P` is an open problem, `proof((), (355 / 113) > 3, P)` is a full proof, and not one that depends on `P`.
- The list goes with the theorem through `export` and `import`. A program that imports a library with an assumption gets the warning too, with the place in the library.
- A theorem that needs an assumption does not equal one that does not, also if they say the same.
- An assumption about a structure, such as `assumption((), Group(S, op, e))`, gives all its laws to the proofs that name it.
- A `claim` is as strict as before: it has to be proven, and an assumption elsewhere does not count as a proof of it. So `op(x, y, z)` and `sum` never rest on something that is only assumed without saying so.
- An assumption can be the claim itself. Then it says so where it is used:

```
S:   diff(Number, {-1})
op:  fn((x, y), x + y + (x * y))

claim(assumption((), Group(S, op, 0)), op(1, 2, 3))    =  23
-- warning: this is an assumption, not an axiom: nothing proves it
```

  In the body, `op` folds as if the claim were proven, and `sum(op, xs)` and `op()` work too. The values still have to be in `S`. A counterexample rejects the assumption as any other, and one that the checker proves gives no warning. The assumption has to be written in the claim, without variables or conditions, because the claims are read before anything runs: `G: assumption((), Group(S, op, 0))` and then `claim(Group(S, op, 0), op(1, 2, 3))` is still rejected.
- Two assumptions can contradict each other, and then they prove anything. The checker only finds that if one of them has a counterexample. The list still shows that such a theorem is not proven.
- The kernel (section 8) checks that the rest follows from what is assumed.

A step such as `goldbach(n + 1)` proves `two_primes((2 * n) + 2)` because both are about the same number. For that the checker does not have to follow `two_primes`. This holds for every Theorem, also for one about functions: if `group(p, z)` says `f(p)(1) = f(z)(1)`, the step `group(g(x), y)` proves `f(g(x))(1) = f(y)(1)`. If the Theorem has conditions, the other steps have to show them.

The checker first compares the words. It puts the values in the place of the variables, and what a function gives in the place of its call. If the steps then say every part of the claim, nothing has to be computed. So for `run: fn(x, go(1, div(x, 1)))`, the step `ran(div(x, 1), 1)` proves `run(x) > 0` if `ran` says `go(x, n) > 0`, however long `go` runs.

For a condition that belongs to one proof, use the assumption in `proof(assumption, claim, steps)`. It is part of what the theorem says.

### Laws with Several Variables

A law about several values is a law about tuples. `product(A, B, ...)` is the type of the tuples with a first part in `A`, a second in `B`, and so on. `×` is another name for it:

```
=(×, product)  =  true

×(Number, Bool)(1, true)  =  true
×(Number, Bool)(1, 2)     =  false

assoc:  fn((T, op), sub(×(T, T, T), fn((x,y,z), =(op(op(x,y),z), op(x,op(y,z))))))
```

If `T` is finite, so is `×(T, T, T)`.

`()` is the tuple without parts, and a tuple of one part is that part (section 1). So `×()` is the type of `()`, and `×(A)` is `A` as a type.

`×` is a function and not a fold, because it is not associative: `×(A, B, C)` has triples, and `×(×(A, B), C)` has pairs whose first part is a pair:

```
×(Number, Number, Number)(1, 2, 3)       =  true
×(×(Number, Number), Number)((1, 2), 3)  =  true
×(×(Number, Number), Number)(1, 2, 3)    =  false
```

It is written in front of its arguments, because `A(×)` calls the type `A` (section 1).

`sub` compares products part by part. A type can refer to itself in a part, as in a list (section 8):

```
Pairs:  fn(a, fn(x, or(a(x), ×(defer(Pairs(a)), defer(Pairs(a)))(x))))

Pairs(Number)((1, 2), 3)            =  true
sub(Pairs(Integer), Pairs(Number))  =  true
```

### The Type of Functions

`functions(A, B)` is the type of the functions that give a member of `B` for every member of `A`. `→` is another name for it. Like `×`, it is written in front of its arguments:

```
=(→, functions)  =  true

→(Number, Number)(neg)                             =  true
→(Number, Bool)(neg)                               =  false
→(Number, Number)(fn(x, 1(/, x)))                  =  false    -- there is no 1/0
→(diff(Number, {0}), Number)(fn(x, 1(/, x)))       =  true
→(×(Number, Number), Number)(+)                    =  true
```

What the function does with other values does not matter. So a function can have many of these types, and a map is a function here too:

```
→({1, 3}, Number)(map((1, 2), (3, 4)))  =  true
```

The answer is a claim about every member of `A`, so it is found in the same way as the answer of `sub`: `→(A, B)(f)` asks whether `sub(A, fn(x, B(f(x))))`. If that cannot be decided, it is an error, as for `sub`. `f` has to give a result for every member of `A`, so a function that never ends for some of them is not a member. Whether it ends is not always known.

`sub` turns the first type around. A function that accepts more and gives less can take the place of another:

```
sub(→(Number, Integer), →(Integer, Number))  =  true
sub(→(Number, Number), →(Number, Integer))   =  false
```

If `A` and `B` are finite, there are finitely many ways to give every member of `A` a member of `B`, and a law about functions is checked for all of them:

```
Bool:  {true, false}

proof((f: →(Bool, Bool), x: Bool), =(f(f(f(x))), f(x)))    -- passed
proof((f: →(Bool, Bool), x: Bool), =(f(f(x)), x))          -- rejected
```

For other types there is one thing to know about a function: for the same argument it gives the same result, which is in `B`. Many laws need no more than that:

```
Functions:  functions(Number, Number)

proof((f: Functions, g: Functions, x: Number), (f(x) + g(x)) = (g(x) + f(x)))       -- passed
proof((f: Functions, x: Number, y: Number, x = y), f(x) = f(y))                     -- passed
proof((f: Functions, xs: List(Number)), len(lmap(f, xs)) = len(xs))                   -- passed
proof((f: Functions, g: Functions, x: Number), f(g(x)) = g(f(x)))                   -- rejected
```

A condition can be about all values of a type, and so can a claim. Both are written with `sub`:

```
Positive:  fn(f, sub(Number, fn(x, f(x) > 0)))

proof((f: Functions, Positive(f)), f(1) > 0)                                            -- passed
proof((f: Functions, Positive(f)), Positive(fn(x, f(x + 1) + f(2 * x))))                -- passed
proof((f: Functions, Positive(f)), f(1) > 1)                                            -- rejected
```

Such a condition is used for the values that the functions in the law are asked for, here `1`, `x + 1` and `2 * x`, at most 8 of them. If something would have to be more than 0 for the claim to fail, a quarter of it is tried as a value too. With that, two numbers that are at most `e` apart for every `e > 0` are equal. If a proof needs another value, name it as a variable of the law, or use a condition about that value.

This is also how a quotient of functions is made. The type `Real` in `examples/lib/real_laws.axm` has the functions `x` with `x(e)` at most `e` away from one number, and two of these are the same real number if `x(d)` and `y(e)` are at most `d + e` apart for all `d` and `e`.

A Theorem about one value can be a step for all of them. With a Theorem `close` about `x`, `d` and `e`, this step says that it holds for every `d` and `e`:

```
sub(×(Accuracy, Accuracy), fn((d, e), close(x, d, e)))
```

A function that is in the type may do anything with values that are not in `A`. A law that depends on that is never passed.

### What is Taken as True

A proof has to start somewhere. This is all that the kernel (section 8) takes as true without a proof. Everything else that `axm check` passes without a warning follows from it.

| Taken as true | Why |
|---|---|
| **Numbers.** The rules of a field with an order: `+` and `*` in any order, `*` over `+`, a product is 0 only if a part of it is, a square is not negative, and every number is negative, 0 or positive. A character is known by its code. | This is what `Number` means. Fractions are exact, so nothing is rounded |
| **Whole numbers.** Sums and products of whole numbers are whole, there is none between `n` and `n + 1`, and every other number is between two of these. `div` and `mod` by a known number `n > 0` give the `q` and `r` with `a = q * n + r` and `0 ≤ r < n`. | This is what `Integer`, `div` and `mod` mean |
| **Values.** A value has one kind: a number, a character, a Boolean, a tuple, a list, a tagged value, a function, and so on. Tuples and lists are equal if their parts are, and two classes of `S / r` if `r` holds for their members. A Boolean is `true` or `false`. | This is what the values are (sections 7 and 8) |
| **Lists.** A list in `List(T)` ends: it is `[]`, or a first element and a list that is shorter. It is known by its elements in their order, so `++` is associative and `[]` is neutral. | This is what a list is |
| **Functions.** A call gives the body with the arguments in the place of the parameters, and the same argument always gives the same result. The built-in functions do what section 6 says. | There are no side effects (section 13) |
| **Induction.** A law holds for all values if it holds for each one as soon as it holds for all smaller ones. Smaller is a lower whole number, with a lowest one, or a shorter list, or a part of the value. | There is no endless chain of smaller and smaller values |
| **Unknown structures.** Two members of an unknown group are equal if the laws of a group make them equal, and the same for the other structures of section 15. | These laws are the definition of the structure |
| **Unknown types.** A type answers every value with `true` or `false`. | This is what a type is (section 8) |

A program cannot add to this list. That would make it easy to prove something false. What a program wants to assume goes into the assumption of a `proof`, and then it stays part of the `Theorem`, or into an `assumption`, which gives a warning and is listed in every `Theorem` that uses it.

These rules are inside the kernel, because every proof needs them. There is no other axiom yet. If a later part of axm needs one, it comes with axm itself and has to be imported, and a `Theorem` says which of them it uses. A new axiom is only added by a pull request to the repository of axm, so the list stays short and everyone can see where each one comes from.

These parts of axm have to be right for that as well: the kernel itself (`lib/kernel.ml` and `lib/kernel_law.ml`), what reads the program for it (`lib/proven.ml` and the evaluation of the checker), the definitions of the structures (`lib/structure.ml`), the parser, and the exact arithmetic of the library GMP. The part that looks for proofs does not. If it is wrong, the kernel does not follow, and `axm check` says so. When a program runs without `axm check`, the kernel is not asked, and the search has to be right too. The tests compare both with the interpreter, for many values.

For some built-in functions it is also proven that they do what their definition says. This is in `examples/lib/theorems.axm`:

```
append:  fn((xs, ys), if(xs = [], ys, [head(xs)] ++ append(tail(xs), ys)))

proof((xs: List(Number), ys: List(Number)), append(xs, ys) = (xs ++ ys))    -- passed
```

---

## 12. Recursion and Loops

### Recursion that Ends

An error after a call is only certain if the call ends. The checker proves this when some argument gets smaller with every call and cannot do so forever:

- a number that goes down to a bound, or up to one: `n(-, 1)` where `n` is above 0, `div(n, 2)`, `mod(a, b)`
- a finite list that loses elements: `tail(xs)`

This also works for functions that call each other, and for several arguments that take turns:

```
gcd:  fn((a, b), if(=(b, 0), a, gcd(b, mod(a, b))))
```

After recursion that ends, a certain error is rejected, however long the recursion takes:

```
count:  fn(n, if(=(n, 0), "done", count(pred(n))))
[count(200000), 1(+, true)]    -- rejected
```

Recursion for which this is not proven is allowed and gives no warning, because an infinite list or a loop of effects need not end. An error after it is a warning at most. `fact(-1)` never reaches 0, so nothing is proven about it.

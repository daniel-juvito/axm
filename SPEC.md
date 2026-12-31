# axm

> *One axiom. Everything follows.*

> **On main.** This spec describes the whole language as it was designed. Since December 2026, main implements the small core of [CORE.md](CORE.md) and [AXIOMS.md](AXIOMS.md); where they differ, those two files are right. The parts of this spec that are not on the core yet (structures, the checker of section 8, real numbers and the libraries) are implemented on the branch `v0`.

axm is a programming language, a type system, and a proof assistant — all unified under a single primitive: **the map**. It was not designed. It was derived from one question:

> *What if `1` and `+` are both functions?*

From `1(+, 2) = 3`, by following the logic of one idea to its conclusion, the entire language emerged — without ever deciding anything. Everything followed.

---

## The One Axiom

> **Everything is a function.**

Values, operators, types, proofs, programs — all the same thing viewed from different angles. The language has one primitive concept: **the map**. Everything else is derived.

---

## Table of Contents

The rules in short are in [CORE.md](CORE.md), on one page. This file explains the language in full. The other parts of the spec are in their own files, and keep their numbers:

| Section | File |
|---------|------|
| 1. Calling Convention | here |
| 2. Evaluation Strategy | here |
| 3. Operators | here |
| 4. Composition | here |
| 5. Bindings | here |
| 6. Built-in Functions | here; `get` Requires a Domain Proof in [CHECKER.md](CHECKER.md) |
| 7. Everything is a Map | here |
| 8. Types | here; Checking a Program, Operations that Need a Proof and Type Rules in [CHECKER.md](CHECKER.md) |
| 9. Dependent Types | [CHECKER.md](CHECKER.md) |
| 10. Proofs | [CHECKER.md](CHECKER.md) |
| 11. Pattern Matching | here |
| 12. Recursion and Loops | here; Recursion that Ends in [CHECKER.md](CHECKER.md), Common Patterns in [LIBRARY.md](LIBRARY.md) |
| 13. Effects, I/O, and Errors | here; Tagged Unions, Error Handling, Async and Safe Division in [LIBRARY.md](LIBRARY.md) |
| 14. Modules and Import | here |
| 15. Algebraic Structures | [LIBRARY.md](LIBRARY.md) |
| 16. Category Theory | [LIBRARY.md](LIBRARY.md) |
| 17. The Full Collapse | [RATIONALE.md](RATIONALE.md) |
| 18. Implementation Roadmap | [ROADMAP.md](ROADMAP.md) |

---

## 1. Calling Convention

Every value is callable. The universal pattern is:

```
x(op, args...)
```

`x` is the **seed**, `op` is the **operator**, and the call is `op(x, args...)`: the seed is the first argument. What that means with more than one argument is up to `op`, as for any call with more than two values (see Infix below). It is one call, so it gives its value at once:

```
1(+, 2)       = 3    -- +(1, 2)
1(+, 2, 3)    = 6    -- +(1, 2, 3)
10(-, 3, 2)   = 5    -- -(10, 3, 2), which is 10 - (3 + 2)
1(<, 2, 3)    = true -- <(1, 2, 3), which is 1 < 2 and 2 < 3
```

Without arguments, `x(op)` is `op(x)`. For an operator such as `+` that is `x` itself, because `+(x)` is `x`. A function of one argument is called:

```
1(+)          = 1    -- +(1)
1(neg)        = -1   -- neg(1)
3(neg)(abs)   = 3    -- abs(neg(3)): read from the left
```

So for such an `x`, `x(f)` is `f(x)`, which is `ev(x)(f)` of section 16: what `x` does to every function. `op` may be anything that can be called, so also a set or a map, which is then asked about `x`:

```
3(map(_: 7))     =  7
3({1, 3})          =  true
false({2})         =  false    -- {2}(false)
```

`1(neg, 2)` is an error, because `neg` does not combine two values.

In this document `a  =  b` on a line says that both sides are equal. A program says that with `claim` (section 7). `name: value` gives a name its value (section 5).

Results are values. Values are functions. So results are functions — chains flow naturally:

```
1(+, 2)(+, 3)     = 6
1(+, 2)(*, 3)     = 9
"a"(cat, "b")     = "ab"
```

### A Fold Reads a Word

`foldl(op)(x, a, b)` is `op(op(x, a), b)`. It starts in the state `x` and reads the word `[a, b]`, one letter at a time: each letter `a` takes a state `y` to `op(y, a)`. A set of states, a set of letters and such an `op` are a semiautomaton, and the fold gives the state at the end. So `op` needs no law, only a value for each state that it reaches and each letter. It need not be associative, and the letters need not be states. A step is the call `op(y, a)` that it is: the checker rejects it if it surely fails, and warns if it may.

```
2(fn((s, a), s / a), 0)                  -- rejected: division by zero
10(foldl(fn((s, a), s - a)), 3, 2)       =  5
```

A seed does not fold by itself: `x(op, a, b)` is `op(x, a, b)`, so for a function of two arguments it needs `foldl(op)`. `-` and `/` are such folds already (see Binary Functions below).

The prelude names this `act`, for a word that is a list:

```
act:   fn(op, fn((x, w), fold(op, x, w)))
```

The words act on the states from the right. The empty word changes nothing, and reading `u` and then `v` is reading `u ++ v`. The prelude proves both, and that `foldl(op)` reads its arguments after the first as a word:

```
proof((op: →(×(Number, Number), Number), x: Number), act(op)(x, []) = x)
proof((op: →(×(Number, Number), Number), x: Number, u: List(Number), v: List(Number)),
  act(op)(x, u ++ v) = act(op)(act(op)(x, u), v))
proof((op: →(×(Number, Number), Number), x: Number, a: Number, b: Number),
  x(foldl(op), a, b) = act(op)(x, [a, b]))
```

So lists with `++` are a monoid, the free monoid on the letters, and `act(op)` is an action of it on the states. Nothing here makes `x` the same as anything else: `act` only gives the rule of `foldl` a name. `foldr(op)(a, b, x)` is `op(a, op(b, x))`, the same word read from the other end: an action from the left.

### A Call Always Wins

`x(y)` has one meaning for every `x`. If `x` is a function or a map, it is an ordinary call, `get(x, y)`, also when `y` is an operator or starts with one. Types and sets are functions and maps too. Only when `x` is neither, as a number or a list is, does `x(op, args...)` fold:

```
1(+, 2)            =  3        -- 1 is not a function: +(1, 2)
[1](cat, [2])      =  [1, 2]   -- a list is neither
Number(×)          =  false    -- Number is a function: is × a Number? no
fn(x, 7)(+)        =  7        -- called with +
{1}(union, {2})    =  false    -- a set is a function too: is (union, {2}) a member? no
```

A set of values never has a function as a member, so `{1}(union)` is `false` whatever the values are. That is no error, but the checker warns about it, because it is most likely meant as `{1}(union, {2})`. Written with two calls, it is `false({2})`, which is `{2}(false)`, so `false` again:

```
{1}(union)({2})    =  false    -- warning: this is always false
```

So an operator on functions, types, sets or maps is written in front, or between them without brackets (section 3):

```
.(neg, abs)(3)     =  -3
×(Number, String)
union({1}, {2})    =  {1, 2}
<(Even, Number)    =  true
```

`neg(., abs)` is not a composition. It is the call `neg((., abs))`, an error because `(., abs)` is not a number. An effect is a map as well (section 13): write `effect(e1, e2)`, or `e1 effect e2`.

### An Argument List is a Tuple

Every function takes exactly one argument. Writing several builds a tuple:

```
f(a, b)   is   f((a, b))
f()       is   f(())
f(a)      is   f applied to a itself
```

So a function of two arguments is a function of pairs, and any expression that yields a pair can supply both:

```
+(1, 2)              =  +((1, 2))
fst(divmod(7, 2))    =  3
fn(p, p)(1, 2)       =  (1, 2)
```

**Tuples as operands.** In `x(op, args...)` the operands are what stands after `op`, each as it is. A tuple there is one operand:

```
(1,2)(=, (1,2))      =  true     -- compares (1,2) with (1,2)
(1,2)(=, 1, 2)       =  false    -- compares (1,2) with 1 and with 2
```

---

## 2. Evaluation Strategy

axm is **eager by default** — values are evaluated in topological dependency order. Bindings (section 5) are simultaneous declarations, not sequential steps:

```
x:  y(+, 1)    -- x depends on y
y:  2          -- y declared after x, but that is fine
```

The compiler builds a dependency graph and evaluates in the correct order. Circular dependencies without a base case are compile-time errors.

**Map values are lazy.** Building a map evaluates its keys at once. A value is evaluated the first time it is looked up, then cached:

```
m:  map((1, "one"), (2, 1(/, 0)))    -- fine: nothing has asked for key 2
get(m, 1)  =  "one"
get(m, 2)    -- ERROR: division by zero
```

This is why a branch of a pattern match that is not taken never runs.

**`and` and `or` stop early.** They evaluate their arguments from the left. `and` stops at the first `false`, `or` at the first `true`, and the arguments after that are never evaluated:

```
and(false, 1(/, 0))    =  false
or(true, 1(/, 0))      =  true
false(and, 1(/, 0))    =  false
```

**`defer` suspends evaluation explicitly:**

```
defer(x)    -- suspend x, do not evaluate yet
force(x)    -- evaluate a deferred value
```

A pure deferred value is evaluated at most once, when forced, then cached. Only pure values are cached. An I/O effect runs again every time the runtime reaches it (section 13), and a `defer` whose result is still deferred keeps nothing, because there is no value to keep yet. This is what lets an effect loop run in constant memory.

**When a deferred value is forced.** A pure deferred value is forced whenever its value is needed: when it is called, compared, used as a map key, or passed to a built-in function that inspects it. `force` is only needed to ask for the value explicitly. A deferred I/O effect is never forced this way; only the runtime executes it (section 13).

**Infinite structures use `defer`:**

```
naturals:  cat([0], defer(lmap(inc, naturals)))
take(5, naturals)  =  [0,1,2,3,4]
```

This works because `lmap` defers its own tail (section 12).

**A parameter written `defer(x)` waits.** Its argument is computed when the function first uses `x`, at most once, and never if it does not use it. The caller writes the argument as usual:

```
unless:   fn((c, defer(a), defer(b)), if(c, b, a))
implies:  fn((p, defer(q)), if(p, q, true))

unless(true, 1(/, 0), 5)      =  5
implies(false, 1(/, 0) = 1)   =  true
unless(false, 1(/, 0), 5)     -- ERROR: division by zero
```

So a program can have its own functions that work like `if`, `and` and `or`. The checker follows such a function in the place of its call, so in `unless(x = 0, 1/x, 0)` it knows that `x` is not 0 in `1/x`. If the function calls itself, the checker follows it as any other function and knows less.

- Only an argument that is written in the call can wait. In `p: (true, 1, 1(/, 0))` and `unless(p)`, the tuple `p` is computed first. `and` and `or` do the same.
- A function that passes its argument on needs the mark too: `fn((c, a, b), unless(c, a, b))` computes `a` and `b` before it calls `unless`.
- After a claim such as `Monoid(T, op, e)`, `op(a, b, c)` is `op(op(a, b), c)`, so `c` may be left out as well.
- `=` cannot decide whether such a function is equal to another function. `fn(defer(a), true)(1(/, 0))` is `true`, and `fn(a, true)(1(/, 0))` is an error, so the two are not the same, although they agree on all values.

---

## 3. Operators

### Variadic Monoids

Every built-in operator is a fold over its own domain, carrying its identity element inside:

```
op()        -- returns identity element
op(x)       -- returns x unchanged
op(x, y)    -- base binary operation
op(x, y, z) -- fold: op(op(x,y), z)
```

### Built-in Operators

| Operator | Domain   | Identity | Operation            |
|----------|----------|----------|----------------------|
| `+`      | Number   | `0`      | addition             |
| `*`      | Number   | `1`      | multiplication       |
| `.`      | Function | `id`     | composition (r-to-l) |
| `..`     | Function | `id`     | composition (l-to-r) |
| `and`    | Boolean  | `true`   | conjunction          |
| `or`     | Boolean  | `false`  | disjunction          |
| `cat`, `++` | List  | `[]`     | concatenation        |
| `union`  | Set/Map  | `∅`      | union                |
| `inter`  | Set/Map  | `U`      | intersection         |

`++` is another name for `cat`, as `×` is for `product`:

```
"ab" ++ "c"        =  "abc"
[1] ++ [2] ++ [3]  =  [1, 2, 3]
++()               =  []
=(++, cat)         =  true
```

`++` is always one symbol. For a `+` in front of another one, put a space between them: `2 + +(1)` is 3, and `2 ++(1)` is an error.

`union` and `inter` keep the left value when both maps have a key. This is associative and forces no value. It is commutative on sets, but not on maps in general:

```
union(map((1, "a")), map((1, "b")))(1)  =  "a"
```

A key mapped to `false` is not a member (section 8). So when both values are Boolean, `union` answers with `or` and `inter` with `and`:

```
union(map((1, false)), map((1, true)))(1)  =  true
union(map(("debug", false)), map(("debug", true)))("debug")  =  true
```

### Binary Functions

`-`, `/`, `<`, `>` and `≠` are written with symbols but are not operators. They have no identity element and are not associative. Each is a function of two arguments, and each takes more, in a way that follows from the one with two (see Infix below). `<`, `>` and `≠` are relations, so with more values they ask about every pair: `≠(1, 2, 3)` says that all three differ. `-` and `/` fold from the left, because `x - a - b` is `x - (a + b)` and `x / a / b` is `x / (a * b)`: `-` is an action of `(Number, +, 0)` on the numbers from the right, and `/` one of the numbers without 0 with `*`. So no inverse is needed:

```
-(10, 3)       =  7
10(-, 3)       =  7
-(8, 3, 2)     =  3    -- (8 - 3) - 2, which is 8 - (3 + 2)
10(-, 3, 2)    =  5    -- -(10, 3, 2)
/(12, 3, 2)    =  2    -- (12 / 3) / 2, which is 12 / (3 * 2)
-(3)                   -- ERROR: needs two arguments, use neg(3)
≠(1, 2, 3)     =  true
≠(1, 2, 1)     =  false  -- 1 and 1 do not differ
```

`/(x, a, b)` is a division by zero if `a` or `b` is 0, which is to say if `a * b` is.

If the first argument is a type or a set, `/` gives a quotient type (section 15).

### Infix — `a op b`

Every operator and every function of two arguments can stand between two values. `a op b` is another way to write `op(a, b)`:

```
8 - 3                =  5
7 mod 5              =  2
"a" cat "b"          =  "ab"
{1} union {2}        =  {1, 2}
(Number × String)((1, "a"))  =  true
```

With more values, `a op b op c` is `op(a, b, c)`, and `x(op, a, b)` is the same call. The parser does not need to know what `op` is: the meaning comes from what `op` does with more than two arguments. That form must follow from the one with two, so that no brackets are needed, and there are five ways for it to.

**The operator is associative.** Then it does not matter where the brackets would go:

```
1 + 2 + 3            =  6
[1] cat [2] cat [3]  =  [1, 2, 3]
(neg . abs)(3)       =  -3
(neg .. abs)(3)      =  3
```

**It is a relation.** Then it asks about every two of the values in their order: `r(a, b, c)` is `and(r(a, b), r(a, c), r(b, c))`. For a transitive relation that is the same as asking the neighbours, since from `a < b < c` follows `a < c`:

```
1 < 2 < 3            =  true     -- 1 < 2 and 2 < 3
1 < 5 < 3            =  false
2 = 2 = 2            =  true
<(1, 2, 3)           =  true
{1} < {1, 2} < Number  =  true
```

The built-in transitive relations are `=`, `<`, `>` and `sub`. `≠` is not transitive, and there the pairs that are not neighbours count too: `a ≠ b ≠ c` says that all three differ. `/=` is another way to write `≠`. That not all of them are equal is `not(a = b = c)`:

```
1 ≠ 2 ≠ 3            =  true
1 ≠ 2 ≠ 1            =  false    -- 1 and 1 do not differ
1 /= 2               =  true
not(1 = 1 = 2)       =  true
```

**It is a right action, folded from the left.** `x op a op b` is `op(op(x, a), b)`, and that is `x op (a ∘ b)` for the operation `∘` of a monoid. So the letters may be combined first, and the form with more arguments follows from the one with two:

```
8 - 3 - 2            =  3        -- 8 - (3 + 2)
12 / 3 / 2           =  2        -- 12 / (3 * 2)
```

**It is folded from the right.** `A → B → C` is `A → (B → C)`, the functions that take an `A` and give a function from `B` to `C`. `(A × B) → C` takes both at once, and is written with brackets. The two are isomorphic, by currying, but not the same. `->` is another way to write `→`:

```
Number → Number → Number  =  Number → (Number → Number)
(Number -> Number)(neg)   =  true
```

**It is associative up to an isomorphism.** `A × B × C` is `×(A, B, C)`, the triples `(a, b, c)`. It is no fold: `(A × B) × C` and `A × (B × C)` are other types, which are written with brackets, and each is isomorphic to it. A function of three parameters, as `fn((x, y, z), ...)`, takes a member of `A × B × C`:

```
(Number × Number × Number)((1, 2, 3))   =  true
((Number × Number) × Number)((1, 2, 3)) =  false    -- its members are ((1, 2), 3)
```

Anything else needs brackets:

```
7 mod 5 mod 2    -- ERROR: `mod` is not known to be associative or transitive
```

A function of the program can stand in such a chain if it is claimed to be associative or transitive (see User-Defined Operators below), or if it is made by `foldl` or `foldr`. These two turn a function `f` of two arguments into one of any number, folded from the left or from the right, so they say which way to read it:

```
claim(Semigroup(Number, max), 3 max 5 max 4)  =  5
claim(Transitive(Number, le), 1 le 2 le 2)    =  true
let(minus: foldl(fn((x, y), x - y)), 10 minus 3 minus 2)  =  5
let(minus: foldr(fn((x, y), x - y)), 10 minus 3 minus 2)  =  9
```

A function of the program that takes any number of arguments in some other way is not chainable, because what it does with three need not follow from what it does with two. The mean of two numbers is an example: the mean of the mean of 1 and 2 and of 3 is 9/4, but the mean of 1, 2 and 3 is 2. So `avg` stays a function that is called:

```
avg:   fn((x, y), (x + y) / 2)

1 avg 2 avg 3    -- ERROR: `avg` is not known to be associative or transitive
```

There is no precedence. Two different operators next to each other are an error, and brackets say what is meant:

```
1 + (2 * 3)    =  7
(1 + 2) * 3    =  9
1 + 2 * 3      -- ERROR: `*` after `+` needs brackets
(1 + 2) = 3    =  true
```

A call binds tighter, so `f(x) + g(y)` is `+(f(x), g(y))`. A pair binds less tight, so `x: 1 + 2` gives `x` the value 3.

`n -1` is an error, because `-1` is a number. Write `n - 1`. `x(op, y)` is a call, so it binds tighter too: `2 * 3(+, 1)` is `*(2, 3(+, 1))`, which is 8. Brackets around it are allowed but not needed.

All values of a chain are evaluated first, as for any call. Only `and` and `or` stop early.

### `=` is a Relation

`=` takes any number of arguments, like an operator, but it is a relation and not a monoid. `=(x, y, z)` asks whether all of its arguments are the same (section 5). It is not a fold, because `=` is not associative:

```
=(=(1, 2), false)    =  true     -- =(false, false)
=(1, =(2, false))    =  false    -- =(1, false)
```

So anything that needs a monoid rejects it: `sum(=, xs)` is an error (section 15).

### Overloading

Some symbols dispatch by domain — same symbol, different behavior:

| Symbol   | Domain           | Operation          |
|----------|------------------|--------------------|
| `<`      | (Number, Number) | numeric less-than  |
| `<`      | (Char, Char)     | less-than of the codes |
| `<`      | (Type, Type)     | strict subtype     |
| `<`      | (Set, Set)       | strict subset      |
| `-`      | (Number, Number) | subtraction        |
| `-`      | (Char, Char)     | difference of the codes, a Number |
| `=`      | (Number, Number) | numeric equality   |
| `=`      | (Type, Type)     | type equality      |
| `=`      | (a, a)           | structural equality|

Overloading is a map of domain pairs to implementations. Calling `op(x,y)` uses the entry `(A, B)` for which `A(x)` and `B(y)` — if there is one, valid; if there is none, type error.

### User-Defined Operators

An ordinary function needs no proof. It can be called, and used in a chain, because a chain is a series of calls from the left:

```
max:  fn((x,y), get(map((true, x), (false, y)), x(>, y)))

max(1, 3)          =  3
1(max, 3)(max, 2)  =  3
1(foldl(max), 3, 2)  =  3
```

An operator is an ordinary function too. What makes `op(x, y, z)` meaningful is that `op` is associative: only then do `op(op(x,y),z)` and `op(x,op(y,z))` agree. For `-` they do not: `(10 - 3) - 2` is 5 and `10 - (3 - 2)` is 9. So a function of two arguments accepts more than two only if the program claims that it is associative. The claim says for which type `T`, and names a structure (section 15):

```
claim(Semigroup(T, op), body)      -- op stays inside T and is associative
claim(Monoid(T, op, e), body)      -- and e is neutral
```

A relation can be claimed to be transitive instead: if `r(x, y)` and `r(y, z)`, then `r(x, z)`. `Equivalence(T, r)` claims that too (section 15).

```
le:   fn((x, y), not(x > y))

claim(Transitive(Number, le), le(1, 2, 2))    =  true     -- le(1, 2) and le(2, 2)
claim(Transitive(Number, le), 1 le 3 le 2)    =  false
```

In `body`, `op` may then take more than two arguments.

What `op(x, y, z)` does depends on the claim:

| Claim | `op(x, y, z)` |
|-------|---------------|
| none | rejected: `op` takes two arguments |
| has a counterexample | the claim itself is rejected |
| not proven | the claim itself is rejected |
| proven | the fold `op(op(x, y), z)`. `x`, `y` and `z` must be in `T`: values that are not are an error |
| assumed, as in `claim(assumption((), Semigroup(T, op)), body)` | the same fold, with the warning of the assumption. A counterexample rejects it (section 10) |

A claim that the checker cannot prove by itself needs a proof from the program, written before it (section 10). Only what depends on something that is not known before the program runs, such as the text of a file, gives a warning instead. It is an error when the program gets there and it is not so.

For a claim `Transitive(T, op)` it is the same, with `and(op(x, y), op(y, z))` in place of the fold. A function that is claimed to be both has two meanings with three arguments, so there that is an error. Equality of Booleans is an example: `=(=(false, true), false)` is `true`, but the three values are not equal.

`x op y op z` and `x(op, y, z)` mean the same. The other forms need no claim. `op(x, y)` and `x op y` are a plain call, `x(op, y)(op, z)` says itself that it is read from the left, and so does `x(foldl(op), y, z)`. The forms with a seed are for values that are not functions or maps (section 1).

**`op()`** is the identity `e` that a claim such as `Monoid(T, op, e)` gives, just as `+()` is 0. Without such a claim it is an error, because `op` takes two arguments. An operation can be a monoid on several types. If the claims then give different identities, `op()` is an error, because it does not say which type is meant. A function of one parameter takes `()` like any other value, so there `op()` stays a plain call.

**How a run knows the claim.** The interpreter reads the claims of a `claim` before it evaluates anything in it, and marks the functions that they name. The checker does the same, so both reject the same calls with the same error. `Monoid`, `Group` and `Abelian` include the claim of a semigroup, so they do the same, and so do the structures with more operations, for each operation that they name. Three rules keep this predictable:

- `claim(Semigroup(T, op), body)` gives the mark to `op` in the body, and in the other claims next to it. The function outside stays as it is. So the claim can be about any function that has a name there, also a parameter or an import:

```
fold3:   fn((T, op), claim(Semigroup(T, op), op(1, 3, 2)))
```

- There the mark belongs to the function and not to its name. `op` can be passed on, and still folds. If the body of a file exports it, it folds in the files that import it too.
- A claim only turns an error into a result. It never changes a result, because calls that work without it do not look at it.

**Example — `max`** has no identity on `Number`, because no number is less than all others. So `(Number, max)` is a semigroup and not a monoid:

```
claim(Semigroup(Number, max), max(1, 3, 2))  =  3
claim(Semigroup(Number, max), max())    -- ERROR: max takes two arguments
```

`-∞` is not a Number. Where an identity is needed, make a type that has one, and a function that gives it for `()`:

```
NegInf:    map(("neginf", ()))
Extended:  union(Number, {(NegInf)})
join:      fn((x,y), if(=(x, NegInf), y, if(=(y, NegInf), x, max(x, y))))
emax:      fn(p, if(=(p, ()), NegInf, join(p)))

emax()      =  NegInf
emax(1, 3)  =  3

Semigroup(Extended, join)       =  true
Monoid(Extended, emax, NegInf)  =  true
```

`emax` takes all its arguments as one tuple `p` and passes them on. So `emax(1, 3, 2)` is `join(1, 3, 2)`, and it is `join` that needs the claim, around the definition of `emax`.

The claim can also be about `join` itself. In the body of `claim(Monoid(Extended, join, NegInf), ...)`, `join()` is `NegInf`, and `emax` is not needed.

---

## 4. Composition

### Right-to-Left — `.`

```
.(f, g)(x)    =  f(g(x))      -- g first, then f
.(f, g, h)    =  f ∘ g ∘ h   -- right fold
.()           =  id
```

### Left-to-Right — `..`

```
..(f, g)(x)   =  g(f(x))      -- f first, then g
..(f, g, h)   =  h ∘ g ∘ f   -- left fold, pipeline order
..()          =  id
```

`..` reads in execution order — generally preferred for clarity:

```
..(square, double, inc)(3)  =  19   -- 3²=9, 9*2=18, 18+1=19
```

### No Arity Rule

Composition has no arity rule of its own. `.(f, g)(x)` is valid exactly when `f(g(x))` is. As with any call, a pair returned by `g` fills two arguments of `f`:

```
.(neg, abs)(-3)                =  -3
.(cat, split(2))([1,2,3])      =  [1,2,3]    -- cat([1,2], [3])
.(+, neg)(3)                   =  -3         -- +(x) = x
.(swap, neg)(3)                              -- ERROR: swap needs two arguments
```

### Relation to `..`

```
..(f, g)  =  .(g, f)    -- left composition is . with arguments flipped
id        =  .()  =  ..()
```

---

## 5. Bindings

Bindings are immutable declarations of simultaneous truth — not sequential assignments:

```
x:  1
y:  x(+, 1)    -- y = 2
z:  y(*, x)    -- z = 2
```

These three lines are not steps. They are simultaneous facts. Order does not matter.

`name: value` binds a name. Lines like these can be typed in a session, one after the other. In a file they are the entries of one `let` (section 7), with the expression that they are for at the end:

```
let(x: 1, y: x(+, 1), z: y(*, x), z)  =  2
```

`=` does not bind anything, because it is a function that compares. So `x = 1` is an error. The arrow makes a pair, `(x, 1)` (section 7).

### Unification

`=` is a variadic relation (section 3):

```
=()        =  true    -- nothing to compare
=(x)       =  true    -- trivially true
=(x, y)    =  x and y are the same
=(x, y, z) =  x, y, and z are all the same
```

The result is always a Boolean, or an error where it cannot be decided (below). `=` is reflexive, symmetric and transitive.

Rebinding is a contradiction — a compile-time unification failure:

```
x:  1
x:  2    -- ERROR: unification of 1 and 2 fails
```

Whether two functions are equal is undecidable, so comparing two different functions is an error, not `false`. A function is equal to itself. The same holds for I/O effects:

```
=(neg, neg)    =  true
=(neg, abs)    -- ERROR: cannot decide whether two functions are equal
```

Types are the exception. `=` on two functions that are types is `sub` in both directions (section 8).

### `_` — Wildcard

`_` means **matches anything**. It is written in a pattern:

```
map((1, "one"), (_, "other"))    -- as a key: matches any other key (section 11)
fn((_, y), y)                -- as a parameter: accepts anything, binds nothing
```

`_` is only a pattern and not a value, so it is an error anywhere else:

```
=(_, 10)     -- ERROR: `_` is not a value
```

If `_` were a value that equals everything, `=` would not be transitive: 1 would equal `_`, and `_` would equal 2.

`_` is not a sentinel for missing values. Looking up a key that a map does not have is a type error unless the map has a `_` key.

---

## 6. Built-in Functions

Built-in functions are plain functions — not monoid operators. No proofs required.

### Arity 1 → 1

```
neg(x)     =  -x
abs(x)     =  |x|
not(x)     =  ¬x
succ(x)    =  x + 1
pred(x)    =  x - 1
head(xs)   =  first element of xs
tail(xs)   =  all but first element
len(xs)    =  length of xs
show(x)    =  x as text
code(c)    =  the number of the character c
char(n)    =  the character with the number n   (needs a code point, see section 8)
```

`show` takes a number, a Char, a Boolean, or a tuple or list of these, `()` included. The text is what a program would say:

```
show(27)                      =  "27"
show(-1(/, 3))                =  "-1/3"
show([1, 2, 3])               =  "[1, 2, 3]"
cat("n = ", show(27))         =  "n = 27"
"n = " ++ show(27) ++ "!"     =  "n = 27!"
show("Hi")                    =  "\"Hi\""
show(["ab", "c"])             =  "[\"ab\", \"c\"]"
```

Equal values have the same text. So `show("")` is `"[]"`, because `"" = []`. A function, a map or an effect is an error: the same map can be written in several ways, and for functions it is not always known whether they are the same.

### Arity 2 → 1

```
div(x, y)  =  quotient of x / y
mod(x, y)  =  remainder of x / y
fst(x, y)  =  x
snd(x, y)  =  y
get(M, k)  =  value at key k in map M  (needs k ∈ domain(M))
```

### Arity (A, A → B) → (A → B)

```
on(A, f)  =  f, but only for members of A     -- in mathematics f|A, the restriction of f to A
```

`on(A, f)(x)` is `f(x)` if `x` is in `A`, and an error if it is not. `A` is a type or a set. This is how a function says what it needs from its argument:

```
Positive:  fn(x, and(Number(x), x(>, 0)))
inverted:  on(Positive, fn(x, 1(/, x)))

inverted(4)     =  1/4
inverted(0)     -- ERROR: Number 0 is not in the domain
```

If it cannot be decided whether `x` is in `A`, the checker gives a warning and the program goes on with `f(x)`. A structure such as `Group` in place of `A` is stricter: what is not proven to be one is an error (section 15).

### Arity 2 → 2

```
divmod(x, y)  =  (div(x,y), mod(x,y))   -- pair, more fundamental than div/mod
swap(x, y)    =  (y, x)
```

Division is Euclidean: `x = y * div(x, y) + mod(x, y)`, where `div(x, y)` is a whole number and `0 <= mod(x, y) < abs(y)`. The remainder is never negative:

```
divmod(7, 2)     =  (3, 1)
divmod(-7, 2)    =  (-4, 1)
divmod(7, -2)    =  (-3, 1)
divmod(-7, -2)   =  (4, 1)
```

`div` and `mod` are projections of `divmod`:

```
div(x, y)  =  fst(divmod(x, y))
mod(x, y)  =  snd(divmod(x, y))
```

### Arity 3 → 1

```
fold(op, acc, xs)  =  op(...op(op(acc, x1), x2)..., xn)    -- from the left (section 12)
```

### Arity (Number, a) → aⁿ

```
duplicate(n, x)  =  (x, x, ..., x)    -- n copies of x
duplicate(2, 3)  =  (3, 3)
duplicate(2)     -- partial: a -> (a, a)
```

### Arity (List(a), Number) → (List(a), List(a))

```
split(xs, n)  =  (xs[0..n-1], xs[n..])
split([1,2,3,4], 2)  =  ([1,2], [3,4])
```

### `get` Requires a Domain Proof

*This part is in [CHECKER.md](CHECKER.md).*

---

## 7. Everything is a Map

A map is the one data structure in axm:

```
map()                  =  ∅             -- empty map
map((k, v))            =  {k -> v}
map((k1,v1), (k2,v2))  =  {k1->v1, k2->v2}
```

Keys are evaluated when the map is built. Values are evaluated on first lookup and cached (section 2).

A key may appear only once in `map(...)`. A repeated key is an error even if both values are the same, because finding out would force them:

```
map((1, "a"), (1, "b"))    -- ERROR: key 1 is bound twice
```

A name is always a variable, also as a key. A key that is a text has quotes, like every other text:

```
let((k, 5), map((k, "five"), ("k", "a text")))  =  map((5, "five"), ("k", "a text"))
map(("double", 2))("double")  =  2
```

### `fn` Writes a Function

A function is a map too, but its entries are given by a rule instead of a list. The two are written differently:

```
map((k1,v1), (k2,v2))  -- data: the entries are listed
fn(x, body)            -- function: body, for every x
fn((x,y), body)        -- function of two arguments, keyed by pairs
fn((), body)           -- function of no arguments
```

`fn` is only notation. `fn(x, body)` is the map that sends every `x` to `body`, and everything said about maps applies to it. `map(...)` never means a function by rule, so `map((x, 1))` is the one-entry map with key `x`.

### `let` Names a Value

`fn` makes a function and gives it no name. `let` gives names to values inside an expression, and then the expression they are for:

```
let((x, 5), x(*, x))                        =  25
let((x, 2), (y, x(+, 1)), x(*, y))          =  6
let(((q, r), divmod(27, 10)), q(+, r))    =  9       -- a tuple, taken apart
```

All names of one `let` see each other (section 5). They are simultaneous facts, so their order does not matter, and functions can call themselves and each other:

```
let((y, x(+, 1)), (x, 2), y)                =  3

let(
  (even,  fn(n, if(=(n, 0), true, odd(n(-, 1))))),
  (odd,   fn(n, if(=(n, 0), false, even(n(-, 1))))),
  even(10)
)
```

If no value uses a name that comes later, or its own name, `let` is the same as calling a function:

```
let((x, value), body)  =  fn(x, body)(value)
```

Names from a file are bound with `import` (section 14).

Four rules hold for the names:

- Every value is evaluated once, before the body, even if the body does not use it. `let((x, 1(/, 0)), 5)` is an error. `let((x, defer(1(/, 0))), 5)` is `5`.
- A value that needs itself is an error: `let((x, x(+, 1)), x)` is a circular dependency, also if there is an `x` outside.
- A name that is bound twice needs equal values, so `let((x, 1), (x, 2), x)` is an error. A name from a tuple can be bound only once.
- The names exist only inside the `let`. There they hide the same names from outside.

### `a: b` Is a Pair

`a: b` is another way to write `(a, b)`, for places where the first part leads to the second. A space before `:` is allowed, so `a : b` is the same pair:

```
=(1: "one", (1, "one"))  =  true
let(x: 2, y: x(+, 1), x(*, y))  =  6
map(1: "one", _: "other")(5)  =  "other"
1: 2: 3    -- ERROR: (1: 2): 3 and 1: (2: 3) are different pairs
```

It can stand wherever an argument, a part of a list, a set or a tuple, or the value of a binding can.

It says nothing about functions. The set of functions from `A` to `B` is written `→(A, B)`.

It is no type annotation either: `x: Number` is the pair `(x, Number)`. That `x` is a `Number` is written `Number(x)`. Only in the assumption of `proof` and `assumption` (section 10) does `x: T` say that `x` is any member of `T`, and there it is still the pair.

`=>` and `↦` wrote the pair before. They are errors now, with a message that points to `a: b`.

### `claim` States What Must Hold

`claim(a, b, body)` checks that `a` and `b` are true, and then is `body`. A claim that is false rejects the program:

```
let(
  (max, fn((x,y), if(x(>, y), x, y))),
  claim(
    Semigroup(Number, max),
    =(max(1, 3), 3),
    max(1, 3, 2)
  )
)
```

- A claim is an expression that has to be `true`. For an equality it is `=(a, b)`. `proof(x: T, law(x))` can stand there too.
- What is claimed about a function holds in the body, and in the other claims next to it. There `max` may take more than two arguments (section 3). Outside `claim` it may not.
- In a session, `claim(a)` without a body holds for all lines after it. There it marks only functions that the session itself defines.
- The claims of one `claim` are checked together, and with those of a `claim` that is its body, as in `claim(a = 1, claim(a = 2, a))`. If they are about values that are not known, such as the parameters of a function, and no value makes all of them true, that is a warning: the function fails whenever it is called, but it may never be called. The warning says which claims contradict each other. A claim that is never true on its own gets the warning too. Not every such contradiction is found, and when none is found the claims may still contradict each other:

```
f:   fn(a, claim(a = 1, a = 2, a))          -- warning: the two claims cannot both be true
g:   fn(a, claim(3 < a, a < 2, a))          -- warning as well
h:   fn(a, claim(0 < a, a < 10, a))         -- no warning: a = 5 makes both true
k:   fn(s, claim(s = "x", claim(s = "y", s)))    -- warning as well
f(1)                                          -- ERROR: unification of 1 and 2 fails
```

- A comparison that may be `false` is an ordinary value, and needs no `claim`:

```
first:  fn(xs, let((none, =(xs, [])), if(none, 0, head(xs))))
```

### Special Cases

Everything else is a special case:

```
-- Sets are maps to Boolean
{1, 2, 3}  =  map((1,true), (2,true), (3,true))

-- Strings are List(Char). A Char is a value of its own, not a Number (section 8)
code('a')  =  97
"abc"      =  ['a', 'b', 'c']
""         =  []

-- String is a strict subtype of List(Any)  (section 8)
String  <  List(Any)

-- Functions are infinite maps
neg  =  map((0,0), (1,-1), (2,-2), ...)
+    =  map(((0,0),0), ((0,1),1), ...)

-- Function application is map lookup
f(x)  =  get(f, x)
```

---

## 8. Types

A type is a predicate: a map to Boolean. There is no other kind of type.

```
x ∈ T    means    T(x) = true
```

`x ∈ T` is notation used in this document for that statement, and nothing more. In a program it is written `T(x)`. `x: T` is the pair `(x, T)` (section 7), not a type annotation.

**Every type predicate is total.** It answers `true` or `false` for every value. Outside its domain the answer is `false`, never an error:

```
Even("a")      =  false
Even(3)        =  false
Positive(neg)  =  false
```

A predicate that needs a number therefore asks for one first. `and` stops at the first `false`, so `mod(x, 2)` is never reached for `"a"`:

```
Number                       -- primitive: is it a number?
Char                         -- primitive: is it a character?
Tagged                       -- primitive: does it have a tag, such as ok(1)? (section 13)
Theory                       -- primitive: is it the value of `export(...)`? (section 14)
List(a)                      -- primitive: is it a list whose elements are all of type a?
Integer:   fn(x, and(Number(x), =(mod(x,1), 0)))
String:    List(Char)
Even:      fn(x, and(Number(x), =(mod(x,2), 0)))
Positive:  fn(x, and(Number(x), >(x, 0)))
Any:       fn(_, true)
```

`Integer` and `String` are built in, and mean the same as these definitions. A program can still define such a name itself. Every Integer is a Number, and no Char is:

```
Integer(3)              =  true
Integer(1(/, 2))        =  false
<(Integer, Number)      =  true
sub(Char, Number)       =  false
```

There is one Char for every Unicode scalar value: a whole number from 0 to 1114111 that is not a surrogate (55296 to 57343). `code` and `char` go from one to the other, and each undoes the other. So the two are isomorphic, but not equal:

```
code('H')      =  72
char(72)       =  'H'
'H'(=, 72)     =  false
Char('a')      =  true
Char(97)       =  false
Char("a")      =  false    -- a List; 'a' is a Char
```

`char(-1)` and `char(55296)` are errors, because no character has that number. The checker knows that `code(c)` is the number of a character, so `char(code(c))` needs no proof, and it gives a warning for `char(code(c)(+, 1))`.

Chars have the order of their codes, and the difference of two Chars is a whole number:

```
'a'(<, 'b')      =  true
'c'(-, 'a')      =  2
'a'(-, 'c')      =  -2
'c'(-, 1)        -- ERROR: not defined for a Char and a Number
```

There is no other arithmetic on Chars. To get from one Char to another, go through `code`:

```
upper:  fn(c, let((n, code(c)), if(and(n(>, 96), n(<, 123)), char(n(-, 32)), c)))

lmap(upper, "Hi!")  =  "HI!"
```

`List` alone is not a type. It is a function from a type to a type; the type of all lists is `List(Any)`.

### A Set is a Type

A finite set is a map in which every value is `true`. Called with a value, it says whether the value is a member:

```
{1, 2}(1)    =  true
{1, 2}(5)    =  false
{}(5)        =  false
```

This is about the map and not about how it is written, because `{1, 2}` and `map((1, true), (2, true))` are the same. In every other map, a key that is not there is an error:

```
map((1, "a"))(5)                  -- ERROR: key 5 is not in the domain
map((1, true), (2, false))(5)     -- ERROR: key 5 is not in the domain
```

The kind of key makes no difference. So a record whose fields are all `true` is a set of their names, and so is `ok(true)`, which is `{"ok"}`:

```
map(("debug", true), ("fast", true))("slow")  =  false
ok(true)("err")                               =  false
ok(1)("err")     -- ERROR: key "err" is not in the domain
```

To know that a map is a set, all its values are needed. They are only evaluated when a key is not found, and a value that fails is not `true`.

Where a type is needed, the set stands for its members and nothing else. `has` asks about one value, and also accepts a map to Boolean with a `false` in it:

```
has({1, 2}, 5)   =  false
has(map((1, true), (2, false)), 5)  =  false
has(Number, 5)   =  true
List({1, 2})([1, 2, 1])  =  true
```

So a set `S` is read as `fn(x, has(S, x))` in `List(S)`, `sub`, `<`, `>`, `inter`, `union`, `diff` and `comp`. A map with `_` already answers for every value, and is a type as it is:

```
OneOrTwo:  map((1, true), (2, true), (_, false))
OneOrTwo(5)  =  false
```

A set is only a type if `=` can compare each member with any value. A function cannot be compared, so this is an error:

```
sub({Number}, Any)       -- ERROR: a function cannot be a map key
sub({[Number]}, Any)     -- ERROR: `=` cannot decide
```

A function written in Axm can ask its argument directly, as in `T(x)`, and accepts a set too.

### Numbers are Exact

A Number is an exact fraction, never a rounded one. Rounding would break associativity, and `+` and `*` would no longer be monoids:

```
1(/, 3)(*, 3)    =  1
0.1(+, 0.2)      =  0.3
```

### Type Algebra — Free from Set Operations

```
union(Number, String)    -- Number | String
inter(Number, Positive)  -- positive numbers only
comp(Number)             -- everything NOT a Number
diff(Number, Zero)       -- Numbers excluding 0
```

Each of these gives a new type, a predicate like any other. The parts are asked from the left, and the first that decides is the last one asked:

```
inter(A, B)  =  fn(x, and(A(x), B(x)))
union(A, B)  =  fn(x, or(A(x), B(x)))
comp(A)      =  fn(x, not(A(x)))
diff(A, B)   =  fn(x, and(A(x), not(B(x))))
```

On sets only, `inter`, `union` and `diff` give a set. When a type is among them the result is a type. `comp` always gives a type:

```
diff({1, 2, 3}, {2})  =  {1, 3}
inter(Number, OneOrTwo)(3)  =  false
inter(Number, {1, 2})(3)  =  false
comp({1, 2})(3)  =  true
```

`union` of maps is a map. If one of them has a `_`, so has the result, and it answers `true` where any of them does:

```
union(map((1, false), (_, true)), {1})(1)  =  true
union({1}, map((1, false), (_, true)))(1)  =  true
```

A member mapped to `false` is the same as no member, with or without `_`:

```
inter({1}, map((1, false)))(1)  =  false
diff({1}, map((1, false)))  =  {1}
```

This holds for answers that are `true` or `false`. For other values, `union` and `inter` keep the left value (section 3), and `diff` removes the key.

Types and sets obey the laws of a Boolean algebra. `Any` is the type of everything and `{}` the empty type, and each line says that both sides answer the same for every value:

```
union(A, B)            ≡  union(B, A)                        -- the same for inter
union(union(A, B), C)  ≡  union(A, union(B, C))              -- the same for inter
union(A, A)            ≡  A                                  -- the same for inter
union(A, {})           ≡  A
inter(A, Any)          ≡  A
inter(A, union(B, C))  ≡  union(inter(A, B), inter(A, C))    -- and the other way round
comp(union(A, B))      ≡  inter(comp(A), comp(B))            -- and the other way round
union(A, comp(A))      ≡  Any
inter(A, comp(A))      ≡  {}
```

`≡` is not part of the language. `sub` in both directions says the same, when it can be decided.

### Subtyping is Subset

```
sub(A, B)   -- A ⊆ B, non-strict
A < B       -- A ⊂ B, strict (A ≠ B)

sub(Even, Number)    =  true    -- Even ⊆ Number  ✓
sub(String, List(Any))  =  true    -- String ⊆ List(Any)  ✓
sub(Number, Even)    =  false   ✗
sub(OneOrTwo, Number)  =  true    -- a map with `_` is a type too
<(String, List(Any)) =  true    -- strict, see below  ✓
```

A set can stand on either side, and the empty set `{}` is the empty type:

```
<({1}, {1, 2})       =  true
<({1, 2}, Number)    =  true
<(Number, {1, 2})    =  false
<({}, Number)        =  true
sub({}, {})          =  true
<({}, {})            =  false    -- strict: nothing is less than itself
```

Between finite sets this is decided by looking at the members. Between predicates it is a claim about every possible value, so it has three outcomes:

- **`true`** when it follows from the definitions. `Even` is an `and` that starts with `Number(x)`, so everything in `Even` is in `Number`. Bounds on a number and on the length of a list count too (section 9), and so do `inter`, `union`, `comp` and `diff`: `sub(Even, union(Even, String))` is `true`.
- **`false`** when there is a witness: a value of the first type that is not in the second. `1` is a `Number` but not `Even`.
- **An error** when neither is found. The question is undecidable in general, just like whether two functions are equal.

`A < B` needs both: a proof that `A ⊆ B`, and a witness that is in `B` but not in `A`. For `String < List(Any)` the witness is `[0]`:

```
List(Any)([0])  =  true
String([0])     =  false    -- 0 is a Number, not a Char
```

### Equality of Types

`sub` is a partial order, and two types are equal when each is a subtype of the other:

```
=(A, B)  ≡  and(sub(A, B), sub(B, A))    -- A and B functions

=(Vec(3), Vec(3))  =  true
=(Vec(3), Vec(4))  =  false
=(String, List(Char))  =  true
```

Quotients and classes have an `=` of their own (section 15). One `false` is enough for `false`. If the question cannot be decided it is an error, as for `sub`.

Equal values can replace each other: no function gives different results for them. That sets two limits.

**Only for functions.** A map is compared by its keys and values, also when it is used as a type, because a map can do things that a function cannot, such as being a key. To ask whether two maps are the same type, use `sub` in both directions:

```
=(OneOrTwo, fn(x, or(=(x, 1), =(x, 2))))  =  false
=(OneOrTwo, map((1, true), (2, true), (3, false), (_, false)))  =  false
```

A set is not equal to the same set written with `_` either. Both answer the same for every value, but `domain` accepts only the first, and `diff` gives a set for the first and a function for the second:

```
=({1, 2}, map((1, true), (2, true), (_, false)))  =  false
```

**Only for total functions.** A function that gives anything but `true` or `false` is not a type, so `=(neg, abs)` is still an error. So is a comparison with a function that is found to fail for some value. The second one here fails for `"a"`:

```
=(fn(x, and(Number(x), x(>, 0))), fn(x, and(x(>, 0), Number(x))))    -- ERROR: cannot decide
```

For `true` it must follow from the definitions of both that they answer every value. Here `B` has the same members as `A`, but `B(1000003)` is a division by zero:

```
A: fn(x, and(Number(x), ≠(x, 1000003)))
B: fn(x, and(Number(x), 1(/, x(-, 1000003))(≠, 0), ≠(x, 1000003)))

=(A, B)    -- ERROR: cannot decide
```

For `false` one value is enough that only one of the two has.

### Recursive Types

A type can refer to itself inside a `List`, with or without `defer`:

```
Tree:  fn(a, fn(x, or(a(x), List(defer(Tree(a)))(x))))

sub(Tree(Integer), Tree(Number))  =  true
sub(Tree(Number), Tree(Integer))  =  false
sub(List(defer(Number)), List(Number))  =  true
```

`sub` opens a deferred type when it needs it. Opening a recursive type never ends, so the rule is coinductive: while `sub(A, B)` is being checked, it counts as true if it comes up again for the elements of a list or the parts of a tuple. This is sound because they are smaller than the whole. If it comes up again for the same value, it proves nothing.

### Checking a Program

*This part is in [CHECKER.md](CHECKER.md).*

There is no syntax for type annotations.

### Operations that Need a Proof

*This part is in [CHECKER.md](CHECKER.md).*

### Type Checking is Map Lookup

```
get(Number, 1)    =  true    -- 1 is a Number  ✓
get(Even, 3)      =  false   -- 3 is not Even  ✗
```

### String is List(Char)

String is not a primitive — it is a subtype of List:

```
cat()   =  []  =  ""    -- one identity, two notations
head("abc")  =  'a'     -- list operations work on strings
tail("abc")  =  "bc"
len("abc")   =  3
```

### Type Rules

*This part is in [CHECKER.md](CHECKER.md).*

### Type Membership Tests

Instead of asking "what type is x", axm asks "does x belong to type T":

```
get(Number, x)   =  true/false
get(Even, x)     =  true/false
```

There is no `type(x)` function and no global type registry. A value can belong to many types at once: `Number(4)`, `Even(4)` and `Positive(4)` all hold.

---

## 9. Dependent Types

*This section is in [CHECKER.md](CHECKER.md).*

---

## 10. Proofs

*This section is in [CHECKER.md](CHECKER.md).*

---

## 11. Pattern Matching

Pattern matching is `get` with richer keys — no new primitives needed.

### Exact Match

```
get(map(
  (1,  "one"),
  (2,  "two"),
  (_,  "other")    -- wildcard default
), x)
```

### Boolean Match — `if`

`if` is the eliminator of Bool, one of the axioms ([AXIOMS.md](AXIOMS.md)). It is a special form: only the branch that is taken is computed.

```
if(true, x, y)   =  x
if(false, x, y)  =  y
```

It is not `get(map((true, x), (false, y)), cond)`: looking a key up in a map needs `if` itself, so that definition would go round in a circle. A condition that is not a Boolean is an error, whatever the branches are:

```
if(5, 1, 2)          -- ERROR: if needs a Bool
if(5, true, true)    -- ERROR: if needs a Bool (before December 2026 this was false)
```

Both forms are valid:

```
-- using if
if(=(n,0), 1, n(*, fact(n(-, 1))))

-- using get/map
get(map((0, 1), (_, n(*, fact(n(-, 1))))), n)
```

### Structural Match

Match on shape using `get`, then bind sub-parts with `let`:

```
-- match on xs
get(map(([], "empty"), (_, "non-empty")), xs)

-- bind sub-parts
let(h: head(xs), t: tail(xs), h(+, len(t)))
```

### Type Membership Match

```
get(map(
  (true,  "it is a number"),
  (false, get(map(
           (true,  "it is a string"),
           (false, "something else")
         ), get(String, x)))
), get(Number, x))
```

---

## 12. Recursion and Loops

axm has no loops — mutation is required for a loop counter. All iteration is expressed through recursion.

### Fixed Point — `fix`

```
fix:  fn(f, f(defer(fix(f))))
```

`fix(f)` is the value where `f(x) = x`. The recursive call is deferred — never evaluated until demanded, only in the recursive case:

```
fact(0)   -- base case: defer never forced  ✓
fact(3)   -- recursive case: defer unrolls step by step  ✓
```

Direct recursive bindings are sugar over `fix`:

```
-- sugar (preferred)
fact:  fn(n, get(map(
           (0,  1),
           (_,  n(*, fact(n(-, 1))))
         ), n))

-- desugared
fact:  fix(fn(self, fn(n, get(map(
           (0,  1),
           (_,  n(*, self(n(-, 1))))
         ), n))))
```

### How Deep

A call in tail position can repeat without a limit. Any other call waits until the call inside it gives a value, and a million calls may wait at the same time:

```
sum_to:  fn(n, if(=(n, 0), 0, n(+, sum_to(pred(n)))))
sum_to(100000)  =  5000050000
```

More than that is an error, because the usual cause is a missing base case.

### Recursion that Ends

*This part is in [CHECKER.md](CHECKER.md).*

### Common Patterns

*This part is in [LIBRARY.md](LIBRARY.md).*

---

## 13. Effects, I/O, and Errors

All effects — I/O, errors, async, recursion — are modeled uniformly as **tagged maps sequenced as a monoid**.

### The Three Tags

```
ok(x)     =  map(("ok",       x))    -- success
err(msg)  =  map(("err",      msg))  -- failure
defer(f)  =  map(("deferred", f))    -- suspended computation
```

| Tag | Meaning | Sequence behavior |
|-----|---------|-------------------|
| `ok` | success, value ready | continue, keeping the last value that is not `()` |
| `err` | failure with reason | short circuit: the first `err` wins |
| `deferred` | suspended | force then continue |

The tag table never grows. All effects are expressed with these three.

### Effect Monoid

```
effect()        =  ok(())
effect(e1, e2)  =  get(map(
                     ("ok",        if(=(e1, ok(())), e2, keep(e1, e2))),
                     ("err",       e1),
                     ("deferred",  defer(effect(force(e1), e2)))
                   ), tag(e1))

-- e1 is ok(v) with v other than ()
keep(e1, e2)    =  get(map(
                     ("ok",        if(=(e2, ok(())), e1, e2)),
                     ("err",       e2),
                     ("deferred",  defer(effect(e1, force(e2))))
                   ), tag(e2))
```

The first `err` wins. Without one, the result is the last `ok` value that is not `()`:

```
effect(ok(1), ok(()))      =  ok(1)
effect(ok(1), ok(2))       =  ok(2)
effect(ok(1), err("no"))   =  err("no")
effect(err("a"), err("b")) =  err("a")
```

A sequence with a deferred part is itself deferred. Building it runs nothing, so an `err` on the left stops everything to its right, however the sequence is grouped.

Monoid proofs:

```
effect(ok(()), e)  =  e    ✓   -- left identity
effect(e, ok(()))  =  e    ✓   -- right identity
effect(effect(e1,e2),e3)  =  effect(e1,effect(e2,e3))  ✓   -- associativity
```

### I/O is Named `defer`

```
read(path)      =  defer(fn((), runtime_read(path)))
write(path, x)  =  defer(fn((), runtime_write(path, x)))
log(msg)        =  defer(fn((), runtime_log(msg)))
```

`log` writes a String as it is. For any other value `x` it writes `show(x)`, so `log(12)` writes `12`, and `log` of a function or a map is an error, as with `show`. So text inside a list is written with its quotes. What decides is the value, not how it was made:

```
log("Hi")             -- Hi
log(['H', 'i'])       -- Hi, because it is the same value
log(["ab", "c"])      -- ["ab", "c"]
log([72, 105])        -- [72, 105]
log("")               -- an empty line, and so is log([])
```

axm never touches the world directly. Every I/O is a description — the runtime executes it.

Naming an effect names the description, not its result. The result is never cached, so the effect runs each time it is reached:

```
a:  log("x")
effect(a, a)    -- logs "x" twice
```

### The Runtime is a Map

```
runtime:  map(
              ("read",      fn(path,     ...)),
              ("write",     fn((path,x), ...)),
              ("log",       fn(msg,      ...)),
              ("scheduler", ...)
            )
```

### Effect Loops

Running an effect takes constant stack space, however long the sequence is. A loop is a function that ends in an effect; `defer` keeps the next round from being built too early:

```
countdown:  fn(n, if(=(n, 0),
                ok(()),
                effect(log(n), defer(countdown(n(-, 1))))
              ))
```

### Tagged Unions — Maybe, Either, Effect

### Error Handling is Pattern Matching

### Async

### Safe Division

*These four parts are in [LIBRARY.md](LIBRARY.md).*

---

## 14. Modules and Import

### A File is One Expression

A file has one expression and nothing else. Its value is the value of the file, and `import` gives it a name. There is no special form for definitions, exports or a main function, because `let`, `claim`, `map` and `fn` are enough.

**A library** ends in `export(...)` with the names that others may use. The value of such a file is a Theory: names with their values. The other names stay inside:

```
-- lib/numbers.axm
let(
  max:     fn((x, y), if(x(>, y), x, y)),
  twice:   fn(x, max(x, x)(+, x)),

  claim(
    Semigroup(Number, max),

    export(max)
  )
)
```

`max` folds in every file that imports it, because `export(max)` stands in the body of the claim (section 3).

**A file with parameters** is a file whose expression is a function:

```
-- lib/power.axm
on(Monoid, fn((S, op, e), let(
  twice:   fn(x, op(x, x)),
  four:    fn(x, twice(twice(x))),
  export(four)
)))
```

```
import("lib/power": P, P(Number, *, 1)("four")(3))     -- 81
```

An `import` gives what is in the file, so here `P` is that function. A `let` gives a name to what it returns:

```
import("lib/power": K, let(
  P:      K(Number, *, 1),
  four:   P("four"),

  four(3)
))    -- 81
```

**A program** is any file that is run. What happens depends on its value:

| Value of the file | What `axm file.axm` does |
|-------------------|--------------------------|
| an effect: `ok`, `err` or deferred | runs it. An `err` ends the program with an error |
| a function | calls it with the arguments of the command line, and does the same with the result |
| anything else | prints it |

The arguments are always one `List(String)`, also if there are none or just one:

```
-- axm hello.axm Ani    writes: hello, Ani
on(List(String), fn(args,
  if(=(args, []), err("give a name"), log(cat("hello, ", head(args))))
))
```

A function that does not take a list of texts, such as `lib/power.axm`, is a library and an error when it is run. To write several things, a program uses `effect(log(...), log(...))`.

`axm check file.axm` only checks a file. A function is then not called.

### `export` Gives a Theory

`export(x, y)` is the only way to make a Theory. It takes names, and each stands for itself and for its value:

```
Math:  let(
           double:   fn(x, x(*, 2)),
           square:   fn(x, x(*, x)),
           inc:      fn(x, x(+, 1)),
           export(double, square, inc)
         )
```

A Theory is asked for a name with a text, as a map is. But it is a kind of value of its own, and not a map:

```
Theory(Math)                      =  true
Theory(map(("a", 1)))             =  false
let(a: 1, export(a)("a"))       =  1
let(a: 1, export(a) = map(("a", 1)))         =  false
let(a: 1, b: 2, export(a, b) = export(b, a))  =  true
```

- Two Theories are equal if they export the same names with equal values.
- A name that is not exported is always an error. A map in which every value is `true` is a set, and answers `false` for what is not in it (section 7), but a Theory is never a set.
- So `union`, `inter`, `-`, `on` and the other operations on maps do not take a Theory, and neither does a place that expects a type. `domain` gives the names as a set of texts.
- A name can be exported only once. `export()` is the Theory without names.

```
let(yes: true, export(yes))("no")      -- ERROR: the Theory does not export "no"
```

A file that ends in anything else keeps that value: a map stays a map, and a function stays a function.

### An Interface is a Set

```
MathInterface:  set("double", "square", "inc")

-- a Theory satisfies an interface if interface ⊆ domain(Theory)
sub(MathInterface, domain(Math))  =  true    ✓
```

Missing exports are type errors — caught at compile time.

### Access is `get`

```
Math("double")(3)    =  6
Math("square")(4)    =  16
```

Taking a name from a Theory is function application. A Theory can export another one:

```
Stdlib("Math")("double")(3)  =  6
```

### `import` Names Files

`import` takes files and then a body. Each file gets a name, and the value of the `import` is the value of its body:

```
import(
  "lib/numbers": N(max),       -- N is the Theory of the file, and max is taken from it
  "lib/math":    Math,         -- only the file itself

  max(1, Math("double")(3), 4)
)
```

There are two forms:

```
"m": M          M is the value of the file, whatever that is
"m": M(f, g)    the same, and also    f:   M("f")    and    g:   M("g")
```

So `import` is a `let` whose first values are those of files. The rest follows from that:

- `M` is what is in the file, unchanged. If `one.axm` is `1`, then `import("one": one, one)` is 1, and if a file is a function, `M` is that function.
- `"m": M` is the pair `("m", M)`, so a file can also be written as `("m", M)` or `("m", M(f, g))`. What comes last is the body, also if it is a pair.
- The names in brackets are found by name, so `M(f, g)` and `M(g, f)` are the same.
- They need a Theory. A file with another value, such as a map, a set or a function, only gets a name.
- A name that the Theory does not export is an error, also if it is not used.
- An `import` can stand wherever an expression can, also inside a function. The names count in its body, and an inner name goes before an outer one, or before something built in.
- There is no form for all names of a file. What a file takes from another one can then be read in the file itself, and a new version of a library cannot replace a name without being asked.

A name can be bound only once in one `import`, also if the values are the same. If two files export the same name, one of them is taken through its Theory:

```
import(
  "a": A(max),
  "b": B,
  let(max2: B("max"), max(1, max2(2, 3)))
)
```

In a session, an `import` without a body binds its names for the lines after it.

A path is a text that is written out, so the files are known before the program runs. They are found from the folder of the file that imports them, and `.axm` may be left out.

### `open` Reads a File as an Effect

A path that is computed is known only when the program runs. `open(path)` is an effect that gives `ok(value)` with the value of the file, or `err` if that fails (section 13):

```
load:  fn(name, open(cat("plugins/", name)))
async(load("hello"), fn(M, log(M("title"))))
```

`open` is an effect for a path that is written out too. The checker does not know what such a file contains. The file is read again each time that the effect runs.

### An Error in a Module

If something fails inside an imported file, the message starts with the call in the program that led there. The place in the module follows on a second line:

```
import(
  "lib/prelude": Prelude(max),
  max(1, "a")
)

a.axm:3:3: `>` is not defined for Number 1 and List "a"
  inside lib/prelude.axm:14:23
```

- The program is the file that is run, or what is typed in a session. Every imported file is a module.
- The call is the last one in the program before the error. Calls from one function of a module to another are not listed.
- If a module calls a function of the program and that fails, the place is in the program already, and there is no second line. The same holds for a module that fails while it is loaded.
- A value that is computed later, such as the tail of a list, belongs to the call that made it, and not to the place where it is used.

Warnings of the checker are written in the same way, once for each call. This is only about messages, and changes no value.

### Circular Imports

Bindings are simultaneous truth — circular imports are not a problem as long as there is no infinite recursion without a base case, and both files end in `export(...)`. The Theory of a file is then there before its values are:

```
-- a.axm
import("b": B(g), let(f: fn(x, g(x)), export(f)))

-- b.axm
import("a": A(f), let(g: fn(x, f(x)), export(g)))
```

---

## 15. Algebraic Structures

*This section is in [LIBRARY.md](LIBRARY.md).*

---

## 16. Category Theory

*This section is in [LIBRARY.md](LIBRARY.md).*

---

## 17. The Full Collapse

*This section is in [RATIONALE.md](RATIONALE.md).*

---

## 18. Implementation Roadmap

*This section is in [ROADMAP.md](ROADMAP.md).*

---

## Origin

*This part is in [RATIONALE.md](RATIONALE.md).*

---

*axm — state one truth, derive the rest.*

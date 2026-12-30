# axm

> *One axiom. Everything follows.*

axm is a programming language, a type system, and a proof assistant — all unified under a single primitive: **the map**. It was not designed. It was derived from one question:

> *What if `1` and `+` are both functions?*

From `1(+, 2) = 3`, by following the logic of one idea to its conclusion, the entire language emerged — without ever deciding anything. Everything followed.

---

## The One Axiom

> **Everything is a function.**

Values, operators, types, proofs, programs — all the same thing viewed from different angles. The language has one primitive concept: **the map**. Everything else is derived.

---

## Table of Contents

1. Calling Convention
2. Evaluation Strategy
3. Operators
4. Composition
5. Bindings
6. Built-in Functions
7. Everything is a Map
8. Types
9. Dependent Types
10. Proofs
11. Pattern Matching
12. Recursion and Loops
13. Effects, I/O, and Errors
14. Modules and Import
15. Algebraic Structures
16. Category Theory
17. The Full Collapse
18. Implementation Roadmap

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
3(map(_ => 7))     =  7
3({1, 3})          =  true
false({2})         =  false    -- {2}(false)
```

`1(neg, 2)` is an error, because `neg` does not combine two values.

In this document `a  =  b` on a line says that both sides are equal. A program says that with `claim` (section 7). `name  =>  value` gives a name its value (section 5).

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
act  =>  fn(op, fn((x, w), fold(op, x, w)))
```

The words act on the states from the right. The empty word changes nothing, and reading `u` and then `v` is reading `u ++ v`. The prelude proves both, and that `foldl(op)` reads its arguments after the first as a word:

```
proof((op => →(×(Number, Number), Number), x => Number), act(op)(x, []) = x)
proof((op => →(×(Number, Number), Number), x => Number, u => List(Number), v => List(Number)),
  act(op)(x, u ++ v) = act(op)(act(op)(x, u), v))
proof((op => →(×(Number, Number), Number), x => Number, a => Number, b => Number),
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
x  => y(+, 1)    -- x depends on y
y  => 2          -- y declared after x, but that is fine
```

The compiler builds a dependency graph and evaluates in the correct order. Circular dependencies without a base case are compile-time errors.

**Map values are lazy.** Building a map evaluates its keys at once. A value is evaluated the first time it is looked up, then cached:

```
m  => map((1, "one"), (2, 1(/, 0)))    -- fine: nothing has asked for key 2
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
naturals  => cat([0], defer(lmap(inc, naturals)))
take(5, naturals)  =  [0,1,2,3,4]
```

This works because `lmap` defers its own tail (section 12).

**A parameter written `defer(x)` waits.** Its argument is computed when the function first uses `x`, at most once, and never if it does not use it. The caller writes the argument as usual:

```
unless   => fn((c, defer(a), defer(b)), if(c, b, a))
implies  => fn((p, defer(q)), if(p, q, true))

unless(true, 1(/, 0), 5)      =  5
implies(false, 1(/, 0) = 1)   =  true
unless(false, 1(/, 0), 5)     -- ERROR: division by zero
```

So a program can have its own functions that work like `if`, `and` and `or`. The checker follows such a function in the place of its call, so in `unless(x = 0, 1/x, 0)` it knows that `x` is not 0 in `1/x`. If the function calls itself, the checker follows it as any other function and knows less.

- Only an argument that is written in the call can wait. In `p => (true, 1, 1(/, 0))` and `unless(p)`, the tuple `p` is computed first. `and` and `or` do the same.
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
let(minus => foldl(fn((x, y), x - y)), 10 minus 3 minus 2)  =  5
let(minus => foldr(fn((x, y), x - y)), 10 minus 3 minus 2)  =  9
```

A function of the program that takes any number of arguments in some other way is not chainable, because what it does with three need not follow from what it does with two. The mean of two numbers is an example: the mean of the mean of 1 and 2 and of 3 is 9/4, but the mean of 1, 2 and 3 is 2. So `avg` stays a function that is called:

```
avg  =>  fn((x, y), (x + y) / 2)

1 avg 2 avg 3    -- ERROR: `avg` is not known to be associative or transitive
```

There is no precedence. Two different operators next to each other are an error, and brackets say what is meant:

```
1 + (2 * 3)    =  7
(1 + 2) * 3    =  9
1 + 2 * 3      -- ERROR: `*` after `+` needs brackets
(1 + 2) = 3    =  true
```

A call binds tighter, so `f(x) + g(y)` is `+(f(x), g(y))`. A pair binds less tight, so `x => 1 + 2` gives `x` the value 3.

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

Overloading is a map of domain pairs to implementations. Calling `op(x,y)` uses the entry `(A, B)` for which `x : A` and `y : B` — if there is one, valid; if there is none, type error.

### User-Defined Operators

An ordinary function needs no proof. It can be called, and used in a chain, because a chain is a series of calls from the left:

```
max  => fn((x,y), get(map((true, x), (false, y)), x(>, y)))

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
le  =>  fn((x, y), not(x > y))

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
fold3  =>  fn((T, op), claim(Semigroup(T, op), op(1, 3, 2)))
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
NegInf    => map(("neginf", ()))
Extended  => union(Number, {(NegInf)})
join      => fn((x,y), if(=(x, NegInf), y, if(=(y, NegInf), x, max(x, y))))
emax      => fn(p, if(=(p, ()), NegInf, join(p)))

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
x  => 1
y  => x(+, 1)    -- y = 2
z  => y(*, x)    -- z = 2
```

These three lines are not steps. They are simultaneous facts. Order does not matter.

`name  =>  value` binds a name. Lines like these can be typed in a session, one after the other. In a file they are the entries of one `let` (section 7), with the expression that they are for at the end:

```
let(x => 1, y => x(+, 1), z => y(*, x), z)  =  2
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
x  => 1
x  => 2    -- ERROR: unification of 1 and 2 fails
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
Positive  => fn(x, and(Number(x), x(>, 0)))
inverted  => on(Positive, fn(x, 1(/, x)))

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

```
get  :  (M, k) -> M(k)    where k ∈ domain(M)
```

`k` must be in the domain of `M` — passing a key outside that domain is a type error:

```
get(map((1,2)), 1)   =  2    -- 1 ∈ domain  ✓
get(map((1,2)), 3)   =  ✗    -- TYPE ERROR: 3 ∉ domain
```

The checker looks for the proof in the code around the call, and gives a warning when it finds none (section 8).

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

### `a => b` Is a Pair

`a => b` is another way to write `(a, b)`, for places where the first part leads to the second. `↦` is the same as `=>`:

```
=(1 => "one", (1, "one"))  =  true
let(x => 2, y => x(+, 1), x(*, y))  =  6
map(1 => "one", _ => "other")(5)  =  "other"
1 => 2 => 3    -- ERROR: (1 => 2) => 3 and 1 => (2 => 3) are different pairs
```

It can stand wherever an argument, a part of a list, a set or a tuple, or the value of a binding can.

It says nothing about functions. The set of functions from `A` to `B` is written `→(A, B)`.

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

- A claim is an expression that has to be `true`. For an equality it is `=(a, b)`. `proof(x => T, law(x))` can stand there too.
- What is claimed about a function holds in the body, and in the other claims next to it. There `max` may take more than two arguments (section 3). Outside `claim` it may not.
- In a session, `claim(a)` without a body holds for all lines after it. There it marks only functions that the session itself defines.
- The claims of one `claim` are checked together, and with those of a `claim` that is its body, as in `claim(a = 1, claim(a = 2, a))`. If they are about values that are not known, such as the parameters of a function, and no value makes all of them true, that is a warning: the function fails whenever it is called, but it may never be called. The warning says which claims contradict each other. A claim that is never true on its own gets the warning too. Not every such contradiction is found, and when none is found the claims may still contradict each other:

```
f  =>  fn(a, claim(a = 1, a = 2, a))          -- warning: the two claims cannot both be true
g  =>  fn(a, claim(3 < a, a < 2, a))          -- warning as well
h  =>  fn(a, claim(0 < a, a < 10, a))         -- no warning: a = 5 makes both true
k  =>  fn(s, claim(s = "x", claim(s = "y", s)))    -- warning as well
f(1)                                          -- ERROR: unification of 1 and 2 fails
```

- A comparison that may be `false` is an ordinary value, and needs no `claim`:

```
first  => fn(xs, let((none, =(xs, [])), if(none, 0, head(xs))))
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
x : T    means    T(x) = true
```

`x : T` is notation used in this document for that statement, and nothing more.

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
Integer   => fn(x, and(Number(x), =(mod(x,1), 0)))
String    => List(Char)
Even      => fn(x, and(Number(x), =(mod(x,2), 0)))
Positive  => fn(x, and(Number(x), >(x, 0)))
Any       => fn(_, true)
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
upper  => fn(c, let((n, code(c)), if(and(n(>, 96), n(<, 123)), char(n(-, 32)), c)))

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
OneOrTwo  => map((1, true), (2, true), (_, false))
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
A => fn(x, and(Number(x), ≠(x, 1000003)))
B => fn(x, and(Number(x), 1(/, x(-, 1000003))(≠, 0), ≠(x, 1000003)))

=(A, B)    -- ERROR: cannot decide
```

For `false` one value is enough that only one of the two has.

### Recursive Types

A type can refer to itself inside a `List`, with or without `defer`:

```
Tree  => fn(a, fn(x, or(a(x), List(defer(Tree(a)))(x))))

sub(Tree(Integer), Tree(Number))  =  true
sub(Tree(Number), Tree(Integer))  =  false
sub(List(defer(Number)), List(Number))  =  true
```

`sub` opens a deferred type when it needs it. Opening a recursive type never ends, so the rule is coinductive: while `sub(A, B)` is being checked, it counts as true if it comes up again for the elements of a list or the parts of a tuple. This is sound because they are smaller than the whole. If it comes up again for the same value, it proves nothing.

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

There is no syntax for type annotations.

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

Three rules cover everything:

**Rule 1 — Seed must match an operator domain:**
```
x(op, args...)   requires   x : A and args : B for some (A, B) ∈ domain(op)
```

This is for an `x` that is not a function or a map. For those, `x(op, args...)` is a call (section 1).

**Rule 2 — Composition requires what the call requires:**
```
.(f, g)(x)       requires   g(x) ∈ domain(f)
```

**Rule 3 — Unification requires matching types:**
```
=(x, y)          requires   x : T and y : T for some (T, T) ∈ domain(=)
```

### Type Membership Tests

Instead of asking "what type is x", axm asks "does x belong to type T":

```
get(Number, x)   =  true/false
get(Even, x)     =  true/false
```

There is no `type(x)` function and no global type registry. A value can belong to many types at once: `4 : Number`, `4 : Even` and `4 : Positive` all hold.

---

## 9. Dependent Types

A dependent type is a type that depends on a value — a map from values to types:

```
Vec(n)       =  fn(xs, and(List(Any)(xs), =(len(xs), n)))
Vec(3)       =  the set of all lists of length 3

Matrix(n,m)  =  fn(xs, and(List(Vec(m))(xs), =(len(xs), n)))    -- n rows of length m
Range(a,b)   =  fn(x, and(Number(x), <(a, x), <(x, b)))    -- both ends excluded
Empty        => fn(xs, not(≠(xs, [])))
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
Two  => fn(x, =(x, 2))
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
proof((n => Integer, n > 3), (2 * n) > 7)    -- passed
```

- The assumption has the variables, each with its type, and then the conditions. `n => Integer` says that `n` is any member of `Integer`. If there is nothing to assume, it is `()`.
- The claim has to be true for all these values.
- The steps show the way to the claim. They may be left out, and are explained below.

So `proof(x => T, law(x))` asks the checker to prove `sub(T, law)`, and conditions only leave out values. The answers are as strict as in section 8:

| Answer | When |
|--------|------|
| rejected | there is a counterexample: a value for which the conditions are true and the claim is `false`. The error shows it |
| rejected, with a gap | there is no counterexample, but no proof either. The error says how far the proof came |
| passed | the claim is proven |

```
proof(x => Bool, =(or(x, false), x))    -- passed
proof(x => Bool, =(or(x, true), x))     -- rejected: the law does not hold for Boolean false
```

Only if the types or the claim use something that is not known before the program runs, a gap is a warning. It is an error when the program gets there.

The value of a proof is a `Theorem`. It is not `true`: that would not say what is proven. See "Theorems" below. To get a Boolean, use `sub`.

A `proof` among the claims of a library is checked when the library is imported, like the other claims. If it is rejected, so is the program that imports it.

A claim about a structure (section 15), such as `claim(Group(S, op, e), body)`, has the same answers: passed if it is proven, rejected with a counterexample, and rejected as well if there is neither. The same holds wherever a program uses that something is a structure: in `op(x, y, z)` and `sum` (section 3), in a function that asks for a structure, such as `on(Group, f)`, and in `S / r` and `lift` (section 15). So a program never uses a law that is not proven.

The checker cannot prove everything that is true. Then the program gives the proof, before the claim:

```
S        => diff(Number, {-1})
NonZero  => diff(Number, {0})
op       => fn((x, y), x + y + (x * y))

product  => proof((a => NonZero, b => NonZero), (a * b) ≠ 0)
closed   => proof((x => S, y => S), op(x, y) ≠ -1, product(x + 1, y + 1))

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
proof(c => Char, =(char(code(c)), c))    -- passed
```

If `T` has numbers and a few other values, such as `union(Number, {(Inf)})`, the law is proven for each of them.

A law must have an answer for every value of `T`. If a part of it fails for some value, and `and` or `or` gets as far as that part, the law is not proven, even if the other parts would settle the answer:

```
proof(x => Number, or(1(/, x) = 0, true))    -- rejected, a gap: it is an error for 0
proof(x => Number, or(true, 1(/, x) = 0))    -- passed: 1/x is never evaluated
```

The same holds if the part that fails is inside another function whose definition is known. A type that is not known, such as a parameter, is taken to have an answer for every value:

```
P => fn(x, 1(/, x) = 0)

proof(x => Number, or(P(x), true))    -- rejected, a gap: P(0) is an error
```

Trying some values and finding no counterexample is not a proof. It is a gap, no matter how many were tried.

The values that are tried include those that the other claims of the same `claim` are about: the numbers, characters, texts and Booleans written there, tuples and lists of them, arithmetic on two such numbers, and names with such a value. So a law that contradicts a claim next to it is rejected, also when the checker would not have found the counterexample alone:

```
P  => fn(x, ≠(x(*, x)(*, x), 27000000))    -- false for 300 only

claim(proof(x => Number, P(x)), 1)                     -- rejected, a gap
claim(proof(x => Number, P(x)), =(P(300), false), 1)    -- rejected: the law does not hold for Number 300
```

The order of the two claims does not matter. The law is evaluated for such a value, and it is rejected only if it is `false` there. So a claim that is itself not proven never makes another one false.

A `Number` can be a fraction, and a law can hold for whole numbers only. What is proven for all of `Number` holds for whole numbers too. Some laws need the numbers to be whole:

```
law  => fn((x,y), or(not(x(<, y)), not(y(<, x(+, 1)))))    -- nothing between x and x + 1

proof(x => ×(Integer, Integer), law(x))    -- passed
proof(x => ×(Number, Number), law(x))      -- rejected: (0, 1/2)
```

### Laws about Polynomials

What `+`, `-`, `*` and division by a constant make out of numbers is a polynomial. Two polynomials are equal for all numbers only if they have the same coefficients, so such an equation can always be decided. The law is run once with variables in place of the numbers, and the two sides are compared:

```
square  => fn(x, x(*, x))

proof((x => Number, y => Number, z => Number), =(x(*, y(+, z)), x(*, y)(+, x(*, z))))      -- passed
proof((x => Number, y => Number), =(square(x(+, y)), square(x)(+, square(y))))    -- rejected: not for (1, 2)
```

The functions that the law calls are followed, so a law about `square` is one about `x(*, x)`. Equations can be joined with `and`, `or` and `not`. A type with only numbers in it works like `Number`: what holds for all numbers holds for these too. A counterexample has to be in the type.

Very large polynomials are not followed: those of a degree above 32 or with more than 500 terms. These leave a gap, unless a counterexample is found.

### Laws with Comparisons

Where a law compares two numbers, or has an `if` on them, it is followed for each answer that the comparison can have. In each case the earlier answers are known, so a case that contradicts itself is left out. For linear arithmetic this decides, on `Number` and on `Integer`:

```
max  => fn((x,y), if(x(>, y), x, y))

proof((x => Number, y => Number, z => Number), =(max(max(x,y),z), max(x,max(y,z))))    -- passed
proof((x => Number, y => Number), or(x(<, y), y(<, x)))                             -- rejected: not for (0, 0)
```

What a type says about its numbers counts too: `x(+, y)` is positive if `x` and `y` are, and even if both are even.

`div(x, n)` and `mod(x, n)` with a constant `n` belong to linear arithmetic. The quotient is a whole number `q`, and `mod(x, n)` is `x - n * q`, which is at least 0 and less than `abs(n)`. So these are proven too:

```
Odd  => fn(x, and(Number(x), =(mod(x,2), 1)))

proof(x => Integer, or(Even(x), Odd(x)))    -- passed
proof(x => Number, or(Even(x), Odd(x)))     -- rejected: not for 1/2
Semigroup(Integer, fn((x,y), mod(x(+, y), 5)))    =  true
```

A product is 0 if one of its factors is, and its sign follows from theirs. So it is proven that `x(*, x)` is never negative.

A sum of squares is never negative either, and it is 0 only if every square is. In a comparison of degree 2 the checker finds the squares itself, by completing them, as in `x² + x + 1 = (x + 1/2)² + 3/4`:

```
proof(x => Number, +(x(*, x), x, 1)(>, 0))                                     -- passed
proof((a => Number, b => Number), not(*(2, a, b)(>, a(*, a)(+, b(*, b)))))     -- passed: a² + b² - 2ab = (a - b)²
proof(x => Number, x(-, 1(/, 3))(*, x(-, 1(/, 3)))(>, 0))                      -- rejected: not for 1/3
```

Apart from that, a product of two variables is taken as a number about which nothing is known: `x(*, y)(<, x(*, y)(+, 1))` is proven, but that `*(x, x, x, x)(+, 1)` is positive is not, because its degree is 4. That `x(*, x)` is never 2 is not proven either: it is true because no fraction is the root of 2, and not because of squares. Each comparison is looked at on its own, and a law with too many cases is not proven. These leave a gap.

A division is followed where the divisor is known not to be 0. To compare, the fractions are cleared first, so `x + 1/x < 2` becomes `x² + 1 < 2x` for a positive `x`:

```
proof(x => Number, or(=(x, 0), =(x(/, x), 1)))                          -- passed
proof(x => Number, 1(/, x(*, x)(+, 1))(>, 0))                           -- passed
proof(x => Number, or(not(x(>, 0)), not(x(+, 1(/, x))(<, 2))))          -- passed
```

### Laws about Types with Other Values

A type can have a few values next to its numbers, as `Extended` in section 3 does. A law about it is proven for the numbers and for each of these values on its own:

```
Inf   => map(("inf", ()))
Up    => union(Number, {(Inf)})
near  => fn((x,y), if(=(x, Inf), y, if(=(y, Inf), x, if(x(<, y), x, y))))
plus  => fn((x,y), if(or(=(x, Inf), =(y, Inf)), Inf, x(+, y)))

proof(x => Up, =(near(x, Inf), x))    -- passed
proof(x => Up, =(plus(x, 1), x))      -- rejected: it holds for Inf, but not for 0
Semiring(Up, near, Inf, plus, 0)  =  true
```

The law must have an answer for each value. `x(+, 0)` is an error if `x` is `Inf`, so `proof(x => Up, =(x(+, 0), x))` has a gap. For several variables every combination is looked at, up to 100. If there are more, the law is not proven, unless it follows without looking at them one by one.

### Laws about Lists

A list in a law may have elements that are not known, or a length that is not known. It is treated as a word: single elements, with unknown lists between them. `++` joins two words, so these are decided:

```
Lists  => ×(List(Number), List(Number))

proof((xs, ys) => Lists, len(xs ++ ys) = (len(xs) + len(ys)))               -- passed
proof((a => Number, b => Number, c => Number), ([a, b] ++ [c]) = [a, b, c])    -- passed
proof((xs, ys) => Lists, (xs ++ ys) = (ys ++ xs))                          -- rejected: not for ([0], [1])
```

Where the law asks for the first element of an unknown list, or whether it is `[]`, it is followed for both answers: the list is `[]`, or an element and the rest.

```
proof(xs => List(Number), or(xs = [], ([head(xs)] ++ tail(xs)) = xs))    -- passed
```

`len`, `head`, `tail`, `cat`, `take` and `split` are known for unknown lists. For `lmap`, `filter` and `fold`, and for functions that call themselves, a law about lists of any length is proven by induction (see below). If the length is known, they are followed to the end:

```
rev  => fn(xs, if(xs = [], [], rev(tail(xs)) ++ [head(xs)]))

proof((a => Number, b => Number, c => Number), rev([a, b, c]) = [c, b, a])    -- passed
```

`List(T)` has finite lists only, so a law about it says nothing about infinite ones.

### Proof by Induction

A law about a function that calls itself is proven by induction, if one of its variables is a whole number with a lower bound, or a list. There is nothing to write for it:

```
Natural  => fn(n, and(Integer(n), not(n < 0)))
sum_to   => fn(n, if(n = 0, 0, n + sum_to(n - 1)))
pow      => fn((x, n), if(n = 0, 1, x * pow(x, n - 1)))

proof(n => Natural, (2 * sum_to(n)) = (n * (n + 1)))                         -- passed
proof((x => Number, a => Natural, b => Natural), pow(x, a + b) = (pow(x, a) * pow(x, b)))    -- passed
proof(n => Natural, (3 * sum_to(n)) = (n * (n + 1)))                         -- rejected: not for 1
```

The law is proven for `n`, where it may be used for every smaller number of the type, and for all values of the other variables. For the lowest `n` there is nothing smaller, so there it has to hold by itself. This is strong induction, so it also works for a function that halves `n` with `div(n, 2)`.

For a list `xs`, the induction is on its length: the law may be used for every shorter list. `lmap`, `filter` and `fold` go through a list, so laws about them are proven in the same way:

```
Numbers  => List(Number)

proof((xs => Numbers, ys => Numbers), rev(xs ++ ys) = (rev(ys) ++ rev(xs)))    -- passed
proof(xs => Numbers, len(rev(xs)) = len(xs))                                     -- passed
proof((k => Number, xs => Numbers),
  fold(+, 0, lmap(fn(x, k * x), xs)) = (k * fold(+, 0, xs)))                      -- passed
proof(xs => Numbers, rev(xs) = xs)                                               -- rejected: not for [1, 2]
```

The functions in the law must have a result for all these numbers and lists. The checker proves that too, in the same way. Otherwise `lost => fn(n, lost(n) + 1)` would prove `lost(n) = (lost(n) + 1)`.

The checker also finds out if all results are whole numbers, and if they are 0 or more. So a call can stand in the argument of another one, as in `v2(v2(n))` for a `v2` that only ends if its argument is not negative, without a law such as `v2(n) > -1` before it.

A call is followed as long as there is only one way for it to go. So `v2(8 * n)` is `3 + v2(n)`, and `v2(n + 1)` is 1 if `mod(n, 4)` is 1. Two calls with arguments that have to be equal give the same, as `v2(2 * n) = v2(3 * m)` if `2 * n` is `3 * m`. If that is not enough for a proof, the calls that are left are looked into once more, case by case:

```
v2 => fn(n, if(n < 1, 0, if(mod(n, 2) = 0, 1 + v2(div(n, 2)), 0)))

proof(n => Natural, v2(3 * n) = v2(n))                                       -- passed
proof((n => Natural, mod(n, 2) = 1), (v2(n + 1) = 1) = (mod(n, 4) = 1))      -- passed
```

If the induction does not succeed, that says nothing about the law. The error says how far it came:

```
cubes  => fn(n, if(n = 0, 0, (n * n * n) + cubes(n - 1)))

proof(n => Natural, cubes(n) = (sum_to(n) * sum_to(n)))
-- rejected: this proof has a gap: induction on n: proven for n = 0, but not the step from n - 1 to n
```

This law is true, but the step needs another law: that `sum_to(n)` is `n * (n + 1) / 2`.

`Integer` and `Number` have no lowest value, so there is no induction on them.

### Laws That Use Other Laws

A law that is proven with `proof` is known to the proofs after it. So prove first what the other law needs:

```
claim(
  proof(n => Natural, (2 * sum_to(n)) = (n * (n + 1))),                          -- passed
  proof(n => Natural, cubes(n) = (sum_to(n) * sum_to(n))),                       -- passed
  ...)

claim(
  proof((xs => Numbers, ys => Numbers), rev(xs ++ ys) = (rev(ys) ++ rev(xs))),  -- passed
  proof(xs => Numbers, rev(rev(xs)) = xs),                                       -- passed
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
proof((n => Integer, k => Integer, n = ((2 * k) + 1)), not(mod(n * n, 2) = 0))    -- passed
proof((n => Integer, n > 3), n > 4)                                               -- rejected: not for 4
```

A proof by contradiction claims `false`. If it is proven, the conditions are never true together:

```
proof((x => Number, y => Number, x < y, y < x), false)    -- passed
```

So conditions that cannot be true prove any claim. The checker does not warn about that. A condition inside a claim is written `or(not(p), q)`.

If the checker does not find a proof, a step can show the way:

```
proof((n => Integer, mod(n * n, 2) = 0), mod(n, 2) = 0)
-- rejected: this proof has a gap

proof((n => Integer, mod(n * n, 2) = 0),
  mod(n, 2) = 0,
  or(mod(n, 2) = 0, mod(n, 2) = 1))      -- passed
```

More than one step are written in brackets. Each step is proven first, from the assumption and the steps before it, and by induction if it needs that. After that it is known in what follows. No step needs a reason: the checker looks for it. A step can take the place of a law of its own:

```
proof(n => Natural,
  cubes(n) = (sum_to(n) * sum_to(n)),
  (2 * sum_to(n)) = (n * (n + 1)))       -- passed
```

- A step that is not proven leaves a gap, and the error says where the step is.
- A step that is false for some value rejects the proof. The message has the value and the place of the step.
- A `claim` may stand in the claim or the steps of a proof too. If it holds for the variables of the proof, it is a step. If it is inside a function, such as `f` in `lmap(f, xs)`, it must hold wherever the function is called, and leaves a gap if that is not proven.

### For All, Inside For All

A type in a law can depend on a value that the law is about. Then `sub` stands inside the law:

```
Word   => fn((a, n), fn(xs, and(List(a)(xs), len(xs) = n)))    -- the lists of n elements
plus   => fn((xs, ys), if(or(xs = [], ys = []), [],
            [head(xs) + head(ys)] ++ plus(tail(xs), tail(ys))))

proof(n => Natural, sub(×(Word(Number, n), Word(Number, n)),
  fn((x, y), plus(x, y) = plus(y, x))))                           -- passed: for every n
```

The checker reads this as one law about `n`, `x` and `y`, where what the types say is given: `len(x) = n` and `len(y) = n`. So `n` is `len(x)`, and what is left is a law about two lists with `len(y) = len(x)`. That one is proven by induction on `x`.

The law may be inside a function, such as `Metric` in `examples/lib/metric.axm`, which has four of them:

```
proof(n => Natural, Metric(Word(Char, n), hamming))    -- passed
```

A law about lists of one given length, such as `Metric(Word(Char, 3), hamming)`, is also proven if it holds for every length. If it does not, that says nothing about length 3, so it is never a reason to reject the law.

### Two Functions That Differ

`=` on two functions or types is an error if the checker cannot decide it (section 3). To prove that they differ, one value is enough. It is the step:

```
W  => fn(x, and(Number(x), ((x * x * x) - x) ≠ 1030200))

Number = W                       -- ERROR: cannot decide whether two functions are equal
proof((), Number ≠ W, 101)       -- passed: 101 is a Number, and not in W
proof((), Number ≠ W, 100)
-- rejected: both functions give Boolean true for Number 100, so that does not show a difference
```

Both functions are called with the value, and must give different results. For functions of several values it is a tuple: `proof((), f ≠ g, (1, 2))`. What `Number = W` gives does not change, because `=` does not look for theorems.

### Theorems

A theorem can be a step of another proof. `product(x + 1, y + 1)` is what `product` says about `x + 1` and `y + 1`. Then it only has to be proven that both are in the types of `product`:

```
S        => diff(Number, {-1})
NonZero  => diff(Number, {0})
op       => fn((x, y), x + y + (x * y))

product  => proof((a => NonZero, b => NonZero), (a * b) ≠ 0)
closed   => proof((x => S, y => S), op(x, y) ≠ -1, product(x + 1, y + 1))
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
import("lib/theorems.axm" => Theorems(Nat, sum_to),
  let(pyramid => fn(n, if(n = 0, 0, sum_to(n) + pyramid(n - 1))),
    proof(n => Nat, pyramid(n) = ((n * (n + 1) * (n + 2)) / 6))))    -- a Theorem
```

These theorems are not axioms. Each has a proof in the library, and it is checked with every import.

- Only `proof` and `assumption` make one. `Theorem(x)` asks whether `x` is one, as `Theory(x)` does for a Theory.
- It keeps its assumption. A theorem that assumes something impossible says nothing: `proof((n => Integer, n < n), 1 = 2)` is a `Theorem`, but it cannot show that `1 = 2`.
- Two theorems are equal if they say the same. The names of the variables and the steps do not matter. `(n + n) = (2 * n)` and `(2 * n) = (n + n)` are not the same.
- `=` and claims do not look for theorems. What a program gives does not depend on the proofs in it.

### Assumptions

What nobody has proven can be assumed. `assumption(conditions, claim)` is written as `proof` is, but without steps:

```
Big       => fn(n, and(Integer(n), n > 1))
goldbach  => assumption(n => Big, two_primes(2 * n))
-- warning: this is an assumption, not an axiom: nothing proves it
```

| The checker finds | What happens |
|---|---|
| a proof | it is a theorem like any other, without a warning |
| a counterexample | rejected: `this assumption is false: the law does not hold for Number 4` |
| neither | accepted, with the warning |

The value is a `Theorem`, written `Assumption` when it is printed, so it can be a step of a proof. The theorem that comes out of it keeps the assumption, also if there are other theorems between them. It is printed as `Theorem with 1 assumption`, and `assumptions` gives the list:

```
next  => proof(n => Big, two_primes((2 * n) + 2), goldbach(n + 1))

assumptions(next)                                      =  [goldbach]
assumptions(proof(n => Integer, (n + n) = (2 * n)))    =  []
```

- An assumption, and a theorem that needs one, is only used where a proof names it as a step. What is proven without assumptions still helps by itself. So no proof depends on an assumption without showing it.
- An assumption that a proof names but does not need is left out of the list, and the checker says so: `this proof does not need the assumption on line 2`. If `P` is an open problem, `proof((), (355 / 113) > 3, P)` is a full proof, and not one that depends on `P`.
- The list goes with the theorem through `export` and `import`. A program that imports a library with an assumption gets the warning too, with the place in the library.
- A theorem that needs an assumption does not equal one that does not, also if they say the same.
- An assumption about a structure, such as `assumption((), Group(S, op, e))`, gives all its laws to the proofs that name it.
- A `claim` is as strict as before: it has to be proven, and an assumption elsewhere does not count as a proof of it. So `op(x, y, z)` and `sum` never rest on something that is only assumed without saying so.
- An assumption can be the claim itself. Then it says so where it is used:

```
S   => diff(Number, {-1})
op  => fn((x, y), x + y + (x * y))

claim(assumption((), Group(S, op, 0)), op(1, 2, 3))    =  23
-- warning: this is an assumption, not an axiom: nothing proves it
```

  In the body, `op` folds as if the claim were proven, and `sum(op, xs)` and `op()` work too. The values still have to be in `S`. A counterexample rejects the assumption as any other, and one that the checker proves gives no warning. The assumption has to be written in the claim, without variables or conditions, because the claims are read before anything runs: `G => assumption((), Group(S, op, 0))` and then `claim(Group(S, op, 0), op(1, 2, 3))` is still rejected.
- Two assumptions can contradict each other, and then they prove anything. The checker only finds that if one of them has a counterexample. The list still shows that such a theorem is not proven.
- The kernel (section 8) checks that the rest follows from what is assumed.

A step such as `goldbach(n + 1)` proves `two_primes((2 * n) + 2)` because both are about the same number. For that the checker does not have to follow `two_primes`. This holds for every Theorem, also for one about functions: if `group(p, z)` says `f(p)(1) = f(z)(1)`, the step `group(g(x), y)` proves `f(g(x))(1) = f(y)(1)`. If the Theorem has conditions, the other steps have to show them.

The checker first compares the words. It puts the values in the place of the variables, and what a function gives in the place of its call. If the steps then say every part of the claim, nothing has to be computed. So for `run => fn(x, go(1, div(x, 1)))`, the step `ran(div(x, 1), 1)` proves `run(x) > 0` if `ran` says `go(x, n) > 0`, however long `go` runs.

For a condition that belongs to one proof, use the assumption in `proof(assumption, claim, steps)`. It is part of what the theorem says.

### Laws with Several Variables

A law about several values is a law about tuples. `product(A, B, ...)` is the type of the tuples with a first part in `A`, a second in `B`, and so on. `×` is another name for it:

```
=(×, product)  =  true

×(Number, Bool)(1, true)  =  true
×(Number, Bool)(1, 2)     =  false

assoc  => fn((T, op), sub(×(T, T, T), fn((x,y,z), =(op(op(x,y),z), op(x,op(y,z))))))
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
Pairs  => fn(a, fn(x, or(a(x), ×(defer(Pairs(a)), defer(Pairs(a)))(x))))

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
Bool  => {true, false}

proof((f => →(Bool, Bool), x => Bool), =(f(f(f(x))), f(x)))    -- passed
proof((f => →(Bool, Bool), x => Bool), =(f(f(x)), x))          -- rejected
```

For other types there is one thing to know about a function: for the same argument it gives the same result, which is in `B`. Many laws need no more than that:

```
Functions  => functions(Number, Number)

proof((f => Functions, g => Functions, x => Number), (f(x) + g(x)) = (g(x) + f(x)))       -- passed
proof((f => Functions, x => Number, y => Number, x = y), f(x) = f(y))                     -- passed
proof((f => Functions, xs => List(Number)), len(lmap(f, xs)) = len(xs))                   -- passed
proof((f => Functions, g => Functions, x => Number), f(g(x)) = g(f(x)))                   -- rejected
```

A condition can be about all values of a type, and so can a claim. Both are written with `sub`:

```
Positive  => fn(f, sub(Number, fn(x, f(x) > 0)))

proof((f => Functions, Positive(f)), f(1) > 0)                                            -- passed
proof((f => Functions, Positive(f)), Positive(fn(x, f(x + 1) + f(2 * x))))                -- passed
proof((f => Functions, Positive(f)), f(1) > 1)                                            -- rejected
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
append  => fn((xs, ys), if(xs = [], ys, [head(xs)] ++ append(tail(xs), ys)))

proof((xs => List(Number), ys => List(Number)), append(xs, ys) = (xs ++ ys))    -- passed
```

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

`if` is not a primitive. It is a named convenience over `get`:

```
if(cond, x, y)  =  get(map((true, x), (false, y)), cond)
```

So a condition that is not a Boolean is a key that is not there. That is an error, unless both branches are `true`: then the map is the set `{true, false}`, and it answers `false` (section 8). The type checker gives a warning when it cannot prove that the condition is a Boolean, and still rejects what is certain to fail:

```
if(5, 1, 2)          -- ERROR: key 5 is not in the domain
if(5, true, true)    =  false    -- with a warning: 5 is not a Boolean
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
let(h => head(xs), t => tail(xs), h(+, len(t)))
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
fix  => fn(f, f(defer(fix(f))))
```

`fix(f)` is the value where `f(x) = x`. The recursive call is deferred — never evaluated until demanded, only in the recursive case:

```
fact(0)   -- base case: defer never forced  ✓
fact(3)   -- recursive case: defer unrolls step by step  ✓
```

Direct recursive bindings are sugar over `fix`:

```
-- sugar (preferred)
fact  => fn(n, get(map(
           (0,  1),
           (_,  n(*, fact(n(-, 1))))
         ), n))

-- desugared
fact  => fix(fn(self, fn(n, get(map(
           (0,  1),
           (_,  n(*, self(n(-, 1))))
         ), n))))
```

### How Deep

A call in tail position can repeat without a limit. Any other call waits until the call inside it gives a value, and a million calls may wait at the same time:

```
sum_to  => fn(n, if(=(n, 0), 0, n(+, sum_to(pred(n)))))
sum_to(100000)  =  5000050000
```

More than that is an error, because the usual cause is a missing base case.

### Recursion that Ends

An error after a call is only certain if the call ends. The checker proves this when some argument gets smaller with every call and cannot do so forever:

- a number that goes down to a bound, or up to one: `n(-, 1)` where `n` is above 0, `div(n, 2)`, `mod(a, b)`
- a finite list that loses elements: `tail(xs)`

This also works for functions that call each other, and for several arguments that take turns:

```
gcd  => fn((a, b), if(=(b, 0), a, gcd(b, mod(a, b))))
```

After recursion that ends, a certain error is rejected, however long the recursion takes:

```
count  => fn(n, if(=(n, 0), "done", count(pred(n))))
[count(200000), 1(+, true)]    -- rejected
```

Recursion for which this is not proven is allowed and gives no warning, because an infinite list or a loop of effects need not end. An error after it is a warning at most. `fact(-1)` never reaches 0, so nothing is proven about it.

### Common Patterns

```
-- map over a list
lmap  => fn((f,xs), get(map(
           ([],  []),
           (_,   cat([f(head(xs))], defer(lmap(f, tail(xs)))))
         ), xs))

-- the tail is deferred, so lmap and filter also work on infinite lists

-- filter a list
filter  => fn((f,xs), get(map(
             ([],   []),
             (_,    get(map(
                     (true,   cat([head(xs)], defer(filter(f, tail(xs))))),
                     (false,  filter(f, tail(xs)))
                   ), f(head(xs))))
           ), xs))

-- fold a list from the left
fold  => fn((op, acc, xs), get(map(
           ([],  acc),
           (_,   fold(op, op(acc, head(xs)), tail(xs)))
         ), xs))

-- operators fold their arguments; use fold for a list
fold(+, 0, [1, 2, 3, 4])  =  10
+(1, 2, 3, 4)   =  10
*(1, 2, 3, 4)   =  24
```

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
a  => log("x")
effect(a, a)    -- logs "x" twice
```

### The Runtime is a Map

```
runtime  => map(
              ("read",      fn(path,     ...)),
              ("write",     fn((path,x), ...)),
              ("log",       fn(msg,      ...)),
              ("scheduler", ...)
            )
```

### Effect Loops

Running an effect takes constant stack space, however long the sequence is. A loop is a function that ends in an effect; `defer` keeps the next round from being built too early:

```
countdown  => fn(n, if(=(n, 0),
                ok(()),
                effect(log(n), defer(countdown(n(-, 1))))
              ))
```

### Tagged Unions — Maybe, Either, Effect

A tagged value is a map with one key, its tag. `ok(1)`, `just(1)` and `nothing` are tagged values. The types below are built the same way, from their constructors:

| Name | Failure tag | Failure type | Success tag | Success type | Third tag |
|------|-------------|--------------|-------------|--------------|-----------|
| `Maybe(a)` | `nothing` | `()` | `just` | `a` | |
| `Either(e,a)` | `left` | `e` | `right` | `a` | |
| `Effect(a)` | `err` | `String` | `ok` | `a` | `deferred` |

The **constructors** are written as a map from each tag to what it carries. This map is not the type:

```
map(("nothing", ()),     ("just",  a))    -- constructors of Maybe(a)
map(("left",    e),      ("right", a))    -- constructors of Either(e,a)
map(("err",     String), ("ok",    a),  ("deferred", Effect(a)))    -- constructors of Effect(a)
```

The **type** is a predicate, like every type. It holds when the tag is one of the constructors and the content has the right type. `match` says exactly that:

```
Unit    => fn(x, not(≠(x, ())))

Maybe   => fn(a, fn(m, and(Tagged(m), match(map(
             ("nothing",  Unit),
             ("just",     a),
             (_,        fn(_, false))
           ), m))))

Either  => fn((e, a), fn(m, and(Tagged(m), match(map(
             ("left",     e),
             ("right",    a),
             (_,        fn(_, false))
           ), m))))

Effect  => fn(a, fn(m, and(Tagged(m), match(map(
             ("err",      String),
             ("ok",       a),
             ("deferred", fn(_, true)),
             (_,        fn(_, false))
           ), m))))
```

```
Maybe(Even)(just(2))    =  true     -- just(2) : Maybe(Even)
Maybe(Even)(just(3))    =  false
Maybe(Even)(nothing)    =  true
Maybe(Even)(ok(2))      =  false    -- ok is not a constructor of Maybe
Maybe(Even)(5)          =  false    -- 5 has no tag
Effect(Even)(ok(3))     =  false
Effect(Even)(defer(ok(2)))  =  true
```

A deferred effect is an `Effect(a)`. The predicate never runs it, so it cannot look at what is inside: `Effect(Even)(defer(ok(3)))` is `true` as well. Checking the content without running it is the job of the type checker (Stage 2).

`Effect` is `Maybe` with a reason. `Either` is the general case.

### Error Handling is Pattern Matching

`match` picks the handler for a tag and applies it to what is inside:

```
match  => fn((m, r), m(tag(r))(r(tag(r))))
```

```
result  => safe_div(10, 0)

match(map(
  ("ok",        fn(v,   v(+, 1))),
  ("err",       fn(msg, log(msg))),
  ("deferred",  fn(f,   force(f)))
), result)
```

It works for any tagged value, `Maybe` and `Either` included. The handler for `nothing` takes no argument: `fn((), ...)`.

No try/catch. No exceptions.

### Async

Async is `defer` with a continuation — a description of what to do when the value is ready:

```
async(f, k)  =  map(("deferred", map(
                  ("compute",   f),
                  ("continue",  k)
                )))
```

`k : a -> Effect(b)` — given the result, produce the next effect.

```
-- fetch two URLs, one after the other
effect(
  async(fetch("url1"), fn(r1, write("out1", r1))),
  async(fetch("url2"), fn(r2, write("out2", r2)))
)
```

`effect` always runs its parts in order, because an `err` must stop what follows. Running effects at the same time needs a separate operation, which belongs to Stage 5 (section 18).

### Safe Division

```
safe_div  => fn((x, y), if(=(y, 0),
               err("division by zero"),
               ok(x(/, y))
             ))
```

`safe_div` is for a divisor that may be zero: the result is an `Effect`, and `err` says what went wrong.

```
safe_div(10, 0)  =  err("division by zero")
safe_div(10, 5)  =  ok(2)
```

Where the divisor cannot be zero, use `/`. The proof is asked for there (section 8).

---

## 14. Modules and Import

### A File is One Expression

A file has one expression and nothing else. Its value is the value of the file, and `import` gives it a name. There is no special form for definitions, exports or a main function, because `let`, `claim`, `map` and `fn` are enough.

**A library** ends in `export(...)` with the names that others may use. The value of such a file is a Theory: names with their values. The other names stay inside:

```
-- lib/numbers.axm
let(
  max    =>  fn((x, y), if(x(>, y), x, y)),
  twice  =>  fn(x, max(x, x)(+, x)),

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
  twice  =>  fn(x, op(x, x)),
  four   =>  fn(x, twice(twice(x))),
  export(four)
)))
```

```
import("lib/power" => P, P(Number, *, 1)("four")(3))     -- 81
```

An `import` gives what is in the file, so here `P` is that function. A `let` gives a name to what it returns:

```
import("lib/power" => K, let(
  P     =>  K(Number, *, 1),
  four  =>  P("four"),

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
Math  => let(
           double  =>  fn(x, x(*, 2)),
           square  =>  fn(x, x(*, x)),
           inc     =>  fn(x, x(+, 1)),
           export(double, square, inc)
         )
```

A Theory is asked for a name with a text, as a map is. But it is a kind of value of its own, and not a map:

```
Theory(Math)                      =  true
Theory(map(("a", 1)))             =  false
let(a => 1, export(a)("a"))       =  1
let(a => 1, export(a) = map(("a", 1)))         =  false
let(a => 1, b => 2, export(a, b) = export(b, a))  =  true
```

- Two Theories are equal if they export the same names with equal values.
- A name that is not exported is always an error. A map in which every value is `true` is a set, and answers `false` for what is not in it (section 7), but a Theory is never a set.
- So `union`, `inter`, `-`, `on` and the other operations on maps do not take a Theory, and neither does a place that expects a type. `domain` gives the names as a set of texts.
- A name can be exported only once. `export()` is the Theory without names.

```
let(yes => true, export(yes))("no")      -- ERROR: the Theory does not export "no"
```

A file that ends in anything else keeps that value: a map stays a map, and a function stays a function.

### An Interface is a Set

```
MathInterface  => set("double", "square", "inc")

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
  "lib/numbers" => N(max),       -- N is the Theory of the file, and max is taken from it
  "lib/math"    => Math,         -- only the file itself

  max(1, Math("double")(3), 4)
)
```

There are two forms:

```
"m" => M          M is the value of the file, whatever that is
"m" => M(f, g)    the same, and also    f  =>  M("f")    and    g  =>  M("g")
```

So `import` is a `let` whose first values are those of files. The rest follows from that:

- `M` is what is in the file, unchanged. If `one.axm` is `1`, then `import("one" => one, one)` is 1, and if a file is a function, `M` is that function.
- `"m" => M` is the pair `("m", M)`, so a file can also be written as `("m", M)` or `("m", M(f, g))`. What comes last is the body, also if it is a pair.
- The names in brackets are found by name, so `M(f, g)` and `M(g, f)` are the same.
- They need a Theory. A file with another value, such as a map, a set or a function, only gets a name.
- A name that the Theory does not export is an error, also if it is not used.
- An `import` can stand wherever an expression can, also inside a function. The names count in its body, and an inner name goes before an outer one, or before something built in.
- There is no form for all names of a file. What a file takes from another one can then be read in the file itself, and a new version of a library cannot replace a name without being asked.

A name can be bound only once in one `import`, also if the values are the same. If two files export the same name, one of them is taken through its Theory:

```
import(
  "a" => A(max),
  "b" => B,
  let(max2 => B("max"), max(1, max2(2, 3)))
)
```

In a session, an `import` without a body binds its names for the lines after it.

A path is a text that is written out, so the files are known before the program runs. They are found from the folder of the file that imports them, and `.axm` may be left out.

### `open` Reads a File as an Effect

A path that is computed is known only when the program runs. `open(path)` is an effect that gives `ok(value)` with the value of the file, or `err` if that fails (section 13):

```
load  => fn(name, open(cat("plugins/", name)))
async(load("hello"), fn(M, log(M("title"))))
```

`open` is an effect for a path that is written out too. The checker does not know what such a file contains. The file is read again each time that the effect runs.

### An Error in a Module

If something fails inside an imported file, the message starts with the call in the program that led there. The place in the module follows on a second line:

```
import(
  "lib/prelude" => Prelude(max),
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
import("b" => B(g), let(f => fn(x, g(x)), export(f)))

-- b.axm
import("a" => A(f), let(g => fn(x, f(x)), export(g)))
```

---

## 15. Algebraic Structures

A structure is a tuple: a type, its operations and their identities. `(Number, +, 0)` is a monoid, and `Monoid` is the type of all monoids. A module is made of two of them and a function: `((M, +, 0), (R, +, 0, *, 1), scale)`.

### The Hierarchy

Structures of the same shape are ordered by `<`:

```
(S, op)            Semigroup < Magma
(S, op, e)         Abelian < Group < Monoid
(S, +, 0, *, 1)    Field < Ring < Semiring
(G, R, scale)      VectorSpace < Module
```

Tuples of different length have no members in common, so a Ring is not an Abelian group: it contains one. A function that leaves out a part goes from one shape to another:

```
semigroup       => fn((S, op, e), (S, op))
additive        => fn((S, add, zero, mul, one), (S, add, zero))
multiplicative  => fn((S, add, zero, mul, one), (S, mul, one))

sub(Monoid, .(Semigroup, semigroup))    -- every monoid contains a semigroup
sub(Ring, .(Abelian, additive))         -- every ring contains an abelian group
```

The checker proves both (see "Laws about All Structures" below).

### Proof Requirements

| Structure | Proofs |
|-----------|--------|
| Magma | the operation stays inside `S` |
| Semigroup | Magma, and associativity |
| Monoid | Semigroup, `e` is in `S`, left and right identity |
| Group | Monoid, and every element has an inverse |
| Abelian | Group, and commutativity |
| Semiring | `+` is a commutative Monoid, `*` is a Monoid, left and right distributivity, and `0` times anything is `0` |
| Ring | Semiring, and `+` is Abelian |
| Field | Ring, and `*` is Abelian on `S` without `0` |
| Module | `G = (M, +, 0)` is Abelian, `R` is a Ring, `scale` stays inside `M`, and the four laws of scaling |
| VectorSpace | Module, and `R` is a Field |
| RightAction | `M = (S, mul, e)` is a Monoid, `act` stays inside `X`, `act(x, e) = x`, and `act(act(x, a), b) = act(x, mul(a, b))` |
| LeftAction | the same from the left: `act(e, x) = x`, and `act(a, act(b, x)) = act(mul(a, b), x)` |

The four laws of scaling, for scalars `r` and `s` and for `v` and `w` in `M`:

```
scale(r, v + w)  =  scale(r, v) + scale(r, w)
scale(r + s, v)  =  scale(r, v) + scale(s, v)
scale(r * s, v)  =  scale(r, scale(s, v))
scale(1, v)      =  v
```

`Transitive(S, r)` stands apart, because `r` is a relation: it asks that `r(x, y)` and `r(y, z)` together give `r(x, z)`, for all members of `S`.

`RightAction(X, M, act)` says that the monoid `M` acts on the set of states `X` from the right: acting by `a` and then by `b` is acting by `mul(a, b)`. That is the law behind `x - a - b` and `x / a / b`, and the reason why `foldl(act)` may combine the letters first. `LeftAction(X, M, act)` is the same from the left, as for `foldr`. A claim of either is a law for proofs. It is not what makes a chain possible, since `foldl` and `foldr` need no law:

```
RightAction(Number, (Number, +, 0), -)                      =  true
RightAction(Number, (inter(Number, fn(x, x ≠ 0)), *, 1), /) =  true
RightAction(Number, (Number, *, 1), -)                      =  false    -- 0 - 1 is not 0
LeftAction(List(Number), (List(Number), cat, []), cat)      =  true
```

A structure with two sides is named `LeftX` or `RightX` when the side matters, and plainly `X` when both are the same, as for a vector space over a field. `Semigroup`, `Monoid`, `Group` and `Ring` have no side.

`Equivalence(S, r)` asks for more. `r` is an equivalence relation if every `x` in `S` is related to itself, if `r(x, y)` gives `r(y, x)`, and if `r` is transitive. Such a relation says which members of `S` count as the same. It includes `Transitive`, so `x r y r z` works in the body of the claim:

```
cong  =>  fn((x, y), mod(x - y, 12) = 0)

Equivalence(Integer, cong)    =  true
claim(Equivalence(Integer, cong), 1 cong 13 cong 25)    =  true

Equivalence(Number, <)    =  false    -- not reflexive
Equivalence(Number, fn((x, y), not(x > y)))        =  false    -- not symmetric
Equivalence(Number, fn((x, y), abs(x - y) < 1))    =  false    -- not transitive
```

Every function `f` gives one, its kernel: `x` and `y` are related if `f(x)` and `f(y)` are the same.

```
kernel  =>  fn(f, fn((x, y), f(x) = f(y)))

Equivalence(List(Number), kernel(len))    =  true
kernel(len)([1, 2], [5, 6])    =  true
```

`f` needs a result that `=` can compare for every member of `S`. If the checker cannot follow `f`, as with a `fold` over a list of any length, the claim is rejected, unless the program proves it first.

Being a Field is a condition on the scalars of a vector space. A vector space itself is not a field: it has no multiplication of two vectors.

### All Structures are Types

```
Magma      => fn((S, op), sub(×(S, S), fn((x,y), has(S, op(x,y)))))
Semigroup  => fn((S, op), and(Magma(S, op), assoc(S, op)))
Monoid     => fn((S, op, e), and(Semigroup(S, op), has(S, e), neutral(S, op, e)))
Group      => fn((S, op, e), and(Monoid(S, op, e), inverses(S, op, e)))
Abelian    => fn((S, op, e), and(Group(S, op, e), commutes(S, op)))
Semiring   => fn((S, add, zero, mul, one), and(
                Monoid(S, add, zero), commutes(S, add), Monoid(S, mul, one),
                distributes(S, add, mul), absorbs(S, zero, mul)))
Ring       => fn((S, add, zero, mul, one), and(
                Semiring(S, add, zero, mul, one), Abelian(S, add, zero)))
Field      => fn((S, add, zero, mul, one), and(
                Ring(S, add, zero, mul, one), Abelian(diff(S, {(zero)}), mul, one)))
Module       => fn((G, R, scale), and(Abelian(G), Ring(R), scaling(G)(R)(scale)))
VectorSpace  => fn((G, R, scale), and(Module(G, R, scale), Field(R)))
```

These ten are built in, and mean the same as these definitions. The answer is a Boolean, or an error if it cannot be decided. In a `claim` a law that cannot be decided is rejected too (section 10):

```
Abelian(Bool, xor, false)  =  true     -- passed
Group(Bool, or, false)     =  true     -- rejected: there is no inverse for Boolean true
Monoid(Number, *, 1)       =  true     -- passed: polynomials
Semigroup(Number, max)     =  true     -- passed: linear arithmetic
Field(Number, +, 0, *, 1)  =  true     -- passed
Field(Integer, +, 0, *, 1) =  true     -- rejected: there is no inverse of the multiplication for Number 2
```

A claim with two operations is about both, so with the claim `Ring(S, add, zero, mul, one)` both `add(x, y, z)` and `mul(x, y, z)` are folds, `add()` is `zero` and `mul()` is `one`. The same holds for a module whose two tuples are written out in the claim. `scale` is not a fold: its two arguments are of different types.

A program can still define a name such as `Group` itself. A claim with its own definition is an ordinary claim, and does not make a function fold.

`assoc` is defined in section 10. The other laws are written the same way:

```
neutral   => fn((S, op, e), sub(S, fn(x, and(=(op(e,x), x), =(op(x,e), x)))))
commutes  => fn((S, op), sub(×(S, S), fn((x,y), =(op(x,y), op(y,x)))))
inverses  => fn((S, op, e), sub(S, fn(x, not(sub(inter(S, fn(y, =(op(x,y), e))), {})))))

distributes  => fn((S, add, mul), sub(×(S, S, S), fn((x,y,z), and(
                  =(mul(x, add(y,z)), add(mul(x,y), mul(x,z))),
                  =(mul(add(x,y), z), add(mul(x,z), mul(y,z)))))))
absorbs      => fn((S, zero, mul), sub(S, fn(x, and(=(mul(zero,x), zero), =(mul(x,zero), zero)))))
```

The laws of scaling take the group and the ring apart first:

```
scaling  => fn((M, plus, origin), fn((S, add, zero, mul, one), fn(scale, and(
              sub(×(S, M),    fn((r,v),   has(M, scale(r,v)))),
              sub(×(S, M, M), fn((r,v,w), =(scale(r, plus(v,w)), plus(scale(r,v), scale(r,w))))),
              sub(×(S, S, M), fn((r,s,v), =(scale(add(r,s), v), plus(scale(r,v), scale(s,v))))),
              sub(×(S, S, M), fn((r,s,v), =(scale(mul(r,s), v), scale(r, scale(s,v))))),
              sub(M, fn(v, =(scale(one,v), v)))))))
```

An inverse is a value that exists, and not one that is given. For numbers the checker solves the equation: `x + y = 0` gives `y = -x`, and `x * y = 1` gives `y = 1/x` if `x` is not 0. Then it proves that this `y` is in `S`.

### Examples

With `xor => fn((x, y), ≠(x, y))`:

```
(Number, max)                   : Semigroup    -- no identity, section 3
(Number, +, 0)                  : Abelian      -- the inverse of x is neg(x)
(Number, *, 1)                  : Monoid       -- not a Group: 0 has no inverse
(Bool, or, false, and, true)    : Semiring     -- not a Ring: or has no inverse for true
(Bool, xor, false, and, true)   : Field        -- so it is a Ring too
(Integer, +, 0, *, 1)           : Ring         -- not a Field: 1/2 is not an Integer
(Number, +, 0, *, 1)            : Field
```

The complex numbers are a Field too. `a + bi` is the pair `(a, b)`, and only `(0, 0)` has no inverse, because `a² + b²` is 0 only if `a` and `b` are (section 10). The parts are fractions, as every `Number` is:

```
C      => ×(Number, Number)
cplus  => fn((x, y), let((a, b) => x, (c, d) => y, (a(+, c), b(+, d))))
cmul   => fn((x, y), let((a, b) => x, (c, d) => y, (a(*, c)(-, b(*, d)), a(*, d)(+, b(*, c)))))

Field(C, cplus, (0, 0), cmul, (1, 0))  =  true     -- passed
```

Pairs of numbers, added and scaled part by part, are a vector space over the numbers:

```
V      => ×(Number, Number)
plus   => fn((p, q), (fst(p)(+, fst(q)), snd(p)(+, snd(q))))
scale  => fn((r, p), (r(*, fst(p)), r(*, snd(p))))

VectorSpace((V, plus, (0, 0)), (Number, +, 0, *, 1), scale)   =  true
Module((V, plus, (0, 0)), (Integer, +, 0, *, 1), scale)       =  true
VectorSpace((V, plus, (0, 0)), (Integer, +, 0, *, 1), scale)  =  true     -- rejected: Integer is not a Field

plus()                        =  (0, 0)
plus((1, 2), (3, 4), (5, 6))  =  (9, 12)
sum(plus, [(1, 2), (3, 4)])   =  (4, 6)
```

### Generic Algorithms

A generic algorithm is a function from a structure to a function. With `on` (section 6) it declares which structures it works over:

```
total  => on(Monoid, fn((S, op, e), fn(xs, fold(op, e, xs))))
power  => on(Monoid, fn((S, op, e), fn((x, n), get(map(
            (0,  e),
            (_,  op(x, power(S, op, e)(x, n(-, 1))))
          ), n))))

total(Number, +, 0)([1, 2, 3])         =  6
power(Number, *, 1)(2, 10)             =  1024
power(List(Number), cat, [])([1], 3)   =  [1, 1, 1]
total(Number, -, 0)([1, 2, 3])         -- ERROR: tuple (Number, -, 0) is not in the domain Monoid: it is not associative
```

Every Group is a Monoid, so these work over a Group too. A Ring has another shape, but contains two monoids:

```
total(additive(Number, +, 0, *, 1))([1, 2, 3])        =  6
total(multiplicative(Number, +, 0, *, 1))([2, 3, 4])  =  24
```

The structure is checked where the algorithm is applied to it, with the answers of a claim (section 10). If its laws are proven, the call passes. If there is a counterexample or no proof, it is rejected. A `proof` before the call can help.

The lists over a type, with `cat` and `[]`, are a monoid. This is known to the checker, also for elements that `=` cannot compare: `Monoid(List(T), cat, [])` is `true` for every type `T`.

**Inverses.** In a group every `x` has exactly one `y` with `op(x, y) = e`. So the inverse follows from the structure, and is not a part of it. `inverse(S, op, e)` is the function that gives it:

```
inverse(Number, +, 0)(3)  =  -3

NonZero  => diff(Number, {(0)})
inverse(NonZero, *, 1)(4)  =  1/4
inverse(NonZero, *, 1)(0)  -- ERROR: Number 0 is not in the domain
inverse(Number, *, 1)      -- ERROR: tuple (Number, *, 1) is not in the domain Group: there is no inverse for Number 0
```

It is restricted twice, as if it were written with `on`: `inverse` to groups, and `inverse(S, op, e)` to `S`. The value is found as in the proof of a group: every member of a finite `S` is tried, and for numbers and tuples of numbers the equation is solved. If neither finds it, the call is an error.

The multiplication of a Field is a group without zero. So this solves `x * b = a` in every Field:

```
solve  => on(Field, fn((S, add, zero, mul, one), fn((a, b),
            mul(a, inverse(diff(S, {(zero)}), mul, one)(b)))))

solve(Number, +, 0, *, 1)(3, 4)  =  3/4

plus5   => fn((x, y), mod(x(+, y), 5))
times5  => fn((x, y), mod(x(*, y), 5))

solve({0, 1, 2, 3, 4}, plus5, 0, times5, 1)(3, 4)  =  2    -- 2 * 4 = 8, and 8 mod 5 = 3
```

The checker uses the same solution in laws, for example that `solve` gives a solution:

```
proof((a => Number, b => NonZero), =(solve(Number, +, 0, *, 1)(a, b)(*, b), a))
```

### Quotient Types

A quotient `S / r` counts the members of `S` that are related by `r` as one. `r` must be an equivalence relation on `S`, and the members of `S / r` are its classes. A clock is the example that everybody knows: 5 and 17 are the same hour.

```
congruent  =>  fn(n, fn((x, y), mod(x - y, n) = 0))

Z12  =>  Integer / congruent(12)
hour  =>  class(Z12)

(hour(17) = hour(5))    =  true
(hour(17) = hour(6))    =  false
Z12(hour(5))            =  true
Z12(5)                  =  false    -- 5 is a number, and no class
```

`S / r`, `/(S, r)` and `quotient(S, r)` are the same. On numbers `/` is still division. `S` is a type or a set.

`class(Q)` takes a member of `S` to its class. `=` on two classes of one quotient asks whether their members are related. A class is the set of everything related to `x`, so it can be called, and it answers for every value:

```
hour(5)(17)     =  true
hour(5)(6)      =  false
hour(5)("a")    =  false
```

Classes can be keys of a map, which are found with `=`:

```
map(hour(5) => "five", hour(3) => "three")(hour(17))    =  "five"
```

**`lift` gives functions on classes.** `lift(A, f)` is `f` on the members of the classes in `A`. `A` is a quotient, or a product with quotients in it. The parts of that product that are no quotient stay as they are.

```
plus  =>  lift(×(Z12, Z12), fn((a, b), hour(a + b)))

((hour(9) plus hour(5)) = hour(2))    =  true

lift(Z12, fn(x, mod(x, 4)))(hour(23))    =  3
```

This is only a function on classes if it does not matter which member is taken: if `x` and `y` are related, then `f(x) = f(y)`. For a product all the parts may change at once. `mod(x, 4)` is the same for all members of a class, because 4 divides 12, but `mod(x, 5)` is not:

```
lift(Z12, fn(x, mod(x, 5)))    -- ERROR: 0 and another member of its class give different results
```

Both duties, of `quotient` and of `lift`, have the answers of a claim (section 10). A relation or function that is found to be wrong is an error, and so is one that is not proven to be right. So equal classes always give equal results.

If the checker does not find a proof for `lift(A, f)`, the program can give one before it, as a Theorem about the members: for two members of each quotient in `A`, in the order `x`, `x'`, `y`, `y'`, and with `r(x, x')` and `r(y, y')` as conditions. A claim in `f` can say that its result is a member. This is how the product of real numbers is made in `examples/lib/real_laws.axm`:

```
times  =>  lift(×(Real, Real), fn((x, y), claim(multiply_regular(x, y), real(multiply(x, y)))))
```

A Theorem about the members can also be a step in a proof about their classes.

The fractions are pairs of whole numbers, where `(a, b)` and `(c, d)` are the same if `a * d = b * c`:

```
Pairs  =>  ×(Integer, fn(n, and(Integer(n), n > 0)))
Ratio  =>  Pairs / fn((p, q), (fst(p) * snd(q)) = (snd(p) * fst(q)))
ratio  =>  class(Ratio)

(ratio(2, 4) = ratio(1, 2))    =  true
lift(Ratio, fn((a, b), a / b))(ratio(2, 4))    =  1/2
```

This relation is only transitive because `d` is not 0: from `a * d = b * c` and `c * f = d * e` follows `d * (a * f - b * e) = 0`. The checker finds such steps itself. It multiplies the equations that are known, so that products in them cancel (Buchberger's algorithm). With addition and multiplication made by `lift`, `Ratio` is proven to be a `Field`; see `examples/fractions.axm`. This works in every law:

```
proof((a => Number, b => Number, c => Number, a ≠ 0, (a * b) = (a * c)), b = c)
proof((a => Number, b => Number, c => Number, (a * b) = (a * c)), b = c)    -- ERROR: the law does not hold for (0, 0, 1)
```

Equal values can replace each other, and that sets limits:

- No function gives the member that a class was made from, because equal classes can be made from different ones. `lift` is the only way to use it, and `show(hour(5))` is an error.
- A class is equal to no other function, also if both have the same members. `hour(5) = fn(x, and(Integer(x), mod(x - 5, 12) = 0))` is `false`.
- Two quotients are equal if their sets are, and if the relations say the same about all members of the set. Classes of quotients that are not equal are not equal.

**Laws about classes.** Every class has a member, so a law about all classes of `S / r` is a law about all members of `S`. `proof` and the structures use this, also for products with quotients in them:

```
times  =>  lift(×(Z12, Z12), fn((a, b), hour(a * b)))

Ring(Z12, plus, hour(0), times, hour(1))    =  true
Field(Z12, plus, hour(0), times, hour(1))    =  false    -- hour(2) has no inverse

proof(h => Z12, (h plus h) = (hour(2) times h))
proof(h => Z12, (h plus h) = h)    -- ERROR: the law does not hold for the class of 1

(inverse(Z12, plus, hour(0))(hour(3)) = hour(9))    =  true
```

A finite set of classes is a type like any other set, and `=` finds its members:

```
Group({hour(0), hour(6)}, plus, hour(0))    =  true
has({hour(0), hour(6)}, hour(18))    =  true
```

`examples/lib/quotient.axm` has `modulo(n)`, the ring of the whole numbers modulo `n`, and `quotient_group(S, op, e)(N)`, the group of the cosets of `N`. `N` must be a normal subgroup. If it is not, the product of two cosets depends on the members, and `lift` is an error.

**Counting.** `size(S)` is the number of members of a finite set or type. Equal members count once, so for a quotient it is the number of classes:

```
size({1, 2, 3})    =  3
size(×({1, 2, 3}, {true, false}))    =  6
size(functions({1, 2, 3}, {0, 1}))    =  8
size({0, 1, 2, 3, 4, 5} / fn((x, y), mod(x - y, 3) = 0))    =  3
size(Integer / fn((x, y), mod(x - y, 12) = 0))    =  12
size(Integer)    -- ERROR: it is not seen to be finite
```

There are infinitely many whole numbers, but only 12 classes modulo 12. To count them, a class that is not in the list yet is added to it, until it is proven that there is no other. If neither works, because there are infinitely many members or too many to look at, the call is an error, and the checker gives a warning before. This happens for the numbers modulo 24 already.

`examples/lib/quotient.axm` counts cosets with this. `index(S, op, e)(K)` is the number of cosets of the subgroup `K`. `lagrange(S, op, e)(K)` says whether `size(S)` is `size(K)` times that number, and `orbit_stabilizer(S, op, e)(X, act)(x)` says the same about an action. Lagrange's theorem is that this is `true` for every finite group. These functions count it for the group that they are given; they do not prove it for all groups. `examples/counting.axm` shows them.

Not there yet: laws about lists of classes, and about all `n` at once. The same relation for pairs of complex numbers, each a pair of numbers itself, has too many cases, so it is not proven to be transitive. An inverse of the multiplication modulo a prime is only found if `S` is finite, as in `{0, 1, 2, 3, 4} / congruent(5)`.

### Laws about All Structures

`Group` is a type, so a law can be about all groups at once. In every group, the inverse of a product is the product of the inverses in the other order:

```
proof((S, op, e) => Group, sub(×(S, S), fn((x, y),
  =(inverse(S, op, e)(op(x, y)),
    op(inverse(S, op, e)(y), inverse(S, op, e)(x))))))
```

This works for the structures in this table. An equation holds in all of them if and only if both sides have the same normal form:

| Structure | Normal form |
|-----------|-------------|
| Semigroup, Monoid | the word of the variables in order, where `e` is the empty word |
| Group | the same with inverses, where `x` next to its inverse cancels |
| Abelian | the same, where the order does not matter |
| Semiring | a sum of words, with natural numbers as coefficients |
| Ring | a sum of words, with whole numbers as coefficients |
| Field | a fraction of two of these sums, where the order in a word does not matter |

The law can also be a structure. If the arguments of the operation are swapped, a group stays a group, and so do the pairs of its members:

```
proof((S, op, e) => Group, Group(S, .(op, swap), e))

pairs  => fn(op, fn((p, q), (op(fst(p), fst(q)), op(snd(p), snd(q)))))
proof((S, op, e) => Group, Group(×(S, S), pairs(op), (e, e)))
```

If the two sides differ, the checker tries the law on some small structures. It is rejected only if it is false for one of them:

```
proof((S, op) => Semigroup, sub(×(S, S), fn((x, y), =(op(x, y), op(y, x)))))
-- ERROR: the law does not hold for the structure ({0, 1}, fn((x, y), x))
```

For the same law about all groups, that structure is the group of the symmetries of a triangle, the smallest group whose operation is not commutative.

In a field, `1/x` is only used if it is proven that `x` is not zero. The type of `x` says so if it is `diff(S, {(zero)})`. So `solve` gives a solution in every field:

```
proof((S, add, zero, mul, one) => Field, sub(×(S, diff(S, {(zero)})), fn((a, b),
  =(mul(solve(S, add, zero, mul, one)(a, b), b), a))))
```

In a ring and a field, a law can also ask whether something is zero. Then both answers are tried. A product in a field is zero only if a factor is, but in the ring of the numbers modulo 4, `2 * 2 = 0`:

```
integral  => fn((S, add, zero, mul, one), sub(×(S, S), fn((x, y),
               or(≠(mul(x, y), zero), =(x, zero), =(y, zero)))))

proof(x => Field, integral(x))
proof(x => Ring, integral(x))
-- ERROR: the law does not hold for the structure ({0, 1, 2, 3}, fn((x, y), mod(x(+, y), 4)), 0, fn((x, y), mod(x(*, y), 4)), 1)
```

Nothing is assumed about `1 + 1`: it is zero in the field of the numbers modulo 2. So a law that divides by it is not proven.

These are not proven: a law about all modules, vector spaces or categories, a law about lists of any length, and a law with another condition, such as "if `x * y = x * z` then `y = z`". But that every field is a vector space over itself is a law about fields, and is proven.

`<` and `sub` ask the same question, so `<(Abelian, Group)` is `true`, and `sub(Group, Abelian)` is `false`.

### `sum`

The built-in `sum` takes only an operation, and no structure:

```
-- works over any Monoid
sum   => fn((op, xs), fold(op, op(), xs))

sum(+, [1, 2, 3])        =  6
sum(cat, [[1], [2]])     =  [1, 2]
sum(=, [2, 2, 2])        -- ERROR: = is a relation, not a monoid
sum(-, [3, 2])           -- ERROR: - has no identity element

max  => fn((x, y), if(x(>, y), x, y))
Nat  => fn(x, and(Integer(x), not(<(x, 0))))

Monoid(Nat, max, 0)  =  true

sum(max, [1, 3, 2])      =  3
sum(max, [])             =  0

-- works over any type supporting <
sort  => fn((T, xs), ...)
```

The built-in `sum` rejects an operation that is not a monoid. An ordinary function is one if it is claimed to be (section 3), and the sum starts from the identity of the claim. The elements must be in the type of the claim.

---

## 16. Category Theory

### Category

A category has objects, and morphisms from one object to another. It is a tuple of four parts:

```
(Obj, Hom, comp, id)

Obj         -- the type of the objects
Hom(a, b)   -- the type of the morphisms from a to b
comp(f, g)  -- g first, then f: from a to c, if g is from a to b and f from b to c
id(a)       -- the identity of a, a morphism from a to a
```

`Category` is built in, like the structures of section 15, and means the same as this definition:

```
Category  => fn((Obj, Hom, comp, id), and(
  sub(Obj, fn(a, has(Hom(a, a), id(a)))),
  sub(×(Obj, Obj, Obj), fn((a, b, c),
    sub(×(Hom(b, c), Hom(a, b)), fn((f, g), has(Hom(a, c), comp(f, g)))))),
  sub(×(Obj, Obj), fn((a, b),
    sub(Hom(a, b), fn(f, and(=(comp(id(b), f), f), =(comp(f, id(a)), f)))))),
  sub(×(Obj, Obj, Obj, Obj), fn((a, b, c, d),
    sub(×(Hom(c, d), Hom(b, c), Hom(a, b)), fn((f, g, h),
      =(comp(comp(f, g), h), comp(f, comp(g, h)))))))))
```

A claim `Category(Obj, Hom, comp, id)` has the answers of section 10. If the type of the objects is finite, every combination of objects is checked, and the laws for their morphisms are proven as for any other structure. With infinitely many objects such a claim is not proven, so it is rejected, with a counterexample if there is one.

An order is a category with at most one morphism between two objects. That every object has an identity says that the order is reflexive, and that morphisms compose says that it is transitive:

```
under   => fn((a, b), if(>(a, b), {}, {()}))
before  => fn((a, b), if(<(a, b), {()}, {}))
only    => fn((f, g), ())

Category({1, 2, 3}, under, only, fn(a, ()))   =  true
Category({1, 2, 3}, before, only, fn(a, ()))  =  true    -- rejected: the identity is not a morphism from Number 1 to itself
```

`comp` does not fold: `comp(f, g, h)` is an error, also with a claim. Its arguments are of different types.

### A Monoid is a Category with One Object

The elements of a monoid are the morphisms from the only object to itself, and the operation composes them:

```
one_object  => fn((T, op, e), ({()}, fn((a, b), T), op, fn(a, e)))

Category(one_object(Number, +, 0))  =  true
Category(one_object(Number, *, 1))  =  true
Category(one_object(Number, -, 0))  =  true    -- rejected: the identity is not neutral for Number 1
```

So every monoid is a category, and so is every ordered set.

### axm IS a Category

```
Objects    =  Types
Morphisms  =  Functions (a -> b)
.          =  . (already defined)
id         =  .() (already defined)
```

A morphism from `a` to `b` is a function that gives a member of `b` for every member of `a`. Two of them are the same if they give the same result for every member of `a`. With that, all three category laws follow from what `.` means.

The type of these morphisms is `→(a, b)` (section 10). `=` on two different functions is an error (section 5), so the laws of this section compare them in their own way: if `Hom(a, b)` is of the form `→(A, B)`, two morphisms from `a` to `b` are equal if they give equal results for every member of `A`. If `B` is of that form as well, its members are compared in the same way. For every other `Hom(a, b)`, and everywhere outside the claims `Category`, `Functor` and `NatTrans` and those of the next part, `=` keeps its meaning.

With finitely many objects that are finite types, this is proven by checking all functions. Here the object `n` stands for the numbers from 0 up to `n`:

```
below    => fn(n, fn(x, and(Integer(x), not(<(x, 0)), <(x, n))))
FinSet   => ({1, 2}, fn((a, b), →(below(a), below(b))), ., fn(a, id))
Same     => (fn(a, a), fn(f, f))

Category(FinSet)                                       =  true
NatTrans(FinSet, FinSet, Same, Same, fn(a, id))        =  true
NatTrans(FinSet, FinSet, Same, Same, fn(a, fn(x, 0)))  =  true    -- rejected: η is not natural
```

The category of all types and all functions is built in under the name `Axm`:

```
Category(Axm)  =  true
```

It is the tuple of the four parts above, with `fn((a, b), →(a, b))` as `Hom`, `.` as `comp` and `fn(a, id)` as `id`. Its first part stands for all types, but it is not a type itself, and asking whether something is one of its values is an error. Only the claims of this section can use it as the objects of a category. A type of all types would have to contain itself.

A law about all types and all functions cannot be checked one by one. It is run once with symbols in place of the types and functions, and holds if both sides give the same expression:

```
.(.(f, g), h)(x)    -- gives f(g(h(x)))
.(f, .(g, h))(x)    -- gives f(g(h(x)))
```

If a law looks into an unknown value, with `match` for example, it is run again for every form that the type of the value allows. If this does not prove the law, it is tried on the types `{0, 1}` and `{false, true}`, and the error shows a counterexample if it is false for these. A claim that is not proven is rejected in any case.

An unknown list is `[]`, or an element and the rest. For `lmap(f, xs)` with an unknown `xs` that is not needed: two such lists over the same `xs` are equal if they give the same for every element. So `lmap(id, xs)` is `xs`, and `lmap(f, lmap(g, xs))` is `lmap(.(f, g), xs)`. Functions that call themselves, `fold`, `filter`, `cat` and `len` are not understood, because a law about them needs a proof by induction.

For other categories with infinite types, a claim about `→(A, B)` is not proven, so it is rejected.

### Injective, Surjective, Isomorphic

Three claims about a function `f` from a set `A` to a set `B`:

| Claim | Meaning |
|-------|---------|
| `injective(A, B, f)` | one-to-one: different members of `A` give different results |
| `surjective(A, B, f, g)` | onto: every `y` in `B` is a result of `f`, namely `f(g(y))` |
| `iso(A, B, f, g)` | `A` and `B` are isomorphic: `f` and `g` undo each other |

`f` must give a member of `B` for every member of `A`, and `g` a member of `A` for every member of `B`. The three are built in, and mean the same as these definitions:

```
injective   => fn((A, B, f), and(→(A, B)(f),
                 sub(×(A, A), fn((x, y), or(≠(f(x), f(y)), =(x, y))))))
surjective  => fn((A, B, f, g), and(→(A, B)(f), →(B, A)(g),
                 sub(B, fn(y, =(f(g(y)), y)))))
iso         => fn((A, B, f, g), and(surjective(A, B, f, g), surjective(B, A, g, f)))
```

If `A` or `B` is of the form `→(C, D)`, its members are compared by their results, as above. With `double => fn(x, x(*, 2))` and `half => fn(x, x(/, 2))`:

```
injective(Integer, Integer, double)         =  true
surjective(Integer, Even, double, half)     =  true
iso(Integer, Even, double, half)            =  true
iso({true, false}, {0, 1}, fn(b, if(b, 1, 0)), fn(n, =(n, 1)))  =  true

injective(Number, Number, fn(x, x(*, x)))   =  true    -- rejected: f gives the same for both parts of tuple (1, -1)
surjective(Integer, Integer, double, half)  =  true    -- rejected: g does not give a member of A for Number 1
```

`g` is a witness. `false` for `surjective(A, B, f, g)` says that this `g` does not show it, and another one may. If `iso(A, B, f, g)` is true, `f` is injective and surjective.

`iso` is about sets, and not about operations on them. That `f` keeps an operation is a law of its own, `=(f(op(x, y)), op2(f(x), f(y)))`.

They are also types, so `on(iso, ...)` takes only functions that undo each other, and a law can use them for all groups at once. In every group, taking the inverse is an isomorphism of its set with itself:

```
proof((S, op, e) => Group, iso(S, S, inverse(S, op, e), inverse(S, op, e)))
```

`Char` is isomorphic to the numbers that are the code of a character (section 8). The surrogates are not, so without the last condition the claim is not proven:

```
Code  => fn(n, and(Integer(n), not(n(<, 0)), n(<, 1114112), or(n(<, 55296), n(>, 57343))))

iso(Char, Code, code, char)  =  true
```

### Functors

`Functor(C, D, F, fmap)` says that the pair `(F, fmap)` is a functor from the category `C` to the category `D`. `F` takes objects to objects, and `fmap` takes morphisms to morphisms, so that:

```
fmap(f)           -- is a morphism from F(a) to F(b), if f is one from a to b
fmap(id(a))       =  id(F(a))
fmap(comp(f, g))  =  comp(fmap(f), fmap(g))
```

On the left `id` and `comp` are those of `C`, and on the right those of `D`. `Functor` is built in, and means the same as this definition:

```
Functor     => fn((C, D, F, fmap), and(Category(C), Category(D), functorial(C)(D)(F, fmap)))
functorial  => fn((Obj, Hom, comp, id), fn((Obj2, Hom2, comp2, id2), fn((F, fmap), and(
  sub(Obj, fn(a, has(Obj2, F(a)))),
  sub(×(Obj, Obj), fn((a, b), sub(Hom(a, b), fn(f, has(Hom2(F(a), F(b)), fmap(f)))))),
  sub(Obj, fn(a, =(fmap(id(a)), id2(F(a))))),
  sub(×(Obj, Obj, Obj), fn((a, b, c),
    sub(×(Hom(b, c), Hom(a, b)), fn((f, g), =(fmap(comp(f, g)), comp2(fmap(f), fmap(g)))))))))))
```

A functor between two orders is a function that keeps the order. A functor between two monoids is a homomorphism:

```
Add  => one_object(Number, +, 0)
Mul  => one_object(Number, *, 1)

Functor(Add, Add, fn(a, a), fn(x, x(*, 3)))  =  true     -- 3(x + y) = 3x + 3y
Functor(Add, Add, fn(a, a), fn(x, x(+, 3)))  =  true     -- rejected: fmap does not keep the identity of tuple ()
Functor(Mul, Mul, fn(a, a), fn(x, x(*, x)))  =  true     -- (xy)² = x²y²
```

A functor from `Axm` to itself takes types to types and functions to functions. `fmap(f)` is a function again, so `fmap` takes one argument at a time. `Maybe` (section 13) is one:

```
fmap_Maybe  => fn(f, fn(m, match(map(
                 ("just",    .(just,f)),
                 ("nothing", fn((), nothing))
               ), m)))

Functor(Axm, Axm, Maybe, fmap_Maybe)             =  true
Functor(Axm, Axm, Maybe, fn(f, fn(m, nothing)))  =  true    -- rejected: fmap does not keep the identity
```

So are pairs, and the functions from a fixed type:

```
Functor(Axm, Axm, fn(a, ×(a, a)), fn(f, fn((x, y), (f(x), f(y)))))  =  true
Functor(Axm, Axm, fn(a, →(Number, a)), fn(f, fn(g, .(f, g))))       =  true
```

And so is `List`:

```
fmap_List   => fn(f, fn(xs, lmap(f, xs)))

Functor(Axm, Axm, List, fmap_List)             =  true
Functor(Axm, Axm, List, fn(f, fn(xs, [])))     =  true    -- rejected: fmap does not keep the identity
```

This also holds if `fmap` calls itself, which is proven by induction on the list. If `fmap(f)([])` is `[]`, and `fmap(f)` gives `f(x)` for the first element and then does the same with the rest, it is `lmap`:

```
fmap_rec  => fn(f, fn(xs, if(xs = [], [], [f(head(xs))] ++ fmap_rec(f)(tail(xs)))))

Functor(Axm, Axm, List, fmap_rec)  =  true
```

`Effect` has such a function as well. It is not called a functor here, because two effects cannot be compared, so its laws can be neither proven nor broken, and the claim is rejected:

```
fmap_Effect  => fn(f, fn(e, match(map(
                  ("ok",       .(ok,f)),
                  ("err",      err),
                  ("deferred", fn(d, async(d, .(ok,f))))
                ), e)))
```

### Natural Transformations

A natural transformation from a functor `(F, fmap)` to a functor `(G, gmap)`, both from `C` to `D`, is a function `η`. For every object `a` it gives a morphism from `F(a)` to `G(a)`, so that for every morphism `f` from `a` to `b`:

```
comp(η(b), fmap(f))  =  comp(gmap(f), η(a))
```

`NatTrans` is built in, and takes the two functors as pairs:

```
NatTrans  => fn((C, D, F, G, η), and(
  Functor(C, D, fst(F), snd(F)), Functor(C, D, fst(G), snd(G)), natural(C)(D)(F)(G)(η)))
natural   => fn((Obj, Hom, comp, id), fn((Obj2, Hom2, comp2, id2), fn((F, fmap), fn((G, gmap), fn(η, and(
  sub(Obj, fn(a, has(Hom2(F(a), G(a)), η(a)))),
  sub(×(Obj, Obj), fn((a, b), sub(Hom(a, b), fn(f,
    =(comp2(η(b), fmap(f)), comp2(gmap(f), η(a)))))))))))))
```

```
same   => (fn(a, a), fn(f, f))
top    => (fn(a, 3), fn(f, f))
Order  => ({1, 2, 3}, under, only, fn(a, ()))

NatTrans(Order, Order, same, top, fn(a, ()))  =  true     -- every object is under 3
NatTrans(Order, Order, top, same, fn(a, ()))  =  true     -- rejected: η does not give a morphism for Number 1
```

For functors from `Axm` to itself, a natural transformation is a function that treats all types alike. `just` is one, from the functor that changes nothing to `Maybe`. A function that asks for the type of its argument is not:

```
maybe  => (Maybe, fmap_Maybe)

NatTrans(Axm, Axm, same, maybe, fn(a, just))                                    =  true
NatTrans(Axm, Axm, same, maybe, fn(a, fn(x, if(Number(x), nothing, just(x)))))  =  true    -- rejected: η is not natural
```

Another example — `head` is a natural transformation from `List` to `Maybe`:

```
η  => fn(A, fn(xs, get(map(
        ([],  nothing),
        (_,   just(head(xs)))
      ), xs)))
```

```
list  => (List, fmap_List)

NatTrans(Axm, Axm, list, maybe, η)             =  true
NatTrans(Axm, Axm, list, same, fn(a, head))    =  true    -- rejected: `head` of [] is not a value
```

Taking the first element and then applying `f` is the same as applying `f` to every element and then taking the first.

### The Opposite Category

The opposite of a category has the same objects, and every morphism turned around. A morphism from `a` to `b` in it is one from `b` to `a`, and composing goes the other way:

```
opposite  =>  fn((Obj, Hom, comp, id),
                (Obj, fn((a, b), Hom(b, a)), fn((f, g), comp(g, f)), id))
```

It is not built in. It is an ordinary function in `examples/lib/category.axm`, and its laws follow from those of the category. The claims prove them in every case:

```
Category(opposite(FinSet))                      =  true
Category(opposite(Order))                       =  true    -- turned around: every object is under 1
Category(opposite(Axm))                         =  true
Functor(FinSet, opposite(opposite(FinSet)), fn(a, a), fn(f, f))  =  true
```

Two categories are tuples with functions in them, so `=` on them is an error. That turning around twice changes nothing is said with the functor that changes nothing.

### Hom Functors

The morphisms from a fixed object `a` make a functor from the category to `Axm`, and so do the morphisms into a fixed object `r`. The second one goes from the opposite category, because a morphism from `a` to `b` takes the morphisms from `b` to those from `a`:

```
homfrom  =>  fn((C, a), let(((Obj, Hom, comp, id), C),
               (fn(b, Hom(a, b)), fn(f, fn(g, comp(f, g))))))
homto    =>  fn((C, r), let(((Obj, Hom, comp, id), C),
               (fn(b, Hom(b, r)), fn(f, fn(g, comp(g, f))))))
```

`homfrom(C, a)` is `Hom(a, -)`, and `homto(C, r)` is `Hom(-, r)`. Both give a pair `(F, fmap)`, as `NatTrans` takes it:

```
let(((H, hmap), homfrom(FinSet, 2)), Functor(FinSet, Axm, H, hmap))              =  true
let(((H, hmap), homto(FinSet, 2)), Functor(opposite(FinSet), Axm, H, hmap))      =  true
let(((D, dmap), homto(Axm, Number)), Functor(opposite(Axm), Axm, D, dmap))       =  true
```

In `Axm`, `homto(Axm, Number)` takes a type `X` to `→(X, Number)`, the functions from `X` into the numbers. A function `f` from `X` to `Y` takes such a function `g` on `Y` to `.(g, f)` on `X`.

`ev(x)` is `x` seen through what it does to functions:

```
ev  =>  fn(x, fn(f, f(x)))
```

Taking `X` to `→(→(X, Number), Number)` twice in this way is not a functor in `Axm`. A function on the functions from `X` can tell a map `k` from `.(k, id)`, so the identity is not kept.

For an `x` that is not a function or a map, `x(f)` is `f(x)` (section 1), so it is `ev(x)(f)`. A call always wins, so for a function `x` the same is written `ev(x)(f)`:

```
proof((x => Number, f => →(Number, Number)), x(f) = ev(x)(f))
```

### Yoneda

For a type `A` and an `x` in it, `ev(x)` is a natural transformation from `Hom(A, -)` to the functor that changes nothing. The lemma of Yoneda says that there are no others: every such natural transformation `η` is `ev(x)` for one `x`, and that `x` is `η(A)(id)`. So `x` is known from what it does to functions:

```
NatTrans(Axm, Axm, homfrom(Axm, Number), Same, fn(R, ev(3)))   =  true
proof(x => Number, ev(x)(id) = x)
proof((x => Number, y => Number, ev(x)(id) = ev(y)(id)), x = y)
```

For a category with one object, a monoid, this is the lemma of Yoneda for one object. A morphism of `Hom((), -)` is a member of the monoid, and composing after it multiplies on the left. A monoid in which the order matters shows which side is which. In `keep`, `0` changes nothing, and any other value keeps itself, so `keep(1, 2)` is 1 and `keep(2, 1)` is 2:

```
keep  =>  fn((x, y), if(x = 0, y, x))
Keep  =>  one_object({0, 1, 2}, keep, 0)
```

Multiplying on the right keeps the multiplication on the left, so it is natural. Multiplying on the left is not:

```
let(((H, hmap), homfrom(Keep, ())),
  NatTrans(Keep, Axm, (H, hmap), (H, hmap), fn(a, fn(x, keep(x, 1)))))   =  true
let(((H, hmap), homfrom(Keep, ())),
  NatTrans(Keep, Axm, (H, hmap), (H, hmap), fn(a, fn(x, keep(1, x)))))   =  false
```

And every natural `η` is multiplying on the right, by `η(0)`. Natural means here that `η(keep(m, x))` is `keep(m, η(x))`. With finitely many functions, all of them are checked:

```
sub(→({0, 1, 2}, {0, 1, 2}), fn(η,
  or(not(sub(×({0, 1, 2}, {0, 1, 2}), fn((m, x), η(keep(m, x)) = keep(m, η(x))))),
     sub({0, 1, 2}, fn(x, η(x) = keep(x, η(0)))))))   =  true
```

Multiplying on the right by `m` and then by `n` is multiplying by `keep(m, n)`, so these transformations, one after the other, multiply in the other order: they are the opposite monoid.

Cayley's theorem follows, with the other side. The functor itself takes `m` to multiplying on the left, `hmap(m)`. That it is a functor says that `hmap(keep(m, n))` is `hmap(m)` after `hmap(n)`, so the order is kept. And `hmap(m)(0)` is `m`, so different members give different functions. Every monoid is a monoid of functions on its own members:

```
let(((H, hmap), homfrom(Keep, ())), Functor(Keep, Axm, H, hmap))     =  true
let(((H, hmap), homfrom(Keep, ())), sub({0, 1, 2}, fn(m, hmap(m)(0) = m)))   =  true
```

Two parts are not proven yet: that `ev(x)` is natural for an `x` that is not known, as in `proof(x => Number, NatTrans(...))`, and that every natural `η` is some `ev(x)` for all types at once. The proof is one step, naturality with `id`: `η(R)(f)` is `η(R)(.(f, id))`, and that is `f(η(A)(id))`. For it the checker would have to take a natural transformation that it knows nothing else about, and use naturality to rewrite it.

### Full Structure Hierarchy

```
Magma
└── Semigroup
    └── Monoid  ≡  Category with one object
        └── Group
            └── Abelian Group

Semiring
└── Ring
    └── Field

Module
└── VectorSpace
```

A functor is not a kind of category, but a morphism between two categories. A natural transformation is a morphism between two functors.

---

## 17. The Full Collapse

Everything in axm reduces to one primitive — **the map**:

```
value            ≡  map to itself
set              ≡  map to Boolean
type             ≡  total predicate, a map to Boolean for every value
dependent type   ≡  map to type
function         ≡  map from domain to range
operator         ≡  map from tuples to values
monoid           ≡  type + associative operation + identity
program          ≡  map from input to output
law              ≡  type
proof of a law   ≡  sub(T, law) shown to be true
constant         ≡  operator applied to nothing
new operator     ≡  function, proven to be a semigroup or monoid
tagged value     ≡  map with one key, its tag
Maybe/Either     ≡  predicate on tagged values
Effect/IO        ≡  tagged value + monoid sequencing
error handling   ≡  pattern match on tag
defer            ≡  deferred computation tag
async            ≡  deferred with continuation
read/write/log   ≡  named deferred effects
runtime          ≡  map from operations to implementations
Theory           ≡  names with their values, from `export`
interface        ≡  set of names
import           ≡  let, with the values of files
open             ≡  reading a file as an effect
file             ≡  one expression
algebraic struct ≡  tuple of a type, its operations and identities
Category         ≡  tuple of objects, morphisms, composition and identities
axm itself       ≡  a Category
evaluation       ≡  eager by default; map values lazy and cached; and/or stop early; defer for suspension
```

### Constants Table

```
0       =  +()
1       =  *()
true    =  and()
false   =  or()
[]      =  cat()
""      =  []                -- String = List(Char)
∅       =  union()
id      =  .()               -- fn(x, x), and nothing else
```

### Tower

| Concept | In axm |
|---------|--------|
| `id` | `.()`, which is `fn(x, x)` |
| `0` | `+()` |
| `1` | `*()` |
| `true` | `and()` |
| `false` | `or()` |
| `[]` | `cat()` |
| `""` | `[]` |
| `'a'` | `char(97)` |
| `"abc"` | `['a','b','c']` |
| `∅` | `union()` |
| `{1,2,3}` | `map((1,true), (2,true), (3,true))` |
| `String` | `List(Char)` |
| `Char` | isomorphic to the whole numbers 0..1114111 without the surrogates 55296..57343 |
| `Integer` | `fn(x, and(Number(x), =(mod(x,1),0)))` |
| `Even` | `fn(x, and(Number(x), =(mod(x,2),0)))` |
| `Vec(n)` | `fn(xs, and(List(Any)(xs), =(len(xs),n)))` |
| `if` | `get(map((true,x), (false,y)), cond)` |
| `fix(f)` | `f(defer(fix(f)))` |
| `∀x ∈ T. P(x)` | `sub(T, P)` |
| `∃x ∈ T. P(x)` | a value of `inter(T, P)` |
| `P ∧ Q` | `inter(P,Q)` |
| `x : T` | `T(x) = true` |
| `Maybe(a)` | predicate with constructors `map(("nothing",()), ("just",a))` |
| `Either(e,a)` | predicate with constructors `map(("left",e), ("right",a))` |
| `Effect(a)` | predicate with constructors `map(("err",String), ("ok",a), ("deferred",Effect(a)))` |
| `ok(x)` | `map(("ok",x))` |
| `err(msg)` | `map(("err",msg))` |
| `defer(f)` | `map(("deferred",f))` |
| `async(f,k)` | `map(("deferred", map(("compute",f), ("continue",k))))` |
| `read(path)` | `defer(fn((), runtime_read(path)))` |
| `write(p,x)` | `defer(fn((), runtime_write(p,x)))` |
| `runtime` | `map((read,...), (write,...), (scheduler,...))` |
| `Theory` | names with their values, the value of `export(...)` |
| `import("m" => M(f), body)` | `let((M, value of the file), (f, M("f")), body)` |
| `open(path)` | the effect that gives `ok(value of the file)` or `err(msg)` |
| monoid | `(S, op, e) : Monoid` |
| ring | `(S, add, zero, mul, one) : Ring` |
| vector space | `(G, R, scale) : VectorSpace`, where `R : Field` |
| category | `(Obj, Hom, comp, id) : Category` |
| functor | `(C, D, F, fmap) : Functor` |
| isomorphism | `(A, B, f, g) : iso` |
| natural transformation | `(C, D, (F, fmap), (G, gmap), η) : NatTrans` |
| `proof of P for all of T` | `sub(T, P)` proven |
| `program` | `proof of its specification` |

---

## 18. Implementation Roadmap

### Stage 1 — Core Interpreter
*~3-6 months, one developer. Delivers a working, usable language.*

**Scope:**
- Calling convention `x(op, args...)` as foldl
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
- `proof(x => T, law(x))` — finite types, polynomials, and linear arithmetic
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

---

## Origin

axm was not designed.

It was derived from one question:

> *What if `1` and `+` are both functions?*

From `1(+, 2) = 3`, by following the logic of one idea to its natural conclusion, the entire language emerged — variadic operators, composition, immutable bindings, maps, sets, types, dependent types, proofs, effects, modules, algebraic structures, and category theory — without ever deciding anything.

Everything followed.

---

*axm — state one truth, derive the rest.*

# axm

> *One axiom. Everything follows.*

axm is a programming language, a type system, and a proof assistant — all unified under a single primitive: **the map**. It was not designed. It was derived from one question:

> *What if `1` and `+` are both functions?*

From `1(+)(2) = 3`, by following the logic of one idea to its conclusion, the entire language emerged — without ever deciding anything. Everything followed.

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
x(op)(args...)
```

`x` is the **seed**, `op` is the **operator**, `args` are folded over `op` starting from `x`.

```
1(+)(2)       = 3    -- fold + over [2] starting from 1
1(+)(2, 3)    = 6    -- fold + over [2,3] starting from 1
1(+)()        = 1    -- empty fold returns the seed
```

Results are values. Values are functions. So results are functions — chains flow naturally:

```
1(+)(2)(+)(3)     = 6
1(+)(2)(*)(3)     = 9
"a"(cat)("b")     = "ab"
```

---

## 2. Evaluation Strategy

axm is **eager by default** — values are evaluated in topological dependency order. Bindings are simultaneous declarations, not sequential steps:

```
x  =  y(+)(1)    -- x depends on y
y  =  2          -- y declared after x, but that is fine
```

The compiler builds a dependency graph and evaluates in the correct order. Circular dependencies without a base case are compile-time errors.

**`defer` suspends evaluation explicitly:**

```
defer(x)    -- suspend x, do not evaluate yet
force(x)    -- evaluate a deferred value
```

Deferred values are evaluated exactly once when forced, then cached.

**Infinite structures use `defer`:**

```
naturals  =  cat([0], defer(lmap(inc, naturals)))
take(5, naturals)  =  [0,1,2,3,4]
```

---

## 3. Operators

### Variadic Monoids

Every operator is a fold over its own domain, carrying its identity element inside:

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
| `cat`    | List     | `[]`     | concatenation        |
| `union`  | Set/Map  | `∅`      | union                |
| `inter`  | Set/Map  | `U`      | intersection         |
| `=`      | Binding  | `_`      | unification          |

### Overloaded Operators

Some operators dispatch by domain — same symbol, different behavior:

| Operator | Domain           | Operation          |
|----------|------------------|--------------------|
| `<`      | (Number, Number) | numeric less-than  |
| `<`      | (Type, Type)     | strict subtype     |
| `<`      | (Set, Set)       | strict subset      |
| `=`      | (Number, Number) | numeric equality   |
| `=`      | (Type, Type)     | type equality      |
| `=`      | (a, a)           | structural equality|

Overloading is a map of domain pairs to implementations. Calling `op(x,y)` looks up `(type(x), type(y))` — if found, valid; if missing, type error.

### User-Defined Operators

Any user can define a new operator — but must prove it satisfies the three monoid laws.

**The Three Laws** (written in axm):

```
-- Law 1: left identity
map(x, =(op(id(op), x), x))

-- Law 2: right identity
map(x, =(op(x, id(op)), x))

-- Law 3: associativity
map((x,y,z), =(op(op(x,y),z), op(x,op(y,z))))
```

**Five requirements:**

```
1.  binary definition     -- map((x,y), ...)
2.  identity declaration  -- e = id(op)
3.  proof(left identity)
4.  proof(right identity)
5.  proof(associativity)
```

No proofs — no operator. Once proven, variadics and chaining come for free.

**Example — `max`:**

```
max  =  map((x,y), get(map(true, x, false, y), x(>)(y)))

proof(P1)  =  map(x,     =(max(id(max), x), x))
proof(P2)  =  map(x,     =(max(x, id(max)), x))
proof(P3)  =  map((x,y,z), =(max(max(x,y),z), max(x,max(y,z))))

-- now free:
max()              =  id(max)    -- -∞
max(1, 3, 2)       =  3
1(max)(3)(max)(2)  =  3
```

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

### Arity Rule

Composition is valid only when arities match:

```
.(f, g)   requires   |range(g)| = |domain(f)|
```

```
.(neg, abs)       -- abs:1->1, neg:1->1  ✓
.(+, split(2))    -- split:1->2, +:2->1  ✓
.(+, neg)         -- neg:1->1, +:2->1    ✗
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
x  =  1
y  =  x(+)(1)    -- y = 2
z  =  y(*)(x)    -- z = 2
```

These three lines are not steps. They are simultaneous facts. Order does not matter.

### Unification

`=` is itself a variadic operator:

```
=()        =  _       -- unconstrained wildcard
=(x)       =  x       -- trivially true
=(x, y)    =  x and y are the same
=(x, y, z) =  x, y, and z are all the same
```

Rebinding is a contradiction — a compile-time unification failure:

```
x  =  1
x  =  2    -- ERROR: unification of 1 and 2 fails
```

### `_` — Wildcard

`_` is the identity of `=`. It appears only in unification patterns:

```
=(_, x)   =  x    -- _ matches anything, x is bound
=(_, _)   =  _    -- both sides unconstrained
```

`_` is not a sentinel for missing values. Missing map keys are type errors, not `_`.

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
```

### Arity 2 → 1

```
div(x, y)  =  quotient of x / y
mod(x, y)  =  remainder of x / y
fst(x, y)  =  x
snd(x, y)  =  y
get(M, k)  =  value at key k in map M  (requires proof k ∈ domain(M))
```

### Arity 2 → 2

```
divmod(x, y)  =  (div(x,y), mod(x,y))   -- pair, more fundamental than div/mod
swap(x, y)    =  (y, x)
```

`div` and `mod` are projections of `divmod`:

```
div(x, y)  =  fst(divmod(x, y))
mod(x, y)  =  snd(divmod(x, y))
```

### Arity (Number, a) → aⁿ

```
duplicate(n, x)  =  (x, x, ..., x)    -- n copies of x
duplicate(2, 3)  =  (3, 3)
duplicate(2)     -- partial: a -> (a, a)
```

### Arity (List, Number) → (List, List)

```
split(xs, n)  =  ([xs[0..n-1]], [xs[n..]])
split([1,2,3,4], 2)  =  ([1,2], [3,4])
```

### `get` Requires a Domain Proof

```
get  :  (M : Map, k : domain(M)) -> range(M)
```

The type of `k` is the domain of `M` — passing a key outside that domain is a type error:

```
get(map(1,2), 1)   =  2    -- 1 ∈ domain  ✓
get(map(1,2), 3)   =  ✗    -- TYPE ERROR: 3 ∉ domain
```

This eliminates missing key errors entirely — at compile time, not runtime.

---

## 7. Everything is a Map

A map is the one data structure in axm:

```
map()                  =  ∅             -- empty map
map(k, v)              =  {k -> v}
map(k1,v1, k2,v2)      =  {k1->v1, k2->v2}
```

Everything else is a special case:

```
-- Sets are maps to Boolean
{1, 2, 3}  =  map(1,true, 2,true, 3,true)

-- Strings are List(Char), Char is Number (Unicode codepoint)
Char       =  inter(Number, Range(0, 1114111))
'a'        =  97
"abc"      =  [97, 98, 99]
""         =  []

-- String is a strict subtype of List
String  <  List

-- Functions are infinite maps
neg  =  map(0,0, 1,-1, 2,-2, ...)
+    =  map((0,0),0, (0,1),1, ...)

-- Function application is map lookup
f(x)  =  get(f, x)
```

---

## 8. Types

A type is a set. A set is a map to Boolean. Therefore a type is just a map:

```
Number    =  map(x, true)
Char      =  inter(Number, Range(0, 1114111))
String    =  List(Char)
Even      =  map(x, =(mod(x,2), 0))
Positive  =  map(x, >(x, 0))
```

### Type Algebra — Free from Set Operations

```
union(Number, String)    -- Number | String
inter(Number, Positive)  -- positive numbers only
comp(Number)             -- everything NOT a Number
diff(Number, Zero)       -- Numbers excluding 0
```

### Subtyping is Subset

```
sub(A, B)   -- A ⊆ B, non-strict
A < B       -- A ⊂ B, strict (A ≠ B)

sub(Even, Number)    =  true    -- Even ⊆ Number  ✓
sub(String, List)    =  true    -- String ⊆ List  ✓
sub(Number, Even)    =  false   ✗
```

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
x(op)(args...)   requires   (type(x), type(args...)) ∈ domain(op)
```

**Rule 2 — Composition requires matching arity:**
```
.(f, g)          requires   range(g) = domain(f)
```

**Rule 3 — Unification requires matching types:**
```
=(x, y)          requires   type(x) = type(y)
```

### Type Membership Tests

Instead of asking "what type is x", axm asks "does x belong to type T":

```
get(Number, x)   =  true/false
get(Even, x)     =  true/false
```

There is no `type(x)` function and no global type registry.

---

## 9. Dependent Types

A dependent type is a type that depends on a value — a map from values to types:

```
Vec(n)       =  map(xs, =(len(xs), n))
Vec(3)       =  the set of all lists of length 3

Matrix(n,m)  =  map(xs, =(shape(xs), (n,m)))
Range(a,b)   =  inter(>(a), <(b))
NonEmpty(T)  =  diff(T, id(cat))
```

`Vec` itself is a map from Number to Type:

```
Vec  =  map(0, Vec(0), 1, Vec(1), 2, Vec(2), ...)
```

Type checking remains map lookup:

```
get(Vec(3), [1,2,3])   =  =(len([1,2,3]), 3)  =  true   ✓
get(Vec(3), [1,2])     =  =(len([1,2]),   3)  =  false  ✗
```

---

## 10. Proofs

A proposition is a type. A proof is a value that inhabits that type. Proof checking is type checking is map lookup.

```
-- Proposition: 1 + 1 = 2
P  =  =(1(+)(1), 2)

-- Proof: evaluate it
proof(P)  =  1(+)(1)

-- Check
get(P, proof(P))  =  =(2, 2)  =  true   ✓
```

The computation **is** the proof.

### Quantifiers

```
-- For all: a map from any x to a proof of P(x)
map(x, proof(P(x)))

-- There exists: a witness x and a proof of P(x)
(x, proof(P(x)))
```

Neither requires new syntax — `∀` is `map`, `∃` is a pair.

### Infinity

```
-∞  =  id(max)    -- identity of max
+∞  =  id(min)    -- identity of min
```

### Logical Connectives

| Logic      | axm                    | Meaning                        |
|------------|------------------------|--------------------------------|
| `P ∧ Q`    | `inter(P, Q)`          | both must hold                 |
| `P ∨ Q`    | `union(P, Q)`          | at least one holds             |
| `¬P`       | `comp(P)`              | P does not hold                |
| `P ⟹ Q`  | `sub(P, Q)`            | map from proof of P to proof of Q |
| `∀x. P(x)` | `map(x, proof(P(x)))`  | for every x, produce a proof   |
| `∃x. P(x)` | `(x, proof(P(x)))`     | a witness and its proof        |

---

## 11. Pattern Matching

Pattern matching is `get` with richer keys — no new primitives needed.

### Exact Match

```
get(map(
  1,  "one",
  2,  "two",
  _,  "other"    -- wildcard default
), x)
```

### Boolean Match — `if`

`if` is not a primitive. It is a named convenience over `get`:

```
if(cond, x, y)  =  get(map(true, x, false, y), cond)
```

Both forms are valid:

```
-- using if
if(=(n,0), 1, n(*)(fact(n(-)(1))))

-- using get/map
get(map(0, 1, _, n(*)(fact(n(-)(1)))), n)
```

### Structural Match

Match on shape using `get`, then bind sub-parts with `head`, `tail`, and `=`:

```
-- match on xs
get(map([], "empty", _, "non-empty"), xs)

-- bind sub-parts
h  =  head(xs)
t  =  tail(xs)
```

### Type Membership Match

```
isNum  =  get(Number, x)
get(map(
  true,  "it is a number",
  false, get(map(
           true,  "it is a string",
           false, "something else"
         ), get(String, x))
), isNum)
```

---

## 12. Recursion and Loops

axm has no loops — mutation is required for a loop counter. All iteration is expressed through recursion.

### Fixed Point — `fix`

```
fix  =  map(f, f(defer(fix(f))))
```

`fix(f)` is the value where `f(x) = x`. The recursive call is deferred — never evaluated until demanded, only in the recursive case:

```
fact(0)   -- base case: defer never forced  ✓
fact(3)   -- recursive case: defer unrolls step by step  ✓
```

Direct recursive bindings are sugar over `fix`:

```
-- sugar (preferred)
fact  =  map(n, get(map(
           0,  1,
           _,  n(*)(fact(n(-)(1)))
         ), n))

-- desugared
fact  =  fix(map(self, map(n, get(map(
           0,  1,
           _,  n(*)(self(n(-)(1)))
         ), n))))
```

### Common Patterns

```
-- map over a list
lmap  =  map((f,xs), get(map(
           [],  [],
           _,   cat([f(head(xs))], lmap(f, tail(xs)))
         ), xs))

-- filter a list
filter  =  map((f,xs), get(map(
             [],   [],
             _,    get(map(
                     true,   cat([head(xs)], filter(f, tail(xs))),
                     false,  filter(f, tail(xs))
                   ), f(head(xs)))
           ), xs))

-- fold is already variadic monoid operators
+(1, 2, 3, 4)   =  10
*(1, 2, 3, 4)   =  24
```

---

## 13. Effects, I/O, and Errors

All effects — I/O, errors, async, recursion — are modeled uniformly as **tagged maps sequenced as a monoid**.

### The Three Tags

```
ok(x)     =  map(ok,       x)    -- success
err(msg)  =  map(err,      msg)  -- failure
defer(f)  =  map(deferred, f)    -- suspended computation
```

| Tag | Meaning | Sequence behavior |
|-----|---------|-------------------|
| `ok` | success, value ready | continue |
| `err` | failure with reason | short circuit |
| `deferred` | suspended | force then continue |

The tag table never grows. All effects are expressed with these three.

### Effect Monoid

```
effect()        =  ok(())
effect(e1, e2)  =  get(map(
                     ok,        e2,
                     err,       e1,
                     deferred,  effect(force(e1), e2)
                   ), tag(e1))
```

Monoid proofs:

```
effect(ok(()), e)  =  e    ✓   -- left identity
effect(e, ok(()))  =  e    ✓   -- right identity
effect(effect(e1,e2),e3)  =  effect(e1,effect(e2,e3))  ✓   -- associativity
```

### I/O is Named `defer`

```
read(path)      =  defer(map((), runtime_read(path)))
write(path, x)  =  defer(map((), runtime_write(path, x)))
log(msg)        =  defer(map((), runtime_log(msg)))
```

axm never touches the world directly. Every I/O is a description — the runtime executes it.

### The Runtime is a Map

```
runtime  =  map(
              read,      map(path,     ...),
              write,     map((path,x), ...),
              log,       map(msg,      ...),
              scheduler, ...
            )
```

### Tagged Unions — Maybe, Either, Effect

All three are the same structure — a map with two keys:

| Name | Failure tag | Failure type | Success tag | Success type |
|------|-------------|--------------|-------------|--------------|
| `Maybe(a)` | `nothing` | `()` | `just` | `a` |
| `Either(e,a)` | `left` | `e` | `right` | `a` |
| `Effect(a)` | `err` | `String` | `ok` | `a` |

```
Maybe(a)    =  map(nothing, (),     just,  a)
Either(e,a) =  map(left,   e,      right, a)
Effect(a)   =  map(err,    String, ok,    a)
```

`Effect` is `Maybe` with a reason. `Either` is the general case.

### Error Handling is Pattern Matching

```
result  =  safe_div(10, 0)

get(map(
  ok,        map(v,   v(+)(1)),
  err,       map(msg, log(msg)),
  deferred,  map(f,   force(f))
), tag(result))
```

No try/catch. No exceptions.

### Async

Async is `defer` with a continuation — a description of what to do when the value is ready:

```
async(f, k)  =  map(deferred, map(
                  compute,   f,
                  continue,  k
                ))
```

`k : a -> Effect(b)` — given the result, produce the next effect.

```
-- fetch two URLs concurrently
main  =  effect(
           async(fetch("url1"), map(r1, write("out1", r1))),
           async(fetch("url2"), map(r2, write("out2", r2)))
         )
```

Both start immediately. Neither blocks the other. The runtime scheduler manages concurrency.

### Safe Division

```
safe_div  =  map((x,y),
             map(proof(y(≠)(0)),
             x(/)(y)))
```

Requires a compile-time proof that the divisor is non-zero. Division by zero cannot occur at runtime.

---

## 14. Modules and Import

### Modules are Maps

```
Math  =  map(
           double,  map(x, x(*)(2)),
           square,  map(x, x(*)(x)),
           inc,     map(x, x(+)(1))
         )
```

### Module Interface is a Type

```
MathInterface  =  set(double, square, inc)

-- module satisfies interface if interface ⊆ domain(module)
sub(MathInterface, domain(Math))  =  true    ✓
```

Missing exports are type errors — caught at compile time.

### Access is `get`

```
Math(double)(3)    =  6
Math(square)(4)    =  16
```

Module access is function application. Nested modules are nested map lookups:

```
Stdlib(Math)(double)(3)  =  6
```

### Import is `get` on the Filesystem

```
fs    =  map("std/math.axm", Math, "std/list.axm", List, ...)
Math  =  get(fs, "std/math.axm")
```

A path is a `String` — which is `List(Char)` — which is `List(Number)`. No new type needed.

### Two Kinds of Import

```
-- compile-time: static path, no Effect
Math  =  import("std/math")

-- runtime: dynamic path, returns Effect(Module)
load   =  map(name, import(cat("plugins/", name)))
result =  load("myplugin")    -- might fail
```

### Circular Imports

Bindings are simultaneous truth — circular imports are not a problem as long as there is no infinite recursion without a base case:

```
ModuleA  =  map(f, map(x, ModuleB(g)(x)))
ModuleB  =  map(g, map(x, ModuleA(f)(x)))
```

---

## 15. Algebraic Structures

axm already has monoids — the rest of abstract algebra builds naturally on top. Each level adds one proof requirement to the previous.

### The Hierarchy

```
Magma
└── Semigroup        -- + associativity
    └── Monoid       -- + identity
        └── Group    -- + inverses
            └── Abelian Group  -- + commutativity
                └── Ring       -- two operations + distributivity
                    └── Field  -- + multiplicative inverses
                        └── Module     -- + scalar multiplication by a Ring
                            └── VectorSpace  -- Module scaled by a Field
```

### Proof Requirements

| Structure | Additional proof over previous |
|-----------|-------------------------------|
| Magma | binary definition only |
| Semigroup | associativity |
| Monoid | left and right identity |
| Group | inverse function, left and right inverse |
| Abelian | commutativity |
| Ring | second operation (Monoid), left and right distributivity |
| Field | second operation is Abelian (excluding zero) |
| Module | scalar multiplication, four scalar proofs |
| VectorSpace | Module where scalars form a Field |

### All Structures are Types

```
Magma(T,op)     =  inter(T, hasBinaryOp(op))
Semigroup(T,op) =  inter(Magma(T,op),     hasAssoc(op))
Monoid(T,op)    =  inter(Semigroup(T,op), hasIdentity(op))
Group(T,op)     =  inter(Monoid(T,op),    hasInverse(op))
Abelian(T,op)   =  inter(Group(T,op),     hasCommutativity(op))
Ring(T,+,*)     =  inter(Abelian(T,+),    Monoid(T,*), hasDistributivity(+,*))
Field(T,+,*)    =  inter(Ring(T,+,*),     Abelian(T\{id(+)},*))
Module(M,R,+,*) =  inter(Abelian(M,+),   Ring(R,+,*), hasScaling(*))
VectorSpace     =  inter(Module,          Field(R,+,*))
```

Subtyping follows automatically:

```
VectorSpace < Module < Field < Ring < Abelian < Group < Monoid < Semigroup < Magma
```

### Examples

```
-- (Number, +) is a Group:    inv(x) = neg(x)   ✓
-- (Number, *) is NOT a Group: inv(0) undefined  ✗
-- (Number, +) is Abelian:    +(x,y) = +(y,x)   ✓
-- (Number, +, *) is a Field  ✓
-- (Integer, +, *) is a Ring but NOT a Field (1/2 ∉ Integer)  ✗
-- (Bool, or, and) is a Ring  ✓
-- (Complex, +, *) is a Field ✓
-- (Vec2, +) over Number is a VectorSpace ✓
```

### Generic Algorithms

Functions declare which structure they require — and work over any type satisfying it:

```
-- works over any Monoid
sum   =  map((op, xs), op(xs))

-- works over any Field (needs multiplicative inverse)
solve =  map((a, b), a(/)(b))

-- works over any type supporting <
sort  =  map((T, xs), ...)
```

---

## 16. Category Theory

### Category

```
Category(Obj, Mor, .)  :
  Obj  -- objects
  Mor  -- morphisms with domain and codomain
  .    -- composition: Mor(B,C) × Mor(A,B) -> Mor(A,C)
  id   -- identity morphism per object
  proof(associativity)   -- map((f,g,h), =(.(.(f,g),h), .(f,.(g,h))))
  proof(left identity)   -- map(f, =(.(id,f), f))
  proof(right identity)  -- map(f, =(.(f,id), f))
```

### axm IS a Category

```
Objects    =  Types
Morphisms  =  Functions (a -> b)
.          =  . (already defined)
id         =  id(.) (already defined)
```

All three category laws are already proven. axm is not just a language that uses category theory — it is a category.

### A Monoid is a Category with One Object

```
Monoid(T, op)  ≡  Category where:
  Obj  =  set(*)     -- one object
  Mor  =  T          -- elements are morphisms * -> *
  .    =  op         -- composition is the monoid operation
  id   =  id(op)     -- identity is the monoid identity
```

Everything in algebra is a special case of a Category.

### Functors

```
Functor(F, C, D)  :
  F     :  Obj(C) -> Obj(D)
  fmap  :  Mor(C,a,b) -> Mor(D,F(a),F(b))
  proof(identity)    -- map(A, =(fmap(id(A)), id(F(A))))
  proof(composition) -- map((f,g), =(fmap(.(f,g)), .(fmap(f),fmap(g))))
```

`List`, `Maybe`, `Effect` are all Functors in axm:

```
-- List functor
fmap_List   =  lmap

-- Maybe functor
fmap_Maybe  =  map((f,m), get(map(
                 just,    .(just,f),
                 nothing, nothing
               ), tag(m)))

-- Effect functor
fmap_Effect  =  map((f,e), get(map(
                  ok,       .(ok,f),
                  err,      e,
                  deferred, defer(.(fmap_Effect(f), force(e)))
                ), tag(e)))
```

### Natural Transformations

```
NatTrans(η, F, G)  :
  η  :  map(A, F(A) -> G(A))
  proof(naturality)  -- map((f,A,B), =(.(η(B),fmap_F(f)), .(fmap_G(f),η(A))))
```

Example — `head` is a natural transformation from `List` to `Maybe`:

```
η  =  map(A, map(xs, get(map(
        [],  nothing,
        _,   just(head(xs))
      ), xs)))
```

### Full Structure Hierarchy

```
Category
└── Functor
    └── NatTrans

Magma
└── Semigroup
    └── Monoid  ≡  Category with one object
        └── Group
            └── Abelian Group
                └── Ring
                    └── Field
                        └── Module
                            └── VectorSpace
```

---

## 17. The Full Collapse

Everything in axm reduces to one primitive — **the map**:

```
value            ≡  map to itself
set              ≡  map to Boolean
type             ≡  map to Boolean          -- same as set
dependent type   ≡  map to type
function         ≡  map from domain to range
operator         ≡  map from tuples to values
monoid           ≡  operator + identity + three proofs
program          ≡  map from input to output
proof            ≡  value inhabiting a type
constant         ≡  id in context
new operator     ≡  proven monoid
tagged union     ≡  map with two keys
Maybe/Either     ≡  tagged union
Effect/IO        ≡  tagged union + monoid sequencing
error handling   ≡  pattern match on tag
defer            ≡  deferred computation tag
async            ≡  deferred with continuation
read/write/log   ≡  named deferred effects
runtime          ≡  map from operations to implementations
module           ≡  map of names to values
interface        ≡  set of names (a type)
import           ≡  get on filesystem map
algebraic struct ≡  inter over proof requirements
Category         ≡  the most general algebraic structure
axm itself       ≡  a Category
evaluation       ≡  eager by default, defer for suspension
```

### Constants Table

```
id      =  map(op, op())     -- generic identity, the one true constant
0       =  id(+)
1       =  id(*)
true    =  id(and)
false   =  id(or)
[]      =  id(cat)
""      =  []                -- String = List(Char)
∅       =  id(union)
_       =  id(=)             -- unification wildcard only
-∞      =  id(max)
+∞      =  id(min)
id(.)   =  id                -- fixed point: identity of composition is itself
```

### Tower

| Concept | In axm |
|---------|--------|
| `id` | `map(op, op())` |
| `0` | `id(+)` |
| `1` | `id(*)` |
| `true` | `id(and)` |
| `false` | `id(or)` |
| `[]` | `id(cat)` |
| `""` | `[]` |
| `'a'` | `97` |
| `"abc"` | `[97,98,99]` |
| `∅` | `id(union)` |
| `_` | `id(=)` — wildcard only |
| `-∞` | `id(max)` |
| `+∞` | `id(min)` |
| `{1,2,3}` | `map(1,true, 2,true, 3,true)` |
| `String` | `List(Char)` |
| `Char` | `inter(Number, Range(0,1114111))` |
| `Even` | `map(x, =(mod(x,2),0))` |
| `Vec(n)` | `map(xs, =(len(xs),n))` |
| `if` | `get(map(true,x, false,y), cond)` |
| `fix(f)` | `f(defer(fix(f)))` |
| `∀x.P(x)` | `map(x, proof(P(x)))` |
| `∃x.P(x)` | `(x, proof(P(x)))` |
| `P ∧ Q` | `inter(P,Q)` |
| `Maybe(a)` | `map(nothing,(), just,a)` |
| `Either(e,a)` | `map(left,e, right,a)` |
| `Effect(a)` | `map(err,String, ok,a)` |
| `ok(x)` | `map(ok,x)` |
| `err(msg)` | `map(err,msg)` |
| `defer(f)` | `map(deferred,f)` |
| `async(f,k)` | `map(deferred, map(compute,f, continue,k))` |
| `read(path)` | `defer(map((), runtime_read(path)))` |
| `write(p,x)` | `defer(map((), runtime_write(p,x)))` |
| `runtime` | `map(read,..., write,..., scheduler,...)` |
| `module` | `map(name,value,...)` |
| `import(path)` | `get(fs, path)` |
| `Monoid(T,op)` | `inter(Semigroup(T,op), hasIdentity(op))` |
| `Group(T,op)` | `inter(Monoid(T,op), hasInverse(op))` |
| `Ring(T,+,*)` | `inter(Abelian(T,+), Monoid(T,*), hasDistributivity(+,*))` |
| `Field(T,+,*)` | `inter(Ring(T,+,*), Abelian(T\{id(+)},*))` |
| `VectorSpace` | `inter(Module, Field(R,+,*))` |
| `Functor(F)` | `inter(Category(C), Category(D), hasFmap)` |
| `proof of P` | `value of type P` |
| `program` | `proof of its specification` |

---

## 18. Implementation Roadmap

### Stage 1 — Core Interpreter
*~3-6 months, one developer. Delivers a working, usable language.*

**Scope:**
- Calling convention `x(op)(args...)` as foldl
- Variadic monoid operators with built-in identity
- Immutable bindings, topological evaluation order
- Maps as the one data structure
- Pattern matching via `get` with `_` wildcard
- Composition `.` and `..` with arity checking
- Recursion via `fix` and `defer`
- Effect monoid — `ok`, `err`, `deferred`
- Basic I/O via named deferred effects
- Module system — maps, `import`, filesystem
- REPL and file execution

**Not included:** type checking, proof verification

**Deliverable:** an interpreter in Haskell, OCaml, or Rust. Prototype axm programs run correctly.

---

### Stage 2 — Type Checker
*~6-12 months. Delivers compile-time safety.*

**Scope:**
- Basic type inference — resolve types of expressions
- Monoid operator domain checking
- Arity checking for composition
- Overloading dispatch by domain type
- `String < List`, `Char = Number` subtyping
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
- `safe_div` — proof that divisor ≠ 0
- Type-level computation
- Termination checking for `fix` — structural recursion
- Refinement types — `inter(Number, Positive)`

**Not included:** full proof verification, algebraic structure checking

**Deliverable:** dependent types catch entire classes of runtime errors. Programs carry compile-time correctness guarantees.

---

### Stage 4 — Proof Checker
*~2-5 years. Delivers a proof assistant.*

**Scope:**
- Monoid law verification — compiler checks user proofs
- User-defined operators with full certification
- Algebraic structure hierarchy — Semigroup, Group, Ring, Field
- Generic algorithms over algebraic structures
- Module and VectorSpace
- Category, Functor, NatTrans

**Deliverable:** axm becomes a full proof assistant. Programs are provably correct by construction. Equivalent to a cleaner, more unified Lean.

---

### Stage 5 — Production Runtime
*~ongoing. Delivers a production-ready language.*

**Scope:**
- Compiler to native code or WASM
- Concurrent scheduler for `async`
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
✓  composition with arity checking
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

From `1(+)(2) = 3`, by following the logic of one idea to its natural conclusion, the entire language emerged — variadic operators, composition, immutable bindings, maps, sets, types, dependent types, proofs, effects, modules, algebraic structures, and category theory — without ever deciding anything.

Everything followed.

---

*axm — state one truth, derive the rest.*

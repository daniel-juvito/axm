# axm: library

> **On main.** This file describes the libraries of the branch `v0`. On main the library is the prelude, [`lib/prelude.axm`](lib/prelude.axm), natural numbers, [`lib/nat.axm`](lib/nat.axm), and structures, [`lib/structures.axm`](lib/structures.axm); the rest is to be ported. On main a structure carries its inverses, as in `Group(S, op, e, inv)`, and its laws are a predicate on elements. Groups and quotients are in [`lib/group.axm`](lib/group.axm) and [`lib/quotient.axm`](lib/quotient.axm): on main a quotient is a pair `(S, r)`, and laws on it hold up to `r`, so there is no `class` or `lift`.


Laws and structures (`Semigroup`, `Monoid`, `Group`, quotients, categories, functors), and the functions and tagged types that are written in axm itself. The language itself is in [CORE.md](CORE.md) and [SPEC.md](SPEC.md); how laws are proven is in [CHECKER.md](CHECKER.md).

Section numbers are those of [SPEC.md](SPEC.md), so a reference such as "section 10" still finds its place. A section that is split between files keeps its number in each, and [SPEC.md](SPEC.md) says at the old place where each part is now.

---

## 12. Recursion and Loops

### Common Patterns

```
-- map over a list
lmap:  fn((f,xs), get(map(
           ([],  []),
           (_,   cat([f(head(xs))], defer(lmap(f, tail(xs)))))
         ), xs))

-- the tail is deferred, so lmap and filter also work on infinite lists

-- filter a list
filter:  fn((f,xs), get(map(
             ([],   []),
             (_,    get(map(
                     (true,   cat([head(xs)], defer(filter(f, tail(xs))))),
                     (false,  filter(f, tail(xs)))
                   ), f(head(xs))))
           ), xs))

-- fold a list from the left
fold:  fn((op, acc, xs), get(map(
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
Unit:    fn(x, not(≠(x, ())))

Maybe:   fn(a, fn(m, and(Tagged(m), match(map(
             ("nothing",  Unit),
             ("just",     a),
             (_,        fn(_, false))
           ), m))))

Either:  fn((e, a), fn(m, and(Tagged(m), match(map(
             ("left",     e),
             ("right",    a),
             (_,        fn(_, false))
           ), m))))

Effect:  fn(a, fn(m, and(Tagged(m), match(map(
             ("err",      String),
             ("ok",       a),
             ("deferred", fn(_, true)),
             (_,        fn(_, false))
           ), m))))
```

```
Maybe(Even)(just(2))    =  true     -- just(2) ∈ Maybe(Even)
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
match:  fn((m, r), m(tag(r))(r(tag(r))))
```

```
result:  safe_div(10, 0)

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

`k ∈ →(a, Effect(b))` — given the result, produce the next effect.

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
safe_div:  fn((x, y), if(=(y, 0),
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
semigroup:       fn((S, op, e), (S, op))
additive:        fn((S, add, zero, mul, one), (S, add, zero))
multiplicative:  fn((S, add, zero, mul, one), (S, mul, one))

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
cong:   fn((x, y), mod(x - y, 12) = 0)

Equivalence(Integer, cong)    =  true
claim(Equivalence(Integer, cong), 1 cong 13 cong 25)    =  true

Equivalence(Number, <)    =  false    -- not reflexive
Equivalence(Number, fn((x, y), not(x > y)))        =  false    -- not symmetric
Equivalence(Number, fn((x, y), abs(x - y) < 1))    =  false    -- not transitive
```

Every function `f` gives one, its kernel: `x` and `y` are related if `f(x)` and `f(y)` are the same.

```
kernel:   fn(f, fn((x, y), f(x) = f(y)))

Equivalence(List(Number), kernel(len))    =  true
kernel(len)([1, 2], [5, 6])    =  true
```

`f` needs a result that `=` can compare for every member of `S`. If the checker cannot follow `f`, as with a `fold` over a list of any length, the claim is rejected, unless the program proves it first.

Being a Field is a condition on the scalars of a vector space. A vector space itself is not a field: it has no multiplication of two vectors.

### All Structures are Types

```
Magma:      fn((S, op), sub(×(S, S), fn((x,y), has(S, op(x,y)))))
Semigroup:  fn((S, op), and(Magma(S, op), assoc(S, op)))
Monoid:     fn((S, op, e), and(Semigroup(S, op), has(S, e), neutral(S, op, e)))
Group:      fn((S, op, e), and(Monoid(S, op, e), inverses(S, op, e)))
Abelian:    fn((S, op, e), and(Group(S, op, e), commutes(S, op)))
Semiring:   fn((S, add, zero, mul, one), and(
                Monoid(S, add, zero), commutes(S, add), Monoid(S, mul, one),
                distributes(S, add, mul), absorbs(S, zero, mul)))
Ring:       fn((S, add, zero, mul, one), and(
                Semiring(S, add, zero, mul, one), Abelian(S, add, zero)))
Field:      fn((S, add, zero, mul, one), and(
                Ring(S, add, zero, mul, one), Abelian(diff(S, {(zero)}), mul, one)))
Module:       fn((G, R, scale), and(Abelian(G), Ring(R), scaling(G)(R)(scale)))
VectorSpace:  fn((G, R, scale), and(Module(G, R, scale), Field(R)))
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
neutral:   fn((S, op, e), sub(S, fn(x, and(=(op(e,x), x), =(op(x,e), x)))))
commutes:  fn((S, op), sub(×(S, S), fn((x,y), =(op(x,y), op(y,x)))))
inverses:  fn((S, op, e), sub(S, fn(x, not(sub(inter(S, fn(y, =(op(x,y), e))), {})))))

distributes:  fn((S, add, mul), sub(×(S, S, S), fn((x,y,z), and(
                  =(mul(x, add(y,z)), add(mul(x,y), mul(x,z))),
                  =(mul(add(x,y), z), add(mul(x,z), mul(y,z)))))))
absorbs:      fn((S, zero, mul), sub(S, fn(x, and(=(mul(zero,x), zero), =(mul(x,zero), zero)))))
```

The laws of scaling take the group and the ring apart first:

```
scaling:  fn((M, plus, origin), fn((S, add, zero, mul, one), fn(scale, and(
              sub(×(S, M),    fn((r,v),   has(M, scale(r,v)))),
              sub(×(S, M, M), fn((r,v,w), =(scale(r, plus(v,w)), plus(scale(r,v), scale(r,w))))),
              sub(×(S, S, M), fn((r,s,v), =(scale(add(r,s), v), plus(scale(r,v), scale(s,v))))),
              sub(×(S, S, M), fn((r,s,v), =(scale(mul(r,s), v), scale(r, scale(s,v))))),
              sub(M, fn(v, =(scale(one,v), v)))))))
```

An inverse is a value that exists, and not one that is given. For numbers the checker solves the equation: `x + y = 0` gives `y = -x`, and `x * y = 1` gives `y = 1/x` if `x` is not 0. Then it proves that this `y` is in `S`.

### Examples

With `xor: fn((x, y), ≠(x, y))`:

```
Semigroup(Number, max)              -- no identity, section 3
Abelian(Number, +, 0)               -- the inverse of x is neg(x)
Monoid(Number, *, 1)                -- not a Group: 0 has no inverse
Semiring(Bool, or, false, and, true)  -- not a Ring: or has no inverse for true
Field(Bool, xor, false, and, true)  -- so it is a Ring too
Ring(Integer, +, 0, *, 1)           -- not a Field: 1/2 is not an Integer
Field(Number, +, 0, *, 1)
```

The complex numbers are a Field too. `a + bi` is the pair `(a, b)`, and only `(0, 0)` has no inverse, because `a² + b²` is 0 only if `a` and `b` are (section 10). The parts are fractions, as every `Number` is:

```
C:      ×(Number, Number)
cplus:  fn((x, y), let((a, b): x, (c, d): y, (a(+, c), b(+, d))))
cmul:   fn((x, y), let((a, b): x, (c, d): y, (a(*, c)(-, b(*, d)), a(*, d)(+, b(*, c)))))

Field(C, cplus, (0, 0), cmul, (1, 0))  =  true     -- passed
```

Pairs of numbers, added and scaled part by part, are a vector space over the numbers:

```
V:      ×(Number, Number)
plus:   fn((p, q), (fst(p)(+, fst(q)), snd(p)(+, snd(q))))
scale:  fn((r, p), (r(*, fst(p)), r(*, snd(p))))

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
total:  on(Monoid, fn((S, op, e), fn(xs, fold(op, e, xs))))
power:  on(Monoid, fn((S, op, e), fn((x, n), get(map(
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

NonZero:  diff(Number, {(0)})
inverse(NonZero, *, 1)(4)  =  1/4
inverse(NonZero, *, 1)(0)  -- ERROR: Number 0 is not in the domain
inverse(Number, *, 1)      -- ERROR: tuple (Number, *, 1) is not in the domain Group: there is no inverse for Number 0
```

It is restricted twice, as if it were written with `on`: `inverse` to groups, and `inverse(S, op, e)` to `S`. The value is found as in the proof of a group: every member of a finite `S` is tried, and for numbers and tuples of numbers the equation is solved. If neither finds it, the call is an error.

The multiplication of a Field is a group without zero. So this solves `x * b = a` in every Field:

```
solve:  on(Field, fn((S, add, zero, mul, one), fn((a, b),
            mul(a, inverse(diff(S, {(zero)}), mul, one)(b)))))

solve(Number, +, 0, *, 1)(3, 4)  =  3/4

plus5:   fn((x, y), mod(x(+, y), 5))
times5:  fn((x, y), mod(x(*, y), 5))

solve({0, 1, 2, 3, 4}, plus5, 0, times5, 1)(3, 4)  =  2    -- 2 * 4 = 8, and 8 mod 5 = 3
```

The checker uses the same solution in laws, for example that `solve` gives a solution:

```
proof((a: Number, b: NonZero), =(solve(Number, +, 0, *, 1)(a, b)(*, b), a))
```

### Quotient Types

A quotient `S / r` counts the members of `S` that are related by `r` as one. `r` must be an equivalence relation on `S`, and the members of `S / r` are its classes. A clock is the example that everybody knows: 5 and 17 are the same hour.

```
congruent:   fn(n, fn((x, y), mod(x - y, n) = 0))

Z12:   Integer / congruent(12)
hour:   class(Z12)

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
map(hour(5): "five", hour(3): "three")(hour(17))    =  "five"
```

**`lift` gives functions on classes.** `lift(A, f)` is `f` on the members of the classes in `A`. `A` is a quotient, or a product with quotients in it. The parts of that product that are no quotient stay as they are.

```
plus:   lift(×(Z12, Z12), fn((a, b), hour(a + b)))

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
times:   lift(×(Real, Real), fn((x, y), claim(multiply_regular(x, y), real(multiply(x, y)))))
```

A Theorem about the members can also be a step in a proof about their classes.

The fractions are pairs of whole numbers, where `(a, b)` and `(c, d)` are the same if `a * d = b * c`:

```
Pairs:   ×(Integer, fn(n, and(Integer(n), n > 0)))
Ratio:   Pairs / fn((p, q), (fst(p) * snd(q)) = (snd(p) * fst(q)))
ratio:   class(Ratio)

(ratio(2, 4) = ratio(1, 2))    =  true
lift(Ratio, fn((a, b), a / b))(ratio(2, 4))    =  1/2
```

This relation is only transitive because `d` is not 0: from `a * d = b * c` and `c * f = d * e` follows `d * (a * f - b * e) = 0`. The checker finds such steps itself. It multiplies the equations that are known, so that products in them cancel (Buchberger's algorithm). With addition and multiplication made by `lift`, `Ratio` is proven to be a `Field`; see `examples/fractions.axm`. This works in every law:

```
proof((a: Number, b: Number, c: Number, a ≠ 0, (a * b) = (a * c)), b = c)
proof((a: Number, b: Number, c: Number, (a * b) = (a * c)), b = c)    -- ERROR: the law does not hold for (0, 0, 1)
```

Equal values can replace each other, and that sets limits:

- No function gives the member that a class was made from, because equal classes can be made from different ones. `lift` is the only way to use it, and `show(hour(5))` is an error.
- A class is equal to no other function, also if both have the same members. `hour(5) = fn(x, and(Integer(x), mod(x - 5, 12) = 0))` is `false`.
- Two quotients are equal if their sets are, and if the relations say the same about all members of the set. Classes of quotients that are not equal are not equal.

**Laws about classes.** Every class has a member, so a law about all classes of `S / r` is a law about all members of `S`. `proof` and the structures use this, also for products with quotients in them:

```
times:   lift(×(Z12, Z12), fn((a, b), hour(a * b)))

Ring(Z12, plus, hour(0), times, hour(1))    =  true
Field(Z12, plus, hour(0), times, hour(1))    =  false    -- hour(2) has no inverse

proof(h: Z12, (h plus h) = (hour(2) times h))
proof(h: Z12, (h plus h) = h)    -- ERROR: the law does not hold for the class of 1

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
proof((S, op, e): Group, sub(×(S, S), fn((x, y),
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
proof((S, op, e): Group, Group(S, .(op, swap), e))

pairs:  fn(op, fn((p, q), (op(fst(p), fst(q)), op(snd(p), snd(q)))))
proof((S, op, e): Group, Group(×(S, S), pairs(op), (e, e)))
```

If the two sides differ, the checker tries the law on some small structures. It is rejected only if it is false for one of them:

```
proof((S, op): Semigroup, sub(×(S, S), fn((x, y), =(op(x, y), op(y, x)))))
-- ERROR: the law does not hold for the structure ({0, 1}, fn((x, y), x))
```

For the same law about all groups, that structure is the group of the symmetries of a triangle, the smallest group whose operation is not commutative.

In a field, `1/x` is only used if it is proven that `x` is not zero. The type of `x` says so if it is `diff(S, {(zero)})`. So `solve` gives a solution in every field:

```
proof((S, add, zero, mul, one): Field, sub(×(S, diff(S, {(zero)})), fn((a, b),
  =(mul(solve(S, add, zero, mul, one)(a, b), b), a))))
```

In a ring and a field, a law can also ask whether something is zero. Then both answers are tried. A product in a field is zero only if a factor is, but in the ring of the numbers modulo 4, `2 * 2 = 0`:

```
integral:  fn((S, add, zero, mul, one), sub(×(S, S), fn((x, y),
               or(≠(mul(x, y), zero), =(x, zero), =(y, zero)))))

proof(x: Field, integral(x))
proof(x: Ring, integral(x))
-- ERROR: the law does not hold for the structure ({0, 1, 2, 3}, fn((x, y), mod(x(+, y), 4)), 0, fn((x, y), mod(x(*, y), 4)), 1)
```

Nothing is assumed about `1 + 1`: it is zero in the field of the numbers modulo 2. So a law that divides by it is not proven.

These are not proven: a law about all modules, vector spaces or categories, a law about lists of any length, and a law with another condition, such as "if `x * y = x * z` then `y = z`". But that every field is a vector space over itself is a law about fields, and is proven.

`<` and `sub` ask the same question, so `<(Abelian, Group)` is `true`, and `sub(Group, Abelian)` is `false`.

### `sum`

The built-in `sum` takes only an operation, and no structure:

```
-- works over any Monoid
sum:   fn((op, xs), fold(op, op(), xs))

sum(+, [1, 2, 3])        =  6
sum(cat, [[1], [2]])     =  [1, 2]
sum(=, [2, 2, 2])        -- ERROR: = is a relation, not a monoid
sum(-, [3, 2])           -- ERROR: - has no identity element

max:  fn((x, y), if(x(>, y), x, y))
Nat:  fn(x, and(Integer(x), not(<(x, 0))))

Monoid(Nat, max, 0)  =  true

sum(max, [1, 3, 2])      =  3
sum(max, [])             =  0

-- works over any type supporting <
sort:  fn((T, xs), ...)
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
Category:  fn((Obj, Hom, comp, id), and(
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
under:   fn((a, b), if(>(a, b), {}, {()}))
before:  fn((a, b), if(<(a, b), {()}, {}))
only:    fn((f, g), ())

Category({1, 2, 3}, under, only, fn(a, ()))   =  true
Category({1, 2, 3}, before, only, fn(a, ()))  =  true    -- rejected: the identity is not a morphism from Number 1 to itself
```

`comp` does not fold: `comp(f, g, h)` is an error, also with a claim. Its arguments are of different types.

### A Monoid is a Category with One Object

The elements of a monoid are the morphisms from the only object to itself, and the operation composes them:

```
one_object:  fn((T, op, e), ({()}, fn((a, b), T), op, fn(a, e)))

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
below:    fn(n, fn(x, and(Integer(x), not(<(x, 0)), <(x, n))))
FinSet:   ({1, 2}, fn((a, b), →(below(a), below(b))), ., fn(a, id))
Same:     (fn(a, a), fn(f, f))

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
injective:   fn((A, B, f), and(→(A, B)(f),
                 sub(×(A, A), fn((x, y), or(≠(f(x), f(y)), =(x, y))))))
surjective:  fn((A, B, f, g), and(→(A, B)(f), →(B, A)(g),
                 sub(B, fn(y, =(f(g(y)), y)))))
iso:         fn((A, B, f, g), and(surjective(A, B, f, g), surjective(B, A, g, f)))
```

If `A` or `B` is of the form `→(C, D)`, its members are compared by their results, as above. With `double: fn(x, x(*, 2))` and `half: fn(x, x(/, 2))`:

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
proof((S, op, e): Group, iso(S, S, inverse(S, op, e), inverse(S, op, e)))
```

`Char` is isomorphic to the numbers that are the code of a character (section 8). The surrogates are not, so without the last condition the claim is not proven:

```
Code:  fn(n, and(Integer(n), not(n(<, 0)), n(<, 1114112), or(n(<, 55296), n(>, 57343))))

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
Functor:     fn((C, D, F, fmap), and(Category(C), Category(D), functorial(C)(D)(F, fmap)))
functorial:  fn((Obj, Hom, comp, id), fn((Obj2, Hom2, comp2, id2), fn((F, fmap), and(
  sub(Obj, fn(a, has(Obj2, F(a)))),
  sub(×(Obj, Obj), fn((a, b), sub(Hom(a, b), fn(f, has(Hom2(F(a), F(b)), fmap(f)))))),
  sub(Obj, fn(a, =(fmap(id(a)), id2(F(a))))),
  sub(×(Obj, Obj, Obj), fn((a, b, c),
    sub(×(Hom(b, c), Hom(a, b)), fn((f, g), =(fmap(comp(f, g)), comp2(fmap(f), fmap(g)))))))))))
```

A functor between two orders is a function that keeps the order. A functor between two monoids is a homomorphism:

```
Add:  one_object(Number, +, 0)
Mul:  one_object(Number, *, 1)

Functor(Add, Add, fn(a, a), fn(x, x(*, 3)))  =  true     -- 3(x + y) = 3x + 3y
Functor(Add, Add, fn(a, a), fn(x, x(+, 3)))  =  true     -- rejected: fmap does not keep the identity of tuple ()
Functor(Mul, Mul, fn(a, a), fn(x, x(*, x)))  =  true     -- (xy)² = x²y²
```

A functor from `Axm` to itself takes types to types and functions to functions. `fmap(f)` is a function again, so `fmap` takes one argument at a time. `Maybe` (section 13) is one:

```
fmap_Maybe:  fn(f, fn(m, match(map(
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
fmap_List:   fn(f, fn(xs, lmap(f, xs)))

Functor(Axm, Axm, List, fmap_List)             =  true
Functor(Axm, Axm, List, fn(f, fn(xs, [])))     =  true    -- rejected: fmap does not keep the identity
```

This also holds if `fmap` calls itself, which is proven by induction on the list. If `fmap(f)([])` is `[]`, and `fmap(f)` gives `f(x)` for the first element and then does the same with the rest, it is `lmap`:

```
fmap_rec:  fn(f, fn(xs, if(xs = [], [], [f(head(xs))] ++ fmap_rec(f)(tail(xs)))))

Functor(Axm, Axm, List, fmap_rec)  =  true
```

`Effect` has such a function as well. It is not called a functor here, because two effects cannot be compared, so its laws can be neither proven nor broken, and the claim is rejected:

```
fmap_Effect:  fn(f, fn(e, match(map(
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
NatTrans:  fn((C, D, F, G, η), and(
  Functor(C, D, fst(F), snd(F)), Functor(C, D, fst(G), snd(G)), natural(C)(D)(F)(G)(η)))
natural:   fn((Obj, Hom, comp, id), fn((Obj2, Hom2, comp2, id2), fn((F, fmap), fn((G, gmap), fn(η, and(
  sub(Obj, fn(a, has(Hom2(F(a), G(a)), η(a)))),
  sub(×(Obj, Obj), fn((a, b), sub(Hom(a, b), fn(f,
    =(comp2(η(b), fmap(f)), comp2(gmap(f), η(a)))))))))))))
```

```
same:   (fn(a, a), fn(f, f))
top:    (fn(a, 3), fn(f, f))
Order:  ({1, 2, 3}, under, only, fn(a, ()))

NatTrans(Order, Order, same, top, fn(a, ()))  =  true     -- every object is under 3
NatTrans(Order, Order, top, same, fn(a, ()))  =  true     -- rejected: η does not give a morphism for Number 1
```

For functors from `Axm` to itself, a natural transformation is a function that treats all types alike. `just` is one, from the functor that changes nothing to `Maybe`. A function that asks for the type of its argument is not:

```
maybe:  (Maybe, fmap_Maybe)

NatTrans(Axm, Axm, same, maybe, fn(a, just))                                    =  true
NatTrans(Axm, Axm, same, maybe, fn(a, fn(x, if(Number(x), nothing, just(x)))))  =  true    -- rejected: η is not natural
```

Another example — `head` is a natural transformation from `List` to `Maybe`:

```
η:  fn(A, fn(xs, get(map(
        ([],  nothing),
        (_,   just(head(xs)))
      ), xs)))
```

```
list:  (List, fmap_List)

NatTrans(Axm, Axm, list, maybe, η)             =  true
NatTrans(Axm, Axm, list, same, fn(a, head))    =  true    -- rejected: `head` of [] is not a value
```

Taking the first element and then applying `f` is the same as applying `f` to every element and then taking the first.

### The Opposite Category

The opposite of a category has the same objects, and every morphism turned around. A morphism from `a` to `b` in it is one from `b` to `a`, and composing goes the other way:

```
opposite:   fn((Obj, Hom, comp, id),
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
homfrom:   fn((C, a), let(((Obj, Hom, comp, id), C),
               (fn(b, Hom(a, b)), fn(f, fn(g, comp(f, g))))))
homto:     fn((C, r), let(((Obj, Hom, comp, id), C),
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
ev:   fn(x, fn(f, f(x)))
```

Taking `X` to `→(→(X, Number), Number)` twice in this way is not a functor in `Axm`. A function on the functions from `X` can tell a map `k` from `.(k, id)`, so the identity is not kept.

For an `x` that is not a function or a map, `x(f)` is `f(x)` (section 1), so it is `ev(x)(f)`. A call always wins, so for a function `x` the same is written `ev(x)(f)`:

```
proof((x: Number, f: →(Number, Number)), x(f) = ev(x)(f))
```

### Yoneda

For a type `A` and an `x` in it, `ev(x)` is a natural transformation from `Hom(A, -)` to the functor that changes nothing. The lemma of Yoneda says that there are no others: every such natural transformation `η` is `ev(x)` for one `x`, and that `x` is `η(A)(id)`. So `x` is known from what it does to functions:

```
NatTrans(Axm, Axm, homfrom(Axm, Number), Same, fn(R, ev(3)))   =  true
proof(x: Number, ev(x)(id) = x)
proof((x: Number, y: Number, ev(x)(id) = ev(y)(id)), x = y)
```

For a category with one object, a monoid, this is the lemma of Yoneda for one object. A morphism of `Hom((), -)` is a member of the monoid, and composing after it multiplies on the left. A monoid in which the order matters shows which side is which. In `keep`, `0` changes nothing, and any other value keeps itself, so `keep(1, 2)` is 1 and `keep(2, 1)` is 2:

```
keep:   fn((x, y), if(x = 0, y, x))
Keep:   one_object({0, 1, 2}, keep, 0)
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

Two parts are not proven yet: that `ev(x)` is natural for an `x` that is not known, as in `proof(x: Number, NatTrans(...))`, and that every natural `η` is some `ev(x)` for all types at once. The proof is one step, naturality with `id`: `η(R)(f)` is `η(R)(.(f, id))`, and that is `f(η(A)(id))`. For it the checker would have to take a natural transformation that it knows nothing else about, and use naturality to rewrite it.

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

# axm: rationale

Why axm is the way it is. The reasons for single decisions, and what was decided instead, are in [SPEC-ISSUES.md](SPEC-ISSUES.md) (contradictions in the first spec and their decisions) and in the table of decisions D1 and on in [GRAMMAR.md](GRAMMAR.md). A short reason that belongs to one rule stays next to that rule in [SPEC.md](SPEC.md), [CHECKER.md](CHECKER.md) or [LIBRARY.md](LIBRARY.md).

Section numbers are those of [SPEC.md](SPEC.md), so a reference such as "section 10" still finds its place. A section that is split between files keeps its number in each, and [SPEC.md](SPEC.md) says at the old place where each part is now.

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
| `x ∈ T` | `T(x) = true` |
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
| `import("m": M(f), body)` | `let((M, value of the file), (f, M("f")), body)` |
| `open(path)` | the effect that gives `ok(value of the file)` or `err(msg)` |
| monoid | `Monoid(S, op, e)` |
| ring | `Ring(S, add, zero, mul, one)` |
| vector space | `VectorSpace(G, R, scale)`, where `Field(R)` |
| category | `Category(Obj, Hom, comp, id)` |
| functor | `Functor(C, D, F, fmap)` |
| isomorphism | `iso(A, B, f, g)` |
| natural transformation | `NatTrans(C, D, (F, fmap), (G, gmap), η)` |
| `proof of P for all of T` | `sub(T, P)` proven |
| `program` | `proof of its specification` |

---

## Origin

axm was not designed.

It was derived from one question:

> *What if `1` and `+` are both functions?*

From `1(+, 2) = 3`, by following the logic of one idea to its natural conclusion, the entire language emerged — variadic operators, composition, immutable bindings, maps, sets, types, dependent types, proofs, effects, modules, algebraic structures, and category theory — without ever deciding anything.

Everything followed.

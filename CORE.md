# axm: the core

> **Everything is a function.**

These are all the rules of the language. Each one is explained in full in the section of [SPEC.md](SPEC.md) that it names. Laws and structures are in [LIBRARY.md](LIBRARY.md), what the checker answers and how proofs work in [CHECKER.md](CHECKER.md), and why it is so in [RATIONALE.md](RATIONALE.md). In this file `a  =  b` on a line says that both sides are equal.

1. **A function is a map.** `fn(x, body)` is the map that sends every `x` to `body`, and `f(x)` is `get(f, x)`. Sets, types and effects are maps too. (sections 7, 17)

2. **A function takes one argument.** Several make a tuple, and brackets around one value change nothing.
   ```
   f(a, b)   is   f((a, b))
   f()       is   f(())
   ```
   (section 1)

3. **A seed is the first argument.** For an `x` that is not a function or a map, `x(op, a, b)` is `op(x, a, b)` and `x(op)` is `op(x)`. If `x` is a function or a map, `x(y)` is an ordinary call: a call always wins.
   ```
   1(+, 2, 3)    = 6
   3(neg)(abs)   = 3
   ```
   (section 1)

4. **Infix is a call.** `a op b` is `op(a, b)`, and `a op b op c` is `op(a, b, c)`. With more than two values it is allowed only where that follows from `op` of two values. There is no precedence: two different operators need brackets.
   ```
   1 + 2 + 3      =  6
   1 + (2 * 3)    =  7
   1 + 2 * 3      -- ERROR: `*` after `+` needs brackets
   ```
   (section 3)

5. **`a: b` is the pair `(a, b)`.** It is no type annotation: `x: Number` is the pair `(x, Number)`, and that `x` is a Number is written `Number(x)`. (section 7)

6. **Evaluation is eager.** Arguments are computed before a call. The values of a map are computed when they are looked up, `and` and `or` stop early, and `defer(x)` waits until it is needed. (section 2)

7. **A few words are reserved.** `fn let claim proof assumption map set defer if get import export open true false _` cannot be bound. `if` and `get` do not compute all their arguments first. (`GRAMMAR.md`, D12)

8. **`let` names values, and they see each other.** All names of one `let` are bound at once, so functions can call themselves and each other. Each value is computed once, before the body. `fn` gives no name.
   ```
   let(x: 2, y: x(+, 1), x(*, y))  =  6
   ```
   (sections 5, 7)

9. **A type is a total predicate.** `x ∈ T` means `T(x) = true`, and outside its domain a type answers `false`, never an error. A set is a map in which every value is `true`, so a set is a type, and a subtype is a subset. (section 8)

10. **`=` compares.** `=(x, y, z)` asks whether all are the same. The answer is a Boolean, or an error where it cannot be decided, as for two different functions. `=` binds nothing. (section 5)

11. **Numbers are exact.** A Number is a fraction, never rounded, and division is Euclidean: the remainder is never negative.
    ```
    0.1(+, 0.2)      =  0.3
    divmod(-7, 2)    =  (-4, 1)
    ```
    (sections 6, 8)

12. **`claim(c1, c2, body)` is `body` if every claim is true.** A claim that is false rejects the program. What is claimed about a function holds in the body. (section 7)

13. **An effect is a description.** `ok`, `err` and deferred values are combined by the monoid `effect`, and only the runtime carries them out. (section 13)

14. **A file is one expression.** A library ends in `export(...)`, whose value is a Theory, and `import` gives files names. (section 14)

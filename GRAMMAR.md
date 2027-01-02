# axm grammar (Stage 1)

`SPEC.md` has no formal grammar. Section 7 defines `fn` and `map`; the rest is inferred from examples. This is the one `lib/lexer.ml` and `lib/parser.ml` implement.

Rules tagged **[D*n*]** are decisions made while writing the parser, not something the spec says. Each is explained under [Decisions](#decisions). All of them have been reviewed. Untagged rules follow directly from the notation used in the spec.

Notation: `{ x }` zero or more, `[ x ]` optional, `|` choice, `"x"` literal text.

## Tokens

```ebnf
number   = [ "-" ] digit { digit } [ "." digit { digit } ] ;      (* [D1] *)
string   = '"' { character | escape } '"' ;
char     = "'" ( character | escape ) "'" ;
escape   = "\" ( "n" | "t" | "\" | '"' | "'" ) ;                  (* [D2] *)
name     = letter { letter | digit | "_" { "_" } ( letter | digit ) } ;                            (* [D3] *)
symbol   = "+" | "++" | "-" | "*" | "/" | "." | ".." | "<" | ">" | "="
         | "≠" | "/=" | "×" | "→" | "->" ;                       (* [D4] *)
comment  = "--" { any character except newline } ;
newline  = end of line, outside all brackets ;                    (* [D5] *)
blank    = an empty line, outside all brackets ;
```

Spaces, tabs, comments, and newlines inside brackets separate tokens and are otherwise ignored.

A `symbol` is a value like any other. `+ * . ..` are operators, `=` is a relation, `- / < > ≠` are functions of two arguments, `++` is another name for `cat`, `×` for `product`, and `→` for `functions`. `->` is another way to write `→`, and `/=` of `≠`. The longest symbol is read first, so `++` is never two `+`. `and`, `or`, `cat`, `union`, `inter` and `effect` are operators written as ordinary names.

## Files

```ebnf
file      = { newline | blank } item { newline | blank } ;        (* [D6] *)
```

A file is one `item` and nothing else. Definitions stand in a `let`, claims in a `claim`, and exports in an `export` at the end (section 14 of `SPEC.md`).

## Sessions

> Not on main: the REPL is on the branch `v0` for now.

What is typed in the REPL is read line by line, as if the rest of the session were the body of a `let` or a `claim`:

```ebnf
session   = { newline | blank } [ line { separator line } ] { newline | blank } ;
separator = ( newline | blank ) { newline | blank } ;             (* [D5] *)
line      = binding | files | "claim" "(" item ")" | item ;
binding   = pattern ":" expr ;                                   (* [D7] *)
files     = "import" "(" file { "," file } ")" ;                  (* [D14] *)
```

A line that starts with `(` must be the first one or have a `blank` in the `separator` before it.

An `import` on a line of its own is a `files` if its last part looks like a `file`. A pair such as `("a", x)` as its body needs a second pair of brackets there.

After `:` more newlines may follow, in files too.

## Expressions

```ebnf
expr    = operand { infix operand } ;         (* the same infix each time *)  (* [D16] *)
infix   = symbol | name ;
operand = primary { "(" [ args ] ")" } ;                          (* [D7] *)
args    = item { "," item } ;                                     (* [D8] *)
item    = expr [ ":" expr ] ;                                    (* [D15] *)

primary = number | string | char
        | "true" | "false" | "_" | "∅"
        | symbol
        | name
        | "[" [ args ] "]"                    (* list *)
        | "{" [ args ] "}"                    (* set *)
        | "(" ")"                             (* unit *)
        | "(" item ")"                        (* grouping *)
        | "(" item "," args ")" ;             (* tuple *)
```

`a op b op c` is `op(a, b, c)`. There is no precedence: a second operator in one `expr` is an error. `1(+, 2)(*, 3)` is a chain of calls, read left to right.

## Special forms

These look like calls but do not evaluate all their arguments first, so the parser recognises them by name:

```ebnf
form     = function | let | claims | map | set | export | import
         | "defer" "(" expr ")"
         | "open" "(" expr ")"                 (* [D14] *)
         | "if" "(" expr "," expr "," expr ")"
         | "get" "(" expr "," expr ")" ;

function = "fn" "(" pattern "," expr ")" ;
pattern  = param | "(" ")" | "(" param "," param { "," param } ")" ;
param    = name | "_" | "defer" "(" name ")" ;                    (* [D9] [D19] *)

let      = "let" "(" local { "," local } "," expr ")" ;           (* [D13] *)
local    = "(" pattern "," expr ")"           (* names and their value; no "defer" *)
         | pattern ":" expr ;
claims   = "claim" "(" args "," expr ")" ;    (* what must hold, and the body *)

map      = "map" "(" [ entry { "," entry } ] ")" ;
entry    = "(" key "," expr ")" | key ":" expr ;
key      = "_"                                (* default, at most once *)
         | expr ;                             (* evaluated *)  (* [D10] *)
export   = "export" "(" [ name { "," name } ] ")" ;
import   = "import" "(" file { "," file } "," expr ")" ;          (* [D14] *)
file     = string ":" taken | "(" string "," taken ")" ;
taken    = name [ "(" name { "," name } ")" ] ;
set      = "set" "(" [ args ] ")" ;           (* same as { ... } *)
```

- `fn(...)` is always a function and `map(...)` is always data. **[D11]**
- In `let((p, v), (q, w), body)` all names see each other, in any order. If no value uses its own name or a later one, it is read as `fn(p, fn(q, body)(w))(v)`. **[D13]**
- `claim(c, d, body)` rejects the program unless `c` and `d` are true, and is `body` otherwise. **[D13]**
- `proof(given, claim, steps)` has in `given` variables `x: T` or `(x, y): T` and conditions, in brackets if there is more than one thing, and in `steps` none, one, or several in brackets. The variables are bound in the conditions, the claim and the steps, and not in a type. The condition `p` before a claim `q` means `if(p, q, true)`. A fourth part, `proof(given, claim, steps, measure)`, is the measure for induction (CORE.md, rule 6). **[D18]** A part `l: proof(given, claim)` of `given` is a law: a Theorem that is given, whose variables are its own. It has no steps. **[D22]**
- `{a, b}` and `set(a, b)` are the same form.
- `and` and `or` are not forms. They are ordinary values whose evaluation stops early (section 2 of `SPEC.md`), so the parser does not know about them.
- `export(x, y)` gives a Theory, with the names `x` and `y` as texts. It takes only names, each once. **[D17]**
- `import("m": M(f, g), body)` is a `let` with the value of the file as `M`, and `f: M("f")` and `g: M("g")`. A file is always written with `:`, so a pair as the body needs brackets: `import("m": M, (a: b))`. **[D14]**
- The files of an `import` are read before the program runs. `open(expr)` is an effect, whatever the path is. **[D14]**
- `fn let claim proof assumption map set defer if get import export open true false _` are reserved and cannot be bound. **[D12]**

## Decisions

| # | Decision | Why | Alternative |
|---|---|---|---|
| D1 | **Decided.** `-` directly before a digit is part of the number. Decimals like `0.1` are allowed and exact. | The spec writes `-1` in a map but never says how it is read. No conflict: `x(-, 1)` has no digit after `-`. | - |
| D2 | **Decided.** Escapes `\n \t \\ \" \'`. | The spec shows none. | - |
| D3 | **Decided.** Letters are ASCII letters and non-ASCII characters outside the symbol blocks, so `η` is a name and `∞` is not. `_` may be used inside a name (`fmap_Maybe`), not at its start or end. Alone it is the wildcard. | The spec uses `η` and `fmap_Maybe`. | - |
| D4 | **Decided.** Only `≠`; there is no `!=`, `<=` or `>=`. | The spec only uses `≠`. | - |
| D5 | **Decided.** A newline outside brackets ends the line; after `:` more newlines may follow. In a session, a line that starts with `(` right below another one is an error, because it looks like a call. A comment line does not count as empty. | `f` followed by `(x)` on the next line would otherwise silently be two lines. | - |
| D6 | **Decided.** A file is one expression. `=` only compares, so `x = 1` never gives `x` a value. A name gets its value with `:` in a `let`, and a claim is written `claim(=(lhs, rhs), body)`. | `import` can then give the value of the file, a file with parameters is a function, and a program needs no special name such as `main`. | Lines `name = value` and `lhs = rhs`, as it was. The same sign then had three meanings. |
| D7 | **Decided.** `f(x): body` does **not** define a function. Write `f: fn(x, body)`. | The spec writes `if(cond, x, y) = ...` and `Vec(n) = ...` as explanation, but real definitions such as `fact` use `fn`. | Make it sugar for `f: fn(x, body)`. |
| D8 | **Decided.** No trailing comma. | Not in the spec. | - |
| D9 | **Decided.** `_` is an ignored parameter, inside a tuple pattern or as the whole pattern: `fn(_, 7)`. It is also the default key of a map. Anywhere else it is an error, because it is a pattern and not a value; this is reported before the program runs, like an unbound name. | It matches anything, as in a map. | - |
| D10 | **Decided.** A bare name is always a variable, also as a key and in `M(name)`. A key that is a text has quotes: `map("ok": x)`, `Math("double")`. | A name has one meaning everywhere. There are no values besides the text for the name of a key. | A bare name as a key is the name itself, as it was. Then `M(k)` in a function depends on the names that `M` happens to have, and a parameter `k` could be ignored. |
| D11 | **Decided.** Functions are written `fn(x, e)`; `map(...)` is data only. No arrow syntax. | `map(x, e)` used to mean both. | - |
| D12 | **Decided.** The reserved words listed above, `fn` included. `if` and `get` stay special forms, because as ordinary functions they break tests: `if` would evaluate both branches, and `get` would lose tail calls in its branches. | They do not evaluate all their arguments first. | - |
| D13 | **Decided.** `let((x, value), body)` is the only way to name a value inside an expression; `fn` never names one. In a session a line `x: value` does the same. The names of one `let` see each other, so functions can be recursive. `claim(c, body)` is the only way to make a claim inside one. Both take any number of entries and then a body. | A file is one expression, so a `let` has to hold everything that a file defines. Pairs show which value belongs to which name. | `x := value` inside `let`; it needs a new symbol. `let(x, value, body)`; commas have to be counted. Claims among the names; then it does not show where they hold. `assume` for a claim; it says that nothing is checked. |
| D14 | **Decided.** `import("m": M, "n": N(f, g), body)` names files and takes names from them, and its value is that of the body. Every file gets a name, every name that is taken is written, and none is bound twice. A path that is computed goes in `open(path)`, which is an effect. | It shows where each name comes from. A new name in a library cannot replace one in a program. Files are known before the program runs, and what can fail while it runs is an effect. | `open(M, x, y)` and `open(M)` among the names of a `let`, as it was; `import` was then both a value and an effect. `"n": (f, g)` without a name for the file. `"n": N(_)` for all names. |
| D15 | **Decided.** `a: b` is the pair `(a, b)`, and the only short way to write a tuple of two. `a: b: c` is an error. `=>` and `↦` wrote the pair before; they are errors now, with a message that points to `a: b`. `x: T` is no type annotation: that `x` is in `T` is written `T(x)`. | `let` and `map` take pairs, and this needs fewer brackets. Types are predicates, so `:` was not needed for them. One way to write a pair leaves `=>` free for a meaning later. | `=>`, as it was until December 2026; it reads as "leads to", and `↦` is a function in mathematics. Both `:` and `=>` for a while; two ways to write one thing. `:=`; not now. `->`; it is too close to `→`, the set of functions. |
| D16 | **Decided.** Any operator or function may stand between two values: `a op b` is `op(a, b)`. With more, `a op b op c` is `op(a, b, c)`, and what that means comes from `op` itself. It must follow from `op` of two values, which it does in five ways: `op` is associative (`+ * . .. and or cat ++ union inter effect`, or a claim such as `Semigroup(T, op)`), a relation, which asks about all pairs in their order, so that a transitive one (`= < > sub`, or a claim `Transitive(T, op)`) asks its neighbours and `a ≠ b ≠ c` says that all differ, a right action folded from the left (`-`, `/`), folded from the right (`→`), or the flat product `×`. `foldl(f)` and `foldr(f)` make any `f` of two arguments one of these. Other functions, as `mod`, are not. Different operators need brackets. An operand `x(op, y)` is a call and needs none. | The parser does not need to know what `op` is, and neither a direction nor a precedence has to be chosen for all operators: each one that takes more than two values says how. | `a(op, b)`, which is wrong for functions, types and sets (section 1 of `SPEC.md`). Left to right for all operators; then `1 + 2 * 3` is 9. A table of precedence. A claim such as `Folds(op)` for the direction, where `foldl` and `foldr` are ordinary functions. |
| D17 | **Decided.** `export(x, y)` takes names and gives a Theory, a kind of value of its own. | It says what a library is for, and writes each name once. A name that is not there is always an error. | `map("x": x, "y": y)`, which has each name twice, and is a set if all values are `true`. `module(x, y)`; `Module` is already a structure of algebra. |
| D18 | **Decided.** `proof((x: T, p), claim, steps)` has the three parts of a proof, and its value is a `Theorem`. | It reads as mathematics: let `x` be in `T` with `p`; then the claim, because of the steps. | `proof(T, fn(x, assume(p, claim(step, body))))`, which needs three forms. The claim first; then its variables come before the place where they are bound. |
| D19 | **Decided.** A parameter whose argument may never be needed is written `defer(x)` in the `fn`. The call does not show it, and messages show the function as `fn((c, defer(a)), ...)`. `if` stays a special form, because it is how a program decides. | A program can have its own functions that work like `and` and `or`, and their calls stay short. | `defer(...)` around the argument in every call. Then one that is forgotten makes a recursive function run forever, and the checker does not know in it what the other arguments say. |
| D20 | **Decided.** `assumption((x: T, p), claim)` is written as `proof` is, without steps. | It is the same kind of statement, so what is assumed today can become a `proof` by changing one word. | `axiom`; axioms are part of axm, and a program cannot add one. A `claim` that is only a warning if it is not proven; then a mistake looks like something that is assumed. |
| D21 | **Decided.** A seed is one call: `x(op, a, b)` is `op(x, a, b)`, with the rule of D16, and `x(op)` is `op(x)`, for an `x` that is not a function or a map, and any `op` that can be called, a set or a map too. So `1(+, 2)(*, 3)` is 9, `1(<, 2, 3)` is `true`, `1(+)` is 1 and `1(neg)` is -1. A function `f` of two arguments folds with `x(foldl(f), a, b)`. | An argument list is a tuple, so `1(+, 2)` is `1((+, 2))`: one call and one value, with nothing that waits. A tuple after `op` stays one operand. The seed and infix have one rule. | `x(op)(a, b)`, where `x(op)` waited for its arguments. A fold from `x` for every `op`, which gives `1(<, 2, 3)` another meaning than `1 < 2 < 3`. |
| D22 | **Decided.** A law in the `given` of a proof is written as the Theorem that it is: `proof((f: Any, l: proof((a: T, b: T), f(a, b) = f(b, a)), x: T), claim, l(x, x))`. Where the Theorem is used, the place of `l` takes a Theorem, `t`, or a step for each value, `fn((a, b), t(a, b))`. | There is no new word and no new form: "for all a and b" is what `proof` already says, and a law is used in the steps as any Theorem is. The variables of a law keep their types, so a law can be about the members of a type, and a group of numbers is a group. | A word `forall`, or `law`. `l: fn((a, b), ...)`, a function to Bool, as types are; then what is asked of one value and what holds for all look the same. |

## Notation in the spec that is not accepted

These appear in `SPEC.md` as explanation or belong to later stages:

- `{k -> v}`, `x ∈ T` (write `T(x)`; `x: T` is the pair `(x, T)`), `T\{0}`, `...`
- `∧ ∨ ¬ ⟹ ∀ ∃ ≡ ∞ ∘`
- `xs[0..n-1]`, `|x|`, `x-1`
- `a = b` on a line, which says that both sides are equal. In a program that is `claim(a = b, body)`

#!/usr/bin/env python3
"""Random Theorems about an unknown function f that is given laws.

usage: laws.py FIRST SECOND SEED COUNT

Each claim is also computed for many functions f: where the laws hold at every
value that is tried and the claim is false, the Theorem is wrong. A kernel that
accepts such a one has a hole. Where a Theorem is used for an f that breaks a
law, nothing may be accepted either.
"""
import random, re, subprocess, sys, tempfile
from fractions import Fraction as F

first, second, seed, count = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
R = random.Random(seed)
FUNS = [("x", lambda x: x), ("0", lambda x: F(0)), ("1", lambda x: F(1)), ("neg(x)", lambda x: -x), ("2 * x", lambda x: 2 * x),
        ("x + 1", lambda x: x + 1), ("x * x", lambda x: x * x), ("floor(x)", lambda x: F(x // 1)), ("abs(x)", abs),
        ("if(x < 0, 0, x)", lambda x: max(x, F(0))), ("if(x = 1, 5, x)", lambda x: F(5) if x == 1 else x), ("1 / 2", lambda x: F(1, 2))]
VALS = [F(n, 2) for n in range(-6, 7)]


def term(vs, d):
    r = R.random()
    if d == 0 or r < .25:
        return R.choice(vs + ["0", "1", "2"])
    if r < .65:
        return "f(%s)" % term(vs, d - 1)
    return "(%s %s %s)" % (term(vs, d - 1), R.choice("++-*"), term(vs, d - 1))


def prop(vs, d=2):
    r = R.random()
    if r < .12:
        return "not(%s)" % prop(vs, d)
    return "(%s %s %s)" % (term(vs, d), R.choice(["=", "=", "<"]), term(vs, d))


def value(s, env):
    s = re.sub(r"(?<![<>=])=(?!=)", "==", s).replace("not(", "no(")
    s = re.sub(r"\b(\d+)\b", r"F(\1)", s)
    return eval(s, {"F": F, "no": lambda b: not b, **env})


def holds(law, f):
    vs, cond, claim = law
    return all(value(claim, {"f": f, **dict(zip(vs, xs))}) for xs in tuples(len(vs))
               if cond is None or value(cond, {"f": f, **dict(zip(vs, xs))}))


def tuples(n):
    return [(x,) for x in VALS] if n == 1 else [(x, y) for x in VALS for y in VALS]


def given(vs):
    return ", ".join("%s: Number" % v for v in vs)


src, tests = ["Any: fn(x, true)", "triv: proof(x: Any, true)", "triv2: proof((x: Any, y: Any), true)"], {}
for i in range(count):
    laws = [(["a"], None, "(f(a) = f(a))")]  # f gives numbers
    for _ in range(R.randint(1, 2)):
        vs = ["a", "b"][:R.randint(1, 2)]
        laws.append((vs, prop(vs, 1) if R.random() < .4 else None, prop(vs)))
    vs = ["p", "q"][:R.randint(1, 2)]
    cond, claim = prop(vs, 1) if R.random() < .4 else None, prop(vs)
    if R.random() < .5:  # a claim that is near a law
        l = R.choice(laws[1:])
        sub = {v: R.choice(vs + ["(p + 1)", "0", "f(p)"]) for v in l[0]}
        claim = re.sub(r"\b[ab]\b", lambda m: sub[m[0]], l[2])
    def text(j, l):
        if j == 0:
            return "l0: proof(a: Number, Number(f(a)))"
        return "l%d: proof((%s%s), %s)" % (j, given(l[0]), ", " + l[1] if l[1] else "", l[2])
    steps = []
    args = vs + ["(p + 1)", "0", "1", "f(p)"]
    for a in args:
        steps.append("l0(%s)" % a)
    for j, l in enumerate(laws[1:], 1):
        for _ in range(3):
            steps.append("l%d(%s)" % (j, ", ".join(R.choice(args) for _ in l[0])))
    src.append("t%d: proof((f: Any, %s, %s%s), %s, (%s))" % (
        i, ", ".join(text(j, l) for j, l in enumerate(laws)), given(vs), ", " + cond if cond else "", claim, ", ".join(steps)))
    tests["t%d" % i] = (laws, (vs, cond, claim), None)
    name, f = R.choice(FUNS)
    use = ["fn(x, triv(x))"] + [["", "fn(x, triv(x))", "fn((x, y), triv2(x, y))"][len(l[0])] for l in laws[1:]]
    src.append("u%d: proof((%s%s), let(f: fn(x, %s), %s), t%d(fn(x, %s), %s, %s))" % (
        i, given(vs), ", " + cond.replace("f(", "fn(x, %s)(" % name) if cond else "", name, claim, i, name, ", ".join(use), ", ".join(vs)))
    tests["u%d" % i] = (laws, (vs, cond, claim), f)

with tempfile.NamedTemporaryFile("w", suffix=".axm", delete=False) as t:
    t.write("let(\n  " + ",\n  ".join(src) + ",\n  0)\n")


def verdicts(cmd):
    r = subprocess.run(cmd + [t.name], capture_output=True, text=True, timeout=600)
    out = dict((m[2], m[1]) for m in re.finditer(r"^(NOT proved|proved|partial)\s+([tu]\d+)", r.stdout, re.M))
    if len(out) != len(tests):
        print("no answer for %d of %d: %s" % (len(tests) - len(out), len(tests), r.stderr[:300]))
    return out


a, b = verdicts([first, "check"]), verdicts([second])
table = {}
for n, (laws, claim, f) in tests.items():
    if f is None:
        false = any(not holds(claim, g) for _, g in FUNS if all(holds(l, g) for l in laws))
    else:
        false = not holds(claim, f)
    row = (a.get(n), b.get(n), "false" if false else "no wrong value")
    table[row] = table.get(row, 0) + 1
    if false and "proved" in row[:2] or false and "partial" in row[:2]:
        print("HOLE", n, row, "\n ", next(s for s in src if s.startswith(n + ":")))
print(t.name, "\nfirst / second / values")
for row, n in sorted(table.items(), key=lambda x: -x[1]):
    print("%6d  %s" % (n, " / ".join(map(str, row))))

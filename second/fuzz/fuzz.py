#!/usr/bin/env python3
"""Random claims for both kernels, and a third opinion on each: this file computes
the claim itself at many values. A claim that a kernel proves and that is false at
some value is a hole. Where only one kernel proves a claim, the other one is
weaker there, or has found a hole that the values did not show.

usage: fuzz.py FIRST SECOND [SEEDS] [PROOFS]
  FIRST and SECOND are the two programs (axm and second); run from the root."""
import itertools, os, random, re, resource, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q


class Err(Exception):
    pass


# ---- the functions, in axm and here ----
LIB = """
  v2: fn(n, if(and(n ≠ 0, mod(n, 2) = 0), v2(div(n, 2)) + 1, 0)),
  pow2: fn(k, if(k = 0, 1, 2 * pow2(k - 1))),
  mul: fn((a, b), if(b = 0, 0, a + mul(a, b - 1))),
  even: fn(n, if(n = 0, true, not(even(n - 1)))),
  half: fn(n, if(n < 2, 0, half(n - 2) + 1)),
  mixed: fn(n, if(n = 0, 0, if(n = 1, true, mixed(n - 2)))),
  yes: fn(n, if(n = 0, true, yes(n - 1))),
  two: fn(n, if(n = 0, (1, 2), two(n - 1))),
  down: fn(n, if(n = 0, 0, down(n - 1) - 1)),
  Any: fn(y, true),
  v2_stops: proof(n: Natural, Natural(v2(n))),
  pow2_stops: proof(k: Natural, Natural(pow2(k))),
  mul_stops: proof((a: Natural, b: Natural), Natural(mul(a, b)), (), b),
  even_stops: proof(n: Natural, Bool(even(n))),
  half_stops: proof(n: Natural, Natural(half(n))),
  mixed_stops: proof(n: Natural, Any(mixed(n))),
  yes_stops: proof(n: Natural, Any(yes(n))),
  two_stops: proof(n: Natural, Any(two(n))),
  down_stops: proof(n: Natural, Integer(down(n))),
"""


def num(x):
    if isinstance(x, bool) or not isinstance(x, Q):
        raise Err("number")
    return x


def boolean(x):
    if not isinstance(x, bool):
        raise Err("bool")
    return x


def floor(x):
    return Q(num(x).numerator // num(x).denominator)


def eq(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, tuple):
        return len(a) == len(b) and all(eq(x, y) for x, y in zip(a, b))
    return a == b


def nat(f):
    def g(*xs):
        if any(num(x).denominator != 1 or x < 0 for x in xs):
            raise Err("does not stop")
        return f(*xs)
    return g


def v2(n):  # also for negative numbers, where it stops as well
    if num(n).denominator != 1:
        return Q(0)
    k = 0
    while n != 0 and n % 2 == 0:
        n, k = n / 2, k + 1
    return Q(k)


def div(x, y):
    if num(y) == 0:
        raise Err("zero")
    return (1 if y > 0 else -1) * floor(num(x) / abs(y))


def tup(x):
    if not isinstance(x, tuple):
        raise Err("tuple")
    return x


FUN = {
    "v2": v2, "pow2": nat(lambda k: Q(2) ** int(k)), "even": nat(lambda n: n % 2 == 0),
    "half": lambda n: Q(0) if num(n) < 2 else floor(n / 2), "mixed": nat(lambda n: Q(0) if n % 2 == 0 else True),
    "yes": nat(lambda n: True), "two": nat(lambda n: (Q(1), Q(2))), "down": nat(lambda n: -n),
    "floor": floor, "abs": lambda x: abs(num(x)), "neg": lambda x: -num(x),
    "Number": lambda x: isinstance(x, Q), "Bool": lambda x: isinstance(x, bool),
    "Integer": lambda x: isinstance(x, Q) and x.denominator == 1,
    "Natural": lambda x: isinstance(x, Q) and x.denominator == 1 and x >= 0,
    "Tuple": lambda x: isinstance(x, tuple), "Any": lambda x: True,
    "size": lambda x: Q(len(tup(x))), "num_neg": lambda x: -num(x), "num_floor": floor,
    "not": lambda x: not boolean(x),
}


def mul(a, b):
    if num(b) == 0:
        return Q(0)
    if b.denominator != 1 or b < 0:
        raise Err("does not stop")
    return num(a) * b


def ev(e, env):
    if isinstance(e, Q) or isinstance(e, bool):
        return e
    if isinstance(e, str):
        return env[e]
    op, *xs = e
    if op == "if":
        return ev(xs[1] if boolean(ev(xs[0], env)) else xs[2], env)
    if op == "and":
        return ev(xs[1], env) if boolean(ev(xs[0], env)) else False
    if op == "or":
        return True if boolean(ev(xs[0], env)) else ev(xs[1], env)
    v = [ev(x, env) for x in xs]
    if op in FUN:
        return FUN[op](*v)
    if op == "tuple":
        return tuple(v)
    if op == "=":
        return eq(*v)
    if op == "≠":
        return not eq(*v)
    if op == "atom_eq":
        if any(isinstance(x, tuple) for x in v):
            raise Err("atom")
        return eq(*v)
    if op == "mul":
        return mul(*v)
    a, b = num(v[0]), num(v[1])
    if op == "+": return a + b
    if op == "-": return a - b
    if op == "*": return a * b
    if op == "<" or op == "num_less": return a < b
    if op == ">": return a > b
    if op == "max": return b if a < b else a
    if op == "min": return a if a < b else b
    if op == "/":
        if b == 0:
            raise Err("zero")
        return a / b
    if op == "div": return div(a, b)
    if op == "mod": return a - b * div(a, b)
    raise AssertionError(op)


def show(e):
    if isinstance(e, bool):
        return "true" if e else "false"
    if isinstance(e, Q):
        return str(e) if e.denominator == 1 else f"({e.numerator} / {e.denominator})"
    if isinstance(e, str):
        return e
    op, *xs = e
    s = [show(x) for x in xs]
    if op in ("+", "-", "*", "/", "<", ">", "=", "≠"):
        return f"({s[0]} {op} {s[1]})"
    if op == "tuple":
        return "(" + ", ".join(s) + ")"
    return f"{op}({', '.join(s)})"


# ---- random claims ----
class Gen:
    def __init__(self, r):
        self.r = r

    def const(self):
        return Q(self.r.choice([0, 1, 1, 2, 2, 3, 4, 5, -1, -2, 7]))

    def number(self, vs, d):
        r = self.r
        nums = [v for v, t in vs if t != "Bool"]
        if d == 0 or r.random() < 0.15:
            return r.choice(nums) if nums and r.random() < 0.75 else self.const()
        f = lambda: self.number(vs, d - 1)
        k = r.random()
        if k < 0.35:
            return (r.choice("+-"), f(), f())
        if k < 0.5:
            return ("*", self.const() if r.random() < 0.9 else Q(r.choice([1, 2, 3]), r.choice([2, 3, 4])), f())
        if k < 0.57:
            return ("*", f(), f())
        if k < 0.6:
            return ("/", f(), f())
        if k < 0.65:
            return (r.choice(["mod", "div"]), f(), Q(r.choice([2, 2, 3, 4, 5, -2, -3])))
        if k < 0.72:
            return (r.choice(["floor", "abs", "neg"]), f())
        if k < 0.77:
            return (r.choice(["max", "min"]), f(), f())
        if k < 0.9:
            return (r.choice(["v2", "pow2", "half", "down", "mixed", "yes", "two"]), f())
        if k < 0.94:
            return ("mul", f(), f())
        return ("if", self.bool(vs, d - 1), f(), f())

    def bool(self, vs, d):
        r = self.r
        bs = [v for v, t in vs if t == "Bool"]
        if bs and r.random() < 0.3:
            return r.choice(bs)
        k = r.random()
        if d > 0 and k < 0.25:
            return (r.choice(["and", "or"]), self.bool(vs, d - 1), self.bool(vs, d - 1))
        if d > 0 and k < 0.35:
            return ("not", self.bool(vs, d - 1))
        if d > 0 and k < 0.4:
            return ("even", self.number(vs, d - 1))
        if k < 0.5:
            return (r.choice(["Number", "Integer", "Natural", "Bool"]), self.number(vs, d))
        anys = [v for v, t in vs if t == "Any"]
        if anys and r.random() < 0.6:  # values of any kind, asked first or not
            v, c = r.choice(anys), r.choice([Q(0), Q(1), True, ("tuple", Q(1), Q(2)), vs[0][0]])
            test = r.choice([("atom_eq", v, c), ("atom_eq", c, v), ("num_less", v, c), ("=", v, c), (r.choice(["Number", "Bool", "Tuple"]), v), v,
                             ("=", ("size", v), Q(2)), ("=", ("num_neg", v), c)])
            k = r.random()
            if k < 0.3: return ("if", (r.choice(["Number", "Bool", "Tuple"]), v), test, r.choice([True, test]))
            if k < 0.6: return ("if", test, True, r.choice([True, ("not", test)]))
            return test
        return (r.choice(["<", ">", "=", "=", "≠"]), self.number(vs, d), self.number(vs, d))

    def same(self, e):
        """an expression that often has the same value as e, and sometimes not"""
        r = self.r
        if not isinstance(e, tuple):
            k = r.random()
            if k < 0.15: return ("-", ("+", e, Q(1)), Q(1))
            if k < 0.2: return ("+", e, Q(r.choice([0, 0, 1])))
            return e
        op, *xs = e
        xs = [self.same(x) if op not in ("mod", "div", "*") or i != (op != "*") else x for i, x in enumerate(xs)]
        k = r.random()
        if op == "+" and k < 0.5: return ("+", xs[1], xs[0])
        if op == "*" and k < 0.3: return ("*", xs[1], xs[0])
        if op == "*" and k < 0.6: return ("-", ("*", xs[0], ("+", xs[1], r.choice([Q(1), "n"]))), ("*", xs[0], r.choice([Q(1), "n"])))
        if op == "/" and k < 0.5: return ("*", xs[0], ("/", Q(1), xs[1]))
        if op == "-" and k < 0.4: return ("+", xs[0], ("neg", xs[1]))
        if op == "mod" and k < 0.4: return ("mod", ("+", xs[0], ("*", Q(r.choice([1, 2])), xs[1])), xs[1])
        if op == "div" and k < 0.4: return ("-", ("div", ("+", xs[0], xs[1]), xs[1]), Q(1))
        if op == "v2" and k < 0.5: return ("-", ("v2", ("*", Q(2), xs[0])), Q(1))
        if op == "pow2" and k < 0.5: return ("-", ("pow2", ("+", xs[0], Q(1))), ("pow2", xs[0]))
        if op in ("half", "down", "mixed", "yes", "two") and k < 0.5:
            up = (op, ("+", xs[0], Q(2)))
            return ("-", up, Q(1)) if op == "half" else ("+", up, Q(2)) if op == "down" else up
        if op in ("max", "min") and k < 0.4: return (op, xs[1], xs[0])
        if op == "floor" and k < 0.4: return ("-", ("floor", ("+", xs[0], Q(1))), Q(1))
        if op == "mul" and k < 0.4: return ("-", ("mul", xs[0], ("+", xs[1], Q(1))), xs[0])
        return (op, *xs)

    def proof(self, name):
        r = self.r
        vs = [(v, r.choice(["Natural", "Natural", "Natural", "Integer", "Number", "Bool", "Any"])) for v in "nmk"[: r.choice([1, 1, 2, 3])]]
        conds = [self.bool(vs, r.choice([0, 1])) for _ in range(r.choice([0, 0, 1, 1, 2]))]
        k = r.random()
        if k < 0.45:
            e = self.number(vs, r.choice([1, 2, 2, 3]))
            claim = ("=", e, self.same(e))
        elif k < 0.6:
            e = self.number(vs, 2)
            claim = (r.choice(["Number", "Integer", "Natural"]), e)
        elif k < 0.72:  # the sign of a product, right or wrong
            x, y, z = (self.number(vs, r.choice([0, 0, 1])) for _ in range(3))
            o, c = r.choice("<>"), Q(r.choice([0, 0, 0, 1, -1]))
            claim = r.choice([
                ("if", ("and", (o, x, Q(0)), (">", y, c)), (o, ("*", x, y), Q(0)), True),
                ("if", ("and", (">", z, c), ("<", x, y)), ("<", ("*", x, z), ("*", y, z)), True),
                ("not", ("<", ("+", ("*", x, x), y), y)),
                ("if", ("=", ("*", x, y), Q(0)), ("or", ("=", x, Q(0)), ("=", y, c)), True),
                ("if", ("≠", y, c), ("=", ("*", ("/", x, y), y), x), True),
                ("if", (o, x, Q(0)), (o, ("/", Q(1), x), c), True),
                ("not", ("=", ("*", x, x), Q(r.choice([2, 4, -1, 0])))),
            ])
        elif k < 0.8:
            claim = ("not", (r.choice("<>"), self.number(vs, 2), self.number(vs, 1)))
        else:
            claim = self.bool(vs, 2)
        steps = "()"
        if r.random() < 0.35:  # the proof uses itself, rightly or wrongly
            args = ", ".join(r.choice([v, v, f"{v} - 1", f"div({v}, 2)", f"{v} + 1", "0"]) if t not in ("Bool", "Any") else v for v, t in vs)
            cond = show(r.choice([("≠", vs[0][0], Q(0)), (">", vs[0][0], Q(0)), self.bool(vs, 1)]))
            steps = f"if({cond}, {name}({args}), true)"
        given = ", ".join([f"{v}: {t}" for v, t in vs] + [show(c) for c in conds])
        return vs, conds, claim, f"  {name}: proof(({given}), {show(claim)}, {steps}),\n"


VALUES = {
    "Natural": [Q(x) for x in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 24, 31)],
    "Integer": [Q(x) for x in (0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -7, 8, 9, -12, 15)],
    "Number": [Q(x) for x in (0, 1, -1, 2, -2, 3, 5, -6)] + [Q(1, 2), Q(-1, 2), Q(1, 3), Q(5, 3), Q(-7, 4), Q(9, 2), Q(13, 5)],
    "Bool": [True, False],
    "Any": [Q(0), Q(1), Q(2), Q(-1), Q(1, 2), True, False, (), (Q(1), Q(2)), (Q(0),) * 3],
}


def wrong_at(vs, conds, claim, r):
    """values where the given is true and the claim is not, or None"""
    spaces = [VALUES[t] for _, t in vs]
    points = list(itertools.product(*spaces))
    if len(points) > 400:
        points = r.sample(points, 400)
    for p in points:
        env = dict(zip([v for v, _ in vs], p))
        try:
            if not all(ev(c, env) is True for c in conds):
                continue
        except Err:
            continue
        try:
            if ev(claim, env) is True:
                continue
        except Err as e:  # only a total proof says that there is no error
            env["..."] = f"error: {e}"
        return env
    return None


def run(prog, path):
    try:
        out = subprocess.run([*prog, path], capture_output=True, text=True, timeout=40,
                             preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (3 << 30, 3 << 30)))
    except subprocess.TimeoutExpired:
        return None
    res = {}
    for line in out.stdout.splitlines():
        m = re.match(r"(proved|partial|NOT proved)(, from assumptions)?\s+(\w+)", line)
        if m:
            res[m[3]] = m[1]
    return res or {"error": out.stderr[:300]}


def batch(seed, count, first, second):
    r = random.Random(seed)
    g = Gen(r)
    ps = {f"p{i}": g.proof(f"p{i}") for i in range(count)}
    path = os.path.join(tempfile.gettempdir(), f"axm_fuzz_{seed}.axm")
    with open(path, "w") as f:
        f.write("let(" + LIB + "".join(p[3] for p in ps.values()) + "  0)\n")
    a, b = run([first, "check"], path), run([second], path)
    return seed, path, ps, a, b, {n: wrong_at(*p[:3], r) for n, p in ps.items()}


def main():
    first, second = sys.argv[1:3]
    seeds = range(*map(int, sys.argv[3].split("-"))) if len(sys.argv) > 3 else range(8)
    count = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    table, holes = {}, 0
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for seed, path, ps, a, b, wrong in pool.map(lambda s: batch(s, count, first, second), seeds):
            if a is None or b is None or "error" in a or "error" in b:
                print(f"seed {seed}: no answer from {'the first' if a is None or 'error' in a else 'the second'}: {a if a is None or 'error' in a else b}")
                continue
            for n, (*_, text) in ps.items():
                x, y, w = a.get(n, "?"), b.get(n, "?"), wrong[n]
                key = (x, y, "false" if w else "no wrong value")
                table[key] = table.get(key, 0) + 1
                for who, s in (("FIRST", x), ("SECOND", y)):
                    if w and (s == "proved" or s == "partial" and "..." not in w):
                        holes += 1
                        print(f"HOLE in {who} (seed {seed}): {s}, but false at {({k: str(v) for k, v in w.items()})}\n{text}", end="")
                if not w and x != y:
                    print(f"differ (seed {seed}): first {x}, second {y}\n{text}", end="")
    print("\nfirst / second / values")
    for k, c in sorted(table.items(), key=lambda t: -t[1]):
        print(f"{c:6}  {' / '.join(k)}")
    sys.exit(1 if holes else 0)


if __name__ == "__main__":
    main()

package main

// Exact fractions, and linear forms c + c1 x1 + ... + cn xn over unknowns.

import (
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// Rat is n/d in lowest terms with d > 0, or b when that is too large.
type Rat struct {
	n, d int64
	b    *big.Rat
}

func ratInt(n int64) Rat { return Rat{n, 1, nil} }

func (a Rat) big() *big.Rat {
	if a.b != nil {
		return a.b
	}
	return big.NewRat(a.n, a.d)
}

func ratBig(r *big.Rat) Rat {
	if r.Num().IsInt64() && r.Denom().IsInt64() && r.Num().Int64() != -1<<63 {
		return Rat{r.Num().Int64(), r.Denom().Int64(), nil}
	}
	return Rat{b: r}
}

const small = 1 << 30 // products of two such numbers, and sums of two such products, fit in 63 bits

func (a Rat) small() bool { return a.b == nil && a.n < small && a.n > -small && a.d < small }

func gcd(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func (a Rat) add(b Rat) Rat {
	if a.small() && b.small() {
		if a.d == 1 && b.d == 1 {
			return Rat{a.n + b.n, 1, nil}
		}
		n, d := a.n*b.d+b.n*a.d, a.d*b.d
		g := gcd(n, d)
		return Rat{n / g, d / g, nil}
	}
	return ratBig(new(big.Rat).Add(a.big(), b.big()))
}

func (a Rat) mul(b Rat) Rat {
	if a.small() && b.small() {
		n, d := a.n*b.n, a.d*b.d
		if d == 1 {
			return Rat{n, 1, nil}
		}
		g := gcd(n, d)
		return Rat{n / g, d / g, nil}
	}
	return ratBig(new(big.Rat).Mul(a.big(), b.big()))
}

func (a Rat) neg() Rat {
	if a.b == nil {
		return Rat{-a.n, a.d, nil}
	}
	return ratBig(new(big.Rat).Neg(a.b))
}
func (a Rat) inv() Rat {
	return ratBig(new(big.Rat).Inv(a.big()))
}
func (a Rat) sub(b Rat) Rat { return a.add(b.neg()) }
func (a Rat) sign() int {
	if a.b != nil {
		return a.b.Sign()
	}
	if a.n > 0 {
		return 1
	} else if a.n < 0 {
		return -1
	}
	return 0
}
func (a Rat) cmp(b Rat) int {
	if a.b == nil && b.b == nil && a.d == b.d {
		switch {
		case a.n < b.n:
			return -1
		case a.n > b.n:
			return 1
		}
		return 0
	}
	return a.sub(b).sign()
}
func (a Rat) isInt() bool {
	if a.b != nil {
		return a.b.IsInt()
	}
	return a.d == 1
}
func (a Rat) floor() Rat {
	if a.isInt() {
		return a
	}
	r := a.big()
	return ratBig(new(big.Rat).SetInt(new(big.Int).Div(r.Num(), r.Denom()))) // Div rounds down when the divisor is > 0
}
func (a Rat) ceil() Rat { return a.neg().floor().neg() }
func (a Rat) String() string {
	if a.b != nil {
		return a.b.RatString()
	}
	if a.d == 1 {
		return strconv.FormatInt(a.n, 10)
	}
	return strconv.FormatInt(a.n, 10) + "/" + strconv.FormatInt(a.d, 10)
}

// ---- forms ----

type Term struct {
	x int // an atom of the kernel
	c Rat // not 0
}

type Form struct {
	c  Rat
	ts []Term // by x, each once
}

func constForm(r Rat) Form { return Form{c: r} }
func atomForm(x int) Form  { return Form{c: ratInt(0), ts: []Term{{x, ratInt(1)}}} }

func (f Form) isConst() (Rat, bool) { return f.c, len(f.ts) == 0 }

func (f Form) scale(r Rat) Form {
	if r.sign() == 0 {
		return constForm(ratInt(0))
	}
	if r.b == nil && r.n == 1 && r.d == 1 {
		return f
	}
	g := Form{c: f.c.mul(r), ts: make([]Term, len(f.ts))}
	for i, t := range f.ts {
		g.ts[i] = Term{t.x, t.c.mul(r)}
	}
	return g
}

func (f Form) plus(g Form) Form {
	h := Form{c: f.c.add(g.c)}
	if len(f.ts)+len(g.ts) > 0 {
		h.ts = make([]Term, 0, len(f.ts)+len(g.ts))
	}
	i, j := 0, 0
	for i < len(f.ts) || j < len(g.ts) {
		switch {
		case j == len(g.ts) || i < len(f.ts) && f.ts[i].x < g.ts[j].x:
			h.ts = append(h.ts, f.ts[i])
			i++
		case i == len(f.ts) || g.ts[j].x < f.ts[i].x:
			h.ts = append(h.ts, g.ts[j])
			j++
		default:
			if c := f.ts[i].c.add(g.ts[j].c); c.sign() != 0 {
				h.ts = append(h.ts, Term{f.ts[i].x, c})
			}
			i++
			j++
		}
	}
	return h
}

func (f Form) minus(g Form) Form { return f.plus(g.scale(ratInt(-1))) }
func (f Form) shift(r Rat) Form  { return Form{f.c.add(r), f.ts} }

func (f Form) coef(x int) Rat {
	i := sort.Search(len(f.ts), func(i int) bool { return f.ts[i].x >= x })
	if i < len(f.ts) && f.ts[i].x == x {
		return f.ts[i].c
	}
	return ratInt(0)
}

// f with g in the place of x
func (f Form) put(x int, g Form) Form {
	c := f.coef(x)
	if c.sign() == 0 {
		return f
	}
	return f.minus(atomForm(x).scale(c)).plus(g.scale(c))
}

// The number r > 0 for which r f has whole coefficients without a common divisor.
func (f Form) primitive() Rat {
	n, d := int64(0), int64(1)
	for _, t := range f.ts {
		if !t.c.small() || d >= small {
			return f.primitiveBig()
		}
		n, d = gcd(n, t.c.n), d/gcd(d, t.c.d)*t.c.d
	}
	if d == n {
		return ratInt(1)
	}
	g := gcd(d, n)
	return Rat{d / g, n / g, nil}
}

func (f Form) primitiveBig() Rat {
	num, den := new(big.Int), big.NewInt(1)
	for _, t := range f.ts {
		r := t.c.big()
		num.GCD(nil, nil, num, new(big.Int).Abs(r.Num()))
		g := new(big.Int).GCD(nil, nil, den, r.Denom())
		den.Mul(den, new(big.Int).Div(r.Denom(), g))
	}
	// gcd of fractions in lowest terms is gcd(numerators) / lcm(denominators)
	return ratBig(new(big.Rat).SetFrac(den, num))
}

func (f Form) key() string {
	var b strings.Builder
	b.WriteString(f.c.String())
	for _, t := range f.ts {
		b.WriteByte(' ')
		b.WriteString(t.c.String())
		b.WriteByte('x')
		b.WriteString(strconv.Itoa(t.x))
	}
	return b.String()
}

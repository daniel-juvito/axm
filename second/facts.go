package main

// The facts of one case, and what follows from them: equations are solved and
// put in the place of an atom, an inequality is an interval for a linear form,
// and two atoms with the same definition are the same value.

import (
	"sort"
	"strconv"
)

// Atom is an unknown: a variable, floor(f), code(u), 1/f, a product of atoms, or
// a call that is not opened.
// Its definition never changes; what is known about it is in State.
type Atom struct {
	id   int
	op   byte // 'v', 'f' floor, 'c' code, 'a' call, 'i' 1/f, 'm' product
	f    Form
	u    Unk
	fn   *Clo
	arg  Value
	name string
	fs   []int // the factors of a product, sorted, none of them a product
	age  int   // how many calls that were opened later it came from
}

type Question struct {
	t byte // 'k' is x of kind k; 't' is x true; 'z' is f = 0; 'p' is f > 0
	x int
	k int
	f Form
}

type Undecided struct{ q Question }

// Interval holds lo <= f <= hi for a form f without constant, or < when strict,
// and numbers that f is not.
type Interval struct {
	f              Form
	lo, hi         *Rat
	loOpen, hiOpen bool
	not            []Rat
}

type State struct {
	k      *Kernel
	ev     *Eval
	dead   bool // the facts contradict each other
	live   []int
	kinds  map[int]int  // the kinds that it can still be
	truth  map[int]bool // of a Bool
	whole  map[int]bool
	same   map[int]int  // another atom that it is
	sub    map[int]Form // solved atoms; no solved atom is in these forms
	box    map[string]*Interval
	table  map[string]int  // definition -> atom
	stops  map[int]bool    // calls that are known to stop
	told   map[int]bool    // calls whose stop Theorem is a fact
	opened map[int]bool    // calls that were opened later
	open   map[string]bool // questions that these facts do not decide
	eqs    []Form
	dirty  bool
}

func copyMap[K comparable, V any](m map[K]V) map[K]V {
	n := make(map[K]V, len(m)+4)
	for k, v := range m {
		n[k] = v
	}
	return n
}

func (s *State) copy() *State {
	t := *s
	t.live = append([]int(nil), s.live...)
	t.kinds, t.truth, t.whole, t.same = copyMap(s.kinds), copyMap(s.truth), copyMap(s.whole), copyMap(s.same)
	t.opened, t.sub, t.box, t.table, t.stops, t.told = copyMap(s.opened), copyMap(s.sub), copyMap(s.box), copyMap(s.table), copyMap(s.stops), copyMap(s.told)
	t.open, t.eqs = map[string]bool{}, append([]Form(nil), s.eqs...)
	return &t
}

func (s *State) atom(a Atom) int {
	if len(s.live) >= maxAtoms {
		panic(GiveUp{"too many unknowns: an evaluation that may not stop"})
	}
	a.id, a.age = len(s.k.atoms), s.k.age
	s.k.atoms = append(s.k.atoms, &a)
	s.live = append(s.live, a.id)
	s.kinds[a.id] = kAll
	switch a.op {
	case 'f', 'c':
		s.kinds[a.id], s.whole[a.id] = kN, true
	case 'i':
		s.kinds[a.id] = kN
	case 'm':
		s.kinds[a.id] = kN
		whole := true
		for _, x := range a.fs {
			whole = whole && s.whole[x]
		}
		if whole {
			s.whole[a.id] = true
		}
	}
	return a.id
}

func (s *State) find(x int) int {
	for {
		y, ok := s.same[x]
		if !ok {
			return x
		}
		x = y
	}
}

func (s *State) norm(u Unk) Value {
	x := s.find(int(u))
	switch s.kinds[x] {
	case kN:
		return Num{s.reduce(atomForm(x))}
	case kC:
		key := "code " + strconv.Itoa(x)
		c, ok := s.table[key]
		if !ok {
			c = s.atom(Atom{op: 'c', u: Unk(x), name: "code"})
			s.table[key] = c
			s.atLeast(atomForm(c), false)
			s.atLeast(constForm(ratInt(0x10FFFF)).minus(atomForm(c)), false)
			s.settle()
		}
		return Chr{s.reduce(atomForm(c))}
	case kB:
		if b, ok := s.truth[x]; ok {
			return Bool(b)
		}
	}
	return Unk(x)
}

func (s *State) reduce(f Form) Form {
	for _, t := range f.ts {
		if _, ok := s.sub[t.x]; ok {
			g := constForm(f.c)
			for _, t := range f.ts {
				if h, ok := s.sub[t.x]; ok {
					g = g.plus(h.scale(t.c))
				} else {
					g = g.plus(atomForm(t.x).scale(t.c))
				}
			}
			return g
		}
	}
	return f
}

// Are all atoms of f whole numbers?
func (s *State) allWhole(f Form) bool {
	for _, t := range f.ts {
		if !s.whole[t.x] {
			return false
		}
	}
	return true
}

// ---- adding facts ----

// f >= 0, or f > 0 when open. It is a fact, so the interval of its direction gets smaller.
func (s *State) atLeast(f Form, open bool) {
	f = s.reduce(f)
	if c, ok := f.isConst(); ok {
		if c.sign() < 0 || open && c.sign() == 0 {
			s.dead = true
		}
		return
	}
	dir, r := direction(f)
	b := s.interval(dir)
	bound := f.c.mul(r).neg() // dir >= bound, or dir <= bound when r < 0
	if r.sign() > 0 {
		if b.lo == nil || bound.cmp(*b.lo) > 0 || bound.cmp(*b.lo) == 0 && open {
			b.lo, b.loOpen = &bound, open
		}
	} else if b.hi == nil || bound.cmp(*b.hi) < 0 || bound.cmp(*b.hi) == 0 && open {
		b.hi, b.hiOpen = &bound, open
	}
	s.put(b)
}

func (s *State) notZero(f Form) {
	f = s.reduce(f)
	if c, ok := f.isConst(); ok {
		if c.sign() == 0 {
			s.dead = true
		}
		return
	}
	dir, r := direction(f)
	b := s.interval(dir)
	c := f.c.mul(r).neg()
	for _, d := range b.not {
		if d.cmp(c) == 0 {
			return
		}
	}
	b.not = append(append([]Rat(nil), b.not...), c)
	s.put(b)
}

// r f without its constant is dir: whole coefficients with no common divisor, the first > 0
func direction(f Form) (Form, Rat) {
	r := f.primitive()
	if f.ts[0].c.sign() < 0 {
		r = r.neg()
	}
	return Form{ratInt(0), f.scale(r).ts}, r
}

func (s *State) interval(dir Form) *Interval {
	if b, ok := s.box[dir.key()]; ok {
		c := *b
		return &c
	}
	return &Interval{f: dir}
}

func (s *State) put(b *Interval) {
	whole := s.allWhole(b.f)
	one := ratInt(1)
	for again := true; again; {
		again = false
		if whole && b.lo != nil {
			lo := b.lo.ceil()
			if b.loOpen && lo.cmp(*b.lo) == 0 {
				lo = lo.add(one)
			}
			b.lo, b.loOpen = &lo, false
		}
		if whole && b.hi != nil {
			hi := b.hi.floor()
			if b.hiOpen && hi.cmp(*b.hi) == 0 {
				hi = hi.sub(one)
			}
			b.hi, b.hiOpen = &hi, false
		}
		for _, c := range b.not {
			if b.lo != nil && !b.loOpen && c.cmp(*b.lo) == 0 {
				b.loOpen, again = true, whole
			}
			if b.hi != nil && !b.hiOpen && c.cmp(*b.hi) == 0 {
				b.hiOpen, again = true, whole
			}
		}
	}
	if b.lo != nil && b.hi != nil {
		switch c := b.lo.cmp(*b.hi); {
		case c > 0 || c == 0 && (b.loOpen || b.hiOpen):
			s.dead = true
		case c == 0:
			s.eqs = append(s.eqs, b.f.shift(b.lo.neg()))
		}
	}
	s.box[b.f.key()] = b
	s.open = map[string]bool{}
}

func (s *State) equal(f Form) { s.eqs = append(s.eqs, f) }

// Solve f = 0 for one of its atoms.
func (s *State) solve(f Form) {
	f = s.unfold(f)
	c, ok := f.isConst()
	if ok {
		s.dead = s.dead || c.sign() != 0
		return
	}
	s.dirty = true
	s.open = map[string]bool{}
	solveFor := func(t Term) { s.replace(t.x, f.minus(atomForm(t.x).scale(t.c)).scale(t.c.inv().neg())) }
	// An atom is not solved for when it is also a factor in f. Then f is solved
	// for its largest product, so that solutions never make a product larger.
	var top *Term
	factor := map[int]bool{}
	for i, t := range f.ts {
		if a := s.k.atoms[t.x]; a.op == 'm' {
			for _, x := range a.fs {
				factor[x] = true
			}
			if top == nil || larger(a.fs, s.k.atoms[top.x].fs) {
				top = &f.ts[i]
			}
		}
	}
	for i := len(f.ts) - 1; i >= 0; i-- {
		if t := f.ts[i]; !s.whole[t.x] && !factor[t.x] && s.k.atoms[t.x].op != 'm' {
			solveFor(t)
			return
		}
	}
	if !s.allWhole(f) {
		solveFor(*top)
		return
	}
	// all whole: f is made primitive, and its constant must be whole as well
	f = f.scale(f.primitive())
	if !f.c.isInt() {
		s.dead = true
		return
	}
	if top != nil {
		for i := len(f.ts) - 1; i >= 0; i-- {
			if t := f.ts[i]; !factor[t.x] && s.k.atoms[t.x].op != 'm' && t.c.mul(t.c).cmp(ratInt(1)) == 0 {
				solveFor(t)
				return
			}
		}
		solveFor(Term{top.x, f.coef(top.x)})
		return
	}
	best := f.ts[0]
	abs := func(r Rat) Rat {
		if r.sign() < 0 {
			return r.neg()
		}
		return r
	}
	for _, t := range f.ts {
		if abs(t.c).cmp(abs(best.c)) <= 0 {
			best = t
		}
	}
	// a x + g = 0. With |a| = 1 this is x = -g / a. Otherwise g = a h + r, and
	// with the new whole number t = x + h it is a t + r = 0, which is smaller.
	a, g := best.c, f.minus(atomForm(best.x).scale(best.c)).scale(best.c.inv())
	if abs(a).cmp(ratInt(1)) == 0 {
		s.replace(best.x, g.scale(ratInt(-1)))
		return
	}
	h := constForm(g.c.floor())
	for _, t := range g.ts {
		if q := t.c.floor(); q.sign() != 0 {
			h = h.plus(atomForm(t.x).scale(q))
		}
	}
	t := s.atom(Atom{op: 'v', name: "q"})
	s.kinds[t], s.whole[t] = kN, true
	s.replace(best.x, atomForm(t).minus(h))
	s.equal(f)
}

// larger orders products by their number of factors, and then by the factors.
func larger(a, b []int) bool {
	if len(a) != len(b) {
		return len(a) > len(b)
	}
	for i := range a {
		if a[i] != b[i] {
			return a[i] > b[i]
		}
	}
	return false
}

// unfold writes f without solved atoms, also as factors. What an atom is solved
// for then never leads back to the atom.
func (s *State) unfold(f Form) Form {
	f = s.reduce(f)
	for _, t := range f.ts {
		if s.stale(t.x) {
			g := constForm(f.c)
			for _, t := range f.ts {
				h := atomForm(t.x)
				if s.stale(t.x) {
					h = s.product(s.factors(t.x), -1)
				}
				g = g.plus(h.scale(t.c))
			}
			return s.unfold(g)
		}
	}
	return f
}

// Is x a product with a solved factor?
func (s *State) stale(x int) bool {
	for _, y := range s.k.atoms[x].fs {
		if _, ok := s.sub[y]; ok {
			return true
		}
	}
	return false
}

// uses tells if x is in f, by itself or as a factor.
func (s *State) uses(f Form, x int) bool {
	for _, t := range f.ts {
		if t.x == x {
			return true
		}
		for _, y := range s.k.atoms[t.x].fs {
			if y == x {
				return true
			}
		}
	}
	return false
}

func (s *State) replace(x int, g Form) {
	if s.k.atoms[x].op != 'm' {
		// A product that is solved with x may now be the smaller side: solve it again.
		for _, m := range s.live {
			if h, ok := s.sub[m]; ok && s.k.atoms[m].op == 'm' && s.uses(h, x) {
				delete(s.sub, m)
				s.equal(atomForm(m).minus(h))
			}
		}
	}
	for y, h := range s.sub {
		if h.coef(x).sign() != 0 {
			s.sub[y] = h.put(x, g)
		}
	}
	s.sub[x] = g
}

// The atoms x and y are the same value.
func (s *State) merge(x, y int) {
	x, y = s.find(x), s.find(y)
	if x == y {
		return
	}
	if x < y {
		x, y = y, x
	}
	k := s.kinds[x] & s.kinds[y]
	if k == kN && s.kinds[x] == k && s.kinds[y] == k && len(s.reduce(atomForm(x).minus(atomForm(y))).ts) == 0 {
		if f := s.reduce(atomForm(x).minus(atomForm(y))); f.c.sign() != 0 {
			s.dead = true
		}
		s.stops[y] = s.stops[x] || s.stops[y]
		s.stops[x] = s.stops[y]
		return
	}
	s.dirty = true
	s.open = map[string]bool{}
	s.kinds[x], s.kinds[y] = k, k
	s.stops[y] = s.stops[x] || s.stops[y]
	if k == 0 {
		s.dead = true
	} else if k == kN {
		s.equal(atomForm(x).minus(atomForm(y)))
		s.stops[x] = s.stops[y]
		return
	}
	if b, ok := s.truth[x]; ok {
		if c, ok := s.truth[y]; ok && b != c {
			s.dead = true
		}
		s.truth[y] = b
	}
	s.same[x] = y
}

// floor(f) = whole + floor(rest), and rest has every coefficient in [0, 1)
func (s *State) split(f Form) (whole, rest Form) {
	f = s.reduce(f)
	whole = constForm(f.c.floor())
	for _, t := range f.ts {
		if s.whole[t.x] {
			if q := t.c.floor(); q.sign() != 0 {
				whole = whole.plus(atomForm(t.x).scale(q))
			}
		}
	}
	return whole, f.minus(whole)
}

func (s *State) floor(f Form) Form {
	w, rest := s.split(f)
	if _, ok := rest.isConst(); ok { // its constant is in [0, 1)
		return w
	}
	key := "floor " + rest.key()
	x, ok := s.table[key]
	if !ok {
		x = s.atom(Atom{op: 'f', f: rest, name: "floor"})
		s.table[key] = x
		// floor(y) <= y < floor(y) + 1
		s.atLeast(rest.minus(atomForm(x)), false)
		s.atLeast(atomForm(x).shift(ratInt(1)).minus(rest), true)
		s.settle()
	}
	return s.reduce(w.plus(atomForm(x)))
}

// ---- products and 1/f ----

// times writes the product of two forms as a sum of products of atoms.
func (s *State) times(f, g Form) Form {
	f, g = s.reduce(f), s.reduce(g)
	out := g.scale(f.c)
	out = out.plus(Form{ratInt(0), f.ts}.scale(g.c))
	for _, t := range f.ts {
		for _, u := range g.ts {
			out = out.plus(s.product(append(s.factors(t.x), s.factors(u.x)...), -1).scale(t.c.mul(u.c)))
		}
	}
	return out
}

func (s *State) factors(x int) []int {
	if a := s.k.atoms[x]; a.op == 'm' {
		return append([]int(nil), a.fs...)
	}
	return []int{x}
}

func productKey(fs []int) string {
	key := "product"
	for _, x := range fs {
		key += " " + strconv.Itoa(x)
	}
	return key
}

// without gives the factors of fs that are not in gs, if all of gs are in fs.
func without(fs, gs []int) ([]int, bool) {
	var rest []int
	j := 0
	for _, x := range fs {
		if j < len(gs) && gs[j] == x {
			j++
		} else {
			rest = append(rest, x)
		}
	}
	return rest, j == len(gs)
}

// product of atoms. Where a part of it is a product that is solved, the
// solution takes its place; self is the product that is asked about, or -1.
func (s *State) product(fs []int, self int) Form {
	sort.Ints(fs)
	for _, x := range fs {
		if _, ok := s.sub[x]; ok {
			out := constForm(ratInt(1))
			for _, x := range fs {
				out = s.times(out, atomForm(x))
			}
			return out
		}
	}
	if len(fs) == 1 {
		return atomForm(fs[0])
	}
	for _, m := range s.live {
		a := s.k.atoms[m]
		if _, solved := s.sub[m]; a.op != 'm' || !solved || m == self {
			continue
		}
		if rest, ok := without(fs, a.fs); ok {
			out := s.reduce(atomForm(m))
			for _, x := range rest {
				out = s.times(out, atomForm(x))
			}
			return out
		}
	}
	key := productKey(fs)
	x, ok := s.table[key]
	if !ok {
		x = s.atom(Atom{op: 'm', fs: fs, name: "product"})
		s.table[key] = x
	}
	return atomForm(x)
}

// 1/f, for an f that the facts say is not 0: y with f y = 1.
func (s *State) inverse(f Form) Form {
	f = s.reduce(f)
	if c, ok := f.isConst(); ok {
		if c.sign() == 0 {
			s.dead = true
			return f
		}
		return constForm(c.inv())
	}
	r := f.ts[len(f.ts)-1].c.inv() // f = g / r, so 1/f = r (1/g)
	g := f.scale(r)
	key := "1/" + g.key()
	y, ok := s.table[key]
	if !ok {
		y = s.atom(Atom{op: 'i', f: g, name: "1/x"})
		s.table[key] = y
		s.equal(s.times(g, atomForm(y)).shift(ratInt(-1)))
	}
	return atomForm(y).scale(r)
}

// Until nothing changes: solve the equations, write every fact with the
// solutions, and find the atoms that have become the same.
func (s *State) settle() {
	for !s.dead {
		if n := len(s.eqs); n > 0 {
			f := s.eqs[n-1]
			s.eqs = s.eqs[:n-1]
			s.solve(f)
			continue
		}
		if !s.dirty {
			return
		}
		s.dirty = false
		old := s.box
		s.box = make(map[string]*Interval, len(old))
		for _, b := range old {
			if b.lo != nil {
				s.atLeast(b.f.shift(b.lo.neg()), b.loOpen)
			}
			if b.hi != nil {
				s.atLeast(constForm(*b.hi).minus(b.f), b.hiOpen)
			}
			for _, c := range b.not {
				s.notZero(b.f.shift(c.neg()))
			}
		}
		s.table = make(map[string]int, len(s.live))
		for _, x := range s.live {
			if a := s.k.atoms[x]; a.op == 'm' {
				key, old := productKey(a.fs), false
				for _, y := range a.fs {
					_, solved := s.sub[y]
					old = old || solved
				}
				if _, ok := s.table[key]; !ok && !old {
					s.table[key] = x
				}
			}
		}
		var later []int
		second := map[int]bool{}
		for i, todo := 0, append([]int(nil), s.live...); i < len(todo) || len(later) > 0; i++ {
			if i == len(todo) { // those that are w + floor(rest), when every floor(rest) is in the table
				todo, later, i = later, nil, 0
			}
			x := todo[i]
			a, key := s.k.atoms[x], ""
			switch a.op {
			case 'v':
				continue
			case 'f':
				w, rest := s.split(a.f)
				if _, ok := rest.isConst(); ok {
					s.equal(atomForm(x).minus(w))
					continue
				}
				key = "floor " + rest.key()
				if y, ok := s.table[key]; ok {
					s.equal(atomForm(x).minus(w).minus(atomForm(y)))
					continue
				}
				if len(w.ts) > 0 || w.c.sign() != 0 { // x = w + floor(rest)
					if !second[x] {
						second[x] = true
						later = append(later, x)
						continue
					}
					y := s.atom(Atom{op: 'f', f: rest, name: "floor"})
					s.table[key] = y
					s.equal(atomForm(x).minus(w).minus(atomForm(y)))
					continue
				}
			case 'm':
				if s.stale(x) { // it is not that product any more, so it is always written out
					g := s.unfold(s.product(append([]int(nil), a.fs...), x))
					h, ok := s.sub[x]
					if ok && h.key() == g.key() {
						continue
					}
					if ok {
						s.equal(h.minus(g))
					}
					s.replace(x, g)
					s.dirty = true
					continue
				}
				s.equal(atomForm(x).minus(s.product(append([]int(nil), a.fs...), x)))
				continue
			case 'i':
				f := s.reduce(a.f)
				if c, ok := f.isConst(); !ok && f.ts[len(f.ts)-1].c.cmp(ratInt(1)) == 0 {
					key = "1/" + f.key()
				} else if ok && c.sign() == 0 {
					s.dead = true
					continue
				} else {
					if !ok && !second[x] {
						second[x] = true
						later = append(later, x)
						continue
					}
					s.equal(atomForm(x).minus(s.inverse(f)))
					continue
				}
			case 'c':
				key = "code " + strconv.Itoa(s.find(int(a.u)))
			case 'a':
				key = s.callKey(a.fn, a.arg)
			case 'u':
				key = s.unknownKey(a.u, a.arg)
			}
			if y, ok := s.table[key]; ok {
				s.merge(x, y)
			} else {
				s.table[key] = x
			}
		}
	}
}

func (s *State) callKey(f *Clo, arg Value) string {
	old := s.ev.st
	s.ev.st = s
	k := "call " + strconv.Itoa(f.id) + " " + s.ev.key(arg)
	s.ev.st = old
	return k
}

// A call of an unknown function.
func (s *State) unknownKey(f Unk, arg Value) string {
	old := s.ev.st
	s.ev.st = s
	k := "apply " + strconv.Itoa(s.find(int(f))) + " " + s.ev.key(arg)
	s.ev.st = old
	return k
}

// What these calls are in has been computed, so they stop.
func (s *State) stopped(calls []int) {
	for _, a := range calls {
		if a = s.find(a); !s.stops[a] {
			s.stops[a], s.dirty = true, true
		}
	}
}

// The answer to q is a fact.
func (s *State) assert(q Question, yes bool) {
	s.open = map[string]bool{}
	switch q.t {
	case 'k':
		x := s.find(q.x)
		if yes {
			s.kinds[x] &= q.k
		} else {
			s.kinds[x] &^= q.k
		}
		s.dead = s.dead || s.kinds[x] == 0
		s.dirty = true
	case 't':
		if b, ok := s.truth[s.find(q.x)]; ok && b != yes {
			s.dead = true
		}
		s.truth[s.find(q.x)] = yes
		s.dirty = true
	case 'z':
		if yes {
			s.equal(q.f)
		} else {
			s.notZero(q.f)
			// with f >= 0 or f <= 0 it is more than that
			if f := s.reduce(q.f); !s.dead && len(f.ts) > 0 {
				if neg := f.scale(ratInt(-1)); s.impossible(row{neg, true}) {
					s.atLeast(f, true)
				} else if s.impossible(row{f, true}) {
					s.atLeast(neg, true)
				}
			}
		}
	case 'p':
		if yes {
			s.atLeast(q.f, true)
		} else {
			s.atLeast(q.f.scale(ratInt(-1)), false)
		}
	}
	s.settle()
}

// ---- deciding ----

// Do the facts answer q? The second value is false when they do not.
func (s *State) decide(q Question) (yes, known bool) {
	switch q.t {
	case 'k':
		k := s.kinds[s.find(q.x)]
		return k == q.k, k == q.k || k&q.k == 0
	case 't':
		b, ok := s.truth[s.find(q.x)]
		return b, ok
	}
	f := s.reduce(q.f)
	if c, ok := f.isConst(); ok {
		return c.sign() == 0 && q.t == 'z' || c.sign() > 0 && q.t == 'p', true
	}
	dir, r := direction(f)
	if r.sign() < 0 && q.t == 'z' {
		r, f = r.neg(), f.scale(ratInt(-1))
	}
	key := string(q.t) + f.scale(ratInt(1)).key()
	if s.open[key] {
		return false, false
	}
	neg := f.scale(ratInt(-1))
	if q.t == 'p' {
		if s.impossible(row{neg, false}) {
			return true, true
		}
		if s.impossible(row{f, true}) {
			return false, true
		}
	} else {
		c := f.c.mul(r).neg()
		if s.allWhole(f) && !c.isInt() {
			return false, true
		}
		if b, ok := s.box[dir.key()]; ok {
			for _, d := range b.not {
				if d.cmp(c) == 0 {
					return false, true
				}
			}
		}
		if more, less := s.impossible(row{f, true}), s.impossible(row{neg, true}); more && less {
			return true, true
		} else if more || less {
			if s.impossible(row{f, false}, row{neg, false}) {
				return false, true
			}
		} else if s.impossible(row{f, false}, row{neg, false}) {
			return false, true
		}
		if s.ev.quiet > 0 {
			return false, false // what follows is for a case that would be split, not for opening calls
		}
		t := s.copy()
		t.assert(Question{t: 'z', f: f}, true)
		if t.dead {
			s.assert(q, false) // it follows, and is used again as a fact
			return false, true
		}
	}
	s.open[key] = true
	return false, false
}

// row is f >= 0, or f > 0 when open.
type row struct {
	f    Form
	open bool
}

// Fourier and Motzkin: an atom is eliminated by adding every lower bound of it
// to every upper bound, until a row without atoms is false. Each row that is
// made follows from two rows that are there, so a contradiction is one of the
// facts. When there are too many rows it gives up, and says false.
func (s *State) impossible(goal ...row) bool {
	// the facts that share atoms with the goal, directly or through others
	in := map[int]bool{}
	for _, r := range goal {
		for _, t := range r.f.ts {
			in[t.x] = true
		}
	}
	var boxes []*Interval
	for _, b := range s.box {
		if b.lo != nil || b.hi != nil {
			boxes = append(boxes, b)
		}
	}
	rows := map[string]row{}
	false_ := false
	add := func(r row) {
		if s.k.work++; s.k.work > maxWork {
			panic(GiveUp{"too much work"})
		}
		if c, ok := r.f.isConst(); ok {
			false_ = false_ || c.sign() < 0 || r.open && c.sign() == 0
			return
		}
		r.f = r.f.scale(r.f.primitive())
		if s.allWhole(r.f) {
			if r.open && r.f.c.isInt() {
				r.f = r.f.shift(ratInt(-1))
			}
			r.f, r.open = Form{r.f.c.floor(), r.f.ts}, false
		}
		k := Form{ratInt(0), r.f.ts}.key()
		if o, ok := rows[k]; ok {
			if c := o.f.c.cmp(r.f.c); c < 0 || c == 0 && o.open {
				return
			}
		}
		rows[k] = r
	}
	for again := true; again; {
		again = false
		for i, b := range boxes {
			if b == nil {
				continue
			}
			hit := false
			for _, t := range b.f.ts {
				hit = hit || in[t.x]
			}
			if !hit {
				continue
			}
			for _, t := range b.f.ts {
				in[t.x] = true
			}
			if b.lo != nil {
				add(row{b.f.shift(b.lo.neg()), b.loOpen})
			}
			if b.hi != nil {
				add(row{constForm(*b.hi).minus(b.f), b.hiOpen})
			}
			boxes[i], again = nil, true
		}
	}
	for _, r := range goal {
		add(r)
	}
	for !false_ && len(rows) > 0 {
		lo, hi := map[int]int{}, map[int]int{}
		for _, r := range rows {
			for _, t := range r.f.ts {
				if t.c.sign() > 0 {
					lo[t.x]++
				} else {
					hi[t.x]++
				}
				in[t.x] = true
			}
		}
		x, cost := -1, 0
		for y := range in {
			if n := lo[y]*hi[y] - lo[y] - hi[y]; lo[y]+hi[y] > 0 && (x < 0 || n < cost || n == cost && y < x) {
				x, cost = y, n
			}
		}
		if cost > 200 {
			return false
		}
		old := rows
		rows = make(map[string]row, len(old))
		var los, his []row
		for _, r := range old {
			switch r.f.coef(x).sign() {
			case 1:
				los = append(los, r)
			case -1:
				his = append(his, r)
			default:
				add(r)
			}
		}
		for _, a := range los {
			for _, b := range his {
				add(row{a.f.scale(b.f.coef(x).neg()).plus(b.f.scale(a.f.coef(x))), a.open || b.open})
			}
		}
	}
	return false_
}

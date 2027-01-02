package main

// The evaluator (CORE.md, sections 1 to 3) and the trusted operations of
// AXIOMS.md. With unknown values (ev.st is not nil) a question that the facts
// do not decide stops the evaluation with Undecided, and kernel.go goes on.

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

type Value interface{}

type (
	Num  struct{ f Form }
	Chr  struct{ f Form } // by its code
	Bool bool
	Tup  []Value
	Unk  int // an unknown value: an atom of the kernel
	Prim struct {
		name string
		f    func(ev *Eval, x Value) Value
	}
	MapV struct {
		keys, vals []Value
		dflt       Value // or nil
	}
	Clo struct {
		id     int
		fn     *Node
		env    *Env
		active int // how many calls of it are being evaluated
	}
	// Susp is defer(e), and a name of a let: computed at most once.
	Susp struct {
		id      int
		e       *Node
		env     *Env
		val     Value // or nil
		marks   []int // the calls in val that were not known to stop
		running bool
		scope   int // the case that it belongs to; 0 when it knows no unknowns
	}
	// Thm is the value of proof and assumption.
	Thm struct {
		n    *Node
		env  *Env
		kern thmState
	}
	// Inst is a Theorem that is called: its claim at these values.
	Inst struct {
		t   *Thm
		env *Env
	}
	Claim struct {
		e   *Node
		env *Env
	}
)

type Env struct {
	up   *Env
	vals []Value
}

// Fail is an error of axm; unk is the unknown value that had the wrong kind, or nil.
type Fail struct {
	msg string
	unk *int
}

// Cannot is a question that this kernel has no rule for.
type Cannot struct{ msg string }

func fail(f string, a ...any) { panic(Fail{fmt.Sprintf(f, a...), nil}) }

type Eval struct {
	st    *State // the facts of this case, or nil when there are no unknowns
	scope int
	ids   int
	depth int
	steps int
	stack []*Clo
	quiet int       // > 0 while a nested call is tried
	marks []int     // calls that are not known to stop
	want  *Question // a case that would say that a call stops
	k     *Kernel

	files   map[string]Value
	base    *scope
	baseEnv *Env
	prelude bool
	found   []any // *Thm and *Claim, in the order they were met
}

const maxDepth = 10000

func (ev *Eval) id() int { ev.ids++; return ev.ids }

func (ev *Eval) force(v Value) Value {
	for {
		switch x := v.(type) {
		case *Susp:
			v = ev.forceSusp(x)
		case Unk:
			if ev.st != nil {
				return ev.st.norm(x)
			}
			return v
		default:
			return v
		}
	}
}

func (ev *Eval) forceSusp(s *Susp) Value {
	if s.val != nil {
		ev.marks = append(ev.marks, ev.pending(s.marks)...)
		return s.val
	}
	if s.running {
		fail("the value is circular")
	}
	s.running = true
	defer func() { s.running = false }()
	ev.enter()
	marks := len(ev.marks)
	v := ev.eval(s.e, s.env)
	if t, ok := v.(*Susp); ok {
		v = ev.forceSusp(t)
	}
	ev.depth--
	// a value found under the facts of one case is not one for another case
	if m := ev.marks[marks:]; s.scope == ev.scope || s.scope == 0 && len(m) == 0 {
		s.val, s.marks = v, append([]int(nil), m...)
	}
	return v
}

// pending gives those of the calls that are still not known to stop, each once.
func (ev *Eval) pending(marks []int) []int {
	var out []int
	seen := map[int]bool{}
	for _, a := range marks {
		if a = ev.st.find(a); !ev.st.stops[a] && !seen[a] {
			out, seen[a] = append(out, a), true
		}
	}
	sort.Ints(out)
	return out
}

func (ev *Eval) enter() {
	ev.depth++
	if ev.st != nil && ev.depth > maxDepth || ev.depth > 100*maxDepth {
		fail("the calls are nested too deep: an evaluation that may not stop")
	}
}

func (ev *Eval) susp(e *Node, env *Env) Value {
	if e.op == OConst {
		return e.val
	}
	return &Susp{id: ev.id(), e: e, env: env, scope: ev.scope}
}

func (ev *Eval) eval(n *Node, env *Env) Value {
	for {
		switch n.op {
		case OConst:
			return n.val
		case OVar:
			e := env
			for i := n.up; i > 0; i-- {
				e = e.up
			}
			v := e.vals[n.idx]
			if v == nil {
				fail("%s: the value of %s is circular", n.pos, n.name)
			}
			if s, ok := v.(*Susp); ok && s.val != nil {
				return ev.forceSusp(s)
			}
			if s, ok := v.(*letSusp); ok {
				return ev.letValue(s)
			}
			return v
		case OFn:
			return &Clo{id: ev.id(), fn: n, env: env}
		case OTuple:
			t := make(Tup, len(n.kids))
			for i, k := range n.kids {
				t[i] = ev.eval(k, env)
			}
			return t
		case ODefer:
			return ev.susp(n.kids[0], env)
		case OIf:
			if ev.truth(ev.eval(n.kids[0], env)) {
				n = n.kids[1]
			} else {
				n = n.kids[2]
			}
		case OLet:
			in := &Env{up: env}
			var ss []*letSusp
			for i, p := range n.pats {
				s := &letSusp{s: &Susp{id: ev.id(), e: n.kids[i], env: in, scope: ev.scope}, n: n}
				ss = append(ss, s)
				if !p.tuple {
					in.vals = append(in.vals, s)
					continue
				}
				for j := range p.names() {
					in.vals = append(in.vals, &letSusp{s: s.s, n: n, pat: p, part: j + 1})
				}
			}
			for _, s := range ss {
				ev.letValue(s)
			}
			n, env = n.kids[len(n.kids)-1], in
		case OMap:
			m := &MapV{}
			for i := 0; i < len(n.kids); i += 2 {
				k := ev.eval(n.kids[i], env)
				for _, old := range m.keys {
					if ev.same(old, k) {
						fail("%s: a key is there twice", n.pos)
					}
				}
				m.keys, m.vals = append(m.keys, k), append(m.vals, ev.susp(n.kids[i+1], env))
			}
			if n.dflt != nil {
				m.dflt = ev.susp(n.dflt, env)
			}
			return m
		case OClaim:
			if ev.st == nil {
				for _, c := range n.kids[:len(n.kids)-1] {
					ev.found = append(ev.found, &Claim{c, env})
				}
			}
			n = n.kids[len(n.kids)-1]
		case OProof:
			t := &Thm{n: n, env: env}
			if ev.st == nil {
				ev.found = append(ev.found, t)
			} else {
				t.kern.status = Local
			}
			return t
		case OFile:
			return ev.file(filepath.Join(filepath.Dir(n.pos[:strings.LastIndex(n.pos[:strings.LastIndex(n.pos, ":")], ":")]), n.name+".axm"))
		case OExport:
			m := &MapV{}
			for i, k := range n.kids {
				m.keys = append(m.keys, ev.eval(text("", n.names[i]), nil))
				m.vals = append(m.vals, ev.eval(k, env))
			}
			var thms Value = Tup{}
			file := n.pos[:strings.Index(n.pos, ":")+1]
			for i := len(ev.found) - 1; i >= 0; i-- {
				if t, ok := ev.found[i].(*Thm); ok && strings.HasPrefix(t.n.pos, file) {
					thms = Tup{t, thms}
				}
			}
			return Tup{m, thms}
		case OCall:
			f := ev.force(ev.eval(n.kids[0], env))
			arg := n.kids[1]
			var x Value
			if c, ok := f.(*Clo); ok && arg.op == OTuple && c.fn.pat.tuple && len(c.fn.pat.ps) == len(arg.kids) {
				t := make(Tup, len(arg.kids))
				for i, k := range arg.kids {
					if c.fn.pat.ps[i].defer_ {
						t[i] = ev.susp(k, env)
					} else {
						t[i] = ev.eval(k, env)
					}
				}
				x = t
			} else if _, unk := f.(Unk); unk && arg.op == OTuple {
				// it may be a function that does not ask for all of them
				t := make(Tup, len(arg.kids))
				for i, k := range arg.kids {
					t[i] = ev.susp(k, env)
				}
				x = t
			} else {
				x = ev.eval(arg, env)
			}
			// a tail call of known values takes no room
			if c, ok := f.(*Clo); ok && ev.st == nil {
				if ev.steps++; ev.steps > 200_000_000 {
					fail("%s: too many steps: an evaluation that may not stop", n.pos)
				}
				env = &Env{c.env, ev.bind(nil, c.fn.pat, x)}
				n = c.fn.kids[0]
				continue
			}
			return ev.apply(f, x)
		default:
			fail("%s: this is not an expression", n.pos)
		}
	}
}

// A name of a let. Names see each other, so a value is computed when it is
// first needed, and otherwise in the order written.
type letSusp struct {
	s    *Susp
	n    *Node
	pat  *Pat
	part int // the number of the name in the pattern, from 1; 0 for all of it
}

func (ev *Eval) letValue(l *letSusp) Value {
	v := ev.forceSusp(l.s)
	if l.part == 0 {
		return v
	}
	return ev.bind(nil, l.pat, v)[l.part-1]
}

func (ev *Eval) bind(out []Value, p *Pat, x Value) []Value {
	if !p.tuple {
		return append(out, x)
	}
	t, ok := ev.force(x).(Tup)
	if !ok || len(t) != len(p.ps) {
		if u, unk := ev.force(x).(Unk); unk {
			ev.kind(u, kT)
			panic(Cannot{"an unknown tuple is not taken apart"})
		}
		fail("the pattern does not fit the argument")
	}
	for i, v := range t {
		if p.pats[i] != nil {
			out = ev.bind(out, p.pats[i], v)
		} else {
			out = append(out, v)
		}
	}
	return out
}

func (ev *Eval) apply(f, x Value) Value {
	switch c := ev.force(f).(type) {
	case *Clo:
		if ev.st != nil && !c.fn.lib && c.active > 0 {
			return ev.nested(c, x)
		}
		return ev.body(c, x)
	case Prim:
		return c.f(ev, x)
	case *MapV:
		return ev.lookup(c, x)
	case *Thm:
		var vars int = len(c.n.thm.vars)
		in := &Env{c.env, nil}
		if vars == 1 && !c.n.thm.givens[0].tuple() {
			in.vals = []Value{x}
		} else {
			t, ok := ev.force(x).(Tup)
			if !ok || len(t) != vars {
				fail("a Theorem needs a value for each of its variables")
			}
			in.vals = t
		}
		return &Inst{c, in}
	case Num, Chr, Bool, Tup:
		// a seed: v(op, a, b) is op(v, a, b), and v(op) is op(v)
		if t, ok := ev.force(x).(Tup); ok && len(t) > 0 {
			return ev.apply(t[0], append(Tup{c}, t[1:]...))
		}
		if u, ok := ev.force(x).(Unk); ok && ev.hasKind(u, kT) {
			panic(Cannot{"an unknown tuple is not taken apart"})
		}
		return ev.apply(x, c)
	case Unk:
		return ev.unknownCall(c, x)
	}
	return nil
}

func (g Given) tuple() bool { return g.pat != nil && g.pat.tuple }

func (ev *Eval) body(c *Clo, x Value) Value {
	env := &Env{c.env, ev.bind(nil, c.fn.pat, x)}
	ev.enter()
	c.active++
	ev.stack = append(ev.stack, c)
	v := ev.eval(c.fn.kids[0], env)
	ev.stack = ev.stack[:len(ev.stack)-1]
	c.active--
	ev.depth--
	return v
}

// ---- questions about a value; each is an atom's kind, its truth, or a sign of a form ----

// Is v a Bool, and which?
func (ev *Eval) truth(v Value) bool {
	switch b := ev.force(v).(type) {
	case Bool:
		return bool(b)
	case Unk:
		ev.kind(b, kB)
		return ev.ask(Question{t: 't', x: int(b)})
	case *Inst:
		return ev.formula(b)
	}
	fail("if needs a Bool")
	return false
}

// What a Theorem gives when it runs: if(T(x), if(p, claim, true), true)
func (ev *Eval) formula(i *Inst) bool {
	ev.enter()
	defer func() { ev.depth-- }()
	for _, g := range i.t.n.thm.givens {
		if !g.law && !ev.given(g, i) {
			return true
		}
	}
	return ev.truth(ev.eval(i.t.n.thm.claim, i.env))
}

func (ev *Eval) given(g Given, i *Inst) bool {
	if g.pat == nil {
		return ev.truth(ev.eval(g.e, i.env))
	}
	x := ev.varsOf(g, i)
	return ev.truth(ev.apply(ev.eval(g.e, i.env), x))
}

func (ev *Eval) varsOf(g Given, i *Inst) Value {
	at := 0
	for _, h := range i.t.n.thm.givens {
		if h.pat == nil {
			continue
		}
		if h.pat == g.pat {
			break
		}
		at += len(h.pat.names())
	}
	var build func(p *Pat) Value
	build = func(p *Pat) Value {
		if !p.tuple {
			at++
			return i.env.vals[at-1]
		}
		t := Tup{}
		for _, q := range p.pats {
			if q != nil {
				t = append(t, build(q))
			} else {
				at++
				t = append(t, i.env.vals[at-1])
			}
		}
		return t
	}
	return build(g.pat)
}

const (
	kN = 1 << iota
	kC
	kB
	kT
	kM
	kF
	kAll = 1<<6 - 1
)

func kindOf(v Value) int {
	switch v.(type) {
	case Num:
		return kN
	case Chr:
		return kC
	case Bool:
		return kB
	case Tup:
		return kT
	case *MapV:
		return kM
	case Unk:
		panic("the kind of an unknown value is a question")
	}
	return kF
}

func (ev *Eval) hasKind(v Value, k int) bool {
	v = ev.force(v)
	if u, ok := v.(Unk); ok {
		return ev.ask(Question{t: 'k', x: int(u), k: k})
	}
	return kindOf(v) == k
}

// The unknown value u must be of kind k, or it is an error.
func (ev *Eval) kind(u Unk, k int) {
	if !ev.hasKind(u, k) {
		x := int(u)
		panic(Fail{"an unknown value is not of the kind that is needed", &x})
	}
}

func (ev *Eval) num(v Value) Form {
	v = ev.force(v)
	if u, ok := v.(Unk); ok {
		ev.kind(u, kN)
		v = ev.force(v)
	}
	n, ok := v.(Num)
	if !ok {
		fail("this needs a number")
	}
	return n.f
}

func (ev *Eval) code(v Value) Form {
	v = ev.force(v)
	if u, ok := v.(Unk); ok {
		ev.kind(u, kC)
		v = ev.force(v)
	}
	c, ok := v.(Chr)
	if !ok {
		fail("this needs a character")
	}
	return c.f
}

func (ev *Eval) settled() {
	if ev.st.settle(); ev.st.dead {
		panic(Dead{})
	}
}

// A question about one product that the facts do not answer is asked about its
// factors: it is 0 when one of them is, and its sign is that of all together.
func (ev *Eval) asFactors(q Question) ([]int, Rat) {
	if f := ev.st.reduce(q.f); f.c.sign() == 0 && len(f.ts) == 1 {
		if a := ev.k.atoms[f.ts[0].x]; a.op == 'm' {
			if _, known := ev.st.decide(Question{t: q.t, f: f}); !known {
				return a.fs, f.ts[0].c
			}
		}
	}
	return nil, q.f.c
}

// follows makes the answer that the factors give a fact about the product, for
// the inequalities that the product is a part of.
func (ev *Eval) follows(q Question, yes bool) bool {
	ev.st.assert(q, yes)
	if ev.st.dead {
		panic(Dead{})
	}
	return yes
}

func (ev *Eval) zero(f Form) bool {
	if c, ok := f.isConst(); ok {
		return c.sign() == 0
	}
	q := Question{t: 'z', f: f}
	if ev.st != nil && !ev.st.dead {
		if fs, _ := ev.asFactors(q); fs != nil {
			for _, x := range fs {
				if ev.zero(atomForm(x)) {
					return ev.follows(q, true)
				}
			}
			return ev.follows(q, false)
		}
	}
	return ev.ask(q)
}

// f > 0
func (ev *Eval) positive(f Form) bool {
	if c, ok := f.isConst(); ok {
		return c.sign() > 0
	}
	q := Question{t: 'p', f: f}
	if ev.st != nil && !ev.st.dead {
		if fs, c := ev.asFactors(q); fs != nil {
			yes := c.sign() > 0
			for _, x := range fs {
				if ev.zero(atomForm(x)) {
					return ev.follows(q, false)
				}
				yes = yes == ev.positive(atomForm(x))
			}
			return ev.follows(q, yes)
		}
	}
	return ev.ask(q)
}

// Keys of maps are compared as data, and so are atoms.
func (ev *Eval) same(a, b Value) bool {
	a, b = ev.force(a), ev.force(b)
	_, ua := a.(Unk)
	_, ub := b.(Unk)
	var k int
	switch {
	case ua && ub:
		// one kind after the other, until both are known
		for _, k = range []int{kN, kC, kB} {
			x, y := ev.hasKind(a, k), ev.hasKind(b, k)
			if x != y {
				return false
			}
			if x {
				break
			}
			k = 0
		}
		if k == 0 {
			panic(Cannot{"two unknown values are compared"})
		}
	case ua:
		k = kindOf(b)
	default:
		k = kindOf(a)
	}
	if !ev.hasKind(a, k) || !ev.hasKind(b, k) {
		return false
	}
	switch k {
	case kN:
		return ev.zero(ev.num(a).minus(ev.num(b)))
	case kC:
		return ev.zero(ev.code(a).minus(ev.code(b)))
	case kB:
		return ev.truth(a) == ev.truth(b)
	case kT:
		x, ok := a.(Tup)
		y, ok2 := b.(Tup)
		if !ok || !ok2 {
			panic(Cannot{"an unknown tuple is compared"})
		}
		if len(x) != len(y) {
			return false
		}
		for i := range x {
			if !ev.same(x[i], y[i]) {
				return false
			}
		}
		return true
	}
	fail("a function or a map is no key")
	return false
}

func (ev *Eval) lookup(m *MapV, k Value) Value {
	for i, key := range m.keys {
		if ev.same(key, k) {
			return m.vals[i]
		}
	}
	if m.dflt != nil {
		return m.dflt
	}
	for _, v := range m.vals {
		if b, ok := ev.force(v).(Bool); !ok || !bool(b) {
			fail("this is not a key of the map")
		}
	}
	return Bool(false)
}

// ---- the trusted operations ----

var prims = map[string]Prim{}

func (ev *Eval) args(x Value, n int) Tup {
	t, ok := ev.force(x).(Tup)
	if !ok || len(t) != n {
		fail("an operation needs %d values", n)
	}
	return t
}

func index(f Form, n int) int {
	c, ok := f.isConst()
	if !ok {
		panic(Cannot{"a part of a tuple at an unknown place"})
	}
	if !c.isInt() || c.b != nil || c.n < 0 || c.n >= int64(n) {
		fail("the tuple has no part %s", c)
	}
	return int(c.n)
}

func init() {
	def := func(s string, f func(ev *Eval, x Value) Value) { prims[s] = Prim{s, f} }
	def("num_add", func(ev *Eval, x Value) Value {
		t := ev.args(x, 2)
		a, b := ev.num(t[0]), ev.num(t[1])
		return Num{a.plus(b)}
	})
	def("num_neg", func(ev *Eval, x Value) Value { return Num{ev.num(x).scale(ratInt(-1))} })
	def("num_mul", func(ev *Eval, x Value) Value {
		t := ev.args(x, 2)
		a, b := ev.num(t[0]), ev.num(t[1])
		if ev.st != nil {
			a, b = ev.st.reduce(a), ev.st.reduce(b)
		}
		if c, ok := a.isConst(); ok {
			return Num{b.scale(c)}
		}
		if c, ok := b.isConst(); ok {
			return Num{a.scale(c)}
		}
		f := ev.st.times(a, b)
		ev.settled()
		return Num{f}
	})
	def("num_inv", func(ev *Eval, x Value) Value {
		f := ev.num(x)
		if ev.zero(f) {
			fail("division by zero")
		}
		if ev.st != nil {
			f = ev.st.reduce(f)
		}
		c, ok := f.isConst()
		if !ok {
			f = ev.st.inverse(f)
			ev.settled()
			return Num{f}
		}
		return Num{constForm(c.inv())}
	})
	def("num_less", func(ev *Eval, x Value) Value {
		t := ev.args(x, 2)
		a, b := ev.num(t[0]), ev.num(t[1])
		return Bool(ev.positive(b.minus(a)))
	})
	def("num_floor", func(ev *Eval, x Value) Value {
		f := ev.num(x)
		if c, ok := f.isConst(); ok {
			return Num{constForm(c.floor())}
		}
		return Num{ev.st.floor(f)}
	})
	def("atom_eq", func(ev *Eval, x Value) Value {
		t := ev.args(x, 2)
		for _, v := range t {
			if !ev.hasKind(v, kN) && !ev.hasKind(v, kC) && !ev.hasKind(v, kB) {
				fail("atom_eq compares atoms")
			}
		}
		return Bool(ev.same(t[0], t[1]))
	})
	def("char_code", func(ev *Eval, x Value) Value { return Num{ev.code(x)} })
	def("code_char", func(ev *Eval, x Value) Value {
		f := ev.num(x)
		if c, ok := f.isConst(); ok {
			if !c.isInt() || c.b != nil || c.n < 0 || c.n > 0x10FFFF || c.n >= 0xD800 && c.n <= 0xDFFF {
				fail("%s is not the code of a character", c)
			}
			return Chr{f}
		}
		in := func(lo, hi int64) bool { // lo <= f <= hi
			return !ev.positive(constForm(ratInt(lo)).minus(f)) && !ev.positive(f.shift(ratInt(-hi)))
		}
		if !ev.zero(ev.st.floor(f).minus(f)) || !in(0, 0x10FFFF) || in(0xD800, 0xDFFF) {
			fail("this is not the code of a character")
		}
		return Chr{f}
	})
	for s, k := range map[string]int{"Number": kN, "Char": kC, "Bool": kB, "Tuple": kT, "Map": kM} {
		def(s, func(ev *Eval, x Value) Value { return Bool(ev.hasKind(x, k)) })
	}
	tuple := func(ev *Eval, x Value) Tup {
		x = ev.force(x)
		if u, ok := x.(Unk); ok {
			ev.kind(u, kT)
			panic(Cannot{"an unknown tuple is not taken apart"})
		}
		t, ok := x.(Tup)
		if !ok {
			fail("this needs a tuple")
		}
		return t
	}
	def("size", func(ev *Eval, x Value) Value { return Num{constForm(ratInt(int64(len(tuple(ev, x)))))} })
	def("at", func(ev *Eval, x Value) Value {
		a := ev.args(x, 2)
		t := tuple(ev, a[0])
		return t[index(ev.num(a[1]), len(t))]
	})
	def("entries", func(ev *Eval, x Value) Value {
		m, ok := ev.force(x).(*MapV)
		if !ok {
			fail("this needs a map")
		}
		ps := Tup{}
		for i := range m.keys {
			ps = append(ps, Tup{m.keys[i], m.vals[i]})
		}
		if m.dflt == nil {
			return Tup{ps, Tup{Bool(false), Tup{}}}
		}
		return Tup{ps, Tup{Bool(true), m.dflt}}
	})
	def("error", func(ev *Eval, x Value) Value {
		s := ""
		for t, ok := ev.force(x).(Tup); ok && len(t) == 2; t, ok = ev.force(t[1]).(Tup) {
			if c, ok := ev.code(t[0]).isConst(); ok {
				s += string(rune(c.n))
			}
		}
		fail("%s", s)
		return nil
	})
}

// ---- files ----

func (ev *Eval) file(path string) Value {
	if v, ok := ev.files[path]; ok {
		if v == nil {
			fail("the files import each other in a circle: %s", path)
		}
		return v
	}
	src, err := os.ReadFile(path)
	if err != nil {
		fail("%v", err)
	}
	ev.files[path] = nil
	v := ev.eval(parse(path, string(src), ev.base, ev.prelude), ev.baseEnv)
	ev.files[path] = v
	return v
}

func newEval(prelude string) *Eval {
	ev := &Eval{files: map[string]Value{}, prelude: true}
	ev.baseEnv, ev.base = &Env{}, &scope{}
	for s, p := range prims {
		ev.base.names, ev.baseEnv.vals = append(ev.base.names, s), append(ev.baseEnv.vals, p)
	}
	names := ev.force(ev.file(prelude)).(Tup)[0].(*MapV)
	ev.baseEnv, ev.base = &Env{up: ev.baseEnv}, &scope{up: ev.base}
	for i, k := range names.keys {
		ev.base.names = append(ev.base.names, ev.text(k))
		ev.baseEnv.vals = append(ev.baseEnv.vals, names.vals[i])
	}
	ev.prelude = false
	return ev
}

func (ev *Eval) text(v Value) string {
	s := ""
	for t := ev.force(v).(Tup); len(t) == 2; t = ev.force(t[1]).(Tup) {
		s += string(rune(ev.code(t[0]).c.n))
	}
	return s
}

// A key that is the same only for values that are the same under the facts.
func (ev *Eval) key(v Value) string {
	if s, ok := v.(*Susp); ok {
		if s.val == nil {
			return "s" + strconv.Itoa(s.id)
		}
		if m := ev.pending(s.marks); len(m) > 0 { // that value, if those calls stop
			return fmt.Sprint("s", m, ev.key(s.val))
		}
		return ev.key(s.val)
	}
	switch x := ev.force(v).(type) {
	case Num:
		return "n" + ev.st.reduce(x.f).key()
	case Chr:
		return "c" + ev.st.reduce(x.f).key()
	case Bool:
		return fmt.Sprint(bool(x))
	case Unk:
		return "u" + strconv.Itoa(int(x))
	case *Clo:
		return "f" + strconv.Itoa(x.id)
	case Prim:
		return x.name
	case Tup:
		s := "("
		for _, y := range x {
			s += ev.key(y) + ","
		}
		return s + ")"
	}
	return "?" + strconv.Itoa(ev.id()) // never the same
}

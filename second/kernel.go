package main

// The kernel (CORE.md, section 4): a proof is accepted when its claim is true in
// every case. A case is a State, and a question that its facts do not decide
// makes two cases of it.

import (
	"fmt"
	"os"
	"strings"
	"time"
)

type Status int

const (
	New Status = iota
	Busy
	Proved
	Partial
	Assumed
	FromAssumption
	Rejected
	Law   // a law in the given of the proof that is checked
	Local // made while another claim is checked, so it is no Theorem of the file
)

func (s Status) ok() bool { return s >= Proved && s <= FromAssumption }

type thmState struct {
	status Status
	why    string
}

type Kernel struct {
	ev       *Eval
	atoms    []*Atom
	self     *Thm  // the proof that is checked
	vars     *Inst // self at its variables
	partial  string
	assumed  bool
	cases    int
	work     int
	age      int // of the atoms that are made now
	progress bool
	stop     map[*Clo][]*Thm // the proved stop Theorems of each function
	trying   *Clo            // the function of self, when self is a stop Theorem
}

const (
	maxCases = 20000
	maxSplit = 400
	maxAtoms = 400
	maxAge   = 2          // how often what came from a call that was opened later is opened
	maxWork  = 20_000_000 // rows of inequalities
)

// ---- running a part of an evaluation ----

// try gives the value of f, or what stopped it.
func (ev *Eval) try(f func() Value) (v Value, stopped any) {
	depth, stack, st, scope := ev.depth, len(ev.stack), ev.st, ev.scope
	defer func() {
		if r := recover(); r != nil {
			switch r.(type) {
			case Fail, Cannot, Undecided, Dead:
			default: // GiveUp as well: nothing may go on from there
				panic(r)
			}
			for len(ev.stack) > stack {
				ev.stack[len(ev.stack)-1].active--
				ev.stack = ev.stack[:len(ev.stack)-1]
			}
			ev.depth, ev.st, ev.scope = depth, st, scope
			stopped = r
		}
	}()
	return f(), nil
}

// GiveUp ends the whole proof: it is too large for this kernel.
type GiveUp struct{ msg string }

func (k *Kernel) orGiveUp(f func() string) (why string) {
	defer func() {
		if r := recover(); r != nil {
			g, ok := r.(GiveUp)
			if !ok {
				panic(r)
			}
			for _, c := range k.ev.stack {
				c.active--
			}
			why = g.msg
		}
	}()
	return f()
}

// Dead says that the facts of this case contradict each other.
type Dead struct{}

func (ev *Eval) ask(q Question) bool {
	if ev.st == nil {
		panic(Cannot{"an unknown value outside a proof"})
	}
	if ev.st.dead {
		panic(Dead{})
	}
	yes, known := ev.st.decide(q)
	if !known {
		panic(Undecided{q})
	}
	return yes
}

// decided says whether f is true for certain.
func (ev *Eval) decided(f func() bool) bool {
	marks := ev.marks
	ev.quiet++
	v, stopped := ev.try(func() Value { return Bool(f()) })
	ev.quiet--
	waits := len(ev.marks) > len(marks) // for a call that may not stop
	ev.marks = marks
	if _, ok := stopped.(Dead); ok {
		panic(stopped)
	}
	return stopped == nil && !waits && bool(v.(Bool))
}

// learn makes it a fact that f is true. An answer that would make f false or an
// error is not possible, so the other one is a fact. To be true it was computed,
// so the calls in it stop. When both answers are
// possible, learn gives the question.
func (ev *Eval) learn(f func() bool) *Question {
	marks := ev.marks
	defer func() { ev.marks = marks }()
	g := func() Value { return Bool(f()) }
	wrong := func(v Value, stopped any) bool {
		switch s := stopped.(type) {
		case nil:
			return !bool(v.(Bool))
		case Fail:
			return !strings.Contains(s.msg, "too deep")
		case Dead:
			return true
		}
		return false
	}
	for {
		v, stopped := ev.try(g)
		u, ok := stopped.(Undecided)
		if !ok {
			if wrong(v, stopped) {
				ev.st.dead = true
				panic(Dead{})
			}
			if stopped == nil {
				ev.st.stopped(ev.marks[len(marks):])
				ev.settled()
			}
			return nil
		}
		ev.marks = marks
		st, scope := ev.st, ev.scope
		found := false
		for _, yes := range []bool{false, true} {
			ev.st, ev.scope = st.copy(), ev.id()
			ev.st.assert(u.q, yes)
			bad := ev.st.dead
			if !bad {
				bad = wrong(ev.try(g))
			}
			ev.st, ev.scope = st, scope
			if bad {
				st.assert(u.q, !yes)
				if st.dead {
					panic(Dead{})
				}
				found = true
				break
			}
		}
		if !found {
			return &u.q
		}
	}
}

// ---- calls that are not opened ----

// nested is a call of c inside a call of c. When the facts do not decide its
// way it is not opened, and its value is an unknown.
func (ev *Eval) nested(c *Clo, x Value) Value {
	marks := len(ev.marks)
	ev.quiet++
	v, stopped := ev.try(func() Value { return ev.force(ev.body(c, x)) })
	ev.quiet--
	switch stopped.(type) {
	case nil:
		if ev.want != nil && ev.quiet == 0 {
			panic(Undecided{*ev.want})
		}
		// it was an unknown before, when less was known
		if a, ok := ev.st.table[ev.st.callKey(c, x)]; ok && ev.st.stops[ev.st.find(a)] {
			ev.is(a, v)
			v = ev.force(v)
		}
		return v
	case Undecided:
	default:
		panic(stopped)
	}
	ev.marks, ev.want = ev.marks[:marks], nil
	st := ev.st
	key := st.callKey(c, x)
	a, ok := st.table[key]
	if !ok {
		a = st.atom(Atom{op: 'a', fn: c, arg: x, name: c.fn.pos})
		st.table[key] = a
	}
	a = st.find(a)
	if !st.stops[a] || !st.told[a] {
		ev.useStops(c, x, a)
	}
	if !ev.st.stops[a] {
		ev.marks = append(ev.marks, a)
	}
	return ev.force(Unk(a))
}

// unknownCall is a call of an unknown value: one value for each argument, and
// nothing else is known of it. A part of the argument that waits is computed if
// that is possible, so that the same call is found again.
func (ev *Eval) unknownCall(f Unk, x Value) Value {
	look := func(v Value) Value {
		s, ok := v.(*Susp)
		if !ok {
			return v
		}
		marks := ev.marks
		ev.quiet++
		w, stopped := ev.try(func() Value { return ev.forceSusp(s) })
		ev.quiet--
		m := append([]int(nil), ev.marks[len(marks):]...)
		ev.marks = marks
		switch stopped.(type) {
		case nil:
			return &Susp{id: s.id, val: w, marks: m}
		case Undecided, Dead:
			panic(stopped)
		}
		return v
	}
	x = look(x)
	if t, ok := x.(Tup); ok {
		args := make(Tup, len(t))
		for i, v := range t {
			args[i] = look(v)
		}
		x = args
	}
	st := ev.st
	key := st.unknownKey(f, x)
	a, ok := st.table[key]
	if !ok {
		a = st.atom(Atom{op: 'u', u: f, arg: x, name: ev.k.atoms[f].name + "(...)"})
		st.table[key] = a
	}
	if a = st.find(a); !st.stops[a] {
		ev.marks = append(ev.marks, a)
	}
	return ev.force(Unk(a))
}

// reopen looks again at the calls that were not opened: where the facts now
// decide the way of one, its value is what the function gives. Only for calls
// that stop, because an equation such as f(x) = f(x) + 1 is no fact about a
// call that does not.
func (ev *Eval) reopen() {
	st := ev.st
	for again := true; again; {
		again = false
		for _, a := range append([]int(nil), st.live...) {
			c := ev.k.atoms[a]
			if c.op != 'a' || !st.stops[st.find(a)] || st.opened[a] || c.age >= maxAge {
				continue
			}
			marks := ev.marks
			ev.quiet++
			ev.k.age = c.age + 1
			v, stopped := ev.try(func() Value { return ev.force(ev.body(c.fn, c.arg)) })
			ev.k.age = 0
			ev.quiet--
			ev.marks, ev.want = marks, nil
			if _, ok := stopped.(Dead); ok {
				panic(stopped)
			}
			if stopped != nil {
				continue
			}
			ev.is(a, v)
			again = true
		}
	}
}

// is makes it a fact that the call a, which stops, has the value v.
func (ev *Eval) is(a int, v Value) {
	st := ev.st
	if st.opened[a] {
		return
	}
	st.opened[a] = true
	switch v := v.(type) {
	case Num:
		st.assert(Question{t: 'k', x: a, k: kN}, true)
		st.assert(Question{t: 'z', f: atomForm(a).minus(v.f)}, true)
	case Bool:
		st.assert(Question{t: 'k', x: a, k: kB}, true)
		st.assert(Question{t: 't', x: a}, bool(v))
	case Unk:
		st.merge(a, int(v))
		st.settle()
	}
	if st.dead {
		panic(Dead{})
	}
}

// Rule 6: a stop Theorem R(f(x)) whose given holds at this argument says that
// the call stops, and that R is true of its value.
func (ev *Eval) useStops(c *Clo, x Value, a int) {
	st, k := ev.st, ev.k
	use := func(t *Thm) {
		v, stopped := ev.try(func() Value { return ev.apply(t, x) })
		if stopped != nil {
			return
		}
		i := v.(*Inst)
		if !ev.decided(func() bool { return ev.givens(i) }) {
			return
		}
		if t == k.self {
			// that the measure goes down may need cases of its own
			v, stopped := ev.try(func() Value { return Bool(ev.goesDown(i)) })
			if u, ok := stopped.(Undecided); ok {
				if ev.quiet == 0 {
					panic(u)
				}
				ev.want = &u.q
			}
			if stopped != nil || !bool(v.(Bool)) {
				return
			}
		}
		st.stops[a] = true
		if st.told[a] {
			return
		}
		st.told[a] = true
		r := t.n.thm.claim.kids[0]
		if q := ev.learn(func() bool { return ev.truth(ev.apply(ev.eval(r, i.env), Unk(a))) }); q != nil {
			st.told[a] = false
			if ev.quiet == 0 {
				panic(Undecided{*q})
			}
		}
	}
	if k.trying == c {
		use(k.self)
	}
	for _, t := range k.stop[c] {
		use(t)
	}
}

func (ev *Eval) givens(i *Inst) bool {
	for _, g := range i.t.n.thm.givens {
		if !ev.given(g, i) {
			return false
		}
	}
	return true
}

// Is the measure of self at i below its measure at the variables, and is the
// second a whole number >= 0, or a tuple of them? The first need not be >= 0:
// at i the proof could not use itself again, so every chain of uses still ends.
func (ev *Eval) goesDown(i *Inst) bool {
	m := func(i *Inst) Tup {
		if e := i.t.n.thm.measure; e != nil {
			v := ev.force(ev.eval(e, i.env))
			if t, ok := v.(Tup); ok {
				return t
			}
			return Tup{v}
		}
		return Tup(i.env.vals)
	}
	a, b := m(i), m(ev.k.vars)
	if len(a) != len(b) {
		return false
	}
	for j, v := range b {
		if !ev.hasKind(v, kN) || !ev.hasKind(a[j], kN) {
			return false
		}
		f := ev.num(v)
		if ev.positive(f.scale(ratInt(-1))) || !ev.zero(ev.num(prims["num_floor"].f(ev, Num{f})).minus(f)) {
			return false
		}
	}
	for j := range a {
		d := ev.num(b[j]).minus(ev.num(a[j]))
		if ev.positive(d) {
			return true
		}
		if !ev.zero(d) {
			return false
		}
	}
	return false
}

// If the claim of t is R(f(x)) with x its variables, f.
func (ev *Eval) stopOf(t *Thm) *Clo {
	c := t.n.thm.claim
	for _, g := range t.n.thm.givens {
		if g.law {
			return nil
		}
	}
	if c.op != OCall || c.kids[1].op != OCall {
		return nil
	}
	vars, arg := len(t.n.thm.vars), c.kids[1].kids[1]
	args := []*Node{arg}
	if vars != 1 {
		if arg.op != OTuple || len(arg.kids) != vars {
			return nil
		}
		args = arg.kids
	}
	for i, a := range args {
		if a.op != OVar || a.up != 0 || a.idx != i {
			return nil
		}
	}
	// f and R must not be made from the variables' values: f is looked up outside
	f := c.kids[1].kids[0]
	if f.op != OVar || f.up == 0 {
		return nil
	}
	v, stopped := ev.try(func() Value { return ev.force(ev.eval(f, &Env{up: t.env})) })
	if stopped != nil {
		return nil
	}
	clo, _ := v.(*Clo)
	return clo
}

// ---- the cases of a proof ----

// A task is a part of the proof that is done in every case, and then the next one.
type task struct {
	kind byte // 'g' given of self, 'l' learn, 'i' given of an instance, 's' step, 'p' prove, 'c' the claim
	f    func() Value
	next *task
	skip *task // for 'i', where to go when the given is false
}

func (k *Kernel) truth(f func() Value) func() bool {
	return func() bool { return k.ev.truth(f()) }
}

// run does the tasks in the case st, and gives "" or why it is not proved.
func (k *Kernel) run(st *State, t *task, splits int) string {
	ev := k.ev
	if k.cases++; k.cases > maxCases || splits > maxSplit {
		return "too many cases"
	}
	for t != nil {
		ev.st, ev.scope, ev.marks, ev.want, ev.quiet, ev.depth = st, ev.id(), nil, nil, 0, 0
		var q *Question
		var v Value
		var stopped any
		if _, stopped = ev.try(func() Value { ev.reopen(); return nil }); stopped != nil {
			return ""
		}
		if t.kind == 'g' || t.kind == 'l' {
			_, stopped = ev.try(func() Value { q = ev.learn(k.truth(t.f)); return nil })
		} else {
			v, stopped = ev.try(func() Value {
				v := ev.force(t.f())
				if _, ok := v.(*Inst); ok && t.kind == 's' {
					return v
				}
				if _, ok := v.(Tup); ok && t.kind == 's' {
					return v
				}
				if th, ok := v.(*Thm); ok {
					if why := k.use(th); why != "" {
						panic(Cannot{why})
					}
					return Bool(true)
				}
				return Bool(ev.truth(v))
			})
			if u, ok := stopped.(Undecided); ok {
				q = &u.q
			}
		}
		if q != nil {
			yes := st.copy()
			yes.assert(*q, true)
			if !yes.dead {
				if why := k.run(yes, t, splits+1); why != "" {
					return why
				}
			}
			st = st.copy()
			st.assert(*q, false)
			if st.dead {
				return ""
			}
			if k.cases++; k.cases > maxCases {
				return "too many cases"
			}
			continue
		}
		for _, a := range ev.marks {
			k.partial = "a call of the function at " + k.atoms[a].name
		}
		switch s := stopped.(type) {
		case Dead:
			return ""
		case Fail:
			if t.kind == 'c' && s.unk != nil && !st.stops[st.find(*s.unk)] && (k.atoms[*s.unk].op == 'a' || k.atoms[*s.unk].op == 'u') {
				// the call may not stop, and then there is no value that is wrong
				k.partial = "a call of the function at " + k.atoms[*s.unk].name
				return ""
			}
			return s.msg
		case Cannot:
			if t.kind != 'g' && t.kind != 'l' {
				return "cannot decide: " + s.msg
			}
		}
		if t.kind == 's' {
			switch x := v.(type) {
			case Tup:
				next := t.next
				for i := len(x) - 1; i >= 0; i-- {
					e := x[i]
					next = &task{kind: 's', f: func() Value { return e }, next: next}
				}
				t = next
				continue
			case *Inst:
				why := ""
				if t, why = k.instance(st, x, t.next); why != "" {
					return why
				}
				continue
			}
		}
		if b, ok := v.(Bool); ok && !bool(b) {
			if t.kind == 'i' {
				t = t.skip
				continue
			}
			return "it is false, in the case " + st.show()
		}
		t = t.next
	}
	return ""
}

// use says why t may not be used here, or "".
func (k *Kernel) use(t *Thm) string {
	if t == k.self {
		return "a proof that uses itself needs values"
	}
	k.check(t)
	switch t.kern.status {
	case Partial:
		k.partial = "a Theorem in its steps is partial"
	case Assumed, FromAssumption:
		k.assumed = true
	case Busy:
		return "the Theorems use each other in a circle"
	case Local, Rejected:
		return "a Theorem in its steps is not proved"
	}
	return ""
}

// Rule 5: where the given of a Theorem is true, its claim is a fact.
func (k *Kernel) instance(st *State, i *Inst, next *task) (*task, string) {
	ev := k.ev
	i, why := k.laws(st, i)
	if why != "" {
		return nil, why
	}
	t := &task{kind: 'l', f: func() Value { return ev.eval(i.t.n.thm.claim, i.env) }, next: next}
	if i.t == k.self {
		t = &task{kind: 'p', next: t, f: func() Value {
			if !ev.goesDown(i) {
				panic(Cannot{"the measure does not go down"})
			}
			return Bool(true)
		}}
	} else if why := k.use(i.t); why != "" {
		return nil, why
	}
	gs := i.t.n.thm.givens
	for j := len(gs) - 1; j >= 0; j-- {
		g := gs[j]
		if g.law {
			continue
		}
		t = &task{kind: 'i', f: func() Value { return Bool(ev.given(g, i)) }, next: t, skip: next}
	}
	return t, ""
}

// with gives a Theorem its values, with each law in its given as a Theorem that
// says only what the law says.
func (t *Thm) with(vals []Value) *Inst {
	env := &Env{up: t.env, vals: append([]Value(nil), vals...)}
	at := 0
	for _, g := range t.n.thm.givens {
		if g.law {
			env.vals[at] = &Thm{n: g.e, env: env, kern: thmState{Law, ""}}
		}
		if g.pat != nil {
			at += len(g.pat.names())
		}
	}
	return &Inst{t, env}
}

// unknowns gives t at new unknown values of its variables.
func (t *Thm) unknowns(st *State) *Inst {
	var vals []Value
	for _, x := range t.n.thm.vars {
		vals = append(vals, Unk(st.atom(Atom{op: 'v', name: x})))
	}
	return t.with(vals)
}

// laws proves every law that the Theorem of i is given, from what stands in its
// place, in the case st and with nothing else, and gives i with the laws.
func (k *Kernel) laws(st *State, i *Inst) (*Inst, string) {
	ev := k.ev
	out := i.t.with(i.env.vals)
	for at, v := range out.env.vals {
		law, ok := v.(*Thm)
		if !ok || law.env != out.env { // not a law of this Theorem
			continue
		}
		from := i.env.vals[at]
		sub := st.copy()
		l := law.unknowns(sub)
		claim := &task{kind: 'c', f: func() Value { return ev.eval(law.n.thm.claim, l.env) }}
		first := &task{kind: 's', next: claim, f: func() Value {
			f := ev.force(from)
			switch f.(type) {
			case *Clo, *Thm:
			default:
				panic(Cannot{"the place of a law needs a Theorem, or a function that gives a step"})
			}
			if len(l.env.vals) == 1 && !law.n.thm.givens[0].tuple() {
				return ev.apply(f, l.env.vals[0])
			}
			return ev.apply(f, Tup(l.env.vals))
		}}
		partial := k.partial
		k.partial = ""
		why := k.run(sub, k.givenTasks(l, first), 0)
		if why == "" {
			why = k.partial // a law is true only where it stops
		}
		k.partial = partial
		if why != "" {
			return nil, "the law " + law.n.name + ": " + why
		}
	}
	return out, ""
}

// givenTasks makes the given of i facts, before next.
func (k *Kernel) givenTasks(i *Inst, next *task) *task {
	gs := i.t.n.thm.givens
	for j := len(gs) - 1; j >= 0; j-- {
		if g := gs[j]; !g.law {
			next = &task{kind: 'g', f: func() Value { return Bool(k.ev.given(g, i)) }, next: next}
		}
	}
	return next
}

// check proves t, or says why not, unless that is known.
func (k *Kernel) check(t *Thm) {
	if t.kern.status != New {
		return
	}
	th := t.n.thm
	if th.assumed {
		t.kern.status = Assumed
		return
	}
	t.kern.status = Busy
	began := time.Now()
	ev := k.ev
	old, oldEv := *k, *ev
	k.atoms, k.self, k.partial, k.assumed, k.cases, k.work = nil, t, "", false, 0, 0
	// the calls that are being evaluated belong to another proof
	for _, c := range ev.stack {
		c.active--
	}
	ev.stack = nil
	st := k.start()
	k.vars = t.unknowns(st)
	env := k.vars.env
	k.trying = ev.stopOf(t)
	claim := &task{kind: 'c', f: func() Value { return ev.eval(th.claim, env) }}
	if k.trying != nil {
		// a stop Theorem is about f(x) itself: R may not look at it
		claim = &task{kind: 'p', next: claim, f: func() Value {
			ev.force(ev.eval(th.claim.kids[1], env))
			return Bool(true)
		}}
	}
	first := &task{kind: 's', f: func() Value { return ev.eval(th.steps, env) }, next: claim}
	if th.steps.op == OTuple {
		first = claim
		for i := len(th.steps.kids) - 1; i >= 0; i-- {
			e := th.steps.kids[i]
			first = &task{kind: 's', f: func() Value { return ev.eval(e, env) }, next: first}
		}
	}
	first = k.givenTasks(k.vars, first)
	why := k.orGiveUp(func() string { return k.run(st, first, 0) })
	t.kern = thmState{Proved, ""}
	switch {
	case why != "":
		t.kern = thmState{Rejected, why}
	case k.partial != "":
		t.kern = thmState{Partial, k.partial}
	case k.assumed:
		t.kern.status = FromAssumption
	}
	if k.progress {
		fmt.Fprintln(os.Stderr, t.n.name, t.kern.status, k.cases, "cases", k.work, "rows", time.Since(began).Round(time.Millisecond), t.kern.why)
	}
	ids := ev.ids
	*k, *ev = old, oldEv
	ev.ids = ids
	for _, c := range ev.stack {
		c.active++
	}
}

func (k *Kernel) start() *State {
	return &State{k: k, ev: k.ev, kinds: map[int]int{}, truth: map[int]bool{}, whole: map[int]bool{}, same: map[int]int{},
		sub: map[int]Form{}, box: map[string]*Interval{}, table: map[string]int{}, stops: map[int]bool{},
		told: map[int]bool{}, opened: map[int]bool{}, open: map[string]bool{}}
}

// A claim has no variables, so it is evaluated.
func (k *Kernel) claim(c *Claim) thmState {
	old := *k.ev
	k.self, k.partial, k.assumed, k.ev.steps = nil, "", false, 0
	defer func() { ids := k.ev.ids; *k.ev = old; k.ev.ids = ids }()
	v, stopped := k.ev.try(func() Value {
		v := k.ev.force(k.ev.eval(c.e, c.env))
		if t, ok := v.(*Thm); ok {
			if why := k.use(t); why != "" {
				fail("%s", why)
			}
			return Bool(true)
		}
		return Bool(k.ev.truth(v))
	})
	switch {
	case stopped != nil:
		return thmState{Rejected, fmt.Sprint(stopped)}
	case !bool(v.(Bool)):
		return thmState{Rejected, "it is false"}
	case k.partial != "":
		return thmState{Partial, k.partial}
	case k.assumed:
		return thmState{FromAssumption, ""}
	}
	return thmState{Proved, ""}
}

// checkAll checks everything that was met. A stop Theorem is used only after it
// is proved, so no circle can come from them. What is not proved yet is tried
// again when there are more of them.
func (k *Kernel) checkAll() {
	var thms []*Thm
	for _, x := range k.ev.found {
		if t, ok := x.(*Thm); ok {
			thms = append(thms, t)
		}
	}
	used := map[*Thm]bool{}
	for more := true; more; {
		more = false
		for _, t := range thms {
			if t.kern.status == Partial || t.kern.status == Rejected {
				t.kern.status = New
			}
		}
		for _, t := range thms {
			f := k.ev.stopOf(t)
			if f == nil || used[t] {
				continue
			}
			k.check(t)
			if t.kern.status == Proved {
				k.stop[f] = append(k.stop[f], t)
				used[t], more = true, true
			}
		}
	}
	for _, t := range thms {
		if t.kern.status == Partial || t.kern.status == Rejected {
			t.kern.status = New
		}
	}
	for _, t := range thms {
		k.check(t)
	}
}

// ---- messages ----

func (s *State) showForm(f Form) string {
	var out []string
	if f.c.sign() != 0 || len(f.ts) == 0 {
		out = append(out, f.c.String())
	}
	for _, t := range f.ts {
		a := s.k.atoms[t.x]
		c, name := t.c.String()+" ", a.name
		if c == "1 " {
			c = ""
		}
		if a.op != 'v' || name == "q" {
			name = fmt.Sprintf("%s#%d", name, a.id)
		}
		out = append(out, c+name)
	}
	return strings.Join(out, " + ")
}

func (s *State) show() string {
	var out []string
	for _, x := range s.live {
		if s.k.atoms[x].op != 'v' {
			continue
		}
		if f, ok := s.sub[x]; ok {
			out = append(out, fmt.Sprintf("%s = %s", s.k.atoms[x].name, s.showForm(f)))
		} else if b, ok := s.truth[x]; ok {
			out = append(out, fmt.Sprintf("%s = %v", s.k.atoms[x].name, b))
		}
	}
	for _, b := range s.box {
		sign := func(open bool, c string) string {
			if open {
				return c
			}
			return c + "="
		}
		if b.lo != nil {
			out = append(out, fmt.Sprintf("%s %s %s", s.showForm(b.f), sign(b.loOpen, ">"), b.lo))
		}
		if b.hi != nil {
			out = append(out, fmt.Sprintf("%s %s %s", s.showForm(b.f), sign(b.hiOpen, "<"), b.hi))
		}
		for _, c := range b.not {
			out = append(out, fmt.Sprintf("%s ≠ %s", s.showForm(b.f), c))
		}
	}
	return strings.Join(out, ", ")
}

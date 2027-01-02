package main

// Source text to core terms (GRAMMAR.md). Not trusted: the kernel reads the terms.

import (
	"fmt"
	"math/big"
	"strings"
	"unicode"
)

type Op int

const (
	OConst  Op = iota // val
	OVar              // up, idx
	OFn               // pat, kids[0]
	OTuple            // kids
	OCall             // kids[0](kids[1])
	ODefer            // kids[0]
	OIf               // kids[0..2]
	OLet              // pats, kids: the values, then the body
	OMap              // kids: key, value, key, value, ...; dflt
	OClaim            // kids: the claims, then the body
	OProof            // thm
	OFile             // name: the value of a file
	OExport           // names, kids
	OPair             // a: b, a tuple; only the parser tells it apart
	OName             // a name that is not resolved yet
	OWild             // _
	OImport           // pats, kids, as OLet
)

type Param struct {
	name   string // "" is _
	defer_ bool
}

type Pat struct {
	tuple bool // (p, q, ...) or ()
	ps    []Param
	pats  []*Pat // the parts that are tuples themselves, or nil
}

type Given struct {
	pat *Pat // nil for a condition
	e   *Node
	law bool // e is a proof without steps, and pat is its name
}

type ThmNode struct {
	givens         []Given
	vars           []string
	claim          *Node
	steps, measure *Node // measure may be nil
	assumed        bool
}

type Node struct {
	op      Op
	pos     string
	kids    []*Node
	val     Value
	name    string
	names   []string
	up, idx int
	pat     *Pat
	pats    []*Pat
	dflt    *Node
	lib     bool // a function that is written in the prelude
	thm     *ThmNode
}

type token struct {
	kind byte // n number, s string, c char, a name, o symbol, p punctuation, e end
	text string
	pos  string
}

type parser struct {
	toks []token
	i    int
	lib  bool // the prelude
}

func bad(pos, f string, a ...any) { panic(Fail{pos + ": " + fmt.Sprintf(f, a...), nil}) }

const reserved = " fn let claim proof assumption map set defer if get import export open true false _ "

func isLetter(r rune) bool {
	return r < 128 && unicode.IsLetter(r) || r >= 128 && !strings.ContainsRune("≠×→∅∞↦∧∨¬⟹∀∃≡∘∈", r)
}
func isDigit(r rune) bool { return r >= '0' && r <= '9' }

func lex(file, src string) []token {
	rs := []rune(src)
	var out []token
	line, start := 1, 0
	i := 0
	pos := func() string { return fmt.Sprintf("%s:%d:%d", file, line, i-start+1) }
	char := func() rune {
		if i >= len(rs) {
			bad(pos(), "the text does not end")
		}
		r := rs[i]
		i++
		if r == '\\' && i < len(rs) {
			r = rs[i]
			i++
			k := strings.IndexRune("nt\\\"'", r)
			if k < 0 {
				bad(pos(), "unknown escape")
			}
			r = []rune("\n\t\\\"'")[k]
		}
		return r
	}
	for i < len(rs) {
		r, p, j := rs[i], pos(), i
		next := func(k int) rune {
			if i+k < len(rs) {
				return rs[i+k]
			}
			return 0
		}
		switch {
		case r == '\n':
			i++
			line, start = line+1, i
		case r == ' ' || r == '\t' || r == '\r':
			i++
		case r == '-' && next(1) == '-':
			for i < len(rs) && rs[i] != '\n' {
				i++
			}
		case isDigit(r) || r == '-' && isDigit(next(1)):
			i++
			for isDigit(next(0)) {
				i++
			}
			if next(0) == '.' && isDigit(next(1)) {
				i++
				for isDigit(next(0)) {
					i++
				}
			}
			out = append(out, token{'n', string(rs[j:i]), p})
		case isLetter(r):
			for isLetter(next(0)) || isDigit(next(0)) || next(0) == '_' {
				i++
			}
			out = append(out, token{'a', string(rs[j:i]), p})
		case r == '_':
			i++
			out = append(out, token{'a', "_", p})
		case r == '"':
			i++
			var s []rune
			for i < len(rs) && rs[i] != '"' {
				s = append(s, char())
			}
			i++
			out = append(out, token{'s', string(s), p})
		case r == '\'':
			i++
			c := char()
			if next(0) != '\'' {
				bad(p, "a character has one letter")
			}
			i++
			out = append(out, token{'c', string(c), p})
		case strings.ContainsRune("()[]{},:∅", r):
			i++
			out = append(out, token{'p', string(r), p})
		default:
			found := ""
			for _, s := range []string{"++", "..", "/=", "->", "+", "-", "*", "/", ".", "<", ">", "=", "≠", "×", "→"} {
				if strings.HasPrefix(string(rs[i:min(i+2, len(rs))]), s) {
					found = s
					break
				}
			}
			if found == "" {
				bad(p, "unexpected %q", r)
			}
			i += len([]rune(found))
			if found == "/=" {
				found = "≠"
			}
			out = append(out, token{'o', found, p})
		}
	}
	return append(out, token{'e', "the end", pos()})
}

func (p *parser) peek() token { return p.toks[p.i] }
func (p *parser) is(s string) bool {
	return p.peek().kind == 'p' && p.peek().text == s
}
func (p *parser) eat(s string) {
	if !p.is(s) {
		bad(p.peek().pos, "expected %s, not %s", s, p.peek().text)
	}
	p.i++
}

func mk(op Op, pos string, kids ...*Node) *Node { return &Node{op: op, pos: pos, kids: kids} }
func constant(pos string, v Value) *Node        { return &Node{op: OConst, pos: pos, val: v} }
func name(pos, s string) *Node                  { return &Node{op: OName, pos: pos, name: s} }

// op(args), where and and or of more than two stop early
func call(pos string, f *Node, args []*Node) *Node {
	if f.op == OName && (f.name == "and" || f.name == "or") && len(args) > 2 {
		return call(pos, f, []*Node{args[0], call(pos, f, args[1:])})
	}
	if len(args) == 1 {
		return mk(OCall, pos, f, args[0])
	}
	return mk(OCall, pos, f, mk(OTuple, pos, args...))
}

func (p *parser) item() *Node {
	e := p.expr()
	if p.is(":") {
		pos := p.peek().pos
		p.i++
		e = mk(OPair, pos, e, p.expr())
		if p.is(":") {
			bad(p.peek().pos, "a: b: c is not a pair")
		}
	}
	return e
}

func (p *parser) args(end string) []*Node {
	var out []*Node
	if !p.is(end) {
		out = append(out, p.item())
		for p.is(",") {
			p.i++
			out = append(out, p.item())
		}
	}
	p.eat(end)
	return out
}

func (p *parser) infix() bool {
	t := p.peek()
	return t.kind == 'o' || t.kind == 'a' && !strings.Contains(reserved, " "+t.text+" ")
}

func (p *parser) expr() *Node {
	e := p.operand()
	if !p.infix() {
		return e
	}
	op, args := p.peek(), []*Node{e}
	for p.infix() {
		if p.peek().text != op.text {
			bad(p.peek().pos, "%s after %s needs brackets", p.peek().text, op.text)
		}
		p.i++
		args = append(args, p.operand())
	}
	return call(op.pos, name(op.pos, op.text), args)
}

func (p *parser) operand() *Node {
	e := p.primary()
	for p.is("(") {
		pos := p.peek().pos
		p.i++
		e = call(pos, e, p.args(")"))
	}
	return e
}

func list(pos string, es []*Node) *Node {
	if len(es) == 0 {
		return mk(OTuple, pos)
	}
	return mk(OTuple, pos, es[0], mk(ODefer, pos, list(pos, es[1:])))
}

func text(pos, s string) *Node {
	e := mk(OTuple, pos)
	rs := []rune(s)
	for i := len(rs) - 1; i >= 0; i-- {
		e = mk(OTuple, pos, constant(pos, Chr{constForm(ratInt(int64(rs[i])))}), e)
	}
	return e
}

func set(pos string, es []*Node) *Node {
	m := mk(OMap, pos)
	for _, e := range es {
		m.kids = append(m.kids, e, constant(pos, Bool(true)))
	}
	return m
}

func (p *parser) primary() *Node {
	t := p.peek()
	p.i++
	switch t.kind {
	case 'n':
		r, _ := new(big.Rat).SetString(t.text)
		return constant(t.pos, Num{constForm(ratBig(r))})
	case 's':
		return text(t.pos, t.text)
	case 'c':
		return constant(t.pos, Chr{constForm(ratInt(int64([]rune(t.text)[0])))})
	case 'o':
		return name(t.pos, t.text)
	case 'p':
		switch t.text {
		case "(":
			es := p.args(")")
			if len(es) == 1 {
				return es[0]
			}
			return mk(OTuple, t.pos, es...)
		case "[":
			return list(t.pos, p.args("]"))
		case "{":
			return set(t.pos, p.args("}"))
		case "∅":
			return mk(OMap, t.pos)
		}
	case 'a':
		if !strings.Contains(reserved, " "+t.text+" ") {
			return name(t.pos, t.text)
		}
		switch t.text {
		case "true", "false":
			return constant(t.pos, Bool(t.text == "true"))
		case "_":
			return mk(OWild, t.pos)
		}
		p.eat("(")
		return p.form(t, p.args(")"))
	}
	bad(t.pos, "unexpected %s", t.text)
	return nil
}

func need(t token, ok bool) {
	if !ok {
		bad(t.pos, "%s is not written like this", t.text)
	}
}

func (p *parser) form(t token, a []*Node) *Node {
	n := len(a)
	switch t.text {
	case "fn":
		need(t, n == 2)
		f := mk(OFn, t.pos, a[1])
		f.pat, f.lib = pattern(a[0]), p.lib
		need(t, f.pat.tuple || !f.pat.ps[0].defer_)
		return f
	case "let":
		need(t, n >= 2)
		l := mk(OLet, t.pos)
		for _, b := range a[:n-1] {
			need(t, (b.op == OPair || b.op == OTuple) && len(b.kids) == 2)
			l.pats = append(l.pats, pattern(b.kids[0]))
			if b.kids[1].op == OProof {
				b.kids[1].name = b.kids[0].name
			}
			l.kids = append(l.kids, b.kids[1])
		}
		l.kids = append(l.kids, a[n-1])
		return l
	case "claim":
		need(t, n >= 2)
		return mk(OClaim, t.pos, a...)
	case "proof", "assumption":
		need(t, n >= 2 && n <= 4)
		th := &ThmNode{claim: a[1], assumed: t.text == "assumption", steps: mk(OTuple, t.pos)}
		if n > 2 {
			th.steps = a[2]
		}
		if n > 3 {
			th.measure = a[3]
		}
		gs := []*Node{a[0]}
		if a[0].op == OTuple {
			gs = a[0].kids
		}
		for _, g := range gs {
			if g.op == OPair {
				pt := pattern(g.kids[0])
				law := g.kids[1].op == OProof
				if law {
					l := g.kids[1].thm
					need(t, !pt.tuple && !l.assumed && l.measure == nil && l.steps.op == OTuple && len(l.steps.kids) == 0)
					g.kids[1].name = pt.ps[0].name
				}
				th.givens = append(th.givens, Given{pt, g.kids[1], law})
				th.vars = append(th.vars, pt.names()...)
			} else {
				th.givens = append(th.givens, Given{e: g})
			}
		}
		return &Node{op: OProof, pos: t.pos, thm: th}
	case "map":
		m := mk(OMap, t.pos)
		for _, e := range a {
			need(t, (e.op == OPair || e.op == OTuple) && len(e.kids) == 2)
			if e.kids[0].op == OWild {
				need(t, m.dflt == nil)
				m.dflt = e.kids[1]
			} else {
				m.kids = append(m.kids, e.kids...)
			}
		}
		return m
	case "set":
		return set(t.pos, a)
	case "defer":
		need(t, n == 1)
		return mk(ODefer, t.pos, a[0])
	case "if":
		need(t, n == 3)
		return mk(OIf, t.pos, a...)
	case "get":
		need(t, n == 2)
		return mk(OCall, t.pos, a...)
	case "open":
		need(t, n == 1)
		return mk(OMap, t.pos, text(t.pos, "open"), a[0])
	case "export":
		x := mk(OExport, t.pos, a...)
		for _, e := range a {
			need(t, e.op == OName)
			x.names = append(x.names, e.name)
		}
		return x
	case "import":
		// "m": M(f, g) is M: (the file m), f: at(M, 0)("f"), ...
		need(t, n >= 2)
		l := mk(OImport, t.pos)
		bind := func(s string, e *Node) {
			l.pats = append(l.pats, &Pat{ps: []Param{{s, false}}, pats: []*Pat{nil}})
			l.kids = append(l.kids, e)
		}
		for _, f := range a[:n-1] {
			need(t, (f.op == OPair || f.op == OTuple) && len(f.kids) == 2)
			path, taken := untext(f.kids[0]), f.kids[1]
			var names []*Node
			if taken.op == OCall {
				names = []*Node{taken.kids[1]}
				if taken.kids[1].op == OTuple {
					names = taken.kids[1].kids
				}
				taken = taken.kids[0]
			}
			need(t, taken.op == OName)
			bind(taken.name, &Node{op: OFile, pos: t.pos, name: path})
			for _, x := range names {
				need(t, x.op == OName)
				lib := call(t.pos, constant(t.pos, prims["at"]), []*Node{name(t.pos, taken.name), constant(t.pos, Num{constForm(ratInt(0))})})
				bind(x.name, mk(OCall, t.pos, lib, text(t.pos, x.name)))
			}
		}
		l.kids = append(l.kids, a[n-1])
		return l
	}
	bad(t.pos, "unexpected %s", t.text)
	return nil
}

func untext(n *Node) string {
	s := ""
	for n.op == OTuple && len(n.kids) == 2 {
		r, _ := n.kids[0].val.(Chr).f.isConst()
		s += string(rune(r.n))
		n = n.kids[1]
	}
	return s
}

func pattern(n *Node) *Pat {
	one := func(n *Node) (Param, *Pat) {
		switch {
		case n.op == OName:
			return Param{n.name, false}, nil
		case n.op == OWild:
			return Param{}, nil
		case n.op == ODefer && n.kids[0].op == OName:
			return Param{n.kids[0].name, true}, nil
		case n.op == OTuple: // ((a, b), c): a tuple inside a tuple
			return Param{}, pattern(n)
		}
		bad(n.pos, "this is not a pattern")
		return Param{}, nil
	}
	pt := &Pat{tuple: n.op == OTuple}
	kids := []*Node{n}
	if pt.tuple {
		kids = n.kids
	}
	for _, k := range kids {
		q, sub := one(k)
		pt.ps, pt.pats = append(pt.ps, q), append(pt.pats, sub)
	}
	return pt
}

// The names that a pattern binds, in order; a part that is _ has "".
func (p *Pat) names() []string {
	var out []string
	for i, q := range p.ps {
		if p.pats[i] != nil {
			out = append(out, p.pats[i].names()...)
		} else {
			out = append(out, q.name)
		}
	}
	return out
}

// ---- names to places: a frame holds the names of one fn, let or proof ----

type scope struct {
	up    *scope
	names []string
}

func (s *scope) add(pos string, names []string) *scope {
	seen := map[string]bool{}
	for _, n := range names {
		if n != "" && seen[n] {
			bad(pos, "%s is bound twice", n)
		}
		seen[n] = true
	}
	return &scope{s, names}
}

func (n *Node) resolve(s *scope) {
	switch n.op {
	case OName:
		n.op = OVar
		for ; s != nil; s = s.up {
			for i, x := range s.names {
				if x == n.name {
					n.idx = i
					return
				}
			}
			n.up++
		}
		bad(n.pos, "the name %s is not bound", n.name)
	case OWild:
		bad(n.pos, "_ is a pattern and not a value")
	case OPair:
		n.op = OTuple
	case OFn:
		s = s.add(n.pos, n.pat.names())
	case OLet, OImport:
		n.op = OLet
		var names []string
		for _, p := range n.pats {
			names = append(names, p.names()...)
		}
		s = s.add(n.pos, names)
	case OProof:
		t := n.thm
		in := s.add(n.pos, t.vars)
		at := 0
		for _, g := range t.givens {
			if g.pat != nil && !g.law { // a type knows the variables before it
				g.e.resolve(&scope{s, t.vars[:at]})
			} else {
				g.e.resolve(in)
			}
			if g.pat != nil {
				at += len(g.pat.names())
			}
		}
		t.claim.resolve(in)
		t.steps.resolve(in)
		if t.measure != nil {
			t.measure.resolve(in)
		}
	case OMap:
		if n.dflt != nil {
			n.dflt.resolve(s)
		}
	}
	for _, k := range n.kids {
		k.resolve(s)
	}
}

func parse(file, src string, s *scope, lib bool) *Node {
	p := &parser{toks: lex(file, src), lib: lib}
	e := p.item()
	if p.peek().kind != 'e' {
		bad(p.peek().pos, "a file is one expression, but here is %s", p.peek().text)
	}
	e.resolve(s)
	return e
}

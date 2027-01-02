package main

// A second kernel for axm, written from CORE.md and AXIOMS.md and not from the
// OCaml code: second [-prelude FILE] [-v] FILE, run from the root of the repository.
// It prints one line for each proof and claim: proved, partial, assumed,
// assuming (proved, from assumptions) or NOT proved.

import (
	"flag"
	"fmt"
	"os"
	"runtime/debug"
)

func main() {
	prelude := flag.String("prelude", "lib/prelude.axm", "the prelude")
	progress := flag.Bool("progress", false, "say what is checked, as it is checked")
	verbose := flag.Bool("v", false, "say why a proof is not proved")
	flag.Parse()
	debug.SetMaxStack(4 << 30)
	debug.SetGCPercent(400)
	if flag.NArg() != 1 {
		fmt.Fprintln(os.Stderr, "usage: second [-prelude FILE] [-v] FILE")
		os.Exit(2)
	}
	defer func() {
		if r := recover(); r != nil {
			if f, ok := r.(Fail); ok {
				fmt.Fprintln(os.Stderr, "error:", f.msg)
				os.Exit(1)
			}
			panic(r)
		}
	}()
	ev := newEval(*prelude)
	k := &Kernel{ev: ev, stop: map[*Clo][]*Thm{}}
	ev.k, k.progress = k, *progress
	ev.file(flag.Arg(0))
	k.checkAll()
	words := map[Status]string{Proved: "proved", Partial: "partial", Assumed: "assumed", FromAssumption: "assuming", Rejected: "NOT proved"}
	bad := false
	for _, x := range ev.found {
		name, s := "claim", thmState{}
		switch x := x.(type) {
		case *Thm:
			s = x.kern
			if name = x.n.name; name == "" {
				name = "proof"
			}
		case *Claim:
			s = k.claim(x)
		}
		bad = bad || !s.status.ok()
		fmt.Printf("%-10s  %s", words[s.status], name)
		if *verbose && s.why != "" {
			fmt.Printf(": %s", s.why)
		}
		fmt.Println()
	}
	if bad {
		os.Exit(1)
	}
}

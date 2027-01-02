#!/usr/bin/env bash
# Both kernels on every file of proofs in the repository: their answers must be
# the same. Then the files of second/test, which are for the second one.
# usage, from the root after dune build: second/compare.sh
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd second && go build -o "$tmp/second" .)
first=./_build/default/bin/main.exe
bad=0
compare() { # one file, in a directory of its own
  local f=$1 tmp; tmp=$(mktemp -d -p "$2")
  "$first" check "$f" 2>/dev/null | sed -nE '
    s/^proved +([^ ,]+), from .*/assuming \1/p; t
    s/^(proved|partial|assumed|NOT proved) +([^ ,]+).*/\1 \2/p' | sort > "$tmp/a" || true
  { "$2/second" "$f" || true; } | sed -E 's/^(NOT proved|[a-z]+) +/\1 /' | sort > "$tmp/b"
  if diff "$tmp/a" "$tmp/b" > "$tmp/diff"; then
    echo "same    $f ($(wc -l < "$tmp/a"))"
  else
    { echo "DIFFER  $f"; cat "$tmp/diff"; } > "$tmp/all"; cat "$tmp/all"; return 1
  fi
}
export first; export -f compare
ls lib/*.axm examples/*.axm test/kernel/*.axm | grep -vx lib/prelude.axm |
  xargs -P 4 -I{} bash -c 'set -uo pipefail; compare {} '"$tmp" || bad=1
if "$tmp/second" second/test/proved.axm | grep -v '^proved '; then echo "second/test/proved.axm: not all are proved"; bad=1; fi
if "$tmp/second" second/test/refuted.axm | grep -vE '^(NOT proved |proved +true_)'; then echo "second/test/refuted.axm: some are accepted"; bad=1; fi
exit $bad

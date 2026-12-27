#!/bin/sh
# Runs every program in examples/ with the real binary. Run `dune build` first.
# A program must exit with 0, except the ones listed in `expected_error`.
cd "$(dirname "$0")/.." || exit 1
axm=_build/default/bin/main.exe
[ -x "$axm" ] || { echo "no $axm: run dune build first"; exit 1; }

# The error a program must end in, if it fails on purpose.
expected_error() {
  case $1 in
    examples/hello.axm) echo "no-such-file" ;;
  esac
}

failed=0
for file in examples/*.axm; do
  want=$(expected_error "$file")
  out=$("$axm" "$file" 2>&1)
  code=$?
  if [ -z "$want" ]; then
    [ "$code" -eq 0 ]
  else
    [ "$code" -eq 1 ] && printf '%s\n' "$out" | grep -q "^axm: .*$want"
  fi
  if [ $? -eq 0 ]; then
    echo "ok      $file"
  else
    echo "FAILED  $file (exit $code)"
    printf '%s\n' "$out"
    failed=1
  fi
done

# How many proofs in a library the kernel cannot follow yet. This includes the
# libraries that it imports.
not_followed() {
  case $1 in
    examples/lib/combinatorics.axm) echo 2 ;;
    examples/lib/distributions.axm) echo 3 ;;
    examples/lib/polynomial.axm) echo 4 ;;
    examples/lib/infinitesimal.axm) echo 4 ;;
    *) echo 0 ;;
  esac
}

# A library must pass the checker without any other warning.
for file in examples/lib/*.axm; do
  out=$("$axm" check "$file" 2>&1)
  count=$(printf '%s\n' "$out" | grep -c "the kernel cannot follow the proof yet")
  rest=$(printf '%s\n' "$out" | grep -v "the kernel cannot follow the proof yet")
  if [ "$count" -eq "$(not_followed "$file")" ] && { [ "$rest" = "passed" ] || { [ -z "$rest" ] && [ "$count" -gt 0 ]; }; }; then
    echo "ok      $file"
  else
    echo "FAILED  $file"
    printf '%s\n' "$out"
    failed=1
  fi
done
exit $failed

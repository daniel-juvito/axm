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
    # These use real numbers. That plus on Real is a lift, that is, gives the same
    # for equal real numbers, is proven, but the kernel cannot check it yet.
    examples/lib/real_laws.axm | examples/lib/real_inverse.axm | examples/lib/real_exp.axm | examples/lib/real_sin.axm | examples/lib/exp_add.axm) echo 19 ;;
    examples/lib/sin_add.axm | examples/lib/sin_square.axm) echo 20 ;;
    examples/lib/cos_signs.axm | examples/lib/slope.axm | examples/lib/trig_bounds.axm | examples/lib/bisect.axm) echo 22 ;;
    examples/lib/real_sqrt.axm) echo 23 ;;
    examples/lib/real_complete.axm) echo 34 ;;
    *) echo 0 ;;
  esac
}

# As many libraries are checked at the same time as there are processors.
results=$(mktemp -d) || exit 1
trap 'rm -r "$results"' EXIT
# With --strict, so that a proof that the kernel cannot follow is an error.
printf '%s\n' examples/lib/*.axm |
  xargs -P "$(getconf _NPROCESSORS_ONLN)" -I{} sh -c '"$1" check --strict "$2" > "$3/$(basename "$2")" 2>&1; echo $? > "$3/$(basename "$2").code"' sh "$axm" {} "$results"

# A library must pass the checker without any other warning, and --strict fails
# exactly for those with proofs that the kernel cannot follow.
for file in examples/lib/*.axm; do
  out=$(cat "$results/$(basename "$file")")
  code=$(cat "$results/$(basename "$file").code")
  count=$(printf '%s\n' "$out" | grep -c "the kernel cannot follow the proof yet")
  rest=$(printf '%s\n' "$out" | grep -v "the kernel cannot follow the proof yet")
  want=$(not_followed "$file")
  if [ "$want" -eq 0 ]; then
    [ "$count" -eq 0 ] && [ "$rest" = "passed" ] && [ "$code" -eq 0 ]
  else
    plural=$([ "$want" -eq 1 ] || echo s)
    [ "$count" -eq "$want" ] && [ "$code" -eq 1 ] &&
      [ "$rest" = "rejected: the kernel cannot follow $want proof$plural, and --strict makes that an error" ]
  fi
  if [ $? -eq 0 ]; then
    echo "ok      $file"
  else
    echo "FAILED  $file"
    printf '%s\n' "$out"
    failed=1
  fi
done
exit $failed

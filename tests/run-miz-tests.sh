#!/bin/sh
# Article-level regression tests. Each tests/miz/NAME.miz starts with
#   :: expect: accept   (no diagnostics)   or   :: expect: reject   (some step fails)
# Needs an MML with generated prel/ (see README); MIZFILES points at it.
# The test articles are copied into $MIZFILES/mml and appended to mml.lar.
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
BIN=${MIZAR_RS:-$ROOT/target/release/mizar-rs}
: "${MIZFILES:=$ROOT/miz/mizshare}"
export MIZFILES
# A missing binary would make every reject-test "pass".
command -v "$BIN" >/dev/null 2>&1 || { echo "mizar-rs binary not found: $BIN" >&2; exit 2; }
pass=0; fail=0
for src in "$ROOT"/tests/miz/*.miz; do
  name=$(basename "$src" .miz)
  expect=$(sed -n '1s/^:: expect: //p' "$src")
  cp "$src" "$MIZFILES/mml/$name.miz"
  grep -qx "$name" "$MIZFILES/mml.lar" || echo "$name" >> "$MIZFILES/mml.lar"
  # perl's alarm gives a time limit without coreutils `timeout` (absent on macOS).
  rc=0
  perl -e 'alarm shift; exec @ARGV or die "cannot run $ARGV[0]: $!\n"' "${MIZ_TEST_TIMEOUT:-120}" \
    "$BIN" "$name" --one-file --no-progress >"$MIZFILES/$name.out" 2>&1 || rc=$?
  if [ "$rc" -eq 142 ]; then got=timeout          # SIGALRM: the check did not terminate
  elif grep -q 'panicked' "$MIZFILES/$name.out"; then got=panic   # never acceptable
  elif [ "$rc" -eq 0 ] && ! grep -q '^error' "$MIZFILES/$name.out"; then got=accept
  else got=reject; fi
  if [ "$got" = "$expect" ]; then pass=$((pass+1)); echo "ok   $name ($got)"
  else fail=$((fail+1)); echo "FAIL $name: expected $expect, got $got"; fi
done
echo "$pass passed, $fail failed"
[ "$fail" -eq 0 ]

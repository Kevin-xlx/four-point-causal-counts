#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then
  echo "Usage: $0 /path/to/mathlib4" >&2
  exit 2
fi
SRC="$(cd "$(dirname "$0")" && pwd)"
MATHLIB="$(cd "$1" && pwd)"
PIN=c44e0c8ee63ca166450922a373c7409c5d26b00b
[[ "$(git -C "$MATHLIB" rev-parse HEAD)" == "$PIN" ]] || {
  echo "Expected mathlib4 v4.19.0 at $PIN" >&2
  exit 2
}
BUILD="$(mktemp -d "$SRC/.verify.XXXXXX")"
mkdir -p "$BUILD"
LOG="$SRC/verification.log"
{
  printf 'Mathlib commit: %s\n' "$PIN"
  cd "$MATHLIB"
  lake env lean --version
  for MODULE in PSDWedge CheckerboardLimit RankWedge GridWedgeProbability CDFBridge CopulaCDF CopulaLabels CopulaPSD CopulaMain IIDTriples IIDPermutation IIDRank InversionCount SharpnessReal; do
    printf '\n=== %s ===\n' "$MODULE"
    cp "$SRC/$MODULE.lean" "$BUILD/$MODULE.lean"
    LEAN_PATH="$BUILD" lake env lean --root="$BUILD" -o "$BUILD/$MODULE.olean" "$BUILD/$MODULE.lean"
  done
  echo "LEAN BUILD PASSED"
} 2>&1 | tee "$LOG"
if grep -E 'sorryAx|(^|[[:space:]])error:|declaration uses .sorry.' "$LOG"; then
  echo "Unexpected axiom or compilation error; check the log." >&2
  exit 1
fi
if grep -nE '\b(sorry|admit|axiom)\b' "$SRC"/*.lean; then
  echo "Unexpected source proof gap or custom axiom keyword." >&2
  exit 1
fi
printf 'Source scan passed: no sorry, admit, or axiom keywords.\n' | tee -a "$LOG"

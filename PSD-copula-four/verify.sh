#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then echo "Usage: $0 /path/to/mathlib4 /path/to/sharp18-v1.zip" >&2; exit 2; fi
SRC="$(cd "$(dirname "$0")" && pwd)"
MATHLIB="$(cd "$1" && pwd)"
ZIP="$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"
PIN=c44e0c8ee63ca166450922a373c7409c5d26b00b
[[ "$(git -C "$MATHLIB" rev-parse HEAD)" == "$PIN" ]]
python3 - "$ZIP" <<'PY'
import hashlib,sys
with open(sys.argv[1],"rb") as f: b=f.read()
assert len(b)==48692
assert hashlib.sha256(b).hexdigest()=="e40d22a69290c4c26ed93659469e55f50d905736190e47ab966760b825a6e103"
PY
DEPS="$(mktemp -d "$SRC/.sharp18.XXXXXX")"
unzip -q "$ZIP" -d "$DEPS"
bash "$DEPS/PSD-copula-sharp18/verify.sh" "$MATHLIB"
cp "$DEPS/PSD-copula-sharp18/verification.log" "$SRC/sharp18-dependency.check.log"
prior_dirs=("$DEPS/PSD-copula-sharp18"/.verify.*)
[[ "${#prior_dirs[@]}" == 1 ]]
PRIOR="${prior_dirs[0]}"
BUILD="$(mktemp -d "$SRC/.verify.XXXXXX")"
LOG="$SRC/verification.log"
{
  cd "$MATHLIB"
  echo "Mathlib commit: $(git rev-parse HEAD)"
  lake env lean --version
  for MOD in FourPointScalar FourPointProduct FourPointMoments FourPointCount FourPointPSD; do
    echo "=== $MOD ==="
    cp "$SRC/$MOD.lean" "$BUILD/$MOD.lean"
    LEAN_PATH="$BUILD:$PRIOR" lake env lean --root="$BUILD" -o "$BUILD/$MOD.olean" "$BUILD/$MOD.lean"
  done
  echo "LEAN CLEAN BUILD PASSED"
} 2>&1 | tee "$LOG"
if grep -nE '\b(sorry|admit|axiom)\b' "$SRC"/*.lean; then exit 1; fi
if grep -E 'sorryAx|(^|[[:space:]])error:' "$LOG"; then exit 1; fi
echo "Source + compiler scan passed." | tee -a "$LOG"

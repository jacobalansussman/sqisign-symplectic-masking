#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Lake build ==="
lake build SQIsignMasking Statement Compare

echo "=== 2. Zero-cheat scan (excluding Challenge.lean) ==="
if grep -rnE '(^|[[:space:]])(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool)\b' \
    SQIsignMasking.lean SQIsignMasking/ Statement.lean Compare.lean; then
  echo "ERROR: Forbidden cheat token found!"
  exit 1
fi
echo "ZERO cheat tokens found."

echo "=== 3. Strict -DautoImplicit=false -DwarningAsError=true ==="
for f in Statement.lean SQIsignMasking/BlindKummerIsogeny.lean SQIsignMasking/KummerSymplecticDefense.lean SQIsignMasking/SQIsignSp4Masking.lean SQIsignMasking/SQIsignHD4DMasking.lean SQIsignMasking.lean Compare.lean; do
  echo "  Checking $f ..."
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done

echo "=== 4. Challenge.lean compiles cleanly ==="
lake build Challenge

echo "=== 5. Fresh independent kernel replay (leanchecker) ==="
lake env leanchecker --verbose --fresh Compare

echo "=== ALL VERIFICATION CHECKS PASSED ==="

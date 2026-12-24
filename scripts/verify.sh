#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Lake build ==="
lake build SQIsignMasking Compare

echo "=== 2. Zero-cheat scan (excluding Challenge.lean) ==="
if grep -rnE '(^|[[:space:]])(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool)\b' \
    SQIsignMasking.lean SQIsignMasking/ Compare.lean; then
  echo "ERROR: Forbidden cheat token found!"
  exit 1
fi
echo "ZERO cheat tokens found."

echo "=== 3. Strict -DautoImplicit=false -DwarningAsError=true ==="
for f in SQIsignMasking/BlindKummerIsogeny.lean SQIsignMasking/KummerSymplecticDefense.lean SQIsignMasking/SQIsignSp4Masking.lean SQIsignMasking/SQIsignHD4DMasking.lean SQIsignMasking/SymplecticShearCollapse.lean SQIsignMasking.lean Compare.lean; do
  echo "  Checking $f ..."
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done

echo "=== 4. Challenge.lean compiles cleanly ==="
lake build Challenge

echo "=== 5. Exact structural Expr equality check (Challenge vs SQIsignMasking) ==="
TMP_CHK=$(mktemp /tmp/check_expr_eq.XXXXXX.lean)
trap 'rm -f "$TMP_CHK"' EXIT
cat << 'EOF' > "$TMP_CHK"
import Lean

open Lean

def checkAll : IO Unit := do
  initSearchPath (← findSysroot)
  let cEnv ← importModules #[{ module := `Challenge }] {} (loadExts := false)
  let sEnv ← importModules #[{ module := `SQIsignMasking }] {} (loadExts := false)
  let defs : List Name := [
    `SQIsignMasking.symplecticForm,
    `SQIsignMasking.symplecticShear,
    `SQIsignMasking.partialHadamard
  ]
  for n in defs do
    let some ci := cEnv.find? n | throw <| IO.userError s!"Missing def {n} in Challenge"
    let some si := sEnv.find? n | throw <| IO.userError s!"Missing def {n} in SQIsignMasking"
    let lpEq := ci.levelParams == si.levelParams
    let tyEq := ci.type == si.type
    let valEq := ci.value? == si.value?
    IO.println s!"DEF {n}: levelParams={lpEq} type={tyEq} value={valEq} hasVal={ci.value?.isSome}"
    if !(lpEq && tyEq && valEq && ci.value?.isSome) then
      throw <| IO.userError s!"MISMATCH in def {n}"
  let thms : List Name := [
    `SQIsignMasking.kummer_hadamard_duality_exact,
    `SQIsignMasking.blind_kummer_recovers_dual_theta_null_sq,
    `SQIsignMasking.gaudry_kummer_E_dual_identity,
    `SQIsignMasking.universal_p3_kummer_syzygy_S4_inline,
    `SQIsignMasking.symplectic_shear_iff_symmetric,
    `SQIsignMasking.symplectic_shear_diag_collapse,
    `SQIsignMasking.partial_hadamard_involution_commute
  ]
  for n in thms do
    let some ci := cEnv.find? n | throw <| IO.userError s!"Missing thm {n} in Challenge"
    let some si := sEnv.find? n | throw <| IO.userError s!"Missing thm {n} in SQIsignMasking"
    let lpEq := ci.levelParams == si.levelParams
    let tyEq := ci.type == si.type
    IO.println s!"THM {n}: levelParams={lpEq} type={tyEq}"
    if !(lpEq && tyEq) then
      throw <| IO.userError s!"MISMATCH in thm {n}"
  IO.println "ALL 3 DEFS AND ALL 7 THEOREMS MATCH EXACTLY (STRUCTURAL EXPR EQUALITY)."

#eval checkAll
EOF
lake env lean "$TMP_CHK"
rm -f "$TMP_CHK"

echo "=== 6. Fresh independent kernel replay (leanchecker) ==="
lake env leanchecker --verbose --fresh Compare

echo "=== ALL VERIFICATION CHECKS PASSED ==="

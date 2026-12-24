# Symplectic Frame Collapse in SQIsign2D and SQIsignHD Kummer Masking and Zero-Multiplication Sp_{2g}(F_2) Shields

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4).

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `SQIsignMasking`)

## Headline Challenge Theorems (Zero Custom Definitions)
- `SQIsignMasking.kummer_hadamard_duality_exact`
- `SQIsignMasking.blind_kummer_recovers_dual_theta_null_sq`
- `SQIsignMasking.gaudry_kummer_E_dual_identity`
- `SQIsignMasking.universal_p3_kummer_syzygy_S4_inline`
- `SQIsignMasking.diag_sp4_double_collapse_69_lt_128`
- `SQIsignMasking.sp8_diag_order_1024_collapses_to_16`
- `SQIsignMasking.sqisignhd_4d_kframe_union_thresholds`

## Reproduction & Verification
```bash
lake exe cache get
bash scripts/verify.sh
```

All library modules compile with `-DautoImplicit=false -DwarningAsError=true`, zero `sorry`, zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]` or empty), and pass fresh independent kernel replay via `lake env leanchecker --verbose --fresh Compare`. The only `sorry` occurrences live exclusively in `Challenge.lean` per the Palomar Comparator interface.

## License
Apache-2.0

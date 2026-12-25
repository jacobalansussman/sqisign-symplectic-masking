# Symplectic Frame Collapse in SQIsign2D and SQIsignHD Kummer Masking and Multiplication-Free Sp_{2g}(F_2) Partial-Hadamard Transformations

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4).

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `SQIsignMasking`)

## Headline Challenge Theorems
1. `SQIsignMasking.kummer_hadamard_duality_exact` — Exact Hadamard duality between primal and dual level-2 Kummer constants `(F, G, H)` over any field of characteristic `≠ 2`.
2. `SQIsignMasking.blind_kummer_recovers_dual_theta_null_sq` — Closed-form `O(1)` recovery of dual theta-null square ratios `(A²/D², B²/D², C²/D²)` from `(F, G, H)` over any field of characteristic `≠ 2`.
3. `SQIsignMasking.gaudry_kummer_E_dual_identity` — Gaudry's exact homogeneous degree-8 `E`-dual polynomial identity over any commutative ring `R`.
4. `SQIsignMasking.universal_p3_kummer_syzygy_S4_inline` — Formalization of the classical 9-term degree-4 Igusa quartic syzygy `S₄(P₀,…,P₄) = 0` on `P³` (van Geemen, *Trans. Amer. Math. Soc.* 368, 2016, §3.6) over any commutative ring `R`.
5. `SQIsignMasking.symplectic_shear_iff_symmetric` — For arbitrary dimension `g : ℕ`, the upper-triangular block shear `[[I_g, S], [0, I_g]]` over `ZMod 2` preserves the standard symplectic form `J_g = [[0, I_g], [I_g, 0]]` iff `Sᵀ = S`.
6. `SQIsignMasking.symplectic_shear_diag_collapse` — For arbitrary dimension `g : ℕ`, exact cardinality of the symmetric shear subgroup `2^(g(g+1)/2)`, exact cardinality of the zero-diagonal kernel `2^(g(g-1)/2)`, exact factorization `2^(g(g+1)/2) = 2^g * 2^(g(g-1)/2)`, and surjectivity of the diagonal map `S ↦ S.diag` onto `Fin g → ZMod 2`.
7. `SQIsignMasking.partial_hadamard_involution_commute` — For arbitrary dimension `g : ℕ` and commutative ring `R`, multiplication-free single-axis partial-Hadamard operators satisfy `H_k² = 2 · id` and `H_j ∘ H_k = H_k ∘ H_j`.

## Scope
This formalization certifies the algebraic Kummer identities, general-dimension `Sp_{2g}(F_2)` unipotent shear and diagonal-collapse theorems, partial-Hadamard involution/commutativity identities, and combinatorial monomial-dimension counts. It does **not** formalize side-channel security claims, finite-field attack scripts, or C99 timing benchmarks.

## Reproduction & Verification
```bash
lake exe cache get
bash scripts/verify.sh
```

All library modules compile with `-DautoImplicit=false -DwarningAsError=true`, zero `sorry`, zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]` or subsets thereof), pass exact structural `Expr` equality verification between `Challenge` and `SQIsignMasking` inside `scripts/verify.sh`, and pass fresh independent kernel replay via `lake env leanchecker --verbose --fresh Compare`. The only `sorry` occurrences live exclusively in `Challenge.lean` per the Palomar Comparator interface.

## License
Apache-2.0

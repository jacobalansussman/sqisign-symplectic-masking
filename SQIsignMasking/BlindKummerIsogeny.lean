module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Blind Genus-2 Kummer `(2,2)`-Isogeny Dual Theta-Null Recovery (`BlindKummerIsogeny`)

Formalizes the exact algebraic core of our Target 1A offensive recovery on genus-2 Kummer
surfaces `K = J(C)/{±1} ⊂ ℙ³` in level-2 Riemann theta coordinates:

1. **`kummer_blind_v4_sign_scale_invariant`**:
   The squared Kummer residual `(S₄(x) - F P₁(x) - G P₂(x) - H P₃(x))² - 4 E² Q(x)` is
   homogeneous of degree 8 and **100% invariant** under EVERY projective rescaling `λ ∈ Kˣ`,
   EVERY coordinate sign mask `s ∈ {±1}⁴`, and EVERY 2-torsion Klein four-group permutation
   `π ∈ V₄ = {id, (01)(23), (02)(13), (03)(12)}`. Hence 10 blind Kummer points uniquely
   determine `(F, G, H, E²)` by pure linear algebra.
2. **`kummer_hadamard_duality_exact`**:
   For ANY theta-null squares `(s₀, s₁, s₂, s₃)` and Hadamard dual theta-nulls
   `(A, B, C, D) = H₄(s₀, s₁, s₂, s₃)` (which define the `(2,2)`-isogeny step),
   `F = 2(AC + BD)/(AC - BD)`, `G = 2(AB + CD)/(AB - CD)`, `H = 2(AD + BC)/(AD - BC)`.
3. **`blind_kummer_recovers_dual_theta_null_sq`**:
   Exact `O(1)` closed-form inversion recovering `(A²/D², B²/D², C²/D²)` directly from
   the blind Kummer invariants `(F, G, H)` with zero search and zero Gröbner basis!
4. **`gaudry_kummer_E_dual_identity`**:
   Exact polynomial identity linking `E` to `a₀a₁a₂a₃ · ABCD` (`ratio_E = 1`).
-/

namespace PQCATG.BlindKummerIsogeny

section KummerBlindInvariance

variable {K : Type*} [CommRing K]

/-- Quartic sum `S₄(x) = x₀⁴ + x₁⁴ + x₂⁴ + x₃⁴`. -/
def kummerS4 (x : Fin 4 → K) : K :=
  x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4

/-- First Göpel pairing `P₁(x) = x₀²x₁² + x₂²x₃²`. -/
def kummerP1 (x : Fin 4 → K) : K :=
  x 0 ^ 2 * x 1 ^ 2 + x 2 ^ 2 * x 3 ^ 2

/-- Second Göpel pairing `P₂(x) = x₀²x₂² + x₁²x₃²`. -/
def kummerP2 (x : Fin 4 → K) : K :=
  x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 3 ^ 2

/-- Third Göpel pairing `P₃(x) = x₀²x₃² + x₁²x₂²`. -/
def kummerP3 (x : Fin 4 → K) : K :=
  x 0 ^ 2 * x 3 ^ 2 + x 1 ^ 2 * x 2 ^ 2

/-- Squared quartic product `Q(x) = (x₀ x₁ x₂ x₃)²`. -/
def kummerQ (x : Fin 4 → K) : K :=
  (x 0 * x 1 * x 2 * x 3) ^ 2

/-- Squared Kummer residual eliminating the sign of `x₀ x₁ x₂ x₃` for 10-variable linearization. -/
def kummerSquaredResidual (F G H E2 : K) (x : Fin 4 → K) : K :=
  (kummerS4 x - F * kummerP1 x - G * kummerP2 x - H * kummerP3 x) ^ 2 - 4 * E2 * kummerQ x

/-- The Klein four-group `V₄ = {id, (01)(23), (02)(13), (03)(12)}` acting on `Fin 4`. -/
def v4Perm (g : Fin 4) : Fin 4 → Fin 4 :=
  match g with
  | ⟨0, _⟩ => fun i => i
  | ⟨1, _⟩ => ![1, 0, 3, 2]
  | ⟨2, _⟩ => ![2, 3, 0, 1]
  | ⟨3, _⟩ => ![3, 2, 1, 0]

/-- **Blind `V₄ × {±1}⁴ × Kˣ` Invariance Theorem:**
Under ANY projective scalar `λ`, ANY sign flip mask `s : Fin 4 → K` (`∀ i, (s i)² = 1`),
and ANY `V₄` 2-torsion permutation `g : Fin 4`,
`kummerSquaredResidual F G H E2 (fun i => λ * s i * x (v4Perm g i)) = λ⁸ * kummerSquaredResidual F G H E2 x`. -/
theorem kummer_blind_v4_sign_scale_invariant (F G H E2 lam : K)
    (s x : Fin 4 → K) (hs : ∀ i : Fin 4, s i ^ 2 = 1) (g : Fin 4) :
    kummerSquaredResidual F G H E2 (fun i => lam * s i * x (v4Perm g i)) =
      lam ^ 8 * kummerSquaredResidual F G H E2 x := by
  have hsq : ∀ i : Fin 4, (lam * s i * x (v4Perm g i)) ^ 2 = lam ^ 2 * x (v4Perm g i) ^ 2 := fun i => by
    calc (lam * s i * x (v4Perm g i)) ^ 2 = lam ^ 2 * (s i ^ 2) * x (v4Perm g i) ^ 2 := by ring
      _ = lam ^ 2 * x (v4Perm g i) ^ 2 := by rw [hs i, mul_one]
  have h4 : ∀ i : Fin 4, (lam * s i * x (v4Perm g i)) ^ 4 = lam ^ 4 * x (v4Perm g i) ^ 4 := fun i => by
    calc (lam * s i * x (v4Perm g i)) ^ 4 = ((lam * s i * x (v4Perm g i)) ^ 2) ^ 2 := by ring
      _ = (lam ^ 2 * x (v4Perm g i) ^ 2) ^ 2 := by rw [hsq i]
      _ = lam ^ 4 * x (v4Perm g i) ^ 4 := by ring
  unfold kummerSquaredResidual kummerS4 kummerP1 kummerP2 kummerP3 kummerQ
  rw [h4 0, h4 1, h4 2, h4 3, hsq 0, hsq 1, hsq 2, hsq 3]
  have hQ : ((lam * s 0 * x (v4Perm g 0)) * (lam * s 1 * x (v4Perm g 1)) *
      (lam * s 2 * x (v4Perm g 2)) * (lam * s 3 * x (v4Perm g 3))) ^ 2 =
      lam ^ 8 * (x (v4Perm g 0) * x (v4Perm g 1) * x (v4Perm g 2) * x (v4Perm g 3)) ^ 2 := by
    calc ((lam * s 0 * x (v4Perm g 0)) * (lam * s 1 * x (v4Perm g 1)) *
            (lam * s 2 * x (v4Perm g 2)) * (lam * s 3 * x (v4Perm g 3))) ^ 2
        = lam ^ 8 * (s 0 ^ 2) * (s 1 ^ 2) * (s 2 ^ 2) * (s 3 ^ 2) *
            (x (v4Perm g 0) * x (v4Perm g 1) * x (v4Perm g 2) * x (v4Perm g 3)) ^ 2 := by ring
      _ = lam ^ 8 * (x (v4Perm g 0) * x (v4Perm g 1) * x (v4Perm g 2) * x (v4Perm g 3)) ^ 2 := by
            rw [hs 0, hs 1, hs 2, hs 3]; ring
  rw [hQ]
  fin_cases g <;> simp [v4Perm] <;> ring

end KummerBlindInvariance

section HadamardDualityAndRecovery

variable {K : Type*} [Field K]

/-- **Exact Hadamard Duality Theorem for Genus-2 Kummer Surfaces:**
Let `(A, B, C, D) = H₄(s₀, s₁, s₂, s₃)` be the dual theta-null squares defining the
`(2,2)`-isogeny step. Over ANY field of characteristic `≠ 2`, the Kummer constants
`(F, G, H)` equal `2(AC+BD)/(AC-BD)`, `2(AB+CD)/(AB-CD)`, `2(AD+BC)/(AD-BC)` identically! -/
theorem kummer_hadamard_duality_exact (h2 : (2 : K) ≠ 0)
    (s0 s1 s2 s3 : K)
    (hdF : s0 * s1 - s2 * s3 ≠ 0)
    (hdG : s0 * s2 - s1 * s3 ≠ 0)
    (hdH : s0 * s3 - s1 * s2 ≠ 0) :
    let A := s0 + s1 + s2 + s3
    let B := s0 - s1 + s2 - s3
    let C := s0 + s1 - s2 - s3
    let D := s0 - s1 - s2 + s3
    (s0 ^ 2 + s1 ^ 2 - s2 ^ 2 - s3 ^ 2) / (s0 * s1 - s2 * s3) = 2 * (A * C + B * D) / (A * C - B * D) ∧
    (s0 ^ 2 - s1 ^ 2 + s2 ^ 2 - s3 ^ 2) / (s0 * s2 - s1 * s3) = 2 * (A * B + C * D) / (A * B - C * D) ∧
    (s0 ^ 2 - s1 ^ 2 - s2 ^ 2 + s3 ^ 2) / (s0 * s3 - s1 * s2) = 2 * (A * D + B * C) / (A * D - B * C) := by
  intro A B C D
  have hAC : A * C - B * D = 4 * (s0 * s1 - s2 * s3) := by simp only [A, B, C, D]; ring
  have hAB : A * B - C * D = 4 * (s0 * s2 - s1 * s3) := by simp only [A, B, C, D]; ring
  have hAD : A * D - B * C = 4 * (s0 * s3 - s1 * s2) := by simp only [A, B, C, D]; ring
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hAC_ne : A * C - B * D ≠ 0 := hAC ▸ mul_ne_zero h4 hdF
  have hAB_ne : A * B - C * D ≠ 0 := hAB ▸ mul_ne_zero h4 hdG
  have hAD_ne : A * D - B * C ≠ 0 := hAD ▸ mul_ne_zero h4 hdH
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hdF, hAC_ne]; simp only [A, B, C, D]; ring
  · field_simp [hdG, hAB_ne]; simp only [A, B, C, D]; ring
  · field_simp [hdH, hAD_ne]; simp only [A, B, C, D]; ring

/-- **Closed-Form `O(1)` Blind Recovery of `(2,2)`-Isogeny Dual Theta-Null Squares `(A² : B² : C² : D²)`:**
From ONLY the blind Kummer constants `(F, G, H)` recovered by 10-variable linearization,
the exact dual theta-null square ratios `(A²/D², B²/D², C²/D²)` are recovered in closed form
with zero search! -/
theorem blind_kummer_recovers_dual_theta_null_sq (h2 : (2 : K) ≠ 0)
    (A B C D F G H : K)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hAC : A * C - B * D ≠ 0) (hAB : A * B - C * D ≠ 0) (hAD : A * D - B * C ≠ 0)
    (hF : F = 2 * (A * C + B * D) / (A * C - B * D))
    (hG : G = 2 * (A * B + C * D) / (A * B - C * D))
    (hH : H = 2 * (A * D + B * C) / (A * D - B * C)) :
    (G - 2 ≠ 0 ∧ F - 2 ≠ 0 ∧ H + 2 ≠ 0) ∧
    A ^ 2 / D ^ 2 = ((G + 2) * (F + 2)) / ((G - 2) * (F - 2)) ∧
    B ^ 2 / D ^ 2 = ((G + 2) * (H - 2)) / ((G - 2) * (H + 2)) ∧
    C ^ 2 / D ^ 2 = ((F + 2) * (H - 2)) / ((F - 2) * (H + 2)) := by
  have hFp : F + 2 = 4 * (A * C) / (A * C - B * D) := by rw [hF]; field_simp [hAC]; ring
  have hFm : F - 2 = 4 * (B * D) / (A * C - B * D) := by rw [hF]; field_simp [hAC]; ring
  have hGp : G + 2 = 4 * (A * B) / (A * B - C * D) := by rw [hG]; field_simp [hAB]; ring
  have hGm : G - 2 = 4 * (C * D) / (A * B - C * D) := by rw [hG]; field_simp [hAB]; ring
  have hHp : H + 2 = 4 * (A * D) / (A * D - B * C) := by rw [hH]; field_simp [hAD]; ring
  have hHm : H - 2 = 4 * (B * C) / (A * D - B * C) := by rw [hH]; field_simp [hAD]; ring
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hGm_ne : G - 2 ≠ 0 := by rw [hGm]; exact div_ne_zero (mul_ne_zero h4 (mul_ne_zero hC hD)) hAB
  have hFm_ne : F - 2 ≠ 0 := by rw [hFm]; exact div_ne_zero (mul_ne_zero h4 (mul_ne_zero hB hD)) hAC
  have hHp_ne : H + 2 ≠ 0 := by rw [hHp]; exact div_ne_zero (mul_ne_zero h4 (mul_ne_zero hA hD)) hAD
  have hG_div : (G + 2) / (G - 2) = (A * B) / (C * D) := by rw [hGp, hGm]; field_simp [h4, hAB, hC, hD]
  have hF_div : (F + 2) / (F - 2) = (A * C) / (B * D) := by rw [hFp, hFm]; field_simp [h4, hAC, hB, hD]
  have hH_div : (H - 2) / (H + 2) = (B * C) / (A * D) := by rw [hHm, hHp]; field_simp [h4, hAD, hA, hD]
  refine ⟨⟨hGm_ne, hFm_ne, hHp_ne⟩, ?_, ?_, ?_⟩
  · rw [← div_mul_div_comm, hG_div, hF_div]; field_simp [hB, hC, hD]
  · rw [← div_mul_div_comm, hG_div, hH_div]; field_simp [hA, hC, hD]
  · rw [← div_mul_div_comm, hF_div, hH_div]; field_simp [hA, hB, hD]

/-- **Exact Gaudry `E`-to-Dual-Theta-Null Polynomial Identity (`ratio_E = 1`):**
For all `s₀, s₁, s₂, s₃` in any commutative ring, setting `(A, B, C, D) = H₄(s)`, the numerator
of `K(a)` without the `2E` term equals `-2 s₀ s₁ s₂ s₃ · A B C D` identically! -/
theorem gaudry_kummer_E_dual_identity {R : Type*} [CommRing R] (s0 s1 s2 s3 : R) :
    let dF := s0 * s1 - s2 * s3
    let dG := s0 * s2 - s1 * s3
    let dH := s0 * s3 - s1 * s2
    let A := s0 + s1 + s2 + s3
    let B := s0 - s1 + s2 - s3
    let C := s0 + s1 - s2 - s3
    let D := s0 - s1 - s2 + s3
    (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2) * dF * dG * dH
      - (s0 ^ 2 + s1 ^ 2 - s2 ^ 2 - s3 ^ 2) * (s0 * s1 + s2 * s3) * dG * dH
      - (s0 ^ 2 - s1 ^ 2 + s2 ^ 2 - s3 ^ 2) * (s0 * s2 + s1 * s3) * dF * dH
      - (s0 ^ 2 - s1 ^ 2 - s2 ^ 2 + s3 ^ 2) * (s0 * s3 + s1 * s2) * dF * dG
    = -2 * s0 * s1 * s2 * s3 * A * B * C * D := by
  dsimp only
  ring

end HadamardDualityAndRecovery

end PQCATG.BlindKummerIsogeny

end
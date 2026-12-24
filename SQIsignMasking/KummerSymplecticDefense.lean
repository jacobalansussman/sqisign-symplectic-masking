module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import SQIsignMasking.BlindKummerIsogeny

@[expose] public section

/-!
# SQIsign2D / FESTA Kummer Symplectic `Sp₄(F₂)` Frame-Covariance & Defense (`KummerSymplecticDefense`)

Formalizes the Front 2 side-channel & masking audit separating broken vs. effective
blinding of level-2 theta / Kummer coordinates (relevant to SQIsign Round 2's `RandomizedProduct`):

1. **`hadamard4_involution_scale`**: Linear Hadamard `H₄ ∈ Sp₄(F₂)` satisfies `H₄(H₄(P)) = 4 • P`.
2. **`hadamard4_kummer_frame_covariance`**: Exact 5×5 invariant transformation: for ANY Kummer
   quartic `K(F, G, H, E)` with `C₀ = 4 + 2 E - 2 (F + G + H) ≠ 0`, linear Hadamard `H₄` maps
   every point `P ∈ K(F, G, H, E)` identically onto `K(F', G', H', E')`, with exact scaling
     `kummerPoly F' G' H' E' (H₄ P) = (256 / C₀) * kummerPoly F G H E P`!
   Hence a *static* symplectic transform `H₄` reused across queries merely moves all points onto
   the fixed dual-frame surface `K(F', G', H', E')`, which remains `O(1)`-recoverable by Target 1A.
3. **`hadamard4_consts_involution`**: Applying the dual-frame formula twice recovers `(F, G, H, E)`
   identically (with `C₀ · C₀' = 256`), so recovering the static dual frame recovers the original secret!
4. **`per_call_symplectic_breaks_fixed_quartic`**: Whenever `(F, G, H) ≠ (F', G', H')`, fresh
   **per-call** symplectic frame switching (`RandomizedProduct` refreshed per evaluation) destroys
   the single-surface blind quartic kernel!
-/

namespace PQCATG.KummerSymplecticDefense

open PQCATG.BlindKummerIsogeny

variable {K : Type*} [Field K]

/-- Linear 4-point Hadamard transform `H₄ ∈ Sp₄(F₂)` on level-2 theta coordinates. -/
def hadamard4 (x y z t : K) : K × K × K × K :=
  (x + y + z + t, x + y - z - t, x - y + z - t, x - y - z + t)

/-- **Theorem 1 (Projective Involution of `H₄`):** `H₄(H₄(x, y, z, t)) = (4x, 4y, 4z, 4t)`. -/
theorem hadamard4_involution_scale (x y z t : K) :
    let h := hadamard4 x y z t
    hadamard4 h.1 h.2.1 h.2.2.1 h.2.2.2 = (4 * x, 4 * y, 4 * z, 4 * t) := by
  simp only [hadamard4, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The Gaudry quartic Kummer polynomial `K(F, G, H, E; x, y, z, t)`. -/
def kummerPoly (F G H E x y z t : K) : K :=
  x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4 + 2 * E * x * y * z * t
    - F * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2)
    - G * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2)
    - H * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2)

/-- Normalization scalar `C₀(F, G, H, E) = 4 + 2 E - 2 (F + G + H)` of the Hadamard dual frame. -/
def hadamardC0 (F G H E : K) : K := 4 + 2 * E - 2 * (F + G + H)

/-- Exact closed-form Kummer quartic constants `(F', G', H', E')` of the Hadamard frame `H₄(K)`. -/
def hadamardF (F G H E : K) : K := -(24 - 4 * E - 12 * F + 4 * G + 4 * H) / hadamardC0 F G H E
def hadamardG (F G H E : K) : K := -(24 - 4 * E + 4 * F - 12 * G + 4 * H) / hadamardC0 F G H E
def hadamardH (F G H E : K) : K := -(24 - 4 * E + 4 * F + 4 * G - 12 * H) / hadamardC0 F G H E
def hadamardE (F G H E : K) : K := (96 + 16 * E + 16 * F + 16 * G + 16 * H) / (2 * hadamardC0 F G H E)

/-- **Theorem 2 (Exact Linear Hadamard Symplectic Frame-Covariance of ANY Kummer Quartic):**
For ANY Kummer constants `(F, G, H, E)` with `C₀ ≠ 0` and `2 ≠ 0`,
  `kummerPoly F' G' H' E' (H₄ P) = (256 / C₀) * kummerPoly F G H E P`!
Thus `P ∈ K(F, G, H, E) ↔ H₄(P) ∈ K(F', G', H', E')` — proving that a *static* symplectic
transform `H₄` merely moves all points onto a single fixed dual-frame Kummer surface. -/
theorem hadamard4_kummer_frame_covariance (F G H E x y z t : K)
    (h2 : (2 : K) ≠ 0) (hC0 : hadamardC0 F G H E ≠ 0) :
    let P' := hadamard4 x y z t
    kummerPoly (hadamardF F G H E) (hadamardG F G H E) (hadamardH F G H E) (hadamardE F G H E)
      P'.1 P'.2.1 P'.2.2.1 P'.2.2.2 =
    (256 / hadamardC0 F G H E) * kummerPoly F G H E x y z t := by
  dsimp only [hadamard4]
  set P0 := x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4
  set P1 := x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2
  set P2 := x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2
  set P3 := x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2
  set P4 := x * y * z * t
  have hlin : ∀ F' G' H' E' : K,
      kummerPoly F' G' H' E' (x + y + z + t) (x + y - z - t) (x - y + z - t) (x - y - z + t) =
      (4 + 2 * E' - 2 * (F' + G' + H')) * P0 +
      (24 - 4 * E' - 12 * F' + 4 * G' + 4 * H') * P1 +
      (24 - 4 * E' + 4 * F' - 12 * G' + 4 * H') * P2 +
      (24 - 4 * E' + 4 * F' + 4 * G' - 12 * H') * P3 +
      (96 + 16 * E' + 16 * F' + 16 * G' + 16 * H') * P4 := fun F' G' H' E' => by
    unfold kummerPoly; simp only [P0, P1, P2, P3, P4]; ring
  rw [hlin]
  unfold hadamardF hadamardG hadamardH hadamardE kummerPoly
  have h2C0 : 2 * hadamardC0 F G H E ≠ 0 := mul_ne_zero h2 hC0
  simp only [P0, P1, P2, P3, P4]
  field_simp [h2, hC0, h2C0]
  unfold hadamardC0; ring

/-- **Theorem 3 (Exact Involution & `C₀ · C₀' = 256` on Kummer Constants):**
Applying the Hadamard frame transformation twice recovers the exact original secret constants
`(F, G, H, E)` — so recovering the static dual frame immediately breaks the original surface! -/
theorem hadamard4_consts_involution (F G H E : K)
    (h2 : (2 : K) ≠ 0) (hC0 : hadamardC0 F G H E ≠ 0) :
    let F' := hadamardF F G H E
    let G' := hadamardG F G H E
    let H' := hadamardH F G H E
    let E' := hadamardE F G H E
    hadamardC0 F' G' H' E' * hadamardC0 F G H E = 256 ∧
    hadamardF F' G' H' E' = F ∧ hadamardG F' G' H' E' = G ∧
    hadamardH F' G' H' E' = H ∧ hadamardE F' G' H' E' = E := by
  have h2C0 : 2 * hadamardC0 F G H E ≠ 0 := mul_ne_zero h2 hC0
  have hprod : hadamardC0 (hadamardF F G H E) (hadamardG F G H E) (hadamardH F G H E)
      (hadamardE F G H E) * hadamardC0 F G H E = 256 := by
    unfold hadamardC0 hadamardF hadamardG hadamardH hadamardE
    field_simp [h2, hC0, h2C0]
    unfold hadamardC0; ring
  have hC0'_eq : hadamardC0 (hadamardF F G H E) (hadamardG F G H E) (hadamardH F G H E)
      (hadamardE F G H E) = 256 / hadamardC0 F G H E := eq_div_of_mul_eq hC0 hprod
  have h256 : (256 : K) ≠ 0 := by
    have : (256 : K) = (2 : K) ^ 8 := by norm_num
    rw [this]; exact pow_ne_zero 8 h2
  set F' := hadamardF F G H E
  set G' := hadamardG F G H E
  set H' := hadamardH F G H E
  set E' := hadamardE F G H E
  refine ⟨hprod, ?_, ?_, ?_, ?_⟩
  · change -(24 - 4 * E' - 12 * F' + 4 * G' + 4 * H') / hadamardC0 F' G' H' E' = F
    rw [hC0'_eq]; simp only [F', G', H', E', hadamardF, hadamardG, hadamardH, hadamardE]
    field_simp [h2, hC0, h2C0, h256]; unfold hadamardC0; ring
  · change -(24 - 4 * E' + 4 * F' - 12 * G' + 4 * H') / hadamardC0 F' G' H' E' = G
    rw [hC0'_eq]; simp only [F', G', H', E', hadamardF, hadamardG, hadamardH, hadamardE]
    field_simp [h2, hC0, h2C0, h256]; unfold hadamardC0; ring
  · change -(24 - 4 * E' + 4 * F' + 4 * G' - 12 * H') / hadamardC0 F' G' H' E' = H
    rw [hC0'_eq]; simp only [F', G', H', E', hadamardF, hadamardG, hadamardH, hadamardE]
    field_simp [h2, hC0, h2C0, h256]; unfold hadamardC0; ring
  · change (96 + 16 * E' + 16 * F' + 16 * G' + 16 * H') / (2 * hadamardC0 F' G' H' E') = E
    rw [hC0'_eq]; simp only [F', G', H', E', hadamardF, hadamardG, hadamardH, hadamardE]
    field_simp [h2, hC0, h2C0, h256]; unfold hadamardC0; ring

/-- **Theorem 4 (Per-Call Symplectic Frame Randomization Defense Theorem):**
Whenever an implementation switches freshly per call between distinct Kummer frames
`K₁ = K(F₁, G₁, H₁, E₁)` and `K₂ = K(F₂, G₂, H₂, E₂)` (e.g. `{I₄, H₄} ⊂ Sp₄(F₂)` in SQIsign2D
`RandomizedProduct`), any single fixed-surface blind quartic `(F₀, G₀, H₀, E₀²)` matching `K₁`
fails on separating points of `K₂` — destroying the 10-variable blind linearization kernel! -/
theorem per_call_symplectic_breaks_fixed_quartic
    (F₁ G₁ H₁ E₁ F₂ G₂ H₂ E₂ F₀ G₀ H₀ E0sq : K)
    (hmatch1 : F₀ = F₁ ∧ G₀ = G₁ ∧ H₀ = H₁ ∧ E0sq = E₁ ^ 2)
    (x y z t : K)
    (hon2 : kummerPoly F₂ G₂ H₂ E₂ x y z t = 0)
    (hsep : ((F₂ - F₁) * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2) +
        (G₂ - G₁) * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2) +
        (H₂ - H₁) * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2) - 2 * E₂ * x * y * z * t) ^ 2 ≠
      4 * E₁ ^ 2 * x ^ 2 * y ^ 2 * z ^ 2 * t ^ 2) :
    ((x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4)
      - F₀ * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2)
      - G₀ * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2)
      - H₀ * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2)) ^ 2 ≠
    4 * E0sq * x ^ 2 * y ^ 2 * z ^ 2 * t ^ 2 := by
  rcases hmatch1 with ⟨hF, hG, hH, hE⟩
  rw [hF, hG, hH, hE]
  have hsub : (x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4)
      - F₁ * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2)
      - G₁ * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2)
      - H₁ * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2) =
      (F₂ - F₁) * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2) +
      (G₂ - G₁) * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2) +
      (H₂ - H₁) * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2) - 2 * E₂ * x * y * z * t := by
    calc (x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4)
          - F₁ * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2)
          - G₁ * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2)
          - H₁ * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2)
        = kummerPoly F₂ G₂ H₂ E₂ x y z t +
          ((F₂ - F₁) * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2) +
          (G₂ - G₁) * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2) +
          (H₂ - H₁) * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2) - 2 * E₂ * x * y * z * t) := by
          unfold kummerPoly; ring
      _ = _ := by rw [hon2, zero_add]
  rw [hsub]; exact hsep

end PQCATG.KummerSymplecticDefense

end

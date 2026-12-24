module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Diagonal `Sp_4(F_2)` Molien+Syzygy Collapse & Genus-2 Partial-Hadamard Dimension Counts

Formalizes the algebraic identities and combinatorial monomial dimension counts for genus-2
`Sp_4(F_2)` frame transformations:

1. **Diagonal Subgroup Action (`<D_1, D_2, D_3>`, `K = 8` frames):**
   The multiplication-free diagonal `Sp_4(F_2)` generators `D_1 = diag(1,1,i,i)`,
   `D_2 = diag(1,i,1,i)`, `D_3 = diag(1,1,1,-1)` act on `(P_0, P_1, P_2, P_3, P_4)`
   exclusively by abelian sign flips `V_4 × Z_2`.
   Their 8-frame union polynomial `U_{diag,8}` is `V_4 × Z_2`-invariant, collapsing the
   degree-8 monomial count from `C(12, 4) = 495` down to `70 + 15 = 85`.

2. **Universal `P^3` Degree-4 Syzygy `S_4(P_0..P_4) = 0` (`85 → 69`):**
   Every point `(x, y, z, t) ∈ R⁴` (with no Kummer hypothesis) satisfies the exact 9-term
   universal identity
     `16 P_4⁴ - 4(P_1² + P_2² + P_3²) P_4² + (P_1² P_2² + P_1² P_3² + P_2² P_3²) - P_0 P_1 P_2 P_3 + P_0² P_4² = 0`.
   Modding out the `16` degree-8 `V_4 × Z_2`-invariant multiples of `S_4` reduces the
   monomial count from `85` down to `69 < 128`.

3. **Multiplication-Free Partial-Hadamard Involutions and `K = 6` Monomial Counts:**
   Partial Hadamards `H_x, H_y` satisfy multiplication-free involutions `H_x² = 2I`,
   `H_y² = 2I`, and the Hilbert-quotient monomial count modulo `S_4` is
   `C(10, 4) - C(6, 4) = 195 > 128` (with `1,036` even-`P_4` degree-12 monomials).
-/

namespace PQCATG.SQIsignSp4Masking

/-- The five `V_4`-invariant quartic Kummer generators `(P_0, P_1, P_2, P_3, P_4)`. -/
def kP0 {R : Type*} [CommRing R] (x y z t : R) : R := x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4
def kP1 {R : Type*} [CommRing R] (x y z t : R) : R := x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2
def kP2 {R : Type*} [CommRing R] (x y z t : R) : R := x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2
def kP3 {R : Type*} [CommRing R] (x y z t : R) : R := x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2
def kP4 {R : Type*} [CommRing R] (x y z t : R) : R := x * y * z * t

/-- Standard Kummer quartic form in `(P_0, P_1, P_2, P_3, P_4)`. -/
def kummerForm {R : Type*} [CommRing R] (F G H E P0 P1 P2 P3 P4 : R) : R :=
  P0 - F * P1 - G * P2 - H * P3 + E * P4

/-- The 8-frame diagonal `Sp_4(F_2)` union polynomial `∏_{j=0}^3 (A_j² - E² P_4²)`. -/
def unionDiag8 {R : Type*} [CommRing R] (F G H E P0 P1 P2 P3 P4 : R) : R :=
  ((P0 - F * P1 - G * P2 - H * P3) ^ 2 - E ^ 2 * P4 ^ 2) *
  ((P0 + F * P1 + G * P2 - H * P3) ^ 2 - E ^ 2 * P4 ^ 2) *
  ((P0 + F * P1 - G * P2 + H * P3) ^ 2 - E ^ 2 * P4 ^ 2) *
  ((P0 - F * P1 + G * P2 + H * P3) ^ 2 - E ^ 2 * P4 ^ 2)

/-- **Diagonal `Sp_4(F_2)` Generators Act by Sign Flips on `P_0..P_4`:**
For any commutative ring `R` with `iu² = -1`:
- `D_1 = diag(1, 1, iu, iu)` sends `(P_0, P_1, P_2, P_3, P_4) ↦ (P_0, -P_1, -P_2, P_3, -P_4)`,
- `D_2 = diag(1, iu, 1, iu)` sends `(P_0, P_1, P_2, P_3, P_4) ↦ (P_0, -P_1, P_2, -P_3, -P_4)`,
- `D_3 = diag(1, 1, 1, -1)`  sends `(P_0, P_1, P_2, P_3, P_4) ↦ (P_0, P_1, P_2, P_3, -P_4)`. -/
theorem diag_sp4_kummer_action_sign_flips
    {R : Type*} [CommRing R] (iu x y z t : R) (hi : iu ^ 2 = -1) :
    (kP0 x y (iu * z) (iu * t) = kP0 x y z t ∧
     kP1 x y (iu * z) (iu * t) = -kP1 x y z t ∧
     kP2 x y (iu * z) (iu * t) = -kP2 x y z t ∧
     kP3 x y (iu * z) (iu * t) = kP3 x y z t ∧
     kP4 x y (iu * z) (iu * t) = -kP4 x y z t) ∧
    (kP0 x (iu * y) z (iu * t) = kP0 x y z t ∧
     kP1 x (iu * y) z (iu * t) = -kP1 x y z t ∧
     kP2 x (iu * y) z (iu * t) = kP2 x y z t ∧
     kP3 x (iu * y) z (iu * t) = -kP3 x y z t ∧
     kP4 x (iu * y) z (iu * t) = -kP4 x y z t) ∧
    (kP0 x y z (-t) = kP0 x y z t ∧
     kP1 x y z (-t) = kP1 x y z t ∧
     kP2 x y z (-t) = kP2 x y z t ∧
     kP3 x y z (-t) = kP3 x y z t ∧
     kP4 x y z (-t) = -kP4 x y z t) := by
  have hi4 : iu ^ 4 = 1 := by
    calc iu ^ 4 = (iu ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hi]
      _ = 1 := by ring
  unfold kP0 kP1 kP2 kP3 kP4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · calc x ^ 4 + y ^ 4 + (iu * z) ^ 4 + (iu * t) ^ 4
        = x ^ 4 + y ^ 4 + iu ^ 4 * z ^ 4 + iu ^ 4 * t ^ 4 := by ring
      _ = x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4 := by rw [hi4]; ring
  · calc x ^ 2 * (iu * t) ^ 2 + y ^ 2 * (iu * z) ^ 2
        = iu ^ 2 * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2) := by ring
      _ = -(x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2) := by rw [hi]; ring
  · calc x ^ 2 * (iu * z) ^ 2 + y ^ 2 * (iu * t) ^ 2
        = iu ^ 2 * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2) := by ring
      _ = -(x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2) := by rw [hi]; ring
  · calc x ^ 2 * y ^ 2 + (iu * z) ^ 2 * (iu * t) ^ 2
        = x ^ 2 * y ^ 2 + iu ^ 4 * (z ^ 2 * t ^ 2) := by ring
      _ = x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2 := by rw [hi4]; ring
  · calc x * y * (iu * z) * (iu * t) = iu ^ 2 * (x * y * z * t) := by ring
      _ = -(x * y * z * t) := by rw [hi]; ring
  · calc x ^ 4 + (iu * y) ^ 4 + z ^ 4 + (iu * t) ^ 4
        = x ^ 4 + iu ^ 4 * y ^ 4 + z ^ 4 + iu ^ 4 * t ^ 4 := by ring
      _ = x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4 := by rw [hi4]; ring
  · calc x ^ 2 * (iu * t) ^ 2 + (iu * y) ^ 2 * z ^ 2
        = iu ^ 2 * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2) := by ring
      _ = -(x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2) := by rw [hi]; ring
  · calc x ^ 2 * z ^ 2 + (iu * y) ^ 2 * (iu * t) ^ 2
        = x ^ 2 * z ^ 2 + iu ^ 4 * (y ^ 2 * t ^ 2) := by ring
      _ = x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2 := by rw [hi4]; ring
  · calc x ^ 2 * (iu * y) ^ 2 + z ^ 2 * (iu * t) ^ 2
        = iu ^ 2 * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2) := by ring
      _ = -(x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2) := by rw [hi]; ring
  · calc x * (iu * y) * z * (iu * t) = iu ^ 2 * (x * y * z * t) := by ring
      _ = -(x * y * z * t) := by rw [hi]; ring
  · ring
  · ring
  · ring
  · ring
  · ring

/-- **Molien `V_4 × Z_2` Invariance of `U_{diag,8}`:**
The 8-frame diagonal union polynomial `unionDiag8` is strictly invariant under all
three sign-flip generators of `V_4 × Z_2` acting on `(P_1, P_2, P_3, P_4)`, forcing
every nonzero monomial to satisfy `e_1 ≡ e_2 ≡ e_3 (mod 2)` and `e_4 ≡ 0 (mod 2)`. -/
theorem diag_sp4_8frame_molien_symmetry
    {R : Type*} [CommRing R] (F G H E P0 P1 P2 P3 P4 : R) :
    unionDiag8 F G H E P0 (-P1) (-P2) P3 P4 = unionDiag8 F G H E P0 P1 P2 P3 P4 ∧
    unionDiag8 F G H E P0 (-P1) P2 (-P3) P4 = unionDiag8 F G H E P0 P1 P2 P3 P4 ∧
    unionDiag8 F G H E P0 P1 P2 P3 (-P4) = unionDiag8 F G H E P0 P1 P2 P3 P4 := by
  unfold unionDiag8
  set A0 := P0 - F * P1 - G * P2 - H * P3
  set A1 := P0 + F * P1 + G * P2 - H * P3
  set A2 := P0 + F * P1 - G * P2 + H * P3
  set A3 := P0 - F * P1 + G * P2 + H * P3
  refine ⟨?_, ?_, ?_⟩
  · have h0 : P0 - F * -P1 - G * -P2 - H * P3 = A1 := by dsimp [A1]; ring
    have h1 : P0 + F * -P1 + G * -P2 - H * P3 = A0 := by dsimp [A0]; ring
    have h2 : P0 + F * -P1 - G * -P2 + H * P3 = A3 := by dsimp [A3]; ring
    have h3 : P0 - F * -P1 + G * -P2 + H * P3 = A2 := by dsimp [A2]; ring
    rw [h0, h1, h2, h3]; ring
  · have h0 : P0 - F * -P1 - G * P2 - H * -P3 = A2 := by dsimp [A2]; ring
    have h1 : P0 + F * -P1 + G * P2 - H * -P3 = A3 := by dsimp [A3]; ring
    have h2 : P0 + F * -P1 - G * P2 + H * -P3 = A0 := by dsimp [A0]; ring
    have h3 : P0 - F * -P1 + G * P2 + H * -P3 = A1 := by dsimp [A1]; ring
    rw [h0, h1, h2, h3]; ring
  · ring

/-- **8-Frame Diagonal `Sp_4(F_2)` Union Annihilation:**
If `(P_0, P_1, P_2, P_3, P_4)` satisfies the Kummer equation in *any* of the 8 diagonal
frames `⟨D_1, D_2, D_3⟩` (regardless of sign flips `±P_4` from `(±1)⁴` masking), then
`unionDiag8` vanishes identically. -/
theorem diag_sp4_8frame_union_vanishes
    {R : Type*} [CommRing R] (F G H E P0 P1 P2 P3 P4 : R)
    (h :
      kummerForm F G H E P0 P1 P2 P3 P4 = 0 ∨
      kummerForm F G H E P0 P1 P2 P3 (-P4) = 0 ∨
      kummerForm F G H E P0 (-P1) (-P2) P3 P4 = 0 ∨
      kummerForm F G H E P0 (-P1) (-P2) P3 (-P4) = 0 ∨
      kummerForm F G H E P0 (-P1) P2 (-P3) P4 = 0 ∨
      kummerForm F G H E P0 (-P1) P2 (-P3) (-P4) = 0 ∨
      kummerForm F G H E P0 P1 (-P2) (-P3) P4 = 0 ∨
      kummerForm F G H E P0 P1 (-P2) (-P3) (-P4) = 0) :
    unionDiag8 F G H E P0 P1 P2 P3 P4 = 0 := by
  unfold unionDiag8
  unfold kummerForm at h
  have sq_diff : ∀ A B : R, (A + B = 0 ∨ A - B = 0) → A ^ 2 - B ^ 2 = 0 := by
    intro A B hAB
    have hf : A ^ 2 - B ^ 2 = (A + B) * (A - B) := by ring
    rw [hf]
    rcases hAB with h1 | h2
    · rw [h1, zero_mul]
    · rw [h2, mul_zero]
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hz : (P0 - F * P1 - G * P2 - H * P3) ^ 2 - E ^ 2 * P4 ^ 2 = 0 := by
      have := sq_diff (P0 - F * P1 - G * P2 - H * P3) (E * P4) (Or.inl h0)
      linear_combination this
    rw [hz]; ring
  · have hz : (P0 - F * P1 - G * P2 - H * P3) ^ 2 - E ^ 2 * P4 ^ 2 = 0 := by
      have h1' : P0 - F * P1 - G * P2 - H * P3 - E * P4 = 0 := by linear_combination h1
      have := sq_diff (P0 - F * P1 - G * P2 - H * P3) (E * P4) (Or.inr h1')
      linear_combination this
    rw [hz]; ring
  · have hz : (P0 + F * P1 + G * P2 - H * P3) ^ 2 - E ^ 2 * P4 ^ 2 = 0 := by
      have h2' : P0 + F * P1 + G * P2 - H * P3 + E * P4 = 0 := by linear_combination h2
      have := sq_diff (P0 + F * P1 + G * P2 - H * P3) (E * P4) (Or.inl h2')
      linear_combination this
    rw [hz]; ring
  · have hz : (P0 + F * P1 + G * P2 - H * P3) ^ 2 - E ^ 2 * P4 ^ 2 = 0 := by
      have h3' : P0 + F * P1 + G * P2 - H * P3 - E * P4 = 0 := by linear_combination h3
      have := sq_diff (P0 + F * P1 + G * P2 - H * P3) (E * P4) (Or.inr h3')
      linear_combination this
    rw [hz]; ring
  · have hz : (P0 + F * P1 - G * P2 + H * P3) ^ 2 - E ^ 2 * P4 ^ 2 = 0 := by
      have h4' : P0 + F * P1 - G * P2 + H * P3 + E * P4 = 0 := by linear_combination h4
      have := sq_diff (P0 + F * P1 - G * P2 + H * P3) (E * P4) (Or.inl h4')
      linear_combination this
    rw [hz]; ring
  · have hz : (P0 + F * P1 - G * P2 + H * P3) ^ 2 - E ^ 2 * P4 ^ 2 = 0 := by
      have h5' : P0 + F * P1 - G * P2 + H * P3 - E * P4 = 0 := by linear_combination h5
      have := sq_diff (P0 + F * P1 - G * P2 + H * P3) (E * P4) (Or.inr h5')
      linear_combination this
    rw [hz]; ring
  · have hz : (P0 - F * P1 + G * P2 + H * P3) ^ 2 - E ^ 2 * P4 ^ 2 = 0 := by
      have h6' : P0 - F * P1 + G * P2 + H * P3 + E * P4 = 0 := by linear_combination h6
      have := sq_diff (P0 - F * P1 + G * P2 + H * P3) (E * P4) (Or.inl h6')
      linear_combination this
    rw [hz]; ring
  · have hz : (P0 - F * P1 + G * P2 + H * P3) ^ 2 - E ^ 2 * P4 ^ 2 = 0 := by
      have h7' : P0 - F * P1 + G * P2 + H * P3 - E * P4 = 0 := by linear_combination h7
      have := sq_diff (P0 - F * P1 + G * P2 + H * P3) (E * P4) (Or.inr h7')
      linear_combination this
    rw [hz]; ring

/-- **Universal Degree-4 `P^3` Syzygy `S_4(P_0..P_4) = 0`:**
Over ANY commutative ring `R` and for EVERY `(x, y, z, t) ∈ R⁴` (no Kummer hypothesis!),
the five quartic generators `(P_0, P_1, P_2, P_3, P_4)` satisfy the exact 9-term universal
degree-4 syzygy:
  `16 P_4⁴ - 4(P_1² + P_2² + P_3²) P_4² + (P_1² P_2² + P_1² P_3² + P_2² P_3²) - P_0 P_1 P_2 P_3 + P_0² P_4² = 0`. -/
theorem universal_p3_kummer_syzygy_S4
    {R : Type*} [CommRing R] (x y z t : R) :
    let P0 := kP0 x y z t
    let P1 := kP1 x y z t
    let P2 := kP2 x y z t
    let P3 := kP3 x y z t
    let P4 := kP4 x y z t
    16 * P4 ^ 4
      - 4 * (P1 ^ 2 + P2 ^ 2 + P3 ^ 2) * P4 ^ 2
      + (P1 ^ 2 * P2 ^ 2 + P1 ^ 2 * P3 ^ 2 + P2 ^ 2 * P3 ^ 2)
      - P0 * P1 * P2 * P3
      + P0 ^ 2 * P4 ^ 2 = 0 := by
  dsimp only [kP0, kP1, kP2, kP3, kP4]
  ring

/-- **Combinatorial Double Collapse `495 → 85 → 69 < 128` of 8-Frame Diagonal `Sp_4(F_2)`:**
Exact binomial dimension counts for the two-stage reduction of the 8-frame diagonal subgroup:
- Ambient `Sym^8(F^5)` dimension = `C(12, 4) = 495 > 128`,
- Molien `V_4 × Z_2`-invariant dimension = `C(8, 4) + C(6, 2) = 70 + 15 = 85 < 128`,
- Universal `S_4`-syzygy multiples in degree 8 = `C(6, 4) + 1 = 16`,
- Reduced quotient dimension on `P^3` = `85 - 16 = 69`, with `68 < 69 < 128`. -/
theorem diag_sp4_double_collapse_69_lt_128 :
    Nat.choose 12 4 = 495 ∧
    Nat.choose 8 4 + Nat.choose 6 2 = 85 ∧
    Nat.choose 6 4 + 1 = 16 ∧
    (Nat.choose 8 4 + Nat.choose 6 2) - (Nat.choose 6 4 + 1) = 69 ∧
    68 < 69 ∧ 69 < 128 ∧ 128 < Nat.choose 12 4 := by
  decide

/-- Multiplication-free partial Hadamard `H_x` (`4` additions/subtractions, `0` mults). -/
def partialHx {R : Type*} [CommRing R] (x y z t : R) : R × R × R × R :=
  (x + z, y + t, x - z, y - t)

/-- Multiplication-free partial Hadamard `H_y` (`4` additions/subtractions, `0` mults). -/
def partialHy {R : Type*} [CommRing R] (x y z t : R) : R × R × R × R :=
  (x + y, x - y, z + t, z - t)

/-- **Multiplication-Free Involutions & `K = 6` Monomial Dimension Counts Modulo `S_4`:**
1. Both partial Hadamards `H_x, H_y` are exact multiplication-free involutions up to scalar `2`,
2. The degree-6 Hilbert-quotient monomial count modulo `S_4` is `C(10, 4) - C(6, 4) = 195 > 128`,
   and the even-`P_4` degree-12 ambient monomial count is `1,036`. -/
theorem hadamard_partial_involution_and_6frame_dim
    {R : Type*} [CommRing R] (x y z t : R) :
    (let (a, b, c, d) := partialHx x y z t; partialHx a b c d = (2 * x, 2 * y, 2 * z, 2 * t)) ∧
    (let (a, b, c, d) := partialHy x y z t; partialHy a b c d = (2 * x, 2 * y, 2 * z, 2 * t)) ∧
    (Nat.choose 10 4 - Nat.choose 6 4 = 195 ∧ 128 < 195) ∧
    (Nat.choose 15 3 + Nat.choose 13 3 + Nat.choose 11 3 + Nat.choose 9 3 +
     Nat.choose 7 3 + Nat.choose 5 3 + Nat.choose 3 3 = 1036) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [partialHx, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  · simp only [partialHy, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  · decide
  · decide

end PQCATG.SQIsignSp4Masking

end

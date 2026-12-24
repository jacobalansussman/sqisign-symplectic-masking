module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# General-Dimension Symplectic Shear Collapse and Partial-Hadamard Operators

Proves three general-dimension (`g : ℕ`) theorems underlying the symplectic masking
analysis in genus-2 (`SQIsign2D`) and dimension-4 (`SQIsignHD`):

1. `SQIsignMasking.symplectic_shear_iff_symmetric`:
   For every dimension `g : ℕ`, the upper-triangular block shear `[[I, S], [0, I]]`
   lies in `Sp_{2g}(F_2)` if and only if `Sᵀ = S`.
2. `SQIsignMasking.symplectic_shear_diag_collapse`:
   For every dimension `g : ℕ`, the unipotent symplectic shear subgroup has cardinality
   `2^(g(g+1)/2)`, the zero-diagonal kernel has cardinality `2^(g(g-1)/2)`, the diagonal
   projection onto `Fin g → ZMod 2` is surjective, and the cardinalities factor as
   `2^(g(g+1)/2) = 2^g * 2^(g(g-1)/2)`.
3. `SQIsignMasking.partial_hadamard_involution_commute`:
   For every dimension `g : ℕ` and commutative ring `R`, the multiplication-free
   single-axis partial-Hadamard operators satisfy `H_k² = 2 · id` and `H_j ∘ H_k = H_k ∘ H_j`.
-/

@[expose] public section

open scoped Matrix

namespace SQIsignMasking

/-- Standard symplectic form `J = [[0, I_g], [I_g, 0]]` over `ZMod 2` on `Fin g ⊕ Fin g`. -/
def symplecticForm (g : ℕ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2) :=
  Matrix.fromBlocks 0 1 1 0

/-- Upper-triangular unipotent shear `[[I_g, S], [0, I_g]]` over `ZMod 2` on `Fin g ⊕ Fin g`. -/
def symplecticShear (g : ℕ) (S : Matrix (Fin g) (Fin g) (ZMod 2)) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2) :=
  Matrix.fromBlocks 1 S 0 1

/-- Single-axis multiplication-free partial Hadamard operator on `2^g` coordinates over `R`. -/
def partialHadamard {g : ℕ} {R : Type*} [CommRing R] (k : Fin g)
    (v : (Fin g → Bool) → R) (x : Fin g → Bool) : R :=
  if x k then v (Function.update x k false) - v (Function.update x k true)
  else v (Function.update x k false) + v (Function.update x k true)

private lemma zmod2_add_eq_zero_iff : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by
  decide

private lemma card_lt_and_le_pairs (g : ℕ) :
    Fintype.card {p : Fin g × Fin g // p.1 < p.2} = g * (g - 1) / 2 ∧
    Fintype.card {p : Fin g × Fin g // p.1 ≤ p.2} = g * (g + 1) / 2 := by
  let Slt : Finset (Fin g × Fin g) := Finset.univ.filter (fun p => p.1 < p.2)
  let Sgt : Finset (Fin g × Fin g) := Finset.univ.filter (fun p => p.2 < p.1)
  let Seq : Finset (Fin g × Fin g) := Finset.univ.filter (fun p => p.1 = p.2)
  let Sle : Finset (Fin g × Fin g) := Finset.univ.filter (fun p => p.1 ≤ p.2)
  have hSle_eq : Sle = Slt ∪ Seq := by
    ext p
    simp only [Sle, Slt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_iff_lt_or_eq
  have hDisj1 : Disjoint Slt Seq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Slt, Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact ne_of_lt hp1 hp2
  have hcard_le : Sle.card = Slt.card + Seq.card := by
    rw [hSle_eq, Finset.card_union_of_disjoint hDisj1]
  have hUniv_eq : (Finset.univ : Finset (Fin g × Fin g)) = Sle ∪ Sgt := by
    ext p
    simp only [Sle, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact le_or_gt p.1 p.2
  have hDisj2 : Disjoint Sle Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Sle, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact not_lt_of_ge hp1 hp2
  have hcard_univ : g * g = Sle.card + Sgt.card := by
    have h := congrArg Finset.card hUniv_eq
    rw [Finset.card_union_of_disjoint hDisj2, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at h
    exact h
  have hcard_gt : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have hcard_eq : Seq.card = g := by
    have hbij : Seq.card = (Finset.univ : Finset (Fin g)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _
        exact ⟨(i, i), by simp [Seq], rfl⟩
    simpa [Fintype.card_fin] using hbij
  have h2L : 2 * Slt.card + g = g * g := by omega
  have hU : Sle.card = Slt.card + g := by omega
  rw [Fintype.card_subtype, Fintype.card_subtype]
  change Slt.card = g * (g - 1) / 2 ∧ Sle.card = g * (g + 1) / 2
  cases g with
  | zero =>
    constructor <;> omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hmul1 : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
    have hmul2 : (n + 1) * (n + 1 + 1) = (n + 1) * (n + 1) + (n + 1) := by ring
    have hL2 : 2 * Slt.card = (n + 1) * n := by omega
    have hU2 : 2 * Sle.card = (n + 1) * (n + 1 + 1) := by omega
    constructor <;> omega

private def symMatrixEquiv (g : ℕ) :
    {S : Matrix (Fin g) (Fin g) (ZMod 2) // Sᵀ = S} ≃
      ({p : Fin g × Fin g // p.1 ≤ p.2} → ZMod 2) where
  toFun S p := S.1 p.1.1 p.1.2
  invFun f :=
    ⟨Matrix.of fun i j =>
      if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩,
     by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases h1 : j ≤ i
      · by_cases h2 : i ≤ j
        · have hij : i = j := le_antisymm h2 h1
          subst hij
          simp
        · simp [h1, h2]
      · have h2 : i ≤ j := le_of_not_ge h1
        simp [h1, h2]⟩
  left_inv S := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact congrFun (congrFun S.2 i) j
  right_inv f := by
    funext ⟨⟨i, j⟩, hij⟩
    simp [hij]

private def symZeroDiagEquiv (g : ℕ) :
    {S : Matrix (Fin g) (Fin g) (ZMod 2) // Sᵀ = S ∧ S.diag = 0} ≃
      ({p : Fin g × Fin g // p.1 < p.2} → ZMod 2) where
  toFun S p := S.1 p.1.1 p.1.2
  invFun f :=
    ⟨Matrix.of fun i j =>
      if h1 : i < j then f ⟨(i, j), h1⟩
      else if h2 : j < i then f ⟨(j, i), h2⟩
      else 0,
     by
      refine ⟨?_, ?_⟩
      · ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, not_lt_of_gt hij]
        · simp
        · simp [hji, not_lt_of_gt hji]
      · ext i
        simp [Matrix.diag]⟩
  left_inv S := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · have hd := congrFun S.2.2 i
      simpa [Matrix.diag] using hd.symm
    · have hs := congrFun (congrFun S.2.1 i) j
      simp [hji, not_lt_of_gt hji]
      exact hs
  right_inv f := by
    funext ⟨⟨i, j⟩, hij⟩
    simp [hij]

/-- An upper-triangular unipotent block shear `[[I_g, S], [0, I_g]]` over `ZMod 2`
preserves the standard symplectic form `J = [[0, I_g], [I_g, 0]]` iff `S` is symmetric. -/
theorem symplectic_shear_iff_symmetric (g : ℕ) (S : Matrix (Fin g) (Fin g) (ZMod 2)) :
    (symplecticShear g S)ᵀ * symplecticForm g * symplecticShear g S = symplecticForm g ↔
    Sᵀ = S := by
  simp only [symplecticShear, symplecticForm, Matrix.fromBlocks_transpose,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, Matrix.fromBlocks_inj, true_and]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    exact (zmod2_add_eq_zero_iff (S i j) (Sᵀ i j)).mp hij
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    exact (zmod2_add_eq_zero_iff (S i j) (Sᵀ i j)).mpr hij

/-- Exact general-dimension (`g : ℕ`) symplectic shear cardinality and diagonal collapse:
`2^(g(g+1)/2) = 2^g * 2^(g(g-1)/2)` with surjective diagonal projection onto `Fin g → ZMod 2`. -/
theorem symplectic_shear_diag_collapse (g : ℕ) :
    Fintype.card {S : Matrix (Fin g) (Fin g) (ZMod 2) // Sᵀ = S} = 2 ^ (g * (g + 1) / 2) ∧
    Fintype.card {S : Matrix (Fin g) (Fin g) (ZMod 2) // Sᵀ = S ∧ S.diag = 0} =
      2 ^ (g * (g - 1) / 2) ∧
    Fintype.card {S : Matrix (Fin g) (Fin g) (ZMod 2) // Sᵀ = S} =
      Fintype.card (Fin g → ZMod 2) *
        Fintype.card {S : Matrix (Fin g) (Fin g) (ZMod 2) // Sᵀ = S ∧ S.diag = 0} ∧
    Function.Surjective (fun S : {S : Matrix (Fin g) (Fin g) (ZMod 2) // Sᵀ = S} => S.1.diag) := by
  obtain ⟨hlt, hle⟩ := card_lt_and_le_pairs g
  have hcard_sym :
      Fintype.card {S : Matrix (Fin g) (Fin g) (ZMod 2) // Sᵀ = S} = 2 ^ (g * (g + 1) / 2) := by
    rw [Fintype.card_congr (symMatrixEquiv g), Fintype.card_fun, ZMod.card, hle]
  have hcard_ker :
      Fintype.card {S : Matrix (Fin g) (Fin g) (ZMod 2) // Sᵀ = S ∧ S.diag = 0} =
        2 ^ (g * (g - 1) / 2) := by
    rw [Fintype.card_congr (symZeroDiagEquiv g), Fintype.card_fun, ZMod.card, hlt]
  have hexp : g * (g + 1) / 2 = g + g * (g - 1) / 2 := by
    cases g with
    | zero => rfl
    | succ n =>
      simp only [Nat.add_sub_cancel]
      have h1 : (n + 1) * (n + 1 + 1) = 2 * (n + 1) + (n + 1) * n := by ring
      omega
  refine ⟨hcard_sym, hcard_ker, ?_, ?_⟩
  · rw [hcard_sym, hcard_ker, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add, hexp]
  · intro d
    exact ⟨⟨Matrix.diagonal d, Matrix.diagonal_transpose d⟩, Matrix.diag_diagonal d⟩

/-- Over any dimension `g : ℕ` and commutative ring `R`, the multiplication-free single-axis
partial Hadamard operators satisfy `H_k² = 2 · id` and commute pairwise across all `g` axes. -/
theorem partial_hadamard_involution_commute {g : ℕ} {R : Type*} [CommRing R]
    (j k : Fin g) (v : (Fin g → Bool) → R) :
    partialHadamard k (partialHadamard k v) = (fun x => (2 : R) * v x) ∧
    partialHadamard j (partialHadamard k v) = partialHadamard k (partialHadamard j v) := by
  constructor
  · funext x
    simp only [partialHadamard, Function.update_self, Function.update_idem,
      Bool.false_eq_true, ↓reduceIte]
    cases hx : x k
    · have hupd : Function.update x k false = x := by
        ext i
        by_cases hi : i = k
        · subst hi; simp [hx]
        · simp [Function.update_of_ne hi]
      simp only [Bool.false_eq_true, ↓reduceIte, hupd]
      ring
    · have hupd : Function.update x k true = x := by
        ext i
        by_cases hi : i = k
        · subst hi; simp [hx]
        · simp [Function.update_of_ne hi]
      simp only [↓reduceIte, hupd]
      ring
  · by_cases hjk : j = k
    · subst hjk; rfl
    · funext x
      have hkj : k ≠ j := Ne.symm hjk
      simp only [partialHadamard, Function.update_of_ne hkj, Function.update_of_ne hjk]
      rw [Function.update_comm hjk false false x,
          Function.update_comm hjk false true x,
          Function.update_comm hjk true false x,
          Function.update_comm hjk true true x]
      cases x j <;> cases x k <;> simp <;> ring

end SQIsignMasking

end

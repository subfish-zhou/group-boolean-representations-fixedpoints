import PermGroupBoolean.SymmetryBreakingFixedPoint.StructuralComposition_Product
import Mathlib.Data.Fintype.Fin

/-!
# Padding closure for symmetry-breaking fixed-point representatives

This file proves that adding a trailing block of fixed coordinates preserves
symmetry-breaking fixed-point representability.  The trailing block is represented by a rigid Boolean
transition function: one-hot vectors are sent to initial prefixes, whose
distinct weights force every commuting coordinate permutation to be the
identity.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

open BoolSeq
open StructuralProduct

namespace StructuralPadding

variable {m n : ℕ}

/-- The one-hot Boolean string supported at coordinate `i`. -/
def padSingleton {n : ℕ} (i : Fin n) : BoolSeq n :=
  fun j => decide (j = i)

/-- The prefix Boolean string supported on coordinates with value at most `i`. -/
def padPrefix {n : ℕ} (i : Fin n) : BoolSeq n :=
  fun j => decide (j ≤ i)

/-- A rigid padding transition: one-hot strings map to corresponding prefixes,
and all other strings map according to the same existential graph formula. -/
def rigidPadFunction {n : ℕ} (x : BoolSeq n) : BoolSeq n :=
  fun j => decide (∃ i : Fin n, x = padSingleton i ∧ j ≤ i)

/-- Hamming weight of a Boolean string. -/
def boolWeight {n : ℕ} (x : BoolSeq n) : ℕ :=
  x.lambda.card

theorem padSingleton_injective {n : ℕ} :
    Function.Injective (padSingleton (n := n)) := by
  intro i j hij
  have hi := congrFun hij i
  simpa [padSingleton] using hi

@[simp] theorem rightAct_padSingleton {n : ℕ}
    (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (padSingleton i).rightAct σ = padSingleton (σ.symm i) := by
  funext j
  simp [padSingleton, BoolSeq.rightAct, Equiv.apply_eq_iff_eq_symm_apply]

@[simp] theorem rigidPadFunction_singleton {n : ℕ} (i : Fin n) :
    rigidPadFunction (padSingleton i) = padPrefix i := by
  funext j
  have hiff :
      (∃ a : Fin n, padSingleton i = padSingleton a ∧ j ≤ a) ↔
        j ≤ i := by
    constructor
    · rintro ⟨a, hia, hle⟩
      have hai : i = a := padSingleton_injective hia
      simpa [hai] using hle
    · intro hle
      exact ⟨i, rfl, hle⟩
  by_cases hle : j ≤ i <;> simp [rigidPadFunction, padPrefix, hiff, hle]

@[simp] theorem rigidPadFunction_zero {n : ℕ} :
    rigidPadFunction (BoolSeq.zero : BoolSeq n) = BoolSeq.zero := by
  funext j
  have hiff :
      (∃ i : Fin n, (BoolSeq.zero : BoolSeq n) = padSingleton i ∧ j ≤ i) ↔
        False := by
    constructor
    · rintro ⟨i, hzi, _hle⟩
      have hi := congrFun hzi i
      simp [BoolSeq.zero, padSingleton] at hi
    · intro h
      exact False.elim h
  simp [rigidPadFunction, BoolSeq.zero, hiff]

@[simp] theorem boolWeight_rightAct {n : ℕ}
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    boolWeight (x.rightAct σ) = boolWeight x := by
  simp [boolWeight, BoolSeq.lambda_rightAct]

@[simp] theorem boolWeight_padPrefix {n : ℕ} (i : Fin n) :
    boolWeight (padPrefix i) = i.val + 1 := by
  have hlambda :
      (padPrefix i).lambda = (Finset.univ.filter fun j : Fin n => j.val < i.val + 1) := by
    ext j
    simp only [BoolSeq.mem_lambda, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [padPrefix, decide_eq_true_eq]
    change j.val ≤ i.val ↔ j.val < i.val + 1
    exact Nat.lt_succ_iff.symm
  calc
    boolWeight (padPrefix i)
        = (Finset.univ.filter fun j : Fin n => j.val < i.val + 1).card := by
          simp [boolWeight, hlambda]
    _ = min n (i.val + 1) := by
          simpa using (Fin.card_filter_val_lt (n := n) (m := i.val + 1))
    _ = i.val + 1 := by
          exact Nat.min_eq_right (Nat.succ_le_of_lt i.isLt)

theorem Sym_rigidPadFunction_eq_bot (n : ℕ) :
    Sym (rigidPadFunction (n := n)) =
      (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
  ext σ
  constructor
  · intro hσ
    rw [Subgroup.mem_bot]
    ext i
    have hcomm := hσ (padSingleton (σ i))
    have hweight := congrArg boolWeight hcomm
    simp at hweight
    simpa using hweight.symm
  · intro hσ
    rw [Subgroup.mem_bot] at hσ
    subst hσ
    exact Subgroup.one_mem (Sym (rigidPadFunction (n := n)))

theorem rigidPadFunction_has_fix (n : ℕ) :
    ∃ x : BoolSeq n, rigidPadFunction x = x :=
  ⟨BoolSeq.zero, rigidPadFunction_zero⟩

theorem exists_nonzero_boolSeq_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ x : BoolSeq n, x ≠ BoolSeq.zero := by
  refine ⟨BoolSeq.one, ?_⟩
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp [BoolSeq.one, BoolSeq.zero] at h0

theorem productFunction_Sym_eq_blockDiag_of_right_nonzero
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (G : Subgroup (Perm m)) (H : Subgroup (Perm n))
    (hSymG : Sym fG = G) (hSymH : Sym fH = H)
    (hSymmetryBreakingFixedPointG : SymmetryBreakingFixedPointType fG) (hRight : ∃ r : BoolSeq n, r ≠ BoolSeq.zero) :
    Sym (productFunction fG fH) = G.blockDiag H := by
  exact productFunction_Sym_eq_blockDiag_of_nonzero_blocks G H hSymG hSymH
    (by
      rcases exists_nonzero_fixed_of_SymmetryBreakingFixedPointType hSymmetryBreakingFixedPointG with ⟨l, _hlfix, hl0⟩
      exact ⟨l, hl0⟩)
    hRight

theorem productFunction_symmetryBreakingFixedPointType_of_right_fixed
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hSymmetryBreakingFixedPointG : SymmetryBreakingFixedPointType fG) (hFixH : ∃ x : BoolSeq n, fH x = x) :
    SymmetryBreakingFixedPointType (productFunction fG fH) := by
  exact StructuralProduct.productFunction_symmetryBreakingFixedPointType_of_left_symmetryBreakingFixedPoint_right_fixed hSymmetryBreakingFixedPointG hFixH

@[simp] theorem blockDiagPerm_right_zero
    (σ : Perm m) (τ : Perm 0) :
    blockDiagPerm σ τ = σ := by
  ext i
  have hi := blockDiagPerm_apply_castAdd (n := 0) σ τ i
  exact congrArg Fin.val hi

@[simp] theorem blockDiag_bot_right_zero
    (G : Subgroup (Perm m)) :
    G.blockDiag (⊥ : Subgroup (Perm 0)) = G := by
  ext ρ
  constructor
  · intro hρ
    rcases (mem_blockDiag_iff G (⊥ : Subgroup (Perm 0)) ρ).mp hρ with
      ⟨σ, hσ, τ, _hτ, hρeq⟩
    rw [hρeq, blockDiagPerm_right_zero]
    exact hσ
  · intro hρ
    rw [mem_blockDiag_iff]
    exact ⟨ρ, hρ, 1, by simp, by simp⟩

end StructuralPadding

open StructuralPadding

/-- Adding `k` trailing fixed-point coordinates preserves symmetry-breaking fixed-point representability. -/
theorem SymmetryBreakingFixedPointRepresentable_pad {n k : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : SymmetryBreakingFixedPointRepresentable G) :
    SymmetryBreakingFixedPointRepresentable (G.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin k)))) := by
  rcases hG with ⟨fG, hSymG, hSymmetryBreakingFixedPointG⟩
  by_cases hk : k = 0
  · subst k
    simpa using (⟨fG, hSymG, hSymmetryBreakingFixedPointG⟩ : SymmetryBreakingFixedPointRepresentable G)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    refine ⟨productFunction fG (rigidPadFunction (n := k)), ?_, ?_⟩
    · exact productFunction_Sym_eq_blockDiag_of_right_nonzero
        G (⊥ : Subgroup (Perm k)) hSymG (Sym_rigidPadFunction_eq_bot k)
        hSymmetryBreakingFixedPointG (exists_nonzero_boolSeq_of_pos hkpos)
    · exact productFunction_symmetryBreakingFixedPointType_of_right_fixed hSymmetryBreakingFixedPointG
        (rigidPadFunction_has_fix k)

end BooleanFixedPointSymmetry

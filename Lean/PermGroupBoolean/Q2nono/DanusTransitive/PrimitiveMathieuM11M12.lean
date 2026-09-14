import PermGroupBoolean.Q2nono.DanusTransitive.ProjectivePGLCore
import PermGroupBoolean.Q2nono.Mathieu_M11_ReverseMain
import PermGroupBoolean.Q2nono.Mathieu_M12_ReverseMain
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Natural Mathieu terminals in degrees eleven and twelve

This file uses the authoritative explicit generator closures and their already
proved exact orders.  Transitivity comes directly from the displayed cycle
(and, for the twelfth point, the displayed involution), not from group
enumeration or identification by order.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open PermGroupBoolean.Q2nono

noncomputable section

/-- Powers of the displayed eleven-cycle carry zero to any prescribed point. -/
theorem M11_gen_cycle_pow_apply_zero (j : Fin 11) :
    (M11_gen_cycle ^ j.val) 0 = j := by
  change ((finRotate 11) ^ j.val) 0 = j
  rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate]
  simp

/-- The natural explicit `M₁₁` subgroup is transitive. -/
theorem MathieuM11_transitive (i j : Fin 11) :
    ∃ σ : Equiv.Perm (Fin 11), σ ∈ Mathieu_M11_subgroup ∧ σ i = j := by
  let σi := M11_gen_cycle ^ i.val
  let σj := M11_gen_cycle ^ j.val
  refine ⟨σj * σi⁻¹,
    Mathieu_M11_subgroup.mul_mem
      (Mathieu_M11_subgroup.pow_mem M11_gen_cycle_mem j.val)
      (Mathieu_M11_subgroup.inv_mem
        (Mathieu_M11_subgroup.pow_mem M11_gen_cycle_mem i.val)), ?_⟩
  have hi : σi 0 = i := M11_gen_cycle_pow_apply_zero i
  have hj : σj 0 = j := M11_gen_cycle_pow_apply_zero j
  simp only [Equiv.Perm.mul_apply]
  have hinv : σi⁻¹ i = 0 := by
    apply σi.injective
    simp [hi]
  rw [hinv]
  exact hj

/-- The explicit degree-eleven Mathieu subgroup has index `11!/7920 = 5040`. -/
theorem MathieuM11_index : Mathieu_M11_subgroup.index = 5040 := by
  have hperm : Nat.card (Equiv.Perm (Fin 11)) = 39916800 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have h := Mathieu_M11_subgroup.card_mul_index
  rw [Nat.card_eq_fintype_card, Mathieu_M11_card_eq_7920, hperm] at h
  omega

/-- The index factorization bounds strict overgroup growth by eight steps. -/
theorem MathieuM11_overgroup_rank_le_eight :
    factorMultiplicity Mathieu_M11_subgroup.index ≤ 8 := by
  rw [MathieuM11_index]
  have h5040 : (5040 : Nat).factorization =
      Finsupp.single 2 4 + Finsupp.single 3 2 +
        Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (5040 : Nat) = ((2 ^ 4 * 3 ^ 2) * 5 ^ 1) * 7 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, h5040]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

/-- The cycle advances each of the first ten points in the displayed
`0,…,10` orbit.  This is a direct check of one explicit generator. -/
theorem M12_gen_cycle_apply_of_val_lt_ten : ∀ i : Fin 12, i.val < 10 →
    M12_gen_cycle i = i + 1 := by
  decide

/-- Hence its first eleven powers carry zero through `0,…,10`. -/
theorem M12_gen_cycle_pow_apply_zero (k : Nat) (hk : k ≤ 10) :
    (M12_gen_cycle ^ k) 0 = (⟨k, by omega⟩ : Fin 12) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < 10 := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    rw [M12_gen_cycle_apply_of_val_lt_ten
      (⟨k, by omega⟩ : Fin 12) (by simpa)]
    apply Fin.ext
    simp [Fin.add_def]
    omega

/-- Every degree-twelve point is reached from zero: the cycle handles
`0,…,10`, and the named involution links zero with point eleven. -/
theorem MathieuM12_reaches_from_zero (j : Fin 12) :
    ∃ σ : Equiv.Perm (Fin 12), σ ∈ Mathieu_M12_subgroup ∧ σ 0 = j := by
  by_cases hj : j.val ≤ 10
  · refine ⟨M12_gen_cycle ^ j.val,
      Mathieu_M12_subgroup.pow_mem M12_gen_cycle_mem j.val, ?_⟩
    rw [M12_gen_cycle_pow_apply_zero j.val hj]
  · have hj11 : j = (11 : Fin 12) := by
      apply Fin.ext
      omega
    refine ⟨M12_gen_involution, M12_gen_involution_mem, ?_⟩
    rw [hj11]
    decide

/-- The natural explicit `M₁₂` subgroup is transitive. -/
theorem MathieuM12_transitive (i j : Fin 12) :
    ∃ σ : Equiv.Perm (Fin 12), σ ∈ Mathieu_M12_subgroup ∧ σ i = j := by
  obtain ⟨σi, hσi, hi⟩ := MathieuM12_reaches_from_zero i
  obtain ⟨σj, hσj, hj⟩ := MathieuM12_reaches_from_zero j
  refine ⟨σj * σi⁻¹,
    Mathieu_M12_subgroup.mul_mem hσj (Mathieu_M12_subgroup.inv_mem hσi), ?_⟩
  simp only [Equiv.Perm.mul_apply]
  have hinv : σi⁻¹ i = 0 := by
    apply σi.injective
    simp [hi]
  rw [hinv]
  exact hj

/-- The explicit degree-twelve Mathieu subgroup has index
`12!/95040 = 5040`. -/
theorem MathieuM12_index : Mathieu_M12_subgroup.index = 5040 := by
  have hperm : Nat.card (Equiv.Perm (Fin 12)) = 479001600 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have h := Mathieu_M12_subgroup.card_mul_index
  rw [Nat.card_eq_fintype_card, Mathieu_M12_card_eq_95040, hperm] at h
  omega

/-- The same index gives the same eight-step overgroup bound. -/
theorem MathieuM12_overgroup_rank_le_eight :
    factorMultiplicity Mathieu_M12_subgroup.index ≤ 8 := by
  rw [MathieuM12_index]
  rw [← MathieuM11_index]
  exact MathieuM11_overgroup_rank_le_eight

/-- Hamming-layer surgery closes the natural `M11` standalone terminal: its ten
nonconstant layers cannot all occur in a retained list of length at most eight. -/
theorem MathieuM11_actual_listed_terminal :
    Representable Mathieu_M11_subgroup → NoNoRepresentable Mathieu_M11_subgroup := by
  exact actual_listed_terminal_generic Mathieu_M11_subgroup MathieuM11_transitive
    MathieuM11_overgroup_rank_le_eight (by omega)

/-- Hamming-layer surgery closes the natural `M12` standalone terminal: its eleven
nonconstant layers cannot all occur in a retained list of length at most eight. -/
theorem MathieuM12_actual_listed_terminal :
    Representable Mathieu_M12_subgroup → NoNoRepresentable Mathieu_M12_subgroup := by
  exact actual_listed_terminal_generic Mathieu_M12_subgroup MathieuM12_transitive
    MathieuM12_overgroup_rank_le_eight (by omega)

end

end BooleanQ2.DanusTransitive

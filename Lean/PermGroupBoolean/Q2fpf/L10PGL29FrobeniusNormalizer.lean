import PermGroupBoolean.Q2fpf.L10PGL29ProjectiveCore

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.L10PGL29

noncomputable section

local instance frobNormalizerFintypeF9 : Fintype F9 := Fintype.ofFinite _

private theorem card_F9_probe : Fintype.card F9 = 9 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
  norm_num

private theorem frob_add (x y : F9) : (x + y) ^ 3 = x ^ 3 + y ^ 3 :=
  add_pow_expChar x y 3

private theorem frob_mul (x y : F9) : (x * y) ^ 3 = x ^ 3 * y ^ 3 := by ring

private noncomputable def frobUnit (u : F9ˣ) : F9ˣ :=
  Units.mk0 ((u : F9) ^ 3) (pow_ne_zero 3 u.ne_zero)

private theorem exists_F9_not_zero_one_neg_one :
    ∃ x : F9, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 := by
  classical
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset F9) ⊆ {0, 1, -1} := by
    intro x _
    by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hx1 : x = 1
    · simp [hx1]
    · simp [h x hx0 hx1]
  have hc := Finset.card_le_card hsub
  have hthree : ({0, 1, -1} : Finset F9).card ≤ 3 := by
    calc
      ({0, 1, -1} : Finset F9).card ≤ ({1, -1} : Finset F9).card + 1 :=
        Finset.card_insert_le 0 {1, -1}
      _ ≤ (({-1} : Finset F9).card + 1) + 1 := by
        exact Nat.add_le_add_right (Finset.card_insert_le 1 {-1}) 1
      _ ≤ (((∅ : Finset F9).card + 1) + 1) + 1 := by
        exact Nat.add_le_add_right
          (Nat.add_le_add_right (Finset.card_insert_le (-1) ∅) 1) 1
      _ = 3 := by simp
  rw [Finset.card_univ, card_F9_probe] at hc
  omega

private theorem pgammaL29Frobenius_ne_one : pgammaL29Frobenius ≠ 1 := by
  obtain ⟨x, hx0, hx1, hxneg⟩ := exists_F9_not_zero_one_neg_one
  intro h
  have heval := Equiv.congr_fun h (pgl29LineEquivFin10 (some x))
  have hxpow : x ^ 3 = x := by
    simpa [pgammaL29Frobenius, pgammaL29FrobeniusLine, pgl29Relabel,
      frobeniusF9] using congrArg pgl29LineEquivFin10.symm heval
  have hx2 : x ^ 2 = 1 := by
    apply mul_left_cancel₀ hx0
    calc
      x * x ^ 2 = x ^ 3 := by simp [pow_succ, mul_assoc]
      _ = x := hxpow
      _ = x * 1 := by simp
  rcases (sq_eq_one_iff).mp (by simpa [pow_two] using hx2) with hx | hx
  · exact hx1 hx
  · exact hxneg hx

/-- Frobenius has order two on `P¹(F₉)`. -/
theorem pgammaL29Frobenius_order : orderOf pgammaL29Frobenius = 2 := by
  apply orderOf_eq_prime
  · apply Equiv.ext
    intro z
    let w := pgl29LineEquivFin10.symm z
    have hw : pgl29LineEquivFin10 w = z := by simp [w]
    rw [← hw]
    change pgammaL29Frobenius
      (pgammaL29Frobenius (pgl29LineEquivFin10 w)) = pgl29LineEquivFin10 w
    rcases w with _ | x
    · simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, pgl29Relabel,
        frobeniusF9]
    · simp only [pgammaL29Frobenius, pgammaL29FrobeniusLine, pgl29Relabel,
        frobeniusF9, Equiv.trans_apply, Equiv.symm_apply_apply]
      change pgl29LineEquivFin10 (some ((x ^ 3) ^ 3)) = _
      rw [← pow_mul]
      norm_num
      rw [← card_F9_probe, FiniteField.pow_card]
  · exact pgammaL29Frobenius_ne_one

private theorem frobenius_inv_eq : pgammaL29Frobenius⁻¹ = pgammaL29Frobenius := by
  have hsq : pgammaL29Frobenius * pgammaL29Frobenius = 1 := by
    have h := pow_orderOf_eq_one pgammaL29Frobenius
    rw [pgammaL29Frobenius_order] at h
    simpa [pow_two] using h
  calc
    pgammaL29Frobenius⁻¹ = pgammaL29Frobenius⁻¹ * 1 := by simp
    _ = pgammaL29Frobenius⁻¹ *
        (pgammaL29Frobenius * pgammaL29Frobenius) := by rw [hsq]
    _ = pgammaL29Frobenius := by simp [mul_assoc]

private theorem frobenius_conj_translation (a : F9) :
    pgammaL29Frobenius * pgl29Relabel (pgl29Translation a) *
      pgammaL29Frobenius⁻¹ =
    pgl29Relabel (pgl29Translation (a ^ 3)) := by
  rw [frobenius_inv_eq]
  apply Equiv.ext
  intro i
  let z := pgl29LineEquivFin10.symm i
  have hi : pgl29LineEquivFin10 z = i := by simp [z]
  rw [← hi]
  rcases z with _ | x
  · simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
      pgl29Relabel, pgl29Translation]
  · simp only [Equiv.Perm.mul_apply, pgammaL29Frobenius, pgammaL29FrobeniusLine,
      frobeniusF9, pgl29Relabel, pgl29Translation, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    change pgl29LineEquivFin10 (some (((x ^ 3) + a) ^ 3)) = _
    rw [frob_add]
    congr 2
    rw [← pow_mul]
    norm_num
    rw [← card_F9_probe, FiniteField.pow_card]

private theorem frobenius_conj_dilation (u : F9ˣ) :
    pgammaL29Frobenius * pgl29Relabel (pgl29Dilation u) *
      pgammaL29Frobenius⁻¹ =
    pgl29Relabel (pgl29Dilation (frobUnit u)) := by
  rw [frobenius_inv_eq]
  apply Equiv.ext
  intro i
  let z := pgl29LineEquivFin10.symm i
  have hi : pgl29LineEquivFin10 z = i := by simp [z]
  rw [← hi]
  rcases z with _ | x
  · simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
      pgl29Relabel, pgl29Dilation]
  · simp only [Equiv.Perm.mul_apply, pgammaL29Frobenius, pgammaL29FrobeniusLine,
      frobeniusF9, pgl29Relabel, pgl29Dilation, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    change pgl29LineEquivFin10 (some ((((u : F9) * (x ^ 3)) ^ 3))) = _
    rw [frob_mul]
    congr 2
    rw [← pow_mul]
    norm_num
    rw [← card_F9_probe, FiniteField.pow_card]
    simp [frobUnit]

private theorem frobenius_conj_inversion :
    pgammaL29Frobenius * pgl29Relabel pgl29Inversion *
      pgammaL29Frobenius⁻¹ = pgl29Relabel pgl29Inversion := by
  rw [frobenius_inv_eq]
  apply Equiv.ext
  intro i
  let z := pgl29LineEquivFin10.symm i
  have hi : pgl29LineEquivFin10 z = i := by simp [z]
  rw [← hi]
  rcases z with _ | x
  · simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
      pgl29Relabel]
  · by_cases hx : x = 0
    · subst x
      simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
        pgl29Relabel]
    · have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
      simp only [Equiv.Perm.mul_apply, pgammaL29Frobenius, pgammaL29FrobeniusLine,
        frobeniusF9, pgl29Relabel, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.optionCongr_apply, Option.map_some, Equiv.coe_fn_mk]
      rw [pgl29Inversion_some_of_ne_zero _ hx3, pgl29Inversion_some_of_ne_zero _ hx]
      change pgl29LineEquivFin10
          (some (((x ^ 3)⁻¹) ^ 3)) = pgl29LineEquivFin10 (some x⁻¹)
      rw [← inv_pow, ← pow_mul]
      norm_num
      rw [← card_F9_probe, FiniteField.pow_card]

private theorem frobenius_conj_mem (g : Equiv.Perm (Fin 10))
    (hg : g ∈ PGL29Natural) :
    pgammaL29Frobenius * g * pgammaL29Frobenius⁻¹ ∈ PGL29Natural := by
  apply Subgroup.closure_induction (p := fun g _ =>
    pgammaL29Frobenius * g * pgammaL29Frobenius⁻¹ ∈ PGL29Natural) _ _ _ _ hg
  · intro g hg
    rcases hg with (⟨a, rfl⟩ | ⟨u, rfl⟩) | hg
    · rw [frobenius_conj_translation]
      exact PGL29Natural_translation_mem _
    · rw [frobenius_conj_dilation]
      exact PGL29Natural_dilation_mem _
    · rw [Set.mem_singleton_iff.mp hg, frobenius_conj_inversion]
      exact PGL29Natural_inversion_mem
  · simp
  · intro a b _ _ ha hb
    simpa [mul_assoc] using PGL29Natural.mul_mem ha hb
  · intro a _ ha
    simpa [mul_assoc] using PGL29Natural.inv_mem ha

/-- Field Frobenius normalizes the same-ground fractional-linear subgroup. -/
theorem pgammaL29Frobenius_mem_PGL29Natural_normalizer :
    pgammaL29Frobenius ∈ PGL29Natural.normalizer := by
  have hsq : pgammaL29Frobenius * pgammaL29Frobenius = 1 := by
    have h := pow_orderOf_eq_one pgammaL29Frobenius
    rw [pgammaL29Frobenius_order] at h
    simpa [pow_two] using h
  have hconj (g : Equiv.Perm (Fin 10)) :
      pgammaL29Frobenius *
          (pgammaL29Frobenius * g * pgammaL29Frobenius⁻¹) *
          pgammaL29Frobenius⁻¹ = g := by
    rw [frobenius_inv_eq]
    calc
      pgammaL29Frobenius *
          (pgammaL29Frobenius * g * pgammaL29Frobenius) *
          pgammaL29Frobenius =
          (pgammaL29Frobenius * pgammaL29Frobenius) * g *
            (pgammaL29Frobenius * pgammaL29Frobenius) := by group
      _ = g := by rw [hsq]; simp
  rw [Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · exact frobenius_conj_mem g
  · intro hg
    have h := frobenius_conj_mem
      (pgammaL29Frobenius * g * pgammaL29Frobenius⁻¹) hg
    rw [hconj] at h
    exact h

end

end L10PGL29

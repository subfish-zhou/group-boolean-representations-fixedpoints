import PermGroupBoolean.Q2fpf.CommonPunctureTransform
import PermGroupBoolean.Q2fpf.ProtectedRelationSealOverlay

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

namespace ComplementPayloadExchange
variable {n : ℕ}

noncomputable def repair (t : BoolSeq n → BoolSeq n) (A : BoolSeq n) : BoolSeq n :=
  if t A = BoolSeq.zero then t A.complement
  else if t A.complement = BoolSeq.zero then A.complement
  else t A

private theorem comp_act (A : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (A.rightAct σ).complement = A.complement.rightAct σ := rfl

private theorem zero_act (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero := rfl

private theorem zero_iff {t : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym t) (A : BoolSeq n) :
    t (A.rightAct σ) = BoolSeq.zero ↔ t A = BoolSeq.zero := by
  rw [hσ A]
  exact rightAct_eq_zero_iff (t A) σ

theorem sym_le_repair (t : BoolSeq n → BoolSeq n) : Sym t ≤ Sym (repair t) := by
  intro σ hσ A
  have hz := zero_iff hσ A
  have hc := zero_iff hσ A.complement
  by_cases hA : t A = BoolSeq.zero
  · have hA' := hz.mpr hA
    simp [repair, hA, hA', comp_act, hσ A.complement]
  · have hA' : t (A.rightAct σ) ≠ BoolSeq.zero := mt hz.mp hA
    by_cases hC : t A.complement = BoolSeq.zero
    · have hC' := hc.mpr hC
      simp [repair, hA, hA', hC, comp_act, hC']
    · have hC' : t (A.complement.rightAct σ) ≠ BoolSeq.zero := mt hc.mp hC
      simp only [repair, if_neg hA, if_neg hA', comp_act, if_neg hC, if_neg hC']
      exact hσ A

private theorem zero_comp_ne {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hk : k ≠ n - k) {A : BoolSeq n} (hA : t A = BoolSeq.zero) :
    t A.complement ≠ BoolSeq.zero := by
  intro hC
  have h1 := hzero A hA
  have h2 := hzero A.complement hC
  rw [lambda_card_complement, h1] at h2
  exact hk h2.symm

theorem repair_nowhereZero {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hk : k ≠ n - k) (hkpos : 0 < k) :
    ∀ A, repair t A ≠ BoolSeq.zero := by
  intro A
  by_cases hA : t A = BoolSeq.zero
  · simpa [repair, hA] using zero_comp_ne hzero hk hA
  · by_cases hC : t A.complement = BoolSeq.zero
    · have hcard := hzero A.complement hC
      have hne : A.complement ≠ BoolSeq.zero := by
        intro heq
        have hz := (lambda_card_eq_zero_iff A.complement).mpr heq
        omega
      simp [repair, hA, hC, hne]
    · simp [repair, hA, hC]

/-- A raw complement-output exclusion on untouched companion-rank rows; no symmetry or decoder
    is assumed. Existing nonzero companion payload can be arbitrary. -/
theorem companion_visible {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hk : k ≠ n - k)
    (hsep : ∀ A, A.lambda.card = n - k →
      t A.complement ≠ BoolSeq.zero → t A ≠ A.complement)
    (A : BoolSeq n) :
    t A.complement = BoolSeq.zero ↔
      A.lambda.card = n - k ∧ repair t A = A.complement := by
  constructor
  · intro hC
    have hA : t A ≠ BoolSeq.zero := by
      simpa using zero_comp_ne hzero hk hC
    have hcard := hzero A.complement hC
    have hcardA := lambda_card_complement A.complement
    simp only [BoolSeq.complement_complement] at hcardA
    rw [hcard] at hcardA
    exact ⟨hcardA, by simp [repair, hA, hC]⟩
  · rintro ⟨hcard,hout⟩
    by_contra hC
    have hA : t A ≠ BoolSeq.zero := by
      intro h
      exact hk ((hzero A h).symm.trans hcard)
    have hnot := hsep A hcard hC
    exact hnot (by simpa [repair, hA, hC] using hout)

theorem sym_repair_eq {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hk : k ≠ n - k)
    (hsep : ∀ A, A.lambda.card = n - k →
      t A.complement ≠ BoolSeq.zero → t A ≠ A.complement) :
    Sym (repair t) = Sym t := by
  apply le_antisymm _ (sym_le_repair t)
  intro σ hσ
  have hCiff (A : BoolSeq n) :
      t (A.rightAct σ).complement = BoolSeq.zero ↔ t A.complement = BoolSeq.zero := by
    rw [companion_visible hzero hk hsep, companion_visible hzero hk hsep]
    rw [lambda_card_rightAct, hσ A, comp_act]
    have hinj : Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
      intro x y hxy
      funext i
      simpa [BoolSeq.rightAct] using congrFun hxy (σ.symm i)
    rw [hinj.eq_iff]
  have hZiff (A : BoolSeq n) :
      t (A.rightAct σ) = BoolSeq.zero ↔ t A = BoolSeq.zero := by
    simpa only [comp_act, BoolSeq.complement_complement] using hCiff A.complement
  intro A
  by_cases hA : t A = BoolSeq.zero
  · rw [(hZiff A).mpr hA, hA, zero_act]
  · have hA' : t (A.rightAct σ) ≠ BoolSeq.zero := mt (hZiff A).mp hA
    by_cases hC : t A.complement = BoolSeq.zero
    · have hC' := (hCiff A).mpr hC
      have h := hσ A.complement
      have hC'' : t (A.complement.rightAct σ) = BoolSeq.zero := by
        simpa only [comp_act] using hC'
      simpa [repair, hC, hC'', comp_act] using h
    · have hC' : t (A.rightAct σ).complement ≠ BoolSeq.zero := mt (hCiff A).mp hC
      have h := hσ A
      simpa [repair, hA, hA', hC, hC'] using h

theorem exact_fpf {t : BoolSeq n → BoolSeq n} {k : ℕ}
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k)
    (hk : k ≠ n - k) (hkpos : 0 < k)
    (hsep : ∀ A, A.lambda.card = n - k →
      t A.complement ≠ BoolSeq.zero → t A ≠ A.complement) :
    Sym (commonPunctureTransform (repair t)) = Sym t ∧
      FixedPointFree (commonPunctureTransform (repair t)) := by
  constructor
  · rw [Sym_commonPunctureTransform, sym_repair_eq hzero hk hsep]
  · exact (fixedPointFree_commonPunctureTransform_iff _).mpr
      (repair_nowhereZero hzero hk hkpos)

#print axioms exact_fpf
end ComplementPayloadExchange

import PermGroupBoolean.Next.MiddleRepairStep

namespace MiddleThree
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf LayerRepair W
variable {n m : ℕ}

theorem exists_pair_repair (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧
      (∀ A : RankSource n m, Safe (graph u A)) ∧
      (∀ A, A.lambda.card ≠ m → u A = t A) := by
  classical
  have aux : ∀ d : ℕ, ∀ t : BoolSeq n → BoolSeq n,
      (badRoots m t).card = d →
      Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3 →
      ∃ u : BoolSeq n → BoolSeq n,
        Sym u = Sym t ∧
        (∀ A : RankSource n m, Safe (graph u A)) ∧
        (∀ A, A.lambda.card ≠ m → u A = t A) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro t hd hb
      by_cases hsafe : ∀ A : RankSource n m, Safe (graph t A)
      · exact ⟨t, rfl, hsafe, fun _ _ => rfl⟩
      · obtain ⟨A0, hbad⟩ := Classical.not_forall.mp hsafe
        obtain ⟨v, hvSym, hvout, hvlt⟩ :=
          exists_repair_step hn hm t hb A0 hbad
        have hvbound : Fintype.card (FoldedSourceOrbit (Sym v) m) ≤ 3 := by
          rw [hvSym]
          exact hb
        rw [hd] at hvlt
        obtain ⟨u, huSym, husafe, huout⟩ :=
          ih (badRoots m v).card hvlt v rfl hvbound
        exact ⟨u, huSym.trans hvSym, husafe,
          fun A hA => (huout A hA).trans (hvout A hA)⟩
  exact aux (badRoots m t).card t rfl hbound

/-- Complete middle-layer exact repair; arbitrary zeros outside the middle are allowed. -/
theorem exists_middleOrbitRepair (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧
      (∀ A, A.lambda.card = m → u A ≠ BoolSeq.zero) ∧
      (∀ A, A.lambda.card ≠ m → u A = t A) := by
  obtain ⟨u, huSym, husafe, huout⟩ := exists_pair_repair hn hm t hbound
  exact ⟨u, huSym, fun A hA => (husafe ⟨A, hA⟩).1, huout⟩

theorem exists_middleOrbitRepair_nowhereZero (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3)
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = m) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧ (∀ A, u A ≠ BoolSeq.zero) ∧
      (∀ A, A.lambda.card ≠ m → u A = t A) := by
  obtain ⟨u, huSym, hunz, huout⟩ := exists_middleOrbitRepair hn hm t hbound
  refine ⟨u, huSym, ?_, huout⟩
  intro A
  by_cases hA : A.lambda.card = m
  · exact hunz A hA
  · rw [huout A hA]
    exact fun hz => hA (hzero A hz)

theorem exists_middleOrbitRepair_fpf (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3)
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = m) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym t ∧ FixedPointFree h := by
  obtain ⟨u, huSym, hunz, _⟩ :=
    exists_middleOrbitRepair_nowhereZero hn hm t hbound hzero
  exact ⟨commonPunctureTransform u, (Sym_commonPunctureTransform u).trans huSym,
    (fixedPointFree_commonPunctureTransform_iff u).mpr hunz⟩

noncomputable def middleRepair (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3) :
    BoolSeq n → BoolSeq n :=
  Classical.choose (exists_middleOrbitRepair hn hm t hbound)

theorem middleRepair_spec (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3) :
    Sym (middleRepair hn hm t hbound) = Sym t ∧
      (∀ A, A.lambda.card = m → middleRepair hn hm t hbound A ≠ BoolSeq.zero) ∧
      (∀ A, A.lambda.card ≠ m → middleRepair hn hm t hbound A = t A) :=
  Classical.choose_spec (exists_middleOrbitRepair hn hm t hbound)

noncomputable def middleFPF (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3) :
    BoolSeq n → BoolSeq n :=
  commonPunctureTransform (middleRepair hn hm t hbound)

theorem middleFPF_spec (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3)
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = m) :
    Sym (middleFPF hn hm t hbound) = Sym t ∧ FixedPointFree (middleFPF hn hm t hbound) := by
  obtain ⟨hsym, hnz, hout⟩ := middleRepair_spec hn hm t hbound
  refine ⟨(Sym_commonPunctureTransform _).trans hsym, ?_⟩
  apply (fixedPointFree_commonPunctureTransform_iff _).mpr
  intro A
  by_cases hA : A.lambda.card = m
  · exact hnz A hA
  · rw [hout A hA]
    exact fun hz => hA (hzero A hz)

end MiddleThree

import PermGroupBoolean.Next.NineOrbitRepair
import PermGroupBoolean.Next.MiddleOrbitRepair

namespace AllLayer
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

variable {n : ℕ}

/-- All zero sources in the full Boolean domain, not a quotient or a single rank. -/
noncomputable def zeroSources (t : BoolSeq n → BoolSeq n) : Finset (BoolSeq n) := by
  classical
  exact Finset.univ.filter (fun A => t A = BoolSeq.zero)

theorem mem_zeroSources (t : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    A ∈ zeroSources t ↔ t A = BoolSeq.zero := by
  classical
  simp only [zeroSources, Finset.mem_filter, Finset.mem_univ, true_and]

def InteriorZeros (t : BoolSeq n → BoolSeq n) : Prop :=
  ∀ A, t A = BoolSeq.zero → 2 ≤ A.lambda.card ∧ 2 ≤ A.complement.lambda.card

theorem InteriorZeros.mono {t u : BoolSeq n → BoolSeq n}
    (ht : InteriorZeros t) (hsub : zeroSources u ⊆ zeroSources t) :
    InteriorZeros u := by
  intro A hA
  exact ht A ((mem_zeroSources t A).mp (hsub ((mem_zeroSources u A).mpr hA)))

theorem zeroSources_subset_of_repair
    (t u : BoolSeq n → BoolSeq n) (P : BoolSeq n → Prop)
    (hnz : ∀ A, P A → u A ≠ BoolSeq.zero)
    (hout : ∀ A, ¬ P A → u A = t A) :
    zeroSources u ⊆ zeroSources t := by
  classical
  intro A hA
  have hz := (mem_zeroSources u A).mp hA
  apply (mem_zeroSources t A).mpr
  by_cases hP : P A
  · exact False.elim (hnz A hP hz)
  · rwa [hout A hP] at hz

theorem zeroSources_ssubset_of_repair
    (t u : BoolSeq n → BoolSeq n) (P : BoolSeq n → Prop)
    (hnz : ∀ A, P A → u A ≠ BoolSeq.zero)
    (hout : ∀ A, ¬ P A → u A = t A)
    (A0 : BoolSeq n) (hzero : t A0 = BoolSeq.zero) (hP : P A0) :
    zeroSources u ⊂ zeroSources t := by
  refine ⟨zeroSources_subset_of_repair t u P hnz hout, ?_⟩
  intro hback
  exact hnz A0 hP ((mem_zeroSources u A0).mp
    (hback ((mem_zeroSources t A0).mpr hzero)))

theorem zeroSources_card_lt {t u : BoolSeq n → BoolSeq n}
    (hsub : zeroSources u ⊂ zeroSources t) :
    (zeroSources u).card < (zeroSources t).card :=
  Finset.card_lt_card hsub

/-- Repair one occupied interior rank (and its companion, if distinct).
    The two repairers and the strict decrease are proved, not supplied as parameters. -/
theorem exists_zeroSources_repair (t : BoolSeq n → BoolSeq n)
    (ht : InteriorZeros t)
    (hnine : ∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
      Fintype.card (LayerRepair.SourceOrbit (Sym t) k) ≤ 9)
    (hthree : ∀ m, n = 2 * m → 2 ≤ m →
      Fintype.card (MiddleThree.FoldedSourceOrbit (Sym t) m) ≤ 3)
    (A0 : BoolSeq n) (hzero : t A0 = BoolSeq.zero) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧ zeroSources u ⊂ zeroSources t := by
  obtain ⟨hi, ho⟩ := ht A0 hzero
  rw [lambda_card_complement] at ho
  have hle : A0.lambda.card ≤ n := by
    simpa using Finset.card_le_univ A0.lambda
  by_cases hk : A0.lambda.card ≠ n - A0.lambda.card
  · obtain ⟨u, hsym, hnz, hout⟩ :=
      LayerRepair.exists_nineOrbitRepair (by omega) (by omega) hk t
        (hnine A0.lambda.card hi ho hk)
    refine ⟨u, hsym, zeroSources_ssubset_of_repair t u
      (fun A => A.lambda.card = A0.lambda.card ∨
        A.lambda.card = n - A0.lambda.card) hnz ?_ A0 hzero (Or.inl rfl)⟩
    intro A hA
    exact hout A (fun h => hA (Or.inl h)) (fun h => hA (Or.inr h))
  · have hmiddle : n = 2 * A0.lambda.card := by omega
    obtain ⟨u, hsym, hnz, hout⟩ :=
      MiddleThree.exists_middleOrbitRepair hmiddle (by omega) t
        (hthree A0.lambda.card hmiddle hi)
    exact ⟨u, hsym, zeroSources_ssubset_of_repair t u
      (fun A => A.lambda.card = A0.lambda.card) hnz hout A0 hzero rfl⟩

/-- Strong induction on the number of zero sources in the full Boolean domain. -/
theorem exists_nowhereZero_of_interior (t : BoolSeq n → BoolSeq n)
    (ht : InteriorZeros t)
    (hnine : ∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
      Fintype.card (LayerRepair.SourceOrbit (Sym t) k) ≤ 9)
    (hthree : ∀ m, n = 2 * m → 2 ≤ m →
      Fintype.card (MiddleThree.FoldedSourceOrbit (Sym t) m) ≤ 3) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧ ∀ A, u A ≠ BoolSeq.zero := by
  classical
  have aux : ∀ d : ℕ, ∀ t : BoolSeq n → BoolSeq n,
      (zeroSources t).card = d → InteriorZeros t →
      (∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
        Fintype.card (LayerRepair.SourceOrbit (Sym t) k) ≤ 9) →
      (∀ m, n = 2 * m → 2 ≤ m →
        Fintype.card (MiddleThree.FoldedSourceOrbit (Sym t) m) ≤ 3) →
      ∃ u : BoolSeq n → BoolSeq n,
        Sym u = Sym t ∧ ∀ A, u A ≠ BoolSeq.zero := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro t hd ht hnine hthree
      by_cases hnz : ∀ A, t A ≠ BoolSeq.zero
      · exact ⟨t, rfl, hnz⟩
      · obtain ⟨A0, hzero⟩ := Classical.not_forall.mp hnz
        have hz : t A0 = BoolSeq.zero := Classical.not_not.mp hzero
        obtain ⟨v, hvSym, hvsub⟩ :=
          exists_zeroSources_repair t ht hnine hthree A0 hz
        have hvlt := zeroSources_card_lt hvsub
        rw [hd] at hvlt
        have hvnine : ∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
            Fintype.card (LayerRepair.SourceOrbit (Sym v) k) ≤ 9 := by
          rw [hvSym]
          exact hnine
        have hvthree : ∀ m, n = 2 * m → 2 ≤ m →
            Fintype.card (MiddleThree.FoldedSourceOrbit (Sym v) m) ≤ 3 := by
          rw [hvSym]
          exact hthree
        obtain ⟨u, huSym, hunz⟩ :=
          ih (zeroSources v).card hvlt v rfl (ht.mono hvsub.1) hvnine hvthree
        exact ⟨u, huSym.trans hvSym, hunz⟩
  exact aux (zeroSources t).card t rfl ht hnine hthree

end AllLayer

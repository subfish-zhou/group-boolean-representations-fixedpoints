import PermGroupBoolean.Next.NineRepairStep

namespace LayerRepair
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open Triple

variable {n k : ℕ}

/-- Strong induction repairs all oriented source pairs, with no restriction on other layers. -/
theorem exists_pair_repair (hkpos : 0 < k) (hklt : k < n) (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (SourceOrbit (Sym t) k) ≤ 9) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧
      (∀ A : RankSource n k, Safe (graph u A)) ∧
      (∀ A, A.lambda.card ≠ k → A.lambda.card ≠ n - k → u A = t A) := by
  classical
  have aux : ∀ m : ℕ, ∀ t : BoolSeq n → BoolSeq n,
      (badRoots k t).card = m →
      Fintype.card (SourceOrbit (Sym t) k) ≤ 9 →
      ∃ u : BoolSeq n → BoolSeq n,
        Sym u = Sym t ∧
        (∀ A : RankSource n k, Safe (graph u A)) ∧
        (∀ A, A.lambda.card ≠ k → A.lambda.card ≠ n - k → u A = t A) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t hm hb
      by_cases hsafe : ∀ A : RankSource n k, Safe (graph t A)
      · exact ⟨t, rfl, hsafe, fun _ _ _ => rfl⟩
      · obtain ⟨A0, hbad⟩ := Classical.not_forall.mp hsafe
        obtain ⟨v, hvSym, hvout, hvlt⟩ :=
          exists_repair_step hkpos hklt hk t hb A0 hbad
        have hvbound : Fintype.card (SourceOrbit (Sym v) k) ≤ 9 := by
          rw [hvSym]
          exact hb
        rw [hm] at hvlt
        obtain ⟨u, huSym, husafe, huout⟩ :=
          ih (badRoots k v).card hvlt v rfl hvbound
        exact ⟨u, huSym.trans hvSym, husafe,
          fun A hA hC => (huout A hA hC).trans (hvout A hA hC)⟩
  exact aux (badRoots k t).card t rfl hbound

/-- Complete nine-source-orbit repair on both complementary ranks. -/
theorem exists_nineOrbitRepair (hkpos : 0 < k) (hklt : k < n) (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (SourceOrbit (Sym t) k) ≤ 9) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧
      (∀ A, A.lambda.card = k ∨ A.lambda.card = n - k → u A ≠ BoolSeq.zero) ∧
      (∀ A, A.lambda.card ≠ k → A.lambda.card ≠ n - k → u A = t A) := by
  obtain ⟨u, huSym, husafe, huout⟩ := exists_pair_repair hkpos hklt hk t hbound
  refine ⟨u, huSym, ?_, huout⟩
  intro A hA
  rcases hA with hA | hA
  · exact (husafe ⟨A, hA⟩).1
  · have hC : A.complement.lambda.card = k := by
      rw [lambda_card_complement, hA]
      omega
    simpa only [graph, BoolSeq.complement_complement] using (husafe ⟨A.complement, hC⟩).2

/-- If every original zero lies in the two repaired layers, the repaired map is nowhere zero. -/
theorem exists_nineOrbitRepair_nowhereZero
    (hkpos : 0 < k) (hklt : k < n) (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (SourceOrbit (Sym t) k) ≤ 9)
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k ∨ A.lambda.card = n - k) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧
      (∀ A, u A ≠ BoolSeq.zero) ∧
      (∀ A, A.lambda.card ≠ k → A.lambda.card ≠ n - k → u A = t A) := by
  obtain ⟨u, huSym, hunz, huout⟩ := exists_nineOrbitRepair hkpos hklt hk t hbound
  refine ⟨u, huSym, ?_, huout⟩
  intro A
  by_cases hA : A.lambda.card = k
  · exact hunz A (Or.inl hA)
  · by_cases hC : A.lambda.card = n - k
    · exact hunz A (Or.inr hC)
    · rw [huout A hA hC]
      intro hz
      exact (hzero A hz).elim hA hC

/-- The endpoint is an actual Boolean-domain function, not a selector or codec consumer. -/
theorem exists_nineOrbitRepair_fpf
    (hkpos : 0 < k) (hklt : k < n) (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (SourceOrbit (Sym t) k) ≤ 9)
    (hzero : ∀ A, t A = BoolSeq.zero → A.lambda.card = k ∨ A.lambda.card = n - k) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym t ∧ FixedPointFree h := by
  obtain ⟨u, huSym, hunz, _⟩ :=
    exists_nineOrbitRepair_nowhereZero hkpos hklt hk t hbound hzero
  exact ⟨commonPunctureTransform u, (Sym_commonPunctureTransform u).trans huSym,
    (fixedPointFree_commonPunctureTransform_iff u).mpr hunz⟩

#check option_slot_card
#check @occupied_palette_injection
#check @ten_source_orbits_of_occupied_palette
#check @exists_fresh_palette
#check @exists_safe_fresh
#check @Triple.orbitSwap
#check @Triple.orbitSwap_natural
#check @Triple.orbitSwap_root
#check @Triple.orbitSwap_involutive
#check @swapLift_involutive
#check @sym_swapLift
#check @swapLift_badRoots_ssubset
#check @swapLift_strict_decrease
#check @exists_repair_step
#check @exists_pair_repair
#check @exists_nineOrbitRepair
#check @exists_nineOrbitRepair_nowhereZero
#check @exists_nineOrbitRepair_fpf

#print axioms option_slot_card
#print axioms occupied_palette_injection
#print axioms ten_source_orbits_of_occupied_palette
#print axioms exists_fresh_palette
#print axioms exists_safe_fresh
#print axioms Triple.orbitSwap
#print axioms Triple.orbitSwap_natural
#print axioms Triple.orbitSwap_root
#print axioms Triple.orbitSwap_involutive
#print axioms swapLift_involutive
#print axioms sym_swapLift
#print axioms swapLift_badRoots_ssubset
#print axioms swapLift_strict_decrease
#print axioms exists_repair_step
#print axioms exists_pair_repair
#print axioms exists_nineOrbitRepair
#print axioms exists_nineOrbitRepair_nowhereZero
#print axioms exists_nineOrbitRepair_fpf

end LayerRepair

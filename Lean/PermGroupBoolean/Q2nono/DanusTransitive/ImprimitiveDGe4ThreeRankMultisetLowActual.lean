import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4ThreeRankMultisetLow

/-! Actual NoNo assembly for a repeated bank plus a disjoint structural supplement. -/
open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

noncomputable def dGe4CombinedRankToMultiset {d : Nat} {X : Type}
    (hd : 2≤d) (extra : X → DGe4ThreeRankMultisetIndex d) :
    DGe4RepeatedRankGood d hd ⊕ X → DGe4ThreeRankMultisetIndex d
  | Sum.inl t => dGe4RepeatedRankGoodToMultiset hd t
  | Sum.inr t => extra t

theorem dGe4CombinedRankToMultiset_injective {d : Nat} {X : Type}
    (hd : 2≤d) (extra : X → DGe4ThreeRankMultisetIndex d)
    (he : Function.Injective extra)
    (hdis : ∀ x y, dGe4RepeatedRankGoodToMultiset hd x ≠ extra y) :
    Function.Injective (dGe4CombinedRankToMultiset hd extra) := by
  intro x y h
  rcases x with x|x <;> rcases y with y|y
  · exact congrArg Sum.inl (dGe4RepeatedRankGoodToMultiset_injective hd h)
  · exact (hdis x y h).elim
  · exact (hdis y x h.symm).elim
  · exact congrArg Sum.inr (he h)

noncomputable def dGe4CombinedProfileIndex {d n : Nat} {X : Type}
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=3) (hd : 2≤d)
    (extra : X → DGe4ThreeRankMultisetIndex d)
    (t : DGe4RepeatedRankGood d hd ⊕ X) : DGe4ProfileIndex G himp d :=
  dGe4ThreeRankMultisetProfileIndex G himp hs d
    (dGe4CombinedRankToMultiset hd extra t)

theorem dGe4CombinedProfileIndex_injective {d n : Nat} {X : Type}
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=3) (hd : 2≤d)
    (extra : X → DGe4ThreeRankMultisetIndex d)
    (he : Function.Injective extra)
    (hdis : ∀ x y, dGe4RepeatedRankGoodToMultiset hd x ≠ extra y) :
    Function.Injective (dGe4CombinedProfileIndex G himp hs hd extra) := by
  intro x y h
  apply dGe4CombinedRankToMultiset_injective hd extra he hdis
  exact dGe4ThreeRankMultisetProfileIndex_injective G himp hs d h

/-- Generic omission from a combined multiplicity-aware bank. -/
theorem exists_combinedProfileIndex_not_mem {d n : Nat} {X : Type} [Fintype X]
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd4 : 4≤d) (extra : X → DGe4ThreeRankMultisetIndex d)
    (he : Function.Injective extra)
    (hdis : ∀ (x : DGe4RepeatedRankGood d (by omega)) (y : X),
      dGe4RepeatedRankGoodToMultiset (by omega) x ≠ extra y)
    (hnondeg : ∀ t : DGe4RepeatedRankGood d (by omega) ⊕ X,
      let u := dGe4CombinedRankToMultiset (by omega) extra t
      d*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
        (d-1)*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1))
    (hcard : 6*d-3 < Fintype.card (DGe4RepeatedRankGood d (by omega) ⊕ X))
    (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card≤2*d*blockCount G himp-3) :
    ∃ t : DGe4RepeatedRankGood d (by omega) ⊕ X,
      dGe4CombinedProfileIndex G himp hs (by omega) extra t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4CombinedProfileIndex G himp hs (by omega) extra t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4CombinedProfileIndex G himp hs (by omega) extra t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hbudget : S.card < Fintype.card (DGe4RepeatedRankGood d (by omega) ⊕ X) := by
    rw [hs] at hS
    have heq : 2*d*3=6*d := by ring
    rw [heq] at hS
    exact hS.trans_lt hcard
  obtain ⟨t,ht⟩ : ∃ t : DGe4RepeatedRankGood d (by omega) ⊕ X,
      dGe4CombinedProfileIndex G himp hs (by omega) extra t ∉ S := by
    by_contra h
    push_neg at h
    let f : (DGe4RepeatedRankGood d (by omega) ⊕ X) → S := fun t =>
      ⟨dGe4CombinedProfileIndex G himp hs (by omega) extra t,h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4CombinedProfileIndex_injective G himp hs (by omega) extra he hdis
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe] at hc
    omega
  let u := dGe4CombinedRankToMultiset (by omega : 2≤d) extra t
  exact ⟨t,ht,
    indexedDGe4Profile_threeRankMultiset_nonempty G himp hdcard hs u,
    indexedDGe4Profile_threeRankMultiset_stabilizer_le G himp hdcard hd4 hs u
      (hnondeg t)⟩

/-- Exact-FPF actual terminal from any sufficiently large combined bank. -/
theorem imprimitive_dGe4_threeBlocks_combined_noNo_of_exact_fpf_base
    {d n : Nat} {X : Type} [Fintype X]
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd4 : 4≤d) (extra : X → DGe4ThreeRankMultisetIndex d)
    (he : Function.Injective extra)
    (hdis : ∀ (x : DGe4RepeatedRankGood d (by omega)) (y : X),
      dGe4RepeatedRankGoodToMultiset (by omega) x ≠ extra y)
    (hnondeg : ∀ t : DGe4RepeatedRankGood d (by omega) ⊕ X,
      let u := dGe4CombinedRankToMultiset (by omega) extra t
      d*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
        (d-1)*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1))
    (hcard : 6*d-3 < Fintype.card (DGe4RepeatedRankGood d (by omega) ⊕ X))
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hdcard hd4 base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ := exists_combinedProfileIndex_not_mem
    G himp hdcard hs hd4 extra he hdis hnondeg hcard S hS
  let u := dGe4CombinedProfileIndex G himp hs (by omega) extra t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  have hqG : IsGMap G q := dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  have hfix : ∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d u :=
    fun x => dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x
  have hSymLe : Sym q≤G := by
    intro τ hτq
    have hτFix : τ∈relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [←hfix (x.rightAct τ),←hfix x]
      exact h x
    have hτW : τ∈blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply htS
      simpa [u,heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q=G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q,hSym,?_⟩
  constructor
  · obtain ⟨x,hx⟩ := htNonempty
    exact ⟨x,(hfix x).2 hx⟩
  · intro x hx
    have hxP := (hfix x).1 hx
    exact indexedDGe4Profile_threeRankMultiset_every_row_moved G himp hdcard hs
      (dGe4CombinedRankToMultiset (by omega) extra t) x hxP |>.imp
        (fun σ h => ⟨by simpa [hSym] using h.1,h.2.1,h.2.2⟩)

/-- Representable wrapper for the combined-bank terminal. -/
theorem imprimitive_dGe4_threeBlocks_combined_noNo_HB
    {d n : Nat} {X : Type} [Fintype X]
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd4 : 4≤d) (extra : X → DGe4ThreeRankMultisetIndex d)
    (he : Function.Injective extra)
    (hdis : ∀ (x : DGe4RepeatedRankGood d (by omega)) (y : X),
      dGe4RepeatedRankGoodToMultiset (by omega) x ≠ extra y)
    (hnondeg : ∀ t : DGe4RepeatedRankGood d (by omega) ⊕ X,
      let u := dGe4CombinedRankToMultiset (by omega) extra t
      d*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
        (d-1)*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1))
    (hcard : 6*d-3 < Fintype.card (DGe4RepeatedRankGood d (by omega) ⊕ X))
    (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_threeBlocks_combined_noNo_of_exact_fpf_base
      HB G himp hdcard hs hd4 extra he hdis hnondeg hcard base hexact hfpf
  · exact hNoNo

/-- Actual three-block terminal in block degree six. -/
theorem imprimitive_dGe4_threeBlocks_multisetLow_six_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=6) (hs : blockCount G himp=3)
    (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  apply imprimitive_dGe4_threeBlocks_combined_noNo_HB HB G himp hdcard hs
    (by omega) (dGe4StrictRankToMultiset (by omega))
    (dGe4StrictRankToMultiset_injective (by omega))
    (repeated_ne_strict (by omega))
  · intro t
    rcases t with t | t
    · exact dGe4RepeatedRankGoodToMultiset_nondegenerate (by omega) t
    · exact dGe4StrictRankToMultiset_nondegenerate_low (Or.inl rfl) t
  · simp
  · exact _hne
  · exact hrep

/-- Actual three-block terminal in block degree seven. -/
theorem imprimitive_dGe4_threeBlocks_multisetLow_seven_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=7) (hs : blockCount G himp=3)
    (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  apply imprimitive_dGe4_threeBlocks_combined_noNo_HB HB G himp hdcard hs
    (by omega) (dGe4StrictRankToMultiset (by omega))
    (dGe4StrictRankToMultiset_injective (by omega))
    (repeated_ne_strict (by omega))
  · intro t
    rcases t with t | t
    · exact dGe4RepeatedRankGoodToMultiset_nondegenerate (by omega) t
    · exact dGe4StrictRankToMultiset_nondegenerate_low (Or.inr (Or.inl rfl)) t
  · simp only [Fintype.card_sum, card_DGe4StrictRankIndex_seven]
    have h := card_DGe4RepeatedRankGood_ge (d:=7) (by omega)
    omega
  · exact _hne
  · exact hrep

/-- Actual three-block terminal in block degree eight. -/
theorem imprimitive_dGe4_threeBlocks_multisetLow_eight_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=8) (hs : blockCount G himp=3)
    (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  apply imprimitive_dGe4_threeBlocks_combined_noNo_HB HB G himp hdcard hs
    (by omega) (dGe4StrictRankToMultiset (by omega))
    (dGe4StrictRankToMultiset_injective (by omega))
    (repeated_ne_strict (by omega))
  · intro t
    rcases t with t | t
    · exact dGe4RepeatedRankGoodToMultiset_nondegenerate (by omega) t
    · exact dGe4StrictRankToMultiset_nondegenerate_low (Or.inr (Or.inr rfl)) t
  · simp only [Fintype.card_sum, card_DGe4StrictRankIndex_eight]
    have h := card_DGe4RepeatedRankGood_ge (d:=8) (by omega)
    omega
  · exact _hne
  · exact hrep

/-- Actual three-block terminal in block degree nine. -/
theorem imprimitive_dGe4_threeBlocks_multisetLow_nine_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=9) (hs : blockCount G himp=3)
    (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  apply imprimitive_dGe4_threeBlocks_combined_noNo_HB HB G himp hdcard hs
    (by omega) dGe4NineExtraToMultiset dGe4NineExtraToMultiset_injective
    repeated_ne_nineExtra
  · intro t
    rcases t with t | t
    · exact dGe4RepeatedRankGoodToMultiset_nondegenerate (by omega) t
    · exact dGe4NineExtraToMultiset_nondegenerate t
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have h := card_DGe4RepeatedRankGood_ge (d:=9) (by omega)
    omega
  · exact _hne
  · exact hrep

end BooleanQ2.DanusTransitive

import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4EndpointFreeSmall

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive
variable {n d : Nat}

noncomputable def dGe4TwoInteriorLowProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d : Nat) (t : DGe4TwoInteriorLowIndex d) :
    DGe4ProfileIndex G himp d := fun r =>
  ⟨dGe4TwoInteriorLowDistribution d t r, by
    have hle : dGe4TwoInteriorLowDistribution d t r ≤ 1 := by
      simp only [dGe4TwoInteriorLowDistribution, dGe4TwoInteriorDistribution]
      split <;> omega
    omega⟩

@[simp] theorem values_dGe4TwoInteriorLowProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d : Nat) (t : DGe4TwoInteriorLowIndex d) :
    dGe4ProfileIndexValues G himp d
      (dGe4TwoInteriorLowProfileIndex G himp hs d t) =
        dGe4TwoInteriorLowDistribution d t := rfl

theorem dGe4TwoInteriorLowProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) {d : Nat} (hd : 15 ≤ d) :
    Function.Injective (dGe4TwoInteriorLowProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4TwoInteriorLowDistribution_injective (by omega)
  funext r
  exact congrArg Fin.val (congrFun h r)

private theorem sum_dGe4TwoInteriorLowDistribution {d : Nat} (hd : 15 ≤ d)
    (t : DGe4TwoInteriorLowIndex d) :
    ∑ r, dGe4TwoInteriorLowDistribution d t r = 2 := by
  rcases t with t | (t | t)
  · change ∑ r, dGe4TwoInteriorDistribution d (t.1.1+1)
      (2*t.1.1+3+t.2.1) r = 2
    apply sum_dGe4TwoInteriorDistribution <;> omega
  · change ∑ r, dGe4TwoInteriorDistribution d (t.1+1) (t.1+2) r = 2
    apply sum_dGe4TwoInteriorDistribution <;> omega
  · change ∑ r, dGe4TwoInteriorDistribution d (t.1+2) (t.1+4) r = 2
    apply sum_dGe4TwoInteriorDistribution <;> omega

theorem indexedDGe4Profile_twoInteriorLow_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 15 ≤ d) (t : DGe4TwoInteriorLowIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4TwoInteriorLowProfileIndex G himp hs d t)).Nonempty := by
  let dist := dGe4TwoInteriorLowDistribution d t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    exact sum_dGe4TwoInteriorLowDistribution hd t
  let st := dGe4StateOfDistribution G himp hdblock dist hdist
  exact ⟨decodeDGe4RankDistribution G himp hdblock st,
    decodeDGe4RankDistribution_mem G himp hdblock st⟩

theorem indexedDGe4Profile_twoInteriorLow_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 15 ≤ d) (t : DGe4TwoInteriorLowIndex d) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4TwoInteriorLowProfileIndex G himp hs d t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  intro x hx
  let p : Fin (d+1) := ⟨(dGe4TwoInteriorLowRanks d t).1, by
    rcases t with t | (t | t) <;> simp [dGe4TwoInteriorLowRanks] <;> omega⟩
  have hp0 : 0 < p.1 := by
    dsimp [p]
    rcases t with t | (t | t) <;> simp [dGe4TwoInteriorLowRanks] <;> omega
  have hpd : p.1 < d := by
    dsimp [p]
    rcases t with t | (t | t) <;> simp [dGe4TwoInteriorLowRanks] <;> omega
  have hpval : dGe4TwoInteriorLowDistribution d t p = 1 := by
    simp only [dGe4TwoInteriorLowDistribution, dGe4TwoInteriorDistribution]
    dsimp [p]
    rcases t with t | (t | t) <;> simp [dGe4TwoInteriorLowRanks] <;> omega
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = p.1).card := by
    rw [hx p]
    change 0 < dGe4TwoInteriorLowDistribution d t p
    rw [hpval]
    norm_num
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard = d := minimalBlockIndex_ncard_eq_d G himp hdblock C
  have hone : ∃ j ∈ C.1, x j = true := by
    by_contra h
    push_neg at h
    have hz : onesInBlock x C.1 = 0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i ∈ C.1, x i = false := by
    by_contra h
    push_neg at h
    have hall : ∀ i ∈ C.1, x i = true := by
      intro i hi
      cases hxi : x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1 = d := by
      unfold onesInBlock
      rw [show {i | i ∈ C.1 ∧ x i = true} = C.1 by
        apply Set.ext
        intro i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi, hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose, hzero.choose_spec.2⟩ ⟨hone.choose, hone.choose_spec.2⟩

theorem indexedDGe4Profile_twoInteriorLow_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 15 ≤ d) (t : DGe4TwoInteriorLowIndex d) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4TwoInteriorLowProfileIndex G himp hs d t)) ≤
      blockSystemStabilizer G himp := by
  let dist := dGe4TwoInteriorLowDistribution d t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    exact sum_dGe4TwoInteriorLowDistribution hd t
  change relationStabilizer (DGe4RankDistributionProfile G himp d dist) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hdblock (by omega) dist (dGe4StateOfDistribution G himp hdblock dist hdist)
  rw [hs]
  exact dGe4TwoInteriorLowDistribution_nondegenerate (by omega) t

theorem exists_twoInteriorLowProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 15 ≤ d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card ≤ 2*d*blockCount G himp-3) :
    ∃ t : DGe4TwoInteriorLowIndex d,
      dGe4TwoInteriorLowProfileIndex G himp hs d t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4TwoInteriorLowProfileIndex G himp hs d t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4TwoInteriorLowProfileIndex G himp hs d t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hbudget : S.card < Fintype.card (DGe4TwoInteriorLowIndex d) := by
    rw [hs] at hS
    have heq : 2*d*2 = 4*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (four_mul_d_sub_three_lt_low_card hd)
  obtain ⟨t, ht⟩ : ∃ t : DGe4TwoInteriorLowIndex d,
      dGe4TwoInteriorLowProfileIndex G himp hs d t ∉ S := by
    by_contra h
    push_neg at h
    let f : DGe4TwoInteriorLowIndex d → S := fun t =>
      ⟨dGe4TwoInteriorLowProfileIndex G himp hs d t, h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4TwoInteriorLowProfileIndex_injective G himp hs hd
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe] at hc
    omega
  exact ⟨t, ht, indexedDGe4Profile_twoInteriorLow_nonempty
    G himp hdblock hs hd t,
    indexedDGe4Profile_twoInteriorLow_stabilizer_le G himp hdblock hs hd t⟩

theorem exists_selected_channels_and_twoInteriorLow_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 15 ≤ d) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card ≤ 2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base u)) → τ ∈ G) ∧
      ∃ t : DGe4TwoInteriorLowIndex d,
        dGe4TwoInteriorLowProfileIndex G himp hs d t ∉ S ∧
        let u := dGe4TwoInteriorLowProfileIndex G himp hs d t
        let q := dGe4ProfileIdentityInsertion G himp d base u
        IsGMap G q ∧
        (∀ x, q x = x ↔ x ∈ indexedDGe4Profile G himp d u) ∧
        (indexedDGe4Profile G himp d u).Nonempty ∧
        (∀ x ∈ indexedDGe4Profile G himp d u,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedDGe4Profile G himp d u) ≤
          blockSystemStabilizer G himp := by
  have hd4 : 4 ≤ d := by omega
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hdblock hd4 base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ :=
    exists_twoInteriorLowProfileIndex_not_mem G himp hdblock hs hd S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ ∈ Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS,hrecover,t,htS,?_,?_,htNonempty,
    indexedDGe4Profile_twoInteriorLow_every_row_moved
      G himp hdblock hs hd t,htStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

theorem imprimitive_dGe4_twoBlocks_low_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 15 ≤ d) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  obtain ⟨S, _hScard, hrecover, t, htS, hqG, hfix, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_twoInteriorLow_identityInsertion
      HB G himp hdblock hs hd base hexact hfpf
  let u := dGe4TwoInteriorLowProfileIndex G himp hs d t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply htS
      simpa [u, heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q, hSym, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := htNonempty
    exact ⟨x, (hfix x).2 hx⟩
  · intro x hx
    have hxProfile : x ∈ indexedDGe4Profile G himp d u := (hfix x).1 hx
    obtain ⟨σ, hσG, hσne, hσmove⟩ := htMoved x hxProfile
    exact ⟨σ, by simpa [hSym] using hσG, hσne, hσmove⟩

theorem imprimitive_dGe4_twoBlocks_low_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 15 ≤ d) (_hne : G ≠ ⊥) (hrep : Representable G) :
    NoNoRepresentable G := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G := G) hrep with hFPF | hNoNo
  · obtain ⟨base, hexact, hfpf⟩ := hFPF
    exact imprimitive_dGe4_twoBlocks_low_noNo_of_exact_fpf_base
      HB G himp hdblock hs hd base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive

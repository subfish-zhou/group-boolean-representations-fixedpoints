import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4FourBlockEndpointFree

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- Parameters for the asymmetric successive-gap box. -/
def DGe4FourGapIndex (c t : Nat) := Fin 2 × Fin 3 × Fin c × Fin t

noncomputable instance (c t : Nat) : Fintype (DGe4FourGapIndex c t) :=
  inferInstanceAs (Fintype (Fin 2 × Fin 3 × Fin c × Fin t))

@[simp] theorem card_DGe4FourGapIndex (c t : Nat) :
    Fintype.card (DGe4FourGapIndex c t) = 6*c*t := by
  change Fintype.card (Fin 2 × Fin 3 × Fin c × Fin t) = _
  simp
  ring

/-- Asymmetric disjoint rank strips of widths `2,3,c,t`.  The final strip
starts just past the largest possible sum of the first three ranks. -/
def dGe4FourGapDistribution (d c t : Nat) (u : DGe4FourGapIndex c t) :
    Fin (d+1) → Nat :=
  let p := u.1.1+1
  let q := u.2.1.1+3
  let r := u.2.2.1.1+6
  let z := 13+c+u.2.2.2.1
  dGe4FourInteriorDistribution d p q r z

/-- Equality of gap-box distributions recovers all coordinates. -/
theorem dGe4FourGapDistribution_injective {d c t : Nat}
    (hfit : 13+c+t ≤ d) : Function.Injective (dGe4FourGapDistribution d c t) := by
  intro u v h
  let pu := u.1.1+1
  let qu := u.2.1.1+3
  let ru := u.2.2.1.1+6
  let zu := 13+c+u.2.2.2.1
  have hp := congrFun h (⟨pu, by dsimp [pu]; omega⟩ : Fin (d+1))
  have hq := congrFun h (⟨qu, by dsimp [qu, pu]; omega⟩ : Fin (d+1))
  have hr := congrFun h (⟨ru, by dsimp [ru, qu, pu]; omega⟩ : Fin (d+1))
  have hz := congrFun h (⟨zu, by dsimp [zu, ru, qu, pu]; omega⟩ : Fin (d+1))
  simp only [dGe4FourGapDistribution, dGe4FourInteriorDistribution] at hp hq hr hz
  dsimp [pu, qu, ru, zu] at hp hq hr hz
  have ha : u.1.1=v.1.1 := by
    simp only [true_or, if_true] at hp; split at hp <;> omega
  have hb : u.2.1.1=v.2.1.1 := by
    simp only [or_true, true_or, if_true] at hq; split at hq <;> omega
  have hc : u.2.2.1.1=v.2.2.1.1 := by
    simp only [or_true, true_or, if_true] at hr; split at hr <;> omega
  have ht : u.2.2.2.1=v.2.2.2.1 := by
    simp only [or_true, if_true] at hz; split at hz <;> omega
  apply Prod.ext
  · exact Fin.ext ha
  · apply Prod.ext
    · exact Fin.ext hb
    · apply Prod.ext <;> apply Fin.ext <;> assumption

/-- Every gap-box member satisfies structural moment recognition. -/
theorem dGe4FourGapDistribution_nondegenerate {d c t : Nat}
    (hfit : 13+c+t ≤ d) (u : DGe4FourGapIndex c t) :
    DGe4RankMomentNondegenerate d 4 (dGe4FourGapDistribution d c t u) := by
  unfold dGe4FourGapDistribution
  apply dGe4FourInteriorDistribution_nondegenerate <;> omega

private theorem gap_halves_fit {d : Nat} (hd : 13 ≤ d) :
    13+(d-13)/2+(d-12)/2 ≤ d := by omega

/-- The asymmetric box beats the honest four-block budget from `d=25`. -/
theorem eight_mul_d_sub_three_lt_gap_box {d : Nat} (hd : 25 ≤ d) :
    8*d-3 < 6*((d-13)/2)*((d-12)/2) := by
  let k := (d-25)/2
  have hdup : d ≤ 26+2*k := by dsimp [k]; omega
  have hc : 6+k ≤ (d-13)/2 := by omega
  have ht : 6+k ≤ (d-12)/2 := by omega
  have hprod : 6*(6+k)*(6+k) ≤ 6*((d-13)/2)*((d-12)/2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 6 hc) ht
  have hpoly : 8*(26+2*k)-3 < 6*(6+k)*(6+k) := by
    have hl : 8*(26+2*k)-3 = 205+16*k := by omega
    have hr : 6*(6+k)*(6+k) = 216+72*k+6*k*k := by ring
    rw [hl, hr]
    omega
  omega

/-- Gap distributions as actual bounded profiles. -/
noncomputable def dGe4FourGapProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 4) (d c t : Nat) (u : DGe4FourGapIndex c t) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨dGe4FourGapDistribution d c t u j, by
    have hle : dGe4FourGapDistribution d c t u j ≤ 1 := by
      simp only [dGe4FourGapDistribution, dGe4FourInteriorDistribution]
      split <;> omega
    omega⟩

@[simp] theorem values_dGe4FourGapProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 4) (d c t : Nat) (u : DGe4FourGapIndex c t) :
    dGe4ProfileIndexValues G himp d (dGe4FourGapProfileIndex G himp hs d c t u) =
      dGe4FourGapDistribution d c t u := rfl

theorem dGe4FourGapProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 4) {d c t : Nat} (hfit : 13+c+t ≤ d) :
    Function.Injective (dGe4FourGapProfileIndex G himp hs d c t) := by
  intro u v h
  apply dGe4FourGapDistribution_injective hfit
  funext j
  exact congrArg Fin.val (congrFun h j)


theorem indexedDGe4Profile_fourGap_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    {c t : Nat} (hfit : 13+c+t≤d) (u : DGe4FourGapIndex c t) :
    (indexedDGe4Profile G himp d (dGe4FourGapProfileIndex G himp hs d c t u)).Nonempty := by
  let m := dGe4FourGapDistribution d c t u
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]; apply sum_dGe4FourInteriorDistribution <;> omega
  exact ⟨decodeDGe4RankDistribution G himp hd (dGe4StateOfDistribution G himp hd m hm),
    decodeDGe4RankDistribution_mem G himp hd _⟩

/-- Every row in a gap-box profile is nonconstant and therefore moved by a
nonidentity element of the transitive group. -/
theorem indexedDGe4Profile_fourGap_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    {c t : Nat} (hfit : 13+c+t≤d) (u : DGe4FourGapIndex c t) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4FourGapProfileIndex G himp hs d c t u),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x := by
  classical
  intro x hx
  let p : Fin (d+1) := ⟨u.1.1+1, by omega⟩
  have hpval : dGe4FourGapDistribution d c t u p = 1 := by
    simp [dGe4FourGapDistribution, dGe4FourInteriorDistribution, p]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1=p.1).card := by
    rw [hx p]
    change 0 < dGe4FourGapDistribution d c t u p
    rw [hpval]
    norm_num
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  dsimp [p] at hCrank
  have hCd : C.1.ncard=d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j∈C.1, x j=true := by
    by_contra h; push_neg at h
    have hz : onesInBlock x C.1=0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i∈C.1, x i=false := by
    by_contra h; push_neg at h
    have hall : ∀ i∈C.1, x i=true := by
      intro i hi; cases hxi:x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1=d := by
      unfold onesInBlock
      rw [show {i | i∈C.1 ∧ x i=true}=C.1 by
        ext i; constructor
        · exact fun hi=>hi.1
        · exact fun hi=>⟨hi,hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose,hzero.choose_spec.2⟩ ⟨hone.choose,hone.choose_spec.2⟩

theorem indexedDGe4Profile_fourGap_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    {c t : Nat} (hfit : 13+c+t≤d) (u : DGe4FourGapIndex c t) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4FourGapProfileIndex G himp hs d c t u)) ≤ blockSystemStabilizer G himp := by
  let m := dGe4FourGapDistribution d c t u
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]; apply sum_dGe4FourInteriorDistribution <;> omega
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd (by omega) m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]; exact dGe4FourGapDistribution_nondegenerate hfit u

theorem exists_fourGapProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd25 : 25≤d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card≤2*d*blockCount G himp-3) :
    ∃ u : DGe4FourGapIndex ((d-13)/2) ((d-12)/2),
      dGe4FourGapProfileIndex G himp hs d ((d-13)/2) ((d-12)/2) u ∉ S ∧
      (indexedDGe4Profile G himp d (dGe4FourGapProfileIndex G himp hs d
        ((d-13)/2) ((d-12)/2) u)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d (dGe4FourGapProfileIndex G himp hs d
        ((d-13)/2) ((d-12)/2) u)) ≤ blockSystemStabilizer G himp := by
  classical
  have hf := gap_halves_fit (d:=d) (by omega)
  have hb : S.card < 6*((d-13)/2)*((d-12)/2) := by
    rw [hs] at hS
    have : 2*d*4=8*d := by ring
    rw [this] at hS
    exact hS.trans_lt (eight_mul_d_sub_three_lt_gap_box hd25)
  obtain ⟨u,hu⟩ : ∃ u : DGe4FourGapIndex ((d-13)/2) ((d-12)/2),
      dGe4FourGapProfileIndex G himp hs d ((d-13)/2) ((d-12)/2) u ∉ S := by
    by_contra h; push_neg at h
    let f : DGe4FourGapIndex ((d-13)/2) ((d-12)/2) → S := fun u => ⟨_,h u⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4FourGapProfileIndex_injective G himp hs hf (congrArg Subtype.val huv))
    simp only [Fintype.card_coe, card_DGe4FourGapIndex] at hc
    omega
  exact ⟨u,hu,indexedDGe4Profile_fourGap_nonempty G himp hd hs hf u,
    indexedDGe4Profile_fourGap_stabilizer_le G himp hd hs hf u⟩

/-- Greedy channels plus the omitted sharp gap profile, wired to corrected
actual identity insertion. -/
theorem exists_selected_channels_and_fourGap_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd25 : 25≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ v∈S, τ∈Sym (dGe4ProfileChannel G himp d base v)) → τ∈G) ∧
      ∃ u : DGe4FourGapIndex ((d-13)/2) ((d-12)/2),
        dGe4FourGapProfileIndex G himp hs d ((d-13)/2) ((d-12)/2) u ∉ S ∧
        let v := dGe4FourGapProfileIndex G himp hs d ((d-13)/2) ((d-12)/2) u
        let q := dGe4ProfileIdentityInsertion G himp d base v
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d v) ∧
        (indexedDGe4Profile G himp d v).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp d v,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp d v)≤blockSystemStabilizer G himp := by
  have hd4 : 4≤d := by omega
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd hd4 base hexact
  obtain ⟨u,huS,huNonempty,huStab⟩ :=
    exists_fourGapProfileIndex_not_mem G himp hd hs hd25 S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  have hfit : 13+(d-13)/2+(d-12)/2≤d := gap_halves_fit (by omega)
  refine ⟨S,hS,hrecover,u,huS,?_,?_,huNonempty,
    indexedDGe4Profile_fourGap_every_row_moved G himp hd hs hfit u,huStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for four blocks at `d ≥ 25`. -/
theorem imprimitive_dGe4_fourBlocks_noNo_of_exact_fpf_base_d25
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd25 : 25≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,u,huS,hqG,hfix,huNonempty,huMoved,huStab⟩ :=
    exists_selected_channels_and_fourGap_identityInsertion
      HB G himp hd hs hd25 base hexact hfpf
  let v := dGe4FourGapProfileIndex G himp hs d ((d-13)/2) ((d-12)/2) u
  let q := dGe4ProfileIdentityInsertion G himp d base v
  have hSymLe : Sym q≤G := by
    intro τ hτq
    have hτFix : τ∈relationStabilizer (indexedDGe4Profile G himp d v) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [←hfix (x.rightAct τ),←hfix x]
      exact h x
    have hτW : τ∈blockSystemStabilizer G himp := huStab hτFix
    apply hrecover τ hτW
    intro w hwS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base v w
    · intro heq
      apply huS
      simpa [v,heq] using hwS
    · exact hτW
    · exact hτq
  have hSym : Sym q=G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q,hSym,?_⟩
  constructor
  · obtain ⟨x,hx⟩ := huNonempty
    exact ⟨x,(hfix x).2 hx⟩
  · intro x hx
    have hxP : x∈indexedDGe4Profile G himp d v := (hfix x).1 hx
    obtain ⟨σ,hσG,hσne,hσmove⟩ := huMoved x hxP
    exact ⟨σ,by simpa [hSym] using hσG,hσne,hσmove⟩

/-- Representable Q2 wrapper for the sharp four-block terminal. -/
theorem imprimitive_dGe4_fourBlocks_noNo_HB_d25
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd25 : 25≤d) (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_fourBlocks_noNo_of_exact_fpf_base_d25
      HB G himp hd hs hd25 base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive

import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4ThreeRankMultisetEndpointLow

/-! Actual NoNo assembly from endpoint-augmented three-rank banks. -/
open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

noncomputable def dGe4EndpointBankProfileIndex {d n : Nat} {X : Type}
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=3) (bank : X → DGe4EndpointThreeRankIndex d)
    (t : X) : DGe4ProfileIndex G himp d :=
  dGe4EndpointThreeRankProfileIndex G himp hs d (bank t)

theorem dGe4EndpointBankProfileIndex_injective {d n : Nat} {X : Type}
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=3) (bank : X → DGe4EndpointThreeRankIndex d)
    (hinj : Function.Injective bank) :
    Function.Injective (dGe4EndpointBankProfileIndex G himp hs bank) := by
  intro x y h
  apply hinj
  exact dGe4EndpointThreeRankProfileIndex_injective G himp hs d h

theorem exists_endpointBankProfileIndex_not_mem {d n : Nat} {X : Type} [Fintype X]
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd4 : 4≤d) (bank : X → DGe4EndpointThreeRankIndex d)
    (hinj : Function.Injective bank)
    (hnondeg : ∀ t : X, let u := bank t
      d*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
        (d-1)*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1))
    (hcard : 6*d-3 < Fintype.card X)
    (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card≤2*d*blockCount G himp-3) :
    ∃ t : X, dGe4EndpointBankProfileIndex G himp hs bank t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4EndpointBankProfileIndex G himp hs bank t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4EndpointBankProfileIndex G himp hs bank t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hbudget : S.card < Fintype.card X := by
    rw [hs] at hS
    have heq : 2*d*3=6*d := by ring
    rw [heq] at hS
    exact hS.trans_lt hcard
  obtain ⟨t,ht⟩ : ∃ t : X, dGe4EndpointBankProfileIndex G himp hs bank t ∉ S := by
    by_contra h
    push_neg at h
    let f : X → S := fun t => ⟨dGe4EndpointBankProfileIndex G himp hs bank t,h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4EndpointBankProfileIndex_injective G himp hs bank hinj
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe] at hc
    omega
  exact ⟨t,ht,
    indexedDGe4Profile_endpointThreeRank_nonempty G himp hdcard hs (bank t),
    indexedDGe4Profile_endpointThreeRank_stabilizer_le G himp hdcard hd4 hs
      (bank t) (hnondeg t)⟩

theorem imprimitive_dGe4_threeBlocks_endpointBank_noNo_of_exact_fpf_base
    {d n : Nat} {X : Type} [Fintype X]
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd4 : 4≤d) (bank : X → DGe4EndpointThreeRankIndex d)
    (hinj : Function.Injective bank)
    (hnondeg : ∀ t : X, let u := bank t
      d*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
        (d-1)*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1))
    (hcard : 6*d-3 < Fintype.card X)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hdcard hd4 base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ := exists_endpointBankProfileIndex_not_mem
    G himp hdcard hs hd4 bank hinj hnondeg hcard S hS
  let u := dGe4EndpointBankProfileIndex G himp hs bank t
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
    exact indexedDGe4Profile_endpointThreeRank_every_row_moved G himp hdcard hs
      (bank t) x hxP |>.imp
        (fun σ h => ⟨by simpa [hSym] using h.1,h.2.1,h.2.2⟩)

theorem imprimitive_dGe4_threeBlocks_endpointBank_noNo_HB
    {d n : Nat} {X : Type} [Fintype X]
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd4 : 4≤d) (bank : X → DGe4EndpointThreeRankIndex d)
    (hinj : Function.Injective bank)
    (hnondeg : ∀ t : X, let u := bank t
      d*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
        (d-1)*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1))
    (hcard : 6*d-3 < Fintype.card X)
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
    exact imprimitive_dGe4_threeBlocks_endpointBank_noNo_of_exact_fpf_base
      HB G himp hdcard hs hd4 bank hinj hnondeg hcard base hexact hfpf
  · exact hNoNo

/-- Actual three-block terminal in block degree four. -/
theorem imprimitive_dGe4_threeBlocks_multisetLow_four_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=4) (hs : blockCount G himp=3)
    (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  apply imprimitive_dGe4_threeBlocks_endpointBank_noNo_HB HB G himp hdcard hs
    (by omega) dGe4EndpointBankFourToIndex dGe4EndpointBankFourToIndex_injective
    dGe4EndpointBankFour_nondegenerate
  · simp
  · exact _hne
  · exact hrep

/-- Actual three-block terminal in block degree five. -/
theorem imprimitive_dGe4_threeBlocks_multisetLow_five_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=5) (hs : blockCount G himp=3)
    (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  apply imprimitive_dGe4_threeBlocks_endpointBank_noNo_HB HB G himp hdcard hs
    (by omega) dGe4EndpointBankFiveToIndex dGe4EndpointBankFiveToIndex_injective
    dGe4EndpointBankFive_nondegenerate
  · simp
  · exact _hne
  · exact hrep

end BooleanQ2.DanusTransitive

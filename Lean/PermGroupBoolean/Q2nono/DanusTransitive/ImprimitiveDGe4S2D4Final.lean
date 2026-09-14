import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4S2D4WreathChain
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4AssemblyCore

/-! # The actual `s = 2, d = 4` terminal -/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

variable {n : Nat}

/-- Multiplicity distribution of an unordered pair of block ranks. -/
def dGe4S2D4PairDistribution (p : Fin 5 × Fin 5) : Fin 5 → Nat :=
  fun r => (if r = p.1 then 1 else 0) + (if r = p.2 then 1 else 0)

/-- Unordered two-block rank profiles away from the two constant tails, carrying
the arithmetic moment certificate used by recognition. -/
def DGe4S2D4StructureBank :=
  {p : Fin 5 × Fin 5 // p.1.1 ≤ p.2.1 ∧ 2 ≤ p.1.1 + p.2.1 ∧
    p.1.1 + p.2.1 ≤ 6 ∧
    DGe4RankMomentNondegenerate 4 2 (dGe4S2D4PairDistribution p)}

private instance dGe4S2D4MomentDecidable (p : Fin 5 × Fin 5) :
    Decidable (DGe4RankMomentNondegenerate 4 2 (dGe4S2D4PairDistribution p)) := by
  unfold DGe4RankMomentNondegenerate
  infer_instance

def dGe4S2D4StructureBankFinset : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p : Fin 5 × Fin 5 =>
    p.1.1 ≤ p.2.1 ∧ 2 ≤ p.1.1 + p.2.1 ∧ p.1.1 + p.2.1 ≤ 6 ∧
      DGe4RankMomentNondegenerate 4 2 (dGe4S2D4PairDistribution p)

instance : Fintype DGe4S2D4StructureBank :=
  Fintype.subtype dGe4S2D4StructureBankFinset (by
    intro p
    simp [dGe4S2D4StructureBankFinset])

/-- There are eleven profiles in the structural bank. -/
theorem card_DGe4S2D4StructureBank : Fintype.card DGe4S2D4StructureBank = 11 := by
  rfl

/-- Multiplicity distribution of an unordered pair of block ranks. -/
def dGe4S2D4Distribution (p : DGe4S2D4StructureBank) : Fin 5 → Nat :=
  dGe4S2D4PairDistribution p.1

@[simp] theorem sum_dGe4S2D4Distribution (p : DGe4S2D4StructureBank) :
    ∑ r, dGe4S2D4Distribution p r = 2 := by
  classical
  unfold dGe4S2D4Distribution dGe4S2D4PairDistribution
  rw [Finset.sum_add_distrib]
  simp

@[simp] theorem firstMoment_dGe4S2D4Distribution (p : DGe4S2D4StructureBank) :
    dGe4RankFirstMoment 4 (dGe4S2D4Distribution p) = p.1.1.1 + p.1.2.1 := by
  classical
  unfold dGe4RankFirstMoment dGe4S2D4Distribution dGe4S2D4PairDistribution
  simp_rw [Nat.add_mul]
  rw [Finset.sum_add_distrib]
  simp

@[simp] theorem secondMoment_dGe4S2D4Distribution (p : DGe4S2D4StructureBank) :
    dGe4RankSecondFallingMoment 4 (dGe4S2D4Distribution p) =
      p.1.1.1 * (p.1.1.1 - 1) + p.1.2.1 * (p.1.2.1 - 1) := by
  classical
  unfold dGe4RankSecondFallingMoment dGe4S2D4Distribution dGe4S2D4PairDistribution
  simp_rw [Nat.add_mul]
  rw [Finset.sum_add_distrib]
  simp

/-- The bank omits exactly the two moment-degenerate nonconstant tails. -/
theorem dGe4S2D4Distribution_momentNondegenerate (p : DGe4S2D4StructureBank) :
    DGe4RankMomentNondegenerate 4 2 (dGe4S2D4Distribution p) := by
  exact p.2.2.2.2

/-- The bounded actual-channel index attached to a bank profile. -/
def dGe4S2D4ProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs2 : blockCount G himp = 2) (p : DGe4S2D4StructureBank) :
    DGe4ProfileIndex G himp 4 := fun r =>
  ⟨dGe4S2D4Distribution p r, by
    have hle : dGe4S2D4Distribution p r ≤ 2 := by
      unfold dGe4S2D4Distribution dGe4S2D4PairDistribution
      have h1 : (if r = p.1.1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have h2 : (if r = p.1.2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    omega⟩

@[simp] theorem dGe4S2D4ProfileIndex_values
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs2 : blockCount G himp = 2) (p : DGe4S2D4StructureBank) :
    dGe4ProfileIndexValues G himp 4 (dGe4S2D4ProfileIndex G himp hs2 p) =
      dGe4S2D4Distribution p := rfl

/-- Distribution equality recovers the unordered rank pair. -/
theorem dGe4S2D4Distribution_injective :
    Function.Injective dGe4S2D4Distribution := by
  intro p q h
  apply Subtype.ext
  have ha : p.1.1 = q.1.1 := by
    apply Fin.ext
    apply Nat.le_antisymm
    · by_contra hn
      have hlt : q.1.1.1 < p.1.1.1 := by omega
      have hlt' : q.1.1.1 < p.1.2.1 := lt_of_lt_of_le hlt p.2.1
      have hh := congrFun h q.1.1
      simp [dGe4S2D4Distribution, dGe4S2D4PairDistribution,
        Fin.ext_iff, Nat.ne_of_lt hlt, Nat.ne_of_lt hlt'] at hh
      omega
    · by_contra hn
      have hlt : p.1.1.1 < q.1.1.1 := by omega
      have hlt' : p.1.1.1 < q.1.2.1 := lt_of_lt_of_le hlt q.2.1
      have hh := congrFun h p.1.1
      simp [dGe4S2D4Distribution, dGe4S2D4PairDistribution,
        Fin.ext_iff, Nat.ne_of_lt hlt, Nat.ne_of_lt hlt'] at hh
  apply Prod.ext ha
  apply Fin.ext
  have hm := congrArg (dGe4RankFirstMoment 4) h
  simp only [firstMoment_dGe4S2D4Distribution] at hm
  exact Nat.add_left_cancel (ha ▸ hm)

/-- Hence the actual bounded profile indices are pairwise distinct. -/
theorem dGe4S2D4ProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs2 : blockCount G himp = 2) :
    Function.Injective (dGe4S2D4ProfileIndex G himp hs2) := by
  intro p q h
  apply dGe4S2D4Distribution_injective
  funext r
  exact congrArg Fin.val (congrFun h r)

private noncomputable def dGe4S2D4State
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4)
    (hs2 : blockCount G himp = 2) (p : DGe4S2D4StructureBank) :
    DGe4RankDistributionState G himp 4 (dGe4S2D4Distribution p) := by
  classical
  have hc : Fintype.card (MinimalBlockIndex G himp) = 2 := hs2
  let e : MinimalBlockIndex G himp ≃ Fin 2 :=
    (Fintype.equivFin _).trans (finCongr hc)
  let rank : MinimalBlockIndex G himp → Fin 5 := fun C =>
    if e C = 0 then p.1.1 else p.1.2
  let endpoints : MinimalBlockIndex G himp → Finset (Fin 4) := fun C =>
    let emb : {j // j ∈ Finset.range (rank C).1} ↪ Fin 4 :=
      ⟨fun j => ⟨j.1, by
          have hj : j.1 < (rank C).1 := Finset.mem_range.mp j.2
          exact lt_of_lt_of_le hj (Nat.le_of_lt_succ (rank C).isLt)⟩,
        fun u v huv => Subtype.ext (congrArg Fin.val huv)⟩
    (Finset.range (rank C).1).attach.map emb
  refine ⟨rank, ?_,
    endpoints, ?_⟩
  · intro r
    rw [← Finset.card_map e.toEmbedding]
    simp only [Finset.map_filter, Finset.map_univ_equiv]
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp [Function.comp_def, rank, dGe4S2D4Distribution,
      dGe4S2D4PairDistribution, e, eq_comm]
  · intro C
    simp [endpoints, Finset.card_range]

/-- Every bank profile is genuinely inhabited by actual Boolean rows. -/
theorem dGe4S2D4Profile_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4)
    (hs2 : blockCount G himp = 2) (p : DGe4S2D4StructureBank) :
    (indexedDGe4Profile G himp 4 (dGe4S2D4ProfileIndex G himp hs2 p)).Nonempty := by
  let q := dGe4S2D4State G himp hd4 hs2 p
  exact ⟨decodeDGe4RankDistribution G himp hd4 q,
    decodeDGe4RankDistribution_mem G himp hd4 q⟩

/-- Every row in a bank profile contains both Boolean values.  The upper-rank
block is nonzero, while the lower-rank block is not full; these are forced by
the two structural sum bounds, including when one endpoint rank is five. -/
theorem dGe4S2D4Profile_nonconstant
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4)
    (hs2 : blockCount G himp = 2) (p : DGe4S2D4StructureBank)
    (x : BoolSeq n)
    (hx : x ∈ indexedDGe4Profile G himp 4
      (dGe4S2D4ProfileIndex G himp hs2 p)) :
    (∃ i, x i = false) ∧ ∃ j, x j = true := by
  classical
  have hupper : 0 < p.1.2.1 := by
    have horder := p.2.1
    have hsum := p.2.2.1
    omega
  have hlower : p.1.1.1 < 4 := by
    have hle := p.2.1
    have hsum := p.2.2.2.1
    omega
  have hupperDist : 0 < dGe4S2D4Distribution p p.1.2 := by
    simp [dGe4S2D4Distribution, dGe4S2D4PairDistribution]
  have hlowerDist : 0 < dGe4S2D4Distribution p p.1.1 := by
    simp [dGe4S2D4Distribution, dGe4S2D4PairDistribution]
  have hupperCount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = p.1.2.1).card := by
    rw [hx p.1.2]
    exact hupperDist
  have hlowerCount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = p.1.1.1).card := by
    rw [hx p.1.1]
    exact hlowerDist
  obtain ⟨Cu, hCu⟩ := Finset.card_pos.mp hupperCount
  obtain ⟨Cl, hCl⟩ := Finset.card_pos.mp hlowerCount
  have hCuRank := (Finset.mem_filter.mp hCu).2
  have hClRank := (Finset.mem_filter.mp hCl).2
  have hClCard : Cl.1.ncard = 4 := minimalBlockIndex_ncard_eq_d G himp hd4 Cl
  have hone : ∃ j ∈ Cu.1, x j = true := by
    by_contra h
    push_neg at h
    have hz : onesInBlock x Cu.1 = 0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i ∈ Cl.1, x i = false := by
    by_contra h
    push_neg at h
    have hall : ∀ i ∈ Cl.1, x i = true := by
      intro i hi
      cases hxi : x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x Cl.1 = 4 := by
      unfold onesInBlock
      rw [show {i | i ∈ Cl.1 ∧ x i = true} = Cl.1 by
        ext i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi, hall i hi⟩]
      exact hClCard
    omega
  exact ⟨⟨hzero.choose, hzero.choose_spec.2⟩,
    hone.choose, hone.choose_spec.2⟩

/-- Every actual row of every bank profile has a nonidentity mover in `G`. -/
theorem dGe4S2D4Profile_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4)
    (hs2 : blockCount G himp = 2) (p : DGe4S2D4StructureBank) :
    ∀ x ∈ indexedDGe4Profile G himp 4
      (dGe4S2D4ProfileIndex G himp hs2 p),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := dGe4S2D4Profile_nonconstant G himp hd4 hs2 p x hx
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x hx0 hx1

/-- Moment recognition puts every bank-profile stabilizer in the actual wreath
stabilizer. -/
theorem dGe4S2D4Profile_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4)
    (hs2 : blockCount G himp = 2) (p : DGe4S2D4StructureBank) :
    relationStabilizer
      (indexedDGe4Profile G himp 4 (dGe4S2D4ProfileIndex G himp hs2 p)) ≤
      blockSystemStabilizer G himp := by
  simpa [indexedDGe4Profile] using
    relationStabilizer_DGe4RankDistributionProfile_le_of_moment
      G himp hd4 (by omega) (dGe4S2D4Distribution p)
      (dGe4S2D4State G himp hd4 hs2 p)
      (by simpa [hs2] using dGe4S2D4Distribution_momentNondegenerate p)

/-- A family of at most seven channels omits one of the eleven distinct
actual bank profiles. -/
theorem exists_dGe4S2D4ProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs2 : blockCount G himp = 2)
    (S : Finset (DGe4ProfileIndex G himp 4)) (hS : S.card ≤ 7) :
    ∃ p : DGe4S2D4StructureBank,
      dGe4S2D4ProfileIndex G himp hs2 p ∉ S := by
  classical
  by_contra h
  push_neg at h
  let f : DGe4S2D4StructureBank → S := fun p =>
    ⟨dGe4S2D4ProfileIndex G himp hs2 p, h p⟩
  have hf : Function.Injective f := fun p q hpq =>
    dGe4S2D4ProfileIndex_injective G himp hs2 (congrArg Subtype.val hpq)
  have hle := Fintype.card_le_of_injective f hf
  rw [card_DGe4S2D4StructureBank] at hle
  have h11 : 11 ≤ S.card := by simpa only [Fintype.card_coe] using hle
  omega

/-- Sharp two-block channel selection and an omitted inhabited, moving,
recognizable actual profile. -/
theorem exists_selected_dGe4Channels_and_omitted_s2d4_profile
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4)
    (hs2 : blockCount G himp = 2)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (DGe4ProfileIndex G himp 4),
      S.card ≤ 7 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp 4 base u)) → τ ∈ G) ∧
      ∃ p : DGe4S2D4StructureBank,
        dGe4S2D4ProfileIndex G himp hs2 p ∉ S ∧
        (indexedDGe4Profile G himp 4
          (dGe4S2D4ProfileIndex G himp hs2 p)).Nonempty ∧
        (∀ x ∈ indexedDGe4Profile G himp 4
          (dGe4S2D4ProfileIndex G himp hs2 p),
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedDGe4Profile G himp 4
          (dGe4S2D4ProfileIndex G himp hs2 p)) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S, hS7, hrecover⟩ :=
    exists_selected_dGe4ProfileChannels_card_le_seven_s2d4
      G himp hd4 hs2 base hexact
  obtain ⟨p, hpS⟩ := exists_dGe4S2D4ProfileIndex_not_mem G himp hs2 S hS7
  exact ⟨S, hS7, hrecover, p, hpS,
    dGe4S2D4Profile_nonempty G himp hd4 hs2 p,
    dGe4S2D4Profile_every_row_moved G himp hd4 hs2 p,
    dGe4S2D4Profile_stabilizer_le G himp hd4 hs2 p⟩

/-- Exact-FPF-base assembly for the actual `s = 2, d = 4` terminal. -/
theorem imprimitive_s2_d4_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4)
    (hs2 : blockCount G himp = 2)
    (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσG
    exact (show σ ∈ Sym base by simpa [hexact] using hσG)
  obtain ⟨S, _hScard, hrecover, p, hpS, hpNonempty, hpMoved, hpStab⟩ :=
    exists_selected_dGe4Channels_and_omitted_s2d4_profile
      HB G himp hd4 hs2 base hexact
  let u := dGe4S2D4ProfileIndex G himp hs2 p
  let q := dGe4ProfileIdentityInsertion G himp 4 base u
  have hqG : IsGMap G q := dGe4ProfileIdentityInsertion_isGMap G himp base hbase u
  have hfix (x : BoolSeq n) : q x = x ↔ x ∈ indexedDGe4Profile G himp 4 u :=
    dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf u x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedDGe4Profile G himp 4 u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := hpStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply hpS
      simpa [u, heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q, hSym, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := hpNonempty
    exact ⟨x, (hfix x).2 hx⟩
  · intro x hx
    have hxProfile : x ∈ indexedDGe4Profile G himp 4 u := (hfix x).1 hx
    obtain ⟨σ, hσG, hσne, hσmove⟩ := hpMoved x hxProfile
    exact ⟨σ, by simpa [hSym] using hσG, hσne, hσmove⟩

/-- Representable wrapper for the actual `s = 2, d = 4` terminal. -/
theorem imprimitive_s2_d4_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4)
    (hs2 : blockCount G himp = 2)
    (_hne : G ≠ ⊥) (hrep : Representable G) :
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
    exact imprimitive_s2_d4_noNo_of_exact_fpf_base
      HB G himp hd4 hs2 base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive

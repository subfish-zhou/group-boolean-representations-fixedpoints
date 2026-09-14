import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3ThreeBlockEndpoint

/-!
# The two-block D3 endpoint

The ordinary endpoint family has three incidence-nondegenerate members at two
blocks.  There is one further moved component, `(0,1,1)`, whose relation alone
is the fully symmetric family of singleton rows.  When all three ordinary
channels are selected, we guard this last component by the Boolean complements
of `(0,2,0)`.  The two pieces are separated by the invariant property of having
two distinct true coordinates, and the guard recovers the block system.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open BooleanQ2.DanusIntransitive
open D3Incidence

variable {n : Nat}

/-- A permutation-invariant separator for the two pieces of the guarded union. -/
def HasTwoTrue (x : BoolSeq n) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ x i = true ∧ x j = true

@[simp] theorem hasTwoTrue_rightAct_iff (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    HasTwoTrue (x.rightAct σ) ↔ HasTwoTrue x := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨σ i, σ j, fun h => hij (σ.injective h), hi, hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨σ⁻¹ i, σ⁻¹ j, ?_, ?_, ?_⟩
    · intro h
      apply hij
      simpa using congrArg σ h
    · simpa [BoolSeq.rightAct_apply] using hi
    · simpa [BoolSeq.rightAct_apply] using hj

/-- Complement commutes with the coordinate action. -/
@[simp] theorem complement_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.complement.rightAct σ = (x.rightAct σ).complement := by
  funext i
  rfl

/-- The fourth moved component at two blocks. -/
def twoBlockSingletonRelation
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) : Set (BoolSeq n) :=
  ProfileD3 G himp 0 1 1

/-- A complementary, channel-disjoint copy of the `(0,2,0)` guard. -/
def twoBlockComplementGuard
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) : Set (BoolSeq n) :=
  {x | x.complement ∈ ProfileD3 G himp 0 2 0}

/-- The guarded fourth relation used only if all three ordinary endpoint channels
have already been selected. -/
def twoBlockGuardedRelation
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) : Set (BoolSeq n) :=
  twoBlockSingletonRelation G himp ∪ twoBlockComplementGuard G himp

/-- Complement exchanges the true and false endpoints inside a finite block. -/
theorem onesInBlock_complement
    (x : BoolSeq n) (C : Set (Fin n)) :
    onesInBlock x.complement C = C.ncard - onesInBlock x C := by
  classical
  rw [← ncard_trueEndpointsInBlock, ← ncard_trueEndpointsInBlock]
  let T : Set C := trueEndpointsInBlock x C
  have heq : trueEndpointsInBlock x.complement C = Tᶜ := by
    ext i
    cases h : x i.1 <;> simp [T, trueEndpointsInBlock, BoolSeq.complement, h]
  rw [heq, Set.ncard_compl]
  congr 1

/-- The channel occupied by the exceptional singleton component. -/
def twoBlockSingletonChannel
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) : ProfileIndex G himp :=
  (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)

/-- The complementary guard occupies the all-two-endpoint channel. -/
def twoBlockComplementGuardChannel
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) : ProfileIndex G himp :=
  (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)

theorem mem_singletonChannel_of_mem_twoBlockSingletonRelation
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) {x : BoolSeq n}
    (hx : x ∈ twoBlockSingletonRelation G himp) :
    x ∈ indexedProfile G himp (twoBlockSingletonChannel G himp hs) := by
  exact ⟨hx.2.2.1, hx.2.1, hx.2.2.2⟩

theorem mem_complementGuardChannel_of_mem_twoBlockComplementGuard
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 2)
    {x : BoolSeq n} (hx : x ∈ twoBlockComplementGuard G himp) :
    x ∈ indexedProfile G himp (twoBlockComplementGuardChannel G himp hs) := by
  classical
  have hall : ∀ C : MinimalBlockIndex G himp, onesInBlock x.complement C.1 = 1 := by
    have hcard : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
        onesInBlock x.complement C.1 = 1).card = 2 := by
      rw [card_filter_onesInBlock]
      exact hx.2.1
    have heq : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
        onesInBlock x.complement C.1 = 1) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      change blockCount G himp ≤ _
      omega
    intro C
    have : C ∈ Finset.univ.filter fun D : MinimalBlockIndex G himp =>
        onesInBlock x.complement D.1 = 1 := by rw [heq]; simp
    simpa using this
  have hall2 : ∀ C : MinimalBlockIndex G himp, onesInBlock x C.1 = 2 := by
    intro C
    have hc := onesInBlock_complement x C.1
    rw [minimalBlockIndex_ncard_eq3 G himp h3 C, hall C] at hc
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← card_filter_onesInBlock]
    simp [hall2, twoBlockComplementGuardChannel]
  · rw [← card_filter_onesInBlock]
    simp [hall2, twoBlockComplementGuardChannel]
  · rw [← card_filter_onesInBlock]
    simpa [hall2, twoBlockComplementGuardChannel] using hs

/-- The singleton component contains no row with two distinct true entries. -/
theorem not_hasTwoTrue_of_mem_twoBlockSingletonRelation
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 2)
    {x : BoolSeq n} (hx : x ∈ twoBlockSingletonRelation G himp) : ¬ HasTwoTrue x := by
  rintro ⟨p, q, hpq, hp, hq⟩
  have hpos : 0 < pairIncidenceCount (ProfileD3 G himp 0 1 1) p q := by
    unfold pairIncidenceCount
    rw [Set.ncard_pos]
    exact ⟨x, hx, hp, hq⟩
  by_cases hsame : sameMinimalBlock G himp p q
  · have hc := pairIncidenceCount_ProfileD3_sameMinimalBlock_choose_endpoint
      G himp h3 0 1 1 (by omega) p q hpq hsame
    rw [hc] at hpos
    simp [endpointSamePairChooseCountD3] at hpos
  · have hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q := by
      intro h
      exact hsame ((sameMinimalBlock_iff_minimalBlockOf_eq_D3 G himp p q).2 h)
    have hc := pairIncidenceCount_ProfileD3_different_eq_differentPairChooseCountD3
      G himp h3 0 1 1 (by omega) p q hdiff
    rw [hc] at hpos
    rw [hs] at hpos
    norm_num [D3Incidence.differentPairChooseCountD3] at hpos

/-- Every row in the complementary guard has two distinct true entries. -/
theorem hasTwoTrue_of_mem_twoBlockComplementGuard
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    {x : BoolSeq n} (hx : x ∈ twoBlockComplementGuard G himp) : HasTwoTrue x := by
  classical
  have hclass : {C | C ∈ blockOrbit G (minimalBlock G himp) ∧
      onesInBlock x.complement C = 1}.Nonempty := by
    rw [← Set.ncard_pos]
    rw [hx.2.1]
    norm_num
  obtain ⟨C, hCorbit, hCone⟩ := hclass
  let C' : MinimalBlockIndex G himp := ⟨C, hCorbit⟩
  let T : Set C' := trueEndpointsInBlock x.complement C
  have hT : T.ncard = 1 := by
    rw [ncard_trueEndpointsInBlock, hCone]
  have hTc : Tᶜ.ncard = 2 := by
    have hcard : Nat.card C' = 3 := by
      calc
        Nat.card C' = (Set.univ : Set C').ncard := by rw [Set.ncard_univ]
        _ = C.ncard := by
          apply Set.ncard_congr (fun i _ => i.1)
          · simp
          · intro i j _ _ h
            exact Subtype.ext h
          · intro i hi
            exact ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
        _ = 3 := minimalBlockIndex_ncard_eq3 G himp h3 C'
    rw [Set.ncard_compl, hT, hcard]
  obtain ⟨i, hi, j, hj, hij⟩ :=
    (Set.one_lt_ncard (s := (Tᶜ : Set C'))).mp (by omega)
  refine ⟨i.1, j.1, ?_, ?_, ?_⟩
  · exact fun h => hij (Subtype.ext h)
  · change ¬x.complement i.1 = true at hi
    cases hxi : x i.1 <;> simp [BoolSeq.complement, hxi] at hi ⊢
  · change ¬x.complement j.1 = true at hj
    cases hxj : x j.1 <;> simp [BoolSeq.complement, hxj] at hj ⊢

/-- Stabilizing the complementary guard is equivalent, via complement, to
stabilizing the ordinary `(0,2,0)` endpoint profile. -/
theorem relationStabilizer_twoBlockComplementGuard_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) :
    relationStabilizer (twoBlockComplementGuard G himp) ≤
      relationStabilizer (ProfileD3 G himp 0 2 0) := by
  intro σ hσ y
  have h := hσ y.complement
  simpa [twoBlockComplementGuard] using h

/-- The guarded union recognizes the actual block system. -/
theorem relationStabilizer_twoBlockGuardedRelation_le_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 2) :
    relationStabilizer (twoBlockGuardedRelation G himp) ≤ blockSystemStabilizer G himp := by
  intro σ hσ
  have hσB : σ ∈ relationStabilizer (twoBlockComplementGuard G himp) := by
    intro x
    constructor
    · intro hx
      have hu : x ∈ twoBlockGuardedRelation G himp := (hσ x).1 (Or.inr hx)
      rcases hu with huA | huB
      · exact False.elim ((not_hasTwoTrue_of_mem_twoBlockSingletonRelation G himp h3 hs huA)
          ((hasTwoTrue_rightAct_iff x σ).1
            (hasTwoTrue_of_mem_twoBlockComplementGuard G himp h3 hx)))
      · exact huB
    · intro hx
      have hu : x.rightAct σ ∈ twoBlockGuardedRelation G himp := (hσ x).2 (Or.inr hx)
      rcases hu with huA | huB
      · exact False.elim ((not_hasTwoTrue_of_mem_twoBlockSingletonRelation G himp h3 hs huA)
          ((hasTwoTrue_rightAct_iff x σ).2
            (hasTwoTrue_of_mem_twoBlockComplementGuard G himp h3 hx)))
      · exact huB
  apply relationStabilizer_ProfileD3_endpoint_le_blockSystemStabilizer
    G himp h3 0 2 0 (by omega) (by
      rw [hs]
      norm_num [EndpointProfileD3IncidenceNondegenerate, endpointSamePairChooseCountD3,
        D3Incidence.samePairChooseCountD3, D3Incidence.differentPairChooseCountD3])
  exact relationStabilizer_twoBlockComplementGuard_le G himp h3 hσB

/-- Exactly three of the four moved two-block components are individually
incidence-nondegenerate. -/
theorem card_endpointGoodProfileIndexD3_of_blockCount_eq_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) :
    Fintype.card (EndpointGoodProfileIndexD3 G himp) = 3 := by
  rw [Fintype.card_congr (endpointGoodProfileIndexD3EquivPure G himp 2 hs)]
  rw [Fintype.card_congr (pureEndpointGoodProfileIndexD3EquivStructural 2
    (by omega) (by omega))]
  rw [card_smallEndpointStructuralAdmissibleD3_of_ne_five 2 (by omega)]
  norm_num [SmallEndpointStructuralIndexD3, Fintype.card_sigma, Fin.sum_univ_succ]

/-- The exact wreath bound leaves three selected channels.  Either an ordinary
endpoint profile is omitted, or all three are selected and both channels of the
guarded fourth relation are omitted. -/
theorem exists_selected_channels_and_twoBlock_endpoint_or_guard
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 2)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ((∃ t : EndpointGoodProfileIndexD3 G himp, t.channelIndex G himp ∉ S) ∨
        (twoBlockSingletonChannel G himp hs ∉ S ∧
          twoBlockComplementGuardChannel G himp hs ∉ S)) := by
  classical
  obtain ⟨S, hS, hr⟩ :=
    exists_selected_profileChannels_d3_card_add_two_le_chainLength
      G himp h3 base hexact
  have hW := blockSystemStabilizer_chainLength_le_five_d3_blockCount_two
    G himp h3 hs
  have hS3 : S.card ≤ 3 := by omega
  refine ⟨S, hS3, hr, ?_⟩
  by_cases homit : ∃ t : EndpointGoodProfileIndexD3 G himp,
      t.channelIndex G himp ∉ S
  · exact Or.inl homit
  · right
    push_neg at homit
    let E : Finset (ProfileIndex G himp) :=
      Finset.univ.image (EndpointGoodProfileIndexD3.channelIndex G himp)
    have hES : E ⊆ S := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨t, _, rfl⟩ := hu
      exact homit t
    have hEcard : E.card = 3 := by
      rw [Finset.card_image_of_injective _
        (EndpointGoodProfileIndexD3.channelIndex_injective G himp)]
      simpa using card_endpointGoodProfileIndexD3_of_blockCount_eq_two G himp hs
    have hSE : S = E := by
      exact (Finset.eq_of_subset_of_card_le hES (by omega)).symm
    rw [hSE]
    constructor
    · intro hm
      rw [Finset.mem_image] at hm
      obtain ⟨t, _, ht⟩ := hm
      have hc : (t.1.2.2 : Nat) = 1 :=
        congrArg Fin.val (congrArg Prod.fst ht)
      have hb : (t.1.2.1 : Nat) = 1 :=
        congrArg Fin.val (congrArg (fun z => z.2.1) ht)
      have ha : (t.1.1 : Nat) = 0 := by
        have hsum := t.2.1
        omega
      have hn : EndpointProfileD3IncidenceNondegenerate 2 t.1.1 t.1.2.1 := by
        simpa only [hs] using t.2.2.2
      norm_num [EndpointProfileD3IncidenceNondegenerate,
        endpointSamePairChooseCountD3, D3Incidence.samePairChooseCountD3,
        D3Incidence.differentPairChooseCountD3, ha, hb] at hn
    · intro hm
      rw [Finset.mem_image] at hm
      obtain ⟨t, _, ht⟩ := hm
      have hz : (0 : Nat) = 2 := congrArg Fin.val (congrArg (fun z => z.2.2) ht)
      omega

/-- The guarded relation is nonempty. -/
theorem twoBlockGuardedRelation_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 2) :
    (twoBlockGuardedRelation G himp).Nonempty := by
  classical
  have ha : 0 ≤ blockCount G himp := Nat.zero_le _
  have hb : 1 ≤ blockCount G himp - 0 := by omega
  have hp : 0 < Fintype.card
      (BlockStateChoiceD3 (MinimalBlockIndex G himp) 0 1) := by
    rw [card_BlockStateChoiceD3]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos hb))
      (pow_pos (by decide) _)
  let q : BlockStateChoiceD3 (MinimalBlockIndex G himp) 0 1 :=
    Classical.choice (Fintype.card_pos_iff.mp hp)
  have hx := decodeBlockStateD3_mem_ProfileD3 G himp h3 0 1 1 (by omega) q
  exact ⟨decodeBlockStateD3 G himp h3 q, Or.inl hx⟩

/-- Every row of the guarded relation is moved by a nonidentity element of the
actual group. -/
theorem twoBlockGuardedRelation_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) :
    ∀ x ∈ twoBlockGuardedRelation G himp,
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  rcases hx with hx | hx
  · exact exists_mover_of_ProfileD3_endpoint G himp h3 (Or.inl (by omega)) hx
  · obtain ⟨σ, hσ, hne, hm⟩ :=
      exists_mover_of_ProfileD3_endpoint G himp h3 (Or.inl (by omega)) hx
    refine ⟨σ, hσ, hne, ?_⟩
    intro heq
    apply hm
    simpa only [complement_rightAct] using congrArg BoolSeq.complement heq

/-- Membership in the guarded relation is invariant under the actual group. -/
theorem twoBlockGuardedRelation_rightAct_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ G) (x : BoolSeq n) :
    x.rightAct σ ∈ twoBlockGuardedRelation G himp ↔
      x ∈ twoBlockGuardedRelation G himp := by
  have hσW := le_blockSystemStabilizer G himp hσ
  have hprofile (y : BoolSeq n) (a b c : Nat) :
      y.rightAct σ ∈ ProfileD3 G himp a b c ↔ y ∈ ProfileD3 G himp a b c := by
    rw [mem_ProfileD3_iff, mem_ProfileD3_iff]
    simp_rw [ncard_blockClass_rightAct_eq G himp σ hσW y]
  constructor
  · rintro (hx | hx)
    · exact Or.inl ((hprofile x 0 1 1).1 hx)
    · exact Or.inr ((hprofile x.complement 0 2 0).1 (by
        simpa [twoBlockComplementGuard] using hx))
  · rintro (hx | hx)
    · exact Or.inl ((hprofile x 0 1 1).2 hx)
    · exact Or.inr (by
        change (x.rightAct σ).complement ∈ ProfileD3 G himp 0 2 0
        rw [← complement_rightAct]
        exact (hprofile x.complement 0 2 0).2 hx)

/-- Insert identity rows on the guarded relation. -/
noncomputable def twoBlockGuardedIdentityInsertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ twoBlockGuardedRelation G himp then x else base x

theorem twoBlockGuardedIdentityInsertion_isGMap
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hbase : IsGMap G base) :
    IsGMap G (twoBlockGuardedIdentityInsertion G himp base) := by
  classical
  intro σ hσ x
  have hm := twoBlockGuardedRelation_rightAct_iff G himp σ hσ x
  by_cases hx : x ∈ twoBlockGuardedRelation G himp
  · simp [twoBlockGuardedIdentityInsertion, hx, hm.2 hx]
  · have hx' : x.rightAct σ ∉ twoBlockGuardedRelation G himp := fun h => hx (hm.1 h)
    unfold twoBlockGuardedIdentityInsertion
    rw [if_neg hx', if_neg hx, hbase σ hσ x]

@[simp] theorem twoBlockGuardedIdentityInsertion_fixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hfpf : FixedPointFree base) (x : BoolSeq n) :
    twoBlockGuardedIdentityInsertion G himp base x = x ↔
      x ∈ twoBlockGuardedRelation G himp := by
  classical
  by_cases hx : x ∈ twoBlockGuardedRelation G himp
  · simp [twoBlockGuardedIdentityInsertion, hx]
  · simp [twoBlockGuardedIdentityInsertion, hx, hfpf x]

/-- Away from its two channels, guarded identity insertion preserves the
symmetries of every selected exhaustive channel. -/
theorem mem_Sym_profileChannel_of_twoBlock_guarded_insertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 2)
    (base : BoolSeq n → BoolSeq n) (u : ProfileIndex G himp)
    (hAu : twoBlockSingletonChannel G himp hs ≠ u)
    (hBu : twoBlockComplementGuardChannel G himp hs ≠ u)
    (τ : Equiv.Perm (Fin n)) (hτW : τ ∈ blockSystemStabilizer G himp)
    (hτq : τ ∈ Sym (twoBlockGuardedIdentityInsertion G himp base)) :
    τ ∈ Sym (profileChannel G himp base u) := by
  classical
  intro x
  have hu := mem_indexedProfile_rightAct_iff G himp τ hτW u x
  by_cases hxu : x ∈ indexedProfile G himp u
  · have hxuτ := hu.2 hxu
    have hxR : x ∉ twoBlockGuardedRelation G himp := by
      rintro (hx | hx)
      · exact hAu (indexedProfile_eq_index_of_mem G himp
          (mem_singletonChannel_of_mem_twoBlockSingletonRelation G himp hs hx) hxu)
      · exact hBu (indexedProfile_eq_index_of_mem G himp
          (mem_complementGuardChannel_of_mem_twoBlockComplementGuard G himp h3 hs hx) hxu)
    have hxτR : x.rightAct τ ∉ twoBlockGuardedRelation G himp := by
      rintro (hx | hx)
      · exact hAu (indexedProfile_eq_index_of_mem G himp
          (mem_singletonChannel_of_mem_twoBlockSingletonRelation G himp hs hx) hxuτ)
      · exact hBu (indexedProfile_eq_index_of_mem G himp
          (mem_complementGuardChannel_of_mem_twoBlockComplementGuard G himp h3 hs hx) hxuτ)
    simpa [profileChannel, twoBlockGuardedIdentityInsertion, hxu, hxuτ, hxR, hxτR]
      using hτq x
  · have hxuτ : x.rightAct τ ∉ indexedProfile G himp u := fun h => hxu (hu.1 h)
    simp only [profileChannel, if_neg hxuτ, if_neg hxu]
    funext i
    rfl

/-- Actual two-block D3 terminal from an exact fixed-point-free base. -/
theorem imprimitive_d3_noNo_of_exact_fpf_base_blockCount_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 2)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσ
    exact (show σ ∈ Sym base by simpa [hexact] using hσ)
  obtain ⟨S, _hS, hr, homit | hguard⟩ :=
    exists_selected_channels_and_twoBlock_endpoint_or_guard G himp h3 hs base hexact
  · obtain ⟨t, htS⟩ := homit
    let q := endpointProfileD3IdentityInsertion G himp base t
    have hqG := endpointProfileD3IdentityInsertion_isGMap G himp base hbase t
    have hfix (x : BoolSeq n) : q x = x ↔
        x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 :=
      endpointProfileD3IdentityInsertion_fixed_iff G himp base hfpf t x
    have hSymLe : Sym q ≤ G := by
      intro τ hτq
      have hτR : τ ∈ relationStabilizer
          (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) := by
        have hh := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
        intro x
        rw [← hfix (x.rightAct τ), ← hfix x]
        exact hh x
      have hτW := endpointGoodProfileD3_stabilizer_le G himp h3 t hτR
      apply hr τ hτW
      intro u hu
      exact mem_Sym_profileChannel_of_endpoint_d3_insertion G himp base t u
        (fun h => htS (h ▸ hu)) τ hτW hτq
    have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
    refine ⟨q, hSym, ?_⟩
    constructor
    · obtain ⟨x, hx⟩ := endpointGoodProfileD3_nonempty G himp h3 t
      exact ⟨x, (hfix x).2 hx⟩
    · intro x hx
      have hp := (hfix x).1 hx
      obtain ⟨σ, hσ, hne, hm⟩ := endpointGoodProfileD3_every_row_moved G himp h3 t x hp
      exact ⟨σ, by simpa [hSym] using hσ, hne, hm⟩
  · let q := twoBlockGuardedIdentityInsertion G himp base
    have hqG := twoBlockGuardedIdentityInsertion_isGMap G himp base hbase
    have hfix (x : BoolSeq n) : q x = x ↔ x ∈ twoBlockGuardedRelation G himp :=
      twoBlockGuardedIdentityInsertion_fixed_iff G himp base hfpf x
    have hSymLe : Sym q ≤ G := by
      intro τ hτq
      have hτR : τ ∈ relationStabilizer (twoBlockGuardedRelation G himp) := by
        have hh := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
        intro x
        rw [← hfix (x.rightAct τ), ← hfix x]
        exact hh x
      have hτW := relationStabilizer_twoBlockGuardedRelation_le_blockSystemStabilizer
        G himp h3 hs hτR
      apply hr τ hτW
      intro u hu
      exact mem_Sym_profileChannel_of_twoBlock_guarded_insertion G himp h3 hs base u
        (fun h => hguard.1 (h ▸ hu)) (fun h => hguard.2 (h ▸ hu)) τ hτW hτq
    have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
    refine ⟨q, hSym, ?_⟩
    constructor
    · obtain ⟨x, hx⟩ := twoBlockGuardedRelation_nonempty G himp h3 hs
      exact ⟨x, (hfix x).2 hx⟩
    · intro x hx
      have hp := (hfix x).1 hx
      obtain ⟨σ, hσ, hne, hm⟩ :=
        twoBlockGuardedRelation_every_row_moved G himp h3 x hp
      exact ⟨σ, by simpa [hSym] using hσ, hne, hm⟩

/-- Actual representable two-block D3 terminal. -/
theorem imprimitive_d3_noNo_of_representable_blockCount_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 2)
    (_hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G := G) hrep with hFPF | hNoNo
  · obtain ⟨base, hexact, hfpf⟩ := hFPF
    exact imprimitive_d3_noNo_of_exact_fpf_base_blockCount_two
      G himp h3 hs base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive

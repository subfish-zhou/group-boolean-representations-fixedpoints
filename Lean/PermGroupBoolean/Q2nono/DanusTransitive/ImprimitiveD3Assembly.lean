import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3WreathChain
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Final

/-!
# Actual D3 profile-family assembly

This file closes the group-theoretic/channel/insertion part of the three-point
block argument.  The finite family is the type of all positive, exactly
incidence-nondegenerate `(a,b,c)` profiles.  A cardinal hypothesis is exposed
explicitly; thus the remaining issue is purely the Nat frontier for that family.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open BooleanQ2.DanusIntransitive
open D3Incidence

variable {n : Nat}

noncomputable local instance blockSystemStabilizerFintypeD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (blockSystemStabilizer G himp) := Fintype.ofFinite _

/-- The finite family of endpoint-augmented, incidence-nondegenerate D3
profiles. Singleton blocks already make every row nonconstant, so an empty-block
count is not required when `b > 0`. -/
def GoodProfileIndexD3 (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) :=
  {t : Fin (blockCount G himp + 1) × Fin (blockCount G himp + 1) ×
      Fin (blockCount G himp + 1) //
    (t.1 : Nat) + (t.2.1 : Nat) + (t.2.2 : Nat) = blockCount G himp ∧
    (0 < (t.2.1 : Nat) ∨ (0 < (t.1 : Nat) ∧ 0 < (t.2.2 : Nat))) ∧
    ProfileD3IncidenceNondegenerate (blockCount G himp) t.1 t.2.1}

noncomputable instance goodProfileIndexD3Fintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (GoodProfileIndexD3 G himp) := by
  classical
  exact Fintype.ofInjective Subtype.val Subtype.val_injective

/-- The old exhaustive channel index recording `(count 0,count 1,count 2)`
associated to a D3 profile. -/
def GoodProfileIndexD3.channelIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (t : GoodProfileIndexD3 G himp) : ProfileIndex G himp :=
  (⟨t.1.2.2, by omega⟩, ⟨t.1.2.1, by omega⟩, ⟨0, by omega⟩)

/-- Different positive triples give different exhaustive channel indices. -/
theorem GoodProfileIndexD3.channelIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Function.Injective (GoodProfileIndexD3.channelIndex G himp) := by
  intro t u h
  have hc : (t.1.2.2 : Nat) = u.1.2.2 :=
    congrArg Fin.val (congrArg Prod.fst h)
  have hb : (t.1.2.1 : Nat) = u.1.2.1 :=
    congrArg Fin.val (congrArg (fun z => z.2.1) h)
  have hst := t.2.1
  have hsu := u.2.1
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Prod.ext
    · apply Fin.ext
      exact hb
    · apply Fin.ext
      exact hc

/-- Membership in a D3 profile implies membership in its exhaustive channel
profile (the latter records counts zero, one and two). -/
theorem mem_indexedProfile_channelIndex_of_mem_ProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (t : GoodProfileIndexD3 G himp) {x : BoolSeq n}
    (hx : x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) :
    x ∈ indexedProfile G himp (t.channelIndex G himp) := by
  exact ⟨hx.2.2.1, hx.2.1, hx.2.2.2⟩

/-- Every good profile is inhabited by an actual row. -/
theorem goodProfileD3_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (t : GoodProfileIndexD3 G himp) :
    (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2).Nonempty := by
  classical
  let a : Nat := t.1.1
  let b : Nat := t.1.2.1
  let c : Nat := t.1.2.2
  have ha : a ≤ blockCount G himp := by omega
  have hb : b ≤ blockCount G himp - a := by
    have hab : a + b ≤ blockCount G himp := by
      dsimp [a, b]
      have hs := t.2.1
      omega
    exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hab)
  have hp : 0 < Fintype.card (BlockStateChoiceD3 (MinimalBlockIndex G himp) a b) := by
    rw [card_BlockStateChoiceD3]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos hb))
      (pow_pos (by decide) _)
  let q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b :=
    Classical.choice (Fintype.card_pos_iff.mp hp)
  exact ⟨decodeBlockStateD3 G himp h3 q,
    decodeBlockStateD3_mem_ProfileD3 G himp h3 a b c t.2.1 q⟩

/-- Every row in a good profile is genuinely moved. -/
theorem goodProfileD3_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (t : GoodProfileIndexD3 G himp) :
    ∀ x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2,
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  exact exists_mover_of_ProfileD3_endpoint G himp h3 t.2.2.1 hx

/-- A good actual D3 profile recognizes the actual block system. -/
theorem goodProfileD3_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (t : GoodProfileIndexD3 G himp) :
    relationStabilizer (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) ≤
      blockSystemStabilizer G himp :=
  relationStabilizer_ProfileD3_le_blockSystemStabilizer G himp h3 _ _ _
    t.2.1 t.2.2.2

/-- HB gives the unconditional ambient `6s-3` budget.  A faithful wreath
coordinate bound can later replace this lemma without changing the assembly. -/
theorem blockSystemStabilizer_chainLength_le_six_mul_blockCount_sub_three
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤
      6 * blockCount G himp - 3 := by
  classical
  have hn : 2 ≤ n := by
    obtain ⟨i, hi⟩ := (minimalBlock_spec G himp).1
    have hnpos : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hground := ground_card_eq_three_mul_blockCount G himp h3
    omega
  calc
    subgroupChainLength (blockSystemStabilizer G himp) ≤
        subgroupChainLength (Equiv.Perm (Fin n)) :=
      subgroupChainLength_mono_injective
        (Subgroup.subtype (blockSystemStabilizer G himp))
        (Subgroup.subtype_injective (blockSystemStabilizer G himp))
    _ ≤ 2 * n - 3 := subgroupChainLength_perm_fin_le_of_HB HB n hn
    _ = 6 * blockCount G himp - 3 := by
      have hground := ground_card_eq_three_mul_blockCount G himp h3
      omega

/-- In the imprimitive case the greedy suffix chain starts above a copy of `G`.
The two genuine bottom steps in `G` therefore sharpen the usual greedy estimate
by two. -/
theorem exists_selected_profileChannels_d3_card_add_two_le_chainLength
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card + 2 ≤ subgroupChainLength (blockSystemStabilizer G himp) ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G := by
  classical
  let W := blockSystemStabilizer G himp
  let Recovers : Finset (ProfileIndex G himp) → Prop := fun S =>
    ∀ τ : Equiv.Perm (Fin n), τ ∈ W →
      (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G
  have hex : ∃ k : Nat, ∃ S : Finset (ProfileIndex G himp),
      S.card = k ∧ Recovers S := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
    intro τ hτ hall
    exact (all_profileChannels_recover_inside_blockSystemStabilizer
      G himp base hexact τ hτ).1 (fun u => hall u (Finset.mem_univ u))
  let k := Nat.find hex
  obtain ⟨S, hSk, hrecover⟩ := Nat.find_spec hex
  change S.card = k at hSk
  have hminimal : ∀ T : Finset (ProfileIndex G himp),
      T.card < k → ¬ Recovers T := by
    intro T hT hrec
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨T, rfl, hrec⟩)) hT
  have hcardS : Fintype.card S = k := by simpa using hSk
  let e : S ≃ Fin k := (Fintype.equivFin S).trans (finCongr hcardS)
  let C : Fin (k + 1) → Subgroup W :=
    fun t => SuffixProfileStabilizer himp base S k e t
  have hC : ∀ i : Fin k, C i.castSucc < C i.succ := by
    intro i
    let c : ProfileIndex G himp := (e.symm i).1
    have hcS : c ∈ S := (e.symm i).2
    have herasecard : (S.erase c).card < k := by
      rw [Finset.card_erase_of_mem hcS, hSk]
      apply Nat.sub_lt
      · exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      · exact Nat.zero_lt_one
    have hnrec : ¬ Recovers (S.erase c) := hminimal _ herasecard
    simp only [Recovers] at hnrec
    push_neg at hnrec
    obtain ⟨τ, hτW, hτerase, hτG⟩ := hnrec
    let τW : W := ⟨τ, hτW⟩
    have hmemSucc : τW ∈ C i.succ := by
      intro j hj
      apply hτerase (e.symm j).1
      apply Finset.mem_erase.mpr
      refine ⟨?_, (e.symm j).2⟩
      intro heq
      have heqsub : e.symm j = e.symm i := Subtype.ext heq
      have hji : j = i := e.symm.injective heqsub
      subst j
      simp at hj
    have hnotMem : τW ∉ C i.castSucc := by
      intro hmem
      apply hτG
      apply hrecover τ hτW
      intro d hdS
      by_cases hdc : d = c
      · subst d
        exact hmem i (by simp)
      · exact hτerase d (Finset.mem_erase.mpr ⟨hdc, hdS⟩)
    refine lt_of_le_of_ne ?_ ?_
    · intro ρ hρ j hj
      exact hρ j (Nat.le_trans (Nat.le_succ i.val) hj)
    · intro heq
      apply hnotMem
      rw [heq]
      exact hmemSucc
  let K : Subgroup W := C 0
  let gHom : G →* K :=
    { toFun := fun σ => ⟨⟨σ.1, le_blockSystemStabilizer G himp σ.2⟩, by
          intro j _
          apply mem_Sym_profileChannel_of_mem_Sym_base G himp base σ.1
            (le_blockSystemStabilizer G himp σ.2)
          rw [hexact]
          exact σ.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hgHom : Function.Injective gHom := by
    intro σ τ h
    exact Subtype.ext (congrArg (fun z : K => (z.1.1 : Equiv.Perm (Fin n))) h)
  letI : Fintype K := Fintype.ofFinite K
  have hGtwo : 2 ≤ subgroupChainLength G :=
    subgroup_chain_le_length G
      (imprimitive_hasSubgroupChain_two G himp (by omega))
  have hKtwo : 2 ≤ subgroupChainLength K :=
    hGtwo.trans (subgroupChainLength_mono_injective gHom hgHom)
  have hsuffix : subgroupChainLength K + k ≤ subgroupChainLength W :=
    BooleanQ2.DanusIntransitive.subgroupChainLength_ge_add_of_suffix K C hC rfl
  refine ⟨S, ?_, hrecover⟩
  change S.card + 2 ≤ subgroupChainLength W
  rw [hSk]
  omega

/-- A family selected greedily from the actual exhaustive channels recovers the
exact base inside the block stabilizer.  The genuine two-step bottom chain
improves the faithful wreath budget from `4s-3` to `4s-5`. -/
theorem exists_selected_profileChannels_d3
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 4 * blockCount G himp - 3 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G := by
  obtain ⟨S, hS, hr⟩ :=
    exists_selected_profileChannels_d3_card_add_two_le_chainLength
      G himp h3 base hexact
  refine ⟨S, ?_, hr⟩
  have hW := blockSystemStabilizer_chainLength_le_four_mul_blockCount_sub_three_d3
    HB G himp h3
  omega

/-- If the good-profile family beats the ambient budget, one actual good D3
profile has an exhaustive channel index omitted by the greedy family. -/
theorem exists_selected_channels_and_omitted_goodProfileD3
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (hlarge : 4 * blockCount G himp - 3 < Fintype.card (GoodProfileIndexD3 G himp))
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 4 * blockCount G himp - 3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : GoodProfileIndexD3 G himp, t.channelIndex G himp ∉ S := by
  classical
  obtain ⟨S, hS, hr⟩ := exists_selected_profileChannels_d3 HB G himp h3 base hexact
  refine ⟨S, hS, hr, ?_⟩
  by_contra h
  push_neg at h
  let f : GoodProfileIndexD3 G himp → S := fun t => ⟨t.channelIndex G himp, h t⟩
  have hle : Fintype.card (GoodProfileIndexD3 G himp) ≤ S.card := by
    simpa using Fintype.card_le_of_injective f (fun x y hxy =>
      GoodProfileIndexD3.channelIndex_injective G himp
        (congrArg (fun z : S => z.1) hxy))
  exact (Nat.not_lt_of_ge (hle.trans hS)) hlarge

/-- Insert identity on one actual D3 profile. -/
noncomputable def profileD3IdentityInsertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (t : GoodProfileIndexD3 G himp) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 then x else base x

/-- The corrected insertion is a G-map. -/
theorem profileD3IdentityInsertion_isGMap
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hbase : IsGMap G base)
    (t : GoodProfileIndexD3 G himp) :
    IsGMap G (profileD3IdentityInsertion G himp base t) := by
  classical
  intro σ hσ x
  have hσW := le_blockSystemStabilizer G himp hσ
  have hm (y : BoolSeq n) :
      y.rightAct σ ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 ↔
      y ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 := by
    rw [mem_ProfileD3_iff, mem_ProfileD3_iff]
    simp_rw [ncard_blockClass_rightAct_eq G himp σ hσW y]
  by_cases hx : x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2
  · simp [profileD3IdentityInsertion, hx, (hm x).2 hx]
  · have hx' := fun h => hx ((hm x).1 h)
    unfold profileD3IdentityInsertion
    rw [if_neg hx', if_neg hx, hbase σ hσ x]

@[simp] theorem profileD3IdentityInsertion_fixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hfpf : FixedPointFree base)
    (t : GoodProfileIndexD3 G himp) (x : BoolSeq n) :
    profileD3IdentityInsertion G himp base t x = x ↔
      x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 := by
  classical
  by_cases hx : x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2
  · simp [profileD3IdentityInsertion, hx]
  · simp [profileD3IdentityInsertion, hx, hfpf x]

/-- An omitted channel remains visible through the insertion. -/
theorem mem_Sym_profileChannel_of_d3_insertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (t : GoodProfileIndexD3 G himp)
    (u : ProfileIndex G himp) (htu : t.channelIndex G himp ≠ u)
    (τ : Equiv.Perm (Fin n)) (hτW : τ ∈ blockSystemStabilizer G himp)
    (hτq : τ ∈ Sym (profileD3IdentityInsertion G himp base t)) :
    τ ∈ Sym (profileChannel G himp base u) := by
  classical
  intro x
  have hu := mem_indexedProfile_rightAct_iff G himp τ hτW u x
  have ht := mem_indexedProfile_rightAct_iff G himp τ hτW (t.channelIndex G himp) x
  by_cases hxu : x ∈ indexedProfile G himp u
  · have hxuτ := hu.2 hxu
    have hxt : x ∉ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 := by
      intro hxd
      have hxi := mem_indexedProfile_channelIndex_of_mem_ProfileD3 G himp t hxd
      exact htu (indexedProfile_eq_index_of_mem G himp hxi hxu)
    have hxtτ : x.rightAct τ ∉ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 := by
      intro hxd
      have hi := mem_indexedProfile_channelIndex_of_mem_ProfileD3 G himp t hxd
      exact hxt (by
        rw [mem_ProfileD3_iff]
        rw [mem_ProfileD3_iff] at hxd
        simpa only [ncard_blockClass_rightAct_eq G himp τ hτW x] using hxd)
    simpa [profileChannel, profileD3IdentityInsertion, hxu, hxuτ, hxt, hxtτ]
      using hτq x
  · have hxuτ : x.rightAct τ ∉ indexedProfile G himp u := fun h => hxu (hu.1 h)
    simp only [profileChannel, if_neg hxuτ, if_neg hxu]
    funext i
    rfl

/-- Actual D3 NoNo from an exact FPF base and a family beating the explicit
ambient channel budget. -/
theorem imprimitive_d3_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (hlarge : 4 * blockCount G himp - 3 < Fintype.card (GoodProfileIndexD3 G himp))
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσ
    exact (show σ ∈ Sym base by simpa [hexact] using hσ)
  obtain ⟨S, hS, hr, t, htS⟩ :=
    exists_selected_channels_and_omitted_goodProfileD3 HB G himp h3 hlarge base hexact
  let q := profileD3IdentityInsertion G himp base t
  have hqG := profileD3IdentityInsertion_isGMap G himp base hbase t
  have hfix (x : BoolSeq n) : q x = x ↔
      x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 :=
    profileD3IdentityInsertion_fixed_iff G himp base hfpf t x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτR : τ ∈ relationStabilizer
        (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) := by
      have hh := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact hh x
    have hτW := goodProfileD3_stabilizer_le G himp h3 t hτR
    apply hr τ hτW
    intro u hu
    exact mem_Sym_profileChannel_of_d3_insertion G himp base t u
      (fun h => htS (h ▸ hu)) τ hτW hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  exact (IdentityInsertionNoNoCert.mk q
    (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) hSym hfix
    (goodProfileD3_nonempty G himp h3 t)
    (goodProfileD3_every_row_moved G himp h3 t)).compile

/-- Corrected representable-to-NoNo wrapper. -/
theorem imprimitive_d3_noNo_of_large_good_family_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (hlarge : 4 * blockCount G himp - 3 < Fintype.card (GoodProfileIndexD3 G himp))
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
    exact imprimitive_d3_noNo_of_exact_fpf_base HB G himp h3 hlarge base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive

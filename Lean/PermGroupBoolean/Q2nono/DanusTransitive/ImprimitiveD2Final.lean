import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Omitted
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveSubgroupChain
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2TwoBlocks
import PermGroupBoolean.Q2.TailFSurgeryAssemble
import PermGroupBoolean.Q2nono.Q2NonoDirect_n6

/-!
# Final two-point-block no-no assembly

An omitted recognizable profile is inserted pointwise as the fixed set of an
exact fixed-point-free base.  The selected profile channels retain all of the
base symmetries needed to recover the group.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open BooleanQ2.DanusIntransitive

variable {n : Nat}


/-- Distinct bounded indices select disjoint actual profile fibres. -/
theorem indexedProfile_eq_index_of_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {u v : ProfileIndex G himp} {x : BoolSeq n}
    (hu : x ∈ indexedProfile G himp u)
    (hv : x ∈ indexedProfile G himp v) : u = v := by
  apply Prod.ext
  · apply Fin.ext
    exact hu.1.symm.trans hv.1
  · apply Prod.ext
    · apply Fin.ext
      exact hu.2.1.symm.trans hv.2.1
    · apply Fin.ext
      exact hu.2.2.symm.trans hv.2.2

/-- Insert the identity exactly on one actual profile. -/
noncomputable def profileIdentityInsertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (t : ProfileIndex G himp) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ indexedProfile G himp t then x else base x

/-- The profile insertion remains equivariant for the original group. -/
theorem profileIdentityInsertion_isGMap
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hbase : IsGMap G base)
    (t : ProfileIndex G himp) :
    IsGMap G (profileIdentityInsertion G himp base t) := by
  classical
  intro σ hσG x
  have hσW : σ ∈ blockSystemStabilizer G himp :=
    le_blockSystemStabilizer G himp hσG
  have hmem := mem_indexedProfile_rightAct_iff G himp σ hσW t x
  by_cases hx : x ∈ indexedProfile G himp t
  · have hxσ := hmem.2 hx
    simp [profileIdentityInsertion, hx, hxσ]
  · have hxσ : x.rightAct σ ∉ indexedProfile G himp t :=
      fun h => hx (hmem.1 h)
    simp [profileIdentityInsertion, hx, hxσ, hbase σ hσG x]

/-- With an FPF base, the fixed set of the insertion is exactly the inserted
actual profile. -/
theorem profileIdentityInsertion_fixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hfpf : FixedPointFree base)
    (t : ProfileIndex G himp) (x : BoolSeq n) :
    profileIdentityInsertion G himp base t x = x ↔
      x ∈ indexedProfile G himp t := by
  classical
  by_cases hx : x ∈ indexedProfile G himp t
  · simp [profileIdentityInsertion, hx]
  · simp [profileIdentityInsertion, hx, hfpf x]

/-- A symmetry of a map preserves its fixed set. -/
theorem mem_relationStabilizer_fixSet_of_mem_Sym
    (q : BoolSeq n → BoolSeq n) (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ Sym q) :
    τ ∈ relationStabilizer (fixSet q) := by
  intro x
  change q (x.rightAct τ) = x.rightAct τ ↔ q x = x
  rw [hτ x]
  constructor
  · intro h
    have h' := congrArg (fun y => y.rightAct τ⁻¹) h
    simpa [← BoolSeq.rightAct_mul] using h'
  · intro h
    rw [h]

/-- On every selected profile other than the inserted one, a symmetry of the
insertion lying in the block-system stabilizer is still a symmetry of the
corresponding base channel. -/
theorem mem_Sym_profileChannel_of_insertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (t u : ProfileIndex G himp)
    (htu : t ≠ u) (τ : Equiv.Perm (Fin n))
    (hτW : τ ∈ blockSystemStabilizer G himp)
    (hτq : τ ∈ Sym (profileIdentityInsertion G himp base t)) :
    τ ∈ Sym (profileChannel G himp base u) := by
  classical
  intro x
  have hu := mem_indexedProfile_rightAct_iff G himp τ hτW u x
  have ht := mem_indexedProfile_rightAct_iff G himp τ hτW t x
  by_cases hxu : x ∈ indexedProfile G himp u
  · have hxuτ := hu.2 hxu
    have hxt : x ∉ indexedProfile G himp t := by
      intro h
      exact htu (indexedProfile_eq_index_of_mem G himp h hxu)
    have hxtτ : x.rightAct τ ∉ indexedProfile G himp t := by
      intro h
      exact hxt (ht.1 h)
    simpa [profileChannel, profileIdentityInsertion, hxu, hxuτ, hxt, hxtτ]
      using hτq x
  · have hxuτ : x.rightAct τ ∉ indexedProfile G himp u :=
      fun h => hxu (hu.1 h)
    simp only [profileChannel, if_neg hxuτ, if_neg hxu]
    funext i
    rfl

/-- Explicit-base final assembly: an exact FPF table yields an actual no-no
representative in the two-point-block branch with at least seven blocks. -/
theorem imprimitive_d2_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 7 ≤ blockCount G himp)
    (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσG
    have hσ : σ ∈ Sym base := by simpa [hexact] using hσG
    exact hσ
  obtain ⟨S, _hScard, hrecover, t, htS, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_seven
      HB G himp h2 hs base hexact
  let q := profileIdentityInsertion G himp base t.1
  have hqG : IsGMap G q :=
    profileIdentityInsertion_isGMap G himp base hbase t.1
  have hfix (x : BoolSeq n) : q x = x ↔ x ∈ indexedProfile G himp t.1 :=
    profileIdentityInsertion_fixed_iff G himp base hfpf t.1 x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedProfile G himp t.1) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro u huS
    apply mem_Sym_profileChannel_of_insertion G himp base t.1 u
    · intro heq
      apply htS
      simpa [heq] using huS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  exact (IdentityInsertionNoNoCert.mk q (indexedProfile G himp t.1)
    hSym hfix htNonempty htMoved).compile

/-- At exactly six blocks, nontriviality makes the recovering channel family
strictly smaller than the sharp fifteen-profile family, so the same safe fixed
orbit insertion closes the FPF branch. -/
theorem imprimitive_d2_noNo_of_exact_fpf_base_of_six
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 6) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσG
    have hσ : σ ∈ Sym base := by simpa [hexact] using hσG
    exact hσ
  obtain ⟨S, _hScard, hrecover, t, htS, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_six
      HB G himp h2 hs hne base hexact
  let q := profileIdentityInsertion G himp base t.1
  have hqG : IsGMap G q :=
    profileIdentityInsertion_isGMap G himp base hbase t.1
  have hfix (x : BoolSeq n) : q x = x ↔ x ∈ indexedProfile G himp t.1 :=
    profileIdentityInsertion_fixed_iff G himp base hfpf t.1 x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedProfile G himp t.1) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro u huS
    apply mem_Sym_profileChannel_of_insertion G himp base t.1 u
    · intro heq
      apply htS
      simpa [heq] using huS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  exact (IdentityInsertionNoNoCert.mk q (indexedProfile G himp t.1)
    hSym hfix htNonempty htMoved).compile

/-- At exactly five blocks, the prime-factor wreath budget makes the recovering
channel family strictly smaller than the ten usable profiles. -/
theorem imprimitive_d2_noNo_of_exact_fpf_base_of_five
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 5) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσG
    have hσ : σ ∈ Sym base := by simpa [hexact] using hσG
    exact hσ
  obtain ⟨S, _hScard, hrecover, t, htS, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_five
      HB G himp h2 hs hne base hexact
  let q := profileIdentityInsertion G himp base t.1
  have hqG : IsGMap G q :=
    profileIdentityInsertion_isGMap G himp base hbase t.1
  have hfix (x : BoolSeq n) : q x = x ↔ x ∈ indexedProfile G himp t.1 :=
    profileIdentityInsertion_fixed_iff G himp base hfpf t.1 x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedProfile G himp t.1) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro u huS
    apply mem_Sym_profileChannel_of_insertion G himp base t.1 u
    · intro heq
      apply htS
      simpa [heq] using huS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  exact (IdentityInsertionNoNoCert.mk q (indexedProfile G himp t.1)
    hSym hfix htNonempty htMoved).compile

/-- At exactly four blocks, orbit--stabilizer sharpens the relative prime-rank
budget enough to omit one of the six usable profiles. -/
theorem imprimitive_d2_noNo_of_exact_fpf_base_of_four
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 4) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσG
    have hσ : σ ∈ Sym base := by simpa [hexact] using hσG
    exact hσ
  obtain ⟨S, _hScard, hrecover, t, htS, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_four
      G himp h2 hs hne base hexact
  let q := profileIdentityInsertion G himp base t.1
  have hqG : IsGMap G q :=
    profileIdentityInsertion_isGMap G himp base hbase t.1
  have hfix (x : BoolSeq n) : q x = x ↔ x ∈ indexedProfile G himp t.1 :=
    profileIdentityInsertion_fixed_iff G himp base hfpf t.1 x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedProfile G himp t.1) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro u huS
    apply mem_Sym_profileChannel_of_insertion G himp base t.1 u
    · intro heq
      apply htS
      simpa [heq] using huS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  exact (IdentityInsertionNoNoCert.mk q (indexedProfile G himp t.1)
    hSym hfix htNonempty htMoved).compile

/-- Actual `d = 2`, `blockCount = 6` no-no theorem.  The representability
surgery dichotomy either already gives a no-no map or gives the exact FPF base
consumed by the sharp structural channel argument above. -/
theorem imprimitive_d2_noNo_of_six_blocks_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 6)
    (hne : G ≠ ⊥)
    (hrep : Representable G) :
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
    exact imprimitive_d2_noNo_of_exact_fpf_base_of_six
      HB G himp h2 hs hne base hexact hfpf
  · exact hNoNo

/-- Actual `d = 2`, `blockCount = 5` no-no theorem. -/
theorem imprimitive_d2_noNo_of_five_blocks_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 5)
    (hne : G ≠ ⊥)
    (hrep : Representable G) :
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
    exact imprimitive_d2_noNo_of_exact_fpf_base_of_five
      HB G himp h2 hs hne base hexact hfpf
  · exact hNoNo

/-- Actual `d = 2`, `blockCount = 2` theorem.  Block arithmetic identifies the
ground set with `Fin 4`; faithful wreath coordinates then give the structural
order-four/order-eight split. -/
theorem imprimitive_d2_noNo_of_two_blocks_HB
    (_HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 2)
    (hne : G ≠ ⊥)
    (hrep : Representable G) :
    NoNoRepresentable G := by
  have hn : n = 4 := by
    have hground := ground_card_eq_two_mul_blockCount G himp h2
    omega
  subst n
  exact imprimitive_d2_noNo_of_two_blocks_structural G himp h2 hs

/-- Actual `d = 2`, `blockCount = 4` no-no theorem. -/
theorem imprimitive_d2_noNo_of_four_blocks_HB
    (_HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 4)
    (hne : G ≠ ⊥)
    (hrep : Representable G) :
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
    exact imprimitive_d2_noNo_of_exact_fpf_base_of_four
      G himp h2 hs hne base hexact hfpf
  · exact hNoNo

/-- Direct corrected `d = 2`, `s ≥ 18` branch.  The closed Q2 dichotomy either
already supplies a no-no representative or supplies the exact FPF base consumed
by the profile insertion above. -/
theorem imprimitive_d2_noNo_of_eighteen_blocks_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 18 ≤ blockCount G himp)
    (_hne : G ≠ ⊥)
    (hrep : Representable G) :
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
    exact imprimitive_d2_noNo_of_exact_fpf_base
      HB G himp h2 (by omega) base hexact hfpf
  · exact hNoNo

/-- Direct corrected `d = 2`, `s ≥ 7` branch, using the faithful
wreath-extension chain budget. -/
theorem imprimitive_d2_noNo_of_seven_blocks_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 7 ≤ blockCount G himp)
    (_hne : G ≠ ⊥)
    (hrep : Representable G) :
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
    exact imprimitive_d2_noNo_of_exact_fpf_base
      HB G himp h2 (by omega) base hexact hfpf
  · exact hNoNo

/-- Direct corrected `d = 2`, `s ≥ 9` branch.  This compatibility entry point
is subsumed by the seven-block theorem. -/
theorem imprimitive_d2_noNo_of_nine_blocks_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 9 ≤ blockCount G himp)
    (_hne : G ≠ ⊥)
    (hrep : Representable G) :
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
    exact imprimitive_d2_noNo_of_exact_fpf_base
      HB G himp h2 (by omega) base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive

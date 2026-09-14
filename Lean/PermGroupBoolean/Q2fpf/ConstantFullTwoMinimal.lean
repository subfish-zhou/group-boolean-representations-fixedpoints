import PermGroupBoolean.Q2fpf.MapClosureOvergroupPunctureLoss

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The canonical nowhere-zero map with constant value `BoolSeq.one`. -/
noncomputable def constantFullNowhereZeroGMap
    (G : Subgroup (Equiv.Perm (Fin n))) [NeZero n] :
    NowhereZeroGMap G where
  toFun := fun _ => BoolSeq.one
  isGMap := IsGMap.const_isGMap G BoolSeq.one (by
    intro σ hσ
    simp)
  nowhereZero := by
    intro A
    exact one_ne_zero (n := n)

@[simp] theorem constantFullNowhereZeroGMap_apply
    (G : Subgroup (Equiv.Perm (Fin n))) [NeZero n] (A : BoolSeq n) :
    constantFullNowhereZeroGMap G A = BoolSeq.one :=
  rfl

theorem constantFullNowhereZeroGMap_mem_overgroupEvent
    {G H : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (_hGH : G ≤ H) :
    constantFullNowhereZeroGMap G ∈ overgroupEventFinset (n := n) (G := G) H := by
  rw [mem_overgroupEventFinset_iff, mem_overgroupEvent_iff]
  exact IsGMap.const_isGMap H BoolSeq.one (by
    intro σ hσ
    simp)

theorem overgroupFamilyEventFinset_inter_nonempty_constantFull
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (hS : ∀ H ∈ S, G ≤ H) :
    ∃ t : NowhereZeroGMap G, ∀ H ∈ S,
      t ∈ overgroupEventFinset (n := n) (G := G) H := by
  refine ⟨constantFullNowhereZeroGMap G, ?_⟩
  intro H hH
  exact constantFullNowhereZeroGMap_mem_overgroupEvent (hS H hH)

theorem card_pair_overgroupEventUnion_lt_of_eventHalfBound_of_constantFull
    {G H J : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hH : EventHalfBound (n := n) G H)
    (hJ : EventHalfBound (n := n) G J) :
    (overgroupEventFinset (n := n) (G := G) H ∪
        overgroupEventFinset (n := n) (G := G) J).card <
      Fintype.card (NowhereZeroGMap G) := by
  apply card_pair_overgroupEventUnion_lt_of_eventHalfBound_of_inter_nonempty
    (n := n) hH hJ
  refine ⟨constantFullNowhereZeroGMap G, ?_⟩
  exact Finset.mem_inter.mpr
    ⟨constantFullNowhereZeroGMap_mem_overgroupEvent hH.proper.le,
      constantFullNowhereZeroGMap_mem_overgroupEvent hJ.proper.le⟩

theorem fpfRepresentable_of_minimalProperOvergroups_card_le_two_of_mapClosure_eq
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hClosure : mapClosure G = G)
    (hCount : (minimalProperOvergroupsFinset (n := n) G).card ≤ 2) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  classical
  let S := minimalProperOvergroupsFinset (n := n) G
  have hCountS : S.card ≤ 2 := by simpa [S] using hCount
  have hS : ∀ H ∈ S, G ≤ H := by
    intro H hH
    exact (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G)
      (H := H)).1 hH |>.1.le
  by_cases h0 : S.card = 0
  · have hNonempty : Nonempty (NowhereZeroGMap G) :=
      ⟨constantFullNowhereZeroGMap G⟩
    exact exists_exactNowhereZeroGMap_of_no_minimalProperOvergroups
      (n := n) (G := G) (by simpa [S] using Finset.card_eq_zero.mp h0) hNonempty
  · have hpos : 0 < S.card := Nat.pos_of_ne_zero h0
    by_cases h1 : S.card = 1
    · obtain ⟨H, hEnum⟩ := Finset.card_eq_one.mp h1
      have hHmem : H ∈ S := by rw [hEnum]; simp
      have hHproper : G < H :=
        (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G)
          (H := H)).1 hHmem |>.1
      have hHalf := eventHalfBound_of_mapClosure_eq_of_proper
        (n := n) hClosure hHproper
      apply exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt
        (n := n) (G := G)
      rw [show minimalProperOvergroupEventUnionFinset (n := n) G =
          overgroupEventFinset (n := n) (G := G) H by
        simp [minimalProperOvergroupEventUnionFinset, S, hEnum,
          overgroupFamilyEventUnionFinset_singleton]]
      simpa [card_overgroupEventFinset (n := n) hHproper.le] using
        (show Fintype.card (NowhereZeroGMap H) <
          Fintype.card (NowhereZeroGMap G) by
            have hHpos : 0 < Fintype.card (NowhereZeroGMap H) :=
              Fintype.card_pos_iff.mpr ⟨constantFullNowhereZeroGMap H⟩
            have hBound := hHalf.bound
            omega)
    · have h2 : S.card = 2 := by omega
      obtain ⟨H, J, hHJ, hEnum⟩ := Finset.card_eq_two.mp h2
      have hHmem : H ∈ S := by rw [hEnum]; simp
      have hJmem : J ∈ S := by rw [hEnum]; simp
      have hHproper := (mem_minimalProperOvergroupsFinset_iff
        (n := n) (G := G) (H := H)).1 hHmem |>.1
      have hJproper := (mem_minimalProperOvergroupsFinset_iff
        (n := n) (G := G) (H := J)).1 hJmem |>.1
      have hHhalf := eventHalfBound_of_mapClosure_eq_of_proper
        (n := n) hClosure hHproper
      have hJhalf := eventHalfBound_of_mapClosure_eq_of_proper
        (n := n) hClosure hJproper
      apply exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt
        (n := n) (G := G)
      rw [show minimalProperOvergroupEventUnionFinset (n := n) G =
          overgroupEventFinset (n := n) (G := G) H ∪
            overgroupEventFinset (n := n) (G := G) J by
        simp [minimalProperOvergroupEventUnionFinset, S, hEnum,
          overgroupFamilyEventUnionFinset_pair]]
      exact card_pair_overgroupEventUnion_lt_of_eventHalfBound_of_constantFull
        (n := n) hHhalf hJhalf

theorem fpfRepresentable_of_representable_minimalProperOvergroups_card_le_two
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hRep : Representable G)
    (hCount : (minimalProperOvergroupsFinset (n := n) G).card ≤ 2) :
    BooleanQ2.FPFRepresentable G :=
  fpfRepresentable_of_minimalProperOvergroups_card_le_two_of_mapClosure_eq
    (n := n) (mapClosure_eq_of_representable hRep) hCount

end PermGroupBoolean.Q2fpf

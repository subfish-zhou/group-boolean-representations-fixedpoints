import PermGroupBoolean.Q2fpf.MinimalOvergroupEventCover

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Honest two-event interface: `H` is a proper overgroup of `G`, and its
event has size at most half of the ambient `NowhereZeroGMap G`. -/
structure EventHalfBound
    (G H : Subgroup (Equiv.Perm (Fin n))) : Prop where
  proper : G < H
  bound :
    2 * Fintype.card (NowhereZeroGMap H) ≤
      Fintype.card (NowhereZeroGMap G)

/-- Honest three-event interface: `H` is a proper overgroup of `G`, and its
event has size at most one third of the ambient `NowhereZeroGMap G`. -/
structure EventThirdBound
    (G H : Subgroup (Equiv.Perm (Fin n))) : Prop where
  proper : G < H
  bound :
    3 * Fintype.card (NowhereZeroGMap H) ≤
      Fintype.card (NowhereZeroGMap G)

/-- Generic two-event noncover lemma in a finite ambient type.  The common
intersection is load-bearing: it supplies the strict loss. -/
theorem card_union_lt_card_univ_of_two_mul_le_of_nonempty_inter
    {X : Type*} [Fintype X] [DecidableEq X]
    (E₁ E₂ : Finset X)
    (h₁ : 2 * E₁.card ≤ Fintype.card X)
    (h₂ : 2 * E₂.card ≤ Fintype.card X)
    (hInter : (E₁ ∩ E₂).Nonempty) :
    (E₁ ∪ E₂).card < Fintype.card X := by
  have hSum : E₁.card + E₂.card ≤ Fintype.card X := by
    omega
  have hInterPos : 1 ≤ (E₁ ∩ E₂).card := Finset.card_pos.mpr hInter
  have hCard :
      (E₁ ∪ E₂).card + (E₁ ∩ E₂).card = E₁.card + E₂.card :=
    Finset.card_union_add_card_inter E₁ E₂
  omega

/-- Generic three-event noncover lemma in a finite ambient type.  The common
triple intersection is used by deleting one shared point, forcing two units of
strict loss in the union count. -/
theorem card_union_three_lt_card_univ_of_three_mul_le_of_nonempty_inter
    {X : Type*} [Fintype X] [DecidableEq X]
    (E₁ E₂ E₃ : Finset X)
    (h₁ : 3 * E₁.card ≤ Fintype.card X)
    (h₂ : 3 * E₂.card ≤ Fintype.card X)
    (h₃ : 3 * E₃.card ≤ Fintype.card X)
    (hInter : (E₁ ∩ E₂ ∩ E₃).Nonempty) :
    (E₁ ∪ E₂ ∪ E₃).card < Fintype.card X := by
  rcases hInter with ⟨x, hx⟩
  have hx12 : x ∈ E₁ ∩ E₂ := (Finset.mem_inter.mp hx).1
  have hx3 : x ∈ E₃ := (Finset.mem_inter.mp hx).2
  have hx1 : x ∈ E₁ := (Finset.mem_inter.mp hx12).1
  have hx2 : x ∈ E₂ := (Finset.mem_inter.mp hx12).2
  have hCardPos1 : 1 ≤ E₁.card := Finset.card_pos.mpr ⟨x, hx1⟩
  have hCardPos2 : 1 ≤ E₂.card := Finset.card_pos.mpr ⟨x, hx2⟩
  have hCardPos3 : 1 ≤ E₃.card := Finset.card_pos.mpr ⟨x, hx3⟩
  have hSum : E₁.card + E₂.card + E₃.card ≤ Fintype.card X := by
    omega
  have hEraseUnion :
      insert x (E₁.erase x ∪ E₂.erase x ∪ E₃.erase x) =
        E₁ ∪ E₂ ∪ E₃ := by
    ext y
    by_cases hy : y = x
    · subst hy
      simp [hx1, hx2, hx3]
    · simp [hy, Finset.mem_union]
  have hNotMem :
      x ∉ E₁.erase x ∪ E₂.erase x ∪ E₃.erase x := by
    simp
  have hCardInsert :
      (E₁ ∪ E₂ ∪ E₃).card =
        (E₁.erase x ∪ E₂.erase x ∪ E₃.erase x).card + 1 := by
    rw [← hEraseUnion, Finset.card_insert_of_notMem hNotMem]
  have hUnion12 :
      (E₁.erase x ∪ E₂.erase x).card ≤
        (E₁.erase x).card + (E₂.erase x).card :=
    Finset.card_union_le _ _
  have hUnion123' :
      ((E₁.erase x ∪ E₂.erase x) ∪ E₃.erase x).card ≤
        (E₁.erase x ∪ E₂.erase x).card + (E₃.erase x).card :=
    Finset.card_union_le _ _
  have hUnion123 :
      (E₁.erase x ∪ E₂.erase x ∪ E₃.erase x).card ≤
        (E₁.erase x).card + (E₂.erase x).card + (E₃.erase x).card := by
    calc
      (E₁.erase x ∪ E₂.erase x ∪ E₃.erase x).card
          = ((E₁.erase x ∪ E₂.erase x) ∪ E₃.erase x).card := by
              rfl
      _ ≤ (E₁.erase x ∪ E₂.erase x).card + (E₃.erase x).card := hUnion123'
      _ ≤ ((E₁.erase x).card + (E₂.erase x).card) + (E₃.erase x).card := by
            exact Nat.add_le_add_right hUnion12 _
      _ = (E₁.erase x).card + (E₂.erase x).card + (E₃.erase x).card := by
            omega
  have hErase1 : (E₁.erase x).card = E₁.card - 1 := Finset.card_erase_of_mem hx1
  have hErase2 : (E₂.erase x).card = E₂.card - 1 := Finset.card_erase_of_mem hx2
  have hErase3 : (E₃.erase x).card = E₃.card - 1 := Finset.card_erase_of_mem hx3
  have hBound :
      (E₁ ∪ E₂ ∪ E₃).card + 2 ≤ Fintype.card X := by
    rw [hCardInsert]
    calc
      (E₁.erase x ∪ E₂.erase x ∪ E₃.erase x).card + 1 + 2
          ≤ ((E₁.erase x).card + (E₂.erase x).card + (E₃.erase x).card) + 1 + 2 := by
              have hStep :
                  (E₁.erase x ∪ E₂.erase x ∪ E₃.erase x).card + 1 ≤
                    ((E₁.erase x).card + (E₂.erase x).card + (E₃.erase x).card) + 1 :=
                Nat.add_le_add_right hUnion123 1
              have hStep' :
                  (E₁.erase x ∪ E₂.erase x ∪ E₃.erase x).card + 1 + 2 ≤
                    (((E₁.erase x).card + (E₂.erase x).card + (E₃.erase x).card) + 1) + 2 :=
                Nat.add_le_add_right hStep 2
              simpa [Nat.add_assoc] using hStep'
      _ = E₁.card + E₂.card + E₃.card := by
            rw [hErase1, hErase2, hErase3]
            omega
      _ ≤ Fintype.card X := hSum
  have hSucc :
      Nat.succ (E₁ ∪ E₂ ∪ E₃).card ≤ Fintype.card X := by
    calc
      Nat.succ (E₁ ∪ E₂ ∪ E₃).card = (E₁ ∪ E₂ ∪ E₃).card + 1 := by
        rfl
      _ ≤ (E₁ ∪ E₂ ∪ E₃).card + 2 := by
        omega
      _ ≤ Fintype.card X := by
        simpa [Nat.add_assoc] using hBound
  exact Nat.lt_of_succ_le hSucc

theorem overgroupEventFinset_inter_nonempty_of_nonempty_sup
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (_hGJ : G ≤ J)
    (hSup : Nonempty (NowhereZeroGMap (H ⊔ J))) :
    (overgroupEventFinset (n := n) (G := G) H ∩
        overgroupEventFinset (n := n) (G := G) J).Nonempty := by
  rcases hSup with ⟨t⟩
  let u : NowhereZeroGMap G :=
    restrictNowhereZeroGMap (n := n) (G := G) (H := H ⊔ J)
      (hGH.trans le_sup_left) t
  have huH : u ∈ overgroupEventFinset (n := n) (G := G) H := by
    rw [mem_overgroupEventFinset_iff]
    intro σ hσ x
    exact t.isGMap σ ((show H ≤ H ⊔ J from le_sup_left) hσ) x
  have huJ : u ∈ overgroupEventFinset (n := n) (G := G) J := by
    rw [mem_overgroupEventFinset_iff]
    intro σ hσ x
    exact t.isGMap σ ((show J ≤ H ⊔ J from le_sup_right) hσ) x
  exact ⟨u, Finset.mem_inter.mpr ⟨huH, huJ⟩⟩

theorem card_pair_overgroupEventUnion_lt_of_eventHalfBound_of_inter_nonempty
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hH : EventHalfBound (n := n) G H)
    (hJ : EventHalfBound (n := n) G J)
    (hInter :
      (overgroupEventFinset (n := n) (G := G) H ∩
          overgroupEventFinset (n := n) (G := G) J).Nonempty) :
    (overgroupEventFinset (n := n) (G := G) H ∪
        overgroupEventFinset (n := n) (G := G) J).card <
      Fintype.card (NowhereZeroGMap G) := by
  apply card_union_lt_card_univ_of_two_mul_le_of_nonempty_inter
  · simpa [card_overgroupEventFinset (n := n) (G := G) (H := H) hH.proper.le]
      using hH.bound
  · simpa [card_overgroupEventFinset (n := n) (G := G) (H := J) hJ.proper.le]
      using hJ.bound
  · exact hInter

theorem card_pair_overgroupEventUnion_lt_of_eventHalfBound_of_nonempty_sup
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hH : EventHalfBound (n := n) G H)
    (hJ : EventHalfBound (n := n) G J)
    (hSup : Nonempty (NowhereZeroGMap (H ⊔ J))) :
    (overgroupEventFinset (n := n) (G := G) H ∪
        overgroupEventFinset (n := n) (G := G) J).card <
      Fintype.card (NowhereZeroGMap G) := by
  apply card_pair_overgroupEventUnion_lt_of_eventHalfBound_of_inter_nonempty
    (n := n) hH hJ
  exact overgroupEventFinset_inter_nonempty_of_nonempty_sup
    (n := n) hH.proper.le hJ.proper.le hSup

theorem exists_exactNowhereZeroGMap_of_pair_minimalProperOvergroups_eventHalfBound
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hH : EventHalfBound (n := n) G H)
    (hJ : EventHalfBound (n := n) G J)
    (hSup : Nonempty (NowhereZeroGMap (H ⊔ J))) :
    Nonempty (ExactNowhereZeroGMap G) := by
  apply exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt
    (n := n) (G := G)
  simpa [minimalProperOvergroupEventUnionFinset, hEnum,
      overgroupFamilyEventUnionFinset_pair (n := n) (G := G) (H := H) (J := J)] using
    card_pair_overgroupEventUnion_lt_of_eventHalfBound_of_nonempty_sup
      (n := n) hH hJ hSup

theorem fpfRepresentable_of_pair_minimalProperOvergroups_eventHalfBound
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hH : EventHalfBound (n := n) G H)
    (hJ : EventHalfBound (n := n) G J)
    (hSup : Nonempty (NowhereZeroGMap (H ⊔ J))) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_pair_minimalProperOvergroups_eventHalfBound
    (n := n) hEnum hH hJ hSup

theorem overgroupFamilyEventUnionFinset_triple
    {G H J K : Subgroup (Equiv.Perm (Fin n))} :
    overgroupFamilyEventUnionFinset (n := n) (G := G)
        ({H, J, K} : Finset (Subgroup (Equiv.Perm (Fin n)))) =
      overgroupEventFinset (n := n) (G := G) H ∪
        overgroupEventFinset (n := n) (G := G) J ∪
        overgroupEventFinset (n := n) (G := G) K := by
  classical
  ext t
  rw [mem_overgroupFamilyEventUnionFinset_iff, Finset.mem_union, Finset.mem_union,
    mem_overgroupEventFinset_iff, mem_overgroupEventFinset_iff,
    mem_overgroupEventFinset_iff]
  simp [or_assoc]

theorem overgroupEventFinset_triple_inter_nonempty_of_nonempty_sup
    {G H J K : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (_hGJ : G ≤ J) (_hGK : G ≤ K)
    (hSup : Nonempty (NowhereZeroGMap (H ⊔ J ⊔ K))) :
    (overgroupEventFinset (n := n) (G := G) H ∩
        overgroupEventFinset (n := n) (G := G) J ∩
        overgroupEventFinset (n := n) (G := G) K).Nonempty := by
  rcases hSup with ⟨t⟩
  have hHsup : H ≤ H ⊔ J ⊔ K := le_trans le_sup_left le_sup_left
  have hJsup : J ≤ H ⊔ J ⊔ K := le_trans le_sup_right le_sup_left
  have hKsup : K ≤ H ⊔ J ⊔ K := le_sup_right
  let u : NowhereZeroGMap G :=
    restrictNowhereZeroGMap (n := n) (G := G) (H := H ⊔ J ⊔ K)
      (hGH.trans hHsup) t
  have huH : u ∈ overgroupEventFinset (n := n) (G := G) H := by
    rw [mem_overgroupEventFinset_iff]
    intro σ hσ x
    exact t.isGMap σ (hHsup hσ) x
  have huJ : u ∈ overgroupEventFinset (n := n) (G := G) J := by
    rw [mem_overgroupEventFinset_iff]
    intro σ hσ x
    exact t.isGMap σ (hJsup hσ) x
  have huK : u ∈ overgroupEventFinset (n := n) (G := G) K := by
    rw [mem_overgroupEventFinset_iff]
    intro σ hσ x
    exact t.isGMap σ (hKsup hσ) x
  exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨huH, huJ⟩, huK⟩⟩

theorem card_triple_overgroupEventUnion_lt_of_eventThirdBound_of_inter_nonempty
    {G H J K : Subgroup (Equiv.Perm (Fin n))}
    (hH : EventThirdBound (n := n) G H)
    (hJ : EventThirdBound (n := n) G J)
    (hK : EventThirdBound (n := n) G K)
    (hInter :
      (overgroupEventFinset (n := n) (G := G) H ∩
          overgroupEventFinset (n := n) (G := G) J ∩
          overgroupEventFinset (n := n) (G := G) K).Nonempty) :
    (overgroupEventFinset (n := n) (G := G) H ∪
        overgroupEventFinset (n := n) (G := G) J ∪
        overgroupEventFinset (n := n) (G := G) K).card <
      Fintype.card (NowhereZeroGMap G) := by
  apply card_union_three_lt_card_univ_of_three_mul_le_of_nonempty_inter
  · simpa [card_overgroupEventFinset (n := n) (G := G) (H := H) hH.proper.le]
      using hH.bound
  · simpa [card_overgroupEventFinset (n := n) (G := G) (H := J) hJ.proper.le]
      using hJ.bound
  · simpa [card_overgroupEventFinset (n := n) (G := G) (H := K) hK.proper.le]
      using hK.bound
  · exact hInter

theorem card_triple_overgroupEventUnion_lt_of_eventThirdBound_of_nonempty_sup
    {G H J K : Subgroup (Equiv.Perm (Fin n))}
    (hH : EventThirdBound (n := n) G H)
    (hJ : EventThirdBound (n := n) G J)
    (hK : EventThirdBound (n := n) G K)
    (hSup : Nonempty (NowhereZeroGMap (H ⊔ J ⊔ K))) :
    (overgroupEventFinset (n := n) (G := G) H ∪
        overgroupEventFinset (n := n) (G := G) J ∪
        overgroupEventFinset (n := n) (G := G) K).card <
      Fintype.card (NowhereZeroGMap G) := by
  apply card_triple_overgroupEventUnion_lt_of_eventThirdBound_of_inter_nonempty
    (n := n) hH hJ hK
  exact overgroupEventFinset_triple_inter_nonempty_of_nonempty_sup
    (n := n) hH.proper.le hJ.proper.le hK.proper.le hSup

theorem exists_exactNowhereZeroGMap_of_triple_minimalProperOvergroups_eventThirdBound
    {G H J K : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J, K} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hH : EventThirdBound (n := n) G H)
    (hJ : EventThirdBound (n := n) G J)
    (hK : EventThirdBound (n := n) G K)
    (hSup : Nonempty (NowhereZeroGMap (H ⊔ J ⊔ K))) :
    Nonempty (ExactNowhereZeroGMap G) := by
  apply exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt
    (n := n) (G := G)
  simpa [minimalProperOvergroupEventUnionFinset, hEnum,
      overgroupFamilyEventUnionFinset_triple (n := n) (G := G) (H := H) (J := J) (K := K)] using
    card_triple_overgroupEventUnion_lt_of_eventThirdBound_of_nonempty_sup
      (n := n) hH hJ hK hSup

theorem fpfRepresentable_of_triple_minimalProperOvergroups_eventThirdBound
    {G H J K : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J, K} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hH : EventThirdBound (n := n) G H)
    (hJ : EventThirdBound (n := n) G J)
    (hK : EventThirdBound (n := n) G K)
    (hSup : Nonempty (NowhereZeroGMap (H ⊔ J ⊔ K))) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_triple_minimalProperOvergroups_eventThirdBound
    (n := n) hEnum hH hJ hK hSup

end PermGroupBoolean.Q2fpf

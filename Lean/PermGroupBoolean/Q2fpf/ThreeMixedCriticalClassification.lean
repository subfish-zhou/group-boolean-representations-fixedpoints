import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.BoundaryFullSlabRigidity

open Set

namespace PermGroupBoolean.Q2fpf

variable {ι : Type _} {F : ι → Type _}

private theorem exists_ne_ne_of_three_le_card
    {α : Type _} [Fintype α]
    (a b : α)
    (hThree : 3 ≤ Fintype.card α) :
    ∃ c : α, c ≠ a ∧ c ≠ b := by
  classical
  by_contra hNo
  have hAll : ∀ c : α, c = a ∨ c = b := by
    intro c
    by_cases hca : c = a
    · exact Or.inl hca
    · by_cases hcb : c = b
      · exact Or.inr hcb
      · exfalso
        exact hNo ⟨c, hca, hcb⟩
  have hSubset : (Finset.univ : Finset α) ⊆ ({a, b} : Finset α) := by
    intro c hc
    rcases hAll c with rfl | rfl <;> simp
  have hLe : Fintype.card α ≤ 2 := by
    calc
      Fintype.card α = (Finset.univ : Finset α).card := by simp
      _ ≤ ({a, b} : Finset α).card := Finset.card_le_card hSubset
      _ ≤ 2 := by
            simpa using (Finset.card_le_two (a := a) (b := b))
  omega

private theorem exists_ne_of_three_le_card
    {α : Type _} [Fintype α]
    (a : α)
    (hThree : 3 ≤ Fintype.card α) :
    ∃ c : α, c ≠ a := by
  obtain ⟨c, hc, -⟩ := exists_ne_ne_of_three_le_card a a hThree
  exact ⟨c, hc⟩

private noncomputable def defaultProductPoint
    [∀ i, Fintype (F i)]
    (hThree : ∀ i, 3 ≤ Fintype.card (F i)) :
    ∀ i, F i := by
  classical
  intro i
  exact Classical.choice <| Fintype.card_pos_iff.mp <| by
    have := hThree i
    omega

private theorem exists_point_outside_three_full_slabs_of_ne
    [∀ i, Fintype (F i)]
    (hThree : ∀ i, 3 ≤ Fintype.card (F i))
    {q1 q2 q3 : ι}
    {a1 : F q1} {a2 : F q2} {a3 : F q3}
    (h12 : q1 ≠ q2) :
    ∃ x : ∀ i, F i, x q1 ≠ a1 ∧ x q2 ≠ a2 ∧ x q3 ≠ a3 := by
  classical
  let x0 : ∀ i, F i := defaultProductPoint (F := F) hThree
  by_cases h31 : q3 = q1
  · subst q3
    obtain ⟨b1, hb11, hb13⟩ := exists_ne_ne_of_three_le_card a1 a3 (hThree q1)
    obtain ⟨b2, hb2, -⟩ := exists_ne_ne_of_three_le_card a2 a2 (hThree q2)
    let x : ∀ i, F i := Function.update (Function.update x0 q1 b1) q2 b2
    refine ⟨x, ?_, ?_, ?_⟩
    · simpa [x, h12] using hb11
    · simpa [x, h12] using hb2
    · simpa [x, h12] using hb13
  · by_cases h32 : q3 = q2
    · subst q3
      obtain ⟨b1, hb1, -⟩ := exists_ne_ne_of_three_le_card a1 a1 (hThree q1)
      obtain ⟨b2, hb22, hb23⟩ := exists_ne_ne_of_three_le_card a2 a3 (hThree q2)
      let x : ∀ i, F i := Function.update (Function.update x0 q1 b1) q2 b2
      refine ⟨x, ?_, ?_, ?_⟩
      · simpa [x, h12] using hb1
      · simpa [x, h12] using hb22
      · simpa [x, h12] using hb23
    · have h13 : q1 ≠ q3 := by
        intro hEq
        exact h31 hEq.symm
      have h23 : q2 ≠ q3 := by
        intro hEq
        exact h32 hEq.symm
      obtain ⟨b1, hb1⟩ := exists_ne_of_three_le_card a1 (hThree q1)
      obtain ⟨b2, hb2⟩ := exists_ne_of_three_le_card a2 (hThree q2)
      obtain ⟨b3, hb3⟩ := exists_ne_of_three_le_card a3 (hThree q3)
      let x : ∀ i, F i :=
        Function.update (Function.update (Function.update x0 q1 b1) q2 b2) q3 b3
      refine ⟨x, ?_, ?_, ?_⟩
      · simpa [x, h12, h13] using hb1
      · simpa [x, h12, h23] using hb2
      · simpa [x, h13, h23] using hb3

/-- If three singleton coordinate cylinders cover the whole dependent product,
then they are forced onto one common coordinate. -/
theorem three_full_slabs_cover_forces_common_coordinate
    [∀ i, Fintype (F i)]
    (hThree : ∀ i, 3 ≤ Fintype.card (F i))
    {q1 q2 q3 : ι}
    {a1 : F q1} {a2 : F q2} {a3 : F q3}
    (hCover :
      ((full_slab q1 a1 ∪ full_slab q2 a2) ∪ full_slab q3 a3) =
        (Set.univ : Set (∀ i, F i))) :
    q1 = q2 ∧ q2 = q3 := by
  have h12 : q1 = q2 := by
    by_contra h12ne
    obtain ⟨x, hx1, hx2, hx3⟩ :=
      exists_point_outside_three_full_slabs_of_ne (F := F) hThree h12ne
    have hxMem : x ∈ ((full_slab q1 a1 ∪ full_slab q2 a2) ∪ full_slab q3 a3) := by
      have : x ∈ (Set.univ : Set (∀ i, F i)) := by simp
      exact hCover.symm ▸ this
    rcases hxMem with hx12 | hx3mem
    · rcases hx12 with hx1mem | hx2mem
      · exact hx1 (mem_full_slab.mp hx1mem)
      · exact hx2 (mem_full_slab.mp hx2mem)
    · exact hx3 (mem_full_slab.mp hx3mem)
  have h23 : q2 = q3 := by
    by_contra h23ne
    have hCover' :
        ((full_slab q2 a2 ∪ full_slab q3 a3) ∪ full_slab q1 a1) =
          (Set.univ : Set (∀ i, F i)) := by
      simpa [Set.union_assoc, Set.union_left_comm, Set.union_comm] using hCover
    obtain ⟨x, hx2, hx3, hx1⟩ :=
      exists_point_outside_three_full_slabs_of_ne
        (F := F) hThree (q1 := q2) (q2 := q3) (q3 := q1) h23ne
    have hxMem : x ∈ ((full_slab q2 a2 ∪ full_slab q3 a3) ∪ full_slab q1 a1) := by
      have : x ∈ (Set.univ : Set (∀ i, F i)) := by simp
      exact hCover'.symm ▸ this
    rcases hxMem with hx23 | hx1mem
    · rcases hx23 with hx2mem | hx3mem
      · exact hx2 (mem_full_slab.mp hx2mem)
      · exact hx3 (mem_full_slab.mp hx3mem)
    · exact hx1 (mem_full_slab.mp hx1mem)
  exact ⟨h12, h23⟩

/-- With one common coordinate, a three-slab cover forces the pins to exhaust
the factor. -/
theorem three_full_slabs_cover_forces_pins_exhaust
    [∀ i, Fintype (F i)]
    (hThree : ∀ i, 3 ≤ Fintype.card (F i))
    {q : ι}
    {a1 a2 a3 : F q}
    (hCover :
      ((full_slab q a1 ∪ full_slab q a2) ∪ full_slab q a3) =
        (Set.univ : Set (∀ i, F i))) :
    ∀ a : F q, a = a1 ∨ a = a2 ∨ a = a3 := by
  classical
  intro a
  let x0 : ∀ i, F i := defaultProductPoint (F := F) hThree
  let x : ∀ i, F i := Function.update x0 q a
  have hxq : x q = a := by
    simp [x]
  have hxMem : x ∈ ((full_slab q a1 ∪ full_slab q a2) ∪ full_slab q a3) := by
    have : x ∈ (Set.univ : Set (∀ i, F i)) := by simp
    exact hCover.symm ▸ this
  rcases hxMem with hx12 | hx3
  · rcases hx12 with hx1 | hx2
    · exact Or.inl (hxq.symm.trans (mem_full_slab.mp hx1))
    · exact Or.inr (Or.inl (hxq.symm.trans (mem_full_slab.mp hx2)))
  · exact Or.inr (Or.inr (hxq.symm.trans (mem_full_slab.mp hx3)))

/-- With one common coordinate, a three-slab cover forces the common factor to
have exactly three elements. -/
theorem three_full_slabs_cover_forces_card_eq_three
    [∀ i, Fintype (F i)]
    (hThree : ∀ i, 3 ≤ Fintype.card (F i))
    {q : ι}
    {a1 a2 a3 : F q}
    (hCover :
      ((full_slab q a1 ∪ full_slab q a2) ∪ full_slab q a3) =
        (Set.univ : Set (∀ i, F i))) :
    Fintype.card (F q) = 3 := by
  classical
  have hExhaust := three_full_slabs_cover_forces_pins_exhaust (F := F) hThree hCover
  have hLe : Fintype.card (F q) ≤ 3 := by
    have hSubset : (Finset.univ : Finset (F q)) ⊆ ({a1, a2, a3} : Finset (F q)) := by
      intro a ha
      rcases hExhaust a with rfl | rfl | rfl <;> simp
    calc
      Fintype.card (F q) = (Finset.univ : Finset (F q)).card := by simp
      _ ≤ ({a1, a2, a3} : Finset (F q)).card := Finset.card_le_card hSubset
      _ ≤ 3 := by
            have hPairLe : ({a1, a2} : Finset (F q)).card ≤ 2 := by
              simpa using (Finset.card_le_two (a := a1) (b := a2))
            have hTripleLe :
                ({a1, a2, a3} : Finset (F q)).card ≤
                  ({a1, a2} : Finset (F q)).card + 1 := by
              have hTripleEq :
                  ({a1, a2, a3} : Finset (F q)) =
                    insert a3 ({a1, a2} : Finset (F q)) := by
                ext x
                simp [or_left_comm, or_comm]
              rw [hTripleEq]
              exact Finset.card_insert_le a3 ({a1, a2} : Finset (F q))
            omega
  exact Nat.le_antisymm hLe (hThree q)

/-- With one common coordinate, a three-slab cover forces the three pins to be
pairwise distinct. -/
theorem three_full_slabs_cover_forces_pairwise_distinct
    [∀ i, Fintype (F i)]
    (hThree : ∀ i, 3 ≤ Fintype.card (F i))
    {q : ι}
    {a1 a2 a3 : F q}
    (hCover :
      ((full_slab q a1 ∪ full_slab q a2) ∪ full_slab q a3) =
        (Set.univ : Set (∀ i, F i))) :
    a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 := by
  classical
  have hExhaust := three_full_slabs_cover_forces_pins_exhaust (F := F) hThree hCover
  have hCard : Fintype.card (F q) = 3 :=
    three_full_slabs_cover_forces_card_eq_three (F := F) hThree hCover
  refine ⟨?_, ?_, ?_⟩
  · intro h12
    have hLe : Fintype.card (F q) ≤ 2 := by
      have hSubset : (Finset.univ : Finset (F q)) ⊆ ({a1, a3} : Finset (F q)) := by
        intro a ha
        rcases hExhaust a with ha1 | ha2 | ha3
        · simp [ha1]
        · have : a = a1 := ha2.trans h12.symm
          simp [this]
        · simp [ha3]
      calc
        Fintype.card (F q) = (Finset.univ : Finset (F q)).card := by simp
        _ ≤ ({a1, a3} : Finset (F q)).card := Finset.card_le_card hSubset
        _ ≤ 2 := by simpa using (Finset.card_le_two (a := a1) (b := a3))
    omega
  · intro h13
    have hLe : Fintype.card (F q) ≤ 2 := by
      have hSubset : (Finset.univ : Finset (F q)) ⊆ ({a1, a2} : Finset (F q)) := by
        intro a ha
        rcases hExhaust a with ha1 | ha2 | ha3
        · simp [ha1]
        · simp [ha2]
        · have : a = a1 := ha3.trans h13.symm
          simp [this]
      calc
        Fintype.card (F q) = (Finset.univ : Finset (F q)).card := by simp
        _ ≤ ({a1, a2} : Finset (F q)).card := Finset.card_le_card hSubset
        _ ≤ 2 := by simpa using (Finset.card_le_two (a := a1) (b := a2))
    omega
  · intro h23
    have hLe : Fintype.card (F q) ≤ 2 := by
      have hSubset : (Finset.univ : Finset (F q)) ⊆ ({a1, a2} : Finset (F q)) := by
        intro a ha
        rcases hExhaust a with ha1 | ha2 | ha3
        · simp [ha1]
        · simp [ha2]
        · have : a = a2 := ha3.trans h23.symm
          simp [this]
      calc
        Fintype.card (F q) = (Finset.univ : Finset (F q)).card := by simp
        _ ≤ ({a1, a2} : Finset (F q)).card := Finset.card_le_card hSubset
        _ ≤ 2 := by simpa using (Finset.card_le_two (a := a1) (b := a2))
    omega

/-- `Finset.univ` is exactly the three forced pins once a common-coordinate
three-slab cover occurs. -/
theorem three_full_slabs_cover_forces_finset_univ
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (hThree : ∀ i, 3 ≤ Fintype.card (F i))
    {q : ι}
    {a1 a2 a3 : F q}
    (hCover :
      ((full_slab q a1 ∪ full_slab q a2) ∪ full_slab q a3) =
        (Set.univ : Set (∀ i, F i))) :
    ({a1, a2, a3} : Finset (F q)) = Finset.univ := by
  have hCard : Fintype.card (F q) = 3 :=
    three_full_slabs_cover_forces_card_eq_three (F := F) hThree hCover
  have hPair :
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 :=
    three_full_slabs_cover_forces_pairwise_distinct (F := F) hThree hCover
  apply Finset.eq_univ_of_card
  simpa [hPair.1, hPair.2.1, hPair.2.2] using hCard.symm

/-- The combinatorial classification forced by a critical cover with three full
slabs. -/
structure ThreeMixedCriticalFullSlabClassification
    [∀ i, Fintype (F i)]
    (q1 q2 q3 : ι)
    (a1 : F q1) (a2 : F q2) (a3 : F q3) where
  q12 : q1 = q2
  q23 : q2 = q3
  card_eq_three : Fintype.card (F q1) = 3
  pins_exhaust :
    ∀ a : F q1, a = a1 ∨ a = Eq.ndrec a2 q12.symm ∨ a = Eq.ndrec a3 (q12.trans q23).symm
  pins_pairwise_distinct :
    a1 ≠ Eq.ndrec a2 q12.symm ∧
      a1 ≠ Eq.ndrec a3 (q12.trans q23).symm ∧
      Eq.ndrec a2 q12.symm ≠ Eq.ndrec a3 (q12.trans q23).symm

/-- Full classification of a critical cover by three singleton coordinate
cylinders. -/
theorem three_full_slabs_cover_classification
    [∀ i, Fintype (F i)]
    (hThree : ∀ i, 3 ≤ Fintype.card (F i))
    {q1 q2 q3 : ι}
    {a1 : F q1} {a2 : F q2} {a3 : F q3}
    (hCover :
      ((full_slab q1 a1 ∪ full_slab q2 a2) ∪ full_slab q3 a3) =
        (Set.univ : Set (∀ i, F i))) :
    ThreeMixedCriticalFullSlabClassification (F := F) q1 q2 q3 a1 a2 a3 := by
  obtain ⟨h12, h23⟩ :=
    three_full_slabs_cover_forces_common_coordinate (F := F) hThree hCover
  subst q2
  subst q3
  refine
    { q12 := rfl
      q23 := rfl
      card_eq_three :=
        three_full_slabs_cover_forces_card_eq_three (F := F) hThree hCover
      pins_exhaust :=
        three_full_slabs_cover_forces_pins_exhaust (F := F) hThree hCover
      pins_pairwise_distinct :=
        three_full_slabs_cover_forces_pairwise_distinct (F := F) hThree hCover }

/-- Rigidity at the critical three-slab boundary: if actual traces sit inside
the three corresponding cylinders and already cover the product, then each trace
is the full slab. -/
theorem three_full_slabs_trace_rigidity
    [∀ i, Fintype (F i)]
    (hThree : ∀ i, 3 ≤ Fintype.card (F i))
    {q1 q2 q3 : ι}
    {a1 : F q1} {a2 : F q2} {a3 : F q3}
    {E1 E2 E3 : Set (∀ i, F i)}
    (hSub1 : E1 ⊆ full_slab q1 a1)
    (hSub2 : E2 ⊆ full_slab q2 a2)
    (hSub3 : E3 ⊆ full_slab q3 a3)
    (hCover : ((E1 ∪ E2) ∪ E3) = (Set.univ : Set (∀ i, F i))) :
    E1 = full_slab q1 a1 ∧
      E2 = full_slab q2 a2 ∧
      E3 = full_slab q3 a3 := by
  have hSlabCover :
      ((full_slab q1 a1 ∪ full_slab q2 a2) ∪ full_slab q3 a3) =
        (Set.univ : Set (∀ i, F i)) := by
    apply Set.eq_of_subset_of_subset
    · simp
    · intro x hx
      have hxE : x ∈ ((E1 ∪ E2) ∪ E3) := hCover.symm ▸ hx
      rcases hxE with hx12 | hx3
      · rcases hx12 with hx1 | hx2
        · exact Or.inl (Or.inl (hSub1 hx1))
        · exact Or.inl (Or.inr (hSub2 hx2))
      · exact Or.inr (hSub3 hx3)
  obtain hClass :=
    three_full_slabs_cover_classification (F := F) hThree hSlabCover
  rcases hClass with ⟨h12, h23, -, -, hPair⟩
  subst q2
  subst q3
  refine ⟨?_, ?_, ?_⟩
  · apply Set.eq_of_subset_of_subset hSub1
    intro x hxSlab
    have hxE : x ∈ ((E1 ∪ E2) ∪ E3) := hCover.symm ▸ Set.mem_univ x
    rcases hxE with hx12 | hx3
    · rcases hx12 with hx1 | hx2
      · exact hx1
      · have hxq1 : x q1 = a1 := mem_full_slab.mp hxSlab
        have hxq2 : x q1 = a2 := mem_full_slab.mp (hSub2 hx2)
        exact False.elim (hPair.1 (hxq1.symm.trans hxq2))
    · have hxq1 : x q1 = a1 := mem_full_slab.mp hxSlab
      have hxq3 : x q1 = a3 := mem_full_slab.mp (hSub3 hx3)
      exact False.elim (hPair.2.1 (hxq1.symm.trans hxq3))
  · apply Set.eq_of_subset_of_subset hSub2
    intro x hxSlab
    have hxE : x ∈ ((E1 ∪ E2) ∪ E3) := hCover.symm ▸ Set.mem_univ x
    rcases hxE with hx12 | hx3
    · rcases hx12 with hx1 | hx2
      · have hxq1 : x q1 = a1 := mem_full_slab.mp (hSub1 hx1)
        have hxq2 : x q1 = a2 := mem_full_slab.mp hxSlab
        exact False.elim (hPair.1 (hxq1.symm.trans hxq2))
      · exact hx2
    · have hxq2 : x q1 = a2 := mem_full_slab.mp hxSlab
      have hxq3 : x q1 = a3 := mem_full_slab.mp (hSub3 hx3)
      exact False.elim (hPair.2.2 (hxq2.symm.trans hxq3))
  · apply Set.eq_of_subset_of_subset hSub3
    intro x hxSlab
    have hxE : x ∈ ((E1 ∪ E2) ∪ E3) := hCover.symm ▸ Set.mem_univ x
    rcases hxE with hx12 | hx3
    · rcases hx12 with hx1 | hx2
      · have hxq1 : x q1 = a1 := mem_full_slab.mp (hSub1 hx1)
        have hxq3 : x q1 = a3 := mem_full_slab.mp hxSlab
        exact False.elim (hPair.2.1 (hxq1.symm.trans hxq3))
      · have hxq2 : x q1 = a2 := mem_full_slab.mp (hSub2 hx2)
        have hxq3 : x q1 = a3 := mem_full_slab.mp hxSlab
        exact False.elim (hPair.2.2 (hxq2.symm.trans hxq3))
    · exact hx3

end PermGroupBoolean.Q2fpf

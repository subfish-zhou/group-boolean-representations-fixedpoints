import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.MinimalOvergroupEventCover

open scoped BigOperators
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

section HunterFiniteFamily

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- A transparent rooted spanning-tree encoding on a finite vertex type `ι`.

`parent i = some p` means the unique undirected tree edge attached to `i`
points to its parent `p`; root has `none`. The strict rank decrease along
parent links prevents cycles and forces every vertex to descend to `root`. -/
structure RootedSpanningTree (ι : Type*) where
  root : ι
  parent : ι → Option ι
  parent_root : parent root = none
  parent_some_of_ne_root : ∀ i, i ≠ root → ∃ p, parent i = some p
  rank : ι → ℕ
  parent_rank_lt : ∀ ⦃i p : ι⦄, parent i = some p → rank p < rank i

/-- Union of an indexed event family as a finset. -/
def eventUnionFinset (E : ι → Finset X) : Finset X :=
  Finset.univ.biUnion E

@[simp] theorem mem_eventUnionFinset_iff
    (E : ι → Finset X) (x : X) :
    x ∈ eventUnionFinset E ↔ ∃ i : ι, x ∈ E i := by
  classical
  simp [eventUnionFinset]

/-- Sum of event cardinalities. -/
def totalEventCardSum (E : ι → Finset X) : ℕ :=
  ∑ i, (E i).card

/-- Tree-edge overlap sum (`parent`-oriented, so no double counting). -/
def treeEdgeInterCardSum (T : RootedSpanningTree ι) (E : ι → Finset X) : ℕ :=
  ∑ i, match T.parent i with
    | none => 0
    | some p => (E i ∩ E p).card

/-- Number of indexed events containing `x`. -/
def eventMembershipCountAt (E : ι → Finset X) (x : X) : ℕ :=
  (Finset.univ.filter fun i => x ∈ E i).card

/-- Number of parent edges whose two endpoint events both contain `x`. -/
def treeEdgeInterCountAt (T : RootedSpanningTree ι) (E : ι → Finset X) (x : X) : ℕ :=
  ∑ i, match T.parent i with
    | none => 0
    | some p => if x ∈ E i ∧ x ∈ E p then 1 else 0

noncomputable def headVerticesAt (T : RootedSpanningTree ι) (E : ι → Finset X) (x : X) : Finset ι := by
  classical
  exact Finset.univ.filter fun i =>
    match T.parent i with
    | none => x ∈ E i
    | some p => x ∈ E i ∧ x ∉ E p

noncomputable def tailVerticesAt (T : RootedSpanningTree ι) (E : ι → Finset X) (x : X) : Finset ι := by
  classical
  exact Finset.univ.filter fun i =>
    match T.parent i with
    | none => False
    | some p => x ∈ E i ∧ x ∈ E p

theorem treeEdgeInterCountAt_eq_card_tailVerticesAt
    (T : RootedSpanningTree ι) (E : ι → Finset X) (x : X) :
    treeEdgeInterCountAt T E x = (tailVerticesAt T E x).card := by
  classical
  let p : ι → Prop := fun i =>
    match T.parent i with
    | none => False
    | some q => x ∈ E i ∧ x ∈ E q
  have hSum : treeEdgeInterCountAt T E x = ∑ i, if p i then 1 else 0 := by
    unfold treeEdgeInterCountAt
    refine Finset.sum_congr rfl ?_
    intro i hi
    cases hpi : T.parent i with
    | none =>
        simp [p, hpi]
    | some q =>
        simp [p, hpi]
  calc
    treeEdgeInterCountAt T E x = ∑ i, if p i then 1 else 0 := hSum
    _ = (Finset.univ.filter p).card := by
          symm
          simpa [p] using (Finset.card_filter (p := p) (s := (Finset.univ : Finset ι)))
    _ = (tailVerticesAt T E x).card := by
          unfold tailVerticesAt
          simp [p]

theorem eventMembershipCountAt_eq_head_add_tail
    (T : RootedSpanningTree ι) (E : ι → Finset X) (x : X) :
    eventMembershipCountAt E x =
      (headVerticesAt T E x).card + (tailVerticesAt T E x).card := by
  classical
  let heads := headVerticesAt T E x
  let tails := tailVerticesAt T E x
  have hUnion :
      (Finset.univ.filter (fun i => x ∈ E i)) = heads ∪ tails := by
    ext i
    cases hpi : T.parent i with
    | none =>
        simp [heads, tails, headVerticesAt, tailVerticesAt, hpi]
    | some p =>
        by_cases hxp : x ∈ E p
        · simp [heads, tails, headVerticesAt, tailVerticesAt, hpi, hxp, and_left_comm, and_assoc]
        · simp [heads, tails, headVerticesAt, tailVerticesAt, hpi, hxp, and_left_comm, and_assoc]
  have hDisj : Disjoint heads tails := by
    refine Finset.disjoint_left.2 ?_
    intro i hiHead hiTail
    cases hpi : T.parent i with
    | none =>
        simpa [heads, tails, headVerticesAt, tailVerticesAt, hpi] using hiTail
    | some p =>
        have hHead' : x ∈ E i ∧ x ∉ E p := by
          simpa [heads, tails, headVerticesAt, tailVerticesAt, hpi] using hiHead
        have hTail' : x ∈ E i ∧ x ∈ E p := by
          simpa [heads, tails, headVerticesAt, tailVerticesAt, hpi] using hiTail
        exact hHead'.2 hTail'.2
  have hInterEmpty : heads ∩ tails = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hDisj
  have hCardUnion : (heads ∪ tails).card = heads.card + tails.card := by
    have hCard := Finset.card_union_add_card_inter heads tails
    rw [hInterEmpty, Finset.card_empty, Nat.add_zero] at hCard
    simpa using hCard
  calc
    eventMembershipCountAt E x
        = (Finset.univ.filter (fun i => x ∈ E i)).card := rfl
    _ = (heads ∪ tails).card := by rw [hUnion]
    _ = heads.card + tails.card := hCardUnion
    _ = (headVerticesAt T E x).card + (tailVerticesAt T E x).card := by
          rfl

theorem headVerticesAt_nonempty_of_mem_eventUnion
    (T : RootedSpanningTree ι) (E : ι → Finset X) {x : X}
    (hx : x ∈ eventUnionFinset E) :
    (headVerticesAt T E x).Nonempty := by
  classical
  rcases (mem_eventUnionFinset_iff E x).1 hx with ⟨i₀, hi₀⟩
  let S : Finset ι := Finset.univ.filter fun i => x ∈ E i
  have hi₀S : i₀ ∈ S := by simp [S, hi₀]
  have hex : ∃ m : ℕ, ∃ i : ι, i ∈ S ∧ T.rank i = m := by
    exact ⟨T.rank i₀, i₀, hi₀S, rfl⟩
  let m : ℕ := Nat.find hex
  obtain ⟨iMin, hiMinS, hiMinRank⟩ := Nat.find_spec hex
  have hxMin : x ∈ E iMin := (Finset.mem_filter.mp hiMinS).2
  let heads := headVerticesAt T E x
  have hiMinHead : iMin ∈ heads := by
    refine Finset.mem_filter.mpr ?_
    refine ⟨Finset.mem_univ _, ?_⟩
    cases hpi : T.parent iMin with
    | none =>
        simp [heads, headVerticesAt, hpi, hxMin]
    | some p =>
        have hnotInP : x ∉ E p := by
          intro hxp
          have hpS : p ∈ S := by simp [S, hxp]
          have hmLe : m ≤ T.rank p := by
            exact Nat.find_min' hex ⟨p, hpS, rfl⟩
          have hlt : T.rank p < m := by
            have hlt' : T.rank p < T.rank iMin := T.parent_rank_lt hpi
            simpa [m, hiMinRank] using hlt'
          exact (Nat.not_lt_of_ge hmLe) hlt
        simp [heads, headVerticesAt, hpi, hxMin, hnotInP]
  exact ⟨iMin, by simpa [heads] using hiMinHead⟩

theorem indicator_union_add_treeEdgeInterCountAt_le_eventMembershipCountAt
    (T : RootedSpanningTree ι) (E : ι → Finset X) (x : X) :
    (if x ∈ eventUnionFinset E then 1 else 0) + treeEdgeInterCountAt T E x ≤
      eventMembershipCountAt E x := by
  by_cases hx : x ∈ eventUnionFinset E
  · have hHeadPos : 1 ≤ (headVerticesAt T E x).card := by
      exact Finset.card_pos.mpr (headVerticesAt_nonempty_of_mem_eventUnion T E hx)
    have hSplit := eventMembershipCountAt_eq_head_add_tail T E x
    have hTail := treeEdgeInterCountAt_eq_card_tailVerticesAt T E x
    have hInd : (if x ∈ eventUnionFinset E then 1 else 0) = 1 := by simp [hx]
    rw [hInd, hTail, hSplit]
    exact Nat.add_le_add_right hHeadPos _
  · have hNoMem : ∀ i : ι, x ∉ E i := by
      intro i hxi
      exact hx ((mem_eventUnionFinset_iff E x).2 ⟨i, hxi⟩)
    have hCardZero : eventMembershipCountAt E x = 0 := by
      simp [eventMembershipCountAt, hNoMem]
    have hEdgeZero : treeEdgeInterCountAt T E x = 0 := by
      unfold treeEdgeInterCountAt
      refine Finset.sum_eq_zero ?_
      intro i hi
      cases hpi : T.parent i with
      | none =>
          simp [hpi]
      | some p =>
          have hni : x ∉ E i := hNoMem i
          simp [hpi, hni]
    simp [hx, hCardZero, hEdgeZero]

theorem card_eventUnionFinset_eq_sum_indicator
    (E : ι → Finset X) :
    (eventUnionFinset E).card =
      ∑ x, (if x ∈ eventUnionFinset E then 1 else 0) := by
  classical
  let p : X → Prop := fun x => x ∈ eventUnionFinset E
  have hFilter : eventUnionFinset E = Finset.univ.filter p := by
    ext x
    simp [p]
  rw [hFilter]
  simpa [p] using (Finset.card_filter (p := p) (s := (Finset.univ : Finset X)))

theorem totalEventCardSum_eq_sum_eventMembershipCountAt
    (E : ι → Finset X) :
    totalEventCardSum E = ∑ x, eventMembershipCountAt E x := by
  classical
  unfold totalEventCardSum eventMembershipCountAt
  calc
    (∑ i, (E i).card)
        = ∑ i, ∑ x, (if x ∈ E i then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp
    _ = ∑ x, ∑ i, (if x ∈ E i then 1 else 0) := by
          exact Finset.sum_comm
    _ = ∑ x, (Finset.univ.filter fun i => x ∈ E i).card := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          simp

theorem treeEdgeInterCardSum_eq_sum_treeEdgeInterCountAt
    (T : RootedSpanningTree ι) (E : ι → Finset X) :
    treeEdgeInterCardSum T E = ∑ x, treeEdgeInterCountAt T E x := by
  classical
  unfold treeEdgeInterCardSum treeEdgeInterCountAt
  calc
    (∑ i, match T.parent i with
      | none => 0
      | some p => (E i ∩ E p).card)
        =
      ∑ i, ∑ x, match T.parent i with
        | none => 0
        | some p => if x ∈ E i ∧ x ∈ E p then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          cases hpi : T.parent i with
          | none =>
              simp [hpi]
          | some p =>
              let q : X → Prop := fun x => x ∈ E i ∧ x ∈ E p
              have hSet : E i ∩ E p = Finset.univ.filter q := by
                ext x
                simp [q]
              calc
                (E i ∩ E p).card = (Finset.univ.filter q).card := by
                  rw [hSet]
                _ = ∑ x, if q x then 1 else 0 := by
                      simpa [q] using (Finset.card_filter (p := q) (s := (Finset.univ : Finset X)))
                _ = ∑ x, (if x ∈ E i ∧ x ∈ E p then 1 else 0) := by
                      rfl
    _ = ∑ x, ∑ i, match T.parent i with
          | none => 0
          | some p => if x ∈ E i ∧ x ∈ E p then 1 else 0 := by
            simpa using
              (Finset.sum_comm :
                (∑ i, ∑ x, match T.parent i with
                  | none => 0
                  | some p => if x ∈ E i ∧ x ∈ E p then 1 else 0) =
                  ∑ x, ∑ i, match T.parent i with
                    | none => 0
                    | some p => if x ∈ E i ∧ x ∈ E p then 1 else 0)
    _ = ∑ x, treeEdgeInterCountAt T E x := by
          simp [treeEdgeInterCountAt]

/-- Hunter tree upper bound in additive form (no truncating subtraction). -/
theorem hunter_card_union_add_treeEdgeInterCardSum_le_totalEventCardSum
    (T : RootedSpanningTree ι) (E : ι → Finset X) :
    (eventUnionFinset E).card + treeEdgeInterCardSum T E ≤ totalEventCardSum E := by
  have hPointwise :
      ∀ x ∈ Finset.univ,
        (if x ∈ eventUnionFinset E then 1 else 0) + treeEdgeInterCountAt T E x ≤
          eventMembershipCountAt E x := by
    intro x hx
    exact indicator_union_add_treeEdgeInterCountAt_le_eventMembershipCountAt T E x
  have hSum := Finset.sum_le_sum hPointwise
  have hLeft :
      (∑ x, ((if x ∈ eventUnionFinset E then 1 else 0) + treeEdgeInterCountAt T E x))
        =
      (eventUnionFinset E).card + treeEdgeInterCardSum T E := by
    calc
      (∑ x, ((if x ∈ eventUnionFinset E then 1 else 0) + treeEdgeInterCountAt T E x))
          =
        (∑ x, (if x ∈ eventUnionFinset E then 1 else 0)) +
          (∑ x, treeEdgeInterCountAt T E x) := by
            simp [Finset.sum_add_distrib]
      _ = (eventUnionFinset E).card + treeEdgeInterCardSum T E := by
            rw [← card_eventUnionFinset_eq_sum_indicator (E := E),
              ← treeEdgeInterCardSum_eq_sum_treeEdgeInterCountAt (T := T) (E := E)]
  have hRight : (∑ x, eventMembershipCountAt E x) = totalEventCardSum E := by
    simpa using (totalEventCardSum_eq_sum_eventMembershipCountAt (E := E)).symm
  calc
    (eventUnionFinset E).card + treeEdgeInterCardSum T E
        = ∑ x, ((if x ∈ eventUnionFinset E then 1 else 0) + treeEdgeInterCountAt T E x) := by
            simpa using hLeft.symm
    _ ≤ ∑ x, eventMembershipCountAt E x := hSum
    _ = totalEventCardSum E := hRight

theorem hunter_card_union_le_totalEventCardSum_sub_treeEdgeInterCardSum
    (T : RootedSpanningTree ι) (E : ι → Finset X) :
    (eventUnionFinset E).card ≤ totalEventCardSum E - treeEdgeInterCardSum T E := by
  have h := hunter_card_union_add_treeEdgeInterCardSum_le_totalEventCardSum T E
  omega

/-- Generic noncover endpoint: a strict Hunter deficit extracts an escape
point outside all events. -/
theorem exists_escape_of_hunter_cardCriterion
    (T : RootedSpanningTree ι) (E : ι → Finset X)
    (hGap : totalEventCardSum E - treeEdgeInterCardSum T E < Fintype.card X) :
    ∃ x : X, x ∉ eventUnionFinset E := by
  have hUnionLe :
      (eventUnionFinset E).card ≤ totalEventCardSum E - treeEdgeInterCardSum T E :=
    hunter_card_union_le_totalEventCardSum_sub_treeEdgeInterCardSum T E
  have hUnionLt : (eventUnionFinset E).card < Fintype.card X :=
    lt_of_le_of_lt hUnionLe hGap
  obtain ⟨x, -, hxNotMem⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (s := eventUnionFinset E)
      (t := (Finset.univ : Finset X))
      (by simpa using hUnionLt)
  exact ⟨x, hxNotMem⟩

theorem exists_escape_point_of_hunter_cardCriterion
    (T : RootedSpanningTree ι) (E : ι → Finset X)
    (hGap : totalEventCardSum E - treeEdgeInterCardSum T E < Fintype.card X) :
    ∃ x : X, ∀ i : ι, x ∉ E i := by
  rcases exists_escape_of_hunter_cardCriterion T E hGap with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  intro i hxi
  exact hx ((mem_eventUnionFinset_iff E x).2 ⟨i, hxi⟩)

/-- Honest empty-index endpoint: no events means every chosen point escapes. -/
theorem exists_escape_point_of_isEmpty_index
    [IsEmpty ι] [Nonempty X]
    (E : ι → Finset X) :
    ∃ x : X, ∀ i : ι, x ∉ E i := by
  refine ⟨Classical.choice (inferInstance : Nonempty X), ?_⟩
  intro i
  exact False.elim (isEmptyElim i)

/-- Strict additive Hunter inequality for a finite event family with a literal
common point and at least two distinct indices. -/
theorem strict_hunter_card_biUnion_add_one_le_sum_card_of_commonPoint
    (S : Finset ι) (E : ι → Finset X)
    (hTwo : ∃ i ∈ S, ∃ j ∈ S, i ≠ j)
    {x : X}
    (hx : ∀ i ∈ S, x ∈ E i) :
    (S.biUnion E).card + 1 ≤ (∑ i ∈ S, (E i).card) := by
  classical
  rcases hTwo with ⟨i, hi, j, hj, hij⟩
  let R : Finset ι := S.erase i
  have hjR : j ∈ R := by
    simp [R, hj, show j ≠ i by
      intro hji
      exact hij hji.symm]
  have hUnionEq : S.biUnion E = E i ∪ R.biUnion E := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_biUnion.mp hy with ⟨k, hkS, hyk⟩
      by_cases hki : k = i
      · rw [Finset.mem_union]
        exact Or.inl (by simpa [hki] using hyk)
      · rw [Finset.mem_union]
        exact Or.inr <| Finset.mem_biUnion.mpr ⟨k, by simp [R, hki, hkS], hyk⟩
    · intro hy
      rcases Finset.mem_union.mp hy with hyi | hyR
      · exact Finset.mem_biUnion.mpr ⟨i, hi, hyi⟩
      · rcases Finset.mem_biUnion.mp hyR with ⟨k, hkR, hyk⟩
        have hkRS : k ≠ i ∧ k ∈ S := by
          simpa [R] using hkR
        have hkS : k ∈ S := by
          exact hkRS.2
        exact Finset.mem_biUnion.mpr ⟨k, hkS, hyk⟩
  have hxR : x ∈ R.biUnion E := by
    exact Finset.mem_biUnion.mpr ⟨j, hjR, hx j hj⟩
  have hInterPos : 0 < (E i ∩ R.biUnion E).card := by
    refine Finset.card_pos.mpr ?_
    refine ⟨x, by simp [hx i hi, hxR]⟩
  have hFront :
      (S.biUnion E).card + 1 ≤ (E i).card + (R.biUnion E).card := by
    rw [hUnionEq]
    have hCard :=
      Finset.card_union_add_card_inter (E i) (R.biUnion E)
    have hOne : 1 ≤ (E i ∩ R.biUnion E).card :=
      Nat.succ_le_of_lt hInterPos
    omega
  have hRest :
      (R.biUnion E).card ≤ ∑ k ∈ R, (E k).card :=
    Finset.card_biUnion_le
  have hSumErase :
      (∑ k ∈ R, (E k).card) + (E i).card = ∑ k ∈ S, (E k).card := by
    simpa [R] using (Finset.sum_erase_add S (fun k => (E k).card) hi)
  calc
    (S.biUnion E).card + 1 ≤ (E i).card + (R.biUnion E).card := hFront
    _ ≤ (E i).card + ∑ k ∈ R, (E k).card := Nat.add_le_add_left hRest _
    _ = (∑ k ∈ R, (E k).card) + (E i).card := by omega
    _ = ∑ k ∈ S, (E k).card := hSumErase

/-- Under the strict additive Hunter hypothesis `sum card ≤ card X`, a finite
event family with a literal common point cannot cover the carrier. -/
theorem strict_hunter_card_biUnion_lt_card_of_commonPoint_of_sum_card_le
    (S : Finset ι) (E : ι → Finset X)
    (hTwo : ∃ i ∈ S, ∃ j ∈ S, i ≠ j)
    {x : X}
    (hx : ∀ i ∈ S, x ∈ E i)
    (hSum : (∑ i ∈ S, (E i).card) ≤ Fintype.card X) :
    (S.biUnion E).card < Fintype.card X := by
  have hStrict :=
    strict_hunter_card_biUnion_add_one_le_sum_card_of_commonPoint
      (X := X) (S := S) E hTwo hx
  omega

/-- Strict noncover consumer for the additive Hunter theorem: if a finite event
family has a literal common point, at least two distinct indices, and total
cardinality sum bounded by the carrier, one can extract a point outside every
event in the family. -/
theorem exists_escape_point_of_sum_card_le_of_commonPoint
    (S : Finset ι) (E : ι → Finset X)
    (hTwo : ∃ i ∈ S, ∃ j ∈ S, i ≠ j)
    {x : X}
    (hx : ∀ i ∈ S, x ∈ E i)
    (hSum : (∑ i ∈ S, (E i).card) ≤ Fintype.card X) :
    ∃ y : X, ∀ i ∈ S, y ∉ E i := by
  have hUnionLt :=
    strict_hunter_card_biUnion_lt_card_of_commonPoint_of_sum_card_le
      (X := X) (S := S) E hTwo hx hSum
  obtain ⟨y, -, hy⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (s := S.biUnion E)
      (t := (Finset.univ : Finset X))
      (by simpa using hUnionLt)
  refine ⟨y, ?_⟩
  intro i hi hyi
  exact hy ((Finset.mem_biUnion).2 ⟨i, hi, hyi⟩)

end HunterFiniteFamily

section OvergroupHunterCriterion

variable {n : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parent-edge sup-overlap cardinality sum for an indexed overgroup family. -/
noncomputable def overgroupTreeSupCardSum
    (T : RootedSpanningTree ι)
    (H : ι → Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  ∑ i, match T.parent i with
    | none => 0
    | some p => Fintype.card (NowhereZeroGMap (H i ⊔ H p))

noncomputable def QCount (G : Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  ∏ q : SourceOrbitQuotient (n := n) G,
    Fintype.card (LocalFactor (n := n) G q)

@[simp] theorem card_nowhereZeroGMap_eq_QCount
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype.card (NowhereZeroGMap G) = QCount (n := n) G := by
  simpa [QCount] using card_nowhereZeroGMap (n := n) G

theorem QCount_eq_card_nowhereZeroGMap
    (G : Subgroup (Equiv.Perm (Fin n))) :
    QCount (n := n) G = Fintype.card (NowhereZeroGMap G) := by
  simpa using (card_nowhereZeroGMap_eq_QCount (n := n) G).symm

noncomputable def overgroupTreeSupQCountSum
    (T : RootedSpanningTree ι)
    (H : ι → Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  ∑ i, match T.parent i with
    | none => 0
    | some p => QCount (n := n) (H i ⊔ H p)

theorem le_indexedOvergroup_of_minimalEnumeration
    (G : Subgroup (Equiv.Perm (Fin n)))
    (H : ι → Subgroup (Equiv.Perm (Fin n)))
    (hEnum : minimalProperOvergroupsFinset (n := n) G = Finset.univ.image H) :
    ∀ i : ι, G ≤ H i := by
  intro i
  have hMem : H i ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact
    ((mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H i)).1 hMem).1.le

theorem overgroupFamilyEventUnionFinset_image_eq_eventUnionFinset
    (G : Subgroup (Equiv.Perm (Fin n)))
    (H : ι → Subgroup (Equiv.Perm (Fin n))) :
    overgroupFamilyEventUnionFinset (n := n) (G := G) (Finset.univ.image H) =
      eventUnionFinset (X := NowhereZeroGMap G) (ι := ι)
        (fun i => overgroupEventFinset (n := n) (G := G) (H i)) := by
  classical
  ext t
  constructor
  · intro ht
    rcases (mem_overgroupFamilyEventUnionFinset_iff
      (n := n) (G := G) (S := Finset.univ.image H) (t := t)).1 ht with ⟨K, hKmem, htK⟩
    rcases Finset.mem_image.mp hKmem with ⟨i, -, rfl⟩
    exact (mem_eventUnionFinset_iff
      (E := fun i => overgroupEventFinset (n := n) (G := G) (H i)) t).2
      ⟨i, (mem_overgroupEventFinset_iff (n := n) (G := G) (H := H i) (t := t)).2 htK⟩
  · intro ht
    rcases (mem_eventUnionFinset_iff
      (E := fun i => overgroupEventFinset (n := n) (G := G) (H i)) t).1 ht with ⟨i, hi⟩
    refine (mem_overgroupFamilyEventUnionFinset_iff
      (n := n) (G := G) (S := Finset.univ.image H) (t := t)).2 ?_
    refine ⟨H i, ?_, (mem_overgroupEventFinset_iff (n := n) (G := G) (H := H i) (t := t)).1 hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem totalEventCardSum_overgroupEvent
    (G : Subgroup (Equiv.Perm (Fin n)))
    (H : ι → Subgroup (Equiv.Perm (Fin n)))
    (hLe : ∀ i : ι, G ≤ H i) :
    totalEventCardSum (X := NowhereZeroGMap G) (ι := ι)
        (fun i => overgroupEventFinset (n := n) (G := G) (H i))
      =
    ∑ i, Fintype.card (NowhereZeroGMap (H i)) := by
  classical
  unfold totalEventCardSum
  refine Finset.sum_congr rfl ?_
  intro i hi
  simpa using card_overgroupEventFinset (n := n) (G := G) (H := H i) (hLe i)

theorem treeEdgeInterCardSum_overgroupEvent
    (T : RootedSpanningTree ι)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (H : ι → Subgroup (Equiv.Perm (Fin n)))
    (hLe : ∀ i : ι, G ≤ H i) :
    treeEdgeInterCardSum (X := NowhereZeroGMap G) (ι := ι) T
        (fun i => overgroupEventFinset (n := n) (G := G) (H i))
      =
    overgroupTreeSupCardSum (n := n) T H := by
  classical
  unfold treeEdgeInterCardSum overgroupTreeSupCardSum
  refine Finset.sum_congr rfl ?_
  intro i hi
  cases hpi : T.parent i with
  | none =>
      simp [hpi]
  | some p =>
      have hGi : G ≤ H i := hLe i
      have hGp : G ≤ H p := hLe p
      have hInter :
          overgroupEventFinset (n := n) (G := G) (H i) ∩
              overgroupEventFinset (n := n) (G := G) (H p) =
            overgroupEventFinset (n := n) (G := G) (H i ⊔ H p) := by
        simpa using
          overgroupEventFinset_inter_eq_overgroupEventFinset_sup
            (n := n) (G := G) hGi hGp
      calc
        (overgroupEventFinset (n := n) (G := G) (H i) ∩
            overgroupEventFinset (n := n) (G := G) (H p)).card
            = (overgroupEventFinset (n := n) (G := G) (H i ⊔ H p)).card := by
                rw [hInter]
        _ = Fintype.card (NowhereZeroGMap (H i ⊔ H p)) := by
              exact card_overgroupEventFinset (n := n) (G := G) (H := H i ⊔ H p)
                (hGi.trans le_sup_left)

theorem exists_exactNowhereZeroGMap_of_hunter_minimalOvergroup_cardCriterion
    (T : RootedSpanningTree ι)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (H : ι → Subgroup (Equiv.Perm (Fin n)))
    (hEnum : minimalProperOvergroupsFinset (n := n) G = Finset.univ.image H)
    (hGap :
      (∑ i, Fintype.card (NowhereZeroGMap (H i))) -
          overgroupTreeSupCardSum (n := n) T H <
        Fintype.card (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  let E : ι → Finset (NowhereZeroGMap G) :=
    fun i => overgroupEventFinset (n := n) (G := G) (H i)
  have hLe : ∀ i : ι, G ≤ H i :=
    le_indexedOvergroup_of_minimalEnumeration (n := n) G H hEnum
  have hGapE :
      totalEventCardSum (X := NowhereZeroGMap G) (ι := ι) E -
          treeEdgeInterCardSum (X := NowhereZeroGMap G) (ι := ι) T E <
        Fintype.card (NowhereZeroGMap G) := by
    simpa [E,
      totalEventCardSum_overgroupEvent (n := n) G H hLe,
      treeEdgeInterCardSum_overgroupEvent (n := n) T G H hLe] using hGap
  rcases exists_escape_of_hunter_cardCriterion
      (X := NowhereZeroGMap G) (ι := ι) (T := T) (E := E) hGapE with ⟨t, ht⟩
  have hUnionEq :
      minimalProperOvergroupEventUnionFinset (n := n) G =
        eventUnionFinset (X := NowhereZeroGMap G) (ι := ι) E := by
    calc
      minimalProperOvergroupEventUnionFinset (n := n) G
          = overgroupFamilyEventUnionFinset (n := n) (G := G)
              (minimalProperOvergroupsFinset (n := n) G) := rfl
      _ = overgroupFamilyEventUnionFinset (n := n) (G := G) (Finset.univ.image H) := by
            rw [hEnum]
      _ = eventUnionFinset (X := NowhereZeroGMap G) (ι := ι) E := by
            simpa [E] using
              overgroupFamilyEventUnionFinset_image_eq_eventUnionFinset (n := n) G H
  have htMinimal :
      t ∉ minimalProperOvergroupEventUnionFinset (n := n) G := by
    simpa [hUnionEq] using ht
  exact ⟨exactNowhereZeroGMapOfNotMemMinimalProperOvergroupEventUnionFinset
    (n := n) (G := G) (t := t) htMinimal⟩

theorem fpfRepresentable_of_hunter_minimalOvergroup_cardCriterion
    (T : RootedSpanningTree ι)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (H : ι → Subgroup (Equiv.Perm (Fin n)))
    (hEnum : minimalProperOvergroupsFinset (n := n) G = Finset.univ.image H)
    (hGap :
      (∑ i, Fintype.card (NowhereZeroGMap (H i))) -
          overgroupTreeSupCardSum (n := n) T H <
        Fintype.card (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_hunter_minimalOvergroup_cardCriterion
    (n := n) T G H hEnum hGap

theorem exists_exactNowhereZeroGMap_of_hunter_minimalOvergroup_QCountCriterion
    (T : RootedSpanningTree ι)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (H : ι → Subgroup (Equiv.Perm (Fin n)))
    (hEnum : minimalProperOvergroupsFinset (n := n) G = Finset.univ.image H)
    (hGapQ :
      (∑ i, QCount (n := n) (H i)) -
          overgroupTreeSupQCountSum (n := n) T H <
        QCount (n := n) G) :
    Nonempty (ExactNowhereZeroGMap G) := by
  have hGap :
      (∑ i, Fintype.card (NowhereZeroGMap (H i))) -
          overgroupTreeSupCardSum (n := n) T H <
        Fintype.card (NowhereZeroGMap G) := by
    simpa [overgroupTreeSupQCountSum, overgroupTreeSupCardSum] using hGapQ
  exact exists_exactNowhereZeroGMap_of_hunter_minimalOvergroup_cardCriterion
    (n := n) T G H hEnum hGap

theorem fpfRepresentable_of_hunter_minimalOvergroup_QCountCriterion
    (T : RootedSpanningTree ι)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (H : ι → Subgroup (Equiv.Perm (Fin n)))
    (hEnum : minimalProperOvergroupsFinset (n := n) G = Finset.univ.image H)
    (hGapQ :
      (∑ i, QCount (n := n) (H i)) -
          overgroupTreeSupQCountSum (n := n) T H <
        QCount (n := n) G) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_hunter_minimalOvergroup_QCountCriterion
    (n := n) T G H hEnum hGapQ

end OvergroupHunterCriterion

end PermGroupBoolean.Q2fpf

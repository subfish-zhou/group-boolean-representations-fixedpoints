import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.HunterOvergroupCriterion
import PermGroupBoolean.Q2fpf.SaturatedPinFinalReplayConsumer
import PermGroupBoolean.Q2fpf.TopPinnedFullSlabSwitch
import PermGroupBoolean.Q2fpf.TopPinnedMixedShorePatch

open scoped BigOperators
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

universe u v w z

/-- Explicit finite dependent-product assignment space. -/
abbrev FiniteProductAssignment
    (Coord : Type u) (Palette : Coord → Type v) : Type (max u v) :=
  (i : Coord) → Palette i

section TwoLevelHunter

variable {Coord : Type u}
variable {Palette : Coord → Type v}
variable {UnaryIdx : Type w}
variable {MatchingIdx : Type z}

variable [Fintype Coord] [DecidableEq Coord]
variable [∀ i, Fintype (Palette i)] [∀ i, DecidableEq (Palette i)]
variable [Fintype UnaryIdx] [DecidableEq UnaryIdx]
variable [Fintype MatchingIdx] [DecidableEq MatchingIdx]

/-- Two-layer owner event family with explicit unary/matching layers and a
public combined `Sum` index. -/
structure TwoLevelOwnerEventFamily where
  unaryEvent : UnaryIdx → Finset (FiniteProductAssignment Coord Palette)
  matchingEvent : MatchingIdx → Finset (FiniteProductAssignment Coord Palette)

namespace TwoLevelOwnerEventFamily

def combinedEvent
    (F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)) :
    Sum UnaryIdx MatchingIdx → Finset (FiniteProductAssignment Coord Palette)
  | Sum.inl i => F.unaryEvent i
  | Sum.inr j => F.matchingEvent j

def avoidsUnary
    (F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (a : FiniteProductAssignment Coord Palette) : Prop :=
  ∀ i : UnaryIdx, a ∉ F.unaryEvent i

def avoidsMatching
    (F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (a : FiniteProductAssignment Coord Palette) : Prop :=
  ∀ j : MatchingIdx, a ∉ F.matchingEvent j

def avoidsCombined
    (F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (a : FiniteProductAssignment Coord Palette) : Prop :=
  ∀ ij : Sum UnaryIdx MatchingIdx, a ∉ F.combinedEvent ij

theorem avoidsCombined_iff
    (F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (a : FiniteProductAssignment Coord Palette) :
    F.avoidsCombined a ↔ F.avoidsUnary a ∧ F.avoidsMatching a := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      exact h (Sum.inl i)
    · intro j
      exact h (Sum.inr j)
  · intro h
    intro ij
    cases ij with
    | inl i => exact h.1 i
    | inr j => exact h.2 j

end TwoLevelOwnerEventFamily

/-- The finite total assignment mass (`= card`). -/
def assignmentCard : ℕ :=
  Fintype.card (FiniteProductAssignment Coord Palette)

/-- Mass of a singleton assignment in the normalized counting measure. -/
def singletonAssignmentMass : ℚ :=
  (1 : ℚ) / assignmentCard (Coord := Coord) (Palette := Palette)

/-- Normalized counting mass of an event finset. -/
def eventMass
    (S : Finset (FiniteProductAssignment Coord Palette)) : ℚ :=
  (S.card : ℚ) / assignmentCard (Coord := Coord) (Palette := Palette)

/-- Normalized mass of pair-intersection. -/
def pairInterMass
    (A B : Finset (FiniteProductAssignment Coord Palette)) : ℚ :=
  eventMass (Coord := Coord) (Palette := Palette) (A ∩ B)

/-- Explicit non-automatic mass ledger:
caller provides finite-card upper bounds for each combined event and lower
bounds for each tree parent-edge pair intersection. -/
structure TwoLevelHunterMassBounds
    (F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)) where
  tree : RootedSpanningTree (Sum UnaryIdx MatchingIdx)
  eventMassUpperNumerator : Sum UnaryIdx MatchingIdx → ℕ
  parentEdgeInterMassLowerNumerator : (i : Sum UnaryIdx MatchingIdx) → ℕ
  eventMassUpper_bound :
    ∀ i : Sum UnaryIdx MatchingIdx,
      (F.combinedEvent i).card ≤ eventMassUpperNumerator i
  parentEdgeInterMassLower_bound :
    ∀ i p : Sum UnaryIdx MatchingIdx,
      tree.parent i = some p →
        parentEdgeInterMassLowerNumerator i ≤ (F.combinedEvent i ∩ F.combinedEvent p).card

namespace TwoLevelHunterMassBounds

def sumEventMassUpperNumerator
    {F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)}
    (B : TwoLevelHunterMassBounds
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx) F) : ℕ :=
  ∑ i, B.eventMassUpperNumerator i

def sumTreeEdgeInterMassLowerNumerator
    {F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)}
    (B : TwoLevelHunterMassBounds
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx) F) : ℕ :=
  ∑ i, match B.tree.parent i with
    | none => 0
    | some _ => B.parentEdgeInterMassLowerNumerator i

def sumEventMassUpper
    {F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)}
    (B : TwoLevelHunterMassBounds
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx) F) : ℚ :=
  (B.sumEventMassUpperNumerator : ℚ) /
    assignmentCard (Coord := Coord) (Palette := Palette)

def sumTreeEdgeInterMassLower
    {F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)}
    (B : TwoLevelHunterMassBounds
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx) F) : ℚ :=
  (B.sumTreeEdgeInterMassLowerNumerator : ℚ) /
    assignmentCard (Coord := Coord) (Palette := Palette)

end TwoLevelHunterMassBounds

/-- Cardinal Hunter consumer with explicit two-layer event/bound ledger. -/
theorem exists_assignment_avoiding_unary_matching_of_hunter_gap
    (F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (B : TwoLevelHunterMassBounds
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx) F)
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      B.sumEventMassUpperNumerator <
        B.sumTreeEdgeInterMassLowerNumerator +
          assignmentCard (Coord := Coord) (Palette := Palette)) :
    ∃ a : FiniteProductAssignment Coord Palette, F.avoidsUnary a ∧ F.avoidsMatching a := by
  classical
  let E : Sum UnaryIdx MatchingIdx → Finset (FiniteProductAssignment Coord Palette) :=
    F.combinedEvent
  have hEventCardLe :
      totalEventCardSum
          (X := FiniteProductAssignment Coord Palette)
          (ι := Sum UnaryIdx MatchingIdx)
          E
        ≤
      B.sumEventMassUpperNumerator := by
    unfold totalEventCardSum TwoLevelHunterMassBounds.sumEventMassUpperNumerator
    exact Finset.sum_le_sum fun i _ => B.eventMassUpper_bound i
  have hLowerCardLe :
      B.sumTreeEdgeInterMassLowerNumerator ≤
        treeEdgeInterCardSum
          (X := FiniteProductAssignment Coord Palette)
          (ι := Sum UnaryIdx MatchingIdx)
          B.tree E := by
    unfold TwoLevelHunterMassBounds.sumTreeEdgeInterMassLowerNumerator treeEdgeInterCardSum
    refine Finset.sum_le_sum ?_
    intro i hi
    cases hpi : B.tree.parent i with
    | none =>
        simp
    | some p =>
        simpa [hpi] using B.parentEdgeInterMassLower_bound i p hpi
  have hCardGapNat :
      totalEventCardSum
          (X := FiniteProductAssignment Coord Palette)
          (ι := Sum UnaryIdx MatchingIdx)
          E
        <
      treeEdgeInterCardSum
          (X := FiniteProductAssignment Coord Palette)
          (ι := Sum UnaryIdx MatchingIdx)
          B.tree E + assignmentCard (Coord := Coord) (Palette := Palette) := by
    calc
      totalEventCardSum
          (X := FiniteProductAssignment Coord Palette)
          (ι := Sum UnaryIdx MatchingIdx)
          E
          ≤ B.sumEventMassUpperNumerator := hEventCardLe
      _ <
        B.sumTreeEdgeInterMassLowerNumerator +
          assignmentCard (Coord := Coord) (Palette := Palette) := hGap
      _ ≤
        treeEdgeInterCardSum
          (X := FiniteProductAssignment Coord Palette)
          (ι := Sum UnaryIdx MatchingIdx)
          B.tree E + assignmentCard (Coord := Coord) (Palette := Palette) :=
        Nat.add_le_add_right hLowerCardLe _
  have hCardPos :
      0 < assignmentCard (Coord := Coord) (Palette := Palette) :=
    Fintype.card_pos_iff.mpr hAssignmentNonempty
  have hHunterGap :
      totalEventCardSum
          (X := FiniteProductAssignment Coord Palette)
          (ι := Sum UnaryIdx MatchingIdx)
          E -
        treeEdgeInterCardSum
          (X := FiniteProductAssignment Coord Palette)
          (ι := Sum UnaryIdx MatchingIdx)
          B.tree E <
      assignmentCard (Coord := Coord) (Palette := Palette) := by
    omega
  obtain ⟨a, ha⟩ :=
    exists_escape_point_of_hunter_cardCriterion
      (X := FiniteProductAssignment Coord Palette)
      (ι := Sum UnaryIdx MatchingIdx)
      (T := B.tree)
      (E := E)
      (by simpa [assignmentCard] using hHunterGap)
  refine ⟨a, ?_⟩
  exact (TwoLevelOwnerEventFamily.avoidsCombined_iff (F := F) a).1 ha

/-- Mass-form criterion:
`(sum upper) < (sum lower) + 1` implies an assignment escaping all unary
and matching events. -/
theorem exists_assignment_avoiding_unary_matching_of_mass_hunter_gap
    (F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (B : TwoLevelHunterMassBounds
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx) F)
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      B.sumEventMassUpper <
        B.sumTreeEdgeInterMassLower + 1) :
    ∃ a : FiniteProductAssignment Coord Palette, F.avoidsUnary a ∧ F.avoidsMatching a := by
  let N : ℚ := assignmentCard (Coord := Coord) (Palette := Palette)
  have hNposNat :
      0 < assignmentCard (Coord := Coord) (Palette := Palette) :=
    Fintype.card_pos_iff.mpr hAssignmentNonempty
  have hNpos : (0 : ℚ) < N := by
    dsimp [N]
    exact_mod_cast hNposNat
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hOne : (1 : ℚ) = N / N := by
    field_simp [hNne]
  have hNumGapQ :
      (B.sumEventMassUpperNumerator : ℚ) <
        (B.sumTreeEdgeInterMassLowerNumerator : ℚ) + N := by
    have hGap' :
        (B.sumEventMassUpperNumerator : ℚ) / N <
          ((B.sumTreeEdgeInterMassLowerNumerator : ℚ) + N) / N := by
      have hGap'' :
          (B.sumEventMassUpperNumerator : ℚ) / N <
            (B.sumTreeEdgeInterMassLowerNumerator : ℚ) / N + N / N := by
        simpa [hOne] using hGap
      simpa [N, TwoLevelHunterMassBounds.sumEventMassUpper,
        TwoLevelHunterMassBounds.sumTreeEdgeInterMassLower,
        add_div] using hGap''
    have hScaled := mul_lt_mul_of_pos_right hGap' hNpos
    have hScaled' : (B.sumEventMassUpperNumerator : ℚ) <
        (B.sumTreeEdgeInterMassLowerNumerator : ℚ) + N := by
      have hScaled'' := hScaled
      field_simp [N, hNne] at hScaled''
      exact hScaled''
    exact hScaled'
  have hNumGap :
      B.sumEventMassUpperNumerator <
        B.sumTreeEdgeInterMassLowerNumerator +
          assignmentCard (Coord := Coord) (Palette := Palette) := by
    have hNumGapQ' :
        (B.sumEventMassUpperNumerator : ℚ) <
          (B.sumTreeEdgeInterMassLowerNumerator : ℚ) +
            (assignmentCard (Coord := Coord) (Palette := Palette) : ℚ) := by
      simpa [N] using hNumGapQ
    exact_mod_cast hNumGapQ'
  exact exists_assignment_avoiding_unary_matching_of_hunter_gap
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    F B hAssignmentNonempty hNumGap

/-- Honest empty-layer endpoint:
when both index layers are empty, avoidance is vacuous. -/
theorem exists_assignment_avoiding_unary_matching_of_isEmpty_layers
    (F : TwoLevelOwnerEventFamily
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    [IsEmpty UnaryIdx] [IsEmpty MatchingIdx]
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette)) :
    ∃ a : FiniteProductAssignment Coord Palette, F.avoidsUnary a ∧ F.avoidsMatching a := by
  refine ⟨Classical.choice hAssignmentNonempty, ?_⟩
  refine ⟨?_, ?_⟩
  · intro i
    exact False.elim (isEmptyElim i)
  · intro j
    exact False.elim (isEmptyElim j)

end TwoLevelHunter

section TwoLevelReplayConsumer

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {Coord : Type u}
variable {Palette : Coord → Type v}
variable {UnaryIdx : Type w}
variable {MatchingIdx : Type z}

variable [Fintype Coord] [DecidableEq Coord]
variable [∀ i, Fintype (Palette i)] [∀ i, DecidableEq (Palette i)]
variable [Fintype UnaryIdx] [DecidableEq UnaryIdx]
variable [Fintype MatchingIdx] [DecidableEq MatchingIdx]

/-- Generic conditional replay consumer packet:
- explicit unary/matching Hunter events and bounds;
- explicit per-owner inclusion from actual bad-event to chosen Hunter event;
- explicit decode + realization from event-avoidance to final replay equation. -/
structure TwoLevelOwnerHunterReplayPacket where
  events : TwoLevelOwnerEventFamily
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
  bounds : TwoLevelHunterMassBounds
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    events
  ownerLayer : FullOwnerUnarySelectorOwner (n := n) G → Sum UnaryIdx MatchingIdx
  actualOwnerBadEvent :
    FullOwnerUnarySelectorOwner (n := n) G →
      Finset (FiniteProductAssignment Coord Palette)
  actualOwnerBadEvent_subset_hunterEvent :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      actualOwnerBadEvent owner ⊆ events.combinedEvent (ownerLayer owner)
  decode : FiniteProductAssignment Coord Palette → NowhereZeroGMap G
  realize_finalFailedEquation :
    ∀ (a : FiniteProductAssignment Coord Palette)
      (owner : FullOwnerUnarySelectorOwner (n := n) G),
      a ∉ actualOwnerBadEvent owner →
        FinalFailedEquation (n := n) G (decode a) owner

namespace TwoLevelOwnerHunterReplayPacket

noncomputable def escapeAssignment_of_mass_hunter_gap
    (d : TwoLevelOwnerHunterReplayPacket
      (n := n) (G := G)
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.bounds.sumEventMassUpper <
        d.bounds.sumTreeEdgeInterMassLower + 1) :
    FiniteProductAssignment Coord Palette :=
  Classical.choose
    (exists_assignment_avoiding_unary_matching_of_mass_hunter_gap
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
      d.events d.bounds hAssignmentNonempty hGap)

private theorem escapeAssignment_avoidsCombined_of_mass_hunter_gap
    (d : TwoLevelOwnerHunterReplayPacket
      (n := n) (G := G)
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.bounds.sumEventMassUpper <
        d.bounds.sumTreeEdgeInterMassLower + 1) :
    d.events.avoidsCombined (d.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap) := by
  have hChoose :=
    Classical.choose_spec
      (exists_assignment_avoiding_unary_matching_of_mass_hunter_gap
        (Coord := Coord) (Palette := Palette)
        (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
        d.events d.bounds hAssignmentNonempty hGap)
  exact (TwoLevelOwnerEventFamily.avoidsCombined_iff
    (F := d.events)
    (d.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap)).2 hChoose

/-- Construct replay equations for all owners from Hunter escape + explicit
inclusion/realization fields. -/
noncomputable def forall_finalFailedEquation_of_mass_hunter_gap
    (d : TwoLevelOwnerHunterReplayPacket
      (n := n) (G := G)
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.bounds.sumEventMassUpper <
        d.bounds.sumTreeEdgeInterMassLower + 1) :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      FinalFailedEquation
        (n := n) G
        (d.decode (d.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap))
        owner := by
  intro owner
  have hNotHunter :
      d.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap ∉
        d.events.combinedEvent (d.ownerLayer owner) :=
    d.escapeAssignment_avoidsCombined_of_mass_hunter_gap hAssignmentNonempty hGap
      (d.ownerLayer owner)
  have hNotActual :
      d.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap ∉
        d.actualOwnerBadEvent owner := by
    intro hMem
    exact hNotHunter (d.actualOwnerBadEvent_subset_hunterEvent owner hMem)
  exact d.realize_finalFailedEquation
    (d.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap) owner hNotActual

theorem symm_eq_of_mass_hunter_gap
    (d : TwoLevelOwnerHunterReplayPacket
      (n := n) (G := G)
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.bounds.sumEventMassUpper <
        d.bounds.sumTreeEdgeInterMassLower + 1) :
    Sym (d.decode (d.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap)).toFun = G :=
  symm_eq_of_forall_finalFailedEquation
    (n := n)
    (d.decode (d.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap))
    (d.forall_finalFailedEquation_of_mass_hunter_gap hAssignmentNonempty hGap)

theorem fpfRepresentable_of_mass_hunter_gap
    [NeZero n]
    (d : TwoLevelOwnerHunterReplayPacket
      (n := n) (G := G)
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.bounds.sumEventMassUpper <
        d.bounds.sumTreeEdgeInterMassLower + 1) :
    BooleanQ2.FPFRepresentable G :=
  fpfRepresentable_of_forall_finalFailedEquation
    (n := n)
    (d.decode (d.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap))
    (d.forall_finalFailedEquation_of_mass_hunter_gap hAssignmentNonempty hGap)

end TwoLevelOwnerHunterReplayPacket

/-- Shared fixed-final-map adapter: decode is explicit but forced to land at a
single patched map. -/
structure FixedFinalMapTwoLevelHunterAdapterPacket
    (patchedMap : NowhereZeroGMap G) where
  hunterPacket : TwoLevelOwnerHunterReplayPacket
    (n := n) (G := G)
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
  decode_eq_patchedMap :
    ∀ a : FiniteProductAssignment Coord Palette,
      hunterPacket.decode a = patchedMap

namespace FixedFinalMapTwoLevelHunterAdapterPacket

noncomputable def forall_finalFailedEquation_of_mass_hunter_gap
    {patchedMap : NowhereZeroGMap G}
    (d : FixedFinalMapTwoLevelHunterAdapterPacket
      (n := n) (G := G)
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
      patchedMap)
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.hunterPacket.bounds.sumEventMassUpper <
        d.hunterPacket.bounds.sumTreeEdgeInterMassLower + 1) :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      FinalFailedEquation (n := n) G patchedMap owner := by
  intro owner
  have hFinal :=
    d.hunterPacket.forall_finalFailedEquation_of_mass_hunter_gap
      hAssignmentNonempty hGap owner
  simpa [d.decode_eq_patchedMap
    (d.hunterPacket.escapeAssignment_of_mass_hunter_gap hAssignmentNonempty hGap)] using hFinal

theorem symm_eq_of_mass_hunter_gap
    {patchedMap : NowhereZeroGMap G}
    (d : FixedFinalMapTwoLevelHunterAdapterPacket
      (n := n) (G := G)
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
      patchedMap)
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.hunterPacket.bounds.sumEventMassUpper <
        d.hunterPacket.bounds.sumTreeEdgeInterMassLower + 1) :
    Sym patchedMap.toFun = G :=
  symm_eq_of_forall_finalFailedEquation
    (n := n) patchedMap
    (d.forall_finalFailedEquation_of_mass_hunter_gap hAssignmentNonempty hGap)

theorem fpfRepresentable_of_mass_hunter_gap
    [NeZero n]
    {patchedMap : NowhereZeroGMap G}
    (d : FixedFinalMapTwoLevelHunterAdapterPacket
      (n := n) (G := G)
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
      patchedMap)
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.hunterPacket.bounds.sumEventMassUpper <
        d.hunterPacket.bounds.sumTreeEdgeInterMassLower + 1) :
    BooleanQ2.FPFRepresentable G :=
  fpfRepresentable_of_forall_finalFailedEquation
    (n := n) patchedMap
    (d.forall_finalFailedEquation_of_mass_hunter_gap hAssignmentNonempty hGap)

end FixedFinalMapTwoLevelHunterAdapterPacket

end TwoLevelReplayConsumer

namespace TopPinnedMixedShorePatch

section HunterAdapter

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable [NeZero n]
variable {hSym : Sym t = G}

variable (hCard :
  ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
    (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
        (n := n) (t := t) (hSym := hSym) q).card <
      (MultiRootTopShoreConstruction.nonTopLocalFactors
        (n := n) (G := G) q).card)

variable {Coord : Type u}
variable {Palette : Coord → Type v}
variable {UnaryIdx : Type w}
variable {MatchingIdx : Type z}

variable [Fintype Coord] [DecidableEq Coord]
variable [∀ i, Fintype (Palette i)] [∀ i, DecidableEq (Palette i)]
variable [Fintype UnaryIdx] [DecidableEq UnaryIdx]
variable [Fintype MatchingIdx] [DecidableEq MatchingIdx]

/-- Adapter packet targeting `TopPinnedMixedShorePatch.finalMap` (conditional,
non-automatic). -/
abbrev TwoLevelOwnerHunterAdapterPacket :=
  FixedFinalMapTwoLevelHunterAdapterPacket
    (n := n) (G := G)
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    (finalMap (n := n) hSym hCard)

noncomputable def hunter_forall_finalFailedEquation
    (d : TwoLevelOwnerHunterAdapterPacket
      (n := n) (G := G) (t := t) (hSym := hSym)
      hCard
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.hunterPacket.bounds.sumEventMassUpper <
        d.hunterPacket.bounds.sumTreeEdgeInterMassLower + 1) :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      FinalFailedEquation (n := n) G (finalMap (n := n) hSym hCard) owner :=
  FixedFinalMapTwoLevelHunterAdapterPacket.forall_finalFailedEquation_of_mass_hunter_gap
    (n := n) (G := G)
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    d hAssignmentNonempty hGap

theorem hunter_symm_eq
    (d : TwoLevelOwnerHunterAdapterPacket
      (n := n) (G := G) (t := t) (hSym := hSym)
      hCard
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.hunterPacket.bounds.sumEventMassUpper <
        d.hunterPacket.bounds.sumTreeEdgeInterMassLower + 1) :
    Sym (finalMap (n := n) hSym hCard).toFun = G :=
  FixedFinalMapTwoLevelHunterAdapterPacket.symm_eq_of_mass_hunter_gap
    (n := n) (G := G)
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    d hAssignmentNonempty hGap

theorem hunter_fpfRepresentable
    (d : TwoLevelOwnerHunterAdapterPacket
      (n := n) (G := G) (t := t) (hSym := hSym)
      hCard
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.hunterPacket.bounds.sumEventMassUpper <
        d.hunterPacket.bounds.sumTreeEdgeInterMassLower + 1) :
    BooleanQ2.FPFRepresentable G :=
  FixedFinalMapTwoLevelHunterAdapterPacket.fpfRepresentable_of_mass_hunter_gap
    (n := n) (G := G)
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    d hAssignmentNonempty hGap

end HunterAdapter

end TopPinnedMixedShorePatch

namespace TopPinnedFullSlabSwitch
namespace Packet

section HunterAdapter

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable [NeZero n]
variable {hSym : Sym t = G}

variable (pkt : TopPinnedFullSlabSwitch.Packet
  (n := n) (G := G) (t := t) hSym)

variable {Coord : Type u}
variable {Palette : Coord → Type v}
variable {UnaryIdx : Type w}
variable {MatchingIdx : Type z}

variable [Fintype Coord] [DecidableEq Coord]
variable [∀ i, Fintype (Palette i)] [∀ i, DecidableEq (Palette i)]
variable [Fintype UnaryIdx] [DecidableEq UnaryIdx]
variable [Fintype MatchingIdx] [DecidableEq MatchingIdx]

/-- Adapter packet targeting `TopPinnedFullSlabSwitch.Packet.finalMap`
(conditional, non-automatic). -/
abbrev TwoLevelOwnerHunterAdapterPacket :=
  FixedFinalMapTwoLevelHunterAdapterPacket
    (n := n) (G := G)
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    pkt.finalMap

noncomputable def hunter_forall_finalFailedEquation
    (d : TwoLevelOwnerHunterAdapterPacket
      (n := n) (G := G) (t := t) (hSym := hSym)
      pkt
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.hunterPacket.bounds.sumEventMassUpper <
        d.hunterPacket.bounds.sumTreeEdgeInterMassLower + 1) :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      FinalFailedEquation (n := n) G pkt.finalMap owner :=
  FixedFinalMapTwoLevelHunterAdapterPacket.forall_finalFailedEquation_of_mass_hunter_gap
    (n := n) (G := G)
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    d hAssignmentNonempty hGap

theorem hunter_symm_eq
    (d : TwoLevelOwnerHunterAdapterPacket
      (n := n) (G := G) (t := t) (hSym := hSym)
      pkt
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.hunterPacket.bounds.sumEventMassUpper <
        d.hunterPacket.bounds.sumTreeEdgeInterMassLower + 1) :
    Sym pkt.finalMap.toFun = G :=
  FixedFinalMapTwoLevelHunterAdapterPacket.symm_eq_of_mass_hunter_gap
    (n := n) (G := G)
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    d hAssignmentNonempty hGap

theorem hunter_fpfRepresentable
    (d : TwoLevelOwnerHunterAdapterPacket
      (n := n) (G := G) (t := t) (hSym := hSym)
      pkt
      (Coord := Coord) (Palette := Palette)
      (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx))
    (hAssignmentNonempty : Nonempty (FiniteProductAssignment Coord Palette))
    (hGap :
      d.hunterPacket.bounds.sumEventMassUpper <
        d.hunterPacket.bounds.sumTreeEdgeInterMassLower + 1) :
    BooleanQ2.FPFRepresentable G :=
  FixedFinalMapTwoLevelHunterAdapterPacket.fpfRepresentable_of_mass_hunter_gap
    (n := n) (G := G)
    (Coord := Coord) (Palette := Palette)
    (UnaryIdx := UnaryIdx) (MatchingIdx := MatchingIdx)
    d hAssignmentNonempty hGap

end HunterAdapter

end Packet
end TopPinnedFullSlabSwitch

end PermGroupBoolean.Q2fpf

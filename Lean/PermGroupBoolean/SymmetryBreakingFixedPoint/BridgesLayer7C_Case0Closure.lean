/-
# SymmetryBreakingFixedPoint/BridgesLayer7C_Case0Closure.lean

Case-0 analysis for `ReserveMarkerSemanticsAtomCountCasePacket`.

The main Lean-closed result in this file is structural: in the current RelationConstruction
encoding, `ResidualAtomCount LD 0` is equivalent to the degenerate local-window
identity `LD.H = LD.G`.  This is stronger than the one-way helper already in
`BridgesLayer5B`: if `LD.H ≠ LD.G`, the empty Hom-label gives at least one
visible residual subgroup, and finiteness of Hom-labels lets us choose a
minimal visible residual subgroup, hence a `ResidualAtom`.

This does not construct the missing reserve-marker semantics record.  It
reduces case 0 to the sharply stated degenerate-window semantic packet below.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer7
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer5B
import Mathlib.Order.Preorder.Finite

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open BooleanFixedPointSymmetry

namespace RelationConstruction

variable {BA : BoolAction} {LD : LocalData BA}

/-- The visible residual subgroup cut out by a Hom-label inside the local
window `LD.H`. -/
def VisibleResidualSubgroup (LD : LocalData BA) (β : HomLabel BA) :
    Subgroup BA.K0 :=
  LD.H ⊓ LabelStab β

/-- A Hom-label is a visible residual candidate when it is admissible and its
visible residual subgroup lies strictly above `LD.G`. -/
def VisibleResidualCandidate (LD : LocalData BA) (β : HomLabel BA) : Prop :=
  Admissible LD β ∧ LD.G < VisibleResidualSubgroup LD β

/-- The empty Hom-label has full label stabilizer. -/
theorem labelStab_empty_eq_top (BA : BoolAction) :
    LabelStab ({ X := ∅, Y := ∅ } : HomLabel BA) = ⊤ := by
  simp [LabelStab, boolAction_stab_empty BA]

/-- If `LD.G < LD.H`, there is at least one visible residual candidate: the
empty source-equals-target label, whose stabilizer is `⊤`. -/
theorem visibleResidualCandidate_empty_of_G_lt_H
    (hGH : LD.G < LD.H) :
    VisibleResidualCandidate LD ({ X := ∅, Y := ∅ } : HomLabel BA) := by
  constructor
  · exact admissible_source_eq LD ∅
  · unfold VisibleResidualSubgroup
    rw [labelStab_empty_eq_top BA, inf_top_eq]
    exact hGH

/-- A nondegenerate local window always has a residual atom.  The proof chooses
a minimal visible residual subgroup among the finite Hom-label space. -/
theorem residualAtom_nonempty_of_G_lt_H
    (hGH : LD.G < LD.H) :
    Nonempty (ResidualAtom LD) := by
  classical
  let cand : Set (HomLabel BA) := {β | VisibleResidualCandidate LD β}
  have hCand_nonempty : cand.Nonempty := by
    exact ⟨{ X := ∅, Y := ∅ },
      visibleResidualCandidate_empty_of_G_lt_H (LD := LD) hGH⟩
  have hCand_finite : cand.Finite := Set.toFinite cand
  obtain ⟨β, hβmin⟩ :=
    hCand_finite.exists_minimalFor
      (fun β : HomLabel BA => VisibleResidualSubgroup LD β)
      cand hCand_nonempty
  have hβcand : VisibleResidualCandidate LD β := hβmin.1
  refine ⟨{
    K := VisibleResidualSubgroup LD β
    hGsub := hβcand.2
    hKsubH := by
      unfold VisibleResidualSubgroup
      exact inf_le_left
    β := β
    hβAdm := hβcand.1
    hKeq := rfl
    minimal_above_G := ?_
  }⟩
  intro K' β' hGK' hK'K hβ'Adm hK'eq
  have hβ'cand : VisibleResidualCandidate LD β' := by
    constructor
    · exact hβ'Adm
    · unfold VisibleResidualSubgroup
      rw [← hK'eq]
      exact hGK'
  have hβ'leβ :
      VisibleResidualSubgroup LD β' ≤ VisibleResidualSubgroup LD β := by
    unfold VisibleResidualSubgroup at hK'K ⊢
    rw [← hK'eq]
    exact hK'K.le
  have hβleβ' :
      VisibleResidualSubgroup LD β ≤ VisibleResidualSubgroup LD β' :=
    hβmin.2 hβ'cand hβ'leβ
  have hKleK' : VisibleResidualSubgroup LD β ≤ K' := by
    unfold VisibleResidualSubgroup at hβleβ'
    rwa [← hK'eq] at hβleβ'
  exact (not_le_of_gt hK'K) hKleK'

/-- If `LD.H ≠ LD.G`, then the local window has a residual atom. -/
theorem residualAtom_nonempty_of_H_ne_G
    (hHG : LD.H ≠ LD.G) :
    Nonempty (ResidualAtom LD) := by
  exact residualAtom_nonempty_of_G_lt_H
    (LD := LD) (lt_of_le_of_ne LD.hGsubH hHG.symm)

/-- No residual atoms force the local window to be degenerate: `LD.H = LD.G`. -/
theorem H_eq_G_of_noResidualAtoms
    (hEmpty : IsEmpty (ResidualAtom LD)) :
    LD.H = LD.G := by
  by_contra hHG
  obtain ⟨A⟩ := residualAtom_nonempty_of_H_ne_G (LD := LD) hHG
  exact hEmpty.false A

/-- A zero explicit residual-atom count is equivalent to `IsEmpty`. -/
theorem isEmpty_residualAtom_of_residualAtomCount_zero
    (hCount : ResidualAtomCount LD 0) :
    IsEmpty (ResidualAtom LD) := by
  rcases hCount with ⟨inst, hcard⟩
  letI := inst
  exact Fintype.card_eq_zero_iff.mp hcard

/-- An empty residual-atom type has explicit residual-atom count zero. -/
theorem residualAtomCount_zero_of_isEmpty
    (hEmpty : IsEmpty (ResidualAtom LD)) :
    ResidualAtomCount LD 0 := by
  classical
  exact ⟨inferInstance, Fintype.card_eq_zero_iff.mpr hEmpty⟩

/-- `ResidualAtomCount LD 0` forces `LD.H = LD.G`. -/
theorem H_eq_G_of_residualAtomCount_zero
    (hCount : ResidualAtomCount LD 0) :
    LD.H = LD.G :=
  H_eq_G_of_noResidualAtoms
    (isEmpty_residualAtom_of_residualAtomCount_zero (LD := LD) hCount)

/-- If `LD.H = LD.G`, then the explicit residual-atom count is zero. -/
theorem residualAtomCount_zero_of_H_eq_G
    (hHG : LD.H = LD.G) :
    ResidualAtomCount LD 0 :=
  residualAtomCount_zero_of_isEmpty
    (noResidualAtoms_of_H_eq_G (LD := LD) hHG)

/-- In the current RelationConstruction encoding, "zero residual atoms" is exactly the
degenerate local-window equation `LD.H = LD.G`. -/
theorem residualAtomCount_zero_iff_H_eq_G :
    ResidualAtomCount LD 0 ↔ LD.H = LD.G := by
  constructor
  · exact H_eq_G_of_residualAtomCount_zero (LD := LD)
  · exact residualAtomCount_zero_of_H_eq_G (LD := LD)

/-- A cut label has `LD.G` inside its label stabilizer. -/
theorem le_labelStab_of_cutsToG
    {β : HomLabel BA} (hCut : CutsToG LD β) :
    LD.G ≤ LabelStab β := by
  intro g hg
  have hgInf : g ∈ LD.H ⊓ LabelStab β := by
    rw [hCut]
    exact hg
  exact hgInf.2

end RelationConstruction

/-! ## Case-0 semantic reduction -/

/-- Degenerate-window version of the case-0 semantic packet.

By `RelationConstruction.residualAtomCount_zero_iff_H_eq_G`, this is equivalent to
`ReserveMarkerSemanticsCase0Packet` in the current encoding.  It is still a
paper-side semantic construction obligation: it must build the concrete
`ReserveMarkerSemantics` record and the SymmetryBreakingFixedPoint movement clause from the
degenerate RelationConstruction cut context, without assuming `SymmetryBreakingFixedPointRepresentable G`. -/
def ReserveMarkerSemanticsDegenerateHCasePacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : RelationConstruction.BoolAction.{0}) (LD : RelationConstruction.LocalData BA)
      (β : RelationConstruction.HomLabel BA),
      LD.H = LD.G →
      RelationConstruction.Admissible LD β → RelationConstruction.CutsToG LD β →
      ∃ S : ReserveMarkerSemantics G LD β,
        ReserveMarkerSemanticsSymmetryBreakingFixedPointMove S

/-- The degenerate-window semantic packet implies the original atom-count
case-0 packet. -/
theorem reserveMarkerSemanticsCase0Packet_of_degenerateHCase
    (hDeg : ReserveMarkerSemanticsDegenerateHCasePacket) :
    ReserveMarkerSemanticsCase0Packet := by
  intro n _ G hG_nontrivial hRep BA LD β hCount hAdm hCut
  exact hDeg G hG_nontrivial hRep BA LD β
    (RelationConstruction.H_eq_G_of_residualAtomCount_zero (LD := LD) hCount)
    hAdm hCut

/-- The original atom-count case-0 packet implies the degenerate-window
semantic packet. -/
theorem degenerateHCase_of_reserveMarkerSemanticsCase0Packet
    (hCase0 : ReserveMarkerSemanticsCase0Packet) :
    ReserveMarkerSemanticsDegenerateHCasePacket := by
  intro n _ G hG_nontrivial hRep BA LD β hHG hAdm hCut
  exact hCase0 G hG_nontrivial hRep BA LD β
    (RelationConstruction.residualAtomCount_zero_of_H_eq_G (LD := LD) hHG)
    hAdm hCut

/-- Case 0 is equivalent to the degenerate-window semantic construction
packet.  This is the strongest Lean-closed reduction obtained here. -/
theorem reserveMarkerSemanticsCase0Packet_iff_degenerateHCase :
    ReserveMarkerSemanticsCase0Packet ↔
      ReserveMarkerSemanticsDegenerateHCasePacket := by
  constructor
  · exact degenerateHCase_of_reserveMarkerSemanticsCase0Packet
  · exact reserveMarkerSemanticsCase0Packet_of_degenerateHCase

/-- If a direct symmetry-breaking fixed-point representative can be supplied for every case-0 input,
then the semantic case-0 packet follows by the canonical semantic package from
`BridgesLayer7`.  This states the exact non-circular theorem shape that would
suffice to close case 0 without constructing all semantic fields directly. -/
theorem reserveMarkerSemanticsCase0Packet_of_case0_symmetryBreakingFixedPointRepresentable
    (hSymmetryBreakingFixedPoint :
      ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
        G ≠ ⊥ → Representable G →
        ∀ (BA : RelationConstruction.BoolAction.{0}) (LD : RelationConstruction.LocalData BA)
          (β : RelationConstruction.HomLabel BA),
          ResidualAtomCount LD 0 →
          RelationConstruction.Admissible LD β → RelationConstruction.CutsToG LD β →
          SymmetryBreakingFixedPointRepresentable G) :
    ReserveMarkerSemanticsCase0Packet := by
  intro n _ G hG_nontrivial hRep BA LD β hCount hAdm hCut
  exact reserveMarkerSemantics_of_symmetryBreakingFixedPointRepresentable
    (hSymmetryBreakingFixedPoint G hG_nontrivial hRep BA LD β hCount hAdm hCut) BA LD β

#print axioms RelationConstruction.residualAtomCount_zero_iff_H_eq_G
#print axioms reserveMarkerSemanticsCase0Packet_iff_degenerateHCase

end PermGroupBoolean.SymmetryBreakingFixedPoint

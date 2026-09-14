/-
# SymmetryBreakingFixedPoint/BridgesLayer7C2_DegenerateHClosure.lean

Round-12a degenerate-H analysis.

This file deliberately does not claim an unconditional closure of
`ReserveMarkerSemanticsDegenerateHCasePacket`.  Instead it records the sharp
Lean reduction discovered by the closure attempt: the degenerate-H packet is
equivalent to the full top-level `UniversalSymmetryBreakingFixedPointRepresentability`.

Consequently, closing the packet directly would close SymmetryBreakingFixedPoint itself.  The
remaining work is therefore the same paper-side symmetry-breaking fixed-point construction, not a
minor `LD.H = LD.G` bookkeeping case.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer7C_Case0Closure
import PermGroupBoolean.SymmetryBreakingFixedPoint.Statement

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open BooleanFixedPointSymmetry

/-! ## A trivial RelationConstruction cut context -/

/-- The one-point Boolean action used only to instantiate a degenerate-H
semantic packet.  It carries no information about the external permutation
group `G`; that separation is exactly what makes the reduction below sharp. -/
def degenerateHTrivialBoolAction : RelationConstruction.BoolAction.{0} where
  Ω := Unit
  K0 := Unit
  smul := fun _ x => x
  one_smul := by
    intro x
    rfl
  mul_smul := by
    intro g h x
    rfl

/-- The trivial local datum has `H = G = ⊤`, hence is degenerate. -/
def degenerateHTrivialLocalData :
    RelationConstruction.LocalData degenerateHTrivialBoolAction where
  G := ⊤
  H := ⊤
  hGsubH := by
    intro g hg
    exact trivial
  normalGinH := by
    intro h hh g hg
    exact trivial

/-- The empty label in the trivial action. -/
def degenerateHTrivialLabel :
    RelationConstruction.HomLabel degenerateHTrivialBoolAction where
  X := ∅
  Y := ∅

theorem degenerateHTrivialLabel_admissible :
    RelationConstruction.Admissible degenerateHTrivialLocalData
      degenerateHTrivialLabel := by
  exact RelationConstruction.admissible_source_eq degenerateHTrivialLocalData ∅

theorem degenerateHTrivialLabel_cutsToG :
    RelationConstruction.CutsToG degenerateHTrivialLocalData
      degenerateHTrivialLabel := by
  unfold RelationConstruction.CutsToG degenerateHTrivialLocalData
  simp [degenerateHTrivialLabel, RelationConstruction.labelStab_empty_eq_top]

/-! ## Degenerate-H packet equivalence -/

/-- A closed degenerate-H semantic packet would close the full SymmetryBreakingFixedPoint
conjecture.  The proof instantiates the packet on the trivial RelationConstruction context,
then consumes the returned semantic record through the existing Layer-7
reserve-marker theorem. -/
theorem universalSymmetryBreakingFixedPointRepresentability_of_reserveMarkerSemanticsDegenerateHCasePacket
    (hDeg : ReserveMarkerSemanticsDegenerateHCasePacket) :
    UniversalSymmetryBreakingFixedPointRepresentability := by
  intro n _ G hG_nontrivial hRep
  obtain ⟨S, hMove⟩ :=
    hDeg G hG_nontrivial hRep
      degenerateHTrivialBoolAction
      degenerateHTrivialLocalData
      degenerateHTrivialLabel
      rfl
      degenerateHTrivialLabel_admissible
      degenerateHTrivialLabel_cutsToG
  exact symmetryBreakingFixedPointRepresentable_of_markerConfig G
    (reserveMarkerConfigOfSemantics S)
    (reserveMarkerHypotheses_of_semantics S hMove)

/-- Conversely, the full SymmetryBreakingFixedPoint conjecture immediately supplies the
degenerate-H semantic packet via the canonical semantic package built from an
already-known symmetry-breaking fixed-point representative. -/
theorem reserveMarkerSemanticsDegenerateHCasePacket_of_universalSymmetryBreakingFixedPointRepresentability
    (hSymmetryBreakingFixedPoint : UniversalSymmetryBreakingFixedPointRepresentability) :
    ReserveMarkerSemanticsDegenerateHCasePacket := by
  intro n _ G hG_nontrivial hRep BA LD β _hHG _hAdm _hCut
  exact reserveMarkerSemantics_of_symmetryBreakingFixedPointRepresentable
    (hSymmetryBreakingFixedPoint n G hG_nontrivial hRep) BA LD β

/-- The degenerate-H case-0 semantic packet is exactly as strong as the
top-level SymmetryBreakingFixedPoint conjecture. -/
theorem reserveMarkerSemanticsDegenerateHCasePacket_iff_universalSymmetryBreakingFixedPointRepresentability :
    ReserveMarkerSemanticsDegenerateHCasePacket ↔ UniversalSymmetryBreakingFixedPointRepresentability := by
  constructor
  · exact universalSymmetryBreakingFixedPointRepresentability_of_reserveMarkerSemanticsDegenerateHCasePacket
  · exact reserveMarkerSemanticsDegenerateHCasePacket_of_universalSymmetryBreakingFixedPointRepresentability

end PermGroupBoolean.SymmetryBreakingFixedPoint

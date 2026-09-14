/-
# Q2nono/BridgesLayer7C2_DegenerateHClosure.lean

Round-12a degenerate-H analysis.

This file deliberately does not claim an unconditional closure of
`ReserveMarkerSemanticsDegenerateHCasePacket`.  Instead it records the sharp
Lean reduction discovered by the closure attempt: the degenerate-H packet is
equivalent to the full top-level `Q2NonoConjecture`.

Consequently, closing the packet directly would close Q2nono itself.  The
remaining work is therefore the same paper-side no-no construction, not a
minor `LD.H = LD.G` bookkeeping case.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7C_Case0Closure
import PermGroupBoolean.Q2nono.Statement

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-! ## A trivial Q2B2 cut context -/

/-- The one-point Boolean action used only to instantiate a degenerate-H
semantic packet.  It carries no information about the external permutation
group `G`; that separation is exactly what makes the reduction below sharp. -/
def degenerateHTrivialBoolAction : Q2B2.BoolAction.{0} where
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
    Q2B2.LocalData degenerateHTrivialBoolAction where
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
    Q2B2.HomLabel degenerateHTrivialBoolAction where
  X := ∅
  Y := ∅

theorem degenerateHTrivialLabel_admissible :
    Q2B2.Admissible degenerateHTrivialLocalData
      degenerateHTrivialLabel := by
  exact Q2B2.admissible_source_eq degenerateHTrivialLocalData ∅

theorem degenerateHTrivialLabel_cutsToG :
    Q2B2.CutsToG degenerateHTrivialLocalData
      degenerateHTrivialLabel := by
  unfold Q2B2.CutsToG degenerateHTrivialLocalData
  simp [degenerateHTrivialLabel, Q2B2.labelStab_empty_eq_top]

/-! ## Degenerate-H packet equivalence -/

/-- A closed degenerate-H semantic packet would close the full Q2nono
conjecture.  The proof instantiates the packet on the trivial Q2B2 context,
then consumes the returned semantic record through the existing Layer-7
reserve-marker theorem. -/
theorem q2NonoConjecture_of_reserveMarkerSemanticsDegenerateHCasePacket
    (hDeg : ReserveMarkerSemanticsDegenerateHCasePacket) :
    Q2NonoConjecture := by
  intro n _ G hG_nontrivial hRep
  obtain ⟨S, hMove⟩ :=
    hDeg G hG_nontrivial hRep
      degenerateHTrivialBoolAction
      degenerateHTrivialLocalData
      degenerateHTrivialLabel
      rfl
      degenerateHTrivialLabel_admissible
      degenerateHTrivialLabel_cutsToG
  exact noNoRepresentable_of_markerConfig G
    (reserveMarkerConfigOfSemantics S)
    (reserveMarkerHypotheses_of_semantics S hMove)

/-- Conversely, the full Q2nono conjecture immediately supplies the
degenerate-H semantic packet via the canonical semantic package built from an
already-known no-no representative. -/
theorem reserveMarkerSemanticsDegenerateHCasePacket_of_q2NonoConjecture
    (hQ2nono : Q2NonoConjecture) :
    ReserveMarkerSemanticsDegenerateHCasePacket := by
  intro n _ G hG_nontrivial hRep BA LD β _hHG _hAdm _hCut
  exact reserveMarkerSemantics_of_noNoRepresentable
    (hQ2nono n G hG_nontrivial hRep) BA LD β

/-- The degenerate-H case-0 semantic packet is exactly as strong as the
top-level Q2nono conjecture. -/
theorem reserveMarkerSemanticsDegenerateHCasePacket_iff_q2NonoConjecture :
    ReserveMarkerSemanticsDegenerateHCasePacket ↔ Q2NonoConjecture := by
  constructor
  · exact q2NonoConjecture_of_reserveMarkerSemanticsDegenerateHCasePacket
  · exact reserveMarkerSemanticsDegenerateHCasePacket_of_q2NonoConjecture

end PermGroupBoolean.Q2nono

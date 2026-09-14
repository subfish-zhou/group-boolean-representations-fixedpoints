/-
# RelationConstruction.Integration — T16 B2_reserveCover1_of_localNormalForm.

**M13 milestone (2026-06-30 八千代):**
Paper-faithful Lean translation of the top-level integration theorem
T16. NO `True` placeholders, NO `sorry`, NO axiom inflation.

T16 is the case-dispatcher integration of T1-T15: given a local factor
in normal form, the appropriate branch (Natural/GK, Affine, Regular/DRR,
Product/Diagonal, MatchingTriangle) produces a tier-1 cut.

Per noi M2.7 acceptance:
- "T16 proof is a case dispatcher, not new math";
- "`#print axioms` shows named Cert/external axioms, not hidden broad axioms".

The Lean proof is a 5-way `Or.elim` over the dispatch witness, each
branch projecting the cut witness from the appropriate sub-dispatcher
in `A06_LocalFactor.lean`. NO new mathematical content.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A06_LocalFactor
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A07_A08_Assembly
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A09_RegularDRR
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A10_MultiAtom

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### T16 B2_reserveCover1_of_localNormalForm (paper integration). -/

/-- **T16 (paper-level integration: tier-1 cut for every local factor in normal form).**

Given local data `LD` in `LocalFactorNormalForm` plus a 5-way
classification dispatch witness (paper sub-6 §1-§5), there exists an
admissible Hom-label `β` cutting to `G` — i.e. the local factor is
tier-1.

This is paper's main "B2 reserveCover-1" conclusion (with `1`
denoting the tier-1 cut count). The Lean proof is a case dispatcher
over the 5 sub-dispatcher branches.

Per noi M2.7 acceptance criterion: this theorem's axiom cone shows
**only** named `Cert.*` external axioms plus explicit theorem hypotheses
(DMH/GK/Babai/Whitney now supplied upstream as explicit hypotheses and Witt
handled by concrete checked data) when its inputs route through those branches,
plus the Lean kernel standard `[propext, Classical.choice, Quot.sound]`. No
project-local axiom inflation. -/
theorem B2_reserveCover1_of_localNormalForm
    {BA : BoolAction} (LD : LocalData BA)
    (_hNF : LocalFactorNormalForm LD)
    (dispatch_witness :
      LocalFactor_NaturalOrGK LD ∨
      LocalFactor_AffineExceptions LD ∨
      LocalFactor_RegularOrDRR LD ∨
      LocalFactor_ProductOrDiagonal LD ∨
      LocalFactor_MatchingTriangle LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β := by
  rcases dispatch_witness with h | h | h | h | h
  · -- Branch 1: natural alternating / GK; project the typed witness.
    exact LocalFactor_NaturalOrGK.projects h
  · -- Branch 2: affine A6/A7 exceptions; project the typed witness.
    exact LocalFactor_AffineExceptions.projects h
  · -- Branch 3: regular set or Babai-DRR; project the typed witness.
    exact LocalFactor_RegularOrDRR.projects h
  · -- Branch 4: tensor / diagonal product; project the typed witness.
    exact LocalFactor_ProductOrDiagonal.projects h
  · -- Branch 5: matching triangle; project the typed witness.
    exact LocalFactor_MatchingTriangle.projects h

/-! ### T16 paper-shape variant: explicit normal-form-aware version. -/

/-- **T16 (alternative form): given normal form + ANY classification
witness, derive cut**.

This phrasing makes explicit that T16 takes the normal-form hypothesis
`hNF` (consumed when proving the dispatch) plus the dispatch itself
(which paper-level classification provides for any local factor).

The honest scope: T16 does not reprove the classification theorem (paper
sub-6 §1-§5 is the substantive classification work that establishes the
dispatch always holds); T16 packages the case-by-case routing once a
classification is established.
-/
theorem B2_reserveCover1_alt
    {BA : BoolAction} (LD : LocalData BA)
    (hNF : LocalFactorNormalForm LD)
    (dispatch_witness :
      LocalFactor_NaturalOrGK LD ∨
      LocalFactor_AffineExceptions LD ∨
      LocalFactor_RegularOrDRR LD ∨
      LocalFactor_ProductOrDiagonal LD ∨
      LocalFactor_MatchingTriangle LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  B2_reserveCover1_of_localNormalForm LD hNF dispatch_witness

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-
# RelationConstruction.A35_Classification5Way — Sub-MOUNT-1 §5 classification dispatcher skeleton (八千代 build)

Builds the HONEST-STAGING dispatcher surface from Noi's Sub-MOUNT-1 §5: names the
five-way local-factor classification as a `Prop` (`Classification5Way`), and gives
the UNCONDITIONAL T16 shape `B2_reserveCover1_of_classification` that consumes it.

This makes the project ledger honest WITHOUT closing the long pole: the
`Classification5Way` hypothesis is exactly paper sub-6 §1-§5, which Noi is
attacking (the `NoRegularBooleanRelationClassification` / `BooleanHomHelly` long
pole). T16 is the case-dispatcher — already proved in Integration.lean. This file
just exposes the named classification Prop so the dependency is visible in the
ledger, NOT hidden inside a monolithic theorem.

  [✓ Lean]  `Classification5Way LD : Prop` — the five-way disjunction, named.
  [✓ Lean]  `B2_reserveCover1_of_classification`: `LocalFactorNormalForm` +
            `Classification5Way` ⇒ tier-1 cut, via the existing T16 dispatcher.
            NO new axiom — `Classification5Way` is a HYPOTHESIS, not an `axiom`.
  [△ paper] `Classification5Way LD` itself (that EVERY normal-form local factor
            satisfies the disjunction) is paper sub-6 §1-§5 — the genuine open
            theorem (Noi's long pole). Deliberately NOT axiomatized here: callers
            must supply it, keeping the ledger boundary explicit.

Per Noi §5: "split into classification_decision_tree + separately prove hNoReg;
this avoids hiding the long pole inside a monolithic theorem." This file is the
`Classification5Way` Prop + the dispatcher; the decision-tree proof is the
MOUNT-1 paper target (Noi's lane), the long pole is `NoRegularBooleanRelation`.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Integration

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-- **Sub-MOUNT-1 named classification Prop.** The five-way local-factor
classification disjunction (paper sub-6 §1-§5). Naming it as a `Prop` makes the
dependency explicit in the ledger: T16 is unconditional GIVEN this, and this is
exactly the open classification theorem (Noi's long pole), NOT an axiom. -/
def Classification5Way {BA : BoolAction} (LD : LocalData BA) : Prop :=
  LocalFactor_NaturalOrGK LD ∨
  LocalFactor_AffineExceptions LD ∨
  LocalFactor_RegularOrDRR LD ∨
  LocalFactor_ProductOrDiagonal LD ∨
  LocalFactor_MatchingTriangle LD

/-- **T16 unconditional shape (given the named classification).** Identical content
to `B2_reserveCover1_of_localNormalForm`, but phrased against the named
`Classification5Way` Prop so the ledger reads
`Classification5Way ⇒ tier-1 cut [✓ Lean dispatcher]` with the classification
itself as the visible open boundary. NO new axiom. -/
theorem B2_reserveCover1_of_classification
    {BA : BoolAction} (LD : LocalData BA)
    (hNF : LocalFactorNormalForm LD)
    (hClass : Classification5Way LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  B2_reserveCover1_of_localNormalForm LD hNF hClass

/-- **Decision-tree staging surface (Noi §5).** The honest MOUNT-1 target: a proof
that `LocalFactorNormalForm` ALONE yields `Classification5Way` would close the main
theorem. Stated here as the named implication so the open obligation is a single
visible Prop, not buried. Callers/paper supply the proof; until then it is the
explicit classification boundary. -/
def Classification5Way_of_NormalForm {BA : BoolAction} (LD : LocalData BA) : Prop :=
  LocalFactorNormalForm LD → Classification5Way LD

/-- **Main-theorem assembly (conditional on the classification staging).** If the
decision-tree implication holds (the MOUNT-1 paper target), then EVERY normal-form
local factor is tier-1 — the RelationConstruction main conclusion. This is the single honest
reduction: RelationConstruction main ⇐ `Classification5Way_of_NormalForm` (paper sub-6), nothing
else. NO axiom; the classification is a hypothesis. -/
theorem B2_reserveCover1_main
    {BA : BoolAction} (LD : LocalData BA)
    (hStage : Classification5Way_of_NormalForm LD)
    (hNF : LocalFactorNormalForm LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  B2_reserveCover1_of_classification LD hNF (hStage hNF)

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-
# RelationConstruction.A11_TypedDispatch — M15-α typed dispatch from M14 branches to T14/T15.

**M15-α milestone (2026-06-30 八千代, noi spec):**

Polish-only typed-dispatch surfaces connecting the **M14 branch-structure
witnesses** (`A06_LocalFactor.lean`) into the **T14 / T15 / MultiAtom
surfaces** (`A10_MultiAtom.lean`). NO new paper claims, NO new
classification theorem, NO new Hall/codes construction.

Per noi M15-α acceptance:
- old M14 / M16 surfaces are unchanged;
- new dispatch theorems consume the existing
  `LocalFactor_*BranchStructure` / `.projects` surfaces and route to
  existing T14 / T15 / MultiAtom conclusions;
- ledger says **conditional typed-dispatcher, not global classification
  closure**.

The substantive paper content (when the dispatch witness actually
holds, when each branch's kind is appropriate, etc.) is *not* re-proved
here. We only re-arrange existing typed data.

## Surfaces added

1. `MatchingTriangleBranch.toGraphCellWitness` — typed data converter
   from a `kind = graphCellS3` branch to a T14
   `MultiAtomTier2GraphCellWitness`. Both records carry the same three
   fields (`beta`, `beta_admissible`, `beta_cutsToG`).

2. `MatchingTriangleBranch.toHypergraphDispatch` — typed data converter
   from a `kind = hypergraphReduction` branch to a T15 4-way
   dispatch input, plugging the branch's existential into
   `CellDerivative_support_drop_branch` (the first sub-lemma slot, any
   of the four would work since each is the same existential).

3. `LocalFactor_MatchingTriangle.cuts_via_T14_T15` — Prop-level
   dispatcher: a non-empty matching-triangle branch routes through
   **T14** (graph-cell case) **or T15** (hypergraph case) into the
   classical `∃ β, Admissible ∧ CutsToG` interface.

4. `B2_reserveCover1_via_T14_T15_typed` — polished 5-way dispatcher
   variant of `Integration.B2_reserveCover1_of_localNormalForm`. For
   branches 1-4 it uses the existing `.projects`; for branch 5 it
   routes through (3) above, exercising T14/T15.

This file is **additive**: nothing in A06 / A10 / Integration changes.

## Ledger seam

The dispatch theorems carry the **same conditionality** as the
underlying M13 / M14 surfaces: they assume the dispatch witness has
already been provided (paper-level classification has been performed)
and they assume the matching-triangle branch's `kind` field is set
correctly. They re-arrange typed data; they do not re-prove paper
content.

`#print axioms` for every new declaration should show only the Lean
kernel standard `[propext, Classical.choice, Quot.sound]` — no
project-local axiom inflation, no `Cert.*` external dependencies
(those are downstream of the *data* in the branch records).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A06_LocalFactor
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A10_MultiAtom
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Integration

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### M15-α.1 : MatchingTriangleBranch → T14 graph-cell witness. -/

/-- **M15-α.1**: typed converter from an M14 `MatchingTriangleBranch`
to an M12 `MultiAtomTier2GraphCellWitness`.

Both records carry the same triple `(beta, beta_admissible,
beta_cutsToG)`. The branch's `kind` field is intentionally **not**
consulted: the conversion is structural, valid for any kind. This
matches the M15-α "no new paper claim" rule — we are simply
re-tagging an admissible cut witness with the T14 record name.

Downstream code that wants to assert "this branch is the graphCellS3
case" can either project `.kind` separately or use a dependent
constructor; we keep the converter kind-agnostic to preserve typed
polish without adding implicit content. -/
def MatchingTriangleBranch.toGraphCellWitness
    {BA : BoolAction} {LD : LocalData BA}
    (b : MatchingTriangleBranch LD) :
    MultiAtomTier2GraphCellWitness LD :=
  { beta := b.beta
    beta_admissible := b.beta_admissible
    beta_cutsToG := b.beta_cutsToG }

/-- **M15-α.1 corollary**: an M14 branch yields the T14 cut conclusion
directly through `multiAtomIsS3Triangle_graphCell_yields_cut`.

This is the **same Prop** as `LocalFactor_MatchingTriangle.projects`
applied to a singleton branch; the value of this lemma is that it
factors the route through T14's stated theorem rather than collapsing
straight to the existential. -/
theorem MatchingTriangleBranch.cuts_via_T14
    {BA : BoolAction} {LD : LocalData BA}
    (b : MatchingTriangleBranch LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  multiAtomIsS3Triangle_graphCell_yields_cut (b.toGraphCellWitness)

/-! ### M15-α.2 : MatchingTriangleBranch → T15 hypergraph dispatch. -/

/-- **M15-α.2**: typed converter from an M14 `MatchingTriangleBranch`
to a T15 4-way dispatch input. We pack the branch's
`(beta, beta_admissible, beta_cutsToG)` existential into the
`CellDerivative_support_drop_branch` slot.

Each of the four T15 sub-branches (`CellDerivative_support_drop`,
`IteratedDerivative_reaches_low_support`, `PairShadow_nonconstant_graph`,
`ConstantShadow_design_route`) is *the same definition* — namely
`∃ β, Admissible LD β ∧ CutsToG LD β`. Routing through any one of
them produces the same T15 conclusion. We pick slot 1 by convention. -/
def MatchingTriangleBranch.toHypergraphDispatch
    {BA : BoolAction} {LD : LocalData BA}
    (b : MatchingTriangleBranch LD) :
    CellDerivative_support_drop_branch LD ∨
    IteratedDerivative_reaches_low_support_branch LD ∨
    PairShadow_nonconstant_graph_branch LD ∨
    ConstantShadow_design_route_branch LD :=
  Or.inl ⟨b.beta, b.beta_admissible, b.beta_cutsToG⟩

/-- **M15-α.2 corollary**: an M14 branch yields the T15 cut conclusion
through `hypergraphCellReduction`. Same Prop as
`.projects`; the value here is that the route goes through T15's
stated theorem. -/
theorem MatchingTriangleBranch.cuts_via_T15
    {BA : BoolAction} {LD : LocalData BA}
    (b : MatchingTriangleBranch LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  hypergraphCellReduction LD (b.toHypergraphDispatch)

/-! ### M15-α.3 : LocalFactor_MatchingTriangle Prop-level dispatcher. -/

/-- **M15-α.3 (Prop-level typed dispatcher)**: a non-empty
matching-triangle branch yields the cut existential, routing through
**T14** when the branch's `kind = graphCellS3` and through **T15** when
`kind = hypergraphReduction`.

The result Prop is identical to `LocalFactor_MatchingTriangle.projects`,
but the proof now exercises T14 / T15 explicitly. This is the M15-α
"typed dispatch" surface: same conclusion, structured routing.

NO new paper claim — both branches produce the same cut witness via
the branch's own `(beta, beta_admissible, beta_cutsToG)` triple; the
dispatch only chooses whether that triple is laundered through T14 or
T15's stated theorem before being projected. -/
theorem LocalFactor_MatchingTriangle.cuts_via_T14_T15
    {BA : BoolAction} {LD : LocalData BA}
    (h : LocalFactor_MatchingTriangle LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β := by
  rcases h with ⟨b⟩
  cases b.kind with
  | graphCellS3 =>
    exact MatchingTriangleBranch.cuts_via_T14 b
  | hypergraphReduction =>
    exact MatchingTriangleBranch.cuts_via_T15 b

/-! ### M15-α.4 : full 5-way dispatcher using T14/T15 on branch 5. -/

/-- **M15-α.4 (polished 5-way dispatcher)**: the same Prop conclusion
as `Integration.B2_reserveCover1_of_localNormalForm`, but for the
matching-triangle branch the route goes through
`LocalFactor_MatchingTriangle.cuts_via_T14_T15` (which exercises T14 /
T15) instead of the bare `.projects`.

Old `B2_reserveCover1_of_localNormalForm` is preserved unchanged in
`Integration.lean`. This is an additive polish surface; the two
theorems are provably equal (their conclusions are the same Prop) but
have different proof terms.

**Ledger (M15-α)**:
- This is a **conditional** typed dispatcher: it consumes a
  paper-level classification witness `dispatch_witness`.
- It does **not** prove the dispatch witness holds; that is
  paper-level classification.
- It does **not** add a new paper claim; the underlying mathematical
  content lives entirely in the branch records and `Cert.*` axioms,
  unchanged.
- The new value is interface polish: the matching-triangle branch
  routes through T14/T15 rather than collapsing straight to
  `.projects`. -/
theorem B2_reserveCover1_via_T14_T15_typed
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
  · -- Branch 1: NaturalOrGK — no T14/T15 surface, use `.projects`.
    exact LocalFactor_NaturalOrGK.projects h
  · -- Branch 2: AffineExceptions — no T14/T15 surface, use `.projects`.
    exact LocalFactor_AffineExceptions.projects h
  · -- Branch 3: RegularOrDRR — no T14/T15 surface, use `.projects`.
    exact LocalFactor_RegularOrDRR.projects h
  · -- Branch 4: ProductOrDiagonal — no T14/T15 surface, use `.projects`.
    exact LocalFactor_ProductOrDiagonal.projects h
  · -- Branch 5: MatchingTriangle — route through T14/T15.
    exact LocalFactor_MatchingTriangle.cuts_via_T14_T15 h

/-
**M15-α.4 ledger note**: `B2_reserveCover1_via_T14_T15_typed` has
the **same statement** as `Integration.B2_reserveCover1_of_localNormalForm`;
only the proof term differs (matching-triangle branch routes through
T14/T15 here, through `.projects` there). Both are conditional on the
same dispatch witness; neither proves the dispatch holds.
-/

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

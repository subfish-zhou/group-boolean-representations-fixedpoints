/-
# RelationConstruction.A15_MatchingTriangleData — honest MatchingTriangle branch packaging.

**A15 milestone (2026-06-30 八千代, noi A14-audit recommendation):**

Fourth Layer-② refinement (after A12 regular-cell, A13 product-split, A14
product/diagonal). A15 packages the **exact hypotheses** of the existing T14
`multiAtomIsS3Triangle_graphCell_yields_cut` and T15 `hypergraphCellReduction`
theorems into concrete data records, then fills the
`MatchingTriangleBranch.beta_cutsToG` field via those theorems instead of
taking a raw cut.

Per noi A14 audit ("next unilateral target is MatchingTriangle packaging...
fields = theorem hypotheses minus conclusion; no invented classification
theorem"): same conservative discipline as A14.

## Honesty scope (per noi A14 audit, applied to A15)

A15 is a **Layer②-refinement / named-hypothesis packaging closure**, NOT a
full Layer① mathematical closure. Two important caveats specific to T14/T15:

1. **T14 graph-cell is a projection, not a structural theorem.**
   `multiAtomIsS3Triangle_graphCell_yields_cut` takes a
   `MultiAtomTier2GraphCellWitness` whose only fields are
   `beta / beta_admissible / beta_cutsToG`, and simply projects them. There is
   **no** more-structural hypothesis than the raw cut itself. So the
   `graphCellS3` packaging is honestly a **re-tag** of an existing witness — it
   exposes the T14 input type as a named data record, but does NOT derive the
   cut from anything weaker. (Per noi: "ledger should say Layer②-refinement
   unless a real structural theorem is proved" — T14 has no such theorem.)

2. **T15 hypergraph reduces a 4-way dispatch of cut-existentials.**
   `hypergraphCellReduction` takes a disjunction of four `*_branch` Props, each
   of which is itself `∃ β, Admissible ∧ CutsToG`. So `HypergraphReductionData`
   carries that disjunction; the cut is still injected (inside one of the four
   disjuncts). The packaging makes the dispatch an inspectable named field, but
   the substantive content is still supplied, not proved.

In both cases the branch becomes **less fake and more inspectable** — the
single raw `beta_cutsToG` is replaced by a named T14-witness / T15-dispatch
data record and a theorem-routed constructor — but it is **not globally
closed**.

## Surfaces added

1. `GraphCellS3Data LD` — wraps the exact T14 hypothesis
   (`witness : MultiAtomTier2GraphCellWitness LD`).
2. `HypergraphReductionData LD` — wraps the exact T15 hypothesis (the 4-way
   `dispatch` disjunction).
3. `GraphCellS3Data.cutsToG` / `HypergraphReductionData.cutsToG` — the cut
   existential, routed through T14 / T15.
4. `MatchingTriangleBranch.ofGraphCellS3Data` / `.ofHypergraphReductionData` —
   branch constructors filling `beta_cutsToG` via T14 / T15. The hypergraph
   constructor is `noncomputable` (it `Exists.choose`s a concrete `β` out of
   the T15 existential).
5. `LocalFactor_MatchingTriangle.ofGraphCellS3Data` / `.ofHypergraphReductionData`
   — bridges to the branch predicate.
6. `B2_reserveCover1_matchingTriangle_ofGraphCell` / `_ofHypergraph` —
   end-to-end cut existentials, routed directly through T14 / T15.

## A15 ledger seam

Fourth Layer-② crack / interface honesty upgrade. It does NOT prove every
matching-triangle local factor supplies such data — that remains paper-side
classification. `#print axioms` for every new declaration shows only
`[propext, Classical.choice, Quot.sound]` (the hypergraph constructor uses
`Classical.choice` via `Exists.choose`; this is standard-cone and introduces
no project-local axiom or `Cert.*` dependency).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A06_LocalFactor
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A10_MultiAtom

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### A15.1 : GraphCellS3Data (exact T14 hypothesis). -/

/-- **A15.1 — GraphCellS3Data (paper sub-10 §1, T14 hypothesis package).**

The exact hypothesis of `multiAtomIsS3Triangle_graphCell_yields_cut`: a
`MultiAtomTier2GraphCellWitness LD`. Wrapped as a named data record so the
T14 input is an inspectable surface.

NOTE (honesty): the T14 witness already carries `beta_cutsToG` as a raw field
(T14 is a projection, not a structural theorem). So this packaging is a
**re-tag** of the existing witness — it does not derive the cut from anything
weaker. See the file-level honesty scope. -/
structure GraphCellS3Data {BA : BoolAction} (LD : LocalData BA) : Type _ where
  witness : MultiAtomTier2GraphCellWitness LD

/-- **A15.1 cut**: a `GraphCellS3Data` yields the cut existential, routed
through T14 `multiAtomIsS3Triangle_graphCell_yields_cut`. -/
theorem GraphCellS3Data.cutsToG
    {BA : BoolAction} {LD : LocalData BA}
    (d : GraphCellS3Data LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  multiAtomIsS3Triangle_graphCell_yields_cut d.witness

/-! ### A15.2 : HypergraphReductionData (exact T15 hypothesis). -/

/-- **A15.2 — HypergraphReductionData (paper sub-10.1, T15 hypothesis package).**

The exact hypothesis of `hypergraphCellReduction`: the 4-way dispatch
disjunction over the cell-derivative / iterated-derivative / pair-shadow /
constant-shadow branches. Wrapped as a named data record.

NOTE (honesty): each disjunct is itself `∃ β, Admissible ∧ CutsToG`, so the
cut is still injected inside one of the four branches; T15 routes whichever
branch holds to the conclusion. See the file-level honesty scope. -/
structure HypergraphReductionData {BA : BoolAction} (LD : LocalData BA) : Type _ where
  dispatch :
    CellDerivative_support_drop_branch LD ∨
    IteratedDerivative_reaches_low_support_branch LD ∨
    PairShadow_nonconstant_graph_branch LD ∨
    ConstantShadow_design_route_branch LD

/-- **A15.2 cut**: a `HypergraphReductionData` yields the cut existential,
routed through T15 `hypergraphCellReduction`. -/
theorem HypergraphReductionData.cutsToG
    {BA : BoolAction} {LD : LocalData BA}
    (d : HypergraphReductionData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  hypergraphCellReduction LD d.dispatch

/-! ### A15.3 : branch constructors (fill `beta_cutsToG` by T14/T15). -/

/-- **A15.3 — `MatchingTriangleBranch.ofGraphCellS3Data`**: build a branch
witness with `kind = graphCellS3`, taking the `beta / beta_admissible /
beta_cutsToG` from the T14 witness. Honestly a re-tag (T14 is a projection). -/
def MatchingTriangleBranch.ofGraphCellS3Data
    {BA : BoolAction} {LD : LocalData BA}
    (d : GraphCellS3Data LD) :
    MatchingTriangleBranch LD :=
  { kind := MatchingTriangleKind.graphCellS3
    beta := d.witness.beta
    beta_admissible := d.witness.beta_admissible
    beta_cutsToG := d.witness.beta_cutsToG }

/-- **A15.3 — `MatchingTriangleBranch.ofHypergraphReductionData`**: build a
branch witness with `kind = hypergraphReduction`, filling `beta` and
`beta_cutsToG` by `Exists.choose`-ing a concrete cut out of the T15
existential `hypergraphCellReduction LD d.dispatch`.

`noncomputable` because it extracts a `HomLabel` (data) from a `Prop`
existential via `Classical.choice`; this keeps the cone standard
(`Classical.choice`) and introduces no project-local axiom. -/
noncomputable def MatchingTriangleBranch.ofHypergraphReductionData
    {BA : BoolAction} {LD : LocalData BA}
    (d : HypergraphReductionData LD) :
    MatchingTriangleBranch LD :=
  { kind := MatchingTriangleKind.hypergraphReduction
    beta := (hypergraphCellReduction LD d.dispatch).choose
    beta_admissible := (hypergraphCellReduction LD d.dispatch).choose_spec.1
    beta_cutsToG := (hypergraphCellReduction LD d.dispatch).choose_spec.2 }

/-! ### A15.4 : LocalFactor bridges. -/

/-- **A15.4 — `LocalFactor_MatchingTriangle.ofGraphCellS3Data`**: a graph-cell
data record yields the branch predicate. -/
theorem LocalFactor_MatchingTriangle.ofGraphCellS3Data
    {BA : BoolAction} {LD : LocalData BA}
    (d : GraphCellS3Data LD) :
    LocalFactor_MatchingTriangle LD :=
  ⟨MatchingTriangleBranch.ofGraphCellS3Data d⟩

/-- **A15.4 — `LocalFactor_MatchingTriangle.ofHypergraphReductionData`**: a
hypergraph-reduction data record yields the branch predicate. -/
theorem LocalFactor_MatchingTriangle.ofHypergraphReductionData
    {BA : BoolAction} {LD : LocalData BA}
    (d : HypergraphReductionData LD) :
    LocalFactor_MatchingTriangle LD :=
  ⟨MatchingTriangleBranch.ofHypergraphReductionData d⟩

/-! ### A15.5 : end-to-end cut existentials. -/

/-- **A15.5 — end-to-end (graph-cell)**: a `GraphCellS3Data` produces a tier-1
cut, routed directly through T14. -/
theorem B2_reserveCover1_matchingTriangle_ofGraphCell
    {BA : BoolAction} (LD : LocalData BA)
    (d : GraphCellS3Data LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  d.cutsToG

/-- **A15.5 — end-to-end (hypergraph)**: a `HypergraphReductionData` produces a
tier-1 cut, routed directly through T15. -/
theorem B2_reserveCover1_matchingTriangle_ofHypergraph
    {BA : BoolAction} (LD : LocalData BA)
    (d : HypergraphReductionData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  d.cutsToG

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

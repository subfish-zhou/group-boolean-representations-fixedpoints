/-
# RelationConstruction.A90_VennNonrecoverablePair — paper-record for Venn nonrecoverability

Iter 33 (Noi 2026-07-01 A90 statement direction, 八千代 exact skeleton):
paper-record for the local Venn-nonrecoverable pair contract, with output data
fields aligned to A73 `PairShadowK3V4Record`. Consumer producer
`pairShadowK3V4_of_vennNonrecoverable` is pure record projection.

## Design (Noi §1 exact schema)

`VennNonrecoverablePair LD β₁ β₂` bundles:

1. **Admissibility** (2 fields): `admissible₁`, `admissible₂`.
2. **Fusion failure** (2 fields): `noNaiveFusion`, `noMarkerRescue` — negations
   of A58's implemented Venn-fusion success mechanisms.
3. **Support / hypergraph exclusions** (4 caller Props): `noSelectorAtom`,
   `noPassiveCommonCoupling`, `noProductSplit`, `noDiagonalSplit` — paper-level
   Props until a first-class Venn quotient API exists.
4. **Local indecomposable quotient hypotheses** (2 caller Props):
   `connectedSupportTwoCore`, `degreeTwoVennGraphClassified`.
5. **Certified paper output data** (aligned to `PairShadowK3V4Record`):
   `V / fintypeV / decEqV / Λ / decRel / obstruction / k3Iso / block`.

## Why output fields inside the record (Noi §2)

The paper theorem is NOT yet Lean-proved. If A90 declared
`theorem VennNonrecoverablePair → PairShadowK3V4Record`
with no output fields, Lean would need `axiom` or `sorry`. The honest no-sorry
skeleton is a paper-record: `hypotheses + certified paper output data`, matching
A88/A89 design discipline. When the body proof is ready, split into a pure
hypothesis structure + separate theorem (see Noi §2 comment).

## Consumer

`pairShadowK3V4_of_vennNonrecoverable h : PairShadowK3V4Record LD` — pure record
projection. This enables A89 upgrade path: replace caller `pairShadowK3V4` field
in `RawB2LocalSetup` with `β₁ β₂` + `VennNonrecoverablePair` (deferred; A89
remains stable in current form until raw-setup wiring is authored).

## Honest ledger

- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Six `Prop` fields are caller-supplied paper witnesses (`Prop` type; no proof
  content generated here). This is EXACTLY the paper-record pattern from A88 —
  the hypothesis fields describe what the paper theorem needs, not what Lean
  has proved.
- Eight output-data fields are equally caller-supplied, matching A73
  `PairShadowK3V4Record`. `pairShadowK3V4_of_vennNonrecoverable` is 8-field
  record projection.
- A73 `PairShadowK3V4Record`, A41 `PairShadowObstructionData`, A47
  `V4MatchingBlockData`, A58 `NaiveRecoverableColors` / `HasTwoPrivateMarkers`
  all pre-existing. A90 introduces NO new external primitive.
- Cert count unchanged at 18.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A58_VennFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A73_FinalPaperRecordConstruction

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open VennFusion FinalPaperRecord

/-! ### A90.1 : the Venn-nonrecoverable pair paper record. -/

/-- **A90.1 — `VennNonrecoverablePair`** (Noi 2026-07-01 A90 §1 exact schema):
paper-record for the local Venn-nonrecoverable pair contract. Bundles
admissibility + fusion failure + 6 paper Props + 8 output data fields aligned to
`PairShadowK3V4Record`. -/
structure VennNonrecoverablePair {BA : BoolAction} (LD : LocalData BA)
    (β₁ β₂ : HomLabel BA) : Type _ where
  /-- **[field]**: `β₁` is admissible in `LD`. -/
  admissible₁ : Admissible LD β₁
  /-- **[field]**: `β₂` is admissible in `LD`. -/
  admissible₂ : Admissible LD β₂
  /-- **[field]**: no naive Venn Boolean fusion recovers both colors of the pair. -/
  noNaiveFusion : ¬ Nonempty (NaiveRecoverableColors LD β₁ β₂)
  /-- **[field]**: no two-private-marker rescue recovers both colors. -/
  noMarkerRescue : ¬ Nonempty (HasTwoPrivateMarkers LD β₁ β₂)
  /-- **[paper Prop]**: no singleton Venn atom remains (degree-1 exclusion).
  Every singleton atom of the 4-color Boolean algebra is either empty or already
  routed to a selector/tier-1 branch. -/
  noSelectorAtom : Prop
  /-- **[paper Prop]**: no unabsorbed passive common atom coupling remains
  (degree-4 exclusion). Every degree-4 Venn component is either passive-kernel
  absorbed or triggers product/diagonal coupling. -/
  noPassiveCommonCoupling : Prop
  /-- **[paper Prop]**: no product split remains. Disconnected support-2 Venn
  graphs are routed by TensorAssembly/ProductMiddleReserve. -/
  noProductSplit : Prop
  /-- **[paper Prop]**: no diagonal/subdirect coupling split remains. -/
  noDiagonalSplit : Prop
  /-- **[paper Prop]**: after all above exclusions, the remaining Venn core has
  only support-2 atoms and its hidden incidence graph is connected homogeneous
  (aligns with A39 `ConnectedHomogeneousShadow`). -/
  connectedSupportTwoCore : Prop
  /-- **[paper Prop]**: the finite degree-2 Venn graph case table is discharged:
  the only connected homogeneous support-2 local core not routed by
  product/diagonal/selector is the K3 matching-triangle obstruction with the
  output fields below. -/
  degreeTwoVennGraphClassified : Prop
  /-- **[output data]**: hidden graph vertex type. -/
  V : Type
  /-- **[output data]**: `V` is finite. -/
  fintypeV : Fintype V
  /-- **[output data]**: `V` has decidable equality. -/
  decEqV : DecidableEq V
  /-- **[output data]**: hidden support graph. -/
  Λ : SimpleGraph V
  /-- **[output data]**: adjacency is decidable. -/
  decRel : DecidableRel Λ.Adj
  /-- **[output data]**: PS1-PS5 pair-shadow obstruction record. -/
  obstruction : PairShadowObstructionData LD V Λ
  /-- **[output data]**: K3 iso (paper Whitney+A39 classification output). -/
  k3Iso : Λ ≃g triangleGraph
  /-- **[output data]**: V4 matching block data (paper §6 output). -/
  block : V4MatchingBlockData LD

/-! ### A90.2 : consumer producer — pure record projection. -/

/-- **A90.2 — `pairShadowK3V4_of_vennNonrecoverable`** (Noi 2026-07-01 A90 §1
consumer): pure 8-field record projection from `VennNonrecoverablePair` output
data into `PairShadowK3V4Record`. Enables downstream A89 upgrade path where
`RawB2LocalSetup.pairShadowK3V4` caller field is replaced by
`β₁ β₂ + vennNonrec` witness. -/
def pairShadowK3V4_of_vennNonrecoverable
    {BA : BoolAction} {LD : LocalData BA}
    {β₁ β₂ : HomLabel BA}
    (h : VennNonrecoverablePair LD β₁ β₂) :
    PairShadowK3V4Record LD where
  V := h.V
  fintypeV := h.fintypeV
  decEqV := h.decEqV
  Λ := h.Λ
  decRel := h.decRel
  obstruction := h.obstruction
  k3Iso := h.k3Iso
  block := h.block

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

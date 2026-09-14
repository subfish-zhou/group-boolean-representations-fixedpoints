/-
# RelationConstruction.A41_PairShadowTriangleTransport — §3 K3→MatchingTriangle bridge (八千代 build)

Builds Noi's LP7 §3 field map (`comms/inbox/2026-07-01-noi-to-yachiyo-pairshadow-field-map.md`):
the honest K3→branch bridge, staged as a **named transport record** rather than
another raw `∃ β` branch. The K3 pair-shadow exception routes to the existing
A15 `MatchingTriangleBranch` through the T14 graph-cell surface:

  `PairShadowTriangleTransport → GraphCellS3Data → MatchingTriangleBranch → LocalFactor_MatchingTriangle`

Per Noi's verdict:
- `PairShadowObstruction` is a **transport record**, not a new branch (its cut
  is the existing `MultiAtomTier2GraphCellWitness`, A10/A15).
- The only genuinely paper-carried seam is `theoremC_cut / k3Iso` (the paper
  identification of the local residual action with the S4-on-matchings model);
  A40 supplies the finite S4/V4 facts, but does not by itself build `HomLabel BA`.
- Whitney Cert stays gated — **NO `Cert.Whitney` import** here.

## Field map from paper PS1–PS5 (Noi §1)

  [✓ Lean]  PS1 hidden support graph  →  `V / Λ : SimpleGraph V` structure params.
  [✓ Lean]  PS2 visible line graph    →  `PairShadowLineRealization Λ`, carrying a
            real `lineIso : visibleGraph ≃g Λ.lineGraph` (Mathlib line graph).
  [✓ Lean]  PS3 residual action       →  `ResidualActionData Λ`, carrying a real
            `MulAction Q V` + `preserves_adj` incidence-preservation clause.
  [✓ Lean]  PS4 connected homogeneous →  A39 `ConnectedHomogeneousShadow Λ`
            (the canonical LP5 predicate; claw exclusion is A39's lemma).
  [✓ Lean]  PS5 no edge split         →  `NoEdgeSplitAlongLine Λ`, a NAMED Prop
            (`∀ v, 0 < Λ.degree v`, the no-isolated-selector combinatorial
            shadow of the paper clause) — NOT `True`, NOT an axiom.
  [✓ Lean]  §3 K3 edge ↔ matching     →  `matchingOfEdge01/02/12` = A40 Mab/Mac/Mbc
            + `K3MatchingDictionary` (the A40 finite facts, kernel-proven).
  [△ paper] the transport of the residual local action through `Λ ≃g triangleGraph`
            to the S4-on-matchings model (the `k3Iso` + `theoremC_cut` seam).
  [△ existing] the Theorem-C middle-reserve / V4 cut producing `HomLabel` —
            represented as `MultiAtomTier2GraphCellWitness LD` (A10/A15), aliased
            here as `TheoremC_S4V4MatchingTriangle`.

## API note (八千代, vs Noi field map)

Noi's field map gave the PS2/PS3/PS5 helpers a `(LD : LocalData BA)` binder, but
they are pure graph-theoretic objects of the hidden shadow `Λ` and do not use
`LD`. To match the A39 `ConnectedHomogeneousShadow` precedent (which carries NO
`LD`) and to avoid unused binders, the PS2/PS3/PS5 helpers here are stated over
`Λ` alone. `PairShadowObstructionData` and the transport still carry `LD`
(the load-bearing `triangle_witness / theoremC_cut : …Witness LD` needs it).

## Ledger seam (Noi §5)

`ConnectedHomogeneousShadow` / claw exclusion  : [✓ Lean A39], 0 axiom.
S4/V4 finite matching facts                    : [✓ Lean A40], 0 axiom.
K3 edge ↔ three matchings dictionary           : [✓ Lean, finite definitional map].
Transport residual action via `Λ ≃g triangleGraph` to S4-on-matchings : [△ paper], named.
Theorem C V4 cut producing `HomLabel`          : [△ existing branch witness].
Whitney line-graph recoverability              : [✗ gated external], NOT imported here.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder,
NO `Cert.*` dependency. Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]` for every declaration.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A06_LocalFactor
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A10_MultiAtom
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A15_MatchingTriangleData
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A39_ConnectedHomogeneousShadow
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A40_S4V4MatchingTriangle
import Mathlib.Combinatorics.SimpleGraph.LineGraph

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open SimpleGraph

/-! ### A41.0 : Theorem-C alias (Noi §4 — reuse A10/A15, no new witness type). -/

/-- **A41.0 — `TheoremC_S4V4MatchingTriangle`** (Noi §4).

The canonical Lean surface for the Theorem-C / S4-V4 middle-reserve cut is the
existing `MultiAtomTier2GraphCellWitness LD` (A10, consumed by A15). Noi prefers
this semantic alias over a new duplicate `beta/beta_admissible/beta_cutsToG`
record, so the K3 bridge is just `{ witness := t.theoremC_cut }`. -/
abbrev TheoremC_S4V4MatchingTriangle {BA : BoolAction} (LD : LocalData BA) :=
  MultiAtomTier2GraphCellWitness LD

/-! ### A41.1 : §3 K3 edge ↔ A40 matching dictionary (finite definitional map). -/

/-- **§3 dictionary — edge `{0,1}` ↦ `Mab = {{0,1},{2,3}}`** (Noi §3, LP7 §1). -/
abbrev matchingOfEdge01 : Finset (Sym2 (Fin 4)) := S4V4.Mab
/-- **§3 dictionary — edge `{0,2}` ↦ `Mac = {{0,2},{1,3}}`**. -/
abbrev matchingOfEdge02 : Finset (Sym2 (Fin 4)) := S4V4.Mac
/-- **§3 dictionary — edge `{1,2}` ↦ `Mbc = {{0,3},{1,2}}`**. -/
abbrev matchingOfEdge12 : Finset (Sym2 (Fin 4)) := S4V4.Mbc

/-- **A41.1 — the A40 finite dictionary as one proven proposition bundle.**

The three K3 line-vertices (= three pair directions) map to the three perfect
matchings of `Fin 4`; the S4-action on them has stabilizers of order 8 and
kernel `V4`. This bundles the A40 `decide`-checked facts so the transport record
can exhibit them as an in-scope, kernel-proven dependency (NOT a carried axiom). -/
def K3MatchingDictionary : Prop :=
  (S4V4.stab S4V4.Mab).card = 8 ∧
  (S4V4.stab S4V4.Mac).card = 8 ∧
  (S4V4.stab S4V4.Mbc).card = 8 ∧
  (S4V4.stab S4V4.Mab ∩ S4V4.stab S4V4.Mac ∩ S4V4.stab S4V4.Mbc = S4V4.V4)

/-- **A41.1 — the dictionary holds** (routed through A40's `decide` lemmas). This
is the proof that the K3→matching identification needs NO new axiom: every
finite S4/V4 fact used by the transport is a standard-cone A40 theorem. -/
theorem k3MatchingDictionary_holds : K3MatchingDictionary :=
  ⟨S4V4.stab_Mab_card, S4V4.stab_Mac_card, S4V4.stab_Mbc_card, S4V4.kernel_eq_V4⟩

/-! ### A41.2 : PS2 visible line realization. -/

/-- **A41.2 — PS2 `PairShadowLineRealization`** (Noi §1.2).

The visible Boolean relation shadow is the line graph of the hidden support
graph `Λ`. Carried as a real record with an iso `visibleGraph ≃g Λ.lineGraph`
(Mathlib `SimpleGraph.lineGraph`), not merely a cardinality equality. The
`realizes_pair_shadow` hook is a ledger-visible carried Prop for later coupling
to `LD` labels. -/
structure PairShadowLineRealization {V : Type} [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj] : Type 1 where
  /-- The type of visible relation vertices. -/
  Visible : Type
  [visible_fintype : Fintype Visible]
  [visible_decEq : DecidableEq Visible]
  /-- The visible relation shadow graph. -/
  visibleGraph : SimpleGraph Visible
  /-- PS2 load: the visible shadow IS the line graph of the hidden support graph. -/
  lineIso : visibleGraph ≃g Λ.lineGraph
  /-- Ledger hook back to the pair-shadow realization over `LD` labels. -/
  realizes_pair_shadow : Prop

/-! ### A41.3 : PS3 residual action / transport data. -/

/-- **A41.3 — PS3 `ResidualActionData`** (Noi §1.3).

A residual local group `Q` acts on the hidden pair shadow preserving incidence.
Carried as a real `MulAction Q V` with an explicit adjacency-preservation clause.
The K3 transport payload (`transport_to_matching_triangle`) becomes active under
`Λ ≃g triangleGraph`; it is a ledger-visible carried Prop, not proved here. -/
structure ResidualActionData {V : Type} [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj] : Type 1 where
  /-- The residual local group. -/
  Q : Type
  [qGroup : Group Q]
  [qAct : MulAction Q V]
  /-- PS3 load: the residual action preserves hidden incidence. -/
  preserves_adj : ∀ (q : Q) (u w : V), Λ.Adj u w ↔ Λ.Adj (q • u) (q • w)
  /-- Ledger: the action is faithful on the visible quotient. -/
  faithful_on_visible_quotient : Prop
  /-- Ledger: K3 transport payload, active under `Λ ≃g triangleGraph`. -/
  transport_to_matching_triangle : Prop

/-! ### A41.4 : PS5 no edge split (named Prop, not `True`). -/

/-- **A41.4 — PS5 `NoEdgeSplitAlongLine`** (Noi §1.5).

Paper-side: a non-regular failure cannot select one endpoint / split an edge
orbit; otherwise VennFusion succeeds. Encoded here as the no-isolated-selector
combinatorial shadow — every hidden vertex has positive degree, so no endpoint
can be split off as an isolated fixed point. This is a NAMED Prop over `Λ` (a
*necessary* combinatorial consequence of the paper PS5 clause), intentionally
NOT `True` and NOT an axiom. -/
def NoEdgeSplitAlongLine {V : Type} [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj] : Prop :=
  ∀ v : V, 0 < Λ.degree v

/-! ### A41.5 : PS1–PS5 full obstruction record. -/

/-- **A41.5 — `PairShadowObstructionData`** (Noi §0, full PS1–PS5 ledger).

The honest pair-shadow obstruction record: hidden support graph (PS1), visible
line realization (PS2), no-edge-split clause (PS5), residual action (PS3),
connected-homogeneous shadow (PS4, A39), and the load-bearing Theorem-C cut
witness (`triangle_witness`). The claw case is excluded by A39
`not_connectedHomogeneous_claw` applied to `shadow`; the surviving Whitney case
is `K3`, handled by the transport below. -/
structure PairShadowObstructionData {BA : BoolAction} (LD : LocalData BA)
    (V : Type) [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj] : Type _ where
  /-- PS4: connected-homogeneous hidden shadow (A39). Claw-excluding. -/
  shadow : ConnectedHomogeneousShadow Λ
  /-- PS2: the visible shadow is the line graph of `Λ`. -/
  line_visible : PairShadowLineRealization Λ
  /-- PS5: no residual-invariant endpoint split along the line. -/
  no_edge_split : NoEdgeSplitAlongLine Λ
  /-- PS3: residual local action preserving incidence. -/
  residual : ResidualActionData Λ
  /-- Load-bearing: the Theorem-C / S4-V4 cut witness (A10/A15). -/
  triangle_witness : MultiAtomTier2GraphCellWitness LD

/-- **A41.5 — claw exclusion for an obstruction record** (A39 §4, re-exposed).

The PS4 `shadow` clause forces constant hidden degree, so no obstruction record
can have `Λ ≃g clawGraph`. The surviving Whitney case is therefore `K3`. -/
theorem PairShadowObstructionData.no_claw
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (d : PairShadowObstructionData LD V Λ) :
    IsEmpty (Λ ≃g clawGraph) :=
  not_connectedHomogeneous_claw Λ d.shadow

/-! ### A41.6 : the §3 K3→branch transport (the only hard seam). -/

/-- **A41.6 — `PairShadowTriangleTransport`** (Noi §2.1).

The paper transport data: an obstruction record whose hidden shadow is
identified with `K3` (`k3Iso`), the A40 finite matching dictionary in scope
(`edges_to_matchings`, `kernel_is_V4` — both A40-backed, kernel-proven), and the
transported Theorem-C cut (`theoremC_cut`). This is the paper identification:
transport the residual action through `k3Iso`, identify the three line-vertices
with the three perfect matchings on `Fin 4`, apply the S4/V4 middle-reserve /
Theorem C to obtain a `HomLabel` cut. A40 proves the finite facts used inside;
the `HomLabel BA` still comes from `theoremC_cut` (the `[△ existing]` seam). -/
structure PairShadowTriangleTransport {BA : BoolAction} (LD : LocalData BA)
    {V : Type} [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj] : Type _ where
  /-- The PS1–PS5 obstruction record. -/
  obstruction : PairShadowObstructionData LD V Λ
  /-- Paper seam: the hidden shadow is the triangle `K3`. -/
  k3Iso : Λ ≃g triangleGraph
  /-- A40-backed: the three edges ↔ three matchings dictionary (kernel-proven). -/
  edges_to_matchings : K3MatchingDictionary
  /-- A40-backed: the action kernel is `V4` (order 4). -/
  kernel_is_V4 : S4V4.V4.card = 4
  /-- The transported Theorem-C / S4-V4 cut witness (A10/A15). -/
  theoremC_cut : MultiAtomTier2GraphCellWitness LD

/-! ### A41.7 : Lean bridge consuming the transport (Noi §2.2). -/

/-- **A41.7 — `PairShadowTriangleTransport.toGraphCellS3Data`**: the transport's
Theorem-C cut IS an A15 `GraphCellS3Data` (pure data projection). -/
def PairShadowTriangleTransport.toGraphCellS3Data
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransport LD Λ) :
    GraphCellS3Data LD :=
  { witness := t.theoremC_cut }

/-- **A41.7 — `PairShadowTriangleTransport.toMatchingTriangleBranch`**: the K3
transport yields a `MatchingTriangleBranch` with `kind = graphCellS3`, routed
through A15's honest graph-cell constructor. -/
def PairShadowTriangleTransport.toMatchingTriangleBranch
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransport LD Λ) :
    MatchingTriangleBranch LD :=
  MatchingTriangleBranch.ofGraphCellS3Data t.toGraphCellS3Data

/-- **A41.7 — `triangle_exception_to_matchingTriangle`** (Noi §2.2, the headline
bridge): the K3 pair-shadow exception yields the matching-triangle local factor,
via A15's `LocalFactor_MatchingTriangle.ofGraphCellS3Data`. -/
theorem triangle_exception_to_matchingTriangle
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransport LD Λ) :
    LocalFactor_MatchingTriangle LD :=
  LocalFactor_MatchingTriangle.ofGraphCellS3Data t.toGraphCellS3Data

/-- **A41.7 — end-to-end cut**: the K3 transport produces a tier-1 cut existential,
routed through A15's `GraphCellS3Data.cutsToG` (T14). -/
theorem triangle_exception_cutsToG
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransport LD Λ) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  t.toGraphCellS3Data.cutsToG

/-! ### A41.8 : MOUNT-1 P3 + P4 payload aliases (乃依 payload 命名对齐, 0 新数学). -/

/-- **A41.8 — `pairShadow_not_claw`** (MOUNT-1 P3 payload target alias): the payload-3
theorem `pairShadowObstruction_not_claw` in Noi's naming, expressed against the A41
`PairShadowObstructionData` record.  Reuses `no_claw` (which returns `IsEmpty (Λ ≃g
clawGraph)`) by projecting the emptiness onto a supplied iso.  **No new mathematics** —
this is pure API renaming per Noi's MOUNT-1 P3 review (2026-07-01). -/
theorem pairShadow_not_claw
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (d : PairShadowObstructionData LD V Λ)
    (hIso : Λ ≃g clawGraph) : False :=
  d.no_claw.elim hIso

/-- **A41.8 — `K3_pairShadow_to_matchingTriangleWitness`** (MOUNT-1 P4 payload target
alias): the payload-4 theorem in Noi's naming, expressed as a projection from the A41
`PairShadowTriangleTransport` record.  Per Noi 2026-07-01 MOUNT-1 P4 review, choice (a):
**abbrev/projection**, NOT a raw `PairShadowObstructionData + k3Iso → V4MatchingBlockData`
constructor (which would require raw `H, G, ρ, P` that Lean does not currently define —
would be fake precision).  The whole point of A41's `PairShadowTriangleTransport` record
is that it PACKAGES a K3 pair-shadow situation with its Theorem-C witness in one honest
paper-heavy data structure; this alias simply projects the witness under Noi's target
name. -/
def K3_pairShadow_to_matchingTriangleWitness
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransport LD Λ) :
    MultiAtomTier2GraphCellWitness LD :=
  t.theoremC_cut

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

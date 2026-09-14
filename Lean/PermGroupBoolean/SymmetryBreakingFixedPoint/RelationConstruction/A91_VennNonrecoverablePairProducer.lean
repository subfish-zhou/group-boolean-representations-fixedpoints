/-
# RelationConstruction.A91_VennNonrecoverablePairProducer — Layer-2 residual constructor and honest
  producer for `VennNonrecoverablePair`

Iter 34 (乃依 2026-07-02 A90 producer answers, 八千代 exact skeleton):

Layer 2 (K3/S4-V4 residual block) constructor + flattened hypotheses record +
minimal honest producer for A90.

## Design (乃依 §FixedPointNormalization + §"Layer-1 producer shape I recommend")

- **Layer 2 = `ResidualS4V4BlockData`** (§FixedPointNormalizationa): carries the passive-kernel / lift
  equalities that let us project into A47 `V4MatchingBlockData` and into A41 K3
  transport via A48 `PairShadowTriangleTransport.ofV4Block`. Fields include the
  K3 dictionary facts (`edges_to_matchings`, `kernel_is_V4`) and passive
  kernel `K_P` — held explicitly to prevent silent hiding of the passive lift.
- **Layer 1** (Venn quotient) fields are **flattened** into the hypotheses record
  (`V/fintypeV/decEqV/Λ/decRel/obstruction/k3Iso`) rather than nested in a
  sub-record — this matches A72/A73/A90 pattern and lets the structure elaborator
  register `fintypeV/decEqV/decRel` as instances when they are used in the
  subsequent `obstruction` / `residual` field types.
- **A91 producer = `vennNonrecoverablePair_from_hypotheses`**: pure record
  projection from the flattened hypotheses record into an A90 record. No new
  mathematical content — this is the input-side split A90 §"Design" comment defers to.

## Provenance note

In the intended production chain, the Layer-1 fields `V/Λ/obstruction/k3Iso` are
produced by the **W(hitney)** route (乃依 Q1 = W): pair-shadow visible relation =
line graph of `Λ`; nonrecoverability ⇒ Whitney exceptional; A39 degree-constant /
no-claw excludes `K1,3`; so `Λ ≃g K3`.

For the minimal honest producer here, Layer 1 is caller-supplied. Supplying the
Whitney `Cert.WhitneyLineGraphHypothesis` boundary is deferred to A91b polish
per 乃依's recommendation to first land the minimal producer.

## Honest ledger

- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Cert count UNCHANGED — Whitney is documented in Q1 discussion but intentionally
  NOT imported (choice per 乃依 A90 producer note, deferred to A91b).
- All 6 A90 paper `Prop` fields still caller-supplied here; A91 wires them into a
  single hypothesis record so downstream A89 upgrade path can pass one bundle rather
  than 14 individual fields.
- `V4MatchingBlockData` has **7 fields** (`beta`, `beta_admissible`, `Hblock`,
  `Lblock`, `Hblock_eq`, `labelStab_eq`, `theoremC_inter`) per 乃依 correction; the
  producer fills all 7 by projection from `ResidualS4V4BlockData`.
- `PairShadowTriangleTransport` optional constructor `triangleTransport_of_k3Residual`
  is exposed but NOT consumed by the minimal `VennNonrecoverablePair` producer; it is
  the bridge for downstream A41/A48 branch assembly.

## Q3 answer echoed in code

All 6 A90 paper Props are load-bearing (乃依 §Q3 table). None are dead fields; the
minimal honest producer accepts all 6 as caller `Prop`s exactly as A90 declares them.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A47_V4MatchingBlockWitness
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A48_TriangleTransportV4Wiring
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A90_VennNonrecoverablePair

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open FinalPaperRecord VennFusion

/-! ### A91.1 : Layer-2 residual S4-V4 block data. -/

/-- **A91.1 — `ResidualS4V4BlockData`** (乃依 A90 producer note §FixedPointNormalizationa).

The caller-supplied residual data for the K3/S4-V4 output block. Bundles:

* An output Hom-label `beta_out` (paper `β_out`, concrete `β13` in A49) and its
  admissibility.
* The middle-reserve subgroup `Hblock = D12 × K_P` and the label-stabilizer subgroup
  `Lblock = D13 × K_P`.
* The three A47 subgroup equalities (`Hblock_eq`, `labelStab_eq`, `theoremC_inter`).
* K3→matching dictionary facts (`edges_to_matchings`, `kernel_is_V4`) needed
  when the same residual data feeds A48 `PairShadowTriangleTransport.ofV4Block`.
* Passive kernel `K_P`: held explicitly per 乃依's design principle
  (§FixedPointNormalizationa note 1) — prevents the proof from hiding the passive lift, even though the
  current folded A47 API does not directly consume `K_P`.

This is Layer 2 of the A91 producer: pure residual-block data. Consumers project into
`V4MatchingBlockData` via `v4MatchingBlockData_of_k3` (below). -/
structure ResidualS4V4BlockData
    {BA : BoolAction} (LD : LocalData BA)
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (_obs : PairShadowObstructionData LD V Λ)
    (_k3Iso : Λ ≃g triangleGraph) : Type _ where
  /-- **[field]**: passive kernel outside the active four-point block (paper `K_P`).
  Held explicitly to expose the passive factor; not consumed by A47 V4MatchingBlockData
  in the folded API, but kept in the data record per 乃依 §FixedPointNormalizationa note 1. -/
  K_P : Subgroup BA.K0
  /-- **[field]**: output Hom-label. Paper name `β_out`, concrete A49 name `β13`
  (the mismatched singleton-phase label `{1}×P ↦ {3}×P`, direction 13 ≠ 12). -/
  beta_out : HomLabel BA
  /-- **[field]**: project-real admissibility surface (`Admissible LD beta_out`). -/
  beta_out_admissible : Admissible LD beta_out
  /-- **[field]**: first matching-direction stabilizer, paper `D12 × K_P`
  (identifies `LD.H = Stab(M12 × P)`). -/
  Hblock : Subgroup BA.K0
  /-- **[field]**: second matching-direction stabilizer / output label stabilizer,
  paper `D13 × K_P` (identifies `LabelStab β_out = Stab(Γ13 × P)`). -/
  Lblock : Subgroup BA.K0
  /-- **[△ paper primitive, reserve choice]**: local `H` IS the first matching
  stabilizer. -/
  Hblock_eq : LD.H = Hblock
  /-- **[△ paper primitive, active-block calc]**: `LabelStab β_out = D13 × K_P`. -/
  labelStab_eq : LabelStab beta_out = Lblock
  /-- **[△ paper primitive, Theorem C lift]**: `(D12 × K_P) ⊓ (D13 × K_P) = V4 × K_P
  = LD.G`. Discharged concretely at `rfl` in A49; carried abstractly here per the
  folded A47 API. -/
  theoremC_inter : Hblock ⊓ Lblock = LD.G
  /-- **[optional dictionary]**: A41/A40 K3→matching finite dictionary. Not consumed
  by `V4MatchingBlockData` itself, but is the K3→matching dictionary obligation of the
  surrounding A48 transport producer. Discharged by `k3MatchingDictionary_holds`. -/
  edges_to_matchings : K3MatchingDictionary
  /-- **[optional dictionary]**: A40 kernel-cardinality fact `V4.card = 4`. Normally
  `S4V4.V4_card` (a `by decide` in A40). -/
  kernel_is_V4 : S4V4.V4.card = 4

/-! ### A91.2 : V4MatchingBlockData constructor from residual data. -/

/-- **A91.2 — `v4MatchingBlockData_of_k3`** (乃依 A90 producer note §FixedPointNormalizationb):
constructor projecting `ResidualS4V4BlockData` into A47 `V4MatchingBlockData`. All
7 fields of `V4MatchingBlockData` (`beta`, `beta_admissible`, `Hblock`, `Lblock`,
`Hblock_eq`, `labelStab_eq`, `theoremC_inter`) are direct projections from the
residual record. -/
noncomputable def v4MatchingBlockData_of_k3
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    {obs : PairShadowObstructionData LD V Λ}
    {k3Iso : Λ ≃g triangleGraph}
    (residual : ResidualS4V4BlockData LD obs k3Iso) :
    V4MatchingBlockData LD where
  beta := residual.beta_out
  beta_admissible := residual.beta_out_admissible
  Hblock := residual.Hblock
  Lblock := residual.Lblock
  Hblock_eq := residual.Hblock_eq
  labelStab_eq := residual.labelStab_eq
  theoremC_inter := residual.theoremC_inter

/-! ### A91.3 : Optional A48 transport constructor from residual data. -/

/-- **A91.3 — `triangleTransport_of_k3Residual`** (乃依 A90 producer note §FixedPointNormalizationb,
optional): assembles a full A41 `PairShadowTriangleTransport` from residual data
via A48 `PairShadowTriangleTransport.ofV4Block`. Its `theoremC_cut` field is
definitionally the A47 derived witness (via `ofV4Block_theoremC_cut_eq`), so the
cut traces back to the named V4-block subgroup identities.

Exposed but NOT consumed by the minimal A91 producer below — this is the bridge
for downstream A41/A48 branch assembly when a caller wants transport-side data
alongside the A90 record. -/
noncomputable def triangleTransport_of_k3Residual
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    {obs : PairShadowObstructionData LD V Λ}
    {k3Iso : Λ ≃g triangleGraph}
    (residual : ResidualS4V4BlockData LD obs k3Iso) :
    PairShadowTriangleTransport LD Λ :=
  PairShadowTriangleTransport.ofV4Block
    obs k3Iso residual.edges_to_matchings residual.kernel_is_V4
    (v4MatchingBlockData_of_k3 residual)

/-! ### A91.4 : Bundled hypotheses for the honest A90 producer. -/

/-- **A91.4 — `VennNonrecoverablePairHypotheses`** (乃依 A90 producer note
§"Minimal honest producer (fastest)"): bundle of all inputs needed to construct an
A90 `VennNonrecoverablePair` record.

Fields split as:

* **Admissibility + fusion failure** (4 fields, real content): `admissible₁`,
  `admissible₂`, `noNaiveFusion`, `noMarkerRescue`.
* **A90 six paper Props** (all 6 load-bearing per 乃依 §Q3 table): `noSelectorAtom`,
  `noPassiveCommonCoupling`, `noProductSplit`, `noDiagonalSplit`,
  `connectedSupportTwoCore`, `degreeTwoVennGraphClassified`.
* **Layer 1 flattened data** (7 fields, matches A73 `PairShadowK3V4Record`):
  `V/fintypeV/decEqV/Λ/decRel/obstruction/k3Iso`. Flattened rather than nested so
  the structure elaborator can register `fintypeV/decEqV/decRel` as instances for
  the subsequent `obstruction` and `residual` fields (A72/A73/A90 pattern).
* **Layer 2 residual data**: `residual : ResidualS4V4BlockData LD obstruction k3Iso`
  (FixedPointNormalizationa schema).

The A91 producer `vennNonrecoverablePair_from_hypotheses` builds an A90 record from
this bundle by pure projection + `v4MatchingBlockData_of_k3` (for the `block` output). -/
structure VennNonrecoverablePairHypotheses
    {BA : BoolAction} (LD : LocalData BA)
    (β₁ β₂ : HomLabel BA) : Type _ where
  /-- **[input]**: `β₁` admissibility. -/
  admissible₁ : Admissible LD β₁
  /-- **[input]**: `β₂` admissibility. -/
  admissible₂ : Admissible LD β₂
  /-- **[input]**: no naive Venn Boolean fusion recovers both colors. -/
  noNaiveFusion : ¬ Nonempty (NaiveRecoverableColors LD β₁ β₂)
  /-- **[input]**: no two-private-marker rescue recovers both colors. -/
  noMarkerRescue : ¬ Nonempty (HasTwoPrivateMarkers LD β₁ β₂)
  /-- **[paper Prop, LOAD-BEARING per 乃依 §Q3]**: no singleton Venn atom / no
  selector endpoint remains. -/
  noSelectorAtom : Prop
  /-- **[paper Prop, LOAD-BEARING per 乃依 §Q3]**: no unabsorbed passive common
  atom coupling / no K4 or diamond degree-3 residue. -/
  noPassiveCommonCoupling : Prop
  /-- **[paper Prop, LOAD-BEARING per 乃依 §Q3]**: no connectedness-failure /
  no `2K2`-disconnected product split. -/
  noProductSplit : Prop
  /-- **[paper Prop, LOAD-BEARING per 乃依 §Q3]**: no `P4`/line-endpoint diagonal
  or subdirect coupling split. -/
  noDiagonalSplit : Prop
  /-- **[paper Prop, LOAD-BEARING per 乃依 §Q3]**: minimal quotient is connected
  homogeneous, all surviving atoms are support-size 2. -/
  connectedSupportTwoCore : Prop
  /-- **[paper Prop, LOAD-BEARING per 乃依 §Q3]**: finite support-2 4-color Venn
  graph is classified; the surviving degree-2 case (documented by Iter 34 `#eval`
  table `[30, 45, 51]`) matches K3 on the output side. -/
  degreeTwoVennGraphClassified : Prop
  /-- **[Layer 1]**: hidden graph vertex type. -/
  V : Type
  /-- **[Layer 1]**: `V` is finite. -/
  fintypeV : Fintype V
  /-- **[Layer 1]**: `V` has decidable equality. -/
  decEqV : DecidableEq V
  /-- **[Layer 1]**: hidden support graph. -/
  Λ : SimpleGraph V
  /-- **[Layer 1]**: adjacency is decidable. -/
  decRel : DecidableRel Λ.Adj
  /-- **[Layer 1]**: PS1-PS5 pair-shadow obstruction record. -/
  obstruction : PairShadowObstructionData LD V Λ
  /-- **[Layer 1]**: K3 iso (paper Whitney + A39 classification output). -/
  k3Iso : Λ ≃g triangleGraph
  /-- **[Layer 2]**: caller-supplied K3/S4-V4 residual block data. Depends on
  `obstruction` and `k3Iso`. -/
  residual : ResidualS4V4BlockData LD obstruction k3Iso

/-! ### A91.5 : the honest producer. -/

/-- **A91.5 — `vennNonrecoverablePair_from_hypotheses`** (乃依 A90 producer note
§"Minimal honest producer"): the honest no-sorry producer for A90's
`VennNonrecoverablePair` record.

Pure record assembly:

* Admissibility + fusion failure + 6 paper Props: direct projection from `hyp`.
* `V/fintypeV/decEqV/Λ/decRel/obstruction/k3Iso`: direct projection from `hyp`.
* `block`: constructed via `v4MatchingBlockData_of_k3` from `hyp.residual`.

The actual paper classification content lives in `hyp` Layer-1 fields (Whitney / A39
quotient construction) and `hyp.residual` (K3/S4-V4 residual identifications). This
producer isolates them at the input boundary, matching A88/A89 honest-producer design
pattern.

Cert count UNCHANGED at 18. Cone: `[propext, Classical.choice, Quot.sound]`. -/
noncomputable def vennNonrecoverablePair_from_hypotheses
    {BA : BoolAction} {LD : LocalData BA}
    {β₁ β₂ : HomLabel BA}
    (hyp : VennNonrecoverablePairHypotheses LD β₁ β₂) :
    VennNonrecoverablePair LD β₁ β₂ :=
  letI : Fintype hyp.V := hyp.fintypeV
  letI : DecidableEq hyp.V := hyp.decEqV
  letI : DecidableRel hyp.Λ.Adj := hyp.decRel
  { admissible₁ := hyp.admissible₁
    admissible₂ := hyp.admissible₂
    noNaiveFusion := hyp.noNaiveFusion
    noMarkerRescue := hyp.noMarkerRescue
    noSelectorAtom := hyp.noSelectorAtom
    noPassiveCommonCoupling := hyp.noPassiveCommonCoupling
    noProductSplit := hyp.noProductSplit
    noDiagonalSplit := hyp.noDiagonalSplit
    connectedSupportTwoCore := hyp.connectedSupportTwoCore
    degreeTwoVennGraphClassified := hyp.degreeTwoVennGraphClassified
    V := hyp.V
    fintypeV := hyp.fintypeV
    decEqV := hyp.decEqV
    Λ := hyp.Λ
    decRel := hyp.decRel
    obstruction := hyp.obstruction
    k3Iso := hyp.k3Iso
    block := v4MatchingBlockData_of_k3 hyp.residual }

/-! ### A91.6 : downstream convenience — full A73 record via A90 consumer. -/

/-- **A91.6 — `pairShadowK3V4_from_vennNonrecoverableHypotheses`**: composed producer
from bundled Venn-nonrecoverable hypotheses directly into `PairShadowK3V4Record`.

`= pairShadowK3V4_of_vennNonrecoverable ∘ vennNonrecoverablePair_from_hypotheses`.

Serves the A89 upgrade path: `RawB2LocalSetup.pairShadowK3V4` can be replaced by
`β₁ β₂ + VennNonrecoverablePairHypotheses` witness in one step, since the whole
chain is pure record projection. -/
noncomputable def pairShadowK3V4_from_vennNonrecoverableHypotheses
    {BA : BoolAction} {LD : LocalData BA}
    {β₁ β₂ : HomLabel BA}
    (hyp : VennNonrecoverablePairHypotheses LD β₁ β₂) :
    PairShadowK3V4Record LD :=
  letI : Fintype hyp.V := hyp.fintypeV
  letI : DecidableEq hyp.V := hyp.decEqV
  letI : DecidableRel hyp.Λ.Adj := hyp.decRel
  pairShadowK3V4_of_vennNonrecoverable (vennNonrecoverablePair_from_hypotheses hyp)

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

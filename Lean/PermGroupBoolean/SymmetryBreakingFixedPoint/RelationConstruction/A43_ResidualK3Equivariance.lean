/-
# RelationConstruction.A43_ResidualK3Equivariance — residual↔K3 equivariance interface (八千代 build)

Builds Noi's A42-ack paper-side call (2026-07-01): a residual↔K3/matching
**equivariance-compatibility interface**, attached to A42's
`PairShadowTriangleTransportStrong`, NOT consumed by the cut. Whitney stays gated.

Per Noi's exact spec (and her orbit-count correction):
- KEEP the A42 strong wrapper untouched.
- ADD a named record `ResidualK3EquivariantData Q k3Iso` carrying a hom
  `φ : Q →* (triangleGraph ≃g triangleGraph)` (the residual → K3-automorphism
  action) plus equivariance `k3Iso (q • v) = φ q (k3Iso v)`.
- Attach it to the strong wrapper via `PairShadowTriangleTransportStrongK3`;
  the cut delegates to A42/A41 `base` (the equivariance is never consumed).
- Optional derived lemma (Lean-cheap, so included):
  **if `φ` has no fixed vertex on the K3 side** (`¬ ∃ w, ∀ q, φ q w = w`),
  **then A42 `NoResidualInvariantSingletonSelector` follows**.

## Orbit-count discipline (Noi 2026-07-01 correction)

Noi flagged that the residual action on the 3 line-vertices / matchings is
typically ONE nontrivial orbit of size 3 (under an S3-like residual image), NOT
"3 nontrivial orbits". So this file uses ONLY fixed-point language
(`NoK3SideFixedPoint φ := ¬ ∃ w, ∀ q, φ q w = w`) and NEVER any orbit-count
wording. My earlier A42-report phrase "exactly the 3 nontrivial residual orbits"
was wrong and is retracted; the honest statement is the no-global-fixed-point one.

## API note

`SimpleGraph.Iso` (`≃g`) is `RelIso …Adj`, and Mathlib's
`instance : Group (r ≃r r)` (Order/Group/End.lean) makes `triangleGraph ≃g
triangleGraph` a group, so `φ : Q →* (triangleGraph ≃g triangleGraph)` is a
genuine `MonoidHom`. The abstract pieces take real `{Q} [Group Q] [MulAction Q V]`
binders (avoiding `ResidualActionData`'s instance-field `letI` friction); the
strong-wrapper attachment then `letI`-supplies `ρ.qGroup`/`ρ.qAct`.

## Ledger

- residual↔K3/matching equivariance : **[△ paper seam interface]** — the `φ` +
  `equivariant` fields are carried paper-side data (the `k3Iso`↔matching transport
  is Noi's paper seam), NOT proved here.
- packaging / delegation / the no-fixed-point derivation : **[✓ Lean]**,
  standard cone.
- cut : unchanged, routes through A41/A42 `base`; equivariance NOT consumed.
- Whitney : **[✗ gated]**, NOT imported.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`,
NO `True`, NO `Cert.*`. Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A42_ResidualSelectorStrengthening
import Mathlib.Algebra.Order.Group.End

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open SimpleGraph

/-! ### A43.1 : abstract equivariance predicate + no-fixed-point Prop. -/

/-- **A43.1 — `IsK3Equivariant`** (Noi 2026-07-01): the residual hom `φ` is
compatible with `k3Iso`, i.e. transporting a residual move `q • v` through `k3Iso`
equals acting by `φ q` on the K3 side: `k3Iso (q • v) = φ q (k3Iso v)`.

Stated abstractly over `{Q} [Group Q] [MulAction Q V]` (real instance binders). -/
def IsK3Equivariant {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    {Q : Type} [Group Q] [MulAction Q V]
    (k3Iso : Λ ≃g triangleGraph)
    (φ : Q →* (triangleGraph ≃g triangleGraph)) : Prop :=
  ∀ (q : Q) (v : V), k3Iso (q • v) = φ q (k3Iso v)

/-- **A43.1 — `NoK3SideFixedPoint`** (Noi's fixed-point language, NOT orbit-count):
no K3-side vertex is fixed by the whole residual image, `¬ ∃ w, ∀ q, φ q w = w`. -/
def NoK3SideFixedPoint {Q : Type} [Group Q]
    (φ : Q →* (triangleGraph ≃g triangleGraph)) : Prop :=
  ¬ ∃ w : Fin 3, ∀ q : Q, φ q w = w

/-! ### A43.2 : the abstract equivariance data record. -/

/-- **A43.2 — `ResidualK3EquivariantData`** (Noi's named record): the residual →
K3-automorphism hom `φ` together with the equivariance clause. This is the
`[△ paper seam interface]` — `φ` and `equivariant` are carried paper-side data
(the `k3Iso`↔matching transport), NOT derived here. -/
structure ResidualK3EquivariantData {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (Q : Type) [Group Q] [MulAction Q V]
    (k3Iso : Λ ≃g triangleGraph) : Type _ where
  /-- The residual → K3-automorphism hom (paper-side action on the 3 matchings). -/
  φ : Q →* (triangleGraph ≃g triangleGraph)
  /-- Equivariance: `k3Iso (q • v) = φ q (k3Iso v)`. -/
  equivariant : IsK3Equivariant k3Iso φ

/-- **A43.2 — the derived seam (Lean-cheap, so included).** If the residual image
has NO K3-side fixed point, then A42's `NoResidualInvariantSingletonSelector`
holds (in its abstract `¬ ∃ v, ∀ q, q • v = v` form): a residual-invariant vertex
`v` would push through `k3Iso` to a residual-fixed K3-side vertex `k3Iso v`,
contradicting the no-fixed-point hypothesis. Pure transport, no classification. -/
theorem noSingletonSelector_of_equivariantData
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    {Q : Type} [Group Q] [MulAction Q V]
    {k3Iso : Λ ≃g triangleGraph}
    (d : ResidualK3EquivariantData Q k3Iso)
    (hfix : NoK3SideFixedPoint d.φ) :
    ¬ ∃ v : V, ∀ q : Q, q • v = v := by
  rintro ⟨v, hv⟩
  exact hfix ⟨k3Iso v, fun q => by rw [← d.equivariant q v, hv q]⟩

/-! ### A43.3 : attachment to the A42 strong wrapper (cut UNCHANGED). -/

/-- **A43.3 — `PairShadowTriangleTransportStrongK3`** (Noi's "attached to
`PairShadowTriangleTransportStrong`"): an A42 strong transport together with the
residual↔K3 equivariance data on its residual action + K3 iso. A42's strong
wrapper and A41's base are UNTOUCHED; this only ADDS the equivariance interface.
The cut delegates to `strong.base` (below) — equivariance is never consumed. -/
structure PairShadowTriangleTransportStrongK3 {BA : BoolAction} (LD : LocalData BA)
    {V : Type} [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj] : Type _ where
  /-- The underlying A42 strong transport. -/
  strong : PairShadowTriangleTransportStrong LD Λ
  /-- The residual↔K3 equivariance data (paper seam interface). -/
  k3equiv :
    letI := strong.base.obstruction.residual.qGroup
    letI := strong.base.obstruction.residual.qAct
    ResidualK3EquivariantData strong.base.obstruction.residual.Q strong.base.k3Iso

/-- **A43.3 — `toMatchingTriangleBranch`**: delegates to A42/A41 `base`; the
equivariance interface does not change the branch. -/
def PairShadowTriangleTransportStrongK3.toMatchingTriangleBranch
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (e : PairShadowTriangleTransportStrongK3 LD Λ) :
    MatchingTriangleBranch LD :=
  e.strong.toMatchingTriangleBranch

/-- **A43.3 — `toLocalFactor`**: the K3 exception (with equivariance interface)
yields the matching-triangle local factor, via `base`. -/
theorem PairShadowTriangleTransportStrongK3.toLocalFactor
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (e : PairShadowTriangleTransportStrongK3 LD Λ) :
    LocalFactor_MatchingTriangle LD :=
  e.strong.toLocalFactor

/-- **A43.3 — `cutsToG`**: end-to-end tier-1 cut, routed through `base` (A15 T14).
The equivariance data is NEVER consumed here — proof that A43 does not enter the
cut derivation. -/
theorem PairShadowTriangleTransportStrongK3.cutsToG
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (e : PairShadowTriangleTransportStrongK3 LD Λ) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  e.strong.cutsToG

/-- **A43.3 — concrete derived seam**: for an attached equivariance record, no
K3-side fixed point of `φ` gives A42's `NoResidualInvariantSingletonSelector` on
the base residual action. Concrete specialization of
`noSingletonSelector_of_equivariantData`; `letI` supplies the base residual
group/action instances, and the result is `NoResidualInvariantSingletonSelector`
by defeq to its A42 `letI`-definition. -/
theorem PairShadowTriangleTransportStrongK3.noSingletonSelector_of_noK3Fixed
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (e : PairShadowTriangleTransportStrongK3 LD Λ)
    (hfix :
      letI := e.strong.base.obstruction.residual.qGroup
      letI := e.strong.base.obstruction.residual.qAct
      NoK3SideFixedPoint e.k3equiv.φ) :
    NoResidualInvariantSingletonSelector e.strong.base.obstruction.residual := by
  letI := e.strong.base.obstruction.residual.qGroup
  letI := e.strong.base.obstruction.residual.qAct
  exact noSingletonSelector_of_equivariantData e.k3equiv hfix

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

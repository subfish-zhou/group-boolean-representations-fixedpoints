/-
# RelationConstruction.A42_ResidualSelectorStrengthening — PS5+ residual strengthened interface (八千代 build)

Builds Noi's A41-ack follow-up (2026-07-01): a residual-action-aware STRONGER PS5
seam, ADDED ALONGSIDE (not replacing) A41's base
`NoEdgeSplitAlongLine := ∀ v, 0 < Λ.degree v`.

Per Noi's exact spec:
- KEEP A41 `NoEdgeSplitAlongLine` as the base necessary shadow (unchanged).
- ADD `NoResidualInvariantSingletonSelector ρ`: no residual-action global fixed
  point / singleton selector, `¬ ∃ v, ∀ q, q • v = v` — the lightweight Lean form
  of "no residual-invariant single-vertex selector on the line".
- Attach it as a NAMED strengthened field on a NEW wrapper
  `PairShadowTriangleTransportStrong`, so A41's `PairShadowObstructionData` and
  `PairShadowTriangleTransport` are UNTOUCHED (A41 stays green).
- Whitney stays gated — NO `Cert.*` import.

This tightens the ledger WITHOUT disguising PS5 (a necessary condition) as
sufficient geometric recoverability: the strengthened field is an EXTRA honest
hypothesis, and the K3→branch cut still routes through A41's `base` (A15 T14),
never through this seam.

  [✓ Lean]  `NoResidualInvariantSingletonSelector ρ` — named Prop over the A41
            `ResidualActionData`, `¬ ∃ v, ∀ q, q • v = v`.
  [✓ Lean]  `AllResidualOrbitsNontrivial ρ` + `..._iff_...` — the orbit form
            `∀ v, ∃ q, q • v ≠ v` (Noi's "orbit size > 1" characterization),
            proved equivalent.
  [✓ Lean]  `PairShadowTriangleTransportStrong` — A41 `base` + strengthened field.
  [✓ Lean]  bridges (`.toMatchingTriangleBranch` / `.toLocalFactor` / `.cutsToG`)
            delegate to A41 `base` — the cut is UNCHANGED, the field is extra.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`,
NO `True` placeholder, NO `Cert.*` dependency. Expected `#print axioms` cone:
standard-only `[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A41_PairShadowTriangleTransport

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open SimpleGraph

/-! ### A42.1 : the strengthened residual PS5 seam. -/

/-- **A42.1 — `NoResidualInvariantSingletonSelector`** (Noi 2026-07-01 A41-ack).

The residual-action-aware strengthening of PS5: there is NO vertex fixed by the
whole residual group, i.e. no residual-invariant single-vertex selector. In the
paper reading, such a selector would let VennFusion succeed by splitting off one
endpoint; its absence is the non-regular obstruction clause. Lightweight Lean
form `¬ ∃ v, ∀ q, q • v = v` (no global fixed point of the residual action).

Stated over the A41 `ResidualActionData ρ`; `letI` brings `ρ`'s carried group and
action instances into scope for the `•` notation. This is a NAMED Prop (NOT
`True`, NOT an axiom), ADDED alongside — never replacing — A41's base
`NoEdgeSplitAlongLine`. -/
def NoResidualInvariantSingletonSelector {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (ρ : ResidualActionData Λ) : Prop :=
  letI := ρ.qGroup
  letI := ρ.qAct
  ¬ ∃ v : V, ∀ q : ρ.Q, q • v = v

/-- **A42.1 — orbit form** (Noi's "orbit size > 1" characterization): every
vertex is moved by some residual element, `∀ v, ∃ q, q • v ≠ v`. -/
def AllResidualOrbitsNontrivial {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (ρ : ResidualActionData Λ) : Prop :=
  letI := ρ.qGroup
  letI := ρ.qAct
  ∀ v : V, ∃ q : ρ.Q, q • v ≠ v

/-- **A42.1 — the two forms are equivalent.** "No residual-invariant singleton
selector" is exactly "all residual orbits are nontrivial" — the `de Morgan`
transpose of the no-global-fixed-point clause. Proved without any classification
input (pure logic over the carried action). -/
theorem noResidualInvariantSingletonSelector_iff_allOrbitsNontrivial
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (ρ : ResidualActionData Λ) :
    NoResidualInvariantSingletonSelector ρ ↔ AllResidualOrbitsNontrivial ρ := by
  letI := ρ.qGroup
  letI := ρ.qAct
  unfold NoResidualInvariantSingletonSelector AllResidualOrbitsNontrivial
  constructor
  · intro h v
    by_contra hv
    push_neg at hv
    exact h ⟨v, hv⟩
  · rintro h ⟨v, hv⟩
    obtain ⟨q, hq⟩ := h v
    exact hq (hv q)

/-! ### A42.2 : the strengthened transport wrapper (does NOT touch A41). -/

/-- **A42.2 — `PairShadowTriangleTransportStrong`** (Noi's "optional/named
strengthened field").

An A41 `PairShadowTriangleTransport base` together with the strengthened residual
PS5 seam on its residual action. A41's `PairShadowObstructionData` and
`PairShadowTriangleTransport` are UNCHANGED; this wrapper only ADDS the extra
honest hypothesis. The K3→branch cut is inherited from `base` (below), so the
strengthening never enters the cut derivation — it only tightens the ledger. -/
structure PairShadowTriangleTransportStrong {BA : BoolAction} (LD : LocalData BA)
    {V : Type} [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj] : Type _ where
  /-- The underlying A41 transport (carries the whole PS1–PS5 obstruction + cut). -/
  base : PairShadowTriangleTransport LD Λ
  /-- The strengthened PS5+ seam on the base's residual action. -/
  no_singleton_selector :
    NoResidualInvariantSingletonSelector base.obstruction.residual

/-- **A42.2 — the strengthened seam gives the orbit form** (convenience unfolding
through the A42.1 equivalence). -/
theorem PairShadowTriangleTransportStrong.allOrbitsNontrivial
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransportStrong LD Λ) :
    AllResidualOrbitsNontrivial t.base.obstruction.residual :=
  (noResidualInvariantSingletonSelector_iff_allOrbitsNontrivial _).mp
    t.no_singleton_selector

/-! ### A42.3 : bridges delegate to A41 `base` (cut UNCHANGED). -/

/-- **A42.3 — `toMatchingTriangleBranch`**: the strengthened transport yields the
same `MatchingTriangleBranch` as its base (the strengthening does not alter the
cut, only the ledger). -/
def PairShadowTriangleTransportStrong.toMatchingTriangleBranch
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransportStrong LD Λ) :
    MatchingTriangleBranch LD :=
  t.base.toMatchingTriangleBranch

/-- **A42.3 — `toLocalFactor`**: the strengthened K3 exception yields the
matching-triangle local factor, via A41's headline bridge on `base`. -/
theorem PairShadowTriangleTransportStrong.toLocalFactor
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransportStrong LD Λ) :
    LocalFactor_MatchingTriangle LD :=
  triangle_exception_to_matchingTriangle t.base

/-- **A42.3 — `cutsToG`**: end-to-end tier-1 cut existential, routed through A41's
`base` (A15 T14). The strengthened field is never consumed here — proof that PS5+
does not enter the cut. -/
theorem PairShadowTriangleTransportStrong.cutsToG
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransportStrong LD Λ) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  triangle_exception_cutsToG t.base

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

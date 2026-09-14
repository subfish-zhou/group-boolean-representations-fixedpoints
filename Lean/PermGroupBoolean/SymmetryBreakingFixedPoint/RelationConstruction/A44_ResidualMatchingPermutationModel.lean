/-
# RelationConstruction.A44_ResidualMatchingPermutationModel — concrete S3/matching instantiation (八千代 build)

Builds Noi's A43-ack paper-side call (2026-07-01): the concrete instantiation layer
for A43's abstract `φ : Q →* Aut(K3)` seam — "`φ` comes from the concrete
S4/S3-on-matchings model". Per Noi's preference, this uses **option (2)** (direct
`ψ3 : Q →* Equiv.Perm (Fin 3)`), which keeps the Lean small: the core
`permToAut : Equiv.Perm (Fin 3) →* (triangleGraph ≃g triangleGraph)` MonoidHom is
4 lines (`Iso.completeGraph` + `RelIso.ext` + `rfl`), because
`triangleGraph = completeGraph (Fin 3)` and any `Fin 3`-permutation is a K3 iso.

This is an **instantiation / interface layer, NOT a raw residual construction claim**:
the record carries `ψ3` + the compatibility `φ = permToAut.comp ψ3` as
`[△ paper seam]` data; A44 does NOT assert that the residual action itself produces
`ψ3` (that stays paper-side).

Per Noi's exact spec:
- KEEP A43 canonical seam (`φ : Q →* Aut(K3)` + equivariance) untouched.
- ADD `ResidualMatchingPermutationModel Q k3Iso φ`: `ψ3 : Q →* Equiv.Perm (Fin 3)`
  plus `φ_eq : φ = permToAut.comp ψ3` (option (2), graph-iso compatibility routed
  through `permToAut`).
- Cheap lemma: `NoK3SideFixedPoint φ` follows from `∀ w, ∃ q, ψ3 q w ≠ w` (the
  no-fixed-point transport is pure `rfl`, since `(permToAut p) w = p w` definitionally).
- Sufficient named hypothesis `image_contains_threeCycle` (a 3-cycle in the image
  moves every point) ⇒ the no-fixed hypothesis ⇒ `NoK3SideFixedPoint φ`. NO subgroup
  classification forced.
- Cut still delegates to base; A44 fields NOT consumed by the cut.

## Ledger (Noi's labels)

- concrete S4/S3 matching instantiation (`ψ3` + `φ_eq`) : **[△ paper seam interface]**.
- `permToAut` MonoidHom, permutation / no-fixed lemmas, delegation : **[✓ Lean]**, std cone.
- cut : unchanged, routes through A41/A42/A43 base; A44 fields NOT consumed.
- Whitney / Cert : **[✗ gated]**, NOT imported.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`, NO `True`,
NO `Cert.*`. Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A43_ResidualK3Equivariance

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open SimpleGraph

/-! ### A44.1 : the core Perm(Fin 3) → Aut(K3) MonoidHom. -/

/-- **A44.1 — `permToAut`** (the [✓ Lean] core): the group hom from `Fin 3`
permutations to automorphisms of `K3 = completeGraph (Fin 3)`. Every permutation of
the vertex set is a complete-graph isomorphism (`Iso.completeGraph`), and this
assignment is a `MonoidHom` — `map_one'` / `map_mul'` are both `rfl` because
`RelIso` multiplication (`f * g = g.trans f`, Order/Group/End) matches `Equiv.Perm`
multiplication in the same direction, and `Iso.completeGraph` is the identity on the
underlying function. -/
def permToAut : Equiv.Perm (Fin 3) →* (triangleGraph ≃g triangleGraph) where
  toFun f := Iso.completeGraph f
  map_one' := by apply RelIso.ext; intro x; rfl
  map_mul' _ _ := by apply RelIso.ext; intro x; rfl

/-- **A44.1 — `permToAut` acts as the permutation** (definitional): applying
`permToAut p` to a K3 vertex is just `p` applied. -/
@[simp] theorem permToAut_apply (p : Equiv.Perm (Fin 3)) (w : Fin 3) :
    (permToAut p) w = p w := rfl

/-! ### A44.2 : the concrete matching-permutation model (option (2)). -/

/-- **A44.2 — `ResidualMatchingPermutationModel`** (Noi's option (2) instantiation
record): the residual → `S3`-on-matchings permutation `ψ3` together with the
compatibility `φ = permToAut.comp ψ3`. This is the `[△ paper seam]` data — A44 does
NOT assert the residual action produces `ψ3`; it only records that IF a matching
permutation model exists, THEN A43's `φ` factors through it. -/
structure ResidualMatchingPermutationModel {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (Q : Type) [Group Q] [MulAction Q V]
    (k3Iso : Λ ≃g triangleGraph)
    (φ : Q →* (triangleGraph ≃g triangleGraph)) : Type where
  /-- The residual → `Perm (Fin 3)` action on the three matchings (S3-on-matchings). -/
  ψ3 : Q →* Equiv.Perm (Fin 3)
  /-- Compatibility: A43's `φ` factors through the concrete permutation model. -/
  φ_eq : φ = permToAut.comp ψ3

/-- **A44.2 — `φ` applied via the model** (definitional consequence of `φ_eq`):
`φ q w = ψ3 q w` on K3 vertices. -/
theorem ResidualMatchingPermutationModel.φ_apply
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    {Q : Type} [Group Q] [MulAction Q V]
    {k3Iso : Λ ≃g triangleGraph}
    {φ : Q →* (triangleGraph ≃g triangleGraph)}
    (m : ResidualMatchingPermutationModel Q k3Iso φ)
    (q : Q) (w : Fin 3) :
    (φ q) w = (m.ψ3 q) w := by
  have hq : φ q = permToAut (m.ψ3 q) := DFunLike.congr_fun m.φ_eq q
  rw [hq]
  rfl

/-! ### A44.3 : cheap no-fixed-point lemmas (the [✓ Lean] payload). -/

/-- **A44.3 — no-fixed-point from the permutation model** (Noi's cheap lemma): if the
model's `ψ3` moves every K3 vertex (`∀ w, ∃ q, ψ3 q w ≠ w`), then A43's
`NoK3SideFixedPoint φ` holds. Pure transport through `φ_apply` (`rfl`-level); no
classification. -/
theorem noK3SideFixedPoint_of_model
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    {Q : Type} [Group Q] [MulAction Q V]
    {k3Iso : Λ ≃g triangleGraph}
    {φ : Q →* (triangleGraph ≃g triangleGraph)}
    (m : ResidualMatchingPermutationModel Q k3Iso φ)
    (hmove : ∀ w : Fin 3, ∃ q : Q, (m.ψ3 q) w ≠ w) :
    NoK3SideFixedPoint φ := by
  rintro ⟨w, hw⟩
  obtain ⟨q, hq⟩ := hmove w
  exact hq (by rw [← m.φ_apply q w]; exact hw q)

/-- **A44.3 — sufficient named hypothesis `image_contains_threeCycle`**: if some
single residual element maps under `ψ3` to a permutation that moves every point (a
3-cycle on `Fin 3` is the canonical such element), then the model's move-hypothesis
holds, hence `NoK3SideFixedPoint φ`. This is a *sufficient* condition packaged as a
named hypothesis — NO subgroup classification is forced (we do not need the image to
BE `A3`/`S3`, only to contain one everywhere-moving element). -/
theorem noK3SideFixedPoint_of_threeCycle
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    {Q : Type} [Group Q] [MulAction Q V]
    {k3Iso : Λ ≃g triangleGraph}
    {φ : Q →* (triangleGraph ≃g triangleGraph)}
    (m : ResidualMatchingPermutationModel Q k3Iso φ)
    (image_contains_threeCycle : ∃ q : Q, ∀ w : Fin 3, (m.ψ3 q) w ≠ w) :
    NoK3SideFixedPoint φ := by
  obtain ⟨q, hq⟩ := image_contains_threeCycle
  exact noK3SideFixedPoint_of_model m (fun w => ⟨q, hq w⟩)

/-! ### A44.4 : attachment to the A43 wrapper (cut UNCHANGED). -/

/-- **A44.4 — `PairShadowTriangleTransportStrongK3Model`**: an A43 equivariant strong
transport together with the concrete matching-permutation model on its `φ`. A43's
`PairShadowTriangleTransportStrongK3`, A42's strong wrapper, and A41's base are all
UNTOUCHED; this only ADDS the instantiation layer. The cut delegates to
`equiv.strong.base` (below); the A44 model field is NEVER consumed. -/
structure PairShadowTriangleTransportStrongK3Model {BA : BoolAction} (LD : LocalData BA)
    {V : Type} [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj] : Type _ where
  /-- The underlying A43 equivariant strong transport. -/
  equiv : PairShadowTriangleTransportStrongK3 LD Λ
  /-- The concrete S3/matching permutation model for the A43 `φ` (paper seam data). -/
  model :
    letI := equiv.strong.base.obstruction.residual.qGroup
    letI := equiv.strong.base.obstruction.residual.qAct
    ResidualMatchingPermutationModel
      equiv.strong.base.obstruction.residual.Q equiv.strong.base.k3Iso equiv.k3equiv.φ

/-- **A44.4 — `toLocalFactor`**: the K3 exception (with concrete model) yields the
matching-triangle local factor, via A43/A42/A41 `base`. Model NOT consumed. -/
theorem PairShadowTriangleTransportStrongK3Model.toLocalFactor
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (e : PairShadowTriangleTransportStrongK3Model LD Λ) :
    LocalFactor_MatchingTriangle LD :=
  e.equiv.toLocalFactor

/-- **A44.4 — `cutsToG`**: end-to-end tier-1 cut, routed through `base` (A15 T14).
The A44 model field is NEVER consumed here — A44 does not enter the cut. -/
theorem PairShadowTriangleTransportStrongK3Model.cutsToG
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (e : PairShadowTriangleTransportStrongK3Model LD Λ) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  e.equiv.cutsToG

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-
# RelationConstruction.A46_ResidualPsi3Construction — residual→ψ3 construction lift (八千代 build)

Lifts Noi's 2026-07-01 paper note `theoremB-residual-to-psi3-construction` into Lean.
This is the UNFREEZE of the A41–A45 K3→branch tower: it turns A44's abstract
black-box carried field

```text
ψ3 : Q →* Equiv.Perm (Fin 3)       (was [△ paper seam], fully carried)
```

into a genuinely CONSTRUCTED `MonoidHom` derived from a SINGLE named paper
primitive — Noi's transport closure — with `map_one` / `map_mul` proved (not carried).

## What Noi's note supplies (and this file formalizes)

Per note §1–§5: the three visible middle directions `𝓜 = {M₀,M₁,M₂}` form an
injective `Fin 3`-indexed family in a `Q`-set `D` (in the paper `D = Subgroup Q`,
`•` = conjugation `q • Mᵢ = q Mᵢ q⁻¹`, a genuine `MulAction` via `ConjAct`). The
ONLY paper primitive is:

```text
ResidualTransportClosed :  ∀ q i, ∃ j, q • Mᵢ = Mⱼ        [△ paper primitive]
```

(existence; uniqueness is free from injectivity of the family). From this single
field, note §3–§5 constructs `ψ3` and proves it is a bundled `MonoidHom`. This file
does exactly that, ABSTRACTLY over any `[MulAction Q D]` so there is no `Subgroup.map`
API friction and no loss of faithfulness (the real instance is conjugation).

## Honest ledger (matches note §10)

- `DirectionFamily.closed` transport-closure primitive : **[△ paper primitive]** —
  the one carried field. Everything below is DERIVED from it.
- `ψ3 : Q →* Perm(Fin 3)`, `map_one`, `map_mul`, bijectivity : **[✓ Lean]**, proved.
- `toMatchingModel` : builds A44's `ResidualMatchingPermutationModel` with
  `φ := permToAut.comp ψ3` and `φ_eq := rfl` — A44's ψ3 is no longer black-box.
- `isK3Equivariant_of_match` : A43's `equivariant` derived from the named
  `k3Iso`-matches hypothesis (note §7 — a real lemma, conditional on `k3Iso_matches`,
  NOT `rfl` in the real case). **[✓ Lean, conditional on the named match field]**.
- cut : UNCHANGED, still routes A41/A15/T14; A46 does not touch it.
- Whitney / Cert : **[✗ gated]**, NOT imported.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`, NO `True`,
NO `Cert.*`. Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]` (Classical from `.choose`).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A44_ResidualMatchingPermutationModel

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open SimpleGraph

/-! ### A46.1 : the direction family + transport-closure primitive. -/

/-- **A46.1 — `DirectionFamily`** (Noi note §1–§2): the three visible middle
directions `𝓜 = {M₀,M₁,M₂}` as an injective `Fin 3`-indexed family in a `Q`-set `D`,
together with the transport-closure primitive `closed`. In the paper `D = Subgroup Q`
and `•` is conjugation; here `D` is abstract with `[MulAction Q D]`, so `closed` is
the honest `∀ q i, ∃ j, q • Mᵢ = Mⱼ`. This is the ONLY carried paper field. -/
structure DirectionFamily (Q D : Type) [Group Q] [MulAction Q D] where
  /-- The three visible middle directions (paper `𝓜`), indexed by `Fin 3`. -/
  M : Fin 3 → D
  /-- The three directions are distinct. -/
  inj : Function.Injective M
  /-- **Transport closure [△ paper primitive]**: conjugation by every residual
  element preserves the three-element family `𝓜`. -/
  closed : ∀ (q : Q) (i : Fin 3), ∃ j, q • M i = M j

namespace DirectionFamily

variable {Q D : Type} [Group Q] [MulAction Q D] (F : DirectionFamily Q D)

/-- The transport index: the unique `j` with `q • Mᵢ = Mⱼ` (Noi note §3). -/
noncomputable def idx (q : Q) (i : Fin 3) : Fin 3 := (F.closed q i).choose

/-- Defining property of `idx`: `q • Mᵢ = M (idx q i)`. -/
theorem smul_M (q : Q) (i : Fin 3) : q • F.M i = F.M (F.idx q i) :=
  (F.closed q i).choose_spec

/-- Uniqueness of the transport index (from injectivity of the family). -/
theorem idx_unique {q : Q} {i j : Fin 3} (h : q • F.M i = F.M j) : F.idx q i = j :=
  F.inj (by rw [← F.smul_M]; exact h)

/-- `idx 1 = id` — the identity transports every direction to itself (note §5.1). -/
theorem idx_one (i : Fin 3) : F.idx 1 i = i :=
  F.idx_unique (by rw [one_smul])

/-- `idx` is a left action: `idx (q*r) i = idx q (idx r i)` (note §5.2). -/
theorem idx_mul (q r : Q) (i : Fin 3) : F.idx (q * r) i = F.idx q (F.idx r i) :=
  F.idx_unique (by rw [mul_smul, F.smul_M, F.smul_M])

/-! ### A46.2 : each transport map is a permutation. -/

/-- **A46.2 — `perm`**: the transport map `idx q` bundled as a permutation of
`Fin 3`, with inverse `idx q⁻¹` (note §3 bijectivity). -/
noncomputable def perm (q : Q) : Equiv.Perm (Fin 3) where
  toFun := F.idx q
  invFun := F.idx q⁻¹
  left_inv i := by
    show F.idx q⁻¹ (F.idx q i) = i
    rw [← F.idx_mul, inv_mul_cancel, F.idx_one]
  right_inv i := by
    show F.idx q (F.idx q⁻¹ i) = i
    rw [← F.idx_mul, mul_inv_cancel, F.idx_one]

@[simp] theorem perm_apply (q : Q) (i : Fin 3) : F.perm q i = F.idx q i := rfl

/-! ### A46.3 : the bundled MonoidHom ψ3 — the construction. -/

/-- **A46.3 — `ψ3`** (note §5): the residual → `Perm(Fin 3)` action, CONSTRUCTED
from the single transport-closure primitive as a bundled `MonoidHom`.
`map_one'` / `map_mul'` are PROVED (from `idx_one` / `idx_mul`), not carried. -/
noncomputable def ψ3 : Q →* Equiv.Perm (Fin 3) where
  toFun := F.perm
  map_one' := Equiv.ext fun i => by
    rw [F.perm_apply, F.idx_one, Equiv.Perm.one_apply]
  map_mul' q r := Equiv.ext fun i => by
    rw [Equiv.Perm.mul_apply, F.perm_apply, F.perm_apply, F.perm_apply, F.idx_mul]

@[simp] theorem ψ3_apply (q : Q) (i : Fin 3) : F.ψ3 q i = F.idx q i := rfl

/-- The `ψ3`-action agrees with transport on the directions:
`q • Mᵢ = M (ψ3 q i)`. Bridges the constructed hom back to the paper family. -/
theorem smul_M_ψ3 (q : Q) (i : Fin 3) : q • F.M i = F.M (F.ψ3 q i) := F.smul_M q i

/-! ### A46.4 : A44 instantiation — ψ3 is no longer a black-box field. -/

section Matching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Λ : SimpleGraph V} [DecidableRel Λ.Adj] [MulAction Q V]

/-- **A46.4 — `toMatchingModel`**: from the constructed `ψ3`, build A44's
`ResidualMatchingPermutationModel` for `φ := permToAut.comp ψ3`, with `φ_eq := rfl`.
This is the point of the whole file: A44's previously-carried `ψ3` field is now
supplied by a genuine construction from the single transport-closure primitive. -/
noncomputable def toMatchingModel (k3Iso : Λ ≃g triangleGraph) :
    ResidualMatchingPermutationModel Q k3Iso (permToAut.comp F.ψ3) where
  ψ3 := F.ψ3
  φ_eq := rfl

/-- **A46.4 — equivariance (note §7).** Given the named paper field `k3Iso_matches`
(that `k3Iso` identifies the hidden `Q`-action on `V` with the `ψ3`-action on the
three indexed directions), A43's `IsK3Equivariant` for `φ = permToAut.comp ψ3` holds.
This is a REAL lemma — in the real residual case it is NOT `rfl` (only the A45 toy
model made it definitional); the content lives in `k3Iso_matches`. -/
theorem isK3Equivariant_of_match (k3Iso : Λ ≃g triangleGraph)
    (k3Iso_matches : ∀ (q : Q) (v : V), k3Iso (q • v) = F.ψ3 q (k3Iso v)) :
    IsK3Equivariant k3Iso (permToAut.comp F.ψ3) := by
  intro q v
  rw [MonoidHom.comp_apply, permToAut_apply]
  exact k3Iso_matches q v

/-- **A46.4 — full A43 data from the construction**: package the constructed `φ`
plus the derived equivariance into A43's `ResidualK3EquivariantData`. The only
remaining paper inputs are `F.closed` (transport closure) and `k3Iso_matches` —
both named honest fields, per Noi note §9/§10. -/
noncomputable def toResidualK3EquivariantData (k3Iso : Λ ≃g triangleGraph)
    (k3Iso_matches : ∀ (q : Q) (v : V), k3Iso (q • v) = F.ψ3 q (k3Iso v)) :
    ResidualK3EquivariantData Q k3Iso where
  φ := permToAut.comp F.ψ3
  equivariant := F.isK3Equivariant_of_match k3Iso k3Iso_matches

end Matching

end DirectionFamily

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

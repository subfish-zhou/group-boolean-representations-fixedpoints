/-
# RelationConstruction.A45_NonVacuityToySandbox — non-vacuity / consistency sandbox (八千代 build)

Builds Noi's A44-ack paper-side call (2026-07-01): a **non-vacuity / consistency
sandbox** proving the A42–A44 interfaces are NOT empty / overconstrained, with an
explicit finite toy witness — and NOT connected to the main cut.

Per Noi's exact spec:
- A separate file, NOT imported by the cut-critical A41 path except via the umbrella.
- Instantiate the A44 interface for a toy `Q = Multiplicative (ZMod 3)` acting on
  `Fin 3` by cyclic permutation (`finRotate 3`).
- Prove `∀ w, ∃ q, ψ3 q w ≠ w` / `∃ q, ∀ w, ψ3 q w ≠ w`, derive `NoK3SideFixedPoint φ`,
  then A43 no-singleton through the existing A43 lemma.
- Explicitly labelled `[✓ Lean toy/non-vacuity]`, NOT `[△ paper real residual]`.
- NO claim about `ConnectedHomogeneousShadow`, NO Whitney, NO Cert, NO Classification5Way.

## What is (and isn't) proved here

This file does NOT assert a real residual case instantiates the model (that would be
a construction theorem, which Noi explicitly deferred). It ONLY exhibits a concrete
finite group action (`Multiplicative (ZMod 3)` cyclic on `Fin 3`) that satisfies ALL
the A44/A43/A42 interface hypotheses simultaneously — proving the interface tower is
consistent / non-vacuous. Every result is `[✓ Lean toy/non-vacuity]`.

## Toy construction

- `toyψ3 : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3)`, `m ↦ finRotate 3 ^ (toAdd m).val`.
  A genuine `MonoidHom` (`map_mul'` via `pow_mod_orderOf` + `orderOf (finRotate 3) = 3`,
  the latter from `isCycle_finRotate.orderOf` + `support_finRotate`).
- `toyφ := permToAut.comp toyψ3 : Multiplicative (ZMod 3) →* (triangleGraph ≃g triangleGraph)`.
- toy `MulAction (Multiplicative (ZMod 3)) (Fin 3) := MulAction.compHom (Fin 3) toyψ3`
  (the cyclic action; `q • v = toyψ3 q v` definitionally).
- `toyModel : ResidualMatchingPermutationModel … toyφ` with `φ_eq := rfl`.
- `toyEquivData : ResidualK3EquivariantData … toyφ` with `equivariant := rfl`
  (the `Iso.refl` K3 iso makes equivariance `toyφ q v = toyψ3 q v`, `rfl`).

## Ledger

- ALL of A45 : **[✓ Lean toy/non-vacuity]**, standard cone. This is a consistency
  witness, NOT a `[△ paper real residual]` construction claim.
- cut : A45 is NOT connected to the cut in any way (no `MatchingTriangleBranch`, no
  `CutsToG`, no obstruction record here).
- NO `ConnectedHomogeneousShadow`, NO Whitney, NO Cert, NO Classification5Way.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True`, NO `Cert.*`.
Expected `#print axioms` cone: standard-only `[propext, Classical.choice, Quot.sound]`.

## Freeze note

Per Noi: after this non-vacuity layer, the A41–A45 K3→branch tower should FREEZE
until the real paper seam supplies residual→ψ3 construction data.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A44_ResidualMatchingPermutationModel
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Action.End

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ToySandbox

open SimpleGraph Equiv PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### A45.1 : the toy cyclic permutation hom. -/

/-- **A45.1 — `toyψ3`** (`[✓ Lean toy/non-vacuity]`): the toy residual permutation
`Multiplicative (ZMod 3) →* Perm (Fin 3)`, sending the generator to the 3-cycle
`finRotate 3`. `map_mul'` holds because `orderOf (finRotate 3) = 3` matches the
`ZMod 3` modular addition (`pow_mod_orderOf` + `ZMod.val_add`). -/
noncomputable def toyψ3 : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3) where
  toFun m := finRotate 3 ^ (Multiplicative.toAdd m).val
  map_one' := by simp
  map_mul' a b := by
    show finRotate 3 ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b).val) = _
    rw [← pow_add]
    have hord : orderOf (finRotate 3) = 3 := by
      have h := isCycle_finRotate (n := 1)
      rw [h.orderOf, support_finRotate]; simp
    rw [ZMod.val_add]
    conv_rhs =>
      rw [← pow_mod_orderOf (finRotate 3)
        ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)]
    rw [hord]

/-- **A45.1 — the toy K3-automorphism hom** `toyφ = permToAut ∘ toyψ3`. -/
noncomputable def toyφ : Multiplicative (ZMod 3) →* (triangleGraph ≃g triangleGraph) :=
  permToAut.comp toyψ3

/-- **A45.1 — the generator moves every point** (`∃ q, ∀ w, toyψ3 q w ≠ w`): the
3-cycle `toyψ3 (ofAdd 1) = finRotate 3` has no fixed point. `decide`-checked. -/
theorem toy_generator_moves_all :
    ∃ q : Multiplicative (ZMod 3), ∀ w : Fin 3, (toyψ3 q) w ≠ w :=
  ⟨Multiplicative.ofAdd (1 : ZMod 3), by decide⟩

/-! ### A45.2 : the toy MulAction (cyclic action on Fin 3). -/

/-- **A45.2 — the toy cyclic `MulAction`** of `Multiplicative (ZMod 3)` on `Fin 3`,
via `toyψ3` into the permutation apply-action. Definitionally `q • v = toyψ3 q v`. -/
noncomputable instance toyAction : MulAction (Multiplicative (ZMod 3)) (Fin 3) :=
  MulAction.compHom (Fin 3) toyψ3

/-- **A45.2 — the toy action IS the permutation** (definitional). -/
theorem toy_smul_eq (q : Multiplicative (ZMod 3)) (v : Fin 3) :
    q • v = toyψ3 q v := rfl

/-! ### A45.3 : the toy A44 model instance (non-vacuity of `ResidualMatchingPermutationModel`). -/

/-- **A45.3 — `toyModel`** (`[✓ Lean toy/non-vacuity]`): a concrete
`ResidualMatchingPermutationModel` instance for `Q = Multiplicative (ZMod 3)`, hidden
graph `Λ = triangleGraph`, `k3Iso = Iso.refl`. `φ_eq` is `rfl` by construction of
`toyφ`. This witnesses that A44's interface is NON-EMPTY. -/
noncomputable def toyModel :
    ResidualMatchingPermutationModel
      (Multiplicative (ZMod 3)) (Iso.refl (G := triangleGraph)) toyφ where
  ψ3 := toyψ3
  φ_eq := rfl

/-- **A45.3 — the toy model has no K3-side fixed point** (via A44
`noK3SideFixedPoint_of_threeCycle` + `toy_generator_moves_all`). -/
theorem toy_noK3SideFixedPoint : NoK3SideFixedPoint toyφ :=
  noK3SideFixedPoint_of_threeCycle toyModel toy_generator_moves_all

/-! ### A45.4 : the toy A43 equivariance instance + no-singleton (non-vacuity of A43/A42). -/

/-- **A45.4 — `toyEquivData`** (`[✓ Lean toy/non-vacuity]`): a concrete A43
`ResidualK3EquivariantData` instance. Equivariance `k3Iso (q • v) = φ q (k3Iso v)`
is `rfl` because `k3Iso = Iso.refl` and both sides reduce to `toyψ3 q v`. This
witnesses that A43's interface is NON-EMPTY. Its `φ` field is `toyφ`. -/
noncomputable def toyEquivData :
    ResidualK3EquivariantData
      (Multiplicative (ZMod 3)) (Iso.refl (G := triangleGraph)) where
  φ := toyφ
  equivariant := by intro q v; rfl

/-- **A45.4 — the toy model gives A42 no-singleton-selector** (via A43
`noSingletonSelector_of_equivariantData` + `toy_noK3SideFixedPoint`). This is the
full A44 → A43 → A42 interface chain, exercised end-to-end on the toy witness:
`NoResidualInvariantSingletonSelector` for the toy cyclic action, i.e. the toy
`Multiplicative (ZMod 3)`-action on `Fin 3` has no global fixed point. -/
theorem toy_noSingletonSelector :
    ¬ ∃ v : Fin 3, ∀ q : Multiplicative (ZMod 3), q • v = v :=
  noSingletonSelector_of_equivariantData toyEquivData toy_noK3SideFixedPoint

/-- **A45.4 — sanity: the toy no-singleton statement is genuinely about the cyclic
action** (`decide`-cross-check that the `Multiplicative (ZMod 3)` action on `Fin 3`
indeed has no global fixed point, independently of the interface derivation). This
double-checks the interface chain agrees with a direct finite computation. -/
theorem toy_noSingletonSelector_direct :
    ¬ ∃ v : Fin 3, ∀ q : Multiplicative (ZMod 3), q • v = v := by
  rintro ⟨v, hv⟩
  have hgen := hv (Multiplicative.ofAdd (1 : ZMod 3))
  rw [toy_smul_eq] at hgen
  fin_cases v <;> simp_all <;> revert hgen <;> decide

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ToySandbox

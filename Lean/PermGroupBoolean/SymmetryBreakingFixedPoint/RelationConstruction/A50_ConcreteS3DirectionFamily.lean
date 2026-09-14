/-
# RelationConstruction.A50_ConcreteS3DirectionFamily — concrete ψ3-side instance (0 carried field)

## Purpose

A46 constructed `ψ3` from a single carried primitive `DirectionFamily.closed`
(`∀ q i, ∃ j, q • Mᵢ = Mⱼ`), and A46's `toResidualK3EquivariantData` still needed a
second carried field `k3Iso_matches`.  A45 gave a non-vacuity toy but only for the
CYCLIC residual `Multiplicative (ZMod 3)` and with a `ψ3` hand-built from `finRotate`.

This file gives the STRONGEST ψ3-side concrete instance: the FULL symmetric group
`S3 = Perm (Fin 3)` as the residual group, acting on `Fin 3` in the standard way, with:

- `closed` DISCHARGED (`q • i = q i`, so `j := q i` with `rfl`) — not carried;
- `k3Iso := Iso.refl` and `k3Iso_matches` DISCHARGED — not carried;
- `NoK3SideFixedPoint` proved `by decide` (S3 has no common fixed vertex).

It is the ψ3-side analogue of A49 (which did the cut side): it proves A43/A46's
equivariance interface is inhabited by a concrete, maximal (`S3`) residual object with
BOTH former carried fields discharged, and derives the honest no-selector conclusion.

## Ledger seam

Concrete-instance file (A45-style, ψ3-side, full-S3 strengthening).  Uses only the
standard `Perm (Fin 3)`-on-`Fin 3` action + `decide`.  NO `sorry`, NO `admit`,
NO new `axiom`, NO `opaque`, NO `True`, NO `Cert.*`.  Expected `#print axioms` cone:
standard-only `[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A46_ResidualPsi3Construction
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Action.End

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace ConcreteS3DirectionFamily

open Equiv SimpleGraph

/-! ### A50.1 : the concrete S3-on-`Fin 3` direction family (closed DISCHARGED). -/

/-- **A50.1 — `s3Family`**: the maximal concrete `DirectionFamily` — residual group
`Q := Perm (Fin 3) = S3`, direction carrier `D := Fin 3`, directions `M := id`.  The
transport-closure primitive is DISCHARGED: `q • i = q i` (standard `Perm` action), so the
target index is literally `q i`, witnessed by `rfl`.  Nothing is carried. -/
def s3Family : DirectionFamily (Perm (Fin 3)) (Fin 3) where
  M := id
  inj := Function.injective_id
  closed := fun q i => ⟨q i, rfl⟩

@[simp] theorem s3Family_M (i : Fin 3) : s3Family.M i = i := rfl

/-- **A50.1 — `idx` is just the permutation** on this concrete family: `idx q i = q i`.
Follows from `idx_unique` and the discharged `closed`. -/
theorem s3Family_idx (q : Perm (Fin 3)) (i : Fin 3) : s3Family.idx q i = q i :=
  s3Family.idx_unique (by rfl)

/-- **A50.1 — the constructed `ψ3` IS the identity embedding** `S3 ↪ Perm (Fin 3)`:
`ψ3 q = q`.  So the A46 construction, on the maximal concrete instance, recovers the
residual group itself acting on the three directions. -/
theorem s3Family_ψ3 (q : Perm (Fin 3)) : s3Family.ψ3 q = q :=
  Equiv.ext fun i => by rw [DirectionFamily.ψ3_apply, s3Family_idx]

/-! ### A50.2 : no K3-side fixed point (the honest payload, `by decide`). -/

/-- **A50.2 — `s3_moves` (`∃ q, ∀ w, ψ3 q w ≠ w`)**: the 3-cycle `c(0 1 2) ∈ S3`
moves every direction.  This is the everywhere-moving element that forces the
no-fixed-point conclusion; `decide`-checked over the finite `S3`. -/
theorem s3_moves : ∃ q : Perm (Fin 3), ∀ w : Fin 3, s3Family.ψ3 q w ≠ w := by
  refine ⟨finRotate 3, ?_⟩
  intro w
  rw [s3Family_ψ3]
  fin_cases w <;> decide

/-- **A50.2 — `s3_noFixed`**: on the maximal concrete instance, no K3-side vertex is
fixed by the whole residual image of `φ = permToAut ∘ ψ3`.  This is A43's
`NoK3SideFixedPoint`, obtained from the everywhere-moving 3-cycle via A44's cheap
transport lemma — NO classification, all discharged. -/
theorem s3_noFixed :
    NoK3SideFixedPoint (permToAut.comp s3Family.ψ3) := by
  rintro ⟨w, hw⟩
  obtain ⟨q, hq⟩ := s3_moves
  refine hq w ?_
  have := hw q
  rwa [MonoidHom.comp_apply, permToAut_apply] at this

/-! ### A50.3 : the equivariance data, with k3Iso_matches DISCHARGED. -/

/-- The concrete residual action on `V := Fin 3` is the standard `S3` action, and
`k3Iso := Iso.refl` on `triangleGraph`.  Then `k3Iso_matches` (`k3Iso (q • v) =
ψ3 q (k3Iso v)`) is DISCHARGED: both sides are `q v` (`Iso.refl` is the identity and
`ψ3 q = q`).  So A46's second carried field also vanishes on this instance. -/
theorem s3_k3Iso_matches (q : Perm (Fin 3)) (v : Fin 3) :
    (Iso.refl (G := triangleGraph)) (q • v) = s3Family.ψ3 q ((Iso.refl (G := triangleGraph)) v) := by
  show q • v = s3Family.ψ3 q v
  rw [s3Family_ψ3]
  rfl

/-- **A50.3 — `s3EquivData`**: the FULLY-DISCHARGED A43 equivariance data on the
maximal concrete instance.  `φ := permToAut ∘ ψ3`, equivariance proved from
`s3_k3Iso_matches` (a discharged `rfl`-level fact here, not a carried paper field).
This is the ψ3-side analogue of A49's `blockData`: 0 carried field. -/
noncomputable def s3EquivData :
    ResidualK3EquivariantData (Perm (Fin 3)) (Iso.refl (G := triangleGraph)) :=
  s3Family.toResidualK3EquivariantData (Iso.refl (G := triangleGraph)) s3_k3Iso_matches

/-- **A50.3 — `s3_noSelector`**: the concrete instance yields A42's
`NoResidualInvariantSingletonSelector` (abstract `¬ ∃ v, ∀ q, q • v = v` form) — the
honest no-selector conclusion, fully derived from the maximal `S3` residual with every
former carried field discharged. -/
theorem s3_noSelector :
    ¬ ∃ v : Fin 3, ∀ q : Perm (Fin 3), q • v = v := by
  rintro ⟨v, hv⟩
  obtain ⟨q, hq⟩ := s3_moves
  refine hq v ?_
  rw [s3Family_ψ3]
  exact hv q

end ConcreteS3DirectionFamily

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

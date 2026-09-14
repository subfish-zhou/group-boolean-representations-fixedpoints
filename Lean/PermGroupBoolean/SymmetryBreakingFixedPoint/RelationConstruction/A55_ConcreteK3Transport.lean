/-
# RelationConstruction.A55_ConcreteK3Transport — concrete Lean witness of noi §11 transport closure

## Purpose

A54 exposed noi's transport-closure ingredients as the two named fields `transportIdx` and
`transport` of `K3GraphCellTransportData`, kept as Lean INPUTS because the underlying
`Middle(·)` / `Z(·)/G` / edge-cell objects have no concrete Lean type in the current
formalization.  Noi's §11 note (verified 2026-07-01) supplies the paper proof.

This file provides the CONCRETE Lean witness that noi's §11 argument really instantiates:
on the `S4/V4` matching-triangle model, the residual acts as the full `S3` on the three K3
edge-cells (§11.2 Lemma 1: `Aut(L(K3)) = Sym(E) ≅ S₃`), and both `transportIdx` and
`transport` are DISCHARGED — not carried.  It is the transport-closure analogue of A49
(cut side) and A50 (ψ3 side): it exhibits a concrete object on which §11's abstract fields
become kernel-checked facts.

## Design

- residual `Q := Perm (Fin 3) = S3` (the §11.2 `Aut(L(K3)) ≅ S₃`);
- direction carrier `D := Fin 3` (the three K3 edge-cells `e₀,e₁,e₂`);
- `M := id`, `transportIdx q := q` (the residual permutes the three edges directly, §11.2);
- `transport : q • Mᵢ = M (transportIdx q i)` DISCHARGED by `rfl`-level `q • i = q i` (the
  standard `Perm` action = §11.4 stabilizer conjugation collapsed on the concrete carrier).

The resulting `K3GraphCellTransportData` has BOTH §11 fields discharged, and its derived
`DirectionFamily` coincides with A50's `s3Family` (the ψ3-side concrete instance) — so the
concrete transport-closure witness and the concrete ψ3 witness are literally the same S3
object, confirming the two sides fit together.

## Ledger seam

Concrete-instance file (A49/A50-style, transport-closure side).  Uses only the standard
`Perm (Fin 3)`-on-`Fin 3` action.  NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`,
NO `native_decide`, NO `True`, NO `Cert.*`.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A54_K3GraphCellTransportClosure
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A50_ConcreteS3DirectionFamily
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Action.End

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace ConcreteK3Transport

open Equiv SimpleGraph K3GraphCellTransport

/-! ### A55.1 : the concrete S3-on-3-edges transport data (both §11 fields discharged). -/

/-- **A55.1 — `s3TransportData`**: the concrete witness of noi §11 transport closure on the
`S4/V4` matching-triangle model.  Residual `S3 = Perm (Fin 3)` acts on the three K3
edge-cells `Fin 3`; `transportIdx q := q` is the explicit §11.2 edge permutation
(`Aut(L(K3)) ≅ S₃`), and `transport` is discharged by the standard `Perm` action
`q • i = q i` (§11.4 stabilizer conjugation on the concrete carrier).  BOTH former
`[△ paper]` fields are now kernel-checked. -/
def s3TransportData : K3GraphCellTransportData (Perm (Fin 3)) (Fin 3) where
  M := id
  inj := Function.injective_id
  transportIdx q := q
  transport _q _i := rfl

@[simp] theorem s3TransportData_M (i : Fin 3) : s3TransportData.M i = i := rfl

@[simp] theorem s3TransportData_transportIdx (q : Perm (Fin 3)) (i : Fin 3) :
    s3TransportData.transportIdx q i = q i := rfl

/-! ### A55.2 : the derived closure + agreement with A50's ψ3-side instance. -/

/-- **A55.2 — `closed` is discharged**: the concrete transport data satisfies A46's
transport-closure primitive with an explicit witness — no carried field.  This is noi §11's
`ResidualTransportClosed` on the concrete `S3` model. -/
theorem s3_closed : ∀ (q : Perm (Fin 3)) (i : Fin 3), ∃ j, q • s3TransportData.M i = s3TransportData.M j :=
  s3TransportData.closed

/-- **A55.2 — the concrete transport data's `DirectionFamily` matches A50's `s3Family`**:
same `M = id`, same underlying `Perm (Fin 3)`-on-`Fin 3` action.  Confirms the §11
transport-closure witness and the A50 ψ3-side witness are the SAME concrete `S3` object,
i.e. the two concrete sides are compatible, not two unrelated models. -/
theorem toDirectionFamily_M_eq_s3Family (i : Fin 3) :
    s3TransportData.toDirectionFamily.M i = ConcreteS3DirectionFamily.s3Family.M i := rfl

/-- **A55.2 — the derived transport index is the permutation itself**: `idx q i = q i`,
matching A50's `s3Family_idx`.  So A46's `.choose`-based `idx` on the concrete transport
data is exactly noi §11.2's explicit edge permutation. -/
theorem idx_eq_perm (q : Perm (Fin 3)) (i : Fin 3) :
    s3TransportData.toDirectionFamily.idx q i = q i :=
  s3TransportData.toDirectionFamily.idx_unique rfl

/-! ### A55.3 : the ψ3 hom is the identity embedding (concrete §11 consequence). -/

/-- **A55.3 — the concrete `ψ3` is the identity embedding** `S3 ↪ Perm (Fin 3)`: on the
concrete transport data, A46's constructed `ψ3` recovers the residual `S3` acting on the
three K3 edges, `ψ3 q = q`.  This is noi §11.8's "the image is the full `S3` action on the
three K3 edges" made concrete. -/
theorem ψ3_eq_id (q : Perm (Fin 3)) :
    s3TransportData.toDirectionFamily.ψ3 q = q :=
  Equiv.ext fun i => by rw [DirectionFamily.ψ3_apply, idx_eq_perm]

end ConcreteK3Transport

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

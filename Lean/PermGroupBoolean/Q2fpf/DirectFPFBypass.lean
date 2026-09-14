/-
# Q2fpf/DirectFPFBypass.lean — transparent direct/recoverable routing interface

This file adds a small, fully transparent interface for routing a group either
through an already-available direct `FPFRepresentable` endpoint or through the
existing recoverable consumer theorem.

The interface is intentionally minimal:

- `DirectFPFBypass G` is just `FPFRepresentable G`
- `Q2fpfRoutingHypothesis G` is `DirectFPFBypass G ∨ RecoverableActiveBaseSelection G`

Primitive and normal direct endpoints are injected by theorem wrappers around
their existing direct consumers; no new compiler proof is introduced here.
-/

import PermGroupBoolean.Q2fpf.Consumer
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.NormalBranchAssembly

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2fpf

/-- Transparent alias for a group that already has a direct FPF endpoint. -/
def DirectFPFBypass {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  FPFRepresentable G

namespace DirectFPFBypass

theorem of_fpfRepresentable
    {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : FPFRepresentable G) :
    DirectFPFBypass G :=
  h

theorem of_primitiveRelation
    {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R : Set (BoolSeq n)}
    (hR : relationStabilizer R = G) :
    DirectFPFBypass G :=
  FPFRepresentable_of_relationStabilizer_eq hR

theorem of_normalBranch
    {k n : ℕ} [NeZero n]
    {targetGroup : Subgroup (Equiv.Perm (Fin (NormalBranchAssemblyArity k n)))}
    (d : NormalBranchAssemblyData k n targetGroup) :
    DirectFPFBypass targetGroup :=
  d.toFPFRepresentable

theorem toFPFRepresentable
    {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : DirectFPFBypass G) :
    FPFRepresentable G := by
  simpa [DirectFPFBypass] using h

end DirectFPFBypass

/-- Transparent mixed routing input: either a direct endpoint has already
produced `FPFRepresentable G`, or a recoverable remainder is available. -/
def Q2fpfRoutingHypothesis {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  DirectFPFBypass G ∨ RecoverableActiveBaseSelection G

namespace Q2fpfRoutingHypothesis

theorem of_direct
    {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : DirectFPFBypass G) :
    Q2fpfRoutingHypothesis G :=
  Or.inl h

theorem of_fpfRepresentable
    {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : FPFRepresentable G) :
    Q2fpfRoutingHypothesis G :=
  Or.inl (DirectFPFBypass.of_fpfRepresentable h)

theorem of_primitiveRelation
    {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R : Set (BoolSeq n)}
    (hR : relationStabilizer R = G) :
    Q2fpfRoutingHypothesis G :=
  Or.inl (DirectFPFBypass.of_primitiveRelation hR)

theorem of_normalBranch
    {k n : ℕ} [NeZero n]
    {targetGroup : Subgroup (Equiv.Perm (Fin (NormalBranchAssemblyArity k n)))}
    (d : NormalBranchAssemblyData k n targetGroup) :
    Q2fpfRoutingHypothesis targetGroup :=
  Or.inl (DirectFPFBypass.of_normalBranch d)

theorem of_recoverable
    {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : RecoverableActiveBaseSelection G) :
    Q2fpfRoutingHypothesis G :=
  Or.inr h

theorem toFPFRepresentable
    {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : Q2fpfRoutingHypothesis G) :
    FPFRepresentable G := by
  rcases h with hDirect | hRecoverable
  · exact DirectFPFBypass.toFPFRepresentable hDirect
  · exact fpfRepresentable_of_recoverableActiveBaseSelection hRecoverable

end Q2fpfRoutingHypothesis

/-- Explicit top-level mixed-route input for the main `Q2fpf` wrapper: every
nontrivial representable group is routed either to a direct endpoint or to a
recoverable remainder. -/
def Q2fpfMixedRoutingHypothesis : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G → Q2fpfRoutingHypothesis G

end PermGroupBoolean.Q2fpf

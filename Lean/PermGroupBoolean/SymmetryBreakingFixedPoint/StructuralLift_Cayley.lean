import PermGroupBoolean.SymmetryBreakingFixedPoint.ConcreteBaseCases_C2
import PermGroupBoolean.SymmetryBreakingFixedPoint.StructuralTransport_Conjugate
import Mathlib.Algebra.Group.End

/-!
# Structural lifts for symmetry-breaking fixed-point representatives

This file records the part of the Cayley/transport bridge that is currently
honest in the `BoolSeq (Fin n)` API: symmetry-breaking fixed-point representability transports across
an actual equivalence of coordinate domains.

The canonical transport implementation lives in
`StructuralTransport_Conjugate`.  The names in `StructuralLift` are retained as
compatibility aliases and wrapper theorems, with their original orientation.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

namespace StructuralLift

/-- Compatibility name for the canonical Boolean-sequence relabeling API. -/
abbrev reindex {n m : ℕ} (e : Fin n ≃ Fin m) (x : BoolSeq n) : BoolSeq m :=
  pushBoolSeq e x

@[simp] theorem reindex_apply {n m : ℕ} (e : Fin n ≃ Fin m)
    (x : BoolSeq n) (j : Fin m) :
    reindex e x j = x (e.symm j) := rfl

@[simp] theorem reindex_symm_reindex {n m : ℕ} (e : Fin n ≃ Fin m)
    (x : BoolSeq n) :
    reindex e.symm (reindex e x) = x :=
  pull_pushBoolSeq e x

@[simp] theorem reindex_reindex_symm {n m : ℕ} (e : Fin n ≃ Fin m)
    (x : BoolSeq m) :
    reindex e (reindex e.symm x) = x :=
  push_pullBoolSeq e x

theorem reindex_rightAct_permCongr {n m : ℕ} (e : Fin n ≃ Fin m)
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (reindex e x).rightAct (e.permCongr σ) =
      reindex e (x.rightAct σ) :=
  (pushBoolSeq_rightAct_permCongr e x σ).symm

theorem reindex_symm_rightAct_permCongr {n m : ℕ} (e : Fin n ≃ Fin m)
    (x : BoolSeq m) (σ : Equiv.Perm (Fin n)) :
    reindex e.symm (x.rightAct (e.permCongr σ)) =
      (reindex e.symm x).rightAct σ :=
  pullBoolSeq_rightAct_permCongr e x σ

/-- Compatibility name for `relabelFunction`. -/
abbrev transportFunction {n m : ℕ} (e : Fin n ≃ Fin m)
    (f : BoolSeq n → BoolSeq n) : BoolSeq m → BoolSeq m :=
  relabelFunction e f

@[simp] theorem transportFunction_reindex {n m : ℕ} (e : Fin n ≃ Fin m)
    (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    transportFunction e f (reindex e x) = reindex e (f x) := by
  change relabelFunction e f (pushBoolSeq e x) = pushBoolSeq e (f x)
  simp [relabelFunction]

/-- Compatibility name for `relabelSubgroup`. -/
abbrev transportSubgroup {n m : ℕ} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) : Subgroup (Equiv.Perm (Fin m)) :=
  relabelSubgroup e G

theorem mem_transportSubgroup_iff {n m : ℕ} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin m)) :
    τ ∈ transportSubgroup e G ↔ (e.permCongrHom).symm τ ∈ G := by
  exact Subgroup.mem_map_equiv

theorem Sym_transportFunction_eq {n m : ℕ} (e : Fin n ≃ Fin m)
    (f : BoolSeq n → BoolSeq n) :
    Sym (transportFunction e f) = transportSubgroup e (Sym f) :=
  Sym_relabelFunction_eq_map_permCongrHom e f

theorem mem_Sym_transportFunction_iff {n m : ℕ} (e : Fin n ≃ Fin m)
    (f : BoolSeq n → BoolSeq n) (τ : Equiv.Perm (Fin m)) :
    τ ∈ Sym (transportFunction e f) ↔
      (e.permCongrHom).symm τ ∈ Sym f := by
  rw [Sym_transportFunction_eq, mem_transportSubgroup_iff]

theorem SymmetryBreakingFixedPointType_transportFunction {n m : ℕ} (e : Fin n ≃ Fin m)
    {f : BoolSeq n → BoolSeq n} (hf : SymmetryBreakingFixedPointType f) :
    SymmetryBreakingFixedPointType (transportFunction e f) :=
  SymmetryBreakingFixedPointType_relabelFunction e hf

/-- Symmetry-breaking fixed-point representability transports across coordinate conjugation. -/
theorem SymmetryBreakingFixedPointRepresentable_transport {n m : ℕ} (e : Fin n ≃ Fin m)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : SymmetryBreakingFixedPointRepresentable G) :
    SymmetryBreakingFixedPointRepresentable (transportSubgroup e G) :=
  SymmetryBreakingFixedPointRepresentable_permCongr e G hG

/-- Convenience form: if `H` is definitionally or propositionally the coordinate
transport of `G`, then `SymmetryBreakingFixedPointRepresentable G` implies `SymmetryBreakingFixedPointRepresentable H`. -/
theorem SymmetryBreakingFixedPointRepresentable_of_domain_equiv {n m : ℕ}
    (e : Fin n ≃ Fin m)
    {G : Subgroup (Equiv.Perm (Fin n))}
    {H : Subgroup (Equiv.Perm (Fin m))}
    (hH : H = transportSubgroup e G)
    (hG : SymmetryBreakingFixedPointRepresentable G) :
    SymmetryBreakingFixedPointRepresentable H :=
  SymmetryBreakingFixedPointRepresentable_of_eq_permCongr_map G H e hH hG

/-- The concrete `C₂` symmetry-breaking fixed-point witness transports to every coordinate-conjugate
copy of `C₂ ≤ Sym(Fin 2)`. -/
theorem SymmetryBreakingFixedPointRepresentable_C_2_transport {m : ℕ}
    (e : Fin 2 ≃ Fin m)
    {H : Subgroup (Equiv.Perm (Fin m))}
    (hH : H = transportSubgroup e C_2_subgroup) :
    SymmetryBreakingFixedPointRepresentable H :=
  SymmetryBreakingFixedPointRepresentable_of_domain_equiv e hH SymmetryBreakingFixedPointRepresentable_C_2

end StructuralLift

end BooleanFixedPointSymmetry

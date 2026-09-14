import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization

/-!
# Identity-insertion SymmetryBreakingFixedPoint terminal compiler

This file isolates only the common final wiring of the Danus identity-insertion
constructions.  A front end must still construct its map and fixed carrier, prove
exact symmetry, identify the fixed set, and establish the profile-specific
nonemptiness and movement facts.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

open BoolSeq

variable {n : Nat}

/-- The transparent certificate shared by identity-insertion terminals.

It deliberately contains no profile counting, recognition, or movement
arguments: those remain obligations of each front end. -/
structure IdentityInsertionSymmetryBreakingFixedPointCert
    (G : Subgroup (Equiv.Perm (Fin n))) where
  map : BoolSeq n → BoolSeq n
  fixedCarrier : Set (BoolSeq n)
  sym_eq : Sym map = G
  fixed_iff : ∀ x, map x = x ↔ x ∈ fixedCarrier
  fixedCarrier_nonempty : fixedCarrier.Nonempty
  fixedCarrier_moved : ∀ x ∈ fixedCarrier,
    ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x

/-- Compile exact symmetry, a nonempty fixed carrier, and pointwise movement into
an actual `SymmetryBreakingFixedPointRepresentable` witness. -/
theorem IdentityInsertionSymmetryBreakingFixedPointCert.compile
    {G : Subgroup (Equiv.Perm (Fin n))}
    (C : IdentityInsertionSymmetryBreakingFixedPointCert G) : SymmetryBreakingFixedPointRepresentable G := by
  refine ⟨C.map, C.sym_eq, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := C.fixedCarrier_nonempty
    exact ⟨x, (C.fixed_iff x).2 hx⟩
  · intro x hx
    have hxCarrier : x ∈ C.fixedCarrier := (C.fixed_iff x).1 hx
    obtain ⟨σ, hσG, hσne, hσmove⟩ := C.fixedCarrier_moved x hxCarrier
    refine ⟨σ, ?_, hσne, hσmove⟩
    rw [C.sym_eq]
    exact hσG

end BooleanFixedPointSymmetry.DanusTransitive

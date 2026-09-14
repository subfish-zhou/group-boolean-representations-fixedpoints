import PermGroupBoolean.SymmetryBreakingFixedPoint.StructuralComposition_Product
import PermGroupBoolean.SymmetryBreakingFixedPoint.StructuralLift_Cayley

/-!
# Structural closure lemmas for symmetry-breaking fixed-point representatives

This file collects small structural closure operations that are useful when
reusing symmetry-breaking fixed-point representatives under alternate subgroup presentations and
block-product relabelings.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

open StructuralProduct

/-- If two subgroup presentations are equal, symmetry-breaking fixed-point representability transports
across that equality. -/
@[simp] theorem SymmetryBreakingFixedPointRepresentable_of_eq {n : ℕ}
    (G G' : Subgroup (Equiv.Perm (Fin n)))
    (h : G = G') (hG : SymmetryBreakingFixedPointRepresentable G) : SymmetryBreakingFixedPointRepresentable G' := by
  exact h ▸ hG

namespace StructuralClosures

variable {m n : ℕ}

/-- The canonical `Fin (m+n) ≃ Fin (n+m)` relabeling swaps block-diagonal
permutations. -/
@[simp] theorem permCongr_finAddFlip_blockDiagPerm
    (σ : Perm m) (τ : Perm n) :
    finAddFlip.permCongr (blockDiagPerm σ τ) = blockDiagPerm τ σ := by
  apply Equiv.ext
  intro k
  refine Fin.addCases (motive := fun k =>
      finAddFlip.permCongr (blockDiagPerm σ τ) k = blockDiagPerm τ σ k)
    (fun j : Fin n => by
      have hflip : (finAddFlip (m := m) (n := n)).symm (Fin.castAdd m j) =
          Fin.natAdd m j := by
        apply (finAddFlip (m := m) (n := n)).injective
        simp
      simp [Equiv.permCongr_apply, hflip])
    (fun i : Fin m => by
      have hflip : (finAddFlip (m := m) (n := n)).symm (Fin.natAdd n i) =
          Fin.castAdd n i := by
        apply (finAddFlip (m := m) (n := n)).injective
        simp
      simp [Equiv.permCongr_apply, hflip])
    k

/-- Transporting a block-diagonal subgroup across the canonical block swap
turns `G × H` into `H × G`. -/
theorem transportSubgroup_finAddFlip_blockDiag
    (G : Subgroup (Perm m)) (H : Subgroup (Perm n)) :
    StructuralLift.transportSubgroup (finAddFlip (m := m) (n := n)) (G.blockDiag H) =
      H.blockDiag G := by
  ext ρ
  constructor
  · intro hρ
    change ρ ∈ (G.blockDiag H).map
      (Equiv.permCongrHom (finAddFlip (m := m) (n := n))).toMonoidHom at hρ
    rcases hρ with ⟨η, hη, hηρ⟩
    rcases (mem_blockDiag_iff G H η).mp hη with ⟨σ, hσ, τ, hτ, rfl⟩
    exact (mem_blockDiag_iff H G ρ).mpr
      ⟨τ, hτ, σ, hσ, by simpa using hηρ.symm⟩
  · intro hρ
    rcases (mem_blockDiag_iff H G ρ).mp hρ with ⟨τ, hτ, σ, hσ, rfl⟩
    change blockDiagPerm τ σ ∈ (G.blockDiag H).map
      (Equiv.permCongrHom (finAddFlip (m := m) (n := n))).toMonoidHom
    refine ⟨blockDiagPerm σ τ, ?_, ?_⟩
    · exact (mem_blockDiag_iff G H (blockDiagPerm σ τ)).mpr
        ⟨σ, hσ, τ, hτ, rfl⟩
    · simp

end StructuralClosures

open StructuralClosures

/-- Product symmetry-breaking fixed-point representability is symmetric under the canonical block-swap
coordinate relabeling. -/
theorem SymmetryBreakingFixedPointRepresentable_product_swap {m n : ℕ}
    (G : Subgroup (Perm m)) (H : Subgroup (Perm n)) :
    SymmetryBreakingFixedPointRepresentable (G.blockDiag H) ↔ SymmetryBreakingFixedPointRepresentable (H.blockDiag G) := by
  constructor
  · intro hGH
    have h := StructuralLift.SymmetryBreakingFixedPointRepresentable_transport
      (finAddFlip (m := m) (n := n)) hGH
    simpa [transportSubgroup_finAddFlip_blockDiag] using h
  · intro hHG
    have h := StructuralLift.SymmetryBreakingFixedPointRepresentable_transport
      (finAddFlip (m := n) (n := m)) hHG
    simpa [transportSubgroup_finAddFlip_blockDiag] using h

end BooleanFixedPointSymmetry

/-
# Q2nono/BridgesLayer5B_UniversalReserveOrDirect.lean

Uniform closure of `ExactReserveOrDirectOrbitalPacket`.

The construction uses the left-regular action of the ambient finite group
`Equiv.Perm (Fin n)` on itself.  For any subgroup `G`, the finite subset
consisting of the elements of `G` has setwise stabilizer exactly `G` under left
multiplication.  Taking this subset as a source-equals-target Hom label gives a
direct orbital cut witness with local window `H = G`.

This avoids a degree-by-degree subgroup classification and introduces no new
axioms.
-/

import PermGroupBoolean.Q2nono.BridgesLayer5B
import Mathlib.Data.Fintype.Perm

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open Q2B2

abbrev LeftRegularPerm (n : ℕ) := Equiv.Perm (Fin n)

/-! ## The left-regular action of the ambient symmetric group on itself -/

/-- The ambient symmetric group acting on itself by left multiplication. -/
def leftRegularBoolAction (n : ℕ) : BoolAction where
  Ω := LeftRegularPerm n
  K0 := LeftRegularPerm n
  smul := fun σ τ => σ * τ
  one_smul := by
    intro τ
    simp
  mul_smul := by
    intro σ τ ρ
    simp [mul_assoc]

/-- The carrier of a subgroup as a finite subset of the left-regular universe. -/
noncomputable def subgroupCarrierBSet {n : ℕ}
    (G : Subgroup (LeftRegularPerm n)) : BSet (leftRegularBoolAction n) := by
  classical
  exact Finset.univ.filter (fun σ => σ ∈ G)

@[simp] theorem mem_subgroupCarrierBSet {n : ℕ}
    (G : Subgroup (LeftRegularPerm n)) (σ : LeftRegularPerm n) :
    σ ∈ subgroupCarrierBSet G ↔ σ ∈ G := by
  classical
  simp [subgroupCarrierBSet]

/-- Under left multiplication, the subgroup carrier is stabilized exactly by
the subgroup itself. -/
theorem leftRegular_smulSet_subgroupCarrier_eq_iff {n : ℕ}
    (G : Subgroup (LeftRegularPerm n)) (σ : LeftRegularPerm n) :
    (leftRegularBoolAction n).smulSet σ (subgroupCarrierBSet G) =
        subgroupCarrierBSet G ↔
      σ ∈ G := by
  change (subgroupCarrierBSet G).image
        (fun ρ : LeftRegularPerm n => σ * ρ) = subgroupCarrierBSet G ↔
      σ ∈ G
  constructor
  · intro hσ
    have hOne : (1 : LeftRegularPerm n) ∈ subgroupCarrierBSet G := by
      simp
    have hImage : σ * (1 : LeftRegularPerm n) ∈
        (subgroupCarrierBSet G).image
          (fun ρ : LeftRegularPerm n => σ * ρ) := by
      exact Finset.mem_image.mpr ⟨1, hOne, rfl⟩
    rw [hσ] at hImage
    have hσG : σ * (1 : LeftRegularPerm n) ∈ G :=
      (mem_subgroupCarrierBSet G (σ * 1)).mp hImage
    simpa using hσG
  · intro hσ
    apply Finset.ext
    intro τ
    constructor
    · intro hτ
      obtain ⟨ρ, hρ, hρτ⟩ := Finset.mem_image.mp hτ
      have hρG : ρ ∈ G := (mem_subgroupCarrierBSet G ρ).mp hρ
      have hτG : τ ∈ G := by
        rw [← hρτ]
        exact G.mul_mem hσ hρG
      exact (mem_subgroupCarrierBSet G τ).mpr hτG
    · intro hτ
      have hτG : τ ∈ G := (mem_subgroupCarrierBSet G τ).mp hτ
      refine Finset.mem_image.mpr ⟨σ⁻¹ * τ, ?_, ?_⟩
      · exact (mem_subgroupCarrierBSet G (σ⁻¹ * τ)).mpr
          (G.mul_mem (G.inv_mem hσ) hτG)
      · simp

/-- The setwise stabilizer of the left-regular carrier of `G` is exactly `G`. -/
theorem leftRegular_stab_subgroupCarrier_eq {n : ℕ}
    (G : Subgroup (LeftRegularPerm n)) :
    (leftRegularBoolAction n).stab (subgroupCarrierBSet G) = G := by
  ext σ
  rw [BoolAction.mem_stab]
  exact leftRegular_smulSet_subgroupCarrier_eq_iff G σ

/-! ## The uniform self-window direct orbital witness -/

/-- The local window `H = G` for the left-regular action. -/
noncomputable def leftRegularSelfLocalData {n : ℕ}
    (G : Subgroup (LeftRegularPerm n)) :
    LocalData (leftRegularBoolAction n) where
  G := G
  H := G
  hGsubH := le_rfl
  normalGinH := by
    intro h hh g hg
    exact G.mul_mem (G.mul_mem hh hg) (G.inv_mem hh)

/-- With `H = G`, there are no residual atoms. -/
theorem leftRegularSelfLocalFactorNormalForm {n : ℕ}
    (G : Subgroup (LeftRegularPerm n)) :
    LocalFactorNormalForm (leftRegularSelfLocalData G) :=
  localFactorNormalForm_of_noResidualAtoms
    (noResidualAtoms_of_H_eq_G (LD := leftRegularSelfLocalData G) rfl)

/-- The source-equals-target label whose support is the subgroup carrier. -/
noncomputable def leftRegularSubgroupCarrierLabel {n : ℕ}
    (G : Subgroup (LeftRegularPerm n)) :
    HomLabel (leftRegularBoolAction n) :=
  ⟨subgroupCarrierBSet G, subgroupCarrierBSet G⟩

/-- The label stabilizer of the subgroup-carrier label is exactly `G`. -/
theorem leftRegularSubgroupCarrierLabel_stab_eq {n : ℕ}
    (G : Subgroup (LeftRegularPerm n)) :
    LabelStab (leftRegularSubgroupCarrierLabel G) = G := by
  unfold LabelStab leftRegularSubgroupCarrierLabel
  rw [leftRegular_stab_subgroupCarrier_eq G, inf_idem]

/-- The self-window is classified by the direct subgroup-carrier label. -/
theorem leftRegularSelfClassification5Way {n : ℕ}
    (G : Subgroup (LeftRegularPerm n)) :
    Classification5Way (leftRegularSelfLocalData G) := by
  left
  exact ⟨{
    route := NaturalGKRoute.gkPrimitive
    beta := leftRegularSubgroupCarrierLabel G
    beta_admissible :=
      admissible_source_eq (leftRegularSelfLocalData G) (subgroupCarrierBSet G)
    beta_cutsToG := by
      unfold CutsToG
      change G ⊓ LabelStab (leftRegularSubgroupCarrierLabel G) = G
      rw [leftRegularSubgroupCarrierLabel_stab_eq G, inf_idem]
  }⟩

/-- Uniform direct-orbital witness for every subgroup of the ambient symmetric
group.  The witness is the left-regular carrier label of the subgroup. -/
theorem directOrbitalCutWitness_leftRegular {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) :
    DirectOrbitalCutWitness G := by
  exact ⟨leftRegularBoolAction n, leftRegularSelfLocalData G,
    leftRegularSelfLocalFactorNormalForm G,
    leftRegularSelfClassification5Way G⟩

/-- **Universal exact-reserve-or-direct-orbital packet.**

The right branch is supplied uniformly by the left-regular carrier label, so no
classification by degree or subgroup type is needed. -/
theorem exactReserveOrDirectOrbital_universal :
    ExactReserveOrDirectOrbitalPacket := by
  intro n _ G _hG_nontrivial _hRep
  exact Or.inr (directOrbitalCutWitness_leftRegular G)

/-- Alias with the packet name first, useful for downstream search. -/
theorem ExactReserveOrDirectOrbitalPacket.universal :
    ExactReserveOrDirectOrbitalPacket :=
  exactReserveOrDirectOrbital_universal

#print axioms leftRegular_stab_subgroupCarrier_eq
#print axioms directOrbitalCutWitness_leftRegular
#print axioms exactReserveOrDirectOrbital_universal

end PermGroupBoolean.Q2nono

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace PermGroupBoolean.Q2fpf

section Generic

variable {Γ : Type*} [Group Γ]

/-- The normal core of `G` relative to `H`, viewed back as a subgroup of the
ambient group `Γ`. This is the image of the normal core of `G.subgroupOf H`
under the subtype inclusion `H →* Γ`. -/
def nonnormalOwnerCore (G H : Subgroup Γ) : Subgroup Γ :=
  ((G.subgroupOf H).normalCore).map H.subtype

/-- The quotient of the owner `H` by the relative normal core of `G`.

This is only group-theoretic quotient data. In particular, it does not assert
that the quotient has a permutation, representability, or FPF interpretation. -/
noncomputable def nonnormalOwnerCoreQuotient (G H : Subgroup Γ) : Type _ :=
  H ⧸ (G.subgroupOf H).normalCore

/-- The ambient relative core lies in `G`. -/
theorem nonnormalOwnerCore_le
    {G H : Subgroup Γ} :
    nonnormalOwnerCore G H ≤ G := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  change y ∈ G.subgroupOf H
  exact Subgroup.normalCore_le (G.subgroupOf H) hy

/-- The ambient relative core lies in its owner `H`. -/
theorem nonnormalOwnerCore_le_owner
    (G H : Subgroup Γ) :
    nonnormalOwnerCore G H ≤ H :=
  Subgroup.map_subtype_le _

/-- The ambient relative core is normal relative to `H`. -/
theorem nonnormalOwnerCore_normal_subgroupOf
    (G H : Subgroup Γ) :
    ((nonnormalOwnerCore G H).subgroupOf H).Normal := by
  apply (Subgroup.normal_subgroupOf_iff (nonnormalOwnerCore_le_owner G H)).mpr
  intro c h hc hh
  rcases hc with ⟨c, hc, rfl⟩
  let hH : H := ⟨h, hh⟩
  refine ⟨hH * c * hH⁻¹,
    (G.subgroupOf H).normalCore_normal.conj_mem c hc hH, ?_⟩
  simp [hH]

/-- If `G` is not normal relative to `H`, its ambient relative core is strictly
contained in `G`. -/
theorem nonnormalOwnerCore_lt_of_not_normal
    {G H : Subgroup Γ}
    (_hGH : G ≤ H)
    (hNonnormal : ¬ (G.subgroupOf H).Normal) :
    nonnormalOwnerCore G H < G := by
  apply lt_of_le_of_ne nonnormalOwnerCore_le
  intro hEq
  have hMap : ((G.subgroupOf H).normalCore).map H.subtype = G := by
    simpa [nonnormalOwnerCore] using hEq
  have hCoreEq : (G.subgroupOf H).normalCore = G.subgroupOf H := by
    apply Subgroup.ext
    intro x
    constructor
    · intro hx
      exact (G.subgroupOf H).normalCore_le hx
    · intro hx
      have hxMap : (x : Γ) ∈ ((G.subgroupOf H).normalCore).map H.subtype := by
        rw [hMap]
        exact hx
      rcases hxMap with ⟨y, hy, hxy⟩
      have hyx : y = x := Subtype.ext hxy
      simpa [hyx] using hy
  haveI : (G.subgroupOf H).Normal := by
    rw [← hCoreEq]
    infer_instance
  exact hNonnormal inferInstance

/-- Strict descent from `G` to its relative normal core, paired with the honest
core quotient. No action or representation is supplied by this package. -/
structure NonnormalOwnerCoreDescent
    (G H : Subgroup Γ) where
  core : Subgroup Γ
  core_eq : core = nonnormalOwnerCore G H
  core_lt : core < G
  core_normal_in_owner : (core.subgroupOf H).Normal
  quotient : Type _
  quotient_eq : quotient = nonnormalOwnerCoreQuotient G H

/-- Package the strict group-theoretic descent associated to a nonnormal owner. -/
noncomputable def mkNonnormalOwnerCoreDescent
    {G H : Subgroup Γ}
    (hGH : G ≤ H)
    (hNonnormal : ¬ (G.subgroupOf H).Normal) :
    NonnormalOwnerCoreDescent G H where
  core := nonnormalOwnerCore G H
  core_eq := rfl
  core_lt := nonnormalOwnerCore_lt_of_not_normal hGH hNonnormal
  core_normal_in_owner := nonnormalOwnerCore_normal_subgroupOf G H
  quotient := nonnormalOwnerCoreQuotient G H
  quotient_eq := rfl

end Generic

end PermGroupBoolean.Q2fpf

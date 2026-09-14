import Mathlib.GroupTheory.QuotientGroup.Basic

namespace PermGroupBoolean

section QuotientMeet

variable {Γ : Type*} [Group Γ]
variable {ι : Sort*}
variable (N : Subgroup Γ) [N.Normal]

/-- Quotient-element membership in an image subgroup is equivalent to having a
representative in the source subgroup. -/
theorem mem_map_mk'_iff_exists {K : Subgroup Γ} {x : Γ ⧸ N} :
    x ∈ K.map (QuotientGroup.mk' N) ↔
      ∃ g ∈ K, QuotientGroup.mk' N g = x :=
  Iff.rfl

/-- If `K` contains the quotient kernel `N`, then membership of a quotient class
in `map (mk' N) K` can be checked on any representative. -/
theorem mk'_mem_map_iff {K : Subgroup Γ} (hNK : N ≤ K) {g : Γ} :
    QuotientGroup.mk' N g ∈ K.map (QuotientGroup.mk' N) ↔ g ∈ K := by
  constructor
  · rintro ⟨k, hkK, hkg⟩
    have hkdivg : k / g ∈ N := (QuotientGroup.eq_iff_div_mem).mp hkg
    have hkdivgK : k / g ∈ K := hNK hkdivg
    have hg_eq : g = (k / g)⁻¹ * k := by
      simp [div_eq_mul_inv, mul_assoc]
    rw [hg_eq]
    exact K.mul_mem (K.inv_mem hkdivgK) hkK
  · intro hgK
    exact Subgroup.mem_map_of_mem (QuotientGroup.mk' N) hgK

/-- Representative-version membership test for the image of an arbitrary
intersection of subgroups containing `N`. -/
theorem mk'_mem_iInf_map_iff (K : ι → Subgroup Γ) (hNK : ∀ i, N ≤ K i) {g : Γ} :
    QuotientGroup.mk' N g ∈ (⨅ i, (K i).map (QuotientGroup.mk' N)) ↔
      g ∈ ⨅ i, K i := by
  rw [Subgroup.mem_iInf, Subgroup.mem_iInf]
  exact forall_congr' fun i => mk'_mem_map_iff (N := N) (hNK i)

/-- Quotienting by a normal subgroup commutes with arbitrary subgroup
intersections, provided every subgroup in the family contains the kernel. -/
theorem map_iInf_mk' (K : ι → Subgroup Γ) (hNK : ∀ i, N ≤ K i) :
    (⨅ i, K i).map (QuotientGroup.mk' N) =
      ⨅ i, (K i).map (QuotientGroup.mk' N) := by
  apply Subgroup.comap_injective (f := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  rw [QuotientGroup.comap_map_mk' N (⨅ i, K i), Subgroup.comap_iInf]
  have hN_iInf : N ≤ ⨅ i, K i := le_iInf hNK
  rw [sup_eq_right.2 hN_iInf]
  have hsup : ∀ i, N ⊔ K i = K i := fun i => sup_eq_right.2 (hNK i)
  simp_rw [QuotientGroup.comap_map_mk', hsup]

/-- Finite named-family corollary of `map_iInf_mk'`, phrased using the subtype
index type attached to a `Finset`. -/
theorem map_iInf_subtype_mk' {α : Type*} (s : Finset α) (K : α → Subgroup Γ)
    (hNK : ∀ a, N ≤ K a) :
    (⨅ a : {a // a ∈ s}, K a.1).map (QuotientGroup.mk' N) =
      ⨅ a : {a // a ∈ s}, (K a.1).map (QuotientGroup.mk' N) := by
  simpa using map_iInf_mk' (N := N) (K := fun a : {a // a ∈ s} => K a.1)
    (fun a => hNK a.1)

end QuotientMeet

end PermGroupBoolean

import PermGroupBoolean.Q2fpf.MapClosure
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

section

variable {Γ : Type*} [Group Γ]
variable {n : ℕ}
variable {ι : Type*} [Fintype ι]

/-- Data for the pure-permutation-owner argument.

An abstract ambient group `Γ` is realized faithfully as permutations of `Fin n`
via `ambient`. Inside `Γ`, a subgroup `G` sits in an owner subgroup `H`, and a
secondary permutation action `ρ : H →* Equiv.Perm ι` has kernel containing
`G`. The key hypothesis is that every `ρ`-kernel element acts trivially on the
ambient bundled `G`-maps, so `MapClosure` forces it back into `G`. -/
structure PurePermutationOwnerData
    (Γ : Type*) [Group Γ] (n : ℕ) (ι : Type*) [Fintype ι] where
  ambient : Γ →* Equiv.Perm (Fin n)
  ambient_injective : Function.Injective ambient
  G : Subgroup Γ
  H : Subgroup Γ
  g_le_h : G ≤ H
  ρ : H →* Equiv.Perm ι
  ambientG_representable : Representable (G.map ambient)
  g_subgroupOf_le_ker : G.subgroupOf H ≤ ρ.ker
  kernel_fixes_all :
    ∀ h : H, h ∈ ρ.ker →
      PermutationKernelFixesAll
        (eval := evalBundledGMaps (G := G.map ambient))
        (ambient h.1)

namespace PurePermutationOwnerData

theorem ambient_mem_map_of_mem_kernel
    (d : PermGroupBoolean.Q2fpf.PurePermutationOwnerData Γ n ι)
    {h : d.H} (hh : h ∈ d.ρ.ker) :
    d.ambient h.1 ∈ d.G.map d.ambient := by
  exact bundledGMaps_kernel_mem_G_of_representable
    (G := d.G.map d.ambient)
    d.ambientG_representable
    (d.kernel_fixes_all h hh)

theorem mem_G_of_mem_kernel
    (d : PermGroupBoolean.Q2fpf.PurePermutationOwnerData Γ n ι)
    {h : d.H} (hh : h ∈ d.ρ.ker) :
    (h : Γ) ∈ d.G := by
  rcases d.ambient_mem_map_of_mem_kernel hh with ⟨g, hgG, hgEq⟩
  exact d.ambient_injective hgEq ▸ hgG

theorem kernel_le_subgroupOf
    (d : PermGroupBoolean.Q2fpf.PurePermutationOwnerData Γ n ι) :
    d.ρ.ker ≤ d.G.subgroupOf d.H := by
  intro h hh
  simpa [Subgroup.mem_subgroupOf] using d.mem_G_of_mem_kernel hh

/-- The owner kernel is exactly `G`, viewed transparently as a subgroup of the
owner subtype `H`. -/
theorem kernel_eq_subgroupOf
    (d : PermGroupBoolean.Q2fpf.PurePermutationOwnerData Γ n ι) :
    d.ρ.ker = d.G.subgroupOf d.H :=
  le_antisymm d.kernel_le_subgroupOf d.g_subgroupOf_le_ker

/-- Transporting the owner kernel back to the ambient group recovers `G`
itself, without hidden coercions. -/
theorem kernel_map_subtype_eq
    (d : PermGroupBoolean.Q2fpf.PurePermutationOwnerData Γ n ι) :
    d.ρ.ker.map d.H.subtype = d.G := by
  calc
    d.ρ.ker.map d.H.subtype = (d.G.subgroupOf d.H).map d.H.subtype := by
      rw [d.kernel_eq_subgroupOf]
    _ = d.G := Subgroup.map_subgroupOf_eq_of_le d.g_le_h

/-- Since kernels are normal, the kernel identification yields relative
normality of `G` inside the owner subgroup `H`. -/
theorem subgroupOf_normal
    (d : PermGroupBoolean.Q2fpf.PurePermutationOwnerData Γ n ι) :
    (d.G.subgroupOf d.H).Normal := by
  rw [← d.kernel_eq_subgroupOf]
  infer_instance

theorem owner_le_normalizer
    (d : PermGroupBoolean.Q2fpf.PurePermutationOwnerData Γ n ι) :
    d.H ≤ Subgroup.normalizer d.G := by
  letI : (d.G.subgroupOf d.H).Normal := d.subgroupOf_normal
  exact Subgroup.le_normalizer_of_normal_subgroupOf d.g_le_h

end PurePermutationOwnerData

end

end PermGroupBoolean.Q2fpf

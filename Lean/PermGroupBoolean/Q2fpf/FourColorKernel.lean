import PermGroupBoolean.Q2fpf.PurePermutationOwner

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

section

variable {Γ : Type*} [Group Γ]
variable {n : ℕ}

/-- Data for the four-color merge-deck kernel endpoint.

This is only a conditional endpoint: callers must supply the ambient faithful
permutation realization on `Fin n`, an overgroup `L ≥ G`, a four-color action
`ρ : L →* Equiv.Perm (Fin 4)`, and the exact fixity hypothesis saying that
every `ρ`-kernel element fixes every bundled `G.map ambient` map. In
particular, this structure does **not** assert that a critical-cover or
merge-deck construction produces the action `ρ`. -/
structure FourColorKernelData
    (Γ : Type*) [Group Γ] (n : ℕ) where
  ambient : Γ →* Equiv.Perm (Fin n)
  ambient_injective : Function.Injective ambient
  G : Subgroup Γ
  L : Subgroup Γ
  g_le_l : G ≤ L
  ρ : L →* Equiv.Perm (Fin 4)
  ambientG_representable : Representable (G.map ambient)
  g_subgroupOf_le_ker : G.subgroupOf L ≤ ρ.ker
  kernel_fixes_all :
    ∀ l : L, l ∈ ρ.ker →
      PermutationKernelFixesAll
        (eval := evalBundledGMaps (G := G.map ambient))
        (ambient l.1)

/-- Semantic alias emphasizing the merge-deck reading of
`FourColorKernelData`. -/
abbrev FourColorMergeDeckData := FourColorKernelData

namespace FourColorKernelData

/-- Forget only the literal `Fin 4` specialization, reusing the general
pure-permutation-owner endpoint verbatim. -/
def toPurePermutationOwnerData
    (d : FourColorKernelData Γ n) :
    PurePermutationOwnerData Γ n (Fin 4) where
  ambient := d.ambient
  ambient_injective := d.ambient_injective
  G := d.G
  H := d.L
  g_le_h := d.g_le_l
  ρ := d.ρ
  ambientG_representable := d.ambientG_representable
  g_subgroupOf_le_ker := d.g_subgroupOf_le_ker
  kernel_fixes_all := d.kernel_fixes_all

theorem ambient_mem_map_of_mem_kernel
    (d : FourColorKernelData Γ n)
    {l : d.L} (hl : l ∈ d.ρ.ker) :
    d.ambient l.1 ∈ d.G.map d.ambient := by
  exact d.toPurePermutationOwnerData.ambient_mem_map_of_mem_kernel hl

theorem mem_G_of_mem_kernel
    (d : FourColorKernelData Γ n)
    {l : d.L} (hl : l ∈ d.ρ.ker) :
    (l : Γ) ∈ d.G := by
  exact d.toPurePermutationOwnerData.mem_G_of_mem_kernel hl

theorem kernel_le_subgroupOf
    (d : FourColorKernelData Γ n) :
    d.ρ.ker ≤ d.G.subgroupOf d.L := by
  exact d.toPurePermutationOwnerData.kernel_le_subgroupOf

/-- The supplied four-color action has kernel exactly `G`, viewed inside the
ambient overgroup subtype `L`. -/
theorem kernel_eq_subgroupOf
    (d : FourColorKernelData Γ n) :
    d.ρ.ker = d.G.subgroupOf d.L := by
  exact d.toPurePermutationOwnerData.kernel_eq_subgroupOf

/-- Transporting the four-color kernel back along the overgroup subtype map
recovers `G` itself. -/
theorem kernel_map_subtype_eq
    (d : FourColorKernelData Γ n) :
    d.ρ.ker.map d.L.subtype = d.G := by
  exact d.toPurePermutationOwnerData.kernel_map_subtype_eq

/-- Relative normality of `G` inside the ambient overgroup `L`, obtained from
the kernel equality for the supplied four-color action. -/
theorem subgroupOf_normal
    (d : FourColorKernelData Γ n) :
    (d.G.subgroupOf d.L).Normal := by
  exact d.toPurePermutationOwnerData.subgroupOf_normal

/-- The ambient overgroup lies in the normalizer of `G`. -/
theorem L_le_normalizer
    (d : FourColorKernelData Γ n) :
    d.L ≤ Subgroup.normalizer d.G := by
  exact d.toPurePermutationOwnerData.owner_le_normalizer

end FourColorKernelData

end

end PermGroupBoolean.Q2fpf

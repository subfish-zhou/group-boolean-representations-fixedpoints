import PermGroupBoolean.Q2fpf.PurePermutationOwner

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

section GaugeReindex

variable {n : ℕ}
variable {F F' : Type*}
variable {eval : F → BoolSeq n → BoolSeq n}
variable (Φ : F ≃ F')
variable {σ : Equiv.Perm (Fin n)}

/-- Reindexing an assignment space along a bijection does not change the
common permutation kernel of the evaluation family. The gauged evaluation is
written explicitly as `eval ∘ Φ.symm`. -/
theorem permutationKernelFixesAll_iff_reindex_equiv :
    PermutationKernelFixesAll (eval := eval) σ ↔
      PermutationKernelFixesAll (eval := eval ∘ Φ.symm) σ := by
  constructor
  · intro h a'
    exact h (Φ.symm a')
  · intro h a
    simpa using h (Φ a)

/-- Subgroup form of `permutationKernelFixesAll_iff_reindex_equiv`. -/
theorem permutationKernel_reindex_equiv_eq :
    permutationKernel (eval := eval ∘ Φ.symm) = permutationKernel (eval := eval) := by
  ext σ
  exact (permutationKernelFixesAll_iff_reindex_equiv
    (eval := eval) (Φ := Φ) (σ := σ)).symm

end GaugeReindex

section

variable {Γ : Type*} [Group Γ]
variable {n : ℕ}
variable {ι : Type*} [Fintype ι]

/-- Data for the gauge-conjugate pure-permutation-owner argument.

We intentionally do **not** extend `PurePermutationOwnerData`: an `extends`
would force the ungauged `kernel_fixes_all` hypothesis to be stored
redundantly, making the gauge field decorative. Here the primitive semantic
assumption is only that each `ρ`-kernel element fixes every **gauged**
assignment, and `toPurePermutationOwnerData` reconstructs the ungauged owner
data from the abstract reindexing equivalence above. -/
structure GaugeConjugatePermutationOwnerData
    (Γ : Type*) [Group Γ] (n : ℕ) (ι : Type*) [Fintype ι] where
  ambient : Γ →* Equiv.Perm (Fin n)
  ambient_injective : Function.Injective ambient
  G : Subgroup Γ
  H : Subgroup Γ
  g_le_h : G ≤ H
  ρ : H →* Equiv.Perm ι
  ambientG_representable : Representable (G.map ambient)
  g_subgroupOf_le_ker : G.subgroupOf H ≤ ρ.ker
  gauge : BundledGMaps (G.map ambient) ≃ BundledGMaps (G.map ambient)
  kernel_fixes_all_gauged :
    ∀ h : H, h ∈ ρ.ker →
      PermutationKernelFixesAll
        (eval := evalBundledGMaps (G := G.map ambient) ∘ gauge.symm)
        (ambient h.1)

namespace GaugeConjugatePermutationOwnerData

/-- The gauged kernel hypothesis implies the original ungauged fix-all
condition by reindexing invariance of `PermutationKernelFixesAll`. -/
theorem kernel_fixes_all
    (d : GaugeConjugatePermutationOwnerData Γ n ι)
    {h : d.H} (hh : h ∈ d.ρ.ker) :
    PermutationKernelFixesAll
      (eval := evalBundledGMaps (G := d.G.map d.ambient))
      (d.ambient h.1) := by
  exact (permutationKernelFixesAll_iff_reindex_equiv
    (eval := evalBundledGMaps (G := d.G.map d.ambient))
    (Φ := d.gauge)
    (σ := d.ambient h.1)).mpr
      (d.kernel_fixes_all_gauged h hh)

/-- Forget the gauge after deriving the ungauged kernel-fixes-all field. -/
def toPurePermutationOwnerData
    (d : GaugeConjugatePermutationOwnerData Γ n ι) :
    PurePermutationOwnerData Γ n ι where
  ambient := d.ambient
  ambient_injective := d.ambient_injective
  G := d.G
  H := d.H
  g_le_h := d.g_le_h
  ρ := d.ρ
  ambientG_representable := d.ambientG_representable
  g_subgroupOf_le_ker := d.g_subgroupOf_le_ker
  kernel_fixes_all := by
    intro h hh
    exact d.kernel_fixes_all hh

theorem ambient_mem_map_of_mem_kernel
    (d : GaugeConjugatePermutationOwnerData Γ n ι)
    {h : d.H} (hh : h ∈ d.ρ.ker) :
    d.ambient h.1 ∈ d.G.map d.ambient := by
  exact d.toPurePermutationOwnerData.ambient_mem_map_of_mem_kernel hh

theorem mem_G_of_mem_kernel
    (d : GaugeConjugatePermutationOwnerData Γ n ι)
    {h : d.H} (hh : h ∈ d.ρ.ker) :
    (h : Γ) ∈ d.G := by
  exact d.toPurePermutationOwnerData.mem_G_of_mem_kernel hh

theorem kernel_le_subgroupOf
    (d : GaugeConjugatePermutationOwnerData Γ n ι) :
    d.ρ.ker ≤ d.G.subgroupOf d.H := by
  exact d.toPurePermutationOwnerData.kernel_le_subgroupOf

/-- The owner kernel is exactly `G`, viewed inside the owner subtype `H`. -/
theorem kernel_eq_subgroupOf
    (d : GaugeConjugatePermutationOwnerData Γ n ι) :
    d.ρ.ker = d.G.subgroupOf d.H := by
  exact d.toPurePermutationOwnerData.kernel_eq_subgroupOf

/-- Mapping the owner kernel back along the owner subtype recovers `G`. -/
theorem kernel_map_subtype_eq
    (d : GaugeConjugatePermutationOwnerData Γ n ι) :
    d.ρ.ker.map d.H.subtype = d.G := by
  exact d.toPurePermutationOwnerData.kernel_map_subtype_eq

/-- Relative normality of `G` in the owner subgroup `H`. -/
theorem subgroupOf_normal
    (d : GaugeConjugatePermutationOwnerData Γ n ι) :
    (d.G.subgroupOf d.H).Normal := by
  exact d.toPurePermutationOwnerData.subgroupOf_normal

/-- The owner subgroup lies in the normalizer of `G`. -/
theorem owner_le_normalizer
    (d : GaugeConjugatePermutationOwnerData Γ n ι) :
    d.H ≤ Subgroup.normalizer d.G := by
  exact d.toPurePermutationOwnerData.owner_le_normalizer

end GaugeConjugatePermutationOwnerData

end

end PermGroupBoolean.Q2fpf

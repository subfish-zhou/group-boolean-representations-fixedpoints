import PermGroupBoolean.Core
import PermGroupBoolean.Q2fpf.NonnormalOwnerCore

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

/-- The common symmetry kernel of all `G`-maps on `BoolSeq n`: the intersection
of the symmetry groups `Sym f` over all `f` with `IsGMap G f`. -/
def mapClosure (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) :=
  sInf {K : Subgroup (Equiv.Perm (Fin n)) |
    ∃ f : BoolSeq n → BoolSeq n, IsGMap G f ∧ Sym f = K}

/-- The map-closure subgroup associated with the group-theoretic
nonnormal-owner core. This is only a transparent data connection: no
representability or FPF descent is asserted. -/
def nonnormalOwnerCoreMapClosure
    (G H : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) :=
  mapClosure (nonnormalOwnerCore G H)

/-- Membership in `mapClosure G` means being a symmetry of every `G`-map. -/
theorem mem_mapClosure_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)} :
    σ ∈ mapClosure G ↔
      ∀ f : BoolSeq n → BoolSeq n, IsGMap G f → σ ∈ Sym f := by
  constructor
  · intro hσ f hf
    exact Subgroup.mem_sInf.mp hσ (Sym f) ⟨f, hf, rfl⟩
  · intro hσ
    apply Subgroup.mem_sInf.mpr
    intro K hK
    rcases hK with ⟨f, hf, hSym⟩
    rw [← hSym]
    exact hσ f hf

/-- Every element of `G` is a symmetry of every `G`-map, hence lies in the
common intersection `mapClosure G`. -/
theorem subgroup_le_mapClosure
    (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≤ mapClosure G := by
  intro σ hσ
  rw [mem_mapClosure_iff]
  intro f hf
  exact IsGMap.le_Sym hf hσ

/-- If `G` is representable, then the common symmetry kernel of all `G`-maps
collapses to `G` itself. The reverse inclusion uses the exact witness
`f` with `Sym f = G`. -/
theorem mapClosure_eq_of_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRep : Representable G) :
    mapClosure G = G := by
  obtain ⟨f, hSym⟩ := hRep
  apply le_antisymm
  · intro σ hσ
    have hf : IsGMap G f := by
      rw [← hSym]
      exact isGMap_Sym f
    have hσSym : σ ∈ Sym f := (mem_mapClosure_iff.mp hσ) f hf
    simpa [hSym] using hσSym
  · exact subgroup_le_mapClosure G

/-- Abstract predicate: `σ` lies in the common symmetry kernel of a function
space `F` interpreted by `eval` if it belongs to `Sym (eval a)` for every
`a : F`. -/
def PermutationKernelFixesAll
    {F : Type*} (eval : F → BoolSeq n → BoolSeq n)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ a : F, σ ∈ Sym (eval a)

/-- Subgroup version of `PermutationKernelFixesAll`. -/
def permutationKernel
    {F : Type*} (eval : F → BoolSeq n → BoolSeq n) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | PermutationKernelFixesAll (eval := eval) σ}
  one_mem' := by
    intro a
    exact (Sym (eval a)).one_mem
  mul_mem' := by
    intro σ τ hσ hτ a
    exact (Sym (eval a)).mul_mem (hσ a) (hτ a)
  inv_mem' := by
    intro σ hσ a
    exact (Sym (eval a)).inv_mem (hσ a)

@[simp] theorem mem_permutationKernel_iff
    {F : Type*} {eval : F → BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ permutationKernel (eval := eval) ↔
      PermutationKernelFixesAll (eval := eval) σ :=
  Iff.rfl

/-- A function space whose evaluation hits every `G`-map yields a common
symmetry kernel contained in `mapClosure G`. -/
theorem permutationKernelFixesAll_mem_mapClosure_of_eval_covers_gMaps
    {G : Subgroup (Equiv.Perm (Fin n))}
    {F : Type*} {eval : F → BoolSeq n → BoolSeq n}
    (hCover : ∀ f : BoolSeq n → BoolSeq n,
      IsGMap G f → ∃ a : F, eval a = f)
    {σ : Equiv.Perm (Fin n)}
    (hσ : PermutationKernelFixesAll (eval := eval) σ) :
    σ ∈ mapClosure G := by
  rw [mem_mapClosure_iff]
  intro f hf
  obtain ⟨a, ha⟩ := hCover f hf
  rw [← ha]
  exact hσ a

/-- Representability kills any common symmetry kernel coming from a function
space whose evaluation covers all `G`-maps. -/
theorem permutationKernelFixesAll_mem_G_of_representable_of_eval_covers_gMaps
    {G : Subgroup (Equiv.Perm (Fin n))}
    {F : Type*} {eval : F → BoolSeq n → BoolSeq n}
    (hRep : Representable G)
    (hCover : ∀ f : BoolSeq n → BoolSeq n,
      IsGMap G f → ∃ a : F, eval a = f)
    {σ : Equiv.Perm (Fin n)}
    (hσ : PermutationKernelFixesAll (eval := eval) σ) :
    σ ∈ G := by
  have hσClosure : σ ∈ mapClosure G :=
    permutationKernelFixesAll_mem_mapClosure_of_eval_covers_gMaps
      (G := G) hCover hσ
  simpa [mapClosure_eq_of_representable hRep] using hσClosure

/-- The space of all Boolean maps on `BoolSeq n`. -/
abbrev AllBooleanMaps (n : ℕ) := BoolSeq n → BoolSeq n

/-- Evaluation on the full function space is just identity. -/
def evalAllBooleanMaps (f : AllBooleanMaps n) : BoolSeq n → BoolSeq n := f

/-- Bundled `G`-maps. -/
abbrev BundledGMaps (G : Subgroup (Equiv.Perm (Fin n))) :=
  {f : BoolSeq n → BoolSeq n // IsGMap G f}

/-- Forget the proof that a bundled map is a `G`-map. -/
def evalBundledGMaps
    {G : Subgroup (Equiv.Perm (Fin n))}
    (f : BundledGMaps G) : BoolSeq n → BoolSeq n :=
  f.1

/-- The bundled `G`-map kernel is exactly `mapClosure G`. -/
theorem bundledGMaps_kernel_eq_mapClosure
    (G : Subgroup (Equiv.Perm (Fin n))) :
    permutationKernel (eval := evalBundledGMaps (G := G)) = mapClosure G := by
  ext σ
  rw [mem_permutationKernel_iff, mem_mapClosure_iff]
  constructor
  · intro hσ f hf
    exact hσ ⟨f, hf⟩
  · intro hσ a
    exact hσ a.1 a.2

/-- If a permutation lies in the common symmetry kernel of all Boolean maps,
then in particular it lies in `G` once `G` has an exact representative. -/
theorem allBooleanMaps_kernel_mem_G_of_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRep : Representable G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : PermutationKernelFixesAll (eval := evalAllBooleanMaps (n := n)) σ) :
    σ ∈ G := by
  exact permutationKernelFixesAll_mem_G_of_representable_of_eval_covers_gMaps
    (G := G) (F := AllBooleanMaps n) (eval := evalAllBooleanMaps (n := n))
    hRep
    (fun f _ => ⟨f, rfl⟩)
    hσ

/-- If a permutation lies in the common symmetry kernel of the bundled
`G`-map space, representability forces it back into `G`. -/
theorem bundledGMaps_kernel_mem_G_of_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRep : Representable G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : PermutationKernelFixesAll (eval := evalBundledGMaps (G := G)) σ) :
    σ ∈ G := by
  exact permutationKernelFixesAll_mem_G_of_representable_of_eval_covers_gMaps
    (G := G) (F := BundledGMaps G) (eval := evalBundledGMaps (G := G))
    hRep
    (fun f hf => ⟨⟨f, hf⟩, rfl⟩)
    hσ

end PermGroupBoolean.Q2fpf

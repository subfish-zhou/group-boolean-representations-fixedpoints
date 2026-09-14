/-
# RegularMultiOrbitCayleyCompiler

An abstract, enumeration-free core of the multi-orbit Cayley compiler.  The
important point is that component preservation is *derived* from an invariant
profile; it is not an assumption.  In the Boolean application the profile is
Hamming weight.
-/

import Mathlib.Data.Set.Image
import Mathlib.GroupTheory.Perm.Basic

namespace PermGroupBoolean.FixedPointFree

variable {Ω ι κ C : Type*}

/-- A family of sets separates coordinates when equality of all membership
profiles forces equality of the coordinates. -/
def SetFamilySeparates (S : κ → Set Ω) : Prop :=
  ∀ x y, (∀ a, x ∈ S a ↔ y ∈ S a) → x = y

/-- Two coordinate permutations agreeing on the images of every member of a
separating family are equal. -/
theorem equiv_eq_of_image_eq_of_setFamilySeparates
    (S : κ → Set Ω) (hS : SetFamilySeparates S)
    (p q : Equiv.Perm Ω) (himage : ∀ a, p '' S a = q '' S a) :
    p = q := by
  have hImageSeparates : SetFamilySeparates (fun a => p '' S a) := by
    intro y z hyz
    apply p.symm.injective
    apply hS
    intro a
    simpa using hyz a
  ext x
  apply hImageSeparates (p x) (q x)
  intro a
  change p x ∈ p '' S a ↔ q x ∈ p '' S a
  constructor
  · intro hp
    have hx : x ∈ S a := by simpa using hp
    rw [himage a]
    exact ⟨x, hx, rfl⟩
  · intro hq
    have hq' : q x ∈ q '' S a := by
      rw [← himage a]
      exact hq
    have hx : x ∈ S a := by simpa using hq'
    exact ⟨x, hx, rfl⟩

/-- Abstract multi-component compiler.

`S i a` is the `a`-th source in component `i`, and `step i` is its Cayley
transition.  `hUnion` says only that the genuine uncoloured edge union is sent
to itself.  Its existential component `j` is then proved to equal `i` using
`profile`; the conclusion is that the ambient coordinate permutation commutes
with every transition. -/
theorem commutes_of_uncoloured_union_of_profile
    (S : ι → κ → Set Ω)
    (step : ι → Equiv.Perm Ω)
    (profile : Set Ω → C) (tag : ι → C)
    (htag : Function.Injective tag)
    (hprofile : ∀ (σ : Equiv.Perm Ω) (X : Set Ω),
      profile (σ '' X) = profile X)
    (hsourceProfile : ∀ i a, profile (S i a) = tag i)
    (hseparates : ∀ i, SetFamilySeparates (S i))
    (σ : Equiv.Perm Ω)
    (hUnion : ∀ i a, ∃ j b,
      σ '' S i a = S j b ∧
      σ '' (step i '' S i a) = step j '' S j b) :
    ∀ i x, σ (step i x) = step i (σ x) := by
  intro i x
  have component_identity : ∀ a, ∃ b,
      σ '' S i a = S i b ∧
      σ '' (step i '' S i a) = step i '' S i b := by
    intro a
    obtain ⟨j, b, hsource, htarget⟩ := hUnion i a
    have htagEq : tag i = tag j := by
      rw [← hsourceProfile i a, ← hprofile σ (S i a), hsource,
        hsourceProfile j b]
    have hij : i = j := htag htagEq
    subst j
    exact ⟨b, hsource, htarget⟩
  have himage : ∀ a,
      (σ.trans (step i)) '' S i a = ((step i).trans σ) '' S i a := by
    intro a
    obtain ⟨b, hsource, htarget⟩ := component_identity a
    have h : step i '' (σ '' S i a) = σ '' (step i '' S i a) := by
      rw [htarget, hsource]
    simpa only [Set.image_image, Equiv.trans_apply] using h
  have heq : σ.trans (step i) = (step i).trans σ :=
    equiv_eq_of_image_eq_of_setFamilySeparates (S i) (hseparates i)
      _ _ himage
  exact (Equiv.congr_fun heq x).symm

end PermGroupBoolean.FixedPointFree

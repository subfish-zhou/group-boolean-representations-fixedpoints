import FPF.Gluing

/-!
# Two invariant parts

Use the singleton rows to name the two parts. An exterior is then
a subset of the other part. A proper subset of that part can be
read by choosing the marked point there and using empty exterior.
-/

open scoped Pointwise
open Equiv

namespace FPF
universe u
variable {V : Type u} {G : Subgroup (Perm V)}

namespace Cut
open Partition Transport

variable (X : Set V) (hn : X.Nonempty) (hp : X ≠ Set.univ)
variable (hi : ∀ g ∈ G, g • X = X)

def side (x : V) : Set V := {y | y ∈ X ↔ x ∈ X}

theorem other (x y : V) (h : y ∉ side X x) : side X y = (side X x)ᶜ := by
  ext z
  simp only [side, Set.mem_ofPred_eq, Set.mem_compl_iff] at *
  grind

include hn hp in
theorem outside (x : V) : ∃ y, y ∉ side X x := by
  by_cases h : x ∈ X
  · obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr hp
    exact ⟨y,fun he => hy (he.mpr h)⟩
  obtain ⟨y,hy⟩ := hn
  exact ⟨y,fun he => h (he.mp hy)⟩

theorem fixed (σ : Perm V) (hs : ∀ y, σ y ∈ X ↔ y ∈ X) (x : V) :
    σ • side X x = side X x ∧ side X (σ x) = side X x := by
  constructor
  · ext z
    obtain ⟨y,rfl⟩ := σ.surjective z
    have h : σ y ∈ σ • side X x ↔ y ∈ side X x := Set.smul_mem_smul_set_iff
    rw [h]
    simp only [side,Set.mem_ofPred_eq,hs]
  · ext
    simp only [side,Set.mem_ofPred_eq,hs]

def parts (X : Set V) (hn : X.Nonempty) (hp : X ≠ Set.univ)
    (hi : ∀ g ∈ G, g • X = X) : Partition G where
  cell := side X
  same x y := by
    constructor
    · intro h
      ext z
      change (z ∈ X ↔ y ∈ X) ↔ (z ∈ X ↔ x ∈ X)
      rw [show y ∈ X ↔ x ∈ X from h]
    · intro h
      rw [← h]
      exact Iff.rfl
  proper x := by
    obtain ⟨y,hy⟩ := outside X hn hp x
    exact fun h => hy (h.symm ▸ Set.mem_univ y)
  stable g hg x := by
    have k := fixed X g (mem_to (hi g hg)) x
    exact k.1.trans k.2.symm

def signal : Signal (parts X hn hp hi) where
  bit _ B := ∃ y, B = {y} ∧ y ∈ X
  zero _ := by simp
  send g hg x B _ := by
    constructor
    · rintro ⟨y,hy,hm⟩
      obtain ⟨z,rfl⟩ := g.surjective y
      apply Exists.intro z
      refine ⟨?_,(mem_to (hi _ hg) z).mp hm⟩
      exact MulAction.injective g (hy.trans (Set.smul_set_singleton (a := g) (b := z)).symm)
    · rintro ⟨y,rfl,hy⟩
      exact ⟨g y,Set.smul_set_singleton,(mem_to (hi _ hg) y).mpr hy⟩
  mark _ y := y ∈ X
  invariant g hg _ y _ := mem_to (hi _ hg) y
  singleton _ _ _ := by simp
  recover σ hm x := by
    have hs (y : V) : σ y ∈ X ↔ y ∈ X := by
      obtain ⟨z,hz⟩ := outside X hn hp y
      exact hm z y (by rintro rfl; exact hz Iff.rfl)
    have k := fixed X σ hs x
    exact k.1.trans k.2.symm

theorem complete : (signal X hn hp hi).Complete := by
  intro σ hm hs read x B hb
  have fixX (y : V) : σ y ∈ X ↔ y ∈ X := by
    obtain ⟨z,hz⟩ := outside X hn hp y
    have hzy : y ∉ side X z := fun h => hz (Iff.symm h)
    have k := hs z {y} (by rintro u hu; rw [Set.mem_singleton_iff] at hu; exact hu.symm ▸ hzy)
    simpa [signal,Set.smul_set_singleton,Perm.smul_def] using k
  have fx := fixed X σ fixX
  have eg (g : Perm V) (hg : g ∈ G) (y : V) :
      g • side X y = side X (σ y) :=
    (fixed X g (mem_to (hi _ hg)) y).1.trans (fx y).2.symm
  have ht : B ⊆ (side X x)ᶜ := fun y hy => hb y hy
  by_cases he : B = (side X x)ᶜ
  · refine ⟨1,G.one_mem,eg _ G.one_mem x,?_⟩
    rw [he,one_smul,Set.smul_set_compl,(fx x).1]
  obtain ⟨y,hy,hy'⟩ := Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨ht,he⟩)
  have hB : B ⊆ side X y := by rw [other X x y hy]; exact ht
  have k := read y ∅ (by rintro _ ⟨⟩) ⟨1,G.one_mem,eg _ G.one_mem y,by simp⟩ B hB hy'
  rw [Set.union_empty] at k
  obtain ⟨g,hg,he',-⟩ := k
  exact ⟨g,hg,eg g hg x,he'⟩

end Cut

theorem marked_of_cut [Finite V] (ih : Smaller.{u} (Nat.card V))
    (X : Set V) (hn : X.Nonempty) (hp : X ≠ Set.univ) (hi : ∀ g ∈ G, g • X = X) :
    Marked G (fun _ y => y ∈ X) :=
  (Cut.signal X hn hp hi).marked ih (Cut.complete X hn hp hi)

end FPF

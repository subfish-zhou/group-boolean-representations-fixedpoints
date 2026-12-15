import NONO.BooleanModel

/-!
# Pointed closure on the actual coordinate set

The closure is the intersection of the symmetries of every equivariant table.
The quantifier over the transporter g is inside both point and state quantifiers.
-/

open scoped Pointwise
open BooleanFixedPointSymmetry BooleanFixedPointSymmetry.SetModel PermGroupBoolean

namespace FPF
variable {V : Type*} {G : Subgroup (Equiv.Perm V)} {σ : Equiv.Perm V}

def Matches (G : Subgroup (Equiv.Perm V)) (σ : Equiv.Perm V) : Prop :=
  ∀ (A : Set V) (x : V), ∃ g ∈ G, σ • A = g • A ∧ σ x = g x

def Closed (G : Subgroup (Equiv.Perm V)) : Prop :=
  ∀ σ : Equiv.Perm V, Matches G σ → σ ∈ G

theorem mem_row_iff (u : Set V → Set V) :
    σ ∈ Aut u ↔ ∀ (A : Set V) (x : V), σ x ∈ u (σ • A) ↔ x ∈ u A := by
  constructor
  · intro h A x
    rw [h A]
    exact Set.smul_mem_smul_set_iff
  · intro h A
    ext z
    obtain ⟨x, rfl⟩ := σ.surjective z
    exact (h A x).trans Set.smul_mem_smul_set_iff.symm

def orbitTable (G : Subgroup (Equiv.Perm V)) (A : Set V) (x : V) (B : Set V) : Set V :=
  {y | ∃ g ∈ G, B = g • A ∧ y = g x}

theorem orbitTable_equivariant (G : Subgroup (Equiv.Perm V)) (A : Set V) (x : V) :
    G ≤ Aut (orbitTable G A x) := by
  intro σ hσ
  rw [mem_row_iff]
  intro B y
  constructor
  · rintro ⟨g, hg, hB, hy⟩
    refine ⟨σ⁻¹ * g, G.mul_mem (G.inv_mem hσ) hg, ?_, ?_⟩
    · rw [mul_smul, ← hB, inv_smul_smul]
    · rw [Equiv.Perm.mul_apply, ← hy]
      exact (σ.symm_apply_apply y).symm
  · rintro ⟨g, hg, rfl, rfl⟩
    exact ⟨σ * g, G.mul_mem hσ hg, (mul_smul _ _ _).symm, rfl⟩

theorem matches_iff_all :
    Matches G σ ↔ ∀ u : Set V → Set V, G ≤ Aut u → σ ∈ Aut u := by
  constructor
  · intro hm u hu
    rw [mem_row_iff]
    intro A x
    obtain ⟨g, hg, ha, hx⟩ := hm A x
    rw [ha, hx]
    exact (mem_row_iff u).mp (hu hg) A x
  · intro h A x
    exact ((mem_row_iff _).mp (h _ (orbitTable_equivariant G A x)) A x).mpr
      ⟨1, G.one_mem, (one_smul _ _).symm, rfl⟩

theorem closed_iff_intersection :
    Closed G ↔ ∃ R : Set (Set V → Set V), ∀ σ, σ ∈ G ↔ ∀ u ∈ R, σ ∈ Aut u := by
  constructor
  · intro h
    refine ⟨{u | G ≤ Aut u}, fun σ => ⟨fun hσ _ hu => hu hσ, ?_⟩⟩
    exact fun p => h σ (matches_iff_all.mpr p)
  · rintro ⟨R, hR⟩ σ hm
    apply (hR σ).mpr
    exact fun u hu => matches_iff_all.mp hm u (fun g hg => (hR g).mp hg u hu)

theorem closed_of_table {u : Set V → Set V} (hu : Aut u = G) : Closed G := by
  intro σ hσ
  have ha := matches_iff_all.mp hσ u hu.ge
  exact hu.le ha

theorem closed_of_representable {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (h : Representable H) : Closed H := by
  obtain ⟨f, hf⟩ := h
  exact closed_of_table ((aut_toSetFunction f).trans hf)

end FPF

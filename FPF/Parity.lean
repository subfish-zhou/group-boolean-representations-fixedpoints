import FPF.Induction
import FPF.Point
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Alternating groups and small degrees

At degree at least four, every pointed subset has an odd stabilizer.
Consequently its orbit under the alternating group is already the full
orbit. At lower degrees we can use a point with trivial stabilizer.
-/

open scoped Pointwise
open Equiv Equiv.Perm

namespace FPF

variable {V : Type*} {G : Subgroup (Perm V)}

theorem binary_top (V : Type*) : Binary (⊤ : Subgroup (Perm V)) :=
  ⟨fun _ _ => False, by simp [KeepsBinary]⟩

section
variable [Fintype V] [DecidableEq V]

private theorem odd_fix (hn : 4 ≤ Fintype.card V) (A : Set V) (x : V) :
    ∃ s : Perm V, sign s = -1 ∧ s • A = A ∧ s x = x := by
  classical
  let m (y : V) : Option Bool := if y = x then none else some (decide (y ∈ A))
  obtain ⟨a,b,hab,h⟩ := Fintype.exists_ne_map_eq_of_card_lt m (by simp; omega)
  have ha : a ≠ x := by
    rintro rfl
    simp [m,Ne.symm hab] at h
  have hb : b ≠ x := by
    rintro rfl
    simp [m,ha] at h
  have he : a ∈ A ↔ b ∈ A := by simpa [m,ha,hb] using h
  refine ⟨swap a b,sign_swap hab,?_,swap_apply_of_ne_of_ne ha.symm hb.symm⟩
  ext y
  obtain ⟨z,rfl⟩ := (swap a b).surjective y
  rw [show swap a b z ∈ swap a b • A ↔ z ∈ A from Set.smul_mem_smul_set_iff]
  by_cases hza : z = a
  · simpa [hza] using he
  by_cases hzb : z = b
  · simpa [hzb] using he.symm
  rw [swap_apply_of_ne_of_ne hza hzb]

theorem alternating_hull (hn : 4 ≤ Fintype.card V) :
    hull (alternatingGroup V) = ⊤ := by
  apply top_unique
  intro σ _ A x
  rcases Int.units_eq_one_or (sign σ) with he | ho
  · exact ⟨σ,mem_alternatingGroup.mpr he,rfl,rfl⟩
  obtain ⟨s,hs,ha,hx⟩ := odd_fix hn A x
  exact ⟨σ*s, mem_alternatingGroup.mpr (by rw [map_mul,ho,hs,Int.units_mul_self]),
    by rw [mul_smul, ha], by rw [Perm.mul_apply, hx]⟩

theorem closed_top_of_alternating (h : alternatingGroup V ≤ G)
    (hn : 4 ≤ Fintype.card V) (hc : Closed G) : G = ⊤ := by
  apply top_unique
  intro σ hσ
  rw [← alternating_hull hn] at hσ
  apply hc
  intro A x
  obtain ⟨g,hg,ha,hx⟩ := hσ A x
  exact ⟨g,h hg,ha,hx⟩

theorem eq_alternating_of_proper (h : alternatingGroup V ≤ G) (hg : G ≠ ⊤) :
    G = alternatingGroup V := by
  refine le_antisymm (fun g hm => mem_alternatingGroup.mpr ?_) h
  by_contra hh
  apply hg
  apply top_unique
  intro σ _
  by_cases hs : sign σ = 1
  · exact h (mem_alternatingGroup.mpr hs)
  have k : σ * g ∈ G := h (mem_alternatingGroup.mpr
    (by rw [map_mul, Int.units_ne_iff_eq_neg.mp hs, Int.units_ne_iff_eq_neg.mp hh,Int.units_mul_self]))
  simpa using G.mul_mem k (G.inv_mem hm)

theorem even_eq_one_of_small_support {g : Perm V}
    (hm : g ∈ alternatingGroup V) (hs : g.support.card ≤ 2) : g = 1 := by
  by_contra hne
  have h₂ := two_le_card_support_of_ne_one hne
  obtain ⟨x,y,hxy,rfl⟩ := card_support_eq_two.mp (le_antisymm hs h₂)
  have hu := mem_alternatingGroup.mp hm
  rw [sign_swap hxy] at hu
  exact (by decide : (-1 : ℤˣ) ≠ 1) hu

theorem binary_alternating_small (hn : Fintype.card V < 4) (a : V) :
    Binary (alternatingGroup V) := by
  apply binary_of_free_point a
  intro g hm hf
  have hlt : g.support.card < Fintype.card V := by
    apply Finset.card_lt_univ_of_notMem (x := a)
    simpa using hf
  exact even_eq_one_of_small_support hm (by omega)

theorem binary_of_alternating (h : alternatingGroup V ≤ G) (hc : Closed G) : Binary G := by
  by_cases hg : G = ⊤
  · rw [hg]
    exact binary_top V
  have hn : Fintype.card V < 4 := lt_of_not_ge fun he => hg (closed_top_of_alternating h he hc)
  cases isEmpty_or_nonempty V with
  | inl hV =>
    exact (hg (top_unique fun σ _ => (Subsingleton.elim (1 : Perm V) σ) ▸ G.one_mem)).elim
  | inr hV =>
    rw [eq_alternating_of_proper h hg]
    exact binary_alternating_small hn hV.some

end
end FPF

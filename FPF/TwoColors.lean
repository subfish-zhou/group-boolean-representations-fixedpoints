import FPF.Primitive
import FPF.CutCount
import FPF.BlockCount
import FPF.Triangle

/-!
# The binary counting theorem, including the unique exception

The argument uses existence in smaller degrees, never the multiplicity
bound in smaller degrees. The only outside premise is the same DVS
classification as in the binary existence theorem.
-/

open scoped Pointwise
open Equiv MulAction

namespace FPF
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Subgroup (Perm V)}

omit [DecidableEq V] in
private theorem top_many (V : Type u) [Finite V] :
    ManyBinary (⊤ : Subgroup (Perm V)) (2 ^ Nat.card V) :=
  manyBinary_of_relation ∅ (by simp)

private theorem primitive_many (dvs : DVS.{u}) (hp : IsPreprimitive G V)
    (hc : Closed G) (hne : ¬ (Fintype.card V = 3 ∧ G = alternatingGroup V)) :
    ManyBinary G (2 ^ Nat.card V) := by
  by_cases h : alternatingGroup V ≤ G
  · by_cases hg : G = ⊤
    · rw [hg]; exact top_many _
    have he := eq_alternating_of_proper h hg
    have hn : Fintype.card V < 4 := lt_of_not_ge fun hl => hg (closed_top_of_alternating h hl hc)
    have h₂ : Fintype.card V ≤ 2 := by
      by_contra h'
      exact hne ⟨by omega,he⟩
    have heq (x y : V) : x = y := by
      let _ := hp
      obtain ⟨g,hg'⟩ := exists_smul_eq G x y
      have hm : (g : Perm V) ∈ alternatingGroup V := he ▸ g.property
      have hid := even_eq_one_of_small_support hm ((Finset.card_le_univ _).trans h₂)
      change (g : Perm V) x = y at hg'
      rwa [hid,Equiv.Perm.one_apply] at hg'
    have _ : Subsingleton V := ⟨heq⟩
    exact (hg (top_unique fun σ _ => (Subsingleton.elim (1 : Perm V) σ) ▸ G.one_mem)).elim
  rcases dvs G hp h with ⟨R,hR⟩ | he
  · exact manyBinary_of_relation R hR
  · exact (listed_iff_exceptional.mp he).many hc

theorem two_colors (dvs : DVS.{u}) (hc : Closed G)
    (hne : ¬ (Fintype.card V = 3 ∧ G = alternatingGroup V)) :
    ManyBinary G (2 ^ Nat.card V) := by
  classical
  have ih : Smaller.{u} (Nat.card V) := fun _ H => tests dvs H
  by_cases h : IsPretransitive G V
  · let _ := h
    by_cases hp : IsPreprimitive G V
    · exact primitive_many dvs hp hc hne
    by_cases hb : ∀ B : Set V, IsBlock G B → IsTrivialBlock B
    · exact (hp {toIsPretransitive := h, isTrivialBlock_of_isBlock := fun {B} => hb B}).elim
    push Not at hb
    obtain ⟨B,hB,hb'⟩ := hb
    have hs := Set.not_subsingleton_iff.mp (show ¬B.Subsingleton from fun a => hb' (Or.inl a))
    have _ : Nonempty V := ⟨hs.nonempty.choose⟩
    obtain ⟨P,hP⟩ := partition_of_block B hB hs (fun a => hb' (Or.inr a))
    exact P.many_of_marked hP hc (P.marked hP ih)
  · have h₀ : ∃ a : V, orbit G a ≠ Set.univ := by
      by_contra! hh
      exact h ⟨fun x y => mem_orbit_iff.mp (show y ∈ orbit G x by rw [hh]; trivial)⟩
    obtain ⟨a,ha⟩ := h₀
    have hi (g : Perm V) (hg : g ∈ G) : g • orbit G a = orbit G a :=
      smul_orbit (⟨g,hg⟩ : G) _
    have hn : (orbit G a).Nonempty := ⟨a,mem_orbit_self a⟩
    exact Cut.many_of_marked hn ha hi hc (marked_of_cut ih (orbit G a) hn ha hi)

open scoped Classical in
theorem binary_count (dvs : DVS.{u}) (hc : Closed G) :
    ManyBinary G (if Fintype.card V = 3 ∧ G = alternatingGroup V then 4 else 2 ^ Nat.card V) := by
  split
  · rename_i h
    rw [h.2]
    exact (Triangle.count h.1 4).mpr le_rfl
  · exact two_colors dvs hc (by assumption)

end FPF

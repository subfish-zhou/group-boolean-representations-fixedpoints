import FPF.Blocks
import FPF.Cut
import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# Reduction to the primitive case

Work with the group preserving the orbits on pointed subsets. Passing
to this closure does not change these orbits. Only the primitive step
of the induction needs an input about closed groups.
-/

open scoped Pointwise
open Equiv MulAction

namespace FPF
universe u

variable {V : Type u} {G : Subgroup (Perm V)}

/-- Closure on the actual positions of a Boolean table. -/
def hull (G : Subgroup (Perm V)) : Subgroup (Perm V) where
  carrier := {σ | Matches G σ}
  one_mem' := fun _ _ => ⟨1,G.one_mem,rfl,rfl⟩
  mul_mem' := by
    intro σ τ hs ht A x
    obtain ⟨g,hg,he,hf⟩ := ht A x
    obtain ⟨k,hk,hu,hv⟩ := hs (τ • A) (τ x)
    exact ⟨k*g,G.mul_mem hk hg, by rw [mul_smul,hu,he,mul_smul],
      by rw [Perm.mul_apply,hv,hf,Perm.mul_apply]⟩
  inv_mem' := by
    intro σ hs A x
    obtain ⟨g,hg,he,hf⟩ := hs (σ⁻¹ • A) (σ⁻¹ x)
    rw [smul_inv_smul] at he
    rw [Perm.inv_def,apply_symm_apply] at hf
    refine ⟨g⁻¹,G.inv_mem hg,?_,?_⟩
    · exact ((eq_inv_smul_iff).mpr he.symm)
    · rw [Perm.inv_def, Perm.inv_def]
      exact (g.eq_symm_apply).mpr hf.symm

theorem le_hull (G : Subgroup (Perm V)) : G ≤ hull G :=
  fun g hg _ _ => ⟨g,hg,rfl,rfl⟩

theorem hull_closed (G : Subgroup (Perm V)) : Closed (hull G) := by
  intro σ hs A x
  obtain ⟨g,hg,he,hf⟩ := hs A x
  obtain ⟨k,hk,hu,hv⟩ := hg A x
  exact ⟨k,hk,he.trans hu,hf.trans hv⟩

theorem tests_of_hull [IsPretransitive G V] (h : Binary (hull G)) : Tests G := by
  classical
  obtain ⟨c,hc⟩ := h
  let b (A : Set V) (x : V) := A ≠ ∅ ∧ c A x
  have keep (σ : Perm V) : KeepsBinary b σ ↔ KeepsBinary c σ := by
    constructor
    · intro hs A x hx
      by_cases he : A = ∅
      · subst A
        obtain ⟨g,hg⟩ := exists_smul_eq G x (σ x)
        change (g : Perm V) x = σ x at hg
        have h₀ := (hc g).mpr (le_hull G g.property) ∅ x hx
        simpa only [Set.smul_set_empty,hg] using h₀
      simpa [b,he] using hs A x hx
    · intro hs A x hx
      exact and_congr (Set.smul_set_eq_empty.not) (hs A x hx)
  refine ⟨b,by simp [b],fun g hg => (keep g).mpr ((hc g).mpr (le_hull G hg)),?_⟩
  intro σ hσ A x _
  have k : Matches G σ := (hc σ).mp ((keep σ).mp hσ)
  obtain ⟨g,hg,he,hf⟩ := k A x
  exact ⟨g,hg,he.symm,hf.symm⟩

theorem primitive_hull [IsPreprimitive G V] : IsPreprimitive (hull G) V where
  exists_smul_eq x y := by
    obtain ⟨g,hg⟩ := exists_smul_eq G x y
    exact ⟨⟨g,le_hull G g.property⟩,hg⟩
  isTrivialBlock_of_isBlock {B} hb := by
    apply IsPreprimitive.isTrivialBlock_of_isBlock (G := G)
    intro g k h
    exact hb (g₁ := ⟨g,le_hull G g.property⟩) (g₂ := ⟨k,le_hull G k.property⟩) h

theorem partition_of_block [IsPretransitive G V]
    (B : Set V)
    (hb : IsBlock G B) (hs : B.Nontrivial) (hp : B ≠ Set.univ) :
    ∃ P : Partition G, ∀ x, ∃ y ∈ P.cell x, y ≠ x := by
  classical
  obtain ⟨a,ha⟩ := hs.nonempty
  let _ : Nonempty V := ⟨a⟩
  choose p h using fun x => exists_smul_eq G a x
  let C (x : V) := p x • B
  have own (x : V) : x ∈ C x := by
    have he : p x • a ∈ p x • B := Set.smul_mem_smul_set_iff.mpr ha
    rw [h x] at he
    exact he
  have same (x : V) (g : G) (hx : x ∈ g • B) : g • B = C x := by
    by_contra hn
    exact Set.disjoint_left.mp (hb hn) hx (own x)
  let P : Partition G := {
    cell := C
    same := fun x y => ⟨fun hy => (same _ (p x) hy).symm,fun he => he ▸ own y⟩
    proper := fun x => Set.smul_set_eq_univ.not.mpr hp
    stable := fun g hg x => by
      let k : G := ⟨g,hg⟩
      change k • (p x • B) = C (k • x)
      rw [← mul_smul]
      apply same
      rw [mul_smul]
      exact Set.smul_mem_smul_set_iff.mpr (own x)
  }
  refine ⟨P,?_⟩
  intro x
  have hm : (C x).Nontrivial := hs.image (f := (p x : Perm V)) (p x).val.injective
  exact hm.exists_ne x

/-- Only a primitive closed action needs to be considered at a given degree. -/
theorem tests_step [Finite V] (ih : Smaller.{u} (Nat.card V))
    (primitive : ∀ H : Subgroup (Perm V), IsPreprimitive H V → Closed H → Binary H) :
    Tests G := by
  classical
  by_cases h : IsPretransitive G V
  · let _ := h
    by_cases hp : IsPreprimitive G V
    · let _ := hp
      exact tests_of_hull (primitive _ primitive_hull (hull_closed G))
    by_cases hb : ∀ B : Set V, IsBlock G B → IsTrivialBlock B
    · exact (hp {toIsPretransitive := h, isTrivialBlock_of_isBlock := fun {B} => hb B}).elim
    push Not at hb
    obtain ⟨B,hB,hb'⟩ := hb
    have hs := Set.not_subsingleton_iff.mp (show ¬B.Subsingleton from fun a => hb' (Or.inl a))
    have _ : Nonempty V := ⟨hs.nonempty.choose⟩
    obtain ⟨P,hP⟩ := partition_of_block B hB hs (fun a => hb' (Or.inr a))
    exact (P.marked hP ih).tests
  · have h₀ : ∃ a : V, orbit G a ≠ Set.univ := by
      by_contra! hh
      exact h ⟨fun x y => mem_orbit_iff.mp (show y ∈ orbit G x by rw [hh]; trivial)⟩
    obtain ⟨a,ha⟩ := h₀
    exact (marked_of_cut ih (orbit G a) ⟨a,mem_orbit_self _⟩ ha
      (fun g hg => smul_orbit (⟨g,hg⟩ : G) _)).tests

/-- A degree induction with a primitive step that is itself allowed to
use all smaller degrees. -/
theorem tests_of_primitive_step [Finite V]
    (primitive : ∀ {X : Type u} [Finite X], Smaller.{u} (Nat.card X) →
      ∀ H : Subgroup (Perm X), IsPreprimitive H X → Closed H → Binary H) :
    Tests G := by
  suffices all : ∀ n, Smaller.{u} n by
    exact all (Nat.card V + 1) (Nat.lt_succ_self _) G
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X inst h H
    exact tests_step (ih _ h) (primitive (ih _ h))

end FPF

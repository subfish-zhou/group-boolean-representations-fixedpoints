/-
Q2 · Adapted from the 6.2astra NONO solution (19 October 2026).
Original problem by Ziyu Zhou. Apache 2.0, see lakefile.lean.
Reorganized imports and proofs for the prescribed-orbit theorem.
-/
import NONO.Boolean
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

open scoped Pointwise
open MulAction

namespace BooleanFixedPointSymmetry
namespace SetModel

variable {V : Type*}

def Aut (f : Set V → Set V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ x, f (σ • x) = σ • f x}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ x
    rw [mul_smul, hσ, hτ, mul_smul]
  inv_mem' := by
    intro σ hσ x
    apply (MulAction.injective σ)
    change σ • f (σ⁻¹ • x) = σ • (σ⁻¹ • f x)
    rw [smul_inv_smul, ← hσ, smul_inv_smul]

def Full (G : Subgroup (Equiv.Perm V)) : Set (Set V) :=
  {x | ∀ σ ∈ G, σ • x = x}

@[simp] theorem mem_aut {f : Set V → Set V} {σ : Equiv.Perm V} :
    σ ∈ Aut f ↔ ∀ x, f (σ • x) = σ • f x := Iff.rfl

@[simp] theorem mem_full {G : Subgroup (Equiv.Perm V)} {x : Set V} :
    x ∈ Full G ↔ ∀ σ ∈ G, σ • x = x := Iff.rfl

theorem full_empty (G : Subgroup (Equiv.Perm V)) : ∅ ∈ Full G := by simp

theorem full_univ (G : Subgroup (Equiv.Perm V)) : Set.univ ∈ Full G := by simp

theorem full_iff_stabilizer {G : Subgroup (Equiv.Perm V)} {x : Set V} :
    x ∈ Full G ↔ stabilizer G x = ⊤ := by
  constructor
  · intro hx
    apply top_unique
    intro g _
    exact hx g g.property
  · intro hx g hg
    exact (show (⟨g, hg⟩ : G) ∈ stabilizer G x by rw [hx]; trivial)

theorem stabilizer_le_image {G : Subgroup (Equiv.Perm V)} {f : Set V → Set V}
    (hf : G ≤ Aut f) (x : Set V) : stabilizer G x ≤ stabilizer G (f x) := by
  intro g hg
  change g • f x = f x
  have hcomm : f (g • x) = g • f x := hf g.property x
  rw [show g • x = x from hg] at hcomm
  exact hcomm.symm

theorem full_image {G : Subgroup (Equiv.Perm V)} {f : Set V → Set V}
    (hf : G ≤ Aut f) {x : Set V} (hx : x ∈ Full G) : f x ∈ Full G := by
  intro σ hσ
  rw [← hf hσ x, hx σ hσ]

theorem full_smul_iff {G : Subgroup (Equiv.Perm V)} {x : Set V}
    {σ : Equiv.Perm V} (hσ : σ ∈ G) : σ • x ∈ Full G ↔ x ∈ Full G := by
  constructor
  · intro hx τ hτ
    have heq : σ • x = x := by
      have := hx σ⁻¹ (G.inv_mem hσ)
      simpa using this.symm
    simpa [heq] using hx τ hτ
  · intro hx
    rwa [hx σ hσ]

theorem aut_iterate {f : Set V → Set V} {σ : Equiv.Perm V}
    (hσ : σ ∈ Aut f) (count : ℕ) (x : Set V) :
    f^[count] (σ • x) = σ • f^[count] x := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply', ih, hσ, Function.iterate_succ_apply']

theorem normalize [Fintype V] [Nonempty V] {G : Subgroup (Equiv.Perm V)}
    {f : Set V → Set V} (hf : Aut f = G) :
    ∃ f₀ : Set V → Set V, Aut f₀ = G ∧
      (∀ x ∈ Full G, f₀ x ≠ x) ∧
      (∀ next : Set V → Set V, (∀ x ∈ Full G, next x = f₀ x) →
        ∀ σ ∈ Aut next, ∀ x ∈ Full G, σ • x = x) ∧
      (∀ x ∉ Full G, f₀ x = f x) := by
  classical
  let A := Full G
  obtain ⟨cycle, hcycle, -⟩ := (Finset.univ : Finset A).exists_cycleOn
  have hcycle' : cycle.IsCycleOn Set.univ := by simpa using hcycle
  have hnontrivial : (Set.univ : Set A).Nontrivial := by
    refine ⟨⟨∅, full_empty G⟩, Set.mem_univ _, ⟨Set.univ, full_univ G⟩,
      Set.mem_univ _, ?_⟩
    intro heq
    have : (∅ : Set V) = Set.univ := congrArg Subtype.val heq
    exact Set.empty_ne_univ this
  let f₀ : Set V → Set V := fun x => if hx : x ∈ A then cycle ⟨x, hx⟩ else f x
  have hinside (x : A) : f₀ x = (cycle x : Set V) := by simp [f₀]
  have houtside (x : Set V) (hx : x ∉ A) : f₀ x = f x := by simp [f₀, hx]
  have hiterate (count : ℕ) (x : A) : f₀^[count] x = ((cycle ^ count) x : Set V) := by
    induction count with
    | zero => rfl
    | succ count ih =>
      rw [Function.iterate_succ_apply', ih, hinside]
      simp [pow_succ']
  have hfullfix (σ : Equiv.Perm V) (hσ : σ ∈ Aut f₀) (x : A) : σ • (x : Set V) = x := by
    obtain ⟨count, hcount⟩ := (hcycle'.2 (Set.mem_univ ⟨∅, full_empty G⟩)
      (Set.mem_univ x)).exists_nat_pow_eq
    have hreach : f₀^[count] ∅ = (x : Set V) := by
      rw [hiterate count ⟨∅, full_empty G⟩, hcount]
    rw [← hreach, ← aut_iterate hσ, Set.smul_set_empty]
  have hpreserve (σ : Equiv.Perm V) (hσ : σ ∈ Aut f₀) (x : Set V) :
      σ • x ∈ A ↔ x ∈ A := by
    constructor
    · intro hx
      have := hfullfix σ⁻¹ ((Aut f₀).inv_mem hσ) ⟨σ • x, hx⟩
      have heq : x = σ • x := by simpa only [inv_smul_smul] using this
      rwa [heq]
    · intro hx
      rwa [hfullfix σ hσ ⟨x, hx⟩]
  refine ⟨f₀, le_antisymm ?_ ?_, ?_, ?_, houtside⟩
  · intro σ hσ
    rw [← hf]
    intro x
    by_cases hx : x ∈ A
    · rw [hfullfix σ hσ ⟨x, hx⟩,
        hfullfix σ hσ ⟨f x, full_image (by rw [hf]) hx⟩]
    · have hsx := (hpreserve σ hσ x).not.mpr hx
      simpa only [houtside x hx, houtside (σ • x) hsx] using hσ x
  · intro σ hσ x
    by_cases hx : x ∈ A
    · rw [hx σ hσ, hinside ⟨x, hx⟩, (cycle ⟨x, hx⟩).property σ hσ]
    · have hsx := (full_smul_iff hσ).not.mpr hx
      rw [houtside x hx, houtside (σ • x) hsx]
      exact (show σ ∈ Aut f by rwa [hf]) x
  · intro x hx heq
    exact hcycle'.apply_ne hnontrivial (Set.mem_univ ⟨x, hx⟩)
      (Subtype.ext ((hinside ⟨x, hx⟩).symm.trans heq))
  · intro next hagree σ hσ x hx
    have hnext (count : ℕ) (y : A) : next^[count] y = ((cycle ^ count) y : Set V) := by
      induction count with
      | zero => rfl
      | succ count ih =>
        rw [Function.iterate_succ_apply', ih, hagree _ ((cycle ^ count) y).property, hinside]
        simp [pow_succ']
    obtain ⟨count, hcount⟩ := (hcycle'.2 (Set.mem_univ ⟨∅, full_empty G⟩)
      (Set.mem_univ ⟨x, hx⟩)).exists_nat_pow_eq
    have hreach : next^[count] ∅ = x := by
      rw [hnext count ⟨∅, full_empty G⟩, hcount]
    rw [← hreach, ← aut_iterate hσ, Set.smul_set_empty]

end SetModel
end BooleanFixedPointSymmetry

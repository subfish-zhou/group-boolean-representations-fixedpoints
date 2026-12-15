/-
Q2 · Adapted from the 6.2astra NONO solution (19 October 2026).
Original problem by Ziyu Zhou. Apache 2.0, see lakefile.lean.
Reorganized imports and proofs for the prescribed-orbit theorem.
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

/-! # Boolean states, coordinate permutations and exact representation -/

namespace PermGroupBoolean

abbrev BoolSeq (n : Nat) := Fin n → Bool

namespace BoolSeq

variable {n : Nat}

/-- The all-zero state. -/
def zero : BoolSeq n := fun _ => false

/-- The all-one state. -/
def one : BoolSeq n := fun _ => true

@[simp] theorem zero_apply (i : Fin n) : (zero : BoolSeq n) i = false := rfl
@[simp] theorem one_apply (i : Fin n) : (one : BoolSeq n) i = true := rfl

/-- Right coordinate action: `(x^σ) i = x (σ i)`. -/
def rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) : BoolSeq n :=
  fun i => x (σ i)

@[simp] theorem rightAct_apply (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    x.rightAct σ i = x (σ i) := rfl

@[simp] theorem rightAct_one_perm (x : BoolSeq n) : x.rightAct 1 = x := rfl

@[simp] theorem rightAct_const_zero (σ : Equiv.Perm (Fin n)) :
    (zero : BoolSeq n).rightAct σ = zero := rfl

@[simp] theorem rightAct_const_one (σ : Equiv.Perm (Fin n)) :
    (one : BoolSeq n).rightAct σ = one := rfl

theorem rightAct_mul (x : BoolSeq n) (σ τ : Equiv.Perm (Fin n)) :
    x.rightAct (σ * τ) = (x.rightAct σ).rightAct τ := rfl

end BoolSeq

/-- Equivariance under the given coordinate subgroup. -/
def IsGMap {n : Nat} (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) : Prop :=
  ∀ σ ∈ G, ∀ x, f (x.rightAct σ) = (f x).rightAct σ

/-- The exact coordinate symmetry group of a Boolean transition function. -/
def Sym {n : Nat} (f : BoolSeq n → BoolSeq n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, f (x.rightAct σ) = (f x).rightAct σ}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro σ τ hσ hτ x
    rw [BoolSeq.rightAct_mul, hτ, hσ, ← BoolSeq.rightAct_mul]
  inv_mem' := by
    intro σ hσ x
    have h := hσ (x.rightAct σ⁻¹)
    rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm] at h
    have hinv := congrArg (fun y => y.rightAct σ⁻¹) h
    simpa only [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
      using hinv.symm

theorem IsGMap.le_Sym {n : Nat} {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f) : G ≤ Sym f :=
  fun σ hσ => hf σ hσ

theorem isGMap_Sym {n : Nat} (f : BoolSeq n → BoolSeq n) : IsGMap (Sym f) f :=
  fun _ hσ => hσ

/-- Exact representability on the original coordinate set. -/
def Representable {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ f : BoolSeq n → BoolSeq n, Sym f = G

end PermGroupBoolean
open PermGroupBoolean

namespace BooleanFixedPointSymmetry

open BoolSeq

variable {n : Nat}

/-- A Boolean transition function is fixed-point-free. -/
def FixedPointFree (f : BoolSeq n → BoolSeq n) : Prop :=
  ∀ x, f x ≠ x

/-- A function has a fixed point and one nonidentity exact symmetry moves all
of its fixed points. -/
def SymmetryBreakingFixedPointType (f : BoolSeq n → BoolSeq n) : Prop :=
  (∃ x, f x = x) ∧
  ∃ σ : Equiv.Perm (Fin n), σ ∈ Sym f ∧ σ ≠ 1 ∧
    ∀ x, f x = x → x.rightAct σ ≠ x

/-- The weaker pointwise condition, where the symmetry may depend on the
fixed point. Kept for statements about arbitrary fixed-point families. -/
def PointwiseSymmetryBreakingFixedPointType (f : BoolSeq n → BoolSeq n) : Prop :=
  (∃ x, f x = x) ∧
  (∀ x, f x = x → ∃ σ : Equiv.Perm (Fin n),
      σ ∈ Sym f ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x)

theorem SymmetryBreakingFixedPointType.to_pointwise
    {f : BoolSeq n → BoolSeq n} (h : SymmetryBreakingFixedPointType f) :
    PointwiseSymmetryBreakingFixedPointType f := by
  rcases h with ⟨hfix, σ, hσ, hne, hmove⟩
  exact ⟨hfix, fun x hx => ⟨σ, hσ, hne, hmove x hx⟩⟩

/-- Points fixed by every element of `G`. -/
def fullyFixed (G : Subgroup (Equiv.Perm (Fin n))) : Set (BoolSeq n) :=
  {x | ∀ σ ∈ G, x.rightAct σ = x}

/-- `G` has an exact fixed-point-free representative. -/
def FixedPointFreeRepresentable (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ f : BoolSeq n → BoolSeq n, Sym f = G ∧ FixedPointFree f

/-- `G` has an exact symmetry-breaking fixed-point representative. -/
def SymmetryBreakingFixedPointRepresentable
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ f : BoolSeq n → BoolSeq n, Sym f = G ∧ SymmetryBreakingFixedPointType f

/-- Representability with the weaker pointwise symmetry-breaking condition. -/
def PointwiseSymmetryBreakingFixedPointRepresentable
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ f : BoolSeq n → BoolSeq n, Sym f = G ∧ PointwiseSymmetryBreakingFixedPointType f

/-- For an exact representative, pointwise symmetry breaking means
nonempty fixed points disjoint from the fully fixed layer. -/
theorem PointwiseSymmetryBreakingFixedPointType_iff_fix_disjoint_fullyFixed
    {f : BoolSeq n → BoolSeq n} {G : Subgroup (Equiv.Perm (Fin n))}
    (hSym : Sym f = G) :
    PointwiseSymmetryBreakingFixedPointType f ↔
      (∃ x, f x = x) ∧ (∀ x, f x = x → x ∉ fullyFixed G) := by
  constructor
  · rintro ⟨hfix, hmove⟩
    refine ⟨hfix, ?_⟩
    intro x hx hxFullyFixed
    obtain ⟨σ, hσSym, _hσNe, hσMove⟩ := hmove x hx
    have hσG : σ ∈ G := by
      rw [← hSym]
      exact hσSym
    exact hσMove (hxFullyFixed σ hσG)
  · rintro ⟨hfix, hOutside⟩
    refine ⟨hfix, ?_⟩
    intro x hx
    have hxNotFullyFixed : x ∉ fullyFixed G := hOutside x hx
    classical
    by_contra hNoMover
    apply hxNotFullyFixed
    intro σ hσG
    have hσSym : σ ∈ Sym f := by
      rw [hSym]
      exact hσG
    by_cases hσOne : σ = 1
    · subst σ
      exact rightAct_one_perm x
    · apply Classical.byContradiction
      intro hσMoves
      exact hNoMover ⟨σ, hσSym, hσOne, hσMoves⟩

end BooleanFixedPointSymmetry

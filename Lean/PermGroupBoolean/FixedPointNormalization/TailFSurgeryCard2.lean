/-
The main implication: |F| = 2 base case

When `fullyFixed G = {0ⁿ, 1ⁿ}` (which holds iff G acts coord-transitively),
the explicit swap `h(0ⁿ) = 1ⁿ`, `h(1ⁿ) = 0ⁿ` discharges the four hypotheses
of `tail_F_surgery_main`. This closes fixed-point normalization theorem for all coord-transitive
representable groups.

Cases II and III are vacuous in this regime: constants `0ⁿ, 1ⁿ` are fixed by
every coordinate permutation, so no σ can act setwise-nontrivially on F or
leak F.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization
import PermGroupBoolean.FixedPointNormalization.TailFSurgery
import PermGroupBoolean.FixedPointNormalization.TailFSurgeryMain

open PermGroupBoolean

namespace BooleanFixedPointSymmetry
namespace TailFSurgery

open BoolSeq

variable {n : Nat}

/-! ## The swap-constants function -/

/-- "Swap constants" function: maps `0ⁿ ↔ 1ⁿ`, fixes every non-constant string. -/
noncomputable def swapH : BoolSeq n → BoolSeq n := by
  classical
  exact fun x =>
    if x = (fun _ => false : BoolSeq n) then (fun _ => true : BoolSeq n)
    else if x = (fun _ => true : BoolSeq n) then (fun _ => false : BoolSeq n)
    else x

theorem swapH_zero : swapH (fun _ => false : BoolSeq n)
                  = (fun _ => true : BoolSeq n) := by
  classical
  unfold swapH
  rw [if_pos rfl]

theorem swapH_one [NeZero n] :
    swapH (fun _ => true : BoolSeq n) = (fun _ => false : BoolSeq n) := by
  classical
  unfold swapH
  -- 1ⁿ ≠ 0ⁿ when n ≥ 1 (NeZero n gives Inhabited (Fin n))
  have hne : (fun _ => true : BoolSeq n) ≠ (fun _ => false : BoolSeq n) := by
    intro h
    -- pick i : Fin n; (fun _ => true) i = true, (fun _ => false) i = false.
    have hi : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have := congrFun h ⟨0, hi⟩
    exact Bool.noConfusion this
  rw [if_neg hne, if_pos rfl]

theorem swapH_other {x : BoolSeq n}
    (h0 : x ≠ (fun _ => false : BoolSeq n))
    (h1 : x ≠ (fun _ => true : BoolSeq n)) : swapH x = x := by
  classical
  unfold swapH
  rw [if_neg h0, if_neg h1]

/-- The all-ones sequence is fully fixed by every G. -/
theorem one_mem_fullyFixed {G : Subgroup (Equiv.Perm (Fin n))} :
    (fun _ => true : BoolSeq n) ∈ fullyFixed G := by
  intro σ _; funext _; rfl

/-! ## Discharge `tail_F_surgery_main` hypotheses for `swapH` -/

/-- `swapH` maps `{0ⁿ, 1ⁿ}` into `{0ⁿ, 1ⁿ}`. -/
theorem swapH_maps_constants_to_constants {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hF : fullyFixed G = ({(fun _ => false), (fun _ => true)} : Set (BoolSeq n))) :
    ∀ x ∈ fullyFixed G, swapH x ∈ fullyFixed G := by
  intro x hxF
  rw [hF] at hxF
  rcases hxF with hx0 | hx1
  · -- x = 0ⁿ → swapH x = 1ⁿ
    rw [hx0, swapH_zero, hF]
    right; rfl
  · -- x = 1ⁿ → swapH x = 0ⁿ
    rw [hx1, swapH_one, hF]
    left; rfl

/-- `swapH` is fixed-point-free on `{0ⁿ, 1ⁿ}`. -/
theorem swapH_fixedPointFree_on_constants {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hF : fullyFixed G = ({(fun _ => false), (fun _ => true)} : Set (BoolSeq n))) :
    ∀ x ∈ fullyFixed G, swapH x ≠ x := by
  intro x hxF
  rw [hF] at hxF
  -- 0ⁿ ≠ 1ⁿ when n ≥ 1
  have hzo : (fun _ => false : BoolSeq n) ≠ (fun _ => true : BoolSeq n) := by
    intro h
    have hi : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have := congrFun h ⟨0, hi⟩
    exact Bool.noConfusion this
  rcases hxF with hx0 | hx1
  · rw [hx0, swapH_zero]; exact hzo.symm
  · rw [hx1, swapH_one]; exact hzo

/-- Every coordinate permutation fixes both constants `0ⁿ` and `1ⁿ`. So for
 `F = {0ⁿ, 1ⁿ}`, every τ that "preserves F setwise" is automatically the
 identity on F. Rigidity therefore holds vacuously. -/
theorem swapH_rigid_on_constants {G : Subgroup (Equiv.Perm (Fin n))}
    (hF : fullyFixed G = ({(fun _ => false), (fun _ => true)} : Set (BoolSeq n))) :
    ∀ τ : Equiv.Perm (Fin n),
      (∀ x ∈ fullyFixed G, x.rightAct τ ∈ fullyFixed G) →
      (∀ x ∈ fullyFixed G, swapH (x.rightAct τ) = (swapH x).rightAct τ) →
      (∀ x ∈ fullyFixed G, x.rightAct τ = x) := by
  intro τ _hsetwise _hcommute x hxF
  rw [hF] at hxF
  rcases hxF with hx0 | hx1
  · rw [hx0]; funext _; rfl
  · rw [hx1]; funext _; rfl

/-- `0ⁿ` reaches every element of `{0ⁿ, 1ⁿ}` by iterating `swapH`. -/
theorem swapH_orbit_covers_constants [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hF : fullyFixed G = ({(fun _ => false), (fun _ => true)} : Set (BoolSeq n))) :
    ∀ y ∈ fullyFixed G,
      ∃ k : ℕ, swapH^[k] (fun _ => false : BoolSeq n) = y := by
  intro y hyF
  rw [hF] at hyF
  rcases hyF with hy0 | hy1
  · exact ⟨0, by simp [hy0]⟩
  · refine ⟨1, ?_⟩
    rw [hy1, Function.iterate_one, swapH_zero]

/-! ## The closure for fixed-point normalization theorem for the |F|=2 (coord-transitive) regime -/

/-- **the main theorem (|F| = 2 case).** If `G` is representable and its
 fully-fixed set equals `{0ⁿ, 1ⁿ}`, then `G` is fixedPointFree- or symmetryBreakingFixedPoint-representable.

 Coord-transitive `G` automatically has `fullyFixed G = {0ⁿ, 1ⁿ}` (since
 coord-orbits collapse to one), so this discharges the main implication for all
 coord-transitive representable groups. -/
theorem tail_F_surgery_card_2
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hRep : Representable G)
    (hF : fullyFixed G = ({(fun _ => false), (fun _ => true)} : Set (BoolSeq n))) :
    FixedPointFreeRepresentable G ∨ SymmetryBreakingFixedPointRepresentable G := by
  apply tail_F_surgery_main (h := swapH) hRep
  · exact swapH_maps_constants_to_constants hF
  · exact swapH_fixedPointFree_on_constants hF
  · exact swapH_rigid_on_constants hF
  · exact swapH_orbit_covers_constants hF

/-- **Sanity / calibration**: applying `tail_F_surgery_card_2` to `C3 ≤ S3` gives
 an alternative derivation of `FixedPointFreeRepresentable C3 ∨ SymmetryBreakingFixedPointRepresentable C3`
 (fixed-point normalization theorem.lean already establishes both disjuncts directly via the explicit fixedPointFree
 and symmetryBreakingFixedPoint witnesses). -/
theorem C3_fixedPointFree_or_symmetryBreakingFixedPoint_representable_via_tail_card_2 :
    FixedPointFreeRepresentable (C3Calibration.C3 : Subgroup (Equiv.Perm (Fin 3))) ∨
    SymmetryBreakingFixedPointRepresentable (C3Calibration.C3 : Subgroup (Equiv.Perm (Fin 3))) := by
  apply tail_F_surgery_card_2
  · exact ⟨fC3_fixedPointFree, Sym_fC3_fixedPointFree_eq_C3⟩
  · exact fullyFixed_C3

end TailFSurgery
end BooleanFixedPointSymmetry

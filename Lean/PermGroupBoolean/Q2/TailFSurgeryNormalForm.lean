/-
Copyright (c) 2026 Ziyu Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Zhou
-/
import PermGroupBoolean.Q2.TailFSurgeryAssemble

/-!
# Representative-relative tail surgery normal form

This file strengthens the group-level answer to Cao--Hsiung Question 2 to a
function-level normalization theorem with the correct quantifier order:

```text
∀ f₀, ∃ f,
  Sym f = Sym f₀ ∧
  f = f₀ outside fullyFixed (Sym f₀) ∧
  f has no fixed point in fullyFixed (Sym f₀) ∧
  (FixedPointFree f ∨ NoNoType f).
```

It does **not** claim that every exact representative is already fixed-point-free
or no-no type.  Instead, it says that every representative admits a local
replacement on the fully-fixed locus, preserving both its exact symmetry group
and all behavior off that locus.
-/

open PermGroupBoolean

namespace BooleanQ2
namespace TailFSurgery

open BoolSeq

variable {n : Nat}

/-- If an exact representative has no fixed point in the locus fully fixed by its
exact symmetry group, then the function itself is either fixed-point-free or
no-no type.  This is the function-level form of the group-level bridge. -/
theorem fixedPointFree_or_noNoType_of_no_fullyFixed_fixed
    {f : BoolSeq n → BoolSeq n}
    (hNoFix : ∀ x ∈ fullyFixed (Sym f), f x ≠ x) :
    FixedPointFree f ∨ NoNoType f := by
  classical
  by_cases hFPF : FixedPointFree f
  · exact Or.inl hFPF
  · right
    have hHasFix : ∃ x, f x = x := by
      unfold FixedPointFree at hFPF
      push_neg at hFPF
      exact hFPF
    refine ⟨hHasFix, ?_⟩
    intro x hx
    have hxNotFullyFixed : x ∉ fullyFixed (Sym f) := by
      intro hxFullyFixed
      exact hNoFix x hxFullyFixed hx
    unfold fullyFixed at hxNotFullyFixed
    simp only [Set.mem_setOf_eq] at hxNotFullyFixed
    push_neg at hxNotFullyFixed
    obtain ⟨σ, hσSym, hσMove⟩ := hxNotFullyFixed
    refine ⟨σ, hσSym, ?_, hσMove⟩
    intro hσOne
    subst σ
    exact hσMove (rightAct_one_perm x)

/-- Abstract representative-relative tail surgery.

Given a specific exact representative `f₀` and a tail map `h` with the four
properties used in the original proof, construct a specific replacement `f`.
The result remembers all information discarded by the old group-level API:
exact symmetry, agreement with `f₀` outside `fullyFixed G`, absence of fixed
points on `fullyFixed G`, and the resulting function-level dichotomy. -/
theorem exists_relative_tail_surgery_of_aux
    {G : Subgroup (Equiv.Perm (Fin n))}
    (f₀ : BoolSeq n → BoolSeq n)
    (hSym₀ : Sym f₀ = G)
    {h : BoolSeq n → BoolSeq n}
    (hh_maps : ∀ x ∈ fullyFixed G, h x ∈ fullyFixed G)
    (hh_fpf : ∀ x ∈ fullyFixed G, h x ≠ x)
    (hh_rigid : ∀ τ : Equiv.Perm (Fin n),
        (∀ x ∈ fullyFixed G, x.rightAct τ ∈ fullyFixed G) →
        (∀ x ∈ fullyFixed G, h (x.rightAct τ) = (h x).rightAct τ) →
        (∀ x ∈ fullyFixed G, x.rightAct τ = x))
    (hh_orbit : ∀ y ∈ fullyFixed G,
        ∃ k : ℕ, h^[k] (fun _ => false : BoolSeq n) = y) :
    ∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      (∀ x, x ∉ fullyFixed G → f x = f₀ x) ∧
      (∀ x, x ∈ fullyFixed G → f x ≠ x) ∧
      (FixedPointFree f ∨ NoNoType f) := by
  have hf₀_isGMap : IsGMap G f₀ := by
    rw [← hSym₀]
    exact isGMap_Sym f₀
  let f := spliceOnF (fullyFixed G) h f₀
  have hf_isGMap : IsGMap G f := spliceOnF_isGMap hf₀_isGMap hh_maps
  have hG_le_Sym : G ≤ Sym f := IsGMap.le_Sym hf_isGMap
  have hSym_le_G : Sym f ≤ G := by
    intro σ hσ_Sym
    by_contra hσ_not_G
    by_cases h_ptwise : ∀ x ∈ fullyFixed G, x.rightAct σ = x
    · obtain ⟨y, hy_break⟩ :=
        case_I_break (h := h) hSym₀ hf₀_isGMap hσ_not_G h_ptwise
      exact hy_break (hσ_Sym y)
    · by_cases h_setwise : ∀ x ∈ fullyFixed G, x.rightAct σ ∈ fullyFixed G
      · push_neg at h_ptwise
        obtain ⟨y, hy_break⟩ :=
          case_II_break (f₀ := f₀) hh_rigid h_setwise h_ptwise
        exact hy_break (hσ_Sym y)
      · push_neg at h_setwise
        obtain ⟨y, hy_break⟩ :=
          case_III_break (f₀ := f₀) hh_maps hh_orbit h_setwise
        exact hy_break (hσ_Sym y)
  have hSym : Sym f = G := le_antisymm hSym_le_G hG_le_Sym
  have hOutside : ∀ x, x ∉ fullyFixed G → f x = f₀ x := by
    intro x hx
    exact spliceOnF_apply_not_mem hx
  have hNoFix : ∀ x, x ∈ fullyFixed G → f x ≠ x :=
    spliceOnF_no_fix_in_F hh_fpf
  have hNoFixSym : ∀ x ∈ fullyFixed (Sym f), f x ≠ x := by
    rw [hSym]
    exact hNoFix
  exact ⟨f, hSym, hOutside, hNoFix,
    fixedPointFree_or_noNoType_of_no_fullyFixed_fixed hNoFixSym⟩

/-- **Representative-relative normal form.**  Every chosen exact representative
`f₀` can be changed only on `fullyFixed G` to a new representative `f` with the
same exact symmetry group and no fully-fixed fixed point. -/
theorem exists_relative_tail_surgery_normal_form
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n]
    (f₀ : BoolSeq n → BoolSeq n)
    (hSym₀ : Sym f₀ = G) :
    ∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      (∀ x, x ∉ fullyFixed G → f x = f₀ x) ∧
      (∀ x, x ∈ fullyFixed G → f x ≠ x) ∧
      (FixedPointFree f ∨ NoNoType f) := by
  by_cases hCard : (fullyFixedFinset G).card = 2
  · have hF := fullyFixed_eq_constants_of_card_2 G hCard
    exact exists_relative_tail_surgery_of_aux f₀ hSym₀
      (swapH_maps_constants_to_constants hF)
      (swapH_fpf_on_constants hF)
      (swapH_rigid_on_constants hF)
      (swapH_orbit_covers_constants hF)
  · have h2 : 2 ≤ (fullyFixedFinset G).card := fullyFixedFinset_card_ge_2 G
    have h3 : 3 ≤ (fullyFixedFinset G).card := by omega
    obtain ⟨h, h_maps, h_fpf, h_rigid, h_orbit⟩ :=
      exists_tail_h_of_card_ge_3 (fullyFixedFinset G)
        (mem_fullyFixedFinset_iff G)
        (zero_in_fullyFixedFinset G) h3
    exact exists_relative_tail_surgery_of_aux f₀ hSym₀
      h_maps h_fpf h_rigid h_orbit

/-- Quantifier-normalized form with no separately named group: every Boolean
self-map has a relative replacement preserving its exact symmetry group and its
behavior off the corresponding fully-fixed locus. -/
theorem exists_relative_tail_surgery_normal_form_for
    [NeZero n] (f₀ : BoolSeq n → BoolSeq n) :
    ∃ f : BoolSeq n → BoolSeq n,
      Sym f = Sym f₀ ∧
      (∀ x, x ∉ fullyFixed (Sym f₀) → f x = f₀ x) ∧
      (∀ x, x ∈ fullyFixed (Sym f₀) → f x ≠ x) ∧
      (FixedPointFree f ∨ NoNoType f) := by
  classical
  letI : Fintype (Sym f₀) := Fintype.ofFinite (Sym f₀)
  exact exists_relative_tail_surgery_normal_form f₀ rfl

/-- Semantic corollary for a third-type representative.  The third-type
hypothesis records that `f₀` itself is neither fixed-point-free nor no-no type;
the conclusion gives the promised local replacement. -/
theorem third_type_has_relative_fpf_or_nono_replacement
    [NeZero n] (f₀ : BoolSeq n → BoolSeq n)
    (_hThird : ThirdType f₀) :
    ∃ f : BoolSeq n → BoolSeq n,
      Sym f = Sym f₀ ∧
      (∀ x, x ∉ fullyFixed (Sym f₀) → f x = f₀ x) ∧
      (∀ x, x ∈ fullyFixed (Sym f₀) → f x ≠ x) ∧
      (FixedPointFree f ∨ NoNoType f) := by
  exact exists_relative_tail_surgery_normal_form_for f₀

/-- The original group-level Q2 theorem is an immediate corollary of the
representative-relative normal form. -/
theorem representable_imp_fpf_or_nono_representable_via_relative_normal_form
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n]
    (hRep : Representable G) :
    FPFRepresentable G ∨ NoNoRepresentable G := by
  obtain ⟨f₀, hSym₀⟩ := hRep
  obtain ⟨f, hSym, _hOutside, _hNoFix, hType⟩ :=
    exists_relative_tail_surgery_normal_form f₀ hSym₀
  rcases hType with hFPF | hNoNo
  · exact Or.inl ⟨f, hSym, hFPF⟩
  · exact Or.inr ⟨f, hSym, hNoNo⟩

end TailFSurgery
end BooleanQ2

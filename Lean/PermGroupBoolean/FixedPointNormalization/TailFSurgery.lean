/-
The main implication via "tail F-surgery" (foundational lemmas)

Deliverables:

 1. `isGMap_image_fullyFixed_subset_fullyFixed` (Lemma 1)
 2. `rightAct_not_mem_fullyFixed_of_not_mem` (Lemma 1.5: Fᶜ is G-invariant)
 3. `spliceOnF` (the F-vs-Fᶜ splice operator)
 4. `spliceOnF_isGMap` (splice respects the G-map property)
 5. `spliceOnF_no_fix_in_F` (if `h` is fixedPointFree on F, splice has no fix in F)

These are the foundational pieces for the tail F-surgery proof of the main implication.
(rigid tail derangement existence, Cases I/II/III, final the main theorem
assembly) is handled in a separate file.

Paper proof:.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization

open PermGroupBoolean

namespace BooleanFixedPointSymmetry
namespace TailFSurgery

open BoolSeq

variable {n : Nat}

/-! ## Lemma 1 — `f₀(F) ⊆ F`

If `f₀ : BoolSeq n → BoolSeq n` is a `G`-map and `x` is fully fixed by `G`,
then `f₀ x` is also fully fixed by `G`. Proof: equivariance gives
`(f₀ x).rightAct σ = f₀ (x.rightAct σ) = f₀ x` for every `σ ∈ G`.
-/

theorem isGMap_image_fullyFixed_subset_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) {x : BoolSeq n} (hx : x ∈ fullyFixed G) :
    f x ∈ fullyFixed G := by
  intro σ hσ
  -- Equivariance: f(x^σ) = (f x)^σ. But x^σ = x. So (f x)^σ = f x.
  have h_eq : f (x.rightAct σ) = (f x).rightAct σ := hf σ hσ x
  have hx_eq : x.rightAct σ = x := hx σ hσ
  rw [hx_eq] at h_eq
  exact h_eq.symm

/-! ## Lemma 1.5 — `Fᶜ` is G-invariant

If `x ∉ fullyFixed G` and `σ ∈ G`, then `x.rightAct σ ∉ fullyFixed G`.
Proof: if it were, then for every `τ ∈ G` we would have
`x.rightAct (σ * τ * σ⁻¹) = x` (using subgroup closure under conjugation and
the right-action group law). Since `σ * τ * σ⁻¹` ranges over `G` as `τ`
does, `x` would be fixed by every element of `G`, contradicting `x ∉ F`.
-/

theorem rightAct_not_mem_fullyFixed_of_not_mem
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hx : x ∉ fullyFixed G) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    x.rightAct σ ∉ fullyFixed G := by
  intro hxσ
  -- hxσ : ∀ τ ∈ G, (x.rightAct σ).rightAct τ = x.rightAct σ
  -- Goal: derive x ∈ fullyFixed G, contradicting hx.
  apply hx
  intro ρ hρ
  -- We want: x.rightAct ρ = x.
  -- Strategy: take τ := σ⁻¹ * ρ * σ ∈ G. Then σ * τ * σ⁻¹ = ρ, but that's not
  -- the direct shape we need. Cleaner: use the τ-instance of hxσ where
  -- τ = σ⁻¹ * ρ * σ. Then (x.rightAct σ).rightAct (σ⁻¹ * ρ * σ) = x.rightAct σ.
  -- LHS = x.rightAct (σ * (σ⁻¹ * ρ * σ)) = x.rightAct (ρ * σ).
  -- RHS = x.rightAct σ. So x.rightAct (ρ * σ) = x.rightAct σ.
  -- = (x.rightAct ρ).rightAct σ via rightAct_mul (oriented the other way:
  -- x.rightAct (ρ * σ) = (x.rightAct ρ).rightAct σ).
  -- And x.rightAct σ = x.rightAct σ. So (x.rightAct ρ).rightAct σ = x.rightAct σ,
  -- i.e. y.rightAct σ = z.rightAct σ with y = x.rightAct ρ, z = x. Applying σ⁻¹
  -- (using rightAct_mul) gives x.rightAct ρ = x.
  set τ : Equiv.Perm (Fin n) := σ⁻¹ * ρ * σ with hτ_def
  have hτG : τ ∈ G := by
    have hσ_inv : σ⁻¹ ∈ G := G.inv_mem hσ
    have : σ⁻¹ * ρ ∈ G := G.mul_mem hσ_inv hρ
    exact G.mul_mem this hσ
  have h_fix : (x.rightAct σ).rightAct τ = x.rightAct σ := hxσ τ hτG
  -- Rewrite LHS using rightAct_mul: (x.rightAct σ).rightAct τ = x.rightAct (σ * τ).
  rw [← rightAct_mul] at h_fix
  -- Now h_fix : x.rightAct (σ * τ) = x.rightAct σ.
  -- σ * τ = σ * (σ⁻¹ * ρ * σ) = ρ * σ.
  have hστ : σ * τ = ρ * σ := by
    simp [hτ_def, mul_assoc, mul_inv_cancel_left]
  rw [hστ, rightAct_mul] at h_fix
  -- h_fix : (x.rightAct ρ).rightAct σ = x.rightAct σ.
  -- Apply σ⁻¹: (x.rightAct ρ).rightAct σ.rightAct σ⁻¹ = x.rightAct σ.rightAct σ⁻¹
  -- = x.rightAct (σ * σ⁻¹) = x.rightAct 1 = x.
  have h_inv : ((x.rightAct ρ).rightAct σ).rightAct σ⁻¹
              = (x.rightAct σ).rightAct σ⁻¹ := by
    rw [h_fix]
  rw [← rightAct_mul, mul_inv_cancel, rightAct_one_perm] at h_inv
  rw [← rightAct_mul, mul_inv_cancel, rightAct_one_perm] at h_inv
  exact h_inv

/-! ## Definition — `spliceOnF`

Splice operator: on a set `F ⊆ BoolSeq n`, use `h` for points in `F` and
`f₀` for points outside `F`. Required `noncomputable` because membership in
an arbitrary `Set` is not decidable; we supply decidability classically via
`Classical.propDecidable` so that the `if`-form is well-typed.
-/

open Classical in
noncomputable def spliceOnF
    (F : Set (BoolSeq n)) (h f₀ : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  fun x => if x ∈ F then h x else f₀ x

theorem spliceOnF_apply_mem
    {F : Set (BoolSeq n)} {h f₀ : BoolSeq n → BoolSeq n}
    {x : BoolSeq n} (hx : x ∈ F) :
    spliceOnF F h f₀ x = h x := by
  unfold spliceOnF
  rw [if_pos hx]

theorem spliceOnF_apply_not_mem
    {F : Set (BoolSeq n)} {h f₀ : BoolSeq n → BoolSeq n}
    {x : BoolSeq n} (hx : x ∉ F) :
    spliceOnF F h f₀ x = f₀ x := by
  unfold spliceOnF
  rw [if_neg hx]

/-! ## Lemma — `spliceOnF` preserves the G-map property

If `f₀` is a `G`-map and `h` maps `fullyFixed G` into `fullyFixed G`, then
the splice `spliceOnF (fullyFixed G) h f₀` is a `G`-map.

Proof splits on `x ∈ fullyFixed G`:

- **In F.** Then `x.rightAct σ = x` (membership in F), so both sides
 reduce to `h x`. We need `h x ∈ F` so that `(h x).rightAct σ = h x` — that
 is the `hh_maps` hypothesis combined with the membership of `h x` in `F`.
- **Not in F.** By Lemma 1.5, `x.rightAct σ ∉ F`. Both sides therefore use
 the `f₀` branch, and equivariance of `f₀` closes the goal.
-/

theorem spliceOnF_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))} {f₀ h : BoolSeq n → BoolSeq n}
    (hf₀ : IsGMap G f₀)
    (hh_maps : ∀ x ∈ fullyFixed G, h x ∈ fullyFixed G) :
    IsGMap G (spliceOnF (fullyFixed G) h f₀) := by
  intro σ hσ x
  by_cases hxF : x ∈ fullyFixed G
  · -- Case x ∈ F.
    have hxσ_eq : x.rightAct σ = x := hxF σ hσ
    have hxσF : x.rightAct σ ∈ fullyFixed G := by
      rw [hxσ_eq]; exact hxF
    rw [spliceOnF_apply_mem hxσF, spliceOnF_apply_mem hxF]
    -- Goal: h (x.rightAct σ) = (h x).rightAct σ.
    -- h x ∈ F by hh_maps, so (h x).rightAct σ = h x. And h (x.rightAct σ) =
    -- h x because x.rightAct σ = x.
    rw [hxσ_eq]
    have hhx_F : h x ∈ fullyFixed G := hh_maps x hxF
    have : (h x).rightAct σ = h x := hhx_F σ hσ
    exact this.symm
  · -- Case x ∉ F.
    have hxσnotF : x.rightAct σ ∉ fullyFixed G :=
      rightAct_not_mem_fullyFixed_of_not_mem hxF hσ
    rw [spliceOnF_apply_not_mem hxσnotF, spliceOnF_apply_not_mem hxF]
    exact hf₀ σ hσ x

/-! ## Lemma — `spliceOnF` has no fixed point in F when `h` is fixedPointFree on F

If `h x ≠ x` for every `x ∈ fullyFixed G`, then the spliced function also has
no fixed point in `fullyFixed G`. Immediate from the definition.
-/

theorem spliceOnF_no_fix_in_F
    {G : Subgroup (Equiv.Perm (Fin n))} {f₀ h : BoolSeq n → BoolSeq n}
    (hh_fixedPointFree_on_F : ∀ x ∈ fullyFixed G, h x ≠ x) :
    ∀ x ∈ fullyFixed G, spliceOnF (fullyFixed G) h f₀ x ≠ x := by
  intro x hxF
  rw [spliceOnF_apply_mem hxF]
  exact hh_fixedPointFree_on_F x hxF

end TailFSurgery
end BooleanFixedPointSymmetry

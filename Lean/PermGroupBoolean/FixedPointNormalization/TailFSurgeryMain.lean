/-
The main implication via "tail F-surgery" (case-split lemmas)

Deliverables:

 1. `rightAct_inv_fixes_of_rightAct_fixes` — σ fixes F ptwise ⇒ σ⁻¹ fixes F ptwise
 2. `rightAct_not_mem_of_fixes_F_ptwise` — σ fixes F ptwise ⇒ σ preserves Fᶜ setwise
 3. `zero_mem_fullyFixed` — 0ⁿ is always in fullyFixed G (constant string is G-fixed)
 4. `case_I_break` — σ ∉ G, σ fixes F ptwise ⇒ ∃ break witness in Fᶜ
 5. `case_II_break` — σ preserves F setwise but not ptwise ⇒ ∃ break witness (in F via h)
 6. `case_III_break` — σ leaks F + h orbit-covers F ⇒ ∃ break witness (in F via P_σ)
 7. `tail_F_surgery_main` — abstract the main theorem: Representable G + h rigid/fixedPointFree/orbit ⇒ FixedPointFreeRepresentable G ∨ SymmetryBreakingFixedPointRepresentable G

Paper proof:
left for a separate file.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization
import PermGroupBoolean.FixedPointNormalization.TailFSurgery

open PermGroupBoolean

namespace BooleanFixedPointSymmetry
namespace TailFSurgery

open BoolSeq

variable {n : Nat}

/-! ## Right-action small lemmas needed for Case I -/

/-- If `σ` fixes `F` pointwise then so does `σ⁻¹`. -/
theorem rightAct_inv_fixes_of_rightAct_fixes
    {F : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ x ∈ F, x.rightAct σ = x) :
    ∀ x ∈ F, x.rightAct σ⁻¹ = x := by
  intro x hx
  have h_eq : x.rightAct σ = x := hσ x hx
  -- (x.rightAct σ).rightAct σ⁻¹ = x.rightAct σ⁻¹ (by rewriting LHS via h_eq)
  -- LHS = x.rightAct (σ * σ⁻¹) = x.rightAct 1 = x.
  have h_compose : (x.rightAct σ).rightAct σ⁻¹ = x.rightAct σ⁻¹ := by rw [h_eq]
  rw [← rightAct_mul, mul_inv_cancel, rightAct_one_perm] at h_compose
  exact h_compose.symm

/-- If `σ` fixes `F` pointwise, it preserves `Fᶜ` setwise. -/
theorem rightAct_not_mem_of_fixes_F_ptwise
    {F : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ x ∈ F, x.rightAct σ = x) {x : BoolSeq n}
    (hx : x ∉ F) : x.rightAct σ ∉ F := by
  intro hxσ_in
  apply hx
  -- We have x.rightAct σ ∈ F. σ⁻¹ also fixes F pointwise (lemma above).
  -- So (x.rightAct σ).rightAct σ⁻¹ = x.rightAct σ (by σ⁻¹ fixing F pointwise on x.rightAct σ).
  -- And (x.rightAct σ).rightAct σ⁻¹ = x.rightAct (σ * σ⁻¹) = x.rightAct 1 = x.
  -- So x = x.rightAct σ ∈ F.
  have h_inv_fix : (x.rightAct σ).rightAct σ⁻¹ = x.rightAct σ :=
    rightAct_inv_fixes_of_rightAct_fixes hσ (x.rightAct σ) hxσ_in
  have h_cancel : (x.rightAct σ).rightAct σ⁻¹ = x := by
    rw [← rightAct_mul, mul_inv_cancel, rightAct_one_perm]
  -- Combine: x = (x.rightAct σ).rightAct σ⁻¹ = x.rightAct σ.
  have hxσ_eq_x : x.rightAct σ = x := h_inv_fix.symm.trans h_cancel
  rw [← hxσ_eq_x]
  exact hxσ_in

/-! ## Zero is always fully fixed -/

/-- The all-zeros sequence `0ⁿ` is fully fixed by every subgroup `G`. -/
theorem zero_mem_fullyFixed {G : Subgroup (Equiv.Perm (Fin n))} :
    (fun _ => false : BoolSeq n) ∈ fullyFixed G := by
  intro σ _
  funext _
  rfl

/-! ## Case I: σ fixes F pointwise -/

/-- **Case I**: σ ∉ G fixes F pointwise. The break witness comes from Sym(f₀) = G
 via a point in `Fᶜ`. Splice agrees with `f₀` on `Fᶜ`, so the witness transfers. -/
theorem case_I_break
    {G : Subgroup (Equiv.Perm (Fin n))} {f₀ h : BoolSeq n → BoolSeq n}
    (hSym₀ : Sym f₀ = G)
    (hf₀_isGMap : IsGMap G f₀)
    {σ : Equiv.Perm (Fin n)} (hσG : σ ∉ G)
    (hσ_fix_F_pt : ∀ x ∈ fullyFixed G, x.rightAct σ = x) :
    ∃ y, spliceOnF (fullyFixed G) h f₀ (y.rightAct σ)
       ≠ (spliceOnF (fullyFixed G) h f₀ y).rightAct σ := by
  -- σ ∉ G = Sym f₀ ⇒ ∃ y violating G-map property of f₀.
  have hσ_not_sym₀ : σ ∉ Sym f₀ := by rw [hSym₀]; exact hσG
  -- Sym f₀ membership unfolds to ∀ x, f₀ (x.rightAct σ) = (f₀ x).rightAct σ.
  have h_not_all : ¬ (∀ x, f₀ (x.rightAct σ) = (f₀ x).rightAct σ) := hσ_not_sym₀
  push_neg at h_not_all
  obtain ⟨y, hy_break⟩ := h_not_all
  -- Claim y ∉ fullyFixed G. Otherwise: y.rightAct σ = y (σ fix F ptwise),
  -- so f₀(y.rightAct σ) = f₀ y. And f₀ y ∈ F (Lemma 1), so (f₀ y).rightAct σ = f₀ y.
  -- Both equal f₀ y, contradicting hy_break.
  have hy_not_F : y ∉ fullyFixed G := by
    intro hy_F
    apply hy_break
    have hyσ_eq : y.rightAct σ = y := hσ_fix_F_pt y hy_F
    have hf₀y_F : f₀ y ∈ fullyFixed G :=
      isGMap_image_fullyFixed_subset_fullyFixed hf₀_isGMap hy_F
    have hf₀yσ_eq : (f₀ y).rightAct σ = f₀ y := hσ_fix_F_pt (f₀ y) hf₀y_F
    rw [hyσ_eq, hf₀yσ_eq]
  -- y.rightAct σ ∉ F by the σ-fix-F-ptwise ⇒ preserves Fᶜ lemma.
  have hyσ_not_F : y.rightAct σ ∉ fullyFixed G :=
    rightAct_not_mem_of_fixes_F_ptwise hσ_fix_F_pt hy_not_F
  -- Both y and y.rightAct σ in Fᶜ ⇒ splice f agrees with f₀ ⇒ same witness.
  refine ⟨y, ?_⟩
  rw [spliceOnF_apply_not_mem hyσ_not_F, spliceOnF_apply_not_mem hy_not_F]
  exact hy_break

/-! ## Case II: σ preserves F setwise but not pointwise -/

/-- **Case II**: σ permutes F nontrivially (setwise preservation + not pointwise fix).
 If σ were in Sym(splice f), σ would commute with h on F. By tail-rigidity of h,
 σ would have to fix F pointwise, contradicting the case hypothesis. -/
theorem case_II_break
    {G : Subgroup (Equiv.Perm (Fin n))} {f₀ h : BoolSeq n → BoolSeq n}
    (hh_rigid : ∀ τ : Equiv.Perm (Fin n),
        (∀ x ∈ fullyFixed G, x.rightAct τ ∈ fullyFixed G) →
        (∀ x ∈ fullyFixed G, h (x.rightAct τ) = (h x).rightAct τ) →
        (∀ x ∈ fullyFixed G, x.rightAct τ = x))
    {σ : Equiv.Perm (Fin n)}
    (hσ_setwise : ∀ x ∈ fullyFixed G, x.rightAct σ ∈ fullyFixed G)
    (hσ_not_ptwise : ∃ x ∈ fullyFixed G, x.rightAct σ ≠ x) :
    ∃ y, spliceOnF (fullyFixed G) h f₀ (y.rightAct σ)
       ≠ (spliceOnF (fullyFixed G) h f₀ y).rightAct σ := by
  by_contra h_no_break
  push_neg at h_no_break
  -- h_no_break : ∀ y, splice f (y.rightAct σ) = (splice f y).rightAct σ
  -- For x ∈ F (and hence x.rightAct σ ∈ F by setwise pres), both sides reduce to
  -- h(x.rightAct σ) = (h x).rightAct σ.
  have h_commute : ∀ x ∈ fullyFixed G, h (x.rightAct σ) = (h x).rightAct σ := by
    intro x hx_F
    have hxσ_F : x.rightAct σ ∈ fullyFixed G := hσ_setwise x hx_F
    have hh_eq := h_no_break x
    rw [spliceOnF_apply_mem hxσ_F, spliceOnF_apply_mem hx_F] at hh_eq
    exact hh_eq
  -- Apply hh_rigid: σ commutes with h on F (h_commute) and preserves F setwise (hσ_setwise)
  -- ⇒ σ fixes F pointwise.
  have h_ptwise : ∀ x ∈ fullyFixed G, x.rightAct σ = x :=
    hh_rigid σ hσ_setwise h_commute
  -- Contradicts hσ_not_ptwise.
  obtain ⟨x₀, hx₀_F, hx₀_break⟩ := hσ_not_ptwise
  exact hx₀_break (h_ptwise x₀ hx₀_F)

/-! ## Case III: σ leaks F -/

/-- **Case III**: σ does not preserve F setwise (leakage). Define
 `P_σ := {p ∈ F : p.rightAct σ ∈ F}`. Then P_σ ⊊ F (by leakage),
 0ⁿ ∈ P_σ (constant strings are fixed by every permutation),
 and h orbit-covers F starting at 0ⁿ. If h(P_σ) ⊆ P_σ then F ⊆ P_σ,
 contradiction. So ∃ p ∈ P_σ with h(p) ∉ P_σ. Then break:
 splice f at p.rightAct σ lands in F (via h) but (splice f p).rightAct σ
 lands outside F (since h(p).rightAct σ ∉ F). -/
theorem case_III_break
    {G : Subgroup (Equiv.Perm (Fin n))} {f₀ h : BoolSeq n → BoolSeq n}
    (hh_maps : ∀ x ∈ fullyFixed G, h x ∈ fullyFixed G)
    (hh_orbit : ∀ y ∈ fullyFixed G,
       ∃ k : ℕ, h^[k] (fun _ => false : BoolSeq n) = y)
    {σ : Equiv.Perm (Fin n)}
    (hσ_leak : ∃ x ∈ fullyFixed G, x.rightAct σ ∉ fullyFixed G) :
    ∃ y, spliceOnF (fullyFixed G) h f₀ (y.rightAct σ)
       ≠ (spliceOnF (fullyFixed G) h f₀ y).rightAct σ := by
  -- Define P_σ.
  set Pσ : Set (BoolSeq n) :=
    { p | p ∈ fullyFixed G ∧ p.rightAct σ ∈ fullyFixed G } with hPσ_def
  -- 0ⁿ ∈ P_σ.
  have h_zero_F : (fun _ => false : BoolSeq n) ∈ fullyFixed G := zero_mem_fullyFixed
  have h_zero_rightAct : BoolSeq.rightAct (fun _ => false : BoolSeq n) σ
                        = (fun _ => false : BoolSeq n) := by funext _; rfl
  have h_zero_Pσ : (fun _ => false : BoolSeq n) ∈ Pσ := by
    refine ⟨h_zero_F, ?_⟩
    rw [h_zero_rightAct]; exact h_zero_F
  -- Leakage gives a point in F \ P_σ.
  obtain ⟨x_leak, hx_leak_F, hx_leak_not_F⟩ := hσ_leak
  have hx_leak_not_Pσ : x_leak ∉ Pσ := by
    intro hx_leak_in_Pσ
    exact hx_leak_not_F hx_leak_in_Pσ.2
  -- (Step 3) ∃ p ∈ P_σ with h(p) ∉ P_σ.
  have h_exists_p : ∃ p, p ∈ Pσ ∧ h p ∉ Pσ := by
    by_contra h_no_p
    push_neg at h_no_p
    -- h_no_p : ∀ p, p ∈ Pσ → h p ∈ Pσ. So P_σ is h-forward invariant.
    have h_iter_Pσ : ∀ k : ℕ, h^[k] (fun _ => false : BoolSeq n) ∈ Pσ := by
      intro k
      induction k with
      | zero => exact h_zero_Pσ
      | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply]
        exact h_no_p _ ih
    -- For x_leak ∈ F, ∃ k, h^[k] 0 = x_leak (by orbit-covering).
    obtain ⟨k, hk_eq⟩ := hh_orbit x_leak hx_leak_F
    have hx_leak_in_Pσ : x_leak ∈ Pσ := by rw [← hk_eq]; exact h_iter_Pσ k
    exact hx_leak_not_Pσ hx_leak_in_Pσ
  obtain ⟨p, hp_Pσ, hhp_not_Pσ⟩ := h_exists_p
  obtain ⟨hp_F, hpσ_F⟩ := hp_Pσ
  -- h(p) ∈ F by hh_maps; h(p) ∉ P_σ means (h p).rightAct σ ∉ F.
  have hhp_F : h p ∈ fullyFixed G := hh_maps p hp_F
  have hhp_σ_not_F : (h p).rightAct σ ∉ fullyFixed G := by
    intro h_in
    exact hhp_not_Pσ ⟨hhp_F, h_in⟩
  -- Build the break witness at y := p.
  refine ⟨p, ?_⟩
  rw [spliceOnF_apply_mem hpσ_F, spliceOnF_apply_mem hp_F]
  -- Goal: h (p.rightAct σ) ≠ (h p).rightAct σ.
  -- LHS = h(p.rightAct σ) ∈ F (by hh_maps applied to p.rightAct σ ∈ F).
  -- RHS = (h p).rightAct σ ∉ F.
  -- F vs Fᶜ disjoint ⇒ ≠.
  intro h_eq
  have h_lhs_F : h (p.rightAct σ) ∈ fullyFixed G := hh_maps _ hpσ_F
  rw [h_eq] at h_lhs_F
  exact hhp_σ_not_F h_lhs_F

/-! ## Main theorem (abstract form) — the main implication via tail F-surgery

The abstract main theorem: given the right h on F (fixedPointFree, tail-rigid, orbit-covering)
and any exact representative f₀, the spliced f exhibits G as not a fixed-point normalization theorem separator.

A later file will construct an explicit h satisfying the four hypotheses for any
representable G.
-/

theorem tail_F_surgery_main
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRep : Representable G)
    {h : BoolSeq n → BoolSeq n}
    (hh_maps : ∀ x ∈ fullyFixed G, h x ∈ fullyFixed G)
    (hh_fixedPointFree  : ∀ x ∈ fullyFixed G, h x ≠ x)
    (hh_rigid : ∀ τ : Equiv.Perm (Fin n),
        (∀ x ∈ fullyFixed G, x.rightAct τ ∈ fullyFixed G) →
        (∀ x ∈ fullyFixed G, h (x.rightAct τ) = (h x).rightAct τ) →
        (∀ x ∈ fullyFixed G, x.rightAct τ = x))
    (hh_orbit : ∀ y ∈ fullyFixed G,
        ∃ k : ℕ, h^[k] (fun _ => false : BoolSeq n) = y) :
    FixedPointFreeRepresentable G ∨ SymmetryBreakingFixedPointRepresentable G := by
  obtain ⟨f₀, hSym₀⟩ := hRep
  -- f₀ is a G-map (since Sym f₀ = G, isGMap_Sym gives IsGMap (Sym f₀) f₀).
  have hf₀_isGMap : IsGMap G f₀ := by rw [← hSym₀]; exact isGMap_Sym f₀
  -- Build the spliced f.
  let f := spliceOnF (fullyFixed G) h f₀
  have hf_isGMap : IsGMap G f := spliceOnF_isGMap hf₀_isGMap hh_maps
  -- G ≤ Sym f.
  have hG_le_Sym : G ≤ Sym f := IsGMap.le_Sym hf_isGMap
  -- Sym f ≤ G via Cases I/II/III.
  have hSym_le_G : Sym f ≤ G := by
    intro σ hσ_Sym
    by_contra hσ_not_G
    by_cases h_ptwise : ∀ x ∈ fullyFixed G, x.rightAct σ = x
    · -- Case I.
      obtain ⟨y, hy_break⟩ :=
        case_I_break (h := h) hSym₀ hf₀_isGMap hσ_not_G h_ptwise
      exact hy_break (hσ_Sym y)
    · -- σ does not fix F pointwise.
      by_cases h_setwise : ∀ x ∈ fullyFixed G, x.rightAct σ ∈ fullyFixed G
      · -- Case II: σ preserves F setwise but not pointwise.
        push_neg at h_ptwise
        obtain ⟨y, hy_break⟩ :=
          case_II_break (f₀ := f₀) hh_rigid h_setwise h_ptwise
        exact hy_break (hσ_Sym y)
      · -- Case III: σ leaks F.
        push_neg at h_setwise
        obtain ⟨y, hy_break⟩ :=
          case_III_break (f₀ := f₀) hh_maps hh_orbit h_setwise
        exact hy_break (hσ_Sym y)
  -- Sym f = G.
  have hSym_eq : Sym f = G := le_antisymm hSym_le_G hG_le_Sym
  -- f has no fixed point in fullyFixed G.
  have h_no_fix_F : ∀ x ∈ fullyFixed G, f x ≠ x := spliceOnF_no_fix_in_F hh_fixedPointFree
  -- Apply the closed bridge from fixed-point normalization theorem.lean.
  apply fixedPointFree_or_symmetryBreakingFixedPoint_representable_of_exact_no_fullyFixed_fixed
  refine ⟨f, hSym_eq, ?_⟩
  intro x hx_fix hx_F
  exact h_no_fix_F x hx_F hx_fix

end TailFSurgery
end BooleanFixedPointSymmetry

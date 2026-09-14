import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PSL28LowHighIncidence
import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PSL28FixedTargetWeightFour

/-!
# Fixed-target incidence for the natural `PSL(2,8)` action

The ten Hamming layers are first combined for the Frobenius generator.  The
result is then propagated through the defining closure of `PΓL(2,8)`; inverse
transport uses that this closure normalizes `PSL(2,8)`.
-/

open PermGroupBoolean
namespace BooleanFixedPointSymmetry.DanusTransitive
noncomputable section
open BoolSeq

/-- The same-`g` fixed-target property for one ambient permutation. -/
def FixedTargetGood {n : Nat} (G : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x : BoolSeq n,
    ∃ g : Equiv.Perm (Fin n), g ∈ G ∧ x.rightAct σ = x.rightAct g ∧
      ∀ y : BoolSeq n,
        (∀ τ : Equiv.Perm (Fin n), τ ∈ G → x.rightAct τ = x →
          y.rightAct τ = y) →
        y.rightAct σ = y.rightAct g

/-- All ten weights `0,...,9` satisfy the Frobenius same-`g` statement. -/
theorem PSL28Natural_frobenius_fixedTargetGood :
    FixedTargetGood PSL28Natural pgammaL28Frobenius := by
  intro x
  have hcard : x.lambda.card ≤ 9 := by
    calc
      x.lambda.card ≤ (Finset.univ : Finset (Fin 9)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = 9 := by simp
  have hweight : x.lambda.card = 0 ∨ x.lambda.card = 1 ∨
      x.lambda.card = 2 ∨ x.lambda.card = 3 ∨ x.lambda.card = 4 ∨
      x.lambda.card = 5 ∨ x.lambda.card = 6 ∨ x.lambda.card = 7 ∨
      x.lambda.card = 8 ∨ x.lambda.card = 9 := by
    omega
  rcases hweight with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · exact PSL28Natural_weight_four_frobenius_same_g_incidence x h4
  · exact PSL28Natural_weight_five_frobenius_same_g_incidence x h5
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega

private theorem fixedTargetGood_of_mem {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ G) : FixedTargetGood G σ := by
  intro x
  exact ⟨σ, hσ, rfl, fun _ _ => rfl⟩

private theorem fixed_target_after_group_transport {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n)
    (a : Equiv.Perm (Fin n)) (ha : a ∈ G)
    (hy : ∀ τ : Equiv.Perm (Fin n), τ ∈ G → x.rightAct τ = x →
      y.rightAct τ = y) :
    ∀ τ : Equiv.Perm (Fin n), τ ∈ G →
      (x.rightAct a).rightAct τ = x.rightAct a →
      (y.rightAct a).rightAct τ = y.rightAct a := by
  intro τ hτ hxτ
  let q := a * τ * a⁻¹
  have hq : q ∈ G :=
    G.mul_mem (G.mul_mem ha hτ) (G.inv_mem ha)
  have hxq : x.rightAct q = x := by
    have h := congrArg (fun z : BoolSeq n => z.rightAct a⁻¹) hxτ
    simpa [q, ← BoolSeq.rightAct_mul, mul_assoc] using h
  have hyq := hy q hq hxq
  have h := congrArg (fun z : BoolSeq n => z.rightAct a) hyq
  simpa [q, ← BoolSeq.rightAct_mul, mul_assoc] using h

/-- Good permutations are closed under multiplication. -/
theorem fixedTargetGood_mul {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ ρ : Equiv.Perm (Fin n))
    (hσ : FixedTargetGood G σ) (hρ : FixedTargetGood G ρ) :
    FixedTargetGood G (σ * ρ) := by
  intro x
  obtain ⟨a, ha, hxa, hya⟩ := hσ x
  obtain ⟨b, hb, hxb, hyb⟩ := hρ (x.rightAct σ)
  refine ⟨a * b, G.mul_mem ha hb, ?_, ?_⟩
  · calc
      x.rightAct (σ * ρ) = (x.rightAct σ).rightAct ρ := by
        rw [BoolSeq.rightAct_mul]
      _ = (x.rightAct σ).rightAct b := hxb
      _ = (x.rightAct a).rightAct b :=
        congrArg (fun z : BoolSeq n => z.rightAct b) hxa
      _ = x.rightAct (a * b) := by rw [BoolSeq.rightAct_mul]
  · intro y hy
    have hyTransport : ∀ τ : Equiv.Perm (Fin n), τ ∈ G →
        (x.rightAct σ).rightAct τ = x.rightAct σ →
        (y.rightAct a).rightAct τ = y.rightAct a := by
      rw [hxa]
      exact fixed_target_after_group_transport G x y a ha hy
    have hsecond := hyb (y.rightAct a) hyTransport
    have hfirst := congrArg (fun z : BoolSeq n => z.rightAct ρ) (hya y hy)
    calc
      y.rightAct (σ * ρ) = (y.rightAct σ).rightAct ρ := by
        rw [BoolSeq.rightAct_mul]
      _ = (y.rightAct a).rightAct ρ := hfirst
      _ = (y.rightAct a).rightAct b := hsecond
      _ = y.rightAct (a * b) := by rw [BoolSeq.rightAct_mul]

private theorem fixed_target_under_normalizer_inverse {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ G.normalizer)
    (hy : ∀ τ : Equiv.Perm (Fin n), τ ∈ G → x.rightAct τ = x →
      y.rightAct τ = y) :
    ∀ τ : Equiv.Perm (Fin n), τ ∈ G →
      (x.rightAct σ⁻¹).rightAct τ = x.rightAct σ⁻¹ →
      (y.rightAct σ⁻¹).rightAct τ = y.rightAct σ⁻¹ := by
  intro τ hτ hxτ
  let q := σ⁻¹ * τ * σ
  have hσinv : σ⁻¹ ∈ G.normalizer := G.normalizer.inv_mem hσ
  have hq : q ∈ G := by
    exact (Subgroup.mem_normalizer_iff.mp hσinv τ).mp hτ
  have hxq : x.rightAct q = x := by
    have h := congrArg (fun z : BoolSeq n => z.rightAct σ) hxτ
    simpa [q, ← BoolSeq.rightAct_mul, mul_assoc] using h
  have hyq := hy q hq hxq
  have h := congrArg (fun z : BoolSeq n => z.rightAct σ⁻¹) hyq
  simpa [q, ← BoolSeq.rightAct_mul, mul_assoc] using h

/-- Inversion preserves goodness for permutations normalizing the subgroup. -/
theorem fixedTargetGood_inv_of_mem_normalizer {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hσnorm : σ ∈ G.normalizer) (hgood : FixedTargetGood G σ) :
    FixedTargetGood G σ⁻¹ := by
  intro x
  obtain ⟨a, ha, hsource, htargets⟩ := hgood (x.rightAct σ⁻¹)
  refine ⟨a⁻¹, G.inv_mem ha, ?_, ?_⟩
  · have h := congrArg (fun z : BoolSeq n => z.rightAct a⁻¹) hsource
    simpa [← BoolSeq.rightAct_mul, mul_assoc] using h.symm
  · intro y hy
    have hyinv := fixed_target_under_normalizer_inverse G x y σ hσnorm hy
    have ht := htargets (y.rightAct σ⁻¹) hyinv
    have h := congrArg (fun z : BoolSeq n => z.rightAct a⁻¹) ht
    simpa [← BoolSeq.rightAct_mul, mul_assoc] using h.symm

/-- Every element of the semilinear closure has fixed-target orbit incidence. -/
theorem PSL28Natural_fixedTargetOrbitIncidence_PGammaL28Natural :
    FixedTargetOrbitIncidence PSL28Natural PGammaL28Natural := by
  intro x σ hσ
  have hgood : FixedTargetGood PSL28Natural σ := by
    apply Subgroup.closure_induction
      (p := fun ρ _ => FixedTargetGood PSL28Natural ρ) _ _ _ _ hσ
    · intro ρ hρ
      rcases hρ with hρ | hρ
      · exact fixedTargetGood_of_mem PSL28Natural ρ hρ
      · simpa only [Set.mem_singleton_iff] using
          (hρ ▸ PSL28Natural_frobenius_fixedTargetGood)
    · exact fixedTargetGood_of_mem PSL28Natural 1 PSL28Natural.one_mem
    · intro a b _ _ ha hb
      exact fixedTargetGood_mul PSL28Natural a b ha hb
    · intro a haMem ha
      exact fixedTargetGood_inv_of_mem_normalizer PSL28Natural a
        (PSL28_normal_in_PGammaL haMem) ha
  exact hgood x

/-- The natural degree-nine `PSL(2,8)` action is not Boolean representable. -/
theorem not_representable_PSL28Natural : ¬ Representable PSL28Natural :=
  not_representable_of_fixedTargetOrbitIncidence
    PSL28Natural_fixedTargetOrbitIncidence_PGammaL28Natural
    PSL28Natural_le_PGammaL28Natural PSL28Natural_ne_PGammaL28Natural

end
end BooleanFixedPointSymmetry.DanusTransitive

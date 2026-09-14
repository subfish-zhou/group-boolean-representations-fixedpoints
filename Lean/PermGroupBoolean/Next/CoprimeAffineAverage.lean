import PermGroupBoolean.Next.CoprimeAffineBasic

namespace CoprimeAffine

open scoped BigOperators

universe u v

variable {W : Type u} {B : Type v} [CommGroup W] [Group B] [Fintype B]

/-- Multiplicative averaging of a cocycle uses the order of the acting group only. -/
theorem cocycle_fixed_point (L : B →* MulAut W) (c : B → W)
    (hc : ∀ b d, c (b * d) = c b * L b (c d))
    (hcop : Nat.Coprime (Nat.card B) (Nat.card W)) :
    ∃ w : W, ∀ b, c b * L b w = w := by
  classical
  let p : W := ∏ b : B, c b
  obtain ⟨w, hw⟩ := hcop.symm.pow_left_bijective.surjective p
  change w ^ Nat.card B = p at hw
  refine ⟨w, fun b => hcop.symm.pow_left_bijective.injective ?_⟩
  change (c b * L b w) ^ Nat.card B = w ^ Nat.card B
  rw [mul_pow, ← map_pow, hw]
  change c b ^ Nat.card B * L b p = p
  calc
    c b ^ Nat.card B * L b p = ∏ d : B, (c b * L b (c d)) := by
      simp [p, Finset.prod_mul_distrib, Nat.card_eq_fintype_card]
    _ = ∏ d : B, c (b * d) := by simp_rw [hc]
    _ = p := Equiv.prod_comp (Equiv.mulLeft b) c

end CoprimeAffine

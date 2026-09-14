import PermGroupBoolean.Q2fpf.L10PGL29LowHighIncidence
import PermGroupBoolean.Q2fpf.L10PGL29WeightThreeIncidence
import PermGroupBoolean.Q2fpf.L10PGL29WeightFourSixIncidence
import PermGroupBoolean.Q2fpf.L10PGL29WeightFiveTransport

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.L10PGL29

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

/-- Endpoint + rank-3/7 + rank-4/6 + rank-5 transport close all Boolean
weights for Frobenius same-`g` incidence on the natural `PGL(2,9)` action. -/
theorem PGL29Natural_frobenius_fixedTargetGood :
    FixedTargetGood PGL29Natural pgammaL29Frobenius := by
  intro x
  have hcard : x.lambda.card ≤ 10 := by
    simpa using x.lambda.card_le_univ
  have hcases : x.lambda.card ≤ 2 ∨ x.lambda.card = 3 ∨
      x.lambda.card = 4 ∨ x.lambda.card = 5 ∨ x.lambda.card = 6 ∨
      x.lambda.card = 7 ∨ 8 ≤ x.lambda.card := by
    omega
  rcases hcases with hlow | h3 | h4 | h5 | h6 | h7 | hhigh
  · exact PGL29Natural_frobenius_endpoint_fixedTargetGood x (Or.inl hlow)
  · exact PGL29Natural_frobenius_weightThree_same_g_incidence x h3
  · exact PGL29Natural_frobenius_weightFour_same_g_incidence x h4
  · exact PGL29Natural_frobenius_weightFive_same_g_incidence x h5
  · exact PGL29Natural_frobenius_weightSix_same_g_incidence x h6
  · exact PGL29Natural_frobenius_weightSeven_same_g_incidence x h7
  · exact PGL29Natural_frobenius_endpoint_fixedTargetGood x (Or.inr hhigh)

end

end L10PGL29

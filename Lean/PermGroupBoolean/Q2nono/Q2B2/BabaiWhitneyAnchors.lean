import PermGroupBoolean.Q2nono.Q2B2.Certificates
import PermGroupBoolean.Q2nono.Q2B2.A39_ConnectedHomogeneousShadow
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Babai / Whitney external-anchor pins

This file records concrete anchor theorems for the Babai DRR finite
exception predicate and concrete finite anchors for the Whitney line-graph
reconstruction interface exposed by `Certificates`.
-/

namespace PermGroupBoolean.Q2nono.Q2B2.Cert

universe u

/-- Concrete pin: quaternion group `Q8` (order 8, non-abelian) is one of
Babai's directed regular representation exceptions.

Reference: L. Babai, "On a problem of I. M. Chiswell on infinite
permutation groups", Period. Math. Hungar. 11 (1980), Theorem 2.1. -/
theorem BabaiDRRException_Q8 :
    ∀ (R : Type u) [Fintype R] [Group R],
      (∃ _φ : R ≃* QuaternionGroup 2, True) →
        BabaiDRRException R := by
  intro R _ _ h
  dsimp [BabaiDRRException]
  exact Or.inl h

/-- Concrete pin: the Klein four-group `V4 = C2 x C2` is one of Babai's
directed regular representation exceptions.

Reference: L. Babai, Period. Math. Hungar. 11 (1980), Theorem 2.1. -/
theorem BabaiDRRException_V4 :
    ∀ (R : Type u) [Fintype R] [Group R],
      (∃ _φ : R ≃*
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), True) →
        BabaiDRRException R := by
  intro R _ _ h
  dsimp [BabaiDRRException]
  exact Or.inr (Or.inl h)

/-- Concrete pin: the elementary abelian group `C2^3` is one of Babai's
directed regular representation exceptions.

Reference: L. Babai, Period. Math. Hungar. 11 (1980), Theorem 2.1. -/
theorem BabaiDRRException_C2_3 :
    ∀ (R : Type u) [Fintype R] [Group R],
      (∃ _φ : R ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), True) →
        BabaiDRRException R := by
  intro R _ _ h
  dsimp [BabaiDRRException]
  exact Or.inr (Or.inr (Or.inl h))

/-- Concrete pin: the elementary abelian group `C2^4` is one of Babai's
directed regular representation exceptions.

Reference: L. Babai, Period. Math. Hungar. 11 (1980), Theorem 2.1. -/
theorem BabaiDRRException_C2_4 :
    ∀ (R : Type u) [Fintype R] [Group R],
      (∃ _φ : R ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2), True) →
        BabaiDRRException R := by
  intro R _ _ h
  dsimp [BabaiDRRException]
  exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Concrete pin: the elementary abelian group `C3^2` is one of Babai's
directed regular representation exceptions.

Reference: L. Babai, Period. Math. Hungar. 11 (1980), Theorem 2.1. -/
theorem BabaiDRRException_C3_2 :
    ∀ (R : Type u) [Fintype R] [Group R],
      (∃ _φ : R ≃* Multiplicative (ZMod 3 × ZMod 3), True) →
        BabaiDRRException R := by
  intro R _ _ h
  dsimp [BabaiDRRException]
  exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Cardinality pin for the concrete project `rightRegularSubgroup`: the
right-regular subgroup has order `|R|`, matching the regular action of `R`
on itself by right multiplication.

Reference: this is the standard regular-action subgroup appearing in
Babai's DRR theorem, L. Babai, Period. Math. Hungar. 11 (1980),
Theorem 2.1. -/
theorem rightRegularSubgroup_card
    (R : Type u) [Fintype R] [Group R] [DecidableEq R] :
    Nat.card (rightRegularSubgroup R) = Fintype.card R := by
  calc
    Nat.card (rightRegularSubgroup R) = Nat.card R :=
      (Nat.card_congr (rightRegularSubgroupEquiv R)).symm
    _ = Fintype.card R := Nat.card_eq_fintype_card

/-- If `R` is isomorphic to `Q8`, then the concrete Babai exception pin
places `R` in the exception branch of `Babai_DRR`. -/
theorem Q8_yields_exception
    (R : Type u) [Fintype R] [Group R] [DecidableEq R]
    (h : ∃ _φ : R ≃* QuaternionGroup 2, True) :
    BabaiDRRException R :=
  BabaiDRRException_Q8 R h

end PermGroupBoolean.Q2nono.Q2B2.Cert

namespace PermGroupBoolean.Q2nono.Q2B2

open SimpleGraph

/-! ### Concrete Whitney exceptional-pair anchors. -/

/-- The triangle `K3` has exactly three edges. -/
theorem K3_edgeSet_card :
    Fintype.card triangleGraph.edgeSet = 3 := by
  decide

/-- The claw `K1,3` has exactly three edges. -/
theorem K1_3_edgeSet_card :
    Fintype.card clawGraph.edgeSet = 3 := by
  decide

/-- The line graph of `K3` is complete on its three edge-vertices. -/
theorem K3_lineGraph_eq_completeGraph :
    triangleGraph.lineGraph = completeGraph triangleGraph.edgeSet := by
  classical
  ext e1 e2
  fin_cases e1 <;> fin_cases e2 <;>
    simp [SimpleGraph.lineGraph, Set.Nonempty]

/-- The line graph of `K1,3` is complete on its three edge-vertices. -/
theorem K1_3_lineGraph_eq_completeGraph :
    clawGraph.lineGraph = completeGraph clawGraph.edgeSet := by
  classical
  ext e1 e2
  fin_cases e1 <;> fin_cases e2 <;>
    simp [SimpleGraph.lineGraph, Set.Nonempty]

/-- Concrete Whitney exceptional-pair witness: `L(K3) ≅ L(K1,3)`. -/
noncomputable def K3_K1_3_lineGraphIso :
    triangleGraph.lineGraph ≃g clawGraph.lineGraph := by
  classical
  have hCard :
      Fintype.card triangleGraph.edgeSet = Fintype.card clawGraph.edgeSet := by
    rw [K3_edgeSet_card, K1_3_edgeSet_card]
  rw [K3_lineGraph_eq_completeGraph, K1_3_lineGraph_eq_completeGraph]
  exact SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq hCard)

/-- Symmetric form of the concrete Whitney exceptional-pair witness. -/
noncomputable def K1_3_K3_lineGraphIso :
    clawGraph.lineGraph ≃g triangleGraph.lineGraph :=
  K3_K1_3_lineGraphIso.symm

end PermGroupBoolean.Q2nono.Q2B2

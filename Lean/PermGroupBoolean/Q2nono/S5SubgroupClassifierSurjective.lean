import PermGroupBoolean.Q2nono.Q2NonoDirect_n5_full

set_option linter.unusedTactic false

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace S5SubgroupClassifierSurjective

open S5SubgroupClassifier

/-!
# Cardinality bridge for the `S₅` subgroup classifier

This file deliberately avoids the round-28c exhaustive carrier classifier.
Mathlib supplies a finite type of subgroups of the finite group `S₅`; the
remaining missing input is the cardinality theorem

```
Fintype.card (Subgroup S5Perm) = 156
```

Once that theorem is available, the round-26b injectivity of the 156 explicit
witnesses immediately gives surjectivity and hence the full `n = 5` wrapper.
-/

/-- Mathlib's generic `SetLike` fintype instance for subgroups of a finite type. -/
noncomputable def s5SubgroupFintypeInstance : Fintype (Subgroup S5Perm) :=
  inferInstance

/-- Computable finset of the 156 listed `S₅` subgroup carriers. -/
def s5SubgroupCarrierFinset : Finset (Finset S5Perm) :=
  s5SubgroupCarrierList.toFinset

/-- The listed carrier finset has 156 distinct elements, by computation over
`Finset (Finset S5Perm)` rather than over `Subgroup S5Perm`. -/
theorem s5SubgroupCarrierFinset_card : s5SubgroupCarrierFinset.card = 156 := by
  simpa [s5SubgroupCarrierFinset, s5SubgroupCarriers] using
    s5SubgroupCarriers_card

/-- If the 156 witness subgroups cover all subgroups of `S₅`, then the
noncomputable `SetLike` fintype has cardinality 156. -/
theorem s5_subgroup_card_of_toSubgroup_surjective
    (hsurj : Function.Surjective S5GroupWitness.toSubgroup) :
    Fintype.card (Subgroup S5Perm) = 156 := by
  have hbij : Function.Bijective S5GroupWitness.toSubgroup :=
    ⟨s5GroupWitness_toSubgroup_injective, hsurj⟩
  have hcard :
      Fintype.card S5GroupWitness = Fintype.card (Subgroup S5Perm) :=
    Fintype.card_of_bijective hbij
  rw [← hcard]
  exact s5GroupWitness_card

/-! ## Open gap at n = 5

The missing coverage certificate is:

```lean
theorem s5_subgroup_covered_via_carrier (G : Subgroup S5Perm) :
    ∃ w : S5GroupWitness, S5GroupWitness.toSubgroup w = G
```

Closing this — either with a build-budget-safe cover-tree certificate or another
finite subgroup classifier — immediately gives the card theorem via
`s5_subgroup_card_of_toSubgroup_surjective`, and hence unlocks
`Q2NonoConjecture_at_n_eq_5_true_full` via the conditional wrapper below.

The naive `native_decide` route fails because mathlib's `SetLike.instFintype` is
noncomputable, and the round-28c exhaustive powerset certificate did not compile
in the round-30c build budget.
-/

/-- The conservative cardinality bridge: injective map from 156 witnesses to a
156-element codomain is surjective. -/
theorem s5GroupWitness_toSubgroup_bijective_of_card
    (hcard : Fintype.card (Subgroup S5Perm) = 156) :
    Function.Bijective S5GroupWitness.toSubgroup := by
  exact (Fintype.bijective_iff_injective_and_card S5GroupWitness.toSubgroup).2
    ⟨s5GroupWitness_toSubgroup_injective, by
      rw [s5GroupWitness_card, hcard]⟩

theorem s5GroupWitness_toSubgroup_surjective_of_card
    (hcard : Fintype.card (Subgroup S5Perm) = 156) :
    Function.Surjective S5GroupWitness.toSubgroup :=
  (s5GroupWitness_toSubgroup_bijective_of_card hcard).2

theorem s5_subgroup_covered_of_card
    (hcard : Fintype.card (Subgroup S5Perm) = 156)
    (G : Subgroup S5Perm) :
    ∃ w : S5GroupWitness, S5GroupWitness.toSubgroup w = G :=
  s5GroupWitness_toSubgroup_surjective_of_card hcard G

theorem Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_card
    (hcard : Fintype.card (Subgroup S5Perm) = 156) :
    ∀ G : Subgroup S5Perm,
      G ≠ ⊥ → Representable G → NoNoRepresentable G :=
  Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_covered
    (s5_subgroup_covered_of_card hcard)

end S5SubgroupClassifierSurjective

export S5SubgroupClassifierSurjective
  (s5SubgroupFintypeInstance
   s5SubgroupCarrierFinset
   s5SubgroupCarrierFinset_card
   s5_subgroup_card_of_toSubgroup_surjective
   s5GroupWitness_toSubgroup_bijective_of_card
   s5GroupWitness_toSubgroup_surjective_of_card
   s5_subgroup_covered_of_card
   Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_card)

end PermGroupBoolean.Q2nono

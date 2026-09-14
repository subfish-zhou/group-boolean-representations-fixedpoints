import PermGroupBoolean.Q2nono.S5AdjoinTable_Certificates

set_option maxHeartbeats 0
set_option linter.unusedTactic false

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace S5SubgroupClassifierSurjective

open S5SubgroupClassifier

/-!
# Unconditional `n = 5` bridge from the certified `S₅` adjoin table

The round-33a theorem `s5_adjoin_table_exact` says that adjoining any one
permutation to a listed witness carrier lands in another listed witness carrier.
Folding that theorem over a finite subgroup carrier proves that the 156 witnesses
cover every subgroup of `S₅`.
-/

theorem s5_closure_insert_eq_of_closure_eq
    {s t : Finset S5Perm} (σ : S5Perm)
    (h : Subgroup.closure ((t : Finset S5Perm) : Set S5Perm) =
      Subgroup.closure ((s : Finset S5Perm) : Set S5Perm)) :
    Subgroup.closure (((insert σ t : Finset S5Perm) : Set S5Perm)) =
      Subgroup.closure (((insert σ s : Finset S5Perm) : Set S5Perm)) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Subgroup.subset_closure (by simp)
    · have hx_closure_t :
          x ∈ Subgroup.closure ((t : Finset S5Perm) : Set S5Perm) :=
        Subgroup.subset_closure hx
      have hx_closure_s :
          x ∈ Subgroup.closure ((s : Finset S5Perm) : Set S5Perm) := by
        simpa [h] using hx_closure_t
      exact Subgroup.closure_mono (by
        intro y hy
        simp only [Finset.mem_coe, Finset.mem_insert]
        exact Or.inr hy) hx_closure_s
  · rw [Subgroup.closure_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Subgroup.subset_closure (by simp)
    · have hx_closure_s :
          x ∈ Subgroup.closure ((s : Finset S5Perm) : Set S5Perm) :=
        Subgroup.subset_closure hx
      have hx_closure_t :
          x ∈ Subgroup.closure ((t : Finset S5Perm) : Set S5Perm) := by
        simpa [h] using hx_closure_s
      exact Subgroup.closure_mono (by
        intro y hy
        simp only [Finset.mem_coe, Finset.mem_insert]
        exact Or.inr hy) hx_closure_t

theorem s5Closure_finset_covered_via_carrier (s : Finset S5Perm) :
    ∃ w : S5GroupWitness,
      S5GroupWitness.toSubgroup w =
        Subgroup.closure ((s : Finset S5Perm) : Set S5Perm) := by
  classical
  induction s using Finset.induction with
  | empty =>
      refine ⟨⟨0, by decide⟩, ?_⟩
      simpa [Subgroup.closure_empty] using FullN5.S5_witness_000_eq_bot
  | insert σ s _hσ ih =>
      rcases ih with ⟨w, hw⟩
      rcases s5_adjoin_table_exact w σ with ⟨w', hw'⟩
      refine ⟨w', ?_⟩
      have hclosure :
          Subgroup.closure ((w.carrier : Finset S5Perm) : Set S5Perm) =
            Subgroup.closure ((s : Finset S5Perm) : Set S5Perm) := by
        simpa [S5GroupWitness.toSubgroup] using hw
      calc
        S5GroupWitness.toSubgroup w' =
            Subgroup.closure (((insert σ w.carrier : Finset S5Perm) :
              Set S5Perm)) := hw'
        _ = Subgroup.closure (((insert σ s : Finset S5Perm) : Set S5Perm)) :=
          s5_closure_insert_eq_of_closure_eq σ hclosure

theorem s5_subgroup_covered_via_carrier (G : Subgroup S5Perm) :
    ∃ w : S5GroupWitness, S5GroupWitness.toSubgroup w = G := by
  classical
  let s : Finset S5Perm := Finset.univ.filter (fun σ : S5Perm => σ ∈ G)
  rcases s5Closure_finset_covered_via_carrier s with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  have hs : ((s : Finset S5Perm) : Set S5Perm) = (G : Set S5Perm) := by
    ext σ
    simp [s]
  have hclosure :
      Subgroup.closure ((s : Finset S5Perm) : Set S5Perm) = G := by
    rw [hs]
    exact Subgroup.closure_eq G
  rw [hw, hclosure]

theorem s5_subgroup_card_full :
    Fintype.card (Subgroup S5Perm) = 156 := by
  apply s5_subgroup_card_of_toSubgroup_surjective
  intro G
  exact s5_subgroup_covered_via_carrier G

theorem Q2NonoConjecture_at_n_eq_5_true_full_UNCONDITIONAL :
    ∀ G : Subgroup S5Perm,
      G ≠ ⊥ → Representable G → NoNoRepresentable G :=
  Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_card
    s5_subgroup_card_full

end S5SubgroupClassifierSurjective

export S5SubgroupClassifierSurjective
  (s5_closure_insert_eq_of_closure_eq
   s5Closure_finset_covered_via_carrier
   s5_subgroup_covered_via_carrier
   s5_subgroup_card_full
   Q2NonoConjecture_at_n_eq_5_true_full_UNCONDITIONAL)

theorem Q2NonoConjecture_at_n_eq_5_unconditional
    (G : Subgroup (Equiv.Perm (Fin 5)))
    (hne : G ≠ ⊥) (hRep : Representable G) :
    NoNoRepresentable G :=
  S5SubgroupClassifierSurjective.Q2NonoConjecture_at_n_eq_5_true_full_UNCONDITIONAL
    G hne hRep

end PermGroupBoolean.Q2nono

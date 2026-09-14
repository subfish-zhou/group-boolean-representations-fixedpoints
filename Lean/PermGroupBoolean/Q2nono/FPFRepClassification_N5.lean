import PermGroupBoolean.Q2nono.FPFRepClassification_LowN
import PermGroupBoolean.Q2nono.S5SubgroupClassifierSurjective

/-!
# Round 30a: `S₅` witness-level FPF dispatch

This file extends the round-29a low-degree FPF bridge with the part of the
`n = 5` argument that is already available from the 156 explicit witnesses.

The unrestricted `n = 5` statement still needs the noncomputable cardinality
input `Fintype.card (Subgroup S5Perm) = 156`, isolated by round 29c in
`S5SubgroupClassifierSurjective.lean`.
-/

set_option linter.unusedTactic false
set_option linter.unusedVariables false

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2
open S5SubgroupClassifier

namespace FPFBridge

/-- FPF-representability forgets to ordinary representability. -/
theorem representable_of_FPFRepresentable {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hFPF : _root_.BooleanQ2.FPFRepresentable G) :
    PermGroupBoolean.Representable G := by
  rcases hFPF with ⟨f, hSym, _hfpf⟩
  exact ⟨f, hSym⟩

/-- The 156 explicit `S₅` witnesses are already closed by round 27a. -/
theorem FPFRep_implies_NoNoRep_all_156_witnesses
    (w : S5GroupWitness)
    (hne : S5GroupWitness.toSubgroup w ≠ ⊥)
    (hFPF : _root_.BooleanQ2.FPFRepresentable
      (S5GroupWitness.toSubgroup w)) :
    _root_.BooleanQ2.NoNoRepresentable
      (S5GroupWitness.toSubgroup w) := by
  exact FullN5.Q2NonoConjecture_at_n_eq_5_all_156_witnesses
    w hne (representable_of_FPFRepresentable hFPF)

/-- Conditional `n = 5` FPF branch, routed through the round-29c cardinality
bridge.  The only remaining input is the subgroup count of `S₅`. -/
theorem FPFRep_implies_NoNoRep_n5_of_s5_subgroup_card
    (hcard : Fintype.card (Subgroup S5Perm) = 156)
    (G : Subgroup S5Perm) (hne : G ≠ ⊥)
    (hFPF : _root_.BooleanQ2.FPFRepresentable G) :
    _root_.BooleanQ2.NoNoRepresentable G :=
  Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_card
    hcard G hne (representable_of_FPFRepresentable hFPF)

/-- Conditional low-degree FPF bridge through `n = 5`. -/
theorem FPFRep_implies_NoNoRep_n_le_5_of_s5_subgroup_card
    (hcard : Fintype.card (Subgroup S5Perm) = 156)
    (n : ℕ) (hn : 2 ≤ n ∧ n ≤ 5)
    (G : Subgroup (Equiv.Perm (Fin n))) (hne : G ≠ ⊥)
    (hFPF : _root_.BooleanQ2.FPFRepresentable G) :
    _root_.BooleanQ2.NoNoRepresentable G := by
  have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · exact FPFRep_implies_NoNoRep_n_le_4 2 ⟨by omega, by omega⟩ G hne hFPF
  · exact FPFRep_implies_NoNoRep_n_le_4 3 ⟨by omega, by omega⟩ G hne hFPF
  · exact FPFRep_implies_NoNoRep_n_le_4 4 ⟨by omega, by omega⟩ G hne hFPF
  · exact FPFRep_implies_NoNoRep_n5_of_s5_subgroup_card hcard G hne hFPF

end FPFBridge

/-! ## Conditional `n ≤ 5` Q2nono consequence -/

theorem Q2NonoConjecture_at_n_le_5_of_s5_subgroup_card
    (hcard : Fintype.card (Subgroup S5Perm) = 156) :
    ∀ (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 5)
      (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → PermGroupBoolean.Representable G →
        _root_.BooleanQ2.NoNoRepresentable G := by
  intro n hn G hne hRep
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl
  · exact Q2NonoConjecture_at_n_eq_1 G hne hRep
  · exact Q2NonoConjecture_at_n_eq_2 G hne hRep
  · exact Q2NonoConjecture_at_n_eq_3 G hne hRep
  · exact Q2NonoConjecture_at_n_eq_4_full G hne hRep
  · exact Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_card
      hcard G hne hRep

end PermGroupBoolean.Q2nono

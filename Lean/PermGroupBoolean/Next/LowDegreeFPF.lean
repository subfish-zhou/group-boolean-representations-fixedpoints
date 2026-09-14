import PermGroupBoolean.Next.MiddleDegreeFour
import PermGroupBoolean.Next.DegreeFiveFPF

open PermGroupBoolean BooleanQ2

namespace LowDegreeFPF

/-- All positive degrees at most four; no nontriviality assumption. -/
theorem fpfRepresentable_of_degree_le_four {n : ℕ} [NeZero n]
    (hn : n ≤ 4) (G : Subgroup (Equiv.Perm (Fin n))) (hrep : Representable G) :
    FPFRepresentable G := by
  by_cases hsmall : n ≤ 3
  · exact BoundaryLoopCleanup.fpfRepresentable_of_degree_le_three hsmall hrep
  · have hfour : n = 4 := by omega
    subst n
    exact MiddleThree.fpfRepresentable_of_degree_four G hrep

/-- Q2fpf in every degree at most five, with only its original group hypotheses. -/
theorem q2fpf_of_degree_le_five {n : ℕ} (hn : n ≤ 5)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) (hrep : Representable G) :
    FPFRepresentable G := by
  have hnzero : n ≠ 0 := by
    intro h
    subst n
    exact hG (Subsingleton.elim _ _)
  letI : NeZero n := ⟨hnzero⟩
  by_cases hsmall : n ≤ 4
  · exact fpfRepresentable_of_degree_le_four hsmall G hrep
  · have hfive : n = 5 := by omega
    subst n
    exact LayerRepair.fpfRepresentable_of_degree_five G hG hrep

theorem exists_exact_fpf_of_degree_le_five {n : ℕ} (hn : n ≤ 5)
    (f : BoolSeq n → BoolSeq n) (hf : Sym f ≠ ⊥) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym f ∧ FixedPointFree h :=
  q2fpf_of_degree_le_five hn (Sym f) hf ⟨f, rfl⟩

#check @q2fpf_of_degree_le_five
#check @exists_exact_fpf_of_degree_le_five
#print axioms LowDegreeFPF.fpfRepresentable_of_degree_le_four
#print axioms LowDegreeFPF.q2fpf_of_degree_le_five
#print axioms LowDegreeFPF.exists_exact_fpf_of_degree_le_five

end LowDegreeFPF

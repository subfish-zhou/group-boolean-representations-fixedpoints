import PermGroupBoolean.Next.MiddleOrbitRepair
import PermGroupBoolean.Next.MiddleFourCount
import PermGroupBoolean.Next.BoundaryLoopCleanup

namespace MiddleThree
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

noncomputable def cleanedDisplacement (f : BoolSeq 4 → BoolSeq 4) :
    BoolSeq 4 → BoolSeq 4 :=
  commonPunctureTransform (BoundaryLoopCleanup.cleanup f)

theorem cleanedDisplacement_sym (f : BoolSeq 4 → BoolSeq 4) :
    Sym (cleanedDisplacement f) = Sym f :=
  (Sym_commonPunctureTransform _).trans (BoundaryLoopCleanup.sym_cleanup f)

theorem cleanedDisplacement_zero_rank (f : BoolSeq 4 → BoolSeq 4)
    (A : BoolSeq 4) (hz : cleanedDisplacement f A = BoolSeq.zero) :
    A.lambda.card = 2 := by
  have hg : BoundaryLoopCleanup.cleanup f A = A := by
    by_contra hn
    exact ((commonPunctureTransform_ne_zero_iff _ A).mpr hn) hz
  obtain ⟨_, hi, ho⟩ := (BoundaryLoopCleanup.cleanup_fixed_iff_interior f A).mp hg
  rw [lambda_card_complement] at ho
  have hle : A.lambda.card ≤ 4 := by simpa using Finset.card_le_univ A.lambda
  omega

/-- An actual function for every degree-four input map, with no subgroup hypothesis. -/
noncomputable def degreeFourFPF (f : BoolSeq 4 → BoolSeq 4) : BoolSeq 4 → BoolSeq 4 :=
  middleFPF (n := 4) (m := 2) rfl (by decide) (cleanedDisplacement f)
    (fourPoint_foldedSourceOrbit_le_three _)

theorem degreeFourFPF_spec (f : BoolSeq 4 → BoolSeq 4) :
    Sym (degreeFourFPF f) = Sym f ∧ FixedPointFree (degreeFourFPF f) := by
  have h := middleFPF_spec (n := 4) (m := 2) rfl (by decide)
    (cleanedDisplacement f) (fourPoint_foldedSourceOrbit_le_three _)
    (cleanedDisplacement_zero_rank f)
  exact ⟨h.1.trans (cleanedDisplacement_sym f), h.2⟩

theorem exists_exact_fpf_degree_four (f : BoolSeq 4 → BoolSeq 4) :
    ∃ h : BoolSeq 4 → BoolSeq 4, Sym h = Sym f ∧ FixedPointFree h :=
  ⟨degreeFourFPF f, degreeFourFPF_spec f⟩

theorem fpfRepresentable_of_degree_four
    (G : Subgroup (Equiv.Perm (Fin 4))) (hrep : Representable G) :
    FPFRepresentable G := by
  obtain ⟨f, hf⟩ := hrep
  exact ⟨degreeFourFPF f, (degreeFourFPF_spec f).1.trans hf, (degreeFourFPF_spec f).2⟩

end MiddleThree

import PermGroupBoolean.Next.BoundaryLoopCleanup
import PermGroupBoolean.Next.NineOrbitRepair
import PermGroupBoolean.Next.FivePointOrbitBound

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

namespace LayerRepair

/-- Five-point Q2fpf, with every orbit bound and repair obligation discharged. -/
theorem exists_exact_fpf_degree_five
    (f : BoolSeq 5 → BoolSeq 5) (hG : Sym f ≠ ⊥) :
    ∃ h : BoolSeq 5 → BoolSeq 5, Sym h = Sym f ∧ FixedPointFree h := by
  let g := BoundaryLoopCleanup.cleanup f
  let t := commonPunctureTransform g
  have hsym : Sym t = Sym f :=
    (Sym_commonPunctureTransform g).trans (BoundaryLoopCleanup.sym_cleanup f)
  have hbound : Fintype.card (SourceOrbit (Sym t) 2) ≤ 9 := by
    have h := fivePoint_sourceOrbit_le_seven (Sym f) hG
    rw [Nat.card_eq_fintype_card] at h
    rw [hsym]
    omega
  have hzero : ∀ A, t A = BoolSeq.zero →
      A.lambda.card = 2 ∨ A.lambda.card = 5 - 2 := by
    intro A hz
    have hg : g A = A := by
      by_contra hn
      exact ((commonPunctureTransform_ne_zero_iff g A).mpr hn) hz
    obtain ⟨_, hi, ho⟩ := (BoundaryLoopCleanup.cleanup_fixed_iff_interior f A).mp hg
    rw [lambda_card_complement] at ho
    omega
  obtain ⟨h, hh, hfpf⟩ := exists_nineOrbitRepair_fpf
    (n := 5) (k := 2) (by decide) (by decide) (by decide) t hbound hzero
  exact ⟨h, hh.trans hsym, hfpf⟩

/-- Literal subgroup statement, with no auxiliary structural assumption on G. -/
theorem fpfRepresentable_of_degree_five
    (G : Subgroup (Equiv.Perm (Fin 5))) (hG : G ≠ ⊥) (hrep : Representable G) :
    FPFRepresentable G := by
  obtain ⟨f, hf⟩ := hrep
  obtain ⟨h, hh, hfpf⟩ := exists_exact_fpf_degree_five f (by simpa only [hf] using hG)
  exact ⟨h, hh.trans hf, hfpf⟩

#check @exists_exact_fpf_degree_five
#check @fpfRepresentable_of_degree_five
#print axioms LayerRepair.exists_exact_fpf_degree_five
#print axioms LayerRepair.fpfRepresentable_of_degree_five

end LayerRepair

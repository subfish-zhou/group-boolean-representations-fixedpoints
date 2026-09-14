import PermGroupBoolean.Q2fpf.RankwiseComplementSwitch

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

-- Explicit finite diagnostic, using the existing kernel-proved C3 witness.
-- This is not an enumeration argument for the general conjecture.
def auditOldMap (x : BoolSeq 3) : BoolSeq 3 := fC3_fpf x.complement

theorem auditOldMap_exact : Sym auditOldMap = C3Calibration.C3 := by
  have h := Sym_switchedCompose_eq
    (A := id) (B := BoolSeq.complement) (f := fC3_fpf)
    (by intro x σ; rfl)
    (by intro x σ; funext i; rfl)
    (by intro x; rfl)
    (by intro x; exact BoolSeq.complement_complement x)
  exact h.trans Sym_fC3_fpf_eq_C3

theorem audit_exact_FPF_need_not_have_row_decoder :
    ¬ ∃ decode : BoolSeq 3 → BoolSeq 3 → BoolSeq 3,
      (∀ σ x y, decode (x.rightAct σ) (y.rightAct σ) =
        (decode x y).rightAct σ) ∧
      (∀ x, decode x (fC3_fpf x) = auditOldMap x) := by
  rintro ⟨decode,hnat,hrec⟩
  let a : BoolSeq 3 := fun i => decide (i = 0)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have ha : a.rightAct σ = a := by
    funext i; fin_cases i <;> decide
  have hz : (BoolSeq.zero : BoolSeq 3).rightAct σ = BoolSeq.zero := rfl
  have houtput : fC3_fpf a = BoolSeq.zero := by
    funext i; fin_cases i <;> decide
  have hr := hrec a
  rw [houtput] at hr
  have h := hnat σ a BoolSeq.zero
  rw [ha,hz,hr] at h
  have hi := congrFun h (1 : Fin 3)
  have hfalse : auditOldMap a 1 ≠ ((auditOldMap a).rightAct σ) 1 := by decide
  exact hfalse hi

#print axioms auditOldMap_exact
#print axioms BooleanQ2.Sym_fC3_fpf_eq_C3
#print axioms BooleanQ2.fC3_fpf_fixed_point_free
#print axioms audit_exact_FPF_need_not_have_row_decoder

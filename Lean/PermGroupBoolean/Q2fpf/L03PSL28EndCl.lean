import PermGroupBoolean.Q2fpf.EndClRepresentability
import PermGroupBoolean.Q2fpf.LowerShadowStorage
import PermGroupBoolean.Q2fpf.L03PSL28Cells

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BoolSeq
open Q2CloseoutPSL28Internal
open LowerShadowStorage

noncomputable abbrev l03_psl28_G : Subgroup (Equiv.Perm (Fin 9)) := PSL28Natural
noncomputable abbrev l03_psl28_frobenius : Equiv.Perm (Fin 9) := pgammaL28Frobenius

/-- The concrete Frobenius permutation is a strict outsider of the concrete
fractional-linear natural action. -/
theorem l03_psl28_frobenius_outsider :
    l03_psl28_frobenius ∉ l03_psl28_G := by
  simpa [l03_psl28_G, l03_psl28_frobenius] using
    pgammaL28Frobenius_not_mem_PSL28Natural

/-- Convert the same-`g` fixed-target witness into the transport form required
by `mem_EndCl_of_stabilizerFixed_transport`. -/
private theorem l03_transport_data :
    ∀ A : BoolSeq 9,
      ∃ γ : Equiv.Perm (Fin 9), γ ∈ l03_psl28_G ∧
        (A.rightAct l03_psl28_frobenius).rightAct γ = A ∧
        ∀ B : BoolSeq 9, BoolSeq.le l03_psl28_G A B →
          B.rightAct (l03_psl28_frobenius * γ) = B := by
  intro A
  obtain ⟨g, hgG, hAg, htargets⟩ :=
    PSL28Natural_frobenius_fixedTargetGood A
  refine ⟨g⁻¹, l03_psl28_G.inv_mem hgG, ?_, ?_⟩
  · calc
      (A.rightAct l03_psl28_frobenius).rightAct g⁻¹
          = (A.rightAct g).rightAct g⁻¹ := by rw [hAg]
      _ = A := by
            rw [← BoolSeq.rightAct_mul, mul_inv_cancel,
              BoolSeq.rightAct_one_perm]
  · intro B hAB
    have hfixB : B.rightAct l03_psl28_frobenius = B.rightAct g := by
      apply htargets B
      intro τ hτ hAτ
      exact (BoolSeq.le_iff_rightAct l03_psl28_G A B).1 hAB ⟨τ, hτ⟩ hAτ
    calc
      B.rightAct (l03_psl28_frobenius * g⁻¹)
          = (B.rightAct l03_psl28_frobenius).rightAct g⁻¹ := by
              rw [BoolSeq.rightAct_mul]
      _ = (B.rightAct g).rightAct g⁻¹ := by rw [hfixB]
      _ = B := by
            rw [← BoolSeq.rightAct_mul, mul_inv_cancel,
              BoolSeq.rightAct_one_perm]

/-- Frobenius belongs to the `EndCl` of the concrete natural `PSL(2,8)`
action, with full source-stabilizer target control on actual point cells. -/
theorem l03_psl28_frobenius_mem_EndCl :
    l03_psl28_frobenius ∈ EndCl l03_psl28_G := by
  apply mem_EndCl_of_stabilizerFixed_transport
  simpa [l03_psl28_G, l03_psl28_frobenius] using l03_transport_data

/-- L03: natural degree-9 `PSL(2,8)` is not Boolean representable. -/
theorem l03_psl28_not_representable :
    ¬ Representable l03_psl28_G := by
  exact outsider_EndCl_implies_not_representable
    l03_psl28_frobenius_mem_EndCl l03_psl28_frobenius_outsider

end PermGroupBoolean.Q2fpf

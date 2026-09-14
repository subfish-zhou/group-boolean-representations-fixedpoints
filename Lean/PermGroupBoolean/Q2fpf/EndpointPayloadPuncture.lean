import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Replace the zero payload by the opposite endpoint marker. -/
noncomputable def endpointZeroPuncture (y : BoolSeq n) : BoolSeq n :=
  if y = BoolSeq.zero then BoolSeq.one else y

/-- Replace the one payload by the opposite endpoint marker. -/
noncomputable def endpointOnePuncture (y : BoolSeq n) : BoolSeq n :=
  if y = BoolSeq.one then BoolSeq.zero else y

theorem endpointZeroPuncture_rightAct (y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    endpointZeroPuncture (y.rightAct σ) = (endpointZeroPuncture y).rightAct σ := by
  by_cases hy : y = BoolSeq.zero
  · simp [endpointZeroPuncture, hy]
  · have hyAct : y.rightAct σ ≠ BoolSeq.zero := by
      intro h
      exact hy ((rightAct_eq_zero_iff y σ).1 h)
    simp [endpointZeroPuncture, hy, hyAct]

theorem endpointOnePuncture_rightAct (y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    endpointOnePuncture (y.rightAct σ) = (endpointOnePuncture y).rightAct σ := by
  by_cases hy : y = BoolSeq.one
  · simp [endpointOnePuncture, hy]
  · have hyAct : y.rightAct σ ≠ BoolSeq.one := by
      intro h
      exact hy ((rightAct_eq_one_iff y σ).1 h)
    simp [endpointOnePuncture, hy, hyAct]

/-- Endpoint-only payload compiler.  The payload is its final output, rather
than an offset to be combined with the input. -/
noncomputable def endpointPayloadPuncture
    (h : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact if x = BoolSeq.zero then endpointZeroPuncture (h BoolSeq.zero)
    else if x = BoolSeq.one then endpointOnePuncture (h BoolSeq.one)
    else x.complement

theorem endpointPayloadPuncture_of_zero {h : BoolSeq n → BoolSeq n} :
    endpointPayloadPuncture (n := n) h BoolSeq.zero =
      endpointZeroPuncture (h BoolSeq.zero) := by
  simp [endpointPayloadPuncture]

theorem endpointPayloadPuncture_of_one {h : BoolSeq n → BoolSeq n} [NeZero n] :
    endpointPayloadPuncture (n := n) h BoolSeq.one =
      endpointOnePuncture (h BoolSeq.one) := by
  simp [endpointPayloadPuncture, one_ne_zero (n := n)]

theorem endpointPayloadPuncture_of_other
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    endpointPayloadPuncture (n := n) h x = x.complement := by
  simp [endpointPayloadPuncture, hx0, hx1]

theorem endpointPayloadPuncture_fixedPointFree [NeZero n]
    (h : BoolSeq n → BoolSeq n) :
    FixedPointFree (endpointPayloadPuncture h) := by
  intro x hFix
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    rw [endpointPayloadPuncture_of_zero] at hFix
    by_cases hRaw : h BoolSeq.zero = BoolSeq.zero
    · simp [endpointZeroPuncture, hRaw, one_ne_zero (n := n)] at hFix
    · exact hRaw (by simpa [endpointZeroPuncture, hRaw] using hFix)
  · by_cases hx1 : x = BoolSeq.one
    · subst x
      rw [endpointPayloadPuncture_of_one] at hFix
      by_cases hRaw : h BoolSeq.one = BoolSeq.one
      · simp [endpointOnePuncture, hRaw] at hFix
        exact (one_ne_zero (n := n)) hFix.symm
      · exact hRaw (by simpa [endpointOnePuncture, hRaw] using hFix)
    · rw [endpointPayloadPuncture_of_other hx0 hx1] at hFix
      exact complement_ne_self (n := n) x hFix

theorem endpointPayloadPuncture_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))} {h : BoolSeq n → BoolSeq n}
    (hGh : IsGMap G h) :
    IsGMap G (endpointPayloadPuncture h) := by
  intro σ hσ x
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    have hCov := hGh σ hσ BoolSeq.zero
    simp only [zero_rightAct] at hCov
    rw [zero_rightAct, endpointPayloadPuncture_of_zero]
    calc
      endpointZeroPuncture (h BoolSeq.zero)
          = endpointZeroPuncture ((h BoolSeq.zero).rightAct σ) :=
            congrArg endpointZeroPuncture hCov
      _ = (endpointZeroPuncture (h BoolSeq.zero)).rightAct σ :=
        endpointZeroPuncture_rightAct (h BoolSeq.zero) σ
  · by_cases hx1 : x = BoolSeq.one
    · subst x
      have hn : n ≠ 0 := by
        intro hn
        apply hx0
        subst n
        funext i
        exact Fin.elim0 i
      letI : NeZero n := ⟨hn⟩
      have hCov := hGh σ hσ BoolSeq.one
      simp only [one_rightAct] at hCov
      rw [one_rightAct, endpointPayloadPuncture_of_one]
      calc
        endpointOnePuncture (h BoolSeq.one)
            = endpointOnePuncture ((h BoolSeq.one).rightAct σ) :=
              congrArg endpointOnePuncture hCov
        _ = (endpointOnePuncture (h BoolSeq.one)).rightAct σ :=
          endpointOnePuncture_rightAct (h BoolSeq.one) σ
    · have hx0Act : x.rightAct σ ≠ BoolSeq.zero := by
          intro hAct
          exact hx0 ((rightAct_eq_zero_iff x σ).1 hAct)
      have hx1Act : x.rightAct σ ≠ BoolSeq.one := by
          intro hAct
          exact hx1 ((rightAct_eq_one_iff x σ).1 hAct)
      rw [endpointPayloadPuncture_of_other hx0Act hx1Act,
        endpointPayloadPuncture_of_other hx0 hx1, complement_rightAct]

/-- Raw endpoint covariance is enough to determine the target group. -/
def EndpointDeterminesSymmetry
    (h : BoolSeq n → BoolSeq n) (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    h (BoolSeq.zero.rightAct σ) = (h BoolSeq.zero).rightAct σ →
    h (BoolSeq.one.rightAct σ) = (h BoolSeq.one).rightAct σ →
    σ ∈ G

theorem endpointZero_raw_covariant_of_mem_Sym
    {h : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (endpointPayloadPuncture h)) :
    h (BoolSeq.zero.rightAct σ) = (h BoolSeq.zero).rightAct σ := by
  rw [zero_rightAct]
  by_cases hRaw : h BoolSeq.zero = BoolSeq.zero
  · simp [hRaw]
  · have hVisible := hσ BoolSeq.zero
    rw [endpointPayloadPuncture_of_zero, zero_rightAct,
      endpointPayloadPuncture_of_zero] at hVisible
    simpa [endpointZeroPuncture, hRaw] using hVisible

theorem endpointOne_raw_covariant_of_mem_Sym [NeZero n]
    {h : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (endpointPayloadPuncture h)) :
    h (BoolSeq.one.rightAct σ) = (h BoolSeq.one).rightAct σ := by
  rw [one_rightAct]
  by_cases hRaw : h BoolSeq.one = BoolSeq.one
  · simp [hRaw]
  · have hVisible := hσ BoolSeq.one
    rw [endpointPayloadPuncture_of_one, one_rightAct,
      endpointPayloadPuncture_of_one] at hVisible
    simpa [endpointOnePuncture, hRaw] using hVisible

theorem endpoint_raw_covariant_of_mem_Sym [NeZero n]
    {h : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (endpointPayloadPuncture h)) :
    h (BoolSeq.zero.rightAct σ) = (h BoolSeq.zero).rightAct σ ∧
      h (BoolSeq.one.rightAct σ) = (h BoolSeq.one).rightAct σ :=
  ⟨endpointZero_raw_covariant_of_mem_Sym hσ, endpointOne_raw_covariant_of_mem_Sym hσ⟩

theorem Sym_endpointPayloadPuncture_eq [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))} {h : BoolSeq n → BoolSeq n}
    (hGh : IsGMap G h) (hDetermines : EndpointDeterminesSymmetry h G) :
    Sym (endpointPayloadPuncture h) = G := by
  apply le_antisymm
  · intro σ hσ
    exact hDetermines σ
      (endpointZero_raw_covariant_of_mem_Sym hσ)
      (endpointOne_raw_covariant_of_mem_Sym hσ)
  · exact IsGMap.le_Sym (endpointPayloadPuncture_isGMap hGh)

theorem FPFRepresentable_of_endpointPayloadPuncture [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))} {h : BoolSeq n → BoolSeq n}
    (hGh : IsGMap G h) (hDetermines : EndpointDeterminesSymmetry h G) :
    FPFRepresentable G :=
  ⟨endpointPayloadPuncture h, Sym_endpointPayloadPuncture_eq hGh hDetermines,
    endpointPayloadPuncture_fixedPointFree h⟩

end PermGroupBoolean.Q2fpf

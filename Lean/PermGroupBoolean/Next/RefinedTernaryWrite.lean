import PermGroupBoolean.Next.RefinedSourceQuotient
import Mathlib.Tactic.FinCases

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open CoabelianFPF (Perm LocalAt act_injective)
open RefinedCoabelianFPF

namespace RefinedTernary

variable {n : ℕ}

def colourValue (A : BoolSeq n) (i : Fin 3) : BoolSeq n :=
  if i = 0 then BoolSeq.zero else if i = 1 then BoolSeq.one else A.complement

theorem colourValue_act (A : BoolSeq n) (σ : Perm n) (i : Fin 3) :
    colourValue (A.rightAct σ) i = (colourValue A i).rightAct σ := by
  fin_cases i <;> simp [colourValue]

theorem colourValue_local (B : Subgroup (Perm n)) (A : BoolSeq n) (i : Fin 3) :
    LocalAt B A (colourValue A i) := by
  intro σ _ h
  rw [← colourValue_act, h]

theorem colourValue_injective [NeZero n] (A : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one) :
    Function.Injective (colourValue A) := by
  have hc0 : A.complement ≠ BoolSeq.zero := by
    intro h
    exact h1 (by simpa using congrArg BoolSeq.complement h)
  have hc1 : A.complement ≠ BoolSeq.one := by
    intro h
    exact h0 (by simpa using congrArg BoolSeq.complement h)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [colourValue, boolSeq_zero_ne_one, boolSeq_zero_ne_one.symm,
      Ne.symm hc0, Ne.symm hc1]

theorem complement_ne_self [NeZero n] (A : BoolSeq n) : A.complement ≠ A := by
  intro h
  have he := congrFun h (0 : Fin n)
  cases ha : A (0 : Fin n) <;> simp [BoolSeq.complement, ha] at he

theorem colourValue_ne_source [NeZero n] (A : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one) (i : Fin 3) :
    colourValue A i ≠ A := by
  fin_cases i <;>
    simp [colourValue, Ne.symm h0, Ne.symm h1, complement_ne_self]

noncomputable def ternaryWrite (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3) (A : BoolSeq n) : BoolSeq n := by
  classical
  exact if hA : A ∈ writable g then
    colourValue A (c (sourceClass g ⟨A, hA⟩)) else g A

theorem ternaryWrite_on_source (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3) (A : Source g) :
    ternaryWrite g c A.val = colourValue A.val (c (sourceClass g A)) := by
  simp [ternaryWrite, A.property]

theorem ternaryWrite_outside (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3) {A : BoolSeq n} (hA : A ∉ writable g) :
    ternaryWrite g c A = g A := by
  simp [ternaryWrite, hA]

theorem ternaryWrite_outside_saturated (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3) {A : BoolSeq n} (hA : A ∉ saturatedSources g) :
    ternaryWrite g c A = g A :=
  ternaryWrite_outside g c (fun h => hA h.1)

theorem ternaryWrite_endpoints (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    ternaryWrite g c BoolSeq.zero = g BoolSeq.zero ∧
      ternaryWrite g c BoolSeq.one = g BoolSeq.one :=
  ⟨ternaryWrite_outside_saturated g c (zero_not_mem_saturatedSources g h0),
    ternaryWrite_outside_saturated g c (one_not_mem_saturatedSources g h1)⟩

theorem ternaryWrite_sym_le_endpointEnvelope (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (ternaryWrite g c) ≤ endpointEnvelope g := by
  have hE : endpointEnvelope (ternaryWrite g c) = endpointEnvelope g := by
    simp only [endpointEnvelope, (ternaryWrite_endpoints g c h0 h1).1,
      (ternaryWrite_endpoints g c h0 h1).2]
  rw [← hE]
  exact sym_le_endpointEnvelope _

theorem ternaryWrite_sym_le_frozenGroup (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (ternaryWrite g c) ≤ frozenGroup g := by
  intro σ hσ
  have hE := ternaryWrite_sym_le_endpointEnvelope g c h0 h1 hσ
  refine ⟨hE, ?_⟩
  intro A hA
  have hAσ := mt (saturatedSources_invariant hE A).mp hA
  rw [← ternaryWrite_outside_saturated g c hAσ, hσ A,
    ternaryWrite_outside_saturated g c hA]

theorem ternaryWrite_local_iff (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3) (A : BoolSeq n) :
    LocalAt (frozenGroup g) A (ternaryWrite g c A) ↔ Local g A := by
  by_cases hA : A ∈ writable g
  · rw [ternaryWrite_on_source g c ⟨A, hA⟩]
    exact iff_of_true (colourValue_local _ _ _) hA.2
  · rw [ternaryWrite_outside g c hA]
    rfl

theorem decodedSkeleton_ternaryWrite (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3) :
    decodedSkeleton g (ternaryWrite g c) = skeleton g := by
  ext ⟨A, b⟩
  change (A ∈ saturatedSources g ∧
    ¬ LocalAt (frozenGroup g) A (ternaryWrite g c A) ∧ b = ternaryWrite g c A) ↔
      A ∈ saturatedSources g ∧ ¬ Local g A ∧ b = g A
  rw [ternaryWrite_local_iff]
  by_cases hA : Local g A
  · simp only [hA, not_true_eq_false, false_and, and_false]
  · rw [ternaryWrite_outside g c (fun h => hA h.2)]

theorem ternaryWrite_sym_le_envelope (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (ternaryWrite g c) ≤ envelope g := by
  intro σ hσ
  have hB := ternaryWrite_sym_le_frozenGroup g c h0 h1 hσ
  refine ⟨hB, ?_⟩
  intro A b
  rw [← decodedSkeleton_ternaryWrite g c]
  exact decodedSkeleton_invariant hB hσ A b

theorem ternaryWrite_fpf (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    FixedPointFree (ternaryWrite g c) := by
  letI := neZero_of_no_fixed_zero g h0
  intro A hfix
  by_cases hA : A ∈ writable g
  · rw [ternaryWrite_on_source g c ⟨A, hA⟩] at hfix
    have hp := writable_proper g h0 h1 hA
    exact colourValue_ne_source A hp.1 hp.2 _ hfix
  · rw [ternaryWrite_outside g c hA] at hfix
    exact hA (loops_writable hfix)

theorem ternaryWrite_palette (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3) {A : BoolSeq n} (hA : A ∈ writable g) :
    ternaryWrite g c A = BoolSeq.zero ∨ ternaryWrite g c A = BoolSeq.one ∨
      ternaryWrite g c A = A.complement := by
  rw [ternaryWrite_on_source g c ⟨A, hA⟩]
  generalize c (sourceClass g ⟨A, hA⟩) = i
  fin_cases i <;> simp [colourValue]

theorem ternaryWrite_colour_iff (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (A : Source g) (i : Fin 3) :
    ternaryWrite g c A.val = colourValue A.val i ↔ c (sourceClass g A) = i := by
  letI := neZero_of_no_fixed_zero g h0
  rw [ternaryWrite_on_source]
  have hp := writable_proper g h0 h1 A.property
  exact (colourValue_injective A.val hp.1 hp.2).eq_iff

theorem sym_le_ternaryWrite (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3) : Sym g ≤ Sym (ternaryWrite g c) := by
  intro σ hσ A
  have hP := writable_invariant (sym_le_envelope g hσ) A
  by_cases hA : A ∈ writable g
  · let A' : Source g := ⟨A.rightAct σ, hP.mpr hA⟩
    have hc : sourceClass g A' = sourceClass g ⟨A, hA⟩ :=
      (sourceClass_eq_iff g _ _).mpr (CoabelianFPF.SameOrbit.symm ⟨σ, hσ, rfl⟩)
    rw [ternaryWrite_on_source g c A', ternaryWrite_on_source g c ⟨A, hA⟩, hc]
    exact colourValue_act A σ _
  · rw [ternaryWrite_outside g c hA, ternaryWrite_outside g c (mt hP.mp hA)]
    exact hσ A

section Normal

variable (g : BoolSeq n → BoolSeq n) [(ActualSubgroup g).Normal]

theorem ternaryWrite_sym_preserves_colour (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (σ : envelope g) (hσ : σ.val ∈ Sym (ternaryWrite g c)) :
    ∀ q, c (sourceAction g σ q) = c q := by
  letI := neZero_of_no_fixed_zero g h0
  intro q
  induction q using Quotient.inductionOn with
  | h A =>
    change c (sourceClass g (sourceAct g σ A)) = c (sourceClass g A)
    have hs := (Sym (ternaryWrite g c)).inv_mem hσ A.val
    change ternaryWrite g c (sourceAct g σ A).val =
      (ternaryWrite g c A.val).rightAct σ.val⁻¹ at hs
    rw [ternaryWrite_on_source g c (sourceAct g σ A),
      ternaryWrite_on_source g c A, ← colourValue_act] at hs
    have hp := writable_proper g h0 h1 (sourceAct g σ A).property
    exact colourValue_injective _ hp.1 hp.2 hs

theorem sym_ternaryWrite_of_rigid (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hrigid : ∀ σ ∈ actionImage g, (∀ q, c (σ q) = c q) → σ = 1) :
    Sym (ternaryWrite g c) = Sym g := by
  apply le_antisymm
  · intro σ hσ
    let s : envelope g := ⟨σ, ternaryWrite_sym_le_envelope g c h0 h1 hσ⟩
    have hs : sourceAction g s ∈ actionImage g :=
      ⟨QuotientGroup.mk' (ActualSubgroup g) s, rfl⟩
    exact (sourceAction_eq_one_iff g s).mp
      (hrigid _ hs (ternaryWrite_sym_preserves_colour g c h0 h1 s hσ))
  · exact sym_le_ternaryWrite g c

end Normal
end RefinedTernary

import PermGroupBoolean.Q2fpf.CommonPunctureTransform
import PermGroupBoolean.Q2fpf.FixedLocusComplementRepair

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

namespace BoolSeq

@[simp] theorem xor_one_right (x : BoolSeq n) :
    xor x BoolSeq.one = x.complement := by
  funext i
  cases h : x i <;> simp [xor, BoolSeq.one, BoolSeq.complement, h]

@[simp] theorem xor_one_left (x : BoolSeq n) :
    xor BoolSeq.one x = x.complement := by
  simpa [xor_comm] using xor_one_right (n := n) x

@[simp] theorem xor_complement_right (x : BoolSeq n) :
    xor x x.complement = BoolSeq.one := by
  funext i
  cases h : x i <;> simp [xor, BoolSeq.one, BoolSeq.complement, h]

theorem xor_eq_one_iff_eq_complement (x y : BoolSeq n) :
    xor x y = BoolSeq.one ↔ y = x.complement := by
  constructor
  · intro hxy
    have hxy' : xor x y = xor x x.complement := by
      simpa using hxy.trans (xor_complement_right x).symm
    exact (xor_left_eq_iff x y x.complement).1 hxy'
  · intro hy
    simpa [hy]

end BoolSeq

/-- Characteristic displacement puncture compiler:
on fixed points of `f`, inject puncture `P` as `A △ P`; outside fixed points,
keep the original payload `f A`. -/
def characteristicPunctureCompiler
    (f : BoolSeq n → BoolSeq n) (P : BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  fun A => if f A = A then BoolSeq.xor A P else f A

@[simp] theorem characteristicPunctureCompiler_apply
    (f : BoolSeq n → BoolSeq n) (P : BoolSeq n) (A : BoolSeq n) :
    characteristicPunctureCompiler f P A =
      if f A = A then BoolSeq.xor A P else f A := rfl

@[simp] theorem characteristicPunctureCompiler_of_fixed
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n} {A : BoolSeq n}
    (hA : f A = A) :
    characteristicPunctureCompiler f P A = BoolSeq.xor A P := by
  simp [characteristicPunctureCompiler, hA]

@[simp] theorem characteristicPunctureCompiler_of_nonfixed
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n} {A : BoolSeq n}
    (hA : f A ≠ A) :
    characteristicPunctureCompiler f P A = f A := by
  simp [characteristicPunctureCompiler, hA]

@[simp] theorem characteristicPunctureCompiler_of_mem_fixedLocus
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n} {A : BoolSeq n}
    (hA : A ∈ fixedLocus f) :
    characteristicPunctureCompiler f P A = BoolSeq.xor A P := by
  simpa [fixedLocus] using characteristicPunctureCompiler_of_fixed (f := f) (P := P) (A := A) hA

@[simp] theorem characteristicPunctureCompiler_of_not_mem_fixedLocus
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n} {A : BoolSeq n}
    (hA : A ∉ fixedLocus f) :
    characteristicPunctureCompiler f P A = f A := by
  have hA' : f A ≠ A := by
    simpa [fixedLocus] using hA
  simpa using characteristicPunctureCompiler_of_nonfixed (f := f) (P := P) (A := A) hA'

/-- Displacement of the characteristic puncture compiler at source `A`. -/
def compilerDisplacement
    (f : BoolSeq n → BoolSeq n) (P : BoolSeq n) (A : BoolSeq n) : BoolSeq n :=
  BoolSeq.xor A (characteristicPunctureCompiler f P A)

@[simp] theorem compilerDisplacement_apply
    (f : BoolSeq n → BoolSeq n) (P : BoolSeq n) (A : BoolSeq n) :
    compilerDisplacement f P A = BoolSeq.xor A (characteristicPunctureCompiler f P A) := rfl

/-- Final-visible puncture branch: the displacement fibre
`{A | A △ h(A) = P}` of the compiled map `h`. -/
def punctureBranch
    (f : BoolSeq n → BoolSeq n) (P : BoolSeq n) : Set (BoolSeq n) :=
  {A | compilerDisplacement f P A = P}

@[simp] theorem mem_punctureBranch
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n} {A : BoolSeq n} :
    A ∈ punctureBranch f P ↔ compilerDisplacement f P A = P := Iff.rfl

@[simp] theorem compilerDisplacement_of_fixed
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n} {A : BoolSeq n}
    (hA : f A = A) :
    compilerDisplacement f P A = P := by
  simp [compilerDisplacement, characteristicPunctureCompiler, hA]

@[simp] theorem compilerDisplacement_of_nonfixed
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n} {A : BoolSeq n}
    (hA : f A ≠ A) :
    compilerDisplacement f P A = BoolSeq.xor A (f A) := by
  simp [compilerDisplacement, characteristicPunctureCompiler, hA]

/-- Payload-avoidance premise: outside fixed locus, payload displacement never
hits puncture label `P`. -/
def PayloadAvoidsPuncture
    (f : BoolSeq n → BoolSeq n) (P : BoolSeq n) : Prop :=
  ∀ A : BoolSeq n, f A ≠ A → BoolSeq.xor A (f A) ≠ P

/-- Decoder correctness: under payload avoidance, the final puncture branch is
exactly the fixed locus of the original witness map. -/
theorem punctureBranch_eq_fixedLocus_of_payloadAvoidance
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n}
    (hAvoid : PayloadAvoidsPuncture f P) :
    punctureBranch f P = fixedLocus f := by
  ext A
  constructor
  · intro hA
    by_contra hNotFix
    have hNonfix : f A ≠ A := by simpa [fixedLocus] using hNotFix
    have hDisp : compilerDisplacement f P A = BoolSeq.xor A (f A) :=
      compilerDisplacement_of_nonfixed (f := f) (P := P) (A := A) hNonfix
    have hAeq : compilerDisplacement f P A = P := by
      simpa [punctureBranch] using hA
    have hAeq' : BoolSeq.xor A (f A) = P := by
      rw [hDisp] at hAeq
      exact hAeq
    exact (hAvoid A hNonfix) hAeq'
  · intro hFix
    exact by
      simpa [punctureBranch] using
        compilerDisplacement_of_fixed (f := f) (P := P) (A := A) hFix

theorem characteristicPunctureCompiler_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n}
    (hGmap : IsGMap G f)
    (hPfixed : ∀ σ ∈ G, P.rightAct σ = P) :
    IsGMap G (characteristicPunctureCompiler f P) := by
  intro σ hσ A
  have hFixIff :
      A ∈ fixedLocus f ↔ A.rightAct σ ∈ fixedLocus f :=
    fixedLocus_rightAct_iff_of_isGMap hGmap hσ A
  by_cases hA : f A = A
  · have hAσ : f (A.rightAct σ) = A.rightAct σ := by
      exact (hFixIff.1 (by simpa [fixedLocus] using hA))
    calc
      characteristicPunctureCompiler f P (A.rightAct σ)
          = BoolSeq.xor (A.rightAct σ) P := by
              simp [characteristicPunctureCompiler, hAσ]
      _ = BoolSeq.xor (A.rightAct σ) (P.rightAct σ) := by
            simp [hPfixed σ hσ]
      _ = (BoolSeq.xor A P).rightAct σ := by
            simpa [BoolSeq.xor_rightAct] using (BoolSeq.xor_rightAct A P σ).symm
      _ = (characteristicPunctureCompiler f P A).rightAct σ := by
            simp [characteristicPunctureCompiler, hA]
  · have hAσ : f (A.rightAct σ) ≠ A.rightAct σ := by
      intro hAσ
      apply hA
      exact (hFixIff.2 (by simpa [fixedLocus] using hAσ))
    calc
      characteristicPunctureCompiler f P (A.rightAct σ)
          = f (A.rightAct σ) := by
              simp [characteristicPunctureCompiler, hAσ]
      _ = (f A).rightAct σ := hGmap σ hσ A
      _ = (characteristicPunctureCompiler f P A).rightAct σ := by
            simp [characteristicPunctureCompiler, hA]

theorem characteristicPunctureCompiler_fixedPointFree
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n}
    (hPnonzero : P ≠ BoolSeq.zero) :
    FixedPointFree (characteristicPunctureCompiler f P) := by
  intro A
  by_cases hA : f A = A
  · intro hFix
    have hP0 : P = BoolSeq.zero := by
      have hEval : BoolSeq.xor A P = A := by
        simpa [characteristicPunctureCompiler, hA] using hFix
      have hEq : BoolSeq.xor A P = BoolSeq.xor A BoolSeq.zero := by
        simpa using hEval
      exact (BoolSeq.xor_left_eq_iff A P BoolSeq.zero).1 hEq
    exact hPnonzero hP0
  · simpa [characteristicPunctureCompiler, hA] using hA

theorem compilerDisplacement_rightAct_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (characteristicPunctureCompiler f P))
    (A : BoolSeq n) :
    compilerDisplacement f P (A.rightAct σ) =
      (compilerDisplacement f P A).rightAct σ := by
  calc
    compilerDisplacement f P (A.rightAct σ)
        = BoolSeq.xor (A.rightAct σ)
            (characteristicPunctureCompiler f P (A.rightAct σ)) := rfl
    _ = BoolSeq.xor (A.rightAct σ)
          ((characteristicPunctureCompiler f P A).rightAct σ) := by
            rw [hσ A]
    _ = (BoolSeq.xor A (characteristicPunctureCompiler f P A)).rightAct σ := by
          symm
          exact BoolSeq.xor_rightAct A (characteristicPunctureCompiler f P A) σ
    _ = (compilerDisplacement f P A).rightAct σ := rfl

theorem punctureBranch_rightAct_mem_of_mem_Sym_of_puncture_fixed
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (characteristicPunctureCompiler f P))
    (hPσ : P.rightAct σ = P)
    (A : BoolSeq n) :
    A ∈ punctureBranch f P → A.rightAct σ ∈ punctureBranch f P := by
  intro hA
  have hAeq : compilerDisplacement f P A = P := by
    simpa [punctureBranch] using hA
  have hAeqAct : (compilerDisplacement f P A).rightAct σ = P.rightAct σ := by
    exact congrArg (fun y => y.rightAct σ) hAeq
  have hCov :
      compilerDisplacement f P (A.rightAct σ) =
        (compilerDisplacement f P A).rightAct σ :=
    compilerDisplacement_rightAct_of_mem_Sym (f := f) (P := P) hσ A
  have hDisp :
      compilerDisplacement f P (A.rightAct σ) = P := by
    calc
      compilerDisplacement f P (A.rightAct σ)
          = (compilerDisplacement f P A).rightAct σ := hCov
      _ = P.rightAct σ := hAeqAct
      _ = P := hPσ
  simpa [punctureBranch] using hDisp

theorem punctureBranch_mem_iff_rightAct_of_mem_Sym_of_puncture_fixed
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (characteristicPunctureCompiler f P))
    (hPσ : P.rightAct σ = P)
    (A : BoolSeq n) :
    A ∈ punctureBranch f P ↔ A.rightAct σ ∈ punctureBranch f P := by
  constructor
  · exact punctureBranch_rightAct_mem_of_mem_Sym_of_puncture_fixed
      (f := f) (P := P) hσ hPσ A
  · intro hAσ
    have hσinv : σ⁻¹ ∈ Sym (characteristicPunctureCompiler f P) :=
      (Sym (characteristicPunctureCompiler f P)).inv_mem hσ
    have hPσinv : P.rightAct σ⁻¹ = P := by
      have h := congrArg (fun y => y.rightAct σ⁻¹) hPσ
      simpa [← BoolSeq.rightAct_mul] using h.symm
    have hA :
        (A.rightAct σ).rightAct σ⁻¹ ∈ punctureBranch f P :=
      punctureBranch_rightAct_mem_of_mem_Sym_of_puncture_fixed
        (f := f) (P := P) hσinv hPσinv (A.rightAct σ) hAσ
    simpa [← BoolSeq.rightAct_mul] using hA

theorem mem_relationStabilizer_punctureBranch_of_mem_Sym_of_puncture_fixed
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (characteristicPunctureCompiler f P))
    (hPσ : P.rightAct σ = P) :
    σ ∈ relationStabilizer (punctureBranch f P) := by
  intro A
  exact punctureBranch_mem_iff_rightAct_of_mem_Sym_of_puncture_fixed
    (f := f) (P := P) hσ hPσ A

/-- Final-visible recognizability/stability premise: every symmetry of the
final compiled map preserves the puncture branch setwise. -/
def FinalPunctureBranchDecoderStable
    (f : BoolSeq n → BoolSeq n) (P : BoolSeq n) : Prop :=
  Sym (characteristicPunctureCompiler f P) ≤ relationStabilizer (punctureBranch f P)

theorem finalPunctureBranchDecoderStable_of_symmetryFixesP
    {f : BoolSeq n → BoolSeq n} {P : BoolSeq n}
    (hFixesP :
      ∀ σ : Equiv.Perm (Fin n), σ ∈ Sym (characteristicPunctureCompiler f P) →
        P.rightAct σ = P) :
    FinalPunctureBranchDecoderStable f P := by
  intro σ hσ
  exact mem_relationStabilizer_punctureBranch_of_mem_Sym_of_puncture_fixed
    (f := f) (P := P) hσ (hFixesP σ hσ)

theorem finalPunctureBranchDecoderStable_one
    (f : BoolSeq n → BoolSeq n) :
    FinalPunctureBranchDecoderStable f BoolSeq.one := by
  refine finalPunctureBranchDecoderStable_of_symmetryFixesP (f := f) (P := BoolSeq.one) ?_
  intro σ hσ
  simp [one_rightAct]

theorem mem_Sym_of_mem_Sym_characteristicPunctureCompiler_of_fixedLocus_stable_iff
    {f : BoolSeq n → BoolSeq n}
    {P : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσCompiler : σ ∈ Sym (characteristicPunctureCompiler f P))
    (hStable : ∀ A : BoolSeq n, A ∈ fixedLocus f ↔ A.rightAct σ ∈ fixedLocus f) :
    σ ∈ Sym f := by
  intro A
  by_cases hFix : f A = A
  · have hFixσ : f (A.rightAct σ) = A.rightAct σ := by
      exact (hStable A).1 (by simpa [fixedLocus] using hFix)
    calc
      f (A.rightAct σ) = A.rightAct σ := hFixσ
      _ = (f A).rightAct σ := by simpa [hFix]
  · have hNotMem : A ∉ fixedLocus f := by
      simpa [fixedLocus] using hFix
    have hNotMemσ : A.rightAct σ ∉ fixedLocus f := by
      intro hMemσ
      exact hNotMem ((hStable A).2 hMemσ)
    have hFixσ : f (A.rightAct σ) ≠ A.rightAct σ := by
      simpa [fixedLocus] using hNotMemσ
    calc
      f (A.rightAct σ)
          = characteristicPunctureCompiler f P (A.rightAct σ) := by
              simp [characteristicPunctureCompiler, hFixσ]
      _ = (characteristicPunctureCompiler f P A).rightAct σ := hσCompiler A
      _ = (f A).rightAct σ := by
            simp [characteristicPunctureCompiler, hFix]

theorem mem_Sym_of_mem_Sym_characteristicPunctureCompiler_of_mem_relationStabilizer
    {f : BoolSeq n → BoolSeq n}
    {P : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσCompiler : σ ∈ Sym (characteristicPunctureCompiler f P))
    (hStable : σ ∈ relationStabilizer (fixedLocus f)) :
    σ ∈ Sym f := by
  exact mem_Sym_of_mem_Sym_characteristicPunctureCompiler_of_fixedLocus_stable_iff
    (f := f) (P := P) hσCompiler hStable

/-- Main exactness endpoint:
from an exact witness `Sym f = G`, payload-avoidance, and final branch
recognizability, the characteristic puncture compiler is again exact with
symmetry group exactly `G`. -/
theorem Sym_characteristicPunctureCompiler_eq_of_exactWitness
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    {P : BoolSeq n}
    (hSymf : Sym f = G)
    (hPfixed : ∀ σ ∈ G, P.rightAct σ = P)
    (hAvoid : PayloadAvoidsPuncture f P)
    (hDecoder : FinalPunctureBranchDecoderStable f P) :
    Sym (characteristicPunctureCompiler f P) = G := by
  apply le_antisymm
  · intro σ hσ
    have hEqBranch : punctureBranch f P = fixedLocus f :=
      punctureBranch_eq_fixedLocus_of_payloadAvoidance (f := f) (P := P) hAvoid
    have hσStableFixed : σ ∈ relationStabilizer (fixedLocus f) := by
      simpa [hEqBranch] using hDecoder hσ
    have hσf : σ ∈ Sym f :=
      mem_Sym_of_mem_Sym_characteristicPunctureCompiler_of_mem_relationStabilizer
        (f := f) (P := P) hσ hσStableFixed
    simpa [hSymf] using hσf
  · have hGmapf : IsGMap G f := isGMap_of_Sym_eq hSymf
    exact IsGMap.le_Sym <|
      characteristicPunctureCompiler_isGMap
        (G := G) (f := f) (P := P) hGmapf hPfixed

/-- FPF representability endpoint obtained from an exact witness and the
physical puncture premises. -/
theorem FPFRepresentable_of_exactWitness_characteristicPunctureCompiler
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    {P : BoolSeq n}
    (hSymf : Sym f = G)
    (hPfixed : ∀ σ ∈ G, P.rightAct σ = P)
    (hPnonzero : P ≠ BoolSeq.zero)
    (hAvoid : PayloadAvoidsPuncture f P)
    (hDecoder : FinalPunctureBranchDecoderStable f P) :
    FPFRepresentable G := by
  refine ⟨
    characteristicPunctureCompiler f P,
    Sym_characteristicPunctureCompiler_eq_of_exactWitness
      (G := G) (f := f) (P := P) hSymf hPfixed hAvoid hDecoder,
    characteristicPunctureCompiler_fixedPointFree (f := f) (P := P) hPnonzero⟩

/-- Direct complement-repair physical premise:
outside fixed points, payload is never `Aᶜ`. -/
def NoComplementPayload (f : BoolSeq n → BoolSeq n) : Prop :=
  ∀ A : BoolSeq n, f A ≠ A → f A ≠ A.complement

theorem payloadAvoidsPuncture_one_of_noComplementPayload
    {f : BoolSeq n → BoolSeq n}
    (hNoComp : NoComplementPayload f) :
    PayloadAvoidsPuncture f BoolSeq.one := by
  intro A hNonfix hDisp
  have hComp : f A = A.complement :=
    (BoolSeq.xor_eq_one_iff_eq_complement A (f A)).1 hDisp
  exact (hNoComp A hNonfix) hComp

theorem characteristicPunctureCompiler_one_eq_fixedLocusComplementRepair
    (f : BoolSeq n → BoolSeq n) :
    characteristicPunctureCompiler f BoolSeq.one = fixedLocusComplementRepair f := by
  funext A
  by_cases hA : f A = A
  · simp [characteristicPunctureCompiler, fixedLocusComplementRepair, hA]
  · simp [characteristicPunctureCompiler, fixedLocusComplementRepair, hA]

/-- Direct complement-repair exactness under the sharp physical premise
`nonfixed → non-complement payload`. -/
theorem Sym_fixedLocusComplementRepair_eq_of_noComplementPayload
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSymf : Sym f = G)
    (hNoComp : NoComplementPayload f) :
    Sym (fixedLocusComplementRepair f) = G := by
  have hSymCompiler :
      Sym (characteristicPunctureCompiler f BoolSeq.one) = G :=
    Sym_characteristicPunctureCompiler_eq_of_exactWitness
      (G := G) (f := f) (P := BoolSeq.one)
      hSymf
      (by intro σ hσ; simp [one_rightAct])
      (payloadAvoidsPuncture_one_of_noComplementPayload (f := f) hNoComp)
      (finalPunctureBranchDecoderStable_one (f := f))
  simpa [characteristicPunctureCompiler_one_eq_fixedLocusComplementRepair] using hSymCompiler

/-- Direct complement-repair endpoint to `FPFRepresentable`, using the existing
`fixedLocusComplementRepair` map under the same physical premise. -/
theorem FPFRepresentable_of_symm_eq_of_noComplementPayload
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSymf : Sym f = G)
    (hNoComp : NoComplementPayload f) :
    FPFRepresentable G := by
  refine ⟨
    fixedLocusComplementRepair f,
    Sym_fixedLocusComplementRepair_eq_of_noComplementPayload
      (G := G) (f := f) hSymf hNoComp,
    fixedLocusComplementRepair_fixedPointFree (n := n) f⟩

end PermGroupBoolean.Q2fpf

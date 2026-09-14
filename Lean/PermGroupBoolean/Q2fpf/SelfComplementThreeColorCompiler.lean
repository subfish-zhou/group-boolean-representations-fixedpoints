import PermGroupBoolean.Q2fpf.FixedOrbitReplacement
import Mathlib.Tactic.FinCases

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Transparent complement-closure predicate for a source set. -/
def ComplementClosed (S : Set (BoolSeq n)) : Prop :=
  ∀ ⦃x : BoolSeq n⦄, x ∈ S → x.complement ∈ S

/-- Every source channel in a finite family is complement-closed. -/
def SourceFamilyComplementClosed {k : ℕ}
    (O : Fin k → Set (BoolSeq n)) : Prop :=
  ∀ i : Fin k, ComplementClosed (O i)

/-- Literal source-side visibility condition used by the final-visible theorems:
all source points avoid both `zero` and `one`. -/
def SourceFamilyAvoidsZeroOne {k : ℕ}
    (O : Fin k → Set (BoolSeq n)) : Prop :=
  ∀ i : Fin k, ∀ x ∈ O i, x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one

/-- Literal outside visibility condition for payload separation:
outside the source union, payload values avoid the three source signatures
`zero`, `one`, and `x.complement`. -/
def OutsidePayloadAvoidsThreeSignatures {k : ℕ}
    (f : BoolSeq n → BoolSeq n) (O : Fin k → Set (BoolSeq n)) : Prop :=
  ∀ x, x ∉ fixedOrbitBatchSource O →
    f x ≠ BoolSeq.zero ∧ f x ≠ BoolSeq.one ∧ f x ≠ x.complement

/-- Three-way target chooser attached to a source channel color:
`0 ↦ zero`, `1 ↦ one`, `2 ↦ complement`. -/
def selfComplementThreeColorTarget {k : ℕ}
    (color : Fin k → Fin 3) (i : Fin k) (x : BoolSeq n) : BoolSeq n :=
  if color i = 0 then BoolSeq.zero
  else if color i = 1 then BoolSeq.one
  else x.complement

private theorem fin3_cases (c : Fin 3) :
    c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

@[simp] theorem selfComplementThreeColorTarget_eq_zero {k : ℕ}
    {color : Fin k → Fin 3} {i : Fin k} {x : BoolSeq n}
    (h0 : color i = 0) :
    selfComplementThreeColorTarget color i x = BoolSeq.zero := by
  simp [selfComplementThreeColorTarget, h0]

@[simp] theorem selfComplementThreeColorTarget_eq_one {k : ℕ}
    {color : Fin k → Fin 3} {i : Fin k} {x : BoolSeq n}
    (h1 : color i = 1) :
    selfComplementThreeColorTarget color i x = BoolSeq.one := by
  by_cases h0 : color i = 0
  · have h01 : (0 : Fin 3) = 1 := h0.symm.trans h1
    exact False.elim ((by decide : (0 : Fin 3) ≠ 1) h01)
  · simp [selfComplementThreeColorTarget, h1]

@[simp] theorem selfComplementThreeColorTarget_eq_complement {k : ℕ}
    {color : Fin k → Fin 3} {i : Fin k} {x : BoolSeq n}
    (h2 : color i = 2) :
    selfComplementThreeColorTarget color i x = x.complement := by
  have h0 : color i ≠ 0 := by simpa [h2]
  have h1 : color i ≠ 1 := by simpa [h2]
  simp [selfComplementThreeColorTarget, h0, h1]

theorem selfComplementThreeColorTarget_groundNatural {k : ℕ}
    (color : Fin k → Fin 3) (i : Fin k) :
    GroundNaturalTarget (selfComplementThreeColorTarget (n := n) color i) := by
  rcases fin3_cases (color i) with hci | hci | hci
  · intro x σ
    simp [selfComplementThreeColorTarget, hci]
  · intro x σ
    simp [selfComplementThreeColorTarget, hci]
  · intro x σ
    simp [selfComplementThreeColorTarget, hci, complement_rightAct]

/-- Payload compiler with source-side three-color overwrite and outside payload
fallback. -/
noncomputable def selfComplementThreeColorCompiler {k : ℕ}
    (f : BoolSeq n → BoolSeq n)
    (O : Fin k → Set (BoolSeq n))
    (color : Fin k → Fin 3) :
    BoolSeq n → BoolSeq n :=
  replaceFixedOrbitsWithTargets f O (selfComplementThreeColorTarget color)

@[simp] theorem selfComplementThreeColorCompiler_of_mem {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    {i : Fin k} {x : BoolSeq n}
    (hx : x ∈ O i) :
    selfComplementThreeColorCompiler f O color x =
      selfComplementThreeColorTarget color i x := by
  simpa [selfComplementThreeColorCompiler] using
    (replaceFixedOrbitsWithTargets_of_mem
      (n := n) (k := k) (f := f) (O := O)
      (t := selfComplementThreeColorTarget color) hDisj hx)

@[simp] theorem selfComplementThreeColorCompiler_of_not_mem {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {x : BoolSeq n}
    (hx : x ∉ fixedOrbitBatchSource O) :
    selfComplementThreeColorCompiler f O color x = f x := by
  simpa [selfComplementThreeColorCompiler] using
    (replaceFixedOrbitsWithTargets_of_not_mem
      (n := n) (k := k) (f := f) (O := O)
      (t := selfComplementThreeColorTarget color) hx)

theorem selfComplementThreeColorCompiler_eq_zero_of_mem_colorZero {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    {i : Fin k} (hci : color i = 0) {x : BoolSeq n}
    (hx : x ∈ O i) :
    selfComplementThreeColorCompiler f O color x = BoolSeq.zero := by
  rw [selfComplementThreeColorCompiler_of_mem (f := f) (O := O) (color := color) hDisj hx]
  simpa [hci] using selfComplementThreeColorTarget_eq_zero (color := color) (i := i) (x := x) hci

theorem selfComplementThreeColorCompiler_eq_one_of_mem_colorOne {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    {i : Fin k} (hci : color i = 1) {x : BoolSeq n}
    (hx : x ∈ O i) :
    selfComplementThreeColorCompiler f O color x = BoolSeq.one := by
  rw [selfComplementThreeColorCompiler_of_mem (f := f) (O := O) (color := color) hDisj hx]
  simpa [hci] using selfComplementThreeColorTarget_eq_one (color := color) (i := i) (x := x) hci

theorem selfComplementThreeColorCompiler_eq_complement_of_mem_colorTwo {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    {i : Fin k} (hci : color i = 2) {x : BoolSeq n}
    (hx : x ∈ O i) :
    selfComplementThreeColorCompiler f O color x = x.complement := by
  rw [selfComplementThreeColorCompiler_of_mem (f := f) (O := O) (color := color) hDisj hx]
  simpa [hci] using
    selfComplementThreeColorTarget_eq_complement (color := color) (i := i) (x := x) hci

theorem selfComplementThreeColorCompiler_eq_payload_of_not_mem_source {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {x : BoolSeq n}
    (hx : x ∉ fixedOrbitBatchSource O) :
    selfComplementThreeColorCompiler f O color x = f x :=
  selfComplementThreeColorCompiler_of_not_mem (f := f) (O := O) (color := color) hx

/-- Literal color-0 source locus. -/
def colorZeroLocus {k : ℕ}
    (O : Fin k → Set (BoolSeq n))
    (color : Fin k → Fin 3) : Set (BoolSeq n) :=
  {x | ∃ i : Fin k, color i = 0 ∧ x ∈ O i}

/-- Literal color-1 source locus. -/
def colorOneLocus {k : ℕ}
    (O : Fin k → Set (BoolSeq n))
    (color : Fin k → Fin 3) : Set (BoolSeq n) :=
  {x | ∃ i : Fin k, color i = 1 ∧ x ∈ O i}

/-- Literal color-2 source locus. -/
def colorTwoLocus {k : ℕ}
    (O : Fin k → Set (BoolSeq n))
    (color : Fin k → Fin 3) : Set (BoolSeq n) :=
  {x | ∃ i : Fin k, color i = 2 ∧ x ∈ O i}

@[simp] theorem mem_colorZeroLocus {k : ℕ}
    {O : Fin k → Set (BoolSeq n)} {color : Fin k → Fin 3} {x : BoolSeq n} :
    x ∈ colorZeroLocus O color ↔ ∃ i : Fin k, color i = 0 ∧ x ∈ O i := Iff.rfl

@[simp] theorem mem_colorOneLocus {k : ℕ}
    {O : Fin k → Set (BoolSeq n)} {color : Fin k → Fin 3} {x : BoolSeq n} :
    x ∈ colorOneLocus O color ↔ ∃ i : Fin k, color i = 1 ∧ x ∈ O i := Iff.rfl

@[simp] theorem mem_colorTwoLocus {k : ℕ}
    {O : Fin k → Set (BoolSeq n)} {color : Fin k → Fin 3} {x : BoolSeq n} :
    x ∈ colorTwoLocus O color ↔ ∃ i : Fin k, color i = 2 ∧ x ∈ O i := Iff.rfl

theorem mem_fixedOrbitBatchSource_iff_mem_colorLoci {k : ℕ}
    (O : Fin k → Set (BoolSeq n))
    (color : Fin k → Fin 3)
    (x : BoolSeq n) :
    x ∈ fixedOrbitBatchSource O ↔
      x ∈ colorZeroLocus O color ∨
      x ∈ colorOneLocus O color ∨
      x ∈ colorTwoLocus O color := by
  constructor
  · intro hx
    rcases hx with ⟨i, hxi⟩
    rcases fin3_cases (color i) with hci | hci | hci
    · exact Or.inl ⟨i, hci, hxi⟩
    · exact Or.inr <| Or.inl ⟨i, hci, hxi⟩
    · exact Or.inr <| Or.inr ⟨i, hci, hxi⟩
  · intro hx
    rcases hx with hx0 | hx1
    · rcases hx0 with ⟨i, -, hxi⟩
      exact ⟨i, hxi⟩
    · rcases hx1 with hx1 | hx2
      · rcases hx1 with ⟨i, -, hxi⟩
        exact ⟨i, hxi⟩
      · rcases hx2 with ⟨i, -, hxi⟩
        exact ⟨i, hxi⟩

theorem colorZeroLocus_invariant {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hOinv : ∀ i : Fin k, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i) :
    ∀ x ∈ colorZeroLocus O color, ∀ σ ∈ G,
      x.rightAct σ ∈ colorZeroLocus O color := by
  intro x hx σ hσ
  rcases hx with ⟨i, hci, hxi⟩
  exact ⟨i, hci, hOinv i x hxi σ hσ⟩

theorem colorOneLocus_invariant {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hOinv : ∀ i : Fin k, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i) :
    ∀ x ∈ colorOneLocus O color, ∀ σ ∈ G,
      x.rightAct σ ∈ colorOneLocus O color := by
  intro x hx σ hσ
  rcases hx with ⟨i, hci, hxi⟩
  exact ⟨i, hci, hOinv i x hxi σ hσ⟩

theorem colorTwoLocus_invariant {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hOinv : ∀ i : Fin k, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i) :
    ∀ x ∈ colorTwoLocus O color, ∀ σ ∈ G,
      x.rightAct σ ∈ colorTwoLocus O color := by
  intro x hx σ hσ
  rcases hx with ⟨i, hci, hxi⟩
  exact ⟨i, hci, hOinv i x hxi σ hσ⟩

theorem colorZeroLocus_complementClosed {k : ℕ}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hClosed : SourceFamilyComplementClosed O) :
    ComplementClosed (colorZeroLocus O color) := by
  intro x hx
  rcases hx with ⟨i, hci, hxi⟩
  exact ⟨i, hci, hClosed i hxi⟩

theorem colorOneLocus_complementClosed {k : ℕ}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hClosed : SourceFamilyComplementClosed O) :
    ComplementClosed (colorOneLocus O color) := by
  intro x hx
  rcases hx with ⟨i, hci, hxi⟩
  exact ⟨i, hci, hClosed i hxi⟩

theorem colorTwoLocus_complementClosed {k : ℕ}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hClosed : SourceFamilyComplementClosed O) :
    ComplementClosed (colorTwoLocus O color) := by
  intro x hx
  rcases hx with ⟨i, hci, hxi⟩
  exact ⟨i, hci, hClosed i hxi⟩

theorem selfComplementThreeColorCompiler_G_equivariant {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hPayload : IsGMap G f)
    (hOinv : ∀ i : Fin k, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i) :
    IsGMap G (selfComplementThreeColorCompiler f O color) := by
  refine replaceFixedOrbitsWithTargets_G_equivariant_of_groundNatural
    (n := n) (k := k) (G := G) (f := f) (O := O)
    (t := selfComplementThreeColorTarget color)
    hDisj hPayload hOinv ?_
  intro i
  exact selfComplementThreeColorTarget_groundNatural (color := color) i

theorem selfComplementThreeColorCompiler_fixedPointFree {k : ℕ}
    [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutside : ∀ x, x ∉ fixedOrbitBatchSource O → f x ≠ x) :
    FixedPointFree (selfComplementThreeColorCompiler f O color) := by
  refine replaceFixedOrbitsWithTargets_fixedPointFree
    (n := n) (k := k) (f := f) (O := O)
    (t := selfComplementThreeColorTarget color)
    hDisj ?_ hOutside
  intro i x hx
  rcases fin3_cases (color i) with hci | hci | hci
  · have hx0 : x ≠ BoolSeq.zero := (hSourceAvoid i x hx).1
    intro hEq
    exact hx0 (by simpa [selfComplementThreeColorTarget, hci] using hEq.symm)
  · have hx1 : x ≠ BoolSeq.one := (hSourceAvoid i x hx).2
    intro hEq
    exact hx1 (by simpa [selfComplementThreeColorTarget, hci] using hEq.symm)
  · simpa [selfComplementThreeColorTarget, hci] using complement_ne_self (n := n) x

private theorem eq_zero_of_complement_eq_one
    {x : BoolSeq n} (h : x.complement = BoolSeq.one) :
    x = BoolSeq.zero := by
  have h' := congrArg BoolSeq.complement h
  simpa using h'

theorem colorZeroLocus_iff_compiler_eq_zero {k : ℕ}
    [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideVisible : OutsidePayloadAvoidsThreeSignatures f O)
    (x : BoolSeq n) :
    x ∈ colorZeroLocus O color ↔
      selfComplementThreeColorCompiler f O color x = BoolSeq.zero := by
  constructor
  · rintro ⟨i, hci, hxi⟩
    exact selfComplementThreeColorCompiler_eq_zero_of_mem_colorZero
      (f := f) (O := O) (color := color) hDisj hci hxi
  · intro hxZero
    by_cases hxBatch : x ∈ fixedOrbitBatchSource O
    · rcases hxBatch with ⟨i, hxi⟩
      rcases fin3_cases (color i) with hci | hci | hci
      · exact ⟨i, hci, hxi⟩
      · have hOneEqZero : (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
          have hComp :
              selfComplementThreeColorTarget color i x = BoolSeq.zero := by
            simpa [selfComplementThreeColorCompiler_of_mem
              (f := f) (O := O) (color := color) hDisj hxi] using hxZero
          simpa [selfComplementThreeColorTarget, hci] using hComp
        exact (one_ne_zero (n := n) hOneEqZero).elim
      · have hCompZero : x.complement = BoolSeq.zero := by
          have hComp :
              selfComplementThreeColorTarget color i x = BoolSeq.zero := by
            simpa [selfComplementThreeColorCompiler_of_mem
              (f := f) (O := O) (color := color) hDisj hxi] using hxZero
          simpa [selfComplementThreeColorTarget, hci] using hComp
        have hxOne : x = BoolSeq.one := (complement_eq_zero_iff x).1 hCompZero
        exact ((hSourceAvoid i x hxi).2 hxOne).elim
    · have hPayloadZero : f x = BoolSeq.zero := by
        simpa [selfComplementThreeColorCompiler_of_not_mem
          (f := f) (O := O) (color := color) hxBatch] using hxZero
      exact ((hOutsideVisible x hxBatch).1 hPayloadZero).elim

theorem colorOneLocus_iff_compiler_eq_one {k : ℕ}
    [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideVisible : OutsidePayloadAvoidsThreeSignatures f O)
    (x : BoolSeq n) :
    x ∈ colorOneLocus O color ↔
      selfComplementThreeColorCompiler f O color x = BoolSeq.one := by
  constructor
  · rintro ⟨i, hci, hxi⟩
    exact selfComplementThreeColorCompiler_eq_one_of_mem_colorOne
      (f := f) (O := O) (color := color) hDisj hci hxi
  · intro hxOne
    by_cases hxBatch : x ∈ fixedOrbitBatchSource O
    · rcases hxBatch with ⟨i, hxi⟩
      rcases fin3_cases (color i) with hci | hci | hci
      · have hZeroEqOne : (BoolSeq.zero : BoolSeq n) = BoolSeq.one := by
          have hComp :
              selfComplementThreeColorTarget color i x = BoolSeq.one := by
            simpa [selfComplementThreeColorCompiler_of_mem
              (f := f) (O := O) (color := color) hDisj hxi] using hxOne
          simpa [selfComplementThreeColorTarget, hci] using hComp
        exact (one_ne_zero (n := n) hZeroEqOne.symm).elim
      · exact ⟨i, hci, hxi⟩
      · have hCompOne : x.complement = BoolSeq.one := by
          have hComp :
              selfComplementThreeColorTarget color i x = BoolSeq.one := by
            simpa [selfComplementThreeColorCompiler_of_mem
              (f := f) (O := O) (color := color) hDisj hxi] using hxOne
          simpa [selfComplementThreeColorTarget, hci] using hComp
        have hxZero : x = BoolSeq.zero := eq_zero_of_complement_eq_one hCompOne
        exact ((hSourceAvoid i x hxi).1 hxZero).elim
    · have hPayloadOne : f x = BoolSeq.one := by
        simpa [selfComplementThreeColorCompiler_of_not_mem
          (f := f) (O := O) (color := color) hxBatch] using hxOne
      exact ((hOutsideVisible x hxBatch).2.1 hPayloadOne).elim

theorem colorTwoLocus_iff_compiler_eq_complement {k : ℕ}
    [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideVisible : OutsidePayloadAvoidsThreeSignatures f O)
    (x : BoolSeq n) :
    x ∈ colorTwoLocus O color ↔
      selfComplementThreeColorCompiler f O color x = x.complement := by
  constructor
  · rintro ⟨i, hci, hxi⟩
    exact selfComplementThreeColorCompiler_eq_complement_of_mem_colorTwo
      (f := f) (O := O) (color := color) hDisj hci hxi
  · intro hxComp
    by_cases hxBatch : x ∈ fixedOrbitBatchSource O
    · rcases hxBatch with ⟨i, hxi⟩
      rcases fin3_cases (color i) with hci | hci | hci
      · have hCompZero : x.complement = BoolSeq.zero := by
          have hComp :
              selfComplementThreeColorTarget color i x = x.complement := by
            simpa [selfComplementThreeColorCompiler_of_mem
              (f := f) (O := O) (color := color) hDisj hxi] using hxComp
          simpa [selfComplementThreeColorTarget, hci] using hComp.symm
        have hxOne : x = BoolSeq.one := (complement_eq_zero_iff x).1 hCompZero
        exact ((hSourceAvoid i x hxi).2 hxOne).elim
      · have hCompOne : x.complement = BoolSeq.one := by
          have hComp :
              selfComplementThreeColorTarget color i x = x.complement := by
            simpa [selfComplementThreeColorCompiler_of_mem
              (f := f) (O := O) (color := color) hDisj hxi] using hxComp
          simpa [selfComplementThreeColorTarget, hci] using hComp.symm
        have hxZero : x = BoolSeq.zero := eq_zero_of_complement_eq_one hCompOne
        exact ((hSourceAvoid i x hxi).1 hxZero).elim
      · exact ⟨i, hci, hxi⟩
    · have hPayloadComp : f x = x.complement := by
        simpa [selfComplementThreeColorCompiler_of_not_mem
          (f := f) (O := O) (color := color) hxBatch] using hxComp
      exact ((hOutsideVisible x hxBatch).2.2 hPayloadComp).elim

theorem selfComplementThreeColorCompiler_finalVisible {k : ℕ}
    [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideVisible : OutsidePayloadAvoidsThreeSignatures f O) :
    (∀ x, x ∈ colorZeroLocus O color ↔
      selfComplementThreeColorCompiler f O color x = BoolSeq.zero) ∧
    (∀ x, x ∈ colorOneLocus O color ↔
      selfComplementThreeColorCompiler f O color x = BoolSeq.one) ∧
    (∀ x, x ∈ colorTwoLocus O color ↔
      selfComplementThreeColorCompiler f O color x = x.complement) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact colorZeroLocus_iff_compiler_eq_zero
      (f := f) (O := O) (color := color) hDisj hSourceAvoid hOutsideVisible x
  · intro x
    exact colorOneLocus_iff_compiler_eq_one
      (f := f) (O := O) (color := color) hDisj hSourceAvoid hOutsideVisible x
  · intro x
    exact colorTwoLocus_iff_compiler_eq_complement
      (f := f) (O := O) (color := color) hDisj hSourceAvoid hOutsideVisible x

theorem mem_relationStabilizer_colorZeroLocus_of_mem_Sym_of_finalVisible {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {σ : Equiv.Perm (Fin n)}
    (hVis :
      ∀ x, x ∈ colorZeroLocus O color ↔
        selfComplementThreeColorCompiler f O color x = BoolSeq.zero)
    (hσ : σ ∈ Sym (selfComplementThreeColorCompiler f O color)) :
    σ ∈ relationStabilizer (colorZeroLocus O color) := by
  intro x
  constructor
  · intro hx
    have hxVal :
        selfComplementThreeColorCompiler f O color x = BoolSeq.zero := (hVis x).1 hx
    have hEq :
        selfComplementThreeColorCompiler f O color (x.rightAct σ) = BoolSeq.zero := by
      calc
        selfComplementThreeColorCompiler f O color (x.rightAct σ) =
            (selfComplementThreeColorCompiler f O color x).rightAct σ := hσ x
        _ = (BoolSeq.zero : BoolSeq n).rightAct σ := by simpa [hxVal]
        _ = BoolSeq.zero := by simp
    exact (hVis (x.rightAct σ)).2 hEq
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (selfComplementThreeColorCompiler f O color) :=
      (Sym (selfComplementThreeColorCompiler f O color)).inv_mem hσ
    have hxσVal :
        selfComplementThreeColorCompiler f O color (x.rightAct σ) = BoolSeq.zero :=
      (hVis (x.rightAct σ)).1 hxσ
    have hEq :
        selfComplementThreeColorCompiler f O color x = BoolSeq.zero := by
      calc
        selfComplementThreeColorCompiler f O color x =
            (selfComplementThreeColorCompiler f O color (x.rightAct σ)).rightAct σ⁻¹ := by
              simpa [← BoolSeq.rightAct_mul] using hσinv (x.rightAct σ)
        _ = (BoolSeq.zero : BoolSeq n).rightAct σ⁻¹ := by simpa [hxσVal]
        _ = BoolSeq.zero := by simp
    exact (hVis x).2 hEq

theorem mem_relationStabilizer_colorOneLocus_of_mem_Sym_of_finalVisible {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {σ : Equiv.Perm (Fin n)}
    (hVis :
      ∀ x, x ∈ colorOneLocus O color ↔
        selfComplementThreeColorCompiler f O color x = BoolSeq.one)
    (hσ : σ ∈ Sym (selfComplementThreeColorCompiler f O color)) :
    σ ∈ relationStabilizer (colorOneLocus O color) := by
  intro x
  constructor
  · intro hx
    have hxVal :
        selfComplementThreeColorCompiler f O color x = BoolSeq.one := (hVis x).1 hx
    have hEq :
        selfComplementThreeColorCompiler f O color (x.rightAct σ) = BoolSeq.one := by
      calc
        selfComplementThreeColorCompiler f O color (x.rightAct σ) =
            (selfComplementThreeColorCompiler f O color x).rightAct σ := hσ x
        _ = (BoolSeq.one : BoolSeq n).rightAct σ := by simpa [hxVal]
        _ = BoolSeq.one := by simp
    exact (hVis (x.rightAct σ)).2 hEq
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (selfComplementThreeColorCompiler f O color) :=
      (Sym (selfComplementThreeColorCompiler f O color)).inv_mem hσ
    have hxσVal :
        selfComplementThreeColorCompiler f O color (x.rightAct σ) = BoolSeq.one :=
      (hVis (x.rightAct σ)).1 hxσ
    have hEq :
        selfComplementThreeColorCompiler f O color x = BoolSeq.one := by
      calc
        selfComplementThreeColorCompiler f O color x =
            (selfComplementThreeColorCompiler f O color (x.rightAct σ)).rightAct σ⁻¹ := by
              simpa [← BoolSeq.rightAct_mul] using hσinv (x.rightAct σ)
        _ = (BoolSeq.one : BoolSeq n).rightAct σ⁻¹ := by simpa [hxσVal]
        _ = BoolSeq.one := by simp
    exact (hVis x).2 hEq

theorem mem_relationStabilizer_colorTwoLocus_of_mem_Sym_of_finalVisible {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {σ : Equiv.Perm (Fin n)}
    (hVis :
      ∀ x, x ∈ colorTwoLocus O color ↔
        selfComplementThreeColorCompiler f O color x = x.complement)
    (hσ : σ ∈ Sym (selfComplementThreeColorCompiler f O color)) :
    σ ∈ relationStabilizer (colorTwoLocus O color) := by
  intro x
  constructor
  · intro hx
    have hxVal :
        selfComplementThreeColorCompiler f O color x = x.complement := (hVis x).1 hx
    have hEq :
        selfComplementThreeColorCompiler f O color (x.rightAct σ) =
          (x.rightAct σ).complement := by
      calc
        selfComplementThreeColorCompiler f O color (x.rightAct σ) =
            (selfComplementThreeColorCompiler f O color x).rightAct σ := hσ x
        _ = (x.complement).rightAct σ := by simpa [hxVal]
        _ = (x.rightAct σ).complement := by
          simpa [complement_rightAct] using (complement_rightAct x σ).symm
    exact (hVis (x.rightAct σ)).2 hEq
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (selfComplementThreeColorCompiler f O color) :=
      (Sym (selfComplementThreeColorCompiler f O color)).inv_mem hσ
    have hxσVal :
        selfComplementThreeColorCompiler f O color (x.rightAct σ) =
          (x.rightAct σ).complement :=
      (hVis (x.rightAct σ)).1 hxσ
    have hEq :
        selfComplementThreeColorCompiler f O color x = x.complement := by
      calc
        selfComplementThreeColorCompiler f O color x =
            (selfComplementThreeColorCompiler f O color (x.rightAct σ)).rightAct σ⁻¹ := by
              simpa [← BoolSeq.rightAct_mul] using hσinv (x.rightAct σ)
        _ = ((x.rightAct σ).complement).rightAct σ⁻¹ := by simpa [hxσVal]
        _ = (x.complement.rightAct σ).rightAct σ⁻¹ := by
              simpa [complement_rightAct]
        _ = x.complement := by
              rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    exact (hVis x).2 hEq

/-- Stabilizer recovered from the three literal color loci. -/
def coloredFamilyStabilizer {k : ℕ}
    (O : Fin k → Set (BoolSeq n))
    (color : Fin k → Fin 3) :
    Subgroup (Equiv.Perm (Fin n)) :=
  (relationStabilizer (colorZeroLocus O color) ⊓
    relationStabilizer (colorOneLocus O color)) ⊓
    relationStabilizer (colorTwoLocus O color)

theorem mem_coloredFamilyStabilizer_of_mem_Sym_of_finalVisible {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {σ : Equiv.Perm (Fin n)}
    (hVis0 :
      ∀ x, x ∈ colorZeroLocus O color ↔
        selfComplementThreeColorCompiler f O color x = BoolSeq.zero)
    (hVis1 :
      ∀ x, x ∈ colorOneLocus O color ↔
        selfComplementThreeColorCompiler f O color x = BoolSeq.one)
    (hVis2 :
      ∀ x, x ∈ colorTwoLocus O color ↔
        selfComplementThreeColorCompiler f O color x = x.complement)
    (hσ : σ ∈ Sym (selfComplementThreeColorCompiler f O color)) :
    σ ∈ coloredFamilyStabilizer O color := by
  refine ⟨?_, ?_⟩
  · exact ⟨mem_relationStabilizer_colorZeroLocus_of_mem_Sym_of_finalVisible
      (f := f) (O := O) (color := color) hVis0 hσ,
      mem_relationStabilizer_colorOneLocus_of_mem_Sym_of_finalVisible
        (f := f) (O := O) (color := color) hVis1 hσ⟩
  · exact mem_relationStabilizer_colorTwoLocus_of_mem_Sym_of_finalVisible
      (f := f) (O := O) (color := color) hVis2 hσ

theorem mem_coloredFamilyStabilizer_of_mem_Sym {k : ℕ}
    [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {σ : Equiv.Perm (Fin n)}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideVisible : OutsidePayloadAvoidsThreeSignatures f O)
    (hσ : σ ∈ Sym (selfComplementThreeColorCompiler f O color)) :
    σ ∈ coloredFamilyStabilizer O color := by
  have hVis := selfComplementThreeColorCompiler_finalVisible
    (f := f) (O := O) (color := color) hDisj hSourceAvoid hOutsideVisible
  exact mem_coloredFamilyStabilizer_of_mem_Sym_of_finalVisible
    (f := f) (O := O) (color := color) hVis.1 hVis.2.1 hVis.2.2 hσ

theorem mem_fixedOrbitBatchSource_iff_rightAct_mem_of_mem_coloredFamilyStabilizer {k : ℕ}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ coloredFamilyStabilizer O color)
    (x : BoolSeq n) :
    x ∈ fixedOrbitBatchSource O ↔ x.rightAct σ ∈ fixedOrbitBatchSource O := by
  have hσ0 : σ ∈ relationStabilizer (colorZeroLocus O color) := hσ.1.1
  have hσ1 : σ ∈ relationStabilizer (colorOneLocus O color) := hσ.1.2
  have hσ2 : σ ∈ relationStabilizer (colorTwoLocus O color) := hσ.2
  constructor
  · intro hx
    rcases (mem_fixedOrbitBatchSource_iff_mem_colorLoci O color x).1 hx with hx0 | hx1
    · exact (mem_fixedOrbitBatchSource_iff_mem_colorLoci O color (x.rightAct σ)).2 <|
        Or.inl ((hσ0 x).1 hx0)
    · rcases hx1 with hx1 | hx2
      · exact (mem_fixedOrbitBatchSource_iff_mem_colorLoci O color (x.rightAct σ)).2 <|
          Or.inr <| Or.inl ((hσ1 x).1 hx1)
      · exact (mem_fixedOrbitBatchSource_iff_mem_colorLoci O color (x.rightAct σ)).2 <|
          Or.inr <| Or.inr ((hσ2 x).1 hx2)
  · intro hxσ
    rcases (mem_fixedOrbitBatchSource_iff_mem_colorLoci O color (x.rightAct σ)).1 hxσ with
      hx0 | hx1
    · exact (mem_fixedOrbitBatchSource_iff_mem_colorLoci O color x).2 <|
        Or.inl ((hσ0 x).2 hx0)
    · rcases hx1 with hx1 | hx2
      · exact (mem_fixedOrbitBatchSource_iff_mem_colorLoci O color x).2 <|
          Or.inr <| Or.inl ((hσ1 x).2 hx1)
      · exact (mem_fixedOrbitBatchSource_iff_mem_colorLoci O color x).2 <|
          Or.inr <| Or.inr ((hσ2 x).2 hx2)

/-- Explicit outside payload literal graph:
it records payload values only outside the source union. -/
def outsidePayloadLiteralGraph {k : ℕ}
    (f : BoolSeq n → BoolSeq n)
    (O : Fin k → Set (BoolSeq n)) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∉ fixedOrbitBatchSource O ∧ p.2 = f p.1}

/-- Explicit outside payload stabilizer (graph stabilizer in `⊤`). -/
def outsidePayloadStabilizer {k : ℕ}
    (f : BoolSeq n → BoolSeq n)
    (O : Fin k → Set (BoolSeq n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  graphStabIn ⊤ (outsidePayloadLiteralGraph f O)

theorem preservesPairwise_outsidePayloadLiteralGraph_of_mem_Sym_and_colored {k : ℕ}
    (f : BoolSeq n → BoolSeq n)
    (O : Fin k → Set (BoolSeq n))
    (color : Fin k → Fin 3)
    {σ : Equiv.Perm (Fin n)}
    (hσSym : σ ∈ Sym (selfComplementThreeColorCompiler f O color))
    (hσColor : σ ∈ coloredFamilyStabilizer O color) :
    preservesPairwise (outsidePayloadLiteralGraph f O) σ := by
  intro p hp
  rcases hp with ⟨hxOut, hy⟩
  have hxOutσ : p.1.rightAct σ ∉ fixedOrbitBatchSource O := by
    intro hxIn
    exact hxOut ((mem_fixedOrbitBatchSource_iff_rightAct_mem_of_mem_coloredFamilyStabilizer
      (O := O) (color := color) hσColor p.1).2 hxIn)
  refine ⟨hxOutσ, ?_⟩
  have hPayload :
      f (p.1.rightAct σ) = (f p.1).rightAct σ := by
    calc
      f (p.1.rightAct σ) =
          selfComplementThreeColorCompiler f O color (p.1.rightAct σ) := by
            symm
            exact selfComplementThreeColorCompiler_of_not_mem
              (f := f) (O := O) (color := color) hxOutσ
      _ = (selfComplementThreeColorCompiler f O color p.1).rightAct σ := hσSym p.1
      _ = (f p.1).rightAct σ := by
            simpa [selfComplementThreeColorCompiler_of_not_mem
              (f := f) (O := O) (color := color) hxOut]
  simpa [hy] using hPayload.symm

theorem mem_outsidePayloadStabilizer_of_mem_Sym_and_colored {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {σ : Equiv.Perm (Fin n)}
    (hσSym : σ ∈ Sym (selfComplementThreeColorCompiler f O color))
    (hσColor : σ ∈ coloredFamilyStabilizer O color) :
    σ ∈ outsidePayloadStabilizer f O := by
  let Γ := outsidePayloadLiteralGraph f O
  refine (graphStabIn_mem_iff ⊤ Γ σ).2 ?_
  refine ⟨trivial, ?_, ?_⟩
  · simpa [Γ] using preservesPairwise_outsidePayloadLiteralGraph_of_mem_Sym_and_colored
      (f := f) (O := O) (color := color) hσSym hσColor
  · have hσInvSym : σ⁻¹ ∈ Sym (selfComplementThreeColorCompiler f O color) :=
      (Sym (selfComplementThreeColorCompiler f O color)).inv_mem hσSym
    have hσInvColor : σ⁻¹ ∈ coloredFamilyStabilizer O color :=
      (coloredFamilyStabilizer O color).inv_mem hσColor
    simpa [Γ] using preservesPairwise_outsidePayloadLiteralGraph_of_mem_Sym_and_colored
      (f := f) (O := O) (color := color) hσInvSym hσInvColor

theorem mem_outsidePayloadStabilizer_of_mem_Sym {k : ℕ}
    [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideVisible : OutsidePayloadAvoidsThreeSignatures f O)
    {σ : Equiv.Perm (Fin n)}
    (hσSym : σ ∈ Sym (selfComplementThreeColorCompiler f O color)) :
    σ ∈ outsidePayloadStabilizer f O := by
  have hσColor : σ ∈ coloredFamilyStabilizer O color :=
    mem_coloredFamilyStabilizer_of_mem_Sym
      (f := f) (O := O) (color := color)
      hDisj hSourceAvoid hOutsideVisible hσSym
  exact mem_outsidePayloadStabilizer_of_mem_Sym_and_colored
    (f := f) (O := O) (color := color) hσSym hσColor

/-- Headline exactness: if the literal colored-source stabilizer and explicit
outside payload stabilizer meet exactly at `G`, then the compiled map has
exactly symmetry group `G`. -/
theorem Sym_selfComplementThreeColorCompiler_eq_of_colored_outside_exact {k : ℕ}
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hPayload : IsGMap G f)
    (hOinv : ∀ i : Fin k, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideVisible : OutsidePayloadAvoidsThreeSignatures f O)
    (hExact :
      coloredFamilyStabilizer O color ⊓ outsidePayloadStabilizer f O = G) :
    Sym (selfComplementThreeColorCompiler f O color) = G := by
  apply le_antisymm
  · intro σ hσ
    have hσColor : σ ∈ coloredFamilyStabilizer O color :=
      mem_coloredFamilyStabilizer_of_mem_Sym
        (f := f) (O := O) (color := color)
        hDisj hSourceAvoid hOutsideVisible hσ
    have hσOutside : σ ∈ outsidePayloadStabilizer f O :=
      mem_outsidePayloadStabilizer_of_mem_Sym
        (f := f) (O := O) (color := color)
        hDisj hSourceAvoid hOutsideVisible hσ
    have hσInf : σ ∈ coloredFamilyStabilizer O color ⊓ outsidePayloadStabilizer f O :=
      ⟨hσColor, hσOutside⟩
    simpa [hExact] using hσInf
  · exact IsGMap.le_Sym
      (selfComplementThreeColorCompiler_G_equivariant
        (f := f) (O := O) (color := color) hDisj hPayload hOinv)

/-- Complement-background wrapper: outside the source union, payload is forced
to `x.complement`. -/
noncomputable def selfComplementThreeColorCompilerComplementBackground {k : ℕ}
    (O : Fin k → Set (BoolSeq n))
    (color : Fin k → Fin 3) :
    BoolSeq n → BoolSeq n :=
  selfComplementThreeColorCompiler (fun x => x.complement) O color

@[simp] theorem selfComplementThreeColorCompilerComplementBackground_of_not_mem {k : ℕ}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    {x : BoolSeq n}
    (hx : x ∉ fixedOrbitBatchSource O) :
    selfComplementThreeColorCompilerComplementBackground O color x = x.complement := by
  simpa [selfComplementThreeColorCompilerComplementBackground] using
    (selfComplementThreeColorCompiler_of_not_mem
      (f := fun y => y.complement) (O := O) (color := color) hx)

theorem selfComplementThreeColorCompilerComplementBackground_G_equivariant {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hOinv : ∀ i : Fin k, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i) :
    IsGMap G (selfComplementThreeColorCompilerComplementBackground O color) := by
  have hComp : IsGMap G (fun x : BoolSeq n => x.complement) :=
    isGMap_of_groundNaturalTarget groundNaturalTarget_complement
  simpa [selfComplementThreeColorCompilerComplementBackground] using
    (selfComplementThreeColorCompiler_G_equivariant
      (f := fun x : BoolSeq n => x.complement)
      (O := O) (color := color) hDisj hComp hOinv)

theorem selfComplementThreeColorCompilerComplementBackground_fixedPointFree {k : ℕ}
    [NeZero n]
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O) :
    FixedPointFree (selfComplementThreeColorCompilerComplementBackground O color) := by
  simpa [selfComplementThreeColorCompilerComplementBackground] using
    (selfComplementThreeColorCompiler_fixedPointFree
      (f := fun x : BoolSeq n => x.complement)
      (O := O) (color := color)
      hDisj hSourceAvoid
      (fun x _ => complement_ne_self (n := n) x))

theorem colorZeroLocus_iff_compilerComplementBackground_eq_zero {k : ℕ}
    [NeZero n]
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideNotOne : ∀ x, x ∉ fixedOrbitBatchSource O → x ≠ BoolSeq.one)
    (x : BoolSeq n) :
    x ∈ colorZeroLocus O color ↔
      selfComplementThreeColorCompilerComplementBackground O color x = BoolSeq.zero := by
  constructor
  · rintro ⟨i, hci, hxi⟩
    exact selfComplementThreeColorCompiler_eq_zero_of_mem_colorZero
      (f := fun y => y.complement) (O := O) (color := color) hDisj hci hxi
  · intro hxZero
    by_cases hxBatch : x ∈ fixedOrbitBatchSource O
    · rcases hxBatch with ⟨i, hxi⟩
      rcases fin3_cases (color i) with hci | hci | hci
      · exact ⟨i, hci, hxi⟩
      · have hOneEqZero : (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
          have hComp :
              selfComplementThreeColorTarget color i x = BoolSeq.zero := by
            simpa [selfComplementThreeColorCompilerComplementBackground,
              selfComplementThreeColorCompiler_of_mem
                (f := fun y => y.complement) (O := O) (color := color) hDisj hxi] using hxZero
          simpa [selfComplementThreeColorTarget, hci] using hComp
        exact (one_ne_zero (n := n) hOneEqZero).elim
      · have hCompZero : x.complement = BoolSeq.zero := by
          have hComp :
              selfComplementThreeColorTarget color i x = BoolSeq.zero := by
            simpa [selfComplementThreeColorCompilerComplementBackground,
              selfComplementThreeColorCompiler_of_mem
                (f := fun y => y.complement) (O := O) (color := color) hDisj hxi] using hxZero
          simpa [selfComplementThreeColorTarget, hci] using hComp
        have hxOne : x = BoolSeq.one := (complement_eq_zero_iff x).1 hCompZero
        exact ((hSourceAvoid i x hxi).2 hxOne).elim
    · have hCompZero : x.complement = BoolSeq.zero := by
        simpa [selfComplementThreeColorCompilerComplementBackground,
          selfComplementThreeColorCompiler_of_not_mem
            (f := fun y => y.complement) (O := O) (color := color) hxBatch] using hxZero
      have hxOne : x = BoolSeq.one := (complement_eq_zero_iff x).1 hCompZero
      exact (hOutsideNotOne x hxBatch hxOne).elim

theorem colorOneLocus_iff_compilerComplementBackground_eq_one {k : ℕ}
    [NeZero n]
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideNotZero : ∀ x, x ∉ fixedOrbitBatchSource O → x ≠ BoolSeq.zero)
    (x : BoolSeq n) :
    x ∈ colorOneLocus O color ↔
      selfComplementThreeColorCompilerComplementBackground O color x = BoolSeq.one := by
  constructor
  · rintro ⟨i, hci, hxi⟩
    exact selfComplementThreeColorCompiler_eq_one_of_mem_colorOne
      (f := fun y => y.complement) (O := O) (color := color) hDisj hci hxi
  · intro hxOne
    by_cases hxBatch : x ∈ fixedOrbitBatchSource O
    · rcases hxBatch with ⟨i, hxi⟩
      rcases fin3_cases (color i) with hci | hci | hci
      · have hZeroEqOne : (BoolSeq.zero : BoolSeq n) = BoolSeq.one := by
          have hComp :
              selfComplementThreeColorTarget color i x = BoolSeq.one := by
            simpa [selfComplementThreeColorCompilerComplementBackground,
              selfComplementThreeColorCompiler_of_mem
                (f := fun y => y.complement) (O := O) (color := color) hDisj hxi] using hxOne
          simpa [selfComplementThreeColorTarget, hci] using hComp
        exact (one_ne_zero (n := n) hZeroEqOne.symm).elim
      · exact ⟨i, hci, hxi⟩
      · have hCompOne : x.complement = BoolSeq.one := by
          have hComp :
              selfComplementThreeColorTarget color i x = BoolSeq.one := by
            simpa [selfComplementThreeColorCompilerComplementBackground,
              selfComplementThreeColorCompiler_of_mem
                (f := fun y => y.complement) (O := O) (color := color) hDisj hxi] using hxOne
          simpa [selfComplementThreeColorTarget, hci] using hComp
        have hxZero : x = BoolSeq.zero := eq_zero_of_complement_eq_one hCompOne
        exact ((hSourceAvoid i x hxi).1 hxZero).elim
    · have hCompOne : x.complement = BoolSeq.one := by
        simpa [selfComplementThreeColorCompilerComplementBackground,
          selfComplementThreeColorCompiler_of_not_mem
            (f := fun y => y.complement) (O := O) (color := color) hxBatch] using hxOne
      have hxZero : x = BoolSeq.zero := eq_zero_of_complement_eq_one hCompOne
      exact (hOutsideNotZero x hxBatch hxZero).elim

theorem compilerComplementBackground_eq_complement_iff_colorTwo_or_outside {k : ℕ}
    [NeZero n]
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (x : BoolSeq n) :
    selfComplementThreeColorCompilerComplementBackground O color x = x.complement ↔
      x ∈ colorTwoLocus O color ∨ x ∉ fixedOrbitBatchSource O := by
  constructor
  · intro hxComp
    by_cases hxBatch : x ∈ fixedOrbitBatchSource O
    · rcases hxBatch with ⟨i, hxi⟩
      rcases fin3_cases (color i) with hci | hci | hci
      · have hCompZero : x.complement = BoolSeq.zero := by
          have hComp :
              selfComplementThreeColorTarget color i x = x.complement := by
            simpa [selfComplementThreeColorCompilerComplementBackground,
              selfComplementThreeColorCompiler_of_mem
                (f := fun y => y.complement) (O := O) (color := color) hDisj hxi] using hxComp
          simpa [selfComplementThreeColorTarget, hci] using hComp.symm
        have hxOne : x = BoolSeq.one := (complement_eq_zero_iff x).1 hCompZero
        exact False.elim ((hSourceAvoid i x hxi).2 hxOne)
      · have hCompOne : x.complement = BoolSeq.one := by
          have hComp :
              selfComplementThreeColorTarget color i x = x.complement := by
            simpa [selfComplementThreeColorCompilerComplementBackground,
              selfComplementThreeColorCompiler_of_mem
                (f := fun y => y.complement) (O := O) (color := color) hDisj hxi] using hxComp
          simpa [selfComplementThreeColorTarget, hci] using hComp.symm
        have hxZero : x = BoolSeq.zero := eq_zero_of_complement_eq_one hCompOne
        exact False.elim ((hSourceAvoid i x hxi).1 hxZero)
      · exact Or.inl ⟨i, hci, hxi⟩
    · exact Or.inr hxBatch
  · intro hx
    rcases hx with hx2 | hxOut
    · rcases hx2 with ⟨i, hci, hxi⟩
      exact selfComplementThreeColorCompiler_eq_complement_of_mem_colorTwo
        (f := fun y => y.complement) (O := O) (color := color) hDisj hci hxi
    · exact selfComplementThreeColorCompilerComplementBackground_of_not_mem
        (O := O) (color := color) hxOut

theorem selfComplementThreeColorCompilerComplementBackground_finalVisible {k : ℕ}
    [NeZero n]
    {O : Fin k → Set (BoolSeq n)}
    {color : Fin k → Fin 3}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hSourceAvoid : SourceFamilyAvoidsZeroOne O)
    (hOutsideNotZero : ∀ x, x ∉ fixedOrbitBatchSource O → x ≠ BoolSeq.zero)
    (hOutsideNotOne : ∀ x, x ∉ fixedOrbitBatchSource O → x ≠ BoolSeq.one) :
    (∀ x, x ∈ colorZeroLocus O color ↔
      selfComplementThreeColorCompilerComplementBackground O color x = BoolSeq.zero) ∧
    (∀ x, x ∈ colorOneLocus O color ↔
      selfComplementThreeColorCompilerComplementBackground O color x = BoolSeq.one) ∧
    (∀ x,
      selfComplementThreeColorCompilerComplementBackground O color x = x.complement ↔
        x ∈ colorTwoLocus O color ∨ x ∉ fixedOrbitBatchSource O) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact colorZeroLocus_iff_compilerComplementBackground_eq_zero
      (O := O) (color := color) hDisj hSourceAvoid hOutsideNotOne x
  · intro x
    exact colorOneLocus_iff_compilerComplementBackground_eq_one
      (O := O) (color := color) hDisj hSourceAvoid hOutsideNotZero x
  · intro x
    exact compilerComplementBackground_eq_complement_iff_colorTwo_or_outside
      (O := O) (color := color) hDisj hSourceAvoid x

end PermGroupBoolean.Q2fpf

import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.LowerShadowStorage

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Honest non-endpoint/disjointness hypotheses for the zero/one/complement
three-color relation compiler. -/
def zeroOneComplementThreeColorRelationAdmissible
    (R0 R1 : Set (BoolSeq n)) : Prop :=
  Disjoint R0 R1 ∧
    (BoolSeq.zero : BoolSeq n) ∉ R0 ∧
    (BoolSeq.one : BoolSeq n) ∉ R0 ∧
    (BoolSeq.zero : BoolSeq n) ∉ R1 ∧
    (BoolSeq.one : BoolSeq n) ∉ R1

theorem zeroOneComplementThreeColorRelationAdmissible.disjoint
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    Disjoint R0 R1 :=
  h.1

theorem zeroOneComplementThreeColorRelationAdmissible.zero_not_mem_left
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    (BoolSeq.zero : BoolSeq n) ∉ R0 :=
  h.2.1

theorem zeroOneComplementThreeColorRelationAdmissible.one_not_mem_left
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    (BoolSeq.one : BoolSeq n) ∉ R0 :=
  h.2.2.1

theorem zeroOneComplementThreeColorRelationAdmissible.zero_not_mem_right
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    (BoolSeq.zero : BoolSeq n) ∉ R1 :=
  h.2.2.2.1

theorem zeroOneComplementThreeColorRelationAdmissible.one_not_mem_right
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    (BoolSeq.one : BoolSeq n) ∉ R1 :=
  h.2.2.2.2

/-- The literal three-branch compiler:
`R0 ↦ zero`, `R1 ↦ one`, complement elsewhere. -/
noncomputable def zeroOneComplementThreeColorRelationCompiler
    (R0 R1 : Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx0 : x ∈ R0 then BoolSeq.zero
    else if hx1 : x ∈ R1 then BoolSeq.one
    else x.complement

@[simp] theorem zeroOneComplementThreeColorRelationCompiler_of_mem_R0
    {R0 R1 : Set (BoolSeq n)} {x : BoolSeq n}
    (hx0 : x ∈ R0) :
    zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero := by
  simp [zeroOneComplementThreeColorRelationCompiler, hx0]

@[simp] theorem zeroOneComplementThreeColorRelationCompiler_of_not_mem_R0_of_mem_R1
    {R0 R1 : Set (BoolSeq n)} {x : BoolSeq n}
    (hx0 : x ∉ R0) (hx1 : x ∈ R1) :
    zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one := by
  simp [zeroOneComplementThreeColorRelationCompiler, hx0, hx1]

@[simp] theorem zeroOneComplementThreeColorRelationCompiler_of_not_mem_R0_of_not_mem_R1
    {R0 R1 : Set (BoolSeq n)} {x : BoolSeq n}
    (hx0 : x ∉ R0) (hx1 : x ∉ R1) :
    zeroOneComplementThreeColorRelationCompiler R0 R1 x = x.complement := by
  simp [zeroOneComplementThreeColorRelationCompiler, hx0, hx1]

@[simp] theorem zeroOneComplementThreeColorRelationCompiler_zero
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    zeroOneComplementThreeColorRelationCompiler R0 R1 (BoolSeq.zero : BoolSeq n) =
      BoolSeq.one := by
  simp [zeroOneComplementThreeColorRelationCompiler,
    h.zero_not_mem_left, h.zero_not_mem_right]

@[simp] theorem zeroOneComplementThreeColorRelationCompiler_one
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    zeroOneComplementThreeColorRelationCompiler R0 R1 (BoolSeq.one : BoolSeq n) =
      BoolSeq.zero := by
  simp [zeroOneComplementThreeColorRelationCompiler,
    h.one_not_mem_left, h.one_not_mem_right]

private theorem zeroOneComplementThreeColorRelation_complement_eq_one_iff
    (x : BoolSeq n) :
    x.complement = BoolSeq.one ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    have h' := congrArg BoolSeq.complement h
    simpa using h'
  · intro h
    subst h
    simp

theorem zeroOneComplementThreeColorRelationCompiler_eq_zero_iff
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1)
    {x : BoolSeq n} :
    zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero ↔
      x ∈ R0 ∨ x = BoolSeq.one := by
  constructor
  · intro hx
    by_cases hx0 : x ∈ R0
    · exact Or.inl hx0
    · by_cases hx1 : x ∈ R1
      · have honezero : (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
          simpa [zeroOneComplementThreeColorRelationCompiler, hx0, hx1] using hx
        exact False.elim ((one_ne_zero (n := n)) honezero)
      · have hComp : x.complement = BoolSeq.zero := by
          simpa [zeroOneComplementThreeColorRelationCompiler, hx0, hx1] using hx
        exact Or.inr ((complement_eq_zero_iff x).1 hComp)
  · intro hx
    rcases hx with hx0 | hx1
    · exact zeroOneComplementThreeColorRelationCompiler_of_mem_R0 hx0
    · subst hx1
      exact zeroOneComplementThreeColorRelationCompiler_one h

theorem zeroOneComplementThreeColorRelationCompiler_eq_one_iff
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1)
    {x : BoolSeq n} :
    zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one ↔
      x ∈ R1 ∨ x = BoolSeq.zero := by
  constructor
  · intro hx
    by_cases hx0 : x ∈ R0
    · have hzeroone : (BoolSeq.zero : BoolSeq n) = BoolSeq.one := by
        simpa [zeroOneComplementThreeColorRelationCompiler, hx0] using hx
      exact False.elim ((one_ne_zero (n := n)) hzeroone.symm)
    · by_cases hx1 : x ∈ R1
      · exact Or.inl hx1
      · have hComp : x.complement = BoolSeq.one := by
          simpa [zeroOneComplementThreeColorRelationCompiler, hx0, hx1] using hx
        exact Or.inr
          ((zeroOneComplementThreeColorRelation_complement_eq_one_iff x).1 hComp)
  · intro hx
    rcases hx with hx1 | hx0
    · exact
        zeroOneComplementThreeColorRelationCompiler_of_not_mem_R0_of_mem_R1
          (by
            intro hx0
            exact (Set.disjoint_left.mp h.disjoint hx0 hx1).elim)
          hx1
    · subst hx0
      exact zeroOneComplementThreeColorRelationCompiler_zero h

theorem zeroOneComplementThreeColorRelationCompiler_eq_zero_iff_of_ne_one
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1)
    {x : BoolSeq n} (hx1 : x ≠ BoolSeq.one) :
    zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero ↔
      x ∈ R0 := by
  rw [zeroOneComplementThreeColorRelationCompiler_eq_zero_iff (n := n) h]
  constructor
  · intro hx
    rcases hx with hx0 | hx1'
    · exact hx0
    · exact False.elim (hx1 hx1')
  · intro hx0
    exact Or.inl hx0

theorem zeroOneComplementThreeColorRelationCompiler_eq_one_iff_of_ne_zero
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1)
    {x : BoolSeq n} (hx0 : x ≠ BoolSeq.zero) :
    zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one ↔
      x ∈ R1 := by
  rw [zeroOneComplementThreeColorRelationCompiler_eq_one_iff (n := n) h]
  constructor
  · intro hx
    rcases hx with hx1 | hx0'
    · exact hx1
    · exact False.elim (hx0 hx0')
  · intro hx1
    exact Or.inl hx1

theorem zeroOneComplementThreeColorRelationCompiler_zeroFibre_eq
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    {x : BoolSeq n |
        zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero} =
      R0 ∪ ({BoolSeq.one} : Set (BoolSeq n)) := by
  ext x
  rw [Set.mem_setOf]
  constructor
  · intro hx
    rcases (zeroOneComplementThreeColorRelationCompiler_eq_zero_iff (n := n) h).1 hx with
      hx0 | hx1
    · exact Or.inl hx0
    · exact Or.inr hx1
  · intro hx
    rcases hx with hx0 | hx1
    · exact
        (zeroOneComplementThreeColorRelationCompiler_eq_zero_iff (n := n) h).2
          (Or.inl hx0)
    · exact
        (zeroOneComplementThreeColorRelationCompiler_eq_zero_iff (n := n) h).2
          (Or.inr hx1)

theorem zeroOneComplementThreeColorRelationCompiler_oneFibre_eq
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    {x : BoolSeq n |
        zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one} =
      R1 ∪ ({BoolSeq.zero} : Set (BoolSeq n)) := by
  ext x
  rw [Set.mem_setOf]
  constructor
  · intro hx
    rcases (zeroOneComplementThreeColorRelationCompiler_eq_one_iff (n := n) h).1 hx with
      hx1 | hx0
    · exact Or.inl hx1
    · exact Or.inr hx0
  · intro hx
    rcases hx with hx1 | hx0
    · exact
        (zeroOneComplementThreeColorRelationCompiler_eq_one_iff (n := n) h).2
          (Or.inl hx1)
    · exact
        (zeroOneComplementThreeColorRelationCompiler_eq_one_iff (n := n) h).2
          (Or.inr hx0)

theorem zeroOneComplementThreeColorRelationCompiler_fixedPointFree
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    FixedPointFree (zeroOneComplementThreeColorRelationCompiler R0 R1) := by
  intro x
  by_cases hx0 : x ∈ R0
  · have hxne : x ≠ BoolSeq.zero := by
      intro hZero
      exact h.zero_not_mem_left (hZero ▸ hx0)
    simpa [zeroOneComplementThreeColorRelationCompiler, hx0, eq_comm] using hxne
  · by_cases hx1 : x ∈ R1
    · have hxne : x ≠ BoolSeq.one := by
        intro hOne
        exact h.one_not_mem_right (hOne ▸ hx1)
      simpa [zeroOneComplementThreeColorRelationCompiler, hx0, hx1, eq_comm] using hxne
    · simpa [zeroOneComplementThreeColorRelationCompiler, hx0, hx1] using
        complement_ne_self (n := n) x

theorem zeroOneComplementThreeColorRelationCompiler_isGMap
    {R0 R1 : Set (BoolSeq n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG0 : G ≤ relationStabilizer R0)
    (hG1 : G ≤ relationStabilizer R1) :
    IsGMap G (zeroOneComplementThreeColorRelationCompiler R0 R1) := by
  intro σ hσ x
  have hR0 : x ∈ R0 ↔ x.rightAct σ ∈ R0 := (hG0 hσ) x
  have hR1 : x ∈ R1 ↔ x.rightAct σ ∈ R1 := (hG1 hσ) x
  by_cases hx0 : x ∈ R0
  · have hxσ0 : x.rightAct σ ∈ R0 := hR0.1 hx0
    simp [zeroOneComplementThreeColorRelationCompiler, hx0, hxσ0]
  · by_cases hx1 : x ∈ R1
    · have hxσ0 : x.rightAct σ ∉ R0 := by
        intro hxσ0
        exact hx0 (hR0.2 hxσ0)
      have hxσ1 : x.rightAct σ ∈ R1 := hR1.1 hx1
      simp [zeroOneComplementThreeColorRelationCompiler, hx0, hx1, hxσ0, hxσ1]
    · have hxσ0 : x.rightAct σ ∉ R0 := by
        intro hxσ0
        exact hx0 (hR0.2 hxσ0)
      have hxσ1 : x.rightAct σ ∉ R1 := by
        intro hxσ1
        exact hx1 (hR1.2 hxσ1)
      simp [zeroOneComplementThreeColorRelationCompiler, hx0, hx1, hxσ0, hxσ1,
        complement_rightAct]

theorem zeroOneComplementThreeColorRelation_mem_R0_rightAct_of_mem_Sym
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (zeroOneComplementThreeColorRelationCompiler R0 R1))
    {x : BoolSeq n} (hx : x ∈ R0) :
    x.rightAct σ ∈ R0 := by
  have hxEval :
      zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero :=
    zeroOneComplementThreeColorRelationCompiler_of_mem_R0 hx
  have hxσEval :
      zeroOneComplementThreeColorRelationCompiler R0 R1 (x.rightAct σ) = BoolSeq.zero := by
    calc
      zeroOneComplementThreeColorRelationCompiler R0 R1 (x.rightAct σ)
          = (zeroOneComplementThreeColorRelationCompiler R0 R1 x).rightAct σ := hσ x
      _ = (BoolSeq.zero : BoolSeq n).rightAct σ := by simp [hxEval]
      _ = BoolSeq.zero := by simp
  have hxσne1 : x.rightAct σ ≠ BoolSeq.one := by
    intro hxσ1
    have hx1 : x = BoolSeq.one := (rightAct_eq_one_iff x σ).1 hxσ1
    exact h.one_not_mem_left (hx1 ▸ hx)
  exact
    (zeroOneComplementThreeColorRelationCompiler_eq_zero_iff_of_ne_one
      (n := n) h hxσne1).1 hxσEval

theorem zeroOneComplementThreeColorRelation_mem_R1_rightAct_of_mem_Sym
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (zeroOneComplementThreeColorRelationCompiler R0 R1))
    {x : BoolSeq n} (hx : x ∈ R1) :
    x.rightAct σ ∈ R1 := by
  have hx0 : x ∉ R0 := by
    intro hx0
    exact (Set.disjoint_left.mp h.disjoint hx0 hx).elim
  have hxEval :
      zeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one :=
    zeroOneComplementThreeColorRelationCompiler_of_not_mem_R0_of_mem_R1 hx0 hx
  have hxσEval :
      zeroOneComplementThreeColorRelationCompiler R0 R1 (x.rightAct σ) = BoolSeq.one := by
    calc
      zeroOneComplementThreeColorRelationCompiler R0 R1 (x.rightAct σ)
          = (zeroOneComplementThreeColorRelationCompiler R0 R1 x).rightAct σ := hσ x
      _ = (BoolSeq.one : BoolSeq n).rightAct σ := by simp [hxEval]
      _ = BoolSeq.one := by simp
  have hxσne0 : x.rightAct σ ≠ BoolSeq.zero := by
    intro hxσ0
    have hx0' : x = BoolSeq.zero := (rightAct_eq_zero_iff x σ).1 hxσ0
    exact h.zero_not_mem_right (hx0' ▸ hx)
  exact
    (zeroOneComplementThreeColorRelationCompiler_eq_one_iff_of_ne_zero
      (n := n) h hxσne0).1 hxσEval

theorem zeroOneComplementThreeColorRelation_mem_relationStabilizer_R0_of_mem_Sym
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (zeroOneComplementThreeColorRelationCompiler R0 R1)) :
    σ ∈ relationStabilizer R0 := by
  intro x
  constructor
  · exact zeroOneComplementThreeColorRelation_mem_R0_rightAct_of_mem_Sym h hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (zeroOneComplementThreeColorRelationCompiler R0 R1) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ R0 :=
      zeroOneComplementThreeColorRelation_mem_R0_rightAct_of_mem_Sym h hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem zeroOneComplementThreeColorRelation_mem_relationStabilizer_R1_of_mem_Sym
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (zeroOneComplementThreeColorRelationCompiler R0 R1)) :
    σ ∈ relationStabilizer R1 := by
  intro x
  constructor
  · exact zeroOneComplementThreeColorRelation_mem_R1_rightAct_of_mem_Sym h hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (zeroOneComplementThreeColorRelationCompiler R0 R1) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ R1 :=
      zeroOneComplementThreeColorRelation_mem_R1_rightAct_of_mem_Sym h hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem Sym_zeroOneComplementThreeColorRelationCompiler_le_relationStabilizer_inf_relationStabilizer
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    Sym (zeroOneComplementThreeColorRelationCompiler R0 R1) ≤
      relationStabilizer R0 ⊓ relationStabilizer R1 := by
  intro σ hσ
  exact ⟨
    zeroOneComplementThreeColorRelation_mem_relationStabilizer_R0_of_mem_Sym h hσ,
    zeroOneComplementThreeColorRelation_mem_relationStabilizer_R1_of_mem_Sym h hσ⟩

theorem relationStabilizer_inf_relationStabilizer_le_Sym_zeroOneComplementThreeColorRelationCompiler
    {R0 R1 : Set (BoolSeq n)} :
    relationStabilizer R0 ⊓ relationStabilizer R1 ≤
      Sym (zeroOneComplementThreeColorRelationCompiler R0 R1) := by
  intro σ hσ
  have hMap :
      IsGMap (relationStabilizer R0 ⊓ relationStabilizer R1)
        (zeroOneComplementThreeColorRelationCompiler R0 R1) :=
    zeroOneComplementThreeColorRelationCompiler_isGMap
      (R0 := R0) (R1 := R1)
      (G := relationStabilizer R0 ⊓ relationStabilizer R1)
      (by intro τ hτ; exact hτ.1)
      (by intro τ hτ; exact hτ.2)
  exact (IsGMap.le_Sym hMap) hσ

theorem Sym_zeroOneComplementThreeColorRelationCompiler_eq_relationStabilizer_inf_relationStabilizer
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1) :
    Sym (zeroOneComplementThreeColorRelationCompiler R0 R1) =
      relationStabilizer R0 ⊓ relationStabilizer R1 := by
  exact le_antisymm
    (Sym_zeroOneComplementThreeColorRelationCompiler_le_relationStabilizer_inf_relationStabilizer
      (n := n) h)
    (relationStabilizer_inf_relationStabilizer_le_Sym_zeroOneComplementThreeColorRelationCompiler
      (n := n) (R0 := R0) (R1 := R1))

theorem FPFRepresentable_of_relationStabilizer_inf_relationStabilizer_eq_zeroOneComplementThreeColorRelation
    [NeZero n]
    {R0 R1 : Set (BoolSeq n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : zeroOneComplementThreeColorRelationAdmissible (n := n) R0 R1)
    (hExact : relationStabilizer R0 ⊓ relationStabilizer R1 = G) :
    FPFRepresentable G := by
  refine ⟨zeroOneComplementThreeColorRelationCompiler R0 R1, ?_, ?_⟩
  · rw [Sym_zeroOneComplementThreeColorRelationCompiler_eq_relationStabilizer_inf_relationStabilizer
      (n := n) h, hExact]
  · exact zeroOneComplementThreeColorRelationCompiler_fixedPointFree (n := n) h

/-- Task-facing package for the literal two-relation zero/one/complement
compiler. -/
structure ZeroOneComplementThreeColorRelationData (n : ℕ) where
  R0 : Set (BoolSeq n)
  R1 : Set (BoolSeq n)
  admissible : zeroOneComplementThreeColorRelationAdmissible R0 R1

namespace ZeroOneComplementThreeColorRelationData

noncomputable def compiledMap (d : ZeroOneComplementThreeColorRelationData n) :
    BoolSeq n → BoolSeq n :=
  zeroOneComplementThreeColorRelationCompiler d.R0 d.R1

theorem compiledMap_fixedPointFree
    (d : ZeroOneComplementThreeColorRelationData n) [NeZero n] :
    FixedPointFree d.compiledMap := by
  simpa [compiledMap] using
    (zeroOneComplementThreeColorRelationCompiler_fixedPointFree
      (n := n) (R0 := d.R0) (R1 := d.R1) d.admissible)

theorem compiledMap_isGMap
    (d : ZeroOneComplementThreeColorRelationData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG0 : G ≤ relationStabilizer d.R0)
    (hG1 : G ≤ relationStabilizer d.R1) :
    IsGMap G d.compiledMap := by
  simpa [compiledMap] using
    (zeroOneComplementThreeColorRelationCompiler_isGMap
      (n := n) (R0 := d.R0) (R1 := d.R1) (G := G) hG0 hG1)

theorem Sym_compiledMap_eq
    (d : ZeroOneComplementThreeColorRelationData n) [NeZero n] :
    Sym d.compiledMap = relationStabilizer d.R0 ⊓ relationStabilizer d.R1 := by
  simpa [compiledMap] using
    (Sym_zeroOneComplementThreeColorRelationCompiler_eq_relationStabilizer_inf_relationStabilizer
      (n := n) (R0 := d.R0) (R1 := d.R1) d.admissible)

theorem toFPFRepresentable
    (d : ZeroOneComplementThreeColorRelationData n) [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hExact : relationStabilizer d.R0 ⊓ relationStabilizer d.R1 = G) :
    FPFRepresentable G := by
  exact
    FPFRepresentable_of_relationStabilizer_inf_relationStabilizer_eq_zeroOneComplementThreeColorRelation
      (n := n) (R0 := d.R0) (R1 := d.R1) d.admissible hExact

end ZeroOneComplementThreeColorRelationData

/-- Lane support for a rankwise relation family. -/
def rankwiseZeroOneComplementThreeColorRelationLaneSupported
    (R : ℕ → Set (BoolSeq n)) : Prop :=
  ∀ r : ℕ, ∀ x : BoolSeq n, x ∈ R r → rank x = r

/-- The exact lane-by-lane stabilizer recovered by the rankwise compiler. -/
def rankwiseZeroOneComplementThreeColorRelationStabilizer
    (R0 R1 : ℕ → Set (BoolSeq n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  ⨅ r : ℕ, relationStabilizer (R0 r) ⊓ relationStabilizer (R1 r)

/-- Global visible zero-locus for the rankwise compiler. -/
def rankwiseZeroOneComplementThreeColorRelationZeroLocus
    (R0 : ℕ → Set (BoolSeq n)) : Set (BoolSeq n) :=
  {x | x ∈ R0 (rank x)}

/-- Global visible one-locus for the rankwise compiler. -/
def rankwiseZeroOneComplementThreeColorRelationOneLocus
    (R1 : ℕ → Set (BoolSeq n)) : Set (BoolSeq n) :=
  {x | x ∈ R1 (rank x)}

/-- Rankwise reuse of the literal zero/one/complement compiler. -/
noncomputable def rankwiseZeroOneComplementThreeColorRelationCompiler
    (R0 R1 : ℕ → Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact zeroOneComplementThreeColorRelationCompiler (R0 (rank x)) (R1 (rank x)) x

@[simp] theorem rankwiseZeroOneComplementThreeColorRelationCompiler_of_mem_R0
    {R0 R1 : ℕ → Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ R0 (rank x)) :
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero := by
  simpa [rankwiseZeroOneComplementThreeColorRelationCompiler] using
    (zeroOneComplementThreeColorRelationCompiler_of_mem_R0
      (R0 := R0 (rank x)) (R1 := R1 (rank x)) hx)

@[simp] theorem rankwiseZeroOneComplementThreeColorRelationCompiler_of_not_mem_R0_of_mem_R1
    {R0 R1 : ℕ → Set (BoolSeq n)} {x : BoolSeq n}
    (hx0 : x ∉ R0 (rank x)) (hx1 : x ∈ R1 (rank x)) :
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one := by
  simpa [rankwiseZeroOneComplementThreeColorRelationCompiler] using
    (zeroOneComplementThreeColorRelationCompiler_of_not_mem_R0_of_mem_R1
      (R0 := R0 (rank x)) (R1 := R1 (rank x)) hx0 hx1)

@[simp] theorem rankwiseZeroOneComplementThreeColorRelationCompiler_of_not_mem_R0_of_not_mem_R1
    {R0 R1 : ℕ → Set (BoolSeq n)} {x : BoolSeq n}
    (hx0 : x ∉ R0 (rank x)) (hx1 : x ∉ R1 (rank x)) :
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = x.complement := by
  simpa [rankwiseZeroOneComplementThreeColorRelationCompiler] using
    (zeroOneComplementThreeColorRelationCompiler_of_not_mem_R0_of_not_mem_R1
      (R0 := R0 (rank x)) (R1 := R1 (rank x)) hx0 hx1)

@[simp] theorem rankwiseZeroOneComplementThreeColorRelationCompiler_zero
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r)) :
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 (BoolSeq.zero : BoolSeq n) =
      BoolSeq.one := by
  have hRank : rank (BoolSeq.zero : BoolSeq n) = 0 := by
    simp [rank]
  simpa [rankwiseZeroOneComplementThreeColorRelationCompiler, hRank] using
    (zeroOneComplementThreeColorRelationCompiler_zero
      (n := n) (R0 := R0 0) (R1 := R1 0) (h 0))

@[simp] theorem rankwiseZeroOneComplementThreeColorRelationCompiler_one
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r)) :
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 (BoolSeq.one : BoolSeq n) =
      BoolSeq.zero := by
  have hRank : rank (BoolSeq.one : BoolSeq n) = n := by
    simp [rank]
  simpa [rankwiseZeroOneComplementThreeColorRelationCompiler, hRank] using
    (zeroOneComplementThreeColorRelationCompiler_one
      (n := n) (R0 := R0 n) (R1 := R1 n) (h n))

theorem rankwiseZeroOneComplementThreeColorRelationCompiler_fixedPointFree
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r)) :
    FixedPointFree (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1) := by
  intro x
  let r := rank x
  have hLane :
      FixedPointFree (zeroOneComplementThreeColorRelationCompiler (R0 r) (R1 r)) :=
    zeroOneComplementThreeColorRelationCompiler_fixedPointFree (n := n) (h r)
  simpa [rankwiseZeroOneComplementThreeColorRelationCompiler, r] using hLane x

theorem rankwiseZeroOneComplementThreeColorRelationCompiler_isGMap
    {R0 R1 : ℕ → Set (BoolSeq n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : G ≤ rankwiseZeroOneComplementThreeColorRelationStabilizer (n := n) R0 R1) :
    IsGMap G (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1) := by
  intro σ hσ x
  let r := rank x
  have hr : rank x = r := rfl
  have hσr : σ ∈ relationStabilizer (R0 r) ⊓ relationStabilizer (R1 r) := by
    exact Subgroup.mem_iInf.mp (hG hσ) r
  have hMap :
      IsGMap (relationStabilizer (R0 r) ⊓ relationStabilizer (R1 r))
        (zeroOneComplementThreeColorRelationCompiler (R0 r) (R1 r)) :=
    zeroOneComplementThreeColorRelationCompiler_isGMap
      (n := n) (R0 := R0 r) (R1 := R1 r)
      (G := relationStabilizer (R0 r) ⊓ relationStabilizer (R1 r))
      (by intro τ hτ; exact hτ.1)
      (by intro τ hτ; exact hτ.2)
  have hrAct : rank (x.rightAct σ) = r := by
    rw [rank_rightAct, hr]
  calc
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 (x.rightAct σ)
        = zeroOneComplementThreeColorRelationCompiler (R0 r) (R1 r) (x.rightAct σ) := by
            rw [rankwiseZeroOneComplementThreeColorRelationCompiler, hrAct]
    _ = (zeroOneComplementThreeColorRelationCompiler (R0 r) (R1 r) x).rightAct σ :=
          hMap σ hσr x
    _ = (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x).rightAct σ := by
          rw [rankwiseZeroOneComplementThreeColorRelationCompiler, hr]

theorem rankwiseZeroOneComplementThreeColorRelationCompiler_eq_zero_iff
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    {x : BoolSeq n} :
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero ↔
      x ∈ R0 (rank x) ∨ x = BoolSeq.one := by
  simpa [rankwiseZeroOneComplementThreeColorRelationCompiler] using
    (zeroOneComplementThreeColorRelationCompiler_eq_zero_iff
      (n := n) (R0 := R0 (rank x)) (R1 := R1 (rank x)) (h (rank x)) (x := x))

theorem rankwiseZeroOneComplementThreeColorRelationCompiler_eq_one_iff
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    {x : BoolSeq n} :
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one ↔
      x ∈ R1 (rank x) ∨ x = BoolSeq.zero := by
  simpa [rankwiseZeroOneComplementThreeColorRelationCompiler] using
    (zeroOneComplementThreeColorRelationCompiler_eq_one_iff
      (n := n) (R0 := R0 (rank x)) (R1 := R1 (rank x)) (h (rank x)) (x := x))

theorem rankwiseZeroOneComplementThreeColorRelationCompiler_eq_zero_iff_of_ne_one
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    {x : BoolSeq n} (hx1 : x ≠ BoolSeq.one) :
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero ↔
      x ∈ R0 (rank x) := by
  rw [rankwiseZeroOneComplementThreeColorRelationCompiler_eq_zero_iff (n := n) h]
  constructor
  · intro hx
    rcases hx with hx0 | hx1'
    · exact hx0
    · exact False.elim (hx1 hx1')
  · intro hx0
    exact Or.inl hx0

theorem rankwiseZeroOneComplementThreeColorRelationCompiler_eq_one_iff_of_ne_zero
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    {x : BoolSeq n} (hx0 : x ≠ BoolSeq.zero) :
    rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one ↔
      x ∈ R1 (rank x) := by
  rw [rankwiseZeroOneComplementThreeColorRelationCompiler_eq_one_iff (n := n) h]
  constructor
  · intro hx
    rcases hx with hx1 | hx0'
    · exact hx1
    · exact False.elim (hx0 hx0')
  · intro hx1
    exact Or.inl hx1

theorem rankwiseZeroOneComplementThreeColorRelationCompiler_zeroFibre_eq
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r)) :
    {x : BoolSeq n |
        rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero} =
      rankwiseZeroOneComplementThreeColorRelationZeroLocus R0 ∪
        ({BoolSeq.one} : Set (BoolSeq n)) := by
  ext x
  rw [Set.mem_setOf]
  constructor
  · intro hx
    rcases
        (rankwiseZeroOneComplementThreeColorRelationCompiler_eq_zero_iff
          (n := n) h).1 hx with
      hx0 | hx1
    · exact Or.inl hx0
    · exact Or.inr hx1
  · intro hx
    rcases hx with hx0 | hx1
    · exact
        (rankwiseZeroOneComplementThreeColorRelationCompiler_eq_zero_iff
          (n := n) h).2 (Or.inl hx0)
    · exact
        (rankwiseZeroOneComplementThreeColorRelationCompiler_eq_zero_iff
          (n := n) h).2 (Or.inr hx1)

theorem rankwiseZeroOneComplementThreeColorRelationCompiler_oneFibre_eq
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r)) :
    {x : BoolSeq n |
        rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one} =
      rankwiseZeroOneComplementThreeColorRelationOneLocus R1 ∪
        ({BoolSeq.zero} : Set (BoolSeq n)) := by
  ext x
  rw [Set.mem_setOf]
  constructor
  · intro hx
    rcases
        (rankwiseZeroOneComplementThreeColorRelationCompiler_eq_one_iff
          (n := n) h).1 hx with
      hx1 | hx0
    · exact Or.inl hx1
    · exact Or.inr hx0
  · intro hx
    rcases hx with hx1 | hx0
    · exact
        (rankwiseZeroOneComplementThreeColorRelationCompiler_eq_one_iff
          (n := n) h).2 (Or.inl hx1)
    · exact
        (rankwiseZeroOneComplementThreeColorRelationCompiler_eq_one_iff
          (n := n) h).2 (Or.inr hx0)

theorem rankwiseZeroOneComplementThreeColorRelation_mem_R0_rightAct_of_mem_Sym
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    (hRank0 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R0)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1))
    {r : ℕ} {x : BoolSeq n} (hx : x ∈ R0 r) :
    x.rightAct σ ∈ R0 r := by
  have hxRank : rank x = r := hRank0 r x hx
  have hxEval :
      rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.zero := by
    rw [rankwiseZeroOneComplementThreeColorRelationCompiler, hxRank]
    exact zeroOneComplementThreeColorRelationCompiler_of_mem_R0 hx
  have hxσEval :
      rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 (x.rightAct σ) = BoolSeq.zero := by
    calc
      rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 (x.rightAct σ)
          = (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x).rightAct σ := hσ x
      _ = (BoolSeq.zero : BoolSeq n).rightAct σ := by simp [hxEval]
      _ = BoolSeq.zero := by simp
  have hxσne1 : x.rightAct σ ≠ BoolSeq.one := by
    intro hxσ1
    have hx1 : x = BoolSeq.one := (rightAct_eq_one_iff x σ).1 hxσ1
    exact (h r).one_not_mem_left (hx1 ▸ hx)
  have hxσMem :
      x.rightAct σ ∈ R0 (rank (x.rightAct σ)) :=
    (rankwiseZeroOneComplementThreeColorRelationCompiler_eq_zero_iff_of_ne_one
      (n := n) h hxσne1).1 hxσEval
  have hxσRank : rank (x.rightAct σ) = r := by
    rw [rank_rightAct, hxRank]
  rw [hxσRank] at hxσMem
  exact hxσMem

theorem rankwiseZeroOneComplementThreeColorRelation_mem_R1_rightAct_of_mem_Sym
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    (hRank1 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R1)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1))
    {r : ℕ} {x : BoolSeq n} (hx : x ∈ R1 r) :
    x.rightAct σ ∈ R1 r := by
  have hxRank : rank x = r := hRank1 r x hx
  have hx0 : x ∉ R0 r := by
    intro hx0
    exact (Set.disjoint_left.mp (h r).disjoint hx0 hx).elim
  have hxEval :
      rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x = BoolSeq.one := by
    rw [rankwiseZeroOneComplementThreeColorRelationCompiler, hxRank]
    exact zeroOneComplementThreeColorRelationCompiler_of_not_mem_R0_of_mem_R1 hx0 hx
  have hxσEval :
      rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 (x.rightAct σ) = BoolSeq.one := by
    calc
      rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 (x.rightAct σ)
          = (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1 x).rightAct σ := hσ x
      _ = (BoolSeq.one : BoolSeq n).rightAct σ := by simp [hxEval]
      _ = BoolSeq.one := by simp
  have hxσne0 : x.rightAct σ ≠ BoolSeq.zero := by
    intro hxσ0
    have hx0' : x = BoolSeq.zero := (rightAct_eq_zero_iff x σ).1 hxσ0
    exact (h r).zero_not_mem_right (hx0' ▸ hx)
  have hxσMem :
      x.rightAct σ ∈ R1 (rank (x.rightAct σ)) :=
    (rankwiseZeroOneComplementThreeColorRelationCompiler_eq_one_iff_of_ne_zero
      (n := n) h hxσne0).1 hxσEval
  have hxσRank : rank (x.rightAct σ) = r := by
    rw [rank_rightAct, hxRank]
  rw [hxσRank] at hxσMem
  exact hxσMem

theorem rankwiseZeroOneComplementThreeColorRelation_mem_relationStabilizer_R0_of_mem_Sym
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    (hRank0 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R0)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1))
    (r : ℕ) :
    σ ∈ relationStabilizer (R0 r) := by
  intro x
  constructor
  · exact rankwiseZeroOneComplementThreeColorRelation_mem_R0_rightAct_of_mem_Sym h hRank0 hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ R0 r :=
      rankwiseZeroOneComplementThreeColorRelation_mem_R0_rightAct_of_mem_Sym
        h hRank0 hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem rankwiseZeroOneComplementThreeColorRelation_mem_relationStabilizer_R1_of_mem_Sym
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    (hRank1 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R1)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1))
    (r : ℕ) :
    σ ∈ relationStabilizer (R1 r) := by
  intro x
  constructor
  · exact rankwiseZeroOneComplementThreeColorRelation_mem_R1_rightAct_of_mem_Sym h hRank1 hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ R1 r :=
      rankwiseZeroOneComplementThreeColorRelation_mem_R1_rightAct_of_mem_Sym
        h hRank1 hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem Sym_rankwiseZeroOneComplementThreeColorRelationCompiler_le_rankwiseZeroOneComplementThreeColorRelationStabilizer
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    (hRank0 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R0)
    (hRank1 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R1) :
    Sym (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1) ≤
      rankwiseZeroOneComplementThreeColorRelationStabilizer R0 R1 := by
  intro σ hσ
  refine Subgroup.mem_iInf.mpr ?_
  intro r
  exact ⟨
    rankwiseZeroOneComplementThreeColorRelation_mem_relationStabilizer_R0_of_mem_Sym
      (n := n) h hRank0 hσ r,
    rankwiseZeroOneComplementThreeColorRelation_mem_relationStabilizer_R1_of_mem_Sym
      (n := n) h hRank1 hσ r⟩

theorem rankwiseZeroOneComplementThreeColorRelationStabilizer_le_Sym_rankwiseZeroOneComplementThreeColorRelationCompiler
    {R0 R1 : ℕ → Set (BoolSeq n)} :
    rankwiseZeroOneComplementThreeColorRelationStabilizer R0 R1 ≤
      Sym (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1) := by
  intro σ hσ
  have hMap :
      IsGMap (rankwiseZeroOneComplementThreeColorRelationStabilizer R0 R1)
        (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1) :=
    rankwiseZeroOneComplementThreeColorRelationCompiler_isGMap
      (n := n) (R0 := R0) (R1 := R1)
      (G := rankwiseZeroOneComplementThreeColorRelationStabilizer R0 R1)
      (by intro τ hτ; exact hτ)
  exact (IsGMap.le_Sym hMap) hσ

theorem Sym_rankwiseZeroOneComplementThreeColorRelationCompiler_eq_rankwiseZeroOneComplementThreeColorRelationStabilizer
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    (hRank0 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R0)
    (hRank1 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R1) :
    Sym (rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1) =
      rankwiseZeroOneComplementThreeColorRelationStabilizer R0 R1 := by
  exact le_antisymm
    (Sym_rankwiseZeroOneComplementThreeColorRelationCompiler_le_rankwiseZeroOneComplementThreeColorRelationStabilizer
      (n := n) h hRank0 hRank1)
    (rankwiseZeroOneComplementThreeColorRelationStabilizer_le_Sym_rankwiseZeroOneComplementThreeColorRelationCompiler
      (n := n) (R0 := R0) (R1 := R1))

theorem FPFRepresentable_of_rankwiseZeroOneComplementThreeColorRelationStabilizer_eq
    [NeZero n]
    {R0 R1 : ℕ → Set (BoolSeq n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : ∀ r : ℕ,
      zeroOneComplementThreeColorRelationAdmissible (n := n) (R0 r) (R1 r))
    (hRank0 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R0)
    (hRank1 : rankwiseZeroOneComplementThreeColorRelationLaneSupported (n := n) R1)
    (hExact : rankwiseZeroOneComplementThreeColorRelationStabilizer R0 R1 = G) :
    FPFRepresentable G := by
  refine ⟨rankwiseZeroOneComplementThreeColorRelationCompiler R0 R1, ?_, ?_⟩
  · rw [Sym_rankwiseZeroOneComplementThreeColorRelationCompiler_eq_rankwiseZeroOneComplementThreeColorRelationStabilizer
      (n := n) h hRank0 hRank1, hExact]
  · exact rankwiseZeroOneComplementThreeColorRelationCompiler_fixedPointFree (n := n) h

/-- Task-facing package for the rankwise zero/one/complement compiler. -/
structure RankwiseZeroOneComplementThreeColorRelationData (n : ℕ) where
  R0 : ℕ → Set (BoolSeq n)
  R1 : ℕ → Set (BoolSeq n)
  admissible :
    ∀ r : ℕ, zeroOneComplementThreeColorRelationAdmissible (R0 r) (R1 r)
  laneSupported0 : rankwiseZeroOneComplementThreeColorRelationLaneSupported R0
  laneSupported1 : rankwiseZeroOneComplementThreeColorRelationLaneSupported R1

namespace RankwiseZeroOneComplementThreeColorRelationData

noncomputable def compiledMap (d : RankwiseZeroOneComplementThreeColorRelationData n) :
    BoolSeq n → BoolSeq n :=
  rankwiseZeroOneComplementThreeColorRelationCompiler d.R0 d.R1

theorem compiledMap_fixedPointFree
    (d : RankwiseZeroOneComplementThreeColorRelationData n) [NeZero n] :
    FixedPointFree d.compiledMap := by
  simpa [compiledMap] using
    (rankwiseZeroOneComplementThreeColorRelationCompiler_fixedPointFree
      (n := n) (R0 := d.R0) (R1 := d.R1) d.admissible)

theorem compiledMap_isGMap
    (d : RankwiseZeroOneComplementThreeColorRelationData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : G ≤ rankwiseZeroOneComplementThreeColorRelationStabilizer d.R0 d.R1) :
    IsGMap G d.compiledMap := by
  simpa [compiledMap] using
    (rankwiseZeroOneComplementThreeColorRelationCompiler_isGMap
      (n := n) (R0 := d.R0) (R1 := d.R1) (G := G) hG)

theorem Sym_compiledMap_eq
    (d : RankwiseZeroOneComplementThreeColorRelationData n) [NeZero n] :
    Sym d.compiledMap = rankwiseZeroOneComplementThreeColorRelationStabilizer d.R0 d.R1 := by
  simpa [compiledMap] using
    (Sym_rankwiseZeroOneComplementThreeColorRelationCompiler_eq_rankwiseZeroOneComplementThreeColorRelationStabilizer
      (n := n) (R0 := d.R0) (R1 := d.R1)
      d.admissible d.laneSupported0 d.laneSupported1)

theorem toFPFRepresentable
    (d : RankwiseZeroOneComplementThreeColorRelationData n) [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hExact : rankwiseZeroOneComplementThreeColorRelationStabilizer d.R0 d.R1 = G) :
    FPFRepresentable G := by
  exact
    FPFRepresentable_of_rankwiseZeroOneComplementThreeColorRelationStabilizer_eq
      (n := n) (R0 := d.R0) (R1 := d.R1)
      d.admissible d.laneSupported0 d.laneSupported1 hExact

end RankwiseZeroOneComplementThreeColorRelationData

end PermGroupBoolean.Q2fpf

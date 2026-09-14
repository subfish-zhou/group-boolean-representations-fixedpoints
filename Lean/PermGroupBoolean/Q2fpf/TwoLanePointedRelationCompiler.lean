import PermGroupBoolean.Q2fpf.PointedWRelation
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

namespace TwoLanePointedRelationCompiler

private theorem bool_eq_true_iff_ne_false (b : Bool) :
    b = true ↔ b ≠ false := by
  cases b <;> simp

private theorem bool_eq_false_iff_ne_true (b : Bool) :
    b = false ↔ b ≠ true := by
  cases b <;> simp

private theorem complement_eq_one_iff (x : BoolSeq n) :
    x.complement = BoolSeq.one ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    have h' := congrArg BoolSeq.complement h
    simpa using h'
  · intro h
    simpa [h]

theorem complement_ne_zero_of_ne_one {A : BoolSeq n} (hA1 : A ≠ BoolSeq.one) :
    A.complement ≠ BoolSeq.zero := by
  intro hA0
  exact hA1 ((complement_eq_zero_iff A).1 hA0)

theorem complement_ne_one_of_ne_zero {A : BoolSeq n} (hA0 : A ≠ BoolSeq.zero) :
    A.complement ≠ BoolSeq.one := by
  intro hA1
  exact hA0 ((complement_eq_one_iff A).1 hA1)

/-- The literal outside-lane edge attached to a non-endpoint outside coordinate. -/
def outsideEdge
    (A : BoolSeq n) (i : Fin n)
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) :
    StrictPointedEdge n :=
  ⟨A, i, hA0, hA1, hAi⟩

/-- The literal inside-lane edge recovered from a non-endpoint inside coordinate:
the source is `A`, while the relation row is `Aᶜ`. -/
def insideEdge
    (A : BoolSeq n) (i : Fin n)
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = true) :
    StrictPointedEdge n :=
  ⟨A.complement, i,
    complement_ne_zero_of_ne_one hA1,
    complement_ne_one_of_ne_zero hA0,
    by simpa [BoolSeq.complement, hAi]⟩

/-- Direct two-lane compiler from two strict pointed relations.

`R_out` controls discrepancy on outside coordinates (`A i = false`), while
`R_in` controls discrepancy on inside coordinates via the complemented source
row (`A i = true`, relation row `Aᶜ`). Endpoints remain literal complements. -/
noncomputable def compiledMap
    (R_out R_in : StrictPointedRelation n) :
    BoolSeq n → BoolSeq n := by
  classical
  intro A
  exact
    if hA0 : A = BoolSeq.zero then BoolSeq.one
    else if hA1 : A = BoolSeq.one then BoolSeq.zero
    else fun i =>
      if A i = true then
        !(rowOfStrictPointedRelation R_in A.complement i)
      else
        rowOfStrictPointedRelation R_out A i

@[simp] theorem compiledMap_zero
    (R_out R_in : StrictPointedRelation n) :
    compiledMap R_out R_in BoolSeq.zero = BoolSeq.one := by
  simp [compiledMap]

@[simp] theorem compiledMap_one [NeZero n]
    (R_out R_in : StrictPointedRelation n) :
    compiledMap R_out R_in BoolSeq.one = BoolSeq.zero := by
  have h10 : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero := one_ne_zero (n := n)
  simp [compiledMap, h10]

@[simp] theorem compiledMap_of_ne_zero_of_ne_one
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) :
    compiledMap R_out R_in A =
      fun i =>
        if A i = true then
          !(rowOfStrictPointedRelation R_in A.complement i)
        else
          rowOfStrictPointedRelation R_out A i := by
  simp [compiledMap, hA0, hA1]

@[simp] theorem compiledMap_apply_outside
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) :
    compiledMap R_out R_in A i =
      rowOfStrictPointedRelation R_out A i := by
  simp [compiledMap, hA0, hA1, hAi]

@[simp] theorem compiledMap_apply_inside
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = true) :
    compiledMap R_out R_in A i =
      !(rowOfStrictPointedRelation R_in A.complement i) := by
  simp [compiledMap, hA0, hA1, hAi]

theorem outsideEdge_mem_iff_compiledMap_eq_true
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) :
    outsideEdge A i hA0 hA1 hAi ∈ R_out ↔
      compiledMap R_out R_in A i = true := by
  calc
    outsideEdge A i hA0 hA1 hAi ∈ R_out
        ↔ rowOfStrictPointedRelation R_out A i = true := by
            simpa [outsideEdge] using
              (rowOfStrictPointedRelation_apply_edge_eq_true_iff
                (R := R_out) (outsideEdge A i hA0 hA1 hAi)).symm
    _ ↔ compiledMap R_out R_in A i = true := by
      simpa [compiledMap_apply_outside (R_out := R_out) (R_in := R_in) hA0 hA1 hAi]

theorem outsideEdge_mem_iff_compiledMap_discrepancy
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) :
    outsideEdge A i hA0 hA1 hAi ∈ R_out ↔
      compiledMap R_out R_in A i ≠ A i := by
  calc
    outsideEdge A i hA0 hA1 hAi ∈ R_out
        ↔ compiledMap R_out R_in A i = true :=
          outsideEdge_mem_iff_compiledMap_eq_true
            (R_out := R_out) (R_in := R_in) hA0 hA1 hAi
    _ ↔ compiledMap R_out R_in A i ≠ A i := by
      simpa [hAi] using
        (bool_eq_true_iff_ne_false (compiledMap R_out R_in A i))

theorem insideEdge_mem_iff_compiledMap_eq_false
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = true) :
    insideEdge A i hA0 hA1 hAi ∈ R_in ↔
      compiledMap R_out R_in A i = false := by
  calc
    insideEdge A i hA0 hA1 hAi ∈ R_in
        ↔ rowOfStrictPointedRelation R_in A.complement i = true := by
            simpa [insideEdge] using
              (rowOfStrictPointedRelation_apply_edge_eq_true_iff
                (R := R_in) (insideEdge A i hA0 hA1 hAi)).symm
    _ ↔ !(rowOfStrictPointedRelation R_in A.complement i) = false := by
      cases rowOfStrictPointedRelation R_in A.complement i <;> simp
    _ ↔ compiledMap R_out R_in A i = false := by
      simpa [compiledMap_apply_inside (R_out := R_out) (R_in := R_in) hA0 hA1 hAi]

theorem insideEdge_mem_iff_compiledMap_discrepancy
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = true) :
    insideEdge A i hA0 hA1 hAi ∈ R_in ↔
      compiledMap R_out R_in A i ≠ A i := by
  calc
    insideEdge A i hA0 hA1 hAi ∈ R_in
        ↔ compiledMap R_out R_in A i = false :=
          insideEdge_mem_iff_compiledMap_eq_false
            (R_out := R_out) (R_in := R_in) hA0 hA1 hAi
    _ ↔ compiledMap R_out R_in A i ≠ A i := by
      simpa [hAi] using
        (bool_eq_false_iff_ne_true (compiledMap R_out R_in A i))

theorem outsideRelationEdge_mem_iff_compiledMap_eq_true
    {R_out R_in : StrictPointedRelation n} (e : StrictPointedEdge n) :
    e ∈ R_out ↔ compiledMap R_out R_in e.row e.point = true := by
  simpa [outsideEdge] using
    (outsideEdge_mem_iff_compiledMap_eq_true
      (R_out := R_out) (R_in := R_in)
      (A := e.row) (i := e.point)
      e.row_ne_zero e.row_ne_one e.point_not_mem)

theorem outsideRelationEdge_mem_iff_compiledMap_discrepancy
    {R_out R_in : StrictPointedRelation n} (e : StrictPointedEdge n) :
    e ∈ R_out ↔ compiledMap R_out R_in e.row e.point ≠ e.row e.point := by
  simpa [outsideEdge] using
    (outsideEdge_mem_iff_compiledMap_discrepancy
      (R_out := R_out) (R_in := R_in)
      (A := e.row) (i := e.point)
      e.row_ne_zero e.row_ne_one e.point_not_mem)

theorem insideRelationEdge_mem_iff_compiledMap_eq_false
    {R_out R_in : StrictPointedRelation n} (e : StrictPointedEdge n) :
    e ∈ R_in ↔ compiledMap R_out R_in e.row.complement e.point = false := by
  have hA0 : e.row.complement ≠ BoolSeq.zero :=
    complement_ne_zero_of_ne_one e.row_ne_one
  have hA1 : e.row.complement ≠ BoolSeq.one :=
    complement_ne_one_of_ne_zero e.row_ne_zero
  have hAi : e.row.complement e.point = true := by
    simpa [BoolSeq.complement, e.point_not_mem]
  simpa [insideEdge, BoolSeq.complement_complement] using
    (insideEdge_mem_iff_compiledMap_eq_false
      (R_out := R_out) (R_in := R_in)
      (A := e.row.complement) (i := e.point)
      hA0 hA1 hAi)

theorem insideRelationEdge_mem_iff_compiledMap_discrepancy
    {R_out R_in : StrictPointedRelation n} (e : StrictPointedEdge n) :
    e ∈ R_in ↔
      compiledMap R_out R_in e.row.complement e.point ≠ e.row.complement e.point := by
  have hA0 : e.row.complement ≠ BoolSeq.zero :=
    complement_ne_zero_of_ne_one e.row_ne_one
  have hA1 : e.row.complement ≠ BoolSeq.one :=
    complement_ne_one_of_ne_zero e.row_ne_zero
  have hAi : e.row.complement e.point = true := by
    simpa [BoolSeq.complement, e.point_not_mem]
  simpa [insideEdge, BoolSeq.complement_complement] using
    (insideEdge_mem_iff_compiledMap_discrepancy
      (R_out := R_out) (R_in := R_in)
      (A := e.row.complement) (i := e.point)
      hA0 hA1 hAi)

theorem compiledMap_isGMap_of_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n}
    (hOut : IsInvariantStrictPointedRelation G R_out)
    (hIn : IsInvariantStrictPointedRelation G R_in) :
    IsGMap G (compiledMap R_out R_in) := by
  have hOutMap : IsGMap G (rowOfStrictPointedRelation R_out) :=
    rowOfStrictPointedRelation_isGMap hOut
  have hInMap : IsGMap G (rowOfStrictPointedRelation R_in) :=
    rowOfStrictPointedRelation_isGMap hIn
  intro σ hσ A
  funext i
  by_cases hA0 : A = BoolSeq.zero
  · subst hA0
    simp [compiledMap, BoolSeq.rightAct, BoolSeq.one]
  · by_cases hA1 : A = BoolSeq.one
    · have h10 : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero := by
        simpa [hA1] using hA0
      simp [compiledMap, hA1, h10, BoolSeq.rightAct, BoolSeq.zero]
    · have hAσ0 : A.rightAct σ ≠ BoolSeq.zero := by
        intro h0
        exact hA0 ((rightAct_eq_zero_iff A σ).1 h0)
      have hAσ1 : A.rightAct σ ≠ BoolSeq.one := by
        intro h1
        exact hA1 ((rightAct_eq_one_iff A σ).1 h1)
      have hOutEval :
          rowOfStrictPointedRelation R_out (A.rightAct σ) i =
            rowOfStrictPointedRelation R_out A (σ i) := by
        simpa [BoolSeq.rightAct] using congrFun (hOutMap σ hσ A) i
      have hInEval :
          rowOfStrictPointedRelation R_in (A.rightAct σ).complement i =
            rowOfStrictPointedRelation R_in A.complement (σ i) := by
        simpa [BoolSeq.rightAct, complement_rightAct] using
          congrFun (hInMap σ hσ A.complement) i
      cases hbit : A (σ i) with
      | false =>
          simp [compiledMap, hA0, hA1, hAσ0, hAσ1, BoolSeq.rightAct,
            hbit, hOutEval]
      | true =>
          simp [compiledMap, hA0, hA1, hAσ0, hAσ1, BoolSeq.rightAct,
            hbit, hInEval]

theorem compiledMap_isGMap_of_le_stabilizers
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n}
    (hOut : G ≤ strictPointedRelationStabilizer R_out)
    (hIn : G ≤ strictPointedRelationStabilizer R_in) :
    IsGMap G (compiledMap R_out R_in) := by
  exact compiledMap_isGMap_of_invariant
    (R_out := R_out) (R_in := R_in)
    (invariant_of_le_strictPointedRelationStabilizer hOut)
    (invariant_of_le_strictPointedRelationStabilizer hIn)

theorem compiledMap_isGMap_of_le_stabilizerMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n}
    (hG :
      G ≤ strictPointedRelationStabilizer R_out ⊓
        strictPointedRelationStabilizer R_in) :
    IsGMap G (compiledMap R_out R_in) := by
  exact compiledMap_isGMap_of_le_stabilizers
    (R_out := R_out) (R_in := R_in)
    (fun σ hσ => (hG hσ).1)
    (fun σ hσ => (hG hσ).2)

theorem Sym_compiledMap_le_strictPointedRelationStabilizer_out
    (R_out R_in : StrictPointedRelation n) :
    Sym (compiledMap R_out R_in) ≤
      strictPointedRelationStabilizer R_out := by
  intro σ hσ
  refine (mem_strictPointedRelationStabilizer_iff R_out σ).2 ?_
  intro e
  have hσinv : σ⁻¹ ∈ Sym (compiledMap R_out R_in) :=
    (Sym (compiledMap R_out R_in)).inv_mem hσ
  have hEval :
      compiledMap R_out R_in (e.row.rightAct σ⁻¹) (σ e.point) =
        (compiledMap R_out R_in e.row).rightAct σ⁻¹ (σ e.point) := by
    exact congrFun (hσinv e.row) (σ e.point)
  have hRow :
      compiledMap R_out R_in (σ • e).row (σ • e).point =
        compiledMap R_out R_in e.row e.point := by
    simpa [BoolSeq.rightAct] using hEval
  constructor
  · intro he
    have hTrue :
        compiledMap R_out R_in e.row e.point = true :=
      (outsideRelationEdge_mem_iff_compiledMap_eq_true
        (R_out := R_out) (R_in := R_in) e).1 he
    have hTrueσ :
        compiledMap R_out R_in (σ • e).row (σ • e).point = true := by
      rwa [hRow]
    exact (outsideRelationEdge_mem_iff_compiledMap_eq_true
      (R_out := R_out) (R_in := R_in) (σ • e)).2 hTrueσ
  · intro heσ
    have hTrueσ :
        compiledMap R_out R_in (σ • e).row (σ • e).point = true :=
      (outsideRelationEdge_mem_iff_compiledMap_eq_true
        (R_out := R_out) (R_in := R_in) (σ • e)).1 heσ
    have hTrue :
        compiledMap R_out R_in e.row e.point = true := by
      rwa [← hRow]
    exact (outsideRelationEdge_mem_iff_compiledMap_eq_true
      (R_out := R_out) (R_in := R_in) e).2 hTrue

theorem Sym_compiledMap_le_strictPointedRelationStabilizer_in
    (R_out R_in : StrictPointedRelation n) :
    Sym (compiledMap R_out R_in) ≤
      strictPointedRelationStabilizer R_in := by
  intro σ hσ
  refine (mem_strictPointedRelationStabilizer_iff R_in σ).2 ?_
  intro e
  have hσinv : σ⁻¹ ∈ Sym (compiledMap R_out R_in) :=
    (Sym (compiledMap R_out R_in)).inv_mem hσ
  have hEval :
      compiledMap R_out R_in (e.row.complement.rightAct σ⁻¹) (σ e.point) =
        (compiledMap R_out R_in e.row.complement).rightAct σ⁻¹ (σ e.point) := by
    exact congrFun (hσinv e.row.complement) (σ e.point)
  have hRow :
      compiledMap R_out R_in (σ • e).row.complement (σ • e).point =
        compiledMap R_out R_in e.row.complement e.point := by
    simpa [BoolSeq.rightAct, complement_rightAct] using hEval
  constructor
  · intro he
    have hFalse :
        compiledMap R_out R_in e.row.complement e.point = false :=
      (insideRelationEdge_mem_iff_compiledMap_eq_false
        (R_out := R_out) (R_in := R_in) e).1 he
    have hFalseσ :
        compiledMap R_out R_in (σ • e).row.complement (σ • e).point = false := by
      rwa [hRow]
    exact (insideRelationEdge_mem_iff_compiledMap_eq_false
      (R_out := R_out) (R_in := R_in) (σ • e)).2 hFalseσ
  · intro heσ
    have hFalseσ :
        compiledMap R_out R_in (σ • e).row.complement (σ • e).point = false :=
      (insideRelationEdge_mem_iff_compiledMap_eq_false
        (R_out := R_out) (R_in := R_in) (σ • e)).1 heσ
    have hFalse :
        compiledMap R_out R_in e.row.complement e.point = false := by
      rwa [← hRow]
    exact (insideRelationEdge_mem_iff_compiledMap_eq_false
      (R_out := R_out) (R_in := R_in) e).2 hFalse

theorem Sym_compiledMap_le_stabilizerMeet
    (R_out R_in : StrictPointedRelation n) :
    Sym (compiledMap R_out R_in) ≤
      strictPointedRelationStabilizer R_out ⊓
        strictPointedRelationStabilizer R_in := by
  intro σ hσ
  exact
    ⟨Sym_compiledMap_le_strictPointedRelationStabilizer_out R_out R_in hσ,
      Sym_compiledMap_le_strictPointedRelationStabilizer_in R_out R_in hσ⟩

theorem stabilizerMeet_le_Sym_compiledMap
    (R_out R_in : StrictPointedRelation n) :
    strictPointedRelationStabilizer R_out ⊓
        strictPointedRelationStabilizer R_in ≤
      Sym (compiledMap R_out R_in) := by
  exact IsGMap.le_Sym
    (compiledMap_isGMap_of_le_stabilizerMeet
      (R_out := R_out) (R_in := R_in) (G := _)
      (by intro σ hσ; exact hσ))

theorem Sym_compiledMap_eq_stabilizerMeet
    (R_out R_in : StrictPointedRelation n) :
    Sym (compiledMap R_out R_in) =
      strictPointedRelationStabilizer R_out ⊓
        strictPointedRelationStabilizer R_in := by
  exact le_antisymm
    (Sym_compiledMap_le_stabilizerMeet R_out R_in)
    (stabilizerMeet_le_Sym_compiledMap R_out R_in)

theorem compiledMap_symm_eq_of_stabilizerMeet_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n}
    (hG :
      strictPointedRelationStabilizer R_out ⊓
        strictPointedRelationStabilizer R_in = G) :
    Sym (compiledMap R_out R_in) = G := by
  calc
    Sym (compiledMap R_out R_in)
        = strictPointedRelationStabilizer R_out ⊓
            strictPointedRelationStabilizer R_in :=
          Sym_compiledMap_eq_stabilizerMeet R_out R_in
    _ = G := hG

/-- A non-endpoint source row has an outside-lane discrepancy encoded by `R_out`. -/
def HasOutsideDiscrepancy
    (R_out : StrictPointedRelation n) (A : BoolSeq n)
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) : Prop :=
  ∃ i : Fin n, ∃ hAi : A i = false, outsideEdge A i hA0 hA1 hAi ∈ R_out

/-- A non-endpoint source row has an inside-lane discrepancy encoded by `R_in`. -/
def HasInsideDiscrepancy
    (R_in : StrictPointedRelation n) (A : BoolSeq n)
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) : Prop :=
  ∃ i : Fin n, ∃ hAi : A i = true, insideEdge A i hA0 hA1 hAi ∈ R_in

/-- A non-endpoint source row has some discrepancy on either lane. -/
def HasTwoLaneDiscrepancy
    (R_out R_in : StrictPointedRelation n) (A : BoolSeq n)
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) : Prop :=
  HasOutsideDiscrepancy R_out A hA0 hA1 ∨
    HasInsideDiscrepancy R_in A hA0 hA1

theorem compiledMap_ne_self_of_hasOutsideDiscrepancy
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n}
    {hA0 : A ≠ BoolSeq.zero} {hA1 : A ≠ BoolSeq.one}
    (hDisc : HasOutsideDiscrepancy R_out A hA0 hA1) :
    compiledMap R_out R_in A ≠ A := by
  intro hFix
  rcases hDisc with ⟨i, hAi, hMem⟩
  exact
    ((outsideEdge_mem_iff_compiledMap_discrepancy
        (R_out := R_out) (R_in := R_in)
        (A := A) (i := i) hA0 hA1 hAi).1 hMem)
      (congrFun hFix i)

theorem compiledMap_ne_self_of_hasInsideDiscrepancy
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n}
    {hA0 : A ≠ BoolSeq.zero} {hA1 : A ≠ BoolSeq.one}
    (hDisc : HasInsideDiscrepancy R_in A hA0 hA1) :
    compiledMap R_out R_in A ≠ A := by
  intro hFix
  rcases hDisc with ⟨i, hAi, hMem⟩
  exact
    ((insideEdge_mem_iff_compiledMap_discrepancy
        (R_out := R_out) (R_in := R_in)
        (A := A) (i := i) hA0 hA1 hAi).1 hMem)
      (congrFun hFix i)

theorem compiledMap_fixedPointFree_of_hasTwoLaneDiscrepancy [NeZero n]
    {R_out R_in : StrictPointedRelation n}
    (hRows :
      ∀ A, ∀ hA0 : A ≠ BoolSeq.zero, ∀ hA1 : A ≠ BoolSeq.one,
        HasTwoLaneDiscrepancy R_out R_in A hA0 hA1) :
    FixedPointFree (compiledMap R_out R_in) := by
  intro A
  by_cases hA0 : A = BoolSeq.zero
  · subst hA0
    simpa [compiledMap] using (one_ne_zero (n := n))
  · by_cases hA1 : A = BoolSeq.one
    · subst hA1
      simpa [compiledMap, hA0, eq_comm] using (one_ne_zero (n := n)).symm
    · rcases hRows A hA0 hA1 with hOut | hIn
      · exact compiledMap_ne_self_of_hasOutsideDiscrepancy
          (R_out := R_out) (R_in := R_in) hOut
      · exact compiledMap_ne_self_of_hasInsideDiscrepancy
          (R_out := R_out) (R_in := R_in) hIn

/-- Literal endpoint theorem for the two-lane compiler itself. -/
theorem fpfRepresentable_of_stabilizerMeet_eq [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n}
    (hG :
      strictPointedRelationStabilizer R_out ⊓
        strictPointedRelationStabilizer R_in = G)
    (hRows :
      ∀ A, ∀ hA0 : A ≠ BoolSeq.zero, ∀ hA1 : A ≠ BoolSeq.one,
        HasTwoLaneDiscrepancy R_out R_in A hA0 hA1) :
    FPFRepresentable G := by
  refine ⟨compiledMap R_out R_in, ?_, ?_⟩
  · exact compiledMap_symm_eq_of_stabilizerMeet_eq (R_out := R_out) (R_in := R_in) hG
  · exact compiledMap_fixedPointFree_of_hasTwoLaneDiscrepancy
      (R_out := R_out) (R_in := R_in) hRows

end TwoLanePointedRelationCompiler

end PermGroupBoolean.Q2fpf

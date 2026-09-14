import PermGroupBoolean.Q2fpf.ArbitraryMapTwoPointedRelations
import PermGroupBoolean.Q2fpf.EndpointNormalization
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open TwoLanePointedRelationCompiler
open ArbitraryMapTwoPointedRelations

variable {n : ℕ}

namespace EndpointPayloadTwoLaneCompiler

/-- Stabilizer of a concrete endpoint payload value under coordinate
permutations. -/
def endpointValueStabilizer (p : BoolSeq n) : Subgroup (Equiv.Perm (Fin n)) :=
  MulAction.stabilizer (Equiv.Perm (Fin n)) p

@[simp] theorem mem_endpointValueStabilizer_iff
    (p : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ endpointValueStabilizer p ↔ p.rightAct σ = p := by
  simpa [endpointValueStabilizer] using
    (BoolSeq.mem_stabilizer_iff_rightAct (x := p) (σ := σ))

/-- Two-lane compiler with arbitrary endpoint payloads:
`0 ↦ p0`, `1 ↦ p1`, non-endpoints follow the ordinary two-lane compiler. -/
noncomputable def compiledMap
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    BoolSeq n → BoolSeq n := by
  classical
  intro A
  exact
    if hA0 : A = BoolSeq.zero then p0
    else if hA1 : A = BoolSeq.one then p1
    else TwoLanePointedRelationCompiler.compiledMap R_out R_in A

@[simp] theorem compiledMap_zero
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    compiledMap R_out R_in p0 p1 BoolSeq.zero = p0 := by
  simp [compiledMap]

@[simp] theorem compiledMap_one [NeZero n]
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    compiledMap R_out R_in p0 p1 BoolSeq.one = p1 := by
  simp [compiledMap, one_ne_zero (n := n)]

@[simp] theorem compiledMap_of_ne_zero_of_ne_one
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n} {A : BoolSeq n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) :
    compiledMap R_out R_in p0 p1 A =
      TwoLanePointedRelationCompiler.compiledMap R_out R_in A := by
  simp [compiledMap, hA0, hA1]

@[simp] theorem compiledMap_apply_outside
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) :
    compiledMap R_out R_in p0 p1 A i =
      rowOfStrictPointedRelation R_out A i := by
  simpa [compiledMap, hA0, hA1] using
    (TwoLanePointedRelationCompiler.compiledMap_apply_outside
      (R_out := R_out) (R_in := R_in) (A := A) (i := i) hA0 hA1 hAi)

@[simp] theorem compiledMap_apply_inside
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = true) :
    compiledMap R_out R_in p0 p1 A i =
      !(rowOfStrictPointedRelation R_in A.complement i) := by
  simpa [compiledMap, hA0, hA1] using
    (TwoLanePointedRelationCompiler.compiledMap_apply_inside
      (R_out := R_out) (R_in := R_in) (A := A) (i := i) hA0 hA1 hAi)

theorem outsideEdge_mem_iff_compiledMap_eq_true
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) :
    outsideEdge A i hA0 hA1 hAi ∈ R_out ↔
      compiledMap R_out R_in p0 p1 A i = true := by
  simpa [compiledMap, hA0, hA1] using
    (TwoLanePointedRelationCompiler.outsideEdge_mem_iff_compiledMap_eq_true
      (R_out := R_out) (R_in := R_in) (A := A) (i := i) hA0 hA1 hAi)

theorem outsideEdge_mem_iff_compiledMap_discrepancy
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) :
    outsideEdge A i hA0 hA1 hAi ∈ R_out ↔
      compiledMap R_out R_in p0 p1 A i ≠ A i := by
  simpa [compiledMap, hA0, hA1] using
    (TwoLanePointedRelationCompiler.outsideEdge_mem_iff_compiledMap_discrepancy
      (R_out := R_out) (R_in := R_in) (A := A) (i := i) hA0 hA1 hAi)

theorem insideEdge_mem_iff_compiledMap_eq_false
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = true) :
    insideEdge A i hA0 hA1 hAi ∈ R_in ↔
      compiledMap R_out R_in p0 p1 A i = false := by
  simpa [compiledMap, hA0, hA1] using
    (TwoLanePointedRelationCompiler.insideEdge_mem_iff_compiledMap_eq_false
      (R_out := R_out) (R_in := R_in) (A := A) (i := i) hA0 hA1 hAi)

theorem insideEdge_mem_iff_compiledMap_discrepancy
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = true) :
    insideEdge A i hA0 hA1 hAi ∈ R_in ↔
      compiledMap R_out R_in p0 p1 A i ≠ A i := by
  simpa [compiledMap, hA0, hA1] using
    (TwoLanePointedRelationCompiler.insideEdge_mem_iff_compiledMap_discrepancy
      (R_out := R_out) (R_in := R_in) (A := A) (i := i) hA0 hA1 hAi)

theorem outsideRelationEdge_mem_iff_compiledMap_eq_true
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (e : StrictPointedEdge n) :
    e ∈ R_out ↔
      compiledMap R_out R_in p0 p1 e.row e.point = true := by
  simpa [compiledMap, e.row_ne_zero, e.row_ne_one] using
    (TwoLanePointedRelationCompiler.outsideRelationEdge_mem_iff_compiledMap_eq_true
      (R_out := R_out) (R_in := R_in) e)

theorem outsideRelationEdge_mem_iff_compiledMap_discrepancy
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (e : StrictPointedEdge n) :
    e ∈ R_out ↔
      compiledMap R_out R_in p0 p1 e.row e.point ≠ e.row e.point := by
  simpa [compiledMap, e.row_ne_zero, e.row_ne_one] using
    (TwoLanePointedRelationCompiler.outsideRelationEdge_mem_iff_compiledMap_discrepancy
      (R_out := R_out) (R_in := R_in) e)

theorem insideRelationEdge_mem_iff_compiledMap_eq_false
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (e : StrictPointedEdge n) :
    e ∈ R_in ↔
      compiledMap R_out R_in p0 p1 e.row.complement e.point = false := by
  simpa [compiledMap,
      complement_ne_zero_of_ne_one e.row_ne_one,
      complement_ne_one_of_ne_zero e.row_ne_zero] using
    (TwoLanePointedRelationCompiler.insideRelationEdge_mem_iff_compiledMap_eq_false
      (R_out := R_out) (R_in := R_in) e)

theorem insideRelationEdge_mem_iff_compiledMap_discrepancy
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (e : StrictPointedEdge n) :
    e ∈ R_in ↔
      compiledMap R_out R_in p0 p1 e.row.complement e.point ≠
        e.row.complement e.point := by
  simpa [compiledMap,
      complement_ne_zero_of_ne_one e.row_ne_one,
      complement_ne_one_of_ne_zero e.row_ne_zero] using
    (TwoLanePointedRelationCompiler.insideRelationEdge_mem_iff_compiledMap_discrepancy
      (R_out := R_out) (R_in := R_in) e)

theorem compiledMap_isGMap_of_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (hOut : IsInvariantStrictPointedRelation G R_out)
    (hIn : IsInvariantStrictPointedRelation G R_in)
    (hP0 : ∀ σ ∈ G, p0.rightAct σ = p0)
    (hP1 : ∀ σ ∈ G, p1.rightAct σ = p1) :
    IsGMap G (compiledMap R_out R_in p0 p1) := by
  have hTwoLane :
      IsGMap G (TwoLanePointedRelationCompiler.compiledMap R_out R_in) :=
    TwoLanePointedRelationCompiler.compiledMap_isGMap_of_invariant
      (R_out := R_out) (R_in := R_in) hOut hIn
  intro σ hσ A
  by_cases hA0 : A = BoolSeq.zero
  · subst hA0
    simpa [compiledMap, BoolSeq.rightAct_zero] using (hP0 σ hσ).symm
  · by_cases hA1 : A = BoolSeq.one
    · subst hA1
      simpa [compiledMap, hA0, BoolSeq.rightAct_one] using (hP1 σ hσ).symm
    · have hAσ0 : A.rightAct σ ≠ BoolSeq.zero := by
        intro h0
        exact hA0 ((rightAct_eq_zero_iff A σ).1 h0)
      have hAσ1 : A.rightAct σ ≠ BoolSeq.one := by
        intro h1
        exact hA1 ((rightAct_eq_one_iff A σ).1 h1)
      calc
        compiledMap R_out R_in p0 p1 (A.rightAct σ)
            = TwoLanePointedRelationCompiler.compiledMap R_out R_in (A.rightAct σ) := by
                simp [compiledMap, hAσ0, hAσ1]
        _ = (TwoLanePointedRelationCompiler.compiledMap R_out R_in A).rightAct σ :=
              hTwoLane σ hσ A
        _ = (compiledMap R_out R_in p0 p1 A).rightAct σ := by
              simp [compiledMap, hA0, hA1]

theorem compiledMap_isGMap_of_le_stabilizers
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (hOut : G ≤ strictPointedRelationStabilizer R_out)
    (hIn : G ≤ strictPointedRelationStabilizer R_in)
    (hP0 : G ≤ endpointValueStabilizer p0)
    (hP1 : G ≤ endpointValueStabilizer p1) :
    IsGMap G (compiledMap R_out R_in p0 p1) := by
  refine compiledMap_isGMap_of_invariant
    (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1)
    (invariant_of_le_strictPointedRelationStabilizer hOut)
    (invariant_of_le_strictPointedRelationStabilizer hIn)
    ?_ ?_
  · intro σ hσ
    exact (mem_endpointValueStabilizer_iff p0 σ).1 (hP0 hσ)
  · intro σ hσ
    exact (mem_endpointValueStabilizer_iff p1 σ).1 (hP1 hσ)

theorem compiledMap_isGMap_of_le_stabilizerMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (hG :
      G ≤ (((strictPointedRelationStabilizer R_out ⊓
          strictPointedRelationStabilizer R_in) ⊓
            endpointValueStabilizer p0) ⊓
              endpointValueStabilizer p1)) :
    IsGMap G (compiledMap R_out R_in p0 p1) := by
  exact compiledMap_isGMap_of_le_stabilizers
    (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1)
    (fun σ hσ => (((hG hσ).1).1).1)
    (fun σ hσ => (((hG hσ).1).1).2)
    (fun σ hσ => ((hG hσ).1).2)
    (fun σ hσ => (hG hσ).2)

theorem Sym_compiledMap_le_strictPointedRelationStabilizer_out
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    Sym (compiledMap R_out R_in p0 p1) ≤
      strictPointedRelationStabilizer R_out := by
  intro σ hσ
  refine (mem_strictPointedRelationStabilizer_iff R_out σ).2 ?_
  intro e
  have hσinv : σ⁻¹ ∈ Sym (compiledMap R_out R_in p0 p1) :=
    (Sym (compiledMap R_out R_in p0 p1)).inv_mem hσ
  have hEval :
      compiledMap R_out R_in p0 p1 (e.row.rightAct σ⁻¹) (σ e.point) =
        (compiledMap R_out R_in p0 p1 e.row).rightAct σ⁻¹ (σ e.point) := by
    exact congrFun (hσinv e.row) (σ e.point)
  have hRow :
      compiledMap R_out R_in p0 p1 (σ • e).row (σ • e).point =
        compiledMap R_out R_in p0 p1 e.row e.point := by
    simpa [BoolSeq.rightAct] using hEval
  constructor
  · intro he
    have hTrue :
        compiledMap R_out R_in p0 p1 e.row e.point = true :=
      (outsideRelationEdge_mem_iff_compiledMap_eq_true
        (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) e).1 he
    have hTrueσ :
        compiledMap R_out R_in p0 p1 (σ • e).row (σ • e).point = true := by
      rwa [hRow]
    exact (outsideRelationEdge_mem_iff_compiledMap_eq_true
      (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) (σ • e)).2 hTrueσ
  · intro heσ
    have hTrueσ :
        compiledMap R_out R_in p0 p1 (σ • e).row (σ • e).point = true :=
      (outsideRelationEdge_mem_iff_compiledMap_eq_true
        (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) (σ • e)).1 heσ
    have hTrue :
        compiledMap R_out R_in p0 p1 e.row e.point = true := by
      rwa [← hRow]
    exact (outsideRelationEdge_mem_iff_compiledMap_eq_true
      (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) e).2 hTrue

theorem Sym_compiledMap_le_strictPointedRelationStabilizer_in
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    Sym (compiledMap R_out R_in p0 p1) ≤
      strictPointedRelationStabilizer R_in := by
  intro σ hσ
  refine (mem_strictPointedRelationStabilizer_iff R_in σ).2 ?_
  intro e
  have hσinv : σ⁻¹ ∈ Sym (compiledMap R_out R_in p0 p1) :=
    (Sym (compiledMap R_out R_in p0 p1)).inv_mem hσ
  have hEval :
      compiledMap R_out R_in p0 p1 (e.row.complement.rightAct σ⁻¹) (σ e.point) =
        (compiledMap R_out R_in p0 p1 e.row.complement).rightAct σ⁻¹ (σ e.point) := by
    exact congrFun (hσinv e.row.complement) (σ e.point)
  have hRow :
      compiledMap R_out R_in p0 p1 (σ • e).row.complement (σ • e).point =
        compiledMap R_out R_in p0 p1 e.row.complement e.point := by
    simpa [BoolSeq.rightAct, complement_rightAct] using hEval
  constructor
  · intro he
    have hFalse :
        compiledMap R_out R_in p0 p1 e.row.complement e.point = false :=
      (insideRelationEdge_mem_iff_compiledMap_eq_false
        (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) e).1 he
    have hFalseσ :
        compiledMap R_out R_in p0 p1 (σ • e).row.complement (σ • e).point = false := by
      rwa [hRow]
    exact (insideRelationEdge_mem_iff_compiledMap_eq_false
      (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) (σ • e)).2 hFalseσ
  · intro heσ
    have hFalseσ :
        compiledMap R_out R_in p0 p1 (σ • e).row.complement (σ • e).point = false :=
      (insideRelationEdge_mem_iff_compiledMap_eq_false
        (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) (σ • e)).1 heσ
    have hFalse :
        compiledMap R_out R_in p0 p1 e.row.complement e.point = false := by
      rwa [← hRow]
    exact (insideRelationEdge_mem_iff_compiledMap_eq_false
      (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) e).2 hFalse

theorem Sym_compiledMap_le_endpointValueStabilizer_zero
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    Sym (compiledMap R_out R_in p0 p1) ≤ endpointValueStabilizer p0 := by
  intro σ hσ
  refine (mem_endpointValueStabilizer_iff p0 σ).2 ?_
  have hZero := hσ BoolSeq.zero
  have hFix : p0 = p0.rightAct σ := by
    simpa [compiledMap, BoolSeq.rightAct_zero] using hZero
  exact hFix.symm

private theorem rightAct_eq_self_of_one_eq_zero
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n))
    (h10 : (BoolSeq.one : BoolSeq n) = BoolSeq.zero) :
    x.rightAct σ = x := by
  funext i
  have hbit : (BoolSeq.one : BoolSeq n) i = BoolSeq.zero i := congrFun h10 i
  have : False := by simpa [BoolSeq.one, BoolSeq.zero] using hbit
  exact False.elim this

theorem Sym_compiledMap_le_endpointValueStabilizer_one
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    Sym (compiledMap R_out R_in p0 p1) ≤ endpointValueStabilizer p1 := by
  intro σ hσ
  refine (mem_endpointValueStabilizer_iff p1 σ).2 ?_
  by_cases h10 : (BoolSeq.one : BoolSeq n) = BoolSeq.zero
  · exact rightAct_eq_self_of_one_eq_zero p1 σ h10
  · have hOne := hσ BoolSeq.one
    have hFix : p1 = p1.rightAct σ := by
      simpa [compiledMap, BoolSeq.rightAct_one, h10] using hOne
    exact hFix.symm

theorem Sym_compiledMap_le_stabilizerMeet
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    Sym (compiledMap R_out R_in p0 p1) ≤
      (((strictPointedRelationStabilizer R_out ⊓
          strictPointedRelationStabilizer R_in) ⊓
            endpointValueStabilizer p0) ⊓
              endpointValueStabilizer p1) := by
  intro σ hσ
  exact ⟨⟨⟨
    Sym_compiledMap_le_strictPointedRelationStabilizer_out R_out R_in p0 p1 hσ,
    Sym_compiledMap_le_strictPointedRelationStabilizer_in R_out R_in p0 p1 hσ⟩,
    Sym_compiledMap_le_endpointValueStabilizer_zero R_out R_in p0 p1 hσ⟩,
    Sym_compiledMap_le_endpointValueStabilizer_one R_out R_in p0 p1 hσ⟩

theorem stabilizerMeet_le_Sym_compiledMap
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    (((strictPointedRelationStabilizer R_out ⊓
        strictPointedRelationStabilizer R_in) ⊓
          endpointValueStabilizer p0) ⊓
            endpointValueStabilizer p1) ≤
      Sym (compiledMap R_out R_in p0 p1) := by
  exact IsGMap.le_Sym
    (compiledMap_isGMap_of_le_stabilizerMeet
      (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) (G := _)
      (by intro σ hσ; exact hσ))

theorem Sym_compiledMap_eq_stabilizerMeet
    (R_out R_in : StrictPointedRelation n) (p0 p1 : BoolSeq n) :
    Sym (compiledMap R_out R_in p0 p1) =
      (((strictPointedRelationStabilizer R_out ⊓
          strictPointedRelationStabilizer R_in) ⊓
            endpointValueStabilizer p0) ⊓
              endpointValueStabilizer p1) := by
  exact le_antisymm
    (Sym_compiledMap_le_stabilizerMeet R_out R_in p0 p1)
    (stabilizerMeet_le_Sym_compiledMap R_out R_in p0 p1)

theorem compiledMap_symm_eq_of_stabilizerMeet_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (hG :
      (((strictPointedRelationStabilizer R_out ⊓
          strictPointedRelationStabilizer R_in) ⊓
            endpointValueStabilizer p0) ⊓
              endpointValueStabilizer p1) = G) :
    Sym (compiledMap R_out R_in p0 p1) = G := by
  calc
    Sym (compiledMap R_out R_in p0 p1)
        = (((strictPointedRelationStabilizer R_out ⊓
              strictPointedRelationStabilizer R_in) ⊓
                endpointValueStabilizer p0) ⊓
                  endpointValueStabilizer p1) :=
          Sym_compiledMap_eq_stabilizerMeet R_out R_in p0 p1
    _ = G := hG

theorem compiledMap_fixedPointFree_of_endpointPayload_of_hasTwoLaneDiscrepancy
    [NeZero n]
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (hp0 : p0 ≠ BoolSeq.zero) (hp1 : p1 ≠ BoolSeq.one)
    (hRows :
      ∀ A, ∀ hA0 : A ≠ BoolSeq.zero, ∀ hA1 : A ≠ BoolSeq.one,
        HasTwoLaneDiscrepancy R_out R_in A hA0 hA1) :
    FixedPointFree (compiledMap R_out R_in p0 p1) := by
  intro A
  by_cases hA0 : A = BoolSeq.zero
  · subst hA0
    simpa [compiledMap] using hp0
  · by_cases hA1 : A = BoolSeq.one
    · subst hA1
      simpa [compiledMap, one_ne_zero (n := n)] using hp1
    · rcases hRows A hA0 hA1 with hOut | hIn
      · exact
          (TwoLanePointedRelationCompiler.compiledMap_ne_self_of_hasOutsideDiscrepancy
            (R_out := R_out) (R_in := R_in)
            (A := A) (hA0 := hA0) (hA1 := hA1) hOut) ∘
            (by simpa [compiledMap, hA0, hA1])
      · exact
          (TwoLanePointedRelationCompiler.compiledMap_ne_self_of_hasInsideDiscrepancy
            (R_out := R_out) (R_in := R_in)
            (A := A) (hA0 := hA0) (hA1 := hA1) hIn) ∘
            (by simpa [compiledMap, hA0, hA1])

theorem fpfRepresentable_of_stabilizerMeet_eq [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R_out R_in : StrictPointedRelation n} {p0 p1 : BoolSeq n}
    (hG :
      (((strictPointedRelationStabilizer R_out ⊓
          strictPointedRelationStabilizer R_in) ⊓
            endpointValueStabilizer p0) ⊓
              endpointValueStabilizer p1) = G)
    (hp0 : p0 ≠ BoolSeq.zero) (hp1 : p1 ≠ BoolSeq.one)
    (hRows :
      ∀ A, ∀ hA0 : A ≠ BoolSeq.zero, ∀ hA1 : A ≠ BoolSeq.one,
        HasTwoLaneDiscrepancy R_out R_in A hA0 hA1) :
    FPFRepresentable G := by
  refine ⟨compiledMap R_out R_in p0 p1, ?_, ?_⟩
  · exact compiledMap_symm_eq_of_stabilizerMeet_eq
      (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) hG
  · exact compiledMap_fixedPointFree_of_endpointPayload_of_hasTwoLaneDiscrepancy
      (R_out := R_out) (R_in := R_in) (p0 := p0) (p1 := p1) hp0 hp1 hRows

theorem compiledMap_outside_inside_payload_eq [NeZero n]
    (f : BoolSeq n → BoolSeq n) :
    compiledMap (outsideRelationOfMap f) (insideRelationOfMap f)
      (f BoolSeq.zero) (f BoolSeq.one) = f := by
  funext A
  by_cases hA0 : A = BoolSeq.zero
  · subst hA0
    simp [compiledMap]
  · by_cases hA1 : A = BoolSeq.one
    · subst hA1
      simp [compiledMap, hA0]
    · simpa [compiledMap, hA0, hA1] using
        (ArbitraryMapTwoPointedRelations.compiledMap_outside_inside_eq_of_ne_zero_of_ne_one
          (f := f) (A := A) hA0 hA1)

theorem compiledMap_extract_eq_endpointSwapNormalize [NeZero n]
    (f : BoolSeq n → BoolSeq n) :
    let nf := endpointSwapNormalize f
    compiledMap (outsideRelationOfMap nf) (insideRelationOfMap nf)
      (nf BoolSeq.zero) (nf BoolSeq.one) = nf := by
  intro nf
  exact compiledMap_outside_inside_payload_eq (f := nf)

theorem extracted_stabilizerMeet_eq_Sym_of_map [NeZero n]
    (f : BoolSeq n → BoolSeq n) :
    (((strictPointedRelationStabilizer (outsideRelationOfMap f) ⊓
        strictPointedRelationStabilizer (insideRelationOfMap f)) ⊓
          endpointValueStabilizer (f BoolSeq.zero)) ⊓
            endpointValueStabilizer (f BoolSeq.one)) =
      Sym f := by
  calc
    (((strictPointedRelationStabilizer (outsideRelationOfMap f) ⊓
        strictPointedRelationStabilizer (insideRelationOfMap f)) ⊓
          endpointValueStabilizer (f BoolSeq.zero)) ⊓
            endpointValueStabilizer (f BoolSeq.one))
        = Sym (compiledMap (outsideRelationOfMap f) (insideRelationOfMap f)
            (f BoolSeq.zero) (f BoolSeq.one)) := by
              symm
              exact Sym_compiledMap_eq_stabilizerMeet
                (outsideRelationOfMap f) (insideRelationOfMap f)
                (f BoolSeq.zero) (f BoolSeq.one)
    _ = Sym f := by
      rw [compiledMap_outside_inside_payload_eq (f := f)]

theorem extracted_stabilizerMeet_eq_Sym_endpointSwapNormalize [NeZero n]
    (f : BoolSeq n → BoolSeq n) :
    let nf := endpointSwapNormalize f
    (((strictPointedRelationStabilizer (outsideRelationOfMap nf) ⊓
        strictPointedRelationStabilizer (insideRelationOfMap nf)) ⊓
          endpointValueStabilizer (nf BoolSeq.zero)) ⊓
            endpointValueStabilizer (nf BoolSeq.one)) =
      Sym f := by
  intro nf
  calc
    (((strictPointedRelationStabilizer (outsideRelationOfMap nf) ⊓
        strictPointedRelationStabilizer (insideRelationOfMap nf)) ⊓
          endpointValueStabilizer (nf BoolSeq.zero)) ⊓
            endpointValueStabilizer (nf BoolSeq.one))
        = Sym nf := extracted_stabilizerMeet_eq_Sym_of_map (f := nf)
    _ = Sym f := Sym_endpointSwapNormalize_unrestricted (f := f)

end EndpointPayloadTwoLaneCompiler

end PermGroupBoolean.Q2fpf

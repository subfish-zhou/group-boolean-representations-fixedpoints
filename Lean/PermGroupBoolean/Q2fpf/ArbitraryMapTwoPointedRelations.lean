import PermGroupBoolean.Q2fpf.TwoLanePointedRelationCompiler
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open TwoLanePointedRelationCompiler

variable {n : ℕ}

namespace ArbitraryMapTwoPointedRelations

def outsideRelationOfMap (f : BoolSeq n → BoolSeq n) : StrictPointedRelation n :=
  { e | f e.row e.point = true }

def insideRelationOfMap (f : BoolSeq n → BoolSeq n) : StrictPointedRelation n :=
  { e | f e.row.complement e.point = false }

@[simp] theorem mem_outsideRelationOfMap_iff
    (f : BoolSeq n → BoolSeq n) (e : StrictPointedEdge n) :
    e ∈ outsideRelationOfMap f ↔ f e.row e.point = true :=
  Iff.rfl

@[simp] theorem mem_insideRelationOfMap_iff
    (f : BoolSeq n → BoolSeq n) (e : StrictPointedEdge n) :
    e ∈ insideRelationOfMap f ↔ f e.row.complement e.point = false :=
  Iff.rfl

theorem rowOfStrictPointedRelation_outsideRelationOfMap_eq
    (f : BoolSeq n → BoolSeq n) {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) (hAi : A i = false) :
    rowOfStrictPointedRelation (outsideRelationOfMap f) A i = f A i := by
  cases hfi : f A i <;>
    simp [rowOfStrictPointedRelation, outsideRelationOfMap, hA0, hA1, hAi, hfi]

theorem rowOfStrictPointedRelation_insideRelationOfMap_complement_eq
    (f : BoolSeq n → BoolSeq n) {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) (hAi : A i = true) :
    rowOfStrictPointedRelation (insideRelationOfMap f) A.complement i = !(f A i) := by
  have hAc0 : A.complement ≠ BoolSeq.zero :=
    complement_ne_zero_of_ne_one hA1
  have hAc1 : A.complement ≠ BoolSeq.one :=
    complement_ne_one_of_ne_zero hA0
  have hAcBit : A.complement i = false := by
    simp [BoolSeq.complement, hAi]
  cases hfi : f A i <;>
    simp [rowOfStrictPointedRelation, insideRelationOfMap, hAc0, hAc1, hAcBit,
      BoolSeq.complement_complement, hfi]

theorem compiledMap_outside_inside_apply_eq_of_ne_zero_of_ne_one
    (f : BoolSeq n → BoolSeq n) {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) :
    compiledMap (outsideRelationOfMap f) (insideRelationOfMap f) A i = f A i := by
  by_cases hAi : A i = true
  · rw [compiledMap_apply_inside
      (R_out := outsideRelationOfMap f) (R_in := insideRelationOfMap f) hA0 hA1 hAi]
    simp [rowOfStrictPointedRelation_insideRelationOfMap_complement_eq
      (f := f) hA0 hA1 hAi]
  · have hAi' : A i = false := by
      cases hbit : A i <;> simp [hbit] at hAi ⊢
    rw [compiledMap_apply_outside
      (R_out := outsideRelationOfMap f) (R_in := insideRelationOfMap f) hA0 hA1 hAi']
    exact rowOfStrictPointedRelation_outsideRelationOfMap_eq (f := f) hA0 hA1 hAi'

theorem compiledMap_outside_inside_eq_of_ne_zero_of_ne_one
    (f : BoolSeq n → BoolSeq n) {A : BoolSeq n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) :
    compiledMap (outsideRelationOfMap f) (insideRelationOfMap f) A = f A := by
  funext i
  exact compiledMap_outside_inside_apply_eq_of_ne_zero_of_ne_one
    (f := f) hA0 hA1

theorem compiledMap_outside_inside_eq_of_endpointNormalized [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (h0 : f BoolSeq.zero = BoolSeq.one)
    (h1 : f BoolSeq.one = BoolSeq.zero) :
    compiledMap (outsideRelationOfMap f) (insideRelationOfMap f) = f := by
  funext A
  by_cases hA0 : A = BoolSeq.zero
  · subst hA0
    simp [h0]
  · by_cases hA1 : A = BoolSeq.one
    · subst hA1
      calc
        compiledMap (outsideRelationOfMap f) (insideRelationOfMap f) BoolSeq.one
            = BoolSeq.zero :=
              compiledMap_one (outsideRelationOfMap f) (insideRelationOfMap f)
        _ = f BoolSeq.one := h1.symm
    · exact compiledMap_outside_inside_eq_of_ne_zero_of_ne_one
        (f := f) hA0 hA1

theorem compiledMap_outside_inside_apply_eq_of_endpointNormalized [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (h0 : f BoolSeq.zero = BoolSeq.one)
    (h1 : f BoolSeq.one = BoolSeq.zero)
    (A : BoolSeq n) (i : Fin n) :
    compiledMap (outsideRelationOfMap f) (insideRelationOfMap f) A i = f A i := by
  exact congrFun
    (congrFun
      (compiledMap_outside_inside_eq_of_endpointNormalized
        (f := f) h0 h1) A) i

theorem stabilizerMeet_outside_inside_eq_Sym_of_endpointNormalized [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (h0 : f BoolSeq.zero = BoolSeq.one)
    (h1 : f BoolSeq.one = BoolSeq.zero) :
    strictPointedRelationStabilizer (outsideRelationOfMap f) ⊓
        strictPointedRelationStabilizer (insideRelationOfMap f) =
      Sym f := by
  calc
    strictPointedRelationStabilizer (outsideRelationOfMap f) ⊓
        strictPointedRelationStabilizer (insideRelationOfMap f)
        = Sym (compiledMap (outsideRelationOfMap f) (insideRelationOfMap f)) := by
          symm
          exact Sym_compiledMap_eq_stabilizerMeet
            (outsideRelationOfMap f) (insideRelationOfMap f)
    _ = Sym f := by
      rw [compiledMap_outside_inside_eq_of_endpointNormalized (f := f) h0 h1]

theorem hasTwoLaneDiscrepancy_iff_exists_compiledMap_row_discrepancy
    {R_out R_in : StrictPointedRelation n} {A : BoolSeq n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) :
    HasTwoLaneDiscrepancy R_out R_in A hA0 hA1 ↔
      ∃ i : Fin n, compiledMap R_out R_in A i ≠ A i := by
  constructor
  · intro hDisc
    rcases hDisc with hOut | hIn
    · rcases hOut with ⟨i, hAi, hMem⟩
      exact ⟨i,
        (outsideEdge_mem_iff_compiledMap_discrepancy
          (R_out := R_out) (R_in := R_in) hA0 hA1 hAi).1 hMem⟩
    · rcases hIn with ⟨i, hAi, hMem⟩
      exact ⟨i,
        (insideEdge_mem_iff_compiledMap_discrepancy
          (R_out := R_out) (R_in := R_in) hA0 hA1 hAi).1 hMem⟩
  · rintro ⟨i, hi⟩
    by_cases hAi : A i = false
    · exact Or.inl ⟨i, hAi,
        (outsideEdge_mem_iff_compiledMap_discrepancy
          (R_out := R_out) (R_in := R_in) hA0 hA1 hAi).2 hi⟩
    · have hAi' : A i = true := by
        cases hbit : A i with
        | false =>
            exfalso
            exact hAi hbit
        | true =>
            rfl
      exact Or.inr ⟨i, hAi',
        (insideEdge_mem_iff_compiledMap_discrepancy
          (R_out := R_out) (R_in := R_in) hA0 hA1 hAi').2 hi⟩

theorem hasTwoLaneDiscrepancy_outside_inside_iff_exists_row_discrepancy
    (f : BoolSeq n → BoolSeq n) {A : BoolSeq n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) :
    HasTwoLaneDiscrepancy (outsideRelationOfMap f) (insideRelationOfMap f) A hA0 hA1 ↔
      ∃ i : Fin n, f A i ≠ A i := by
  constructor
  · intro hDisc
    rcases
        (hasTwoLaneDiscrepancy_iff_exists_compiledMap_row_discrepancy
          (R_out := outsideRelationOfMap f) (R_in := insideRelationOfMap f) hA0 hA1).1 hDisc
      with ⟨i, hi⟩
    exact ⟨i, by
      simpa [compiledMap_outside_inside_apply_eq_of_ne_zero_of_ne_one
        (f := f) hA0 hA1] using hi⟩
  · rintro ⟨i, hi⟩
    exact
      (hasTwoLaneDiscrepancy_iff_exists_compiledMap_row_discrepancy
        (R_out := outsideRelationOfMap f) (R_in := insideRelationOfMap f) hA0 hA1).2
        ⟨i, by
          simpa [compiledMap_outside_inside_apply_eq_of_ne_zero_of_ne_one
            (f := f) hA0 hA1] using hi⟩

private theorem zero_ne_one [NeZero n] :
    (BoolSeq.zero : BoolSeq n) ≠ BoolSeq.one := by
  intro h
  exact one_ne_zero (n := n) h.symm

private theorem exists_coordinate_ne_of_ne
    {A B : BoolSeq n} (hAB : A ≠ B) :
    ∃ i : Fin n, A i ≠ B i := by
  classical
  by_contra hNo
  apply hAB
  funext i
  by_contra hneq
  exact hNo ⟨i, hneq⟩

theorem fixedPointFree_iff_forall_nonendpoint_row_discrepancy [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    (h0 : f BoolSeq.zero = BoolSeq.one)
    (h1 : f BoolSeq.one = BoolSeq.zero) :
    FixedPointFree f ↔
      ∀ A, A ≠ BoolSeq.zero → A ≠ BoolSeq.one → ∃ i : Fin n, f A i ≠ A i := by
  constructor
  · intro hFpf A _ _
    exact exists_coordinate_ne_of_ne (hFpf A)
  · intro hRows
    have hDiscRows :
        ∀ A, ∀ hA0 : A ≠ BoolSeq.zero, ∀ hA1 : A ≠ BoolSeq.one,
          HasTwoLaneDiscrepancy (outsideRelationOfMap f) (insideRelationOfMap f) A hA0 hA1 := by
      intro A hA0 hA1
      exact
        (hasTwoLaneDiscrepancy_outside_inside_iff_exists_row_discrepancy
          (f := f) hA0 hA1).2 (hRows A hA0 hA1)
    have hCompiledFpf :
        FixedPointFree (compiledMap (outsideRelationOfMap f) (insideRelationOfMap f)) :=
      compiledMap_fixedPointFree_of_hasTwoLaneDiscrepancy
        (R_out := outsideRelationOfMap f) (R_in := insideRelationOfMap f) hDiscRows
    intro A
    have hA := hCompiledFpf A
    simpa [compiledMap_outside_inside_eq_of_endpointNormalized (f := f) h0 h1] using hA

theorem fixedPointFree_iff_forall_nonendpoint_twoLaneDiscrepancy [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    (h0 : f BoolSeq.zero = BoolSeq.one)
    (h1 : f BoolSeq.one = BoolSeq.zero) :
    FixedPointFree f ↔
      ∀ A, ∀ hA0 : A ≠ BoolSeq.zero, ∀ hA1 : A ≠ BoolSeq.one,
        HasTwoLaneDiscrepancy (outsideRelationOfMap f) (insideRelationOfMap f) A hA0 hA1 := by
  rw [fixedPointFree_iff_forall_nonendpoint_row_discrepancy
    (f := f) h0 h1]
  constructor
  · intro hRows A hA0 hA1
    exact
      (hasTwoLaneDiscrepancy_outside_inside_iff_exists_row_discrepancy
        (f := f) hA0 hA1).2 (hRows A hA0 hA1)
  · intro hRows A hA0 hA1
    exact
      (hasTwoLaneDiscrepancy_outside_inside_iff_exists_row_discrepancy
        (f := f) hA0 hA1).1 (hRows A hA0 hA1)

theorem extractedRelationPair_exact_of_symm_eq_of_endpointNormalized [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G)
    (h0 : f BoolSeq.zero = BoolSeq.one)
    (h1 : f BoolSeq.one = BoolSeq.zero) :
    strictPointedRelationStabilizer (outsideRelationOfMap f) ⊓
        strictPointedRelationStabilizer (insideRelationOfMap f) =
      G := by
  calc
    strictPointedRelationStabilizer (outsideRelationOfMap f) ⊓
        strictPointedRelationStabilizer (insideRelationOfMap f)
        = Sym f :=
          stabilizerMeet_outside_inside_eq_Sym_of_endpointNormalized
            (f := f) h0 h1
    _ = G := hSym

theorem exists_exactRelationPair_of_symm_eq_of_endpointNormalized [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G)
    (h0 : f BoolSeq.zero = BoolSeq.one)
    (h1 : f BoolSeq.one = BoolSeq.zero) :
    ∃ R_out R_in,
      strictPointedRelationStabilizer R_out ⊓
        strictPointedRelationStabilizer R_in = G := by
  refine ⟨outsideRelationOfMap f, insideRelationOfMap f, ?_⟩
  exact extractedRelationPair_exact_of_symm_eq_of_endpointNormalized
    (f := f) hSym h0 h1

structure EndpointNormalizedRepresentingWitness
    (G : Subgroup (Equiv.Perm (Fin n))) where
  map : BoolSeq n → BoolSeq n
  symm_eq : Sym map = G
  map_zero : map BoolSeq.zero = BoolSeq.one
  map_one : map BoolSeq.one = BoolSeq.zero

theorem EndpointNormalizedRepresentingWitness.representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : EndpointNormalizedRepresentingWitness (n := n) G) :
    Representable G :=
  ⟨w.map, w.symm_eq⟩

theorem EndpointNormalizedRepresentingWitness.exactRelationPair [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : EndpointNormalizedRepresentingWitness (n := n) G) :
    strictPointedRelationStabilizer (outsideRelationOfMap w.map) ⊓
        strictPointedRelationStabilizer (insideRelationOfMap w.map) =
      G :=
  extractedRelationPair_exact_of_symm_eq_of_endpointNormalized
    (f := w.map) w.symm_eq w.map_zero w.map_one

theorem EndpointNormalizedRepresentingWitness.exists_exactRelationPair [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : EndpointNormalizedRepresentingWitness (n := n) G) :
    ∃ R_out R_in,
      strictPointedRelationStabilizer R_out ⊓
        strictPointedRelationStabilizer R_in = G := by
  refine ⟨outsideRelationOfMap w.map, insideRelationOfMap w.map, ?_⟩
  exact w.exactRelationPair

end ArbitraryMapTwoPointedRelations

end PermGroupBoolean.Q2fpf

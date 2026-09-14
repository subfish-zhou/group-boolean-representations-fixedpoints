import PermGroupBoolean.Q2fpf.EndpointPayloadTwoLaneCompiler

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open TwoLanePointedRelationCompiler
open EndpointPayloadTwoLaneCompiler

variable {n : ℕ}

namespace EndpointPayloadExactBranch

/-- Universal and empty strict pointed relations have no symmetry restriction. -/
theorem strictPointedRelationStabilizer_univ :
    strictPointedRelationStabilizer (Set.univ : StrictPointedRelation n) = ⊤ := by
  ext σ
  rw [mem_strictPointedRelationStabilizer_iff]
  simp

theorem strictPointedRelationStabilizer_empty :
    strictPointedRelationStabilizer (∅ : StrictPointedRelation n) = ⊤ := by
  ext σ
  rw [mem_strictPointedRelationStabilizer_iff]
  simp

theorem exists_false_coordinate
    {A : BoolSeq n} (hA1 : A ≠ BoolSeq.one) :
    ∃ i : Fin n, A i = false := by
  by_contra h
  apply hA1
  funext i
  have hi : A i ≠ false := by
    intro hi
    exact h ⟨i, hi⟩
  simp [BoolSeq.one, Bool.not_eq_false] at hi ⊢
  exact hi

theorem universal_outside_row_discrepancy
    {A : BoolSeq n} (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) :
    HasTwoLaneDiscrepancy (Set.univ : StrictPointedRelation n)
      (∅ : StrictPointedRelation n) A hA0 hA1 := by
  left
  obtain ⟨i, hAi⟩ := exists_false_coordinate hA1
  exact ⟨i, hAi, Set.mem_univ _⟩

theorem endpointPayloadExact_of_normalized_stabilizerMeet_eq
    [NeZero n]
    {f : BoolSeq n → BoolSeq n}
    (hMeet :
      endpointValueStabilizer (endpointSwapNormalize f BoolSeq.zero) ⊓
          endpointValueStabilizer (endpointSwapNormalize f BoolSeq.one) = Sym f) :
    FPFRepresentable (Sym f) := by
  let nf := endpointSwapNormalize f
  have hRelations :
      (((strictPointedRelationStabilizer (Set.univ : StrictPointedRelation n) ⊓
          strictPointedRelationStabilizer (∅ : StrictPointedRelation n)) ⊓
            endpointValueStabilizer (nf BoolSeq.zero)) ⊓
              endpointValueStabilizer (nf BoolSeq.one)) = Sym f := by
    rw [strictPointedRelationStabilizer_univ,
      strictPointedRelationStabilizer_empty]
    simpa [nf] using hMeet
  apply fpfRepresentable_of_stabilizerMeet_eq hRelations
  · exact (endpointSwapNormalize_no_fixed_endpoints (n := n) f).1
  · exact (endpointSwapNormalize_no_fixed_endpoints (n := n) f).2
  · intro A hA0 hA1
    exact universal_outside_row_discrepancy hA0 hA1

theorem endpointPayloadExact_of_normalized_stabilizerMeet_eq_of_symm_eq
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G)
    (hMeet :
      endpointValueStabilizer (endpointSwapNormalize f BoolSeq.zero) ⊓
          endpointValueStabilizer (endpointSwapNormalize f BoolSeq.one) = G) :
    FPFRepresentable G := by
  rw [← hSym] at hMeet
  rw [← hSym]
  exact endpointPayloadExact_of_normalized_stabilizerMeet_eq hMeet

end EndpointPayloadExactBranch

end PermGroupBoolean.Q2fpf

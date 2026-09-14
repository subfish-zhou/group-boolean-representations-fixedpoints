import PermGroupBoolean.Legacy.PrimitiveClassification
import PermGroupBoolean.C3Calibration

/-! Read-only production audit: C3 on its literal three-point carrier refutes
    the current all-positive-degree primitive classifier. No production edits.
    Method: prime-degree primitivity; an existing eight-Bool-case orbit witness;
    parity exclusion; constructor/degree elimination. -/

open PermGroupBoolean PermGroupBoolean.Q2fpf C3Calibration

namespace ClassifierBoundary

theorem C3_pretransitive : MulAction.IsPretransitive C3 (Fin 3) := by
  rw [MulAction.isPretransitive_iff_base (0 : Fin 3)]
  intro x
  fin_cases x
  · exact ⟨⟨1, C3.one_mem⟩, rfl⟩
  · exact ⟨⟨c3, c3_mem_C3⟩, by decide⟩
  · exact ⟨⟨c3 * c3, C3.mul_mem c3_mem_C3 c3_mem_C3⟩, by decide⟩

theorem C3_primitive : PrimitiveOn C3 := by
  letI := C3_pretransitive
  exact MulAction.IsPreprimitive.of_prime_card (by norm_num)

/-- General structural bridge: every relation stabilizer is orbit-closed. -/
theorem orbitClosure_le_relationStabilizer {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (R : Set (BoolSeq n))
    (hG : G ≤ relationStabilizer R) :
    BoolSeq.OrbitClosure G ≤ relationStabilizer R := by
  intro σ hσ x
  obtain ⟨g, hg⟩ := hσ x
  rw [hg]
  exact hG g.property x

theorem C3_not_relation (R : Set (BoolSeq 3)) : relationStabilizer R ≠ C3 := by
  intro hR
  have hle : C3 ≤ relationStabilizer R := le_of_eq hR.symm
  have hr := orbitClosure_le_relationStabilizer C3 R hle r12_mem_orbitClosure_C3
  rw [hR] at hr
  exact r12_not_in_C3 hr

theorem no_DVSRow_degree_three (r : DVSRow) : r.degree ≠ 3 := by
  cases r <;> simp [DVSRow.degree]

theorem C3_no_classification_outcome : ¬ PrimitiveDVSClassificationOutcome C3 := by
  intro h
  cases h with
  | relation R hR => exact C3_not_relation R hR
  | naturalAlternating hn _ => omega
  | dvsException r hd _ => exact no_DVSRow_degree_three r hd

theorem not_PrimitiveDVSClassificationHypothesis :
    ¬ PrimitiveDVSClassificationHypothesis := by
  intro h
  exact C3_no_classification_outcome (h C3 C3_primitive)

#print axioms C3_primitive
#print axioms C3_not_relation
#print axioms not_PrimitiveDVSClassificationHypothesis

end ClassifierBoundary

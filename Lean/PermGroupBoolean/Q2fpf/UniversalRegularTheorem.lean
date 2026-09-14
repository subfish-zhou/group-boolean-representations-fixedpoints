import PermGroupBoolean.Q2fpf.RegularOrderTwoFPF
import PermGroupBoolean.Q2fpf.MinimalGeneratorCapacity
import PermGroupBoolean.Q2fpf.UniversalRegularGeneratorTargetAllocator

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

variable {H : Type} [Group H] [Fintype H] [DecidableEq H] [Nontrivial H]
variable {n : ℕ}

/-- Canonical front-half package attached to concrete group coordinates. -/
def universalRegularFrontHalf (coord : H ≃ Fin n) :
    UniversalRegularGeneratorFrontHalf :=
  universalRegularGeneratorFrontHalf (H := H) coord

theorem universalRegularFrontHalf_generatorIrredundant
    (coord : H ≃ Fin n) :
    GeneratorIrredundant (universalRegularFrontHalf (H := H) coord).gen := by
  simpa [universalRegularFrontHalf] using
    (universalRegularGeneratorFrontHalf_subgroup_irredundant (H := H) coord)

theorem universalRegularAllocator_exists
    (coord : H ≃ Fin n) (hcard : Fintype.card H ≠ 2) :
    Nonempty UniversalRegularGeneratorTargetAllocator := by
  let D : UniversalRegularGeneratorFrontHalf :=
    universalRegularFrontHalf (H := H) coord
  have hirr : GeneratorIrredundant D.gen :=
    universalRegularFrontHalf_generatorIrredundant (H := H) coord
  exact exists_universalRegularGeneratorTargetAllocator
    (coord := D.coord) (gen := D.gen)
    D.gens_generate D.generator_ne_one hirr D.inversionSeparated D.capacity
    (Or.inr (by simpa using hcard))

/-- Fully constructed universal target allocator for the actual regular action,
away from the unique `|H| = 2` obstruction. -/
noncomputable def universalRegularAllocator
    (coord : H ≃ Fin n) (hcard : Fintype.card H ≠ 2) :
    UniversalRegularGeneratorTargetAllocator := by
  let D : UniversalRegularGeneratorFrontHalf :=
    universalRegularFrontHalf (H := H) coord
  have hirr : GeneratorIrredundant D.gen :=
    universalRegularFrontHalf_generatorIrredundant (H := H) coord
  let A : UniversalRegularGeneratorTargetAllocation D.coord D.gen :=
    Classical.choice <| exists_universalRegularGeneratorTargetAllocation
      (coord := D.coord) (gen := D.gen)
      D.gens_generate D.generator_ne_one hirr D.inversionSeparated D.capacity
      (by simpa using hcard)
  exact A.toAllocator
    D.gens_generate D.generator_ne_one hirr D.inversionSeparated D.capacity

/-- Fully constructed edge-lane template data compiled from the canonical front
half and allocator. -/
noncomputable def universalRegularEdgeLaneTemplateData
    (coord : H ≃ Fin n) (hcard : Fintype.card H ≠ 2) :
    RegularGeneratorEdgeLaneTemplateData :=
  (universalRegularAllocator (H := H) coord hcard).toRegularGeneratorEdgeLaneTemplateData

/-- Concrete Bool map witnessing direct FPF representability of the actual left
regular subgroup. -/
noncomputable def universalRegularMap
    (coord : H ≃ Fin n) (hcard : Fintype.card H ≠ 2) :
    BoolSeq n → BoolSeq n :=
  (universalRegularEdgeLaneTemplateData (H := H) coord hcard).totalMap

theorem universalRegularMap_symmetry_exact
    (coord : H ≃ Fin n) (hcard : Fintype.card H ≠ 2) :
    Sym (universalRegularMap (H := H) coord hcard) = actualRegularSubgroup coord := by
  simpa [universalRegularMap, universalRegularEdgeLaneTemplateData,
    RegularGeneratorEdgeLaneTemplateData.actualRegularSubgroup] using
    (universalRegularEdgeLaneTemplateData (H := H) coord hcard).totalMap_symmetry_exact

theorem universalRegularMap_fixedPointFree
    (coord : H ≃ Fin n) (hcard : Fintype.card H ≠ 2) :
    FixedPointFree (universalRegularMap (H := H) coord hcard) := by
  simpa [universalRegularMap, universalRegularEdgeLaneTemplateData] using
    (universalRegularEdgeLaneTemplateData (H := H) coord hcard).totalMap_fixedPointFree

theorem actualRegularSubgroup_fpfRepresentable_of_card_ne_two
    (coord : H ≃ Fin n) (hcard : Fintype.card H ≠ 2) :
    FPFRepresentable (actualRegularSubgroup coord) := by
  refine ⟨universalRegularMap (H := H) coord hcard, ?_, ?_⟩
  · exact universalRegularMap_symmetry_exact (H := H) coord hcard
  · exact universalRegularMap_fixedPointFree (H := H) coord hcard

theorem actualRegularSubgroup_fpfRepresentable
    (coord : H ≃ Fin n) :
    FPFRepresentable (actualRegularSubgroup coord) := by
  by_cases hcard : Fintype.card H = 2
  · exact actualRegularSubgroup_card_two_fpfRepresentable coord hcard
  · exact actualRegularSubgroup_fpfRepresentable_of_card_ne_two (H := H) coord hcard

/-- Concrete Bool map selected from the unconditional FPF representability
statement for the actual regular subgroup. -/
noncomputable def universalRegularActualMap
    (coord : H ≃ Fin n) :
    BoolSeq n → BoolSeq n :=
  Classical.choose (actualRegularSubgroup_fpfRepresentable (H := H) coord)

theorem universalRegularActualMap_symmetry_exact
    (coord : H ≃ Fin n) :
    Sym (universalRegularActualMap (H := H) coord) = actualRegularSubgroup coord := by
  simpa [universalRegularActualMap] using
    (Classical.choose_spec (actualRegularSubgroup_fpfRepresentable (H := H) coord)).1

theorem universalRegularActualMap_fixedPointFree
    (coord : H ≃ Fin n) :
    FixedPointFree (universalRegularActualMap (H := H) coord) := by
  simpa [universalRegularActualMap] using
    (Classical.choose_spec (actualRegularSubgroup_fpfRepresentable (H := H) coord)).2

theorem q2fpf_actualRegular_of_card_ne_two
    (coord : H ≃ Fin n) (hcard : Fintype.card H ≠ 2) :
    actualRegularSubgroup coord ≠ ⊥ ∧ Representable (actualRegularSubgroup coord) →
      FPFRepresentable (actualRegularSubgroup coord) := by
  intro _
  exact actualRegularSubgroup_fpfRepresentable_of_card_ne_two (H := H) coord hcard

theorem q2fpf_actualRegular
    (coord : H ≃ Fin n) :
    actualRegularSubgroup coord ≠ ⊥ ∧ Representable (actualRegularSubgroup coord) →
      FPFRepresentable (actualRegularSubgroup coord) := by
  intro _
  exact actualRegularSubgroup_fpfRepresentable (H := H) coord

end

end PermGroupBoolean.Q2fpf

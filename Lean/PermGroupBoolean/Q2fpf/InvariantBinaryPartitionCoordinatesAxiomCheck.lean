import PermGroupBoolean.Q2fpf.InvariantBinaryPartitionCoordinates

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {N : ℕ}
variable (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
variable (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)

#check LeftSubtype
#check RightSubtype
#check leftCard
#check rightCard
#check leftChart
#check rightChart
#check combinedChart
#check combinedChart_apply_of_mem
#check combinedChart_apply_of_notMem
#check combinedChart_apply_mem_leftBlock_iff
#check combinedChart_apply_mem_rightBlock_iff

#check leftSubtypePerm
#check rightSubtypePerm
#check leftRestrictionHom
#check rightRestrictionHom
#check A
#check B
#check jointRelabelHom
#check S
#check coordinateSubgroup

#check jointRelabelHom_apply_eq_blockDiagPerm
#check S_le_blockDiag
#check leftProjection_surjective
#check rightProjection_surjective
#check actualRelabelSubgroup
#check actualRelabelSubgroup_eq_S
#check invariantBinaryPartitionCoordinates

#print axioms invariantBinaryPartitionCoordinates
#print axioms S_le_blockDiag
#print axioms leftProjection_surjective
#print axioms rightProjection_surjective
#print axioms actualRelabelSubgroup_eq_S

end PermGroupBoolean.Q2fpf

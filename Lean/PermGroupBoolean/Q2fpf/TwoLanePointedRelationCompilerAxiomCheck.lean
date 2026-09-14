import PermGroupBoolean.Q2fpf.TwoLanePointedRelationCompiler

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open TwoLanePointedRelationCompiler

variable {n : ℕ}
variable (R_out R_in : StrictPointedRelation n)
variable (G : Subgroup (Equiv.Perm (Fin n)))
variable (A : BoolSeq n) (i : Fin n)
variable (e : StrictPointedEdge n)

#check outsideEdge
#check insideEdge
#check compiledMap
#check compiledMap_apply_outside
#check compiledMap_apply_inside
#check outsideEdge_mem_iff_compiledMap_eq_true
#check outsideEdge_mem_iff_compiledMap_discrepancy
#check insideEdge_mem_iff_compiledMap_eq_false
#check insideEdge_mem_iff_compiledMap_discrepancy
#check outsideRelationEdge_mem_iff_compiledMap_eq_true
#check outsideRelationEdge_mem_iff_compiledMap_discrepancy
#check insideRelationEdge_mem_iff_compiledMap_eq_false
#check insideRelationEdge_mem_iff_compiledMap_discrepancy
#check compiledMap_isGMap_of_invariant
#check compiledMap_isGMap_of_le_stabilizerMeet
#check Sym_compiledMap_eq_stabilizerMeet
#check compiledMap_symm_eq_of_stabilizerMeet_eq
#check HasOutsideDiscrepancy
#check HasInsideDiscrepancy
#check HasTwoLaneDiscrepancy
#check compiledMap_fixedPointFree_of_hasTwoLaneDiscrepancy
#check fpfRepresentable_of_stabilizerMeet_eq

#print axioms compiledMap_isGMap_of_invariant
#print axioms Sym_compiledMap_eq_stabilizerMeet
#print axioms compiledMap_fixedPointFree_of_hasTwoLaneDiscrepancy
#print axioms fpfRepresentable_of_stabilizerMeet_eq

end PermGroupBoolean.Q2fpf

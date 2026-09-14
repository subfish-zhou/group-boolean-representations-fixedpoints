import PermGroupBoolean.Q2fpf.EndpointPayloadTwoLaneCompiler

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open EndpointPayloadTwoLaneCompiler

variable {n : ℕ}
variable (R_out R_in : StrictPointedRelation n)
variable (p0 p1 : BoolSeq n)
variable (f : BoolSeq n → BoolSeq n)
variable (G : Subgroup (Equiv.Perm (Fin n)))
variable (A : BoolSeq n) (i : Fin n)
variable (e : StrictPointedEdge n)

#check endpointValueStabilizer
#check mem_endpointValueStabilizer_iff
#check compiledMap
#check compiledMap_zero
#check compiledMap_one
#check compiledMap_of_ne_zero_of_ne_one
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
#check compiledMap_fixedPointFree_of_endpointPayload_of_hasTwoLaneDiscrepancy
#check fpfRepresentable_of_stabilizerMeet_eq
#check compiledMap_outside_inside_payload_eq
#check compiledMap_extract_eq_endpointSwapNormalize
#check extracted_stabilizerMeet_eq_Sym_of_map
#check extracted_stabilizerMeet_eq_Sym_endpointSwapNormalize

#print axioms Sym_compiledMap_eq_stabilizerMeet
#print axioms compiledMap_fixedPointFree_of_endpointPayload_of_hasTwoLaneDiscrepancy
#print axioms compiledMap_extract_eq_endpointSwapNormalize
#print axioms extracted_stabilizerMeet_eq_Sym_endpointSwapNormalize

end PermGroupBoolean.Q2fpf

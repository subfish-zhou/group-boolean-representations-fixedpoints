import PermGroupBoolean.Q2fpf.InvariantBinaryMarkerClosure

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {N : ℕ}
variable (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
variable (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
variable
  (left : MarkerEndpointFPFDatum (A G U hU))
  (right : MarkerEndpointFPFDatum (B G U hU))

#check invariantBinaryMarkerCanonicalSubdirectData
#check invariantBinaryMarkerCanonicalMarkerEndpointDatum
#check invariantBinaryMarkerRelabeledMarkerEndpointDatum
#check invariantBinaryMarkerActualDatum
#check invariantBinaryMarkerActualMap
#check invariantBinaryMarkerActualMap_symm_eq
#check invariantBinaryMarkerActualMap_fixedPointFree
#check invariantBinaryMarker_fpfRepresentable
#check q2fpf_invariantBinaryMarkerClosure

#print axioms invariantBinaryMarkerCanonicalSubdirectData
#print axioms invariantBinaryMarkerCanonicalMarkerEndpointDatum
#print axioms invariantBinaryMarkerRelabeledMarkerEndpointDatum
#print axioms invariantBinaryMarkerActualDatum
#print axioms invariantBinaryMarkerActualMap
#print axioms invariantBinaryMarkerActualMap_symm_eq
#print axioms invariantBinaryMarkerActualMap_fixedPointFree
#print axioms invariantBinaryMarker_fpfRepresentable
#print axioms q2fpf_invariantBinaryMarkerClosure

end PermGroupBoolean.Q2fpf

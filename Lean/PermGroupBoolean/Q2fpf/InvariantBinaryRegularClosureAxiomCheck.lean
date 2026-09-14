import PermGroupBoolean.Q2fpf.InvariantBinaryRegularClosure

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
  (leftMarkerDatum : MarkerEndpointFPFDatum (A G U hU))
  (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
  (hregB : IsRegularPermutationSubgroup (B G U hU))

#check invariantBinaryRegularCanonicalBaseDatum
#check actualRelabelSubgroup_eq_transportSubgroup
#check transport_actualRelabelSubgroup_symm_eq
#check invariantBinaryRegularCanonicalStepDatum
#check invariantBinaryRegularCanonicalMarkerEndpointDatumFromMarker
#check invariantBinaryRegularCanonicalMarkerEndpointDatum
#check invariantBinaryRegularRelabeledMarkerEndpointDatumFromMarker
#check invariantBinaryRegularRelabeledMarkerEndpointDatum
#check invariantBinaryRegularActualDatumFromMarker
#check invariantBinaryRegularActualDatum
#check invariantBinaryRegularActualMapFromMarker
#check invariantBinaryRegularActualMap
#check invariantBinaryRegularActualMapFromMarker_symm_eq
#check invariantBinaryRegularActualMap_symm_eq
#check invariantBinaryRegularActualMapFromMarker_fixedPointFree
#check invariantBinaryRegularActualMap_fixedPointFree
#check invariantBinaryRegular_fpfRepresentableFromMarker
#check invariantBinaryRegular_fpfRepresentable
#check q2fpf_invariantBinaryRegularClosure

#print axioms invariantBinaryRegularCanonicalMarkerEndpointDatumFromMarker
#print axioms invariantBinaryRegularRelabeledMarkerEndpointDatumFromMarker
#print axioms invariantBinaryRegularActualDatumFromMarker
#print axioms invariantBinaryRegularActualMapFromMarker
#print axioms invariantBinaryRegularActualMapFromMarker_symm_eq
#print axioms invariantBinaryRegularActualMapFromMarker_fixedPointFree
#print axioms invariantBinaryRegular_fpfRepresentableFromMarker
#print axioms invariantBinaryRegularActualDatum
#print axioms invariantBinaryRegularActualMap
#print axioms invariantBinaryRegularActualMap_symm_eq
#print axioms invariantBinaryRegularActualMap_fixedPointFree
#print axioms invariantBinaryRegular_fpfRepresentable
#print axioms q2fpf_invariantBinaryRegularClosure

end PermGroupBoolean.Q2fpf

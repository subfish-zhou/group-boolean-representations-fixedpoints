import PermGroupBoolean.Q2fpf.MarkerMarkerSubdirectFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {m n : ℕ}
variable {A : Subgroup (Perm m)}
variable {B : Subgroup (Perm n)}
variable {S : Subgroup (Perm (m + n))}

variable (d : MarkerMarkerSubdirectFPFData A B S)

#check MarkerMarkerSubdirectFPFData
#check MarkerMarkerSubdirectFPFData.preserves_directedSeam_iff_mem
#check MarkerMarkerSubdirectFPFData.seamCompiledMap_symm_eq
#check MarkerMarkerSubdirectFPFData.compiledMap_endpointSwap
#check MarkerMarkerSubdirectFPFData.compiledMap_symm_eq
#check MarkerMarkerSubdirectFPFData.compiledMap_fixedPointFree
#check MarkerMarkerSubdirectFPFData.combinedMarkerOrbit_injective
#check MarkerMarkerSubdirectFPFData.markerEndpointFPFDatum

#print axioms MarkerMarkerSubdirectFPFData.preserves_directedSeam_iff_mem
#print axioms MarkerMarkerSubdirectFPFData.seamCompiledMap_symm_eq
#print axioms MarkerMarkerSubdirectFPFData.compiledMap_endpointSwap
#print axioms MarkerMarkerSubdirectFPFData.compiledMap_symm_eq
#print axioms MarkerMarkerSubdirectFPFData.compiledMap_fixedPointFree
#print axioms MarkerMarkerSubdirectFPFData.combinedMarkerOrbit_injective
#print axioms MarkerMarkerSubdirectFPFData.markerEndpointFPFDatum

end PermGroupBoolean.Q2fpf

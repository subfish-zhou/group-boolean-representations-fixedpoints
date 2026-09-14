import PermGroupBoolean.Q2fpf.IteratedRegularSubdirect
import PermGroupBoolean.Q2fpf.Q2fpfMain

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {n : ℕ}
variable {G : Subgroup (Perm n)}
variable (d : IteratedRegularSubdirectData n G)

#check IteratedRegularSubdirectData
#check IteratedRegularSubdirectData.baseCanonical
#check IteratedRegularSubdirectData.stepCanonical
#check IteratedRegularSubdirectData.baseOfRegular
#check IteratedRegularSubdirectData.stepOfRegular
#check IteratedRegularSubdirectData.base
#check IteratedRegularSubdirectData.step
#check IteratedRegularSubdirectData.arityOf
#check IteratedRegularSubdirectData.groupOf
#check IteratedRegularSubdirectData.markerEndpointFPFDatum
#check IteratedRegularSubdirectData.map
#check IteratedRegularSubdirectData.map_endpointSwap
#check IteratedRegularSubdirectData.map_symm_eq
#check IteratedRegularSubdirectData.map_fixedPointFree
#check IteratedRegularSubdirectData.toFPFRepresentable
#check IteratedRegularSubdirectData.q2fpf
#check q2fpf_iteratedRegularSubdirect

#print axioms IteratedRegularSubdirectData.baseCanonical
#print axioms IteratedRegularSubdirectData.stepCanonical
#print axioms IteratedRegularSubdirectData.baseOfRegular
#print axioms IteratedRegularSubdirectData.stepOfRegular
#print axioms IteratedRegularSubdirectData.base
#print axioms IteratedRegularSubdirectData.step
#print axioms IteratedRegularSubdirectData.markerEndpointFPFDatum
#print axioms IteratedRegularSubdirectData.map_symm_eq
#print axioms IteratedRegularSubdirectData.map_fixedPointFree
#print axioms IteratedRegularSubdirectData.toFPFRepresentable
#print axioms IteratedRegularSubdirectData.q2fpf
#print axioms q2fpf_iteratedRegularSubdirect

end PermGroupBoolean.Q2fpf

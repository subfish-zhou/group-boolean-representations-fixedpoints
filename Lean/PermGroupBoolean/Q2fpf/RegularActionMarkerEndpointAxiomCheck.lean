import PermGroupBoolean.Q2fpf.RegularActionMarkerEndpoint

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable (hG : G ≠ ⊥) (hreg : IsRegularPermutationSubgroup G)

#check arbitraryRegularMap_endpointSwap
#check regularRootSingleton
#check regularRootSingleton_rightAct_injective
#check regularActionMarkerEndpointFPFDatumOfNeBot
#check regularActionMarkerEndpointFPFDatumCanonical
#check regularActionMarkerEndpointFPFDatum

#print axioms arbitraryRegularMap_endpointSwap
#print axioms regularRootSingleton_rightAct_injective
#print axioms regularActionMarkerEndpointFPFDatumOfNeBot
#print axioms regularActionMarkerEndpointFPFDatumCanonical
#print axioms regularActionMarkerEndpointFPFDatum

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.BlockDiagonalRegularMarkerClosure

open Function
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
variable (d : BlockDiagonalRegularMarkerClosureData A B S)

#check BlockDiagonalRegularMarkerClosureData
#check BlockDiagonalRegularMarkerClosureData.Quotient
#check BlockDiagonalRegularMarkerClosureData.mk
#check BlockDiagonalRegularMarkerClosureData.blockDiagonalRegularMarkerClosureData
#check BlockDiagonalRegularMarkerClosureData.producer
#check BlockDiagonalRegularMarkerClosureData.seamData
#check BlockDiagonalRegularMarkerClosureData.target_eq
#check BlockDiagonalRegularMarkerClosureData.map
#check BlockDiagonalRegularMarkerClosureData.map_endpointSwap
#check BlockDiagonalRegularMarkerClosureData.map_symm_eq
#check BlockDiagonalRegularMarkerClosureData.map_fixedPointFree
#check BlockDiagonalRegularMarkerClosureData.endpointSwapFPFDatum
#check BlockDiagonalRegularMarkerClosureData.markerOrbit_injective
#check BlockDiagonalRegularMarkerClosureData.markerEndpointFPFDatum

#synth Group d.Quotient
#synth Fintype d.Quotient
#synth DecidableEq d.Quotient

#print axioms BlockDiagonalRegularMarkerClosureData.mk
#print axioms BlockDiagonalRegularMarkerClosureData.target_eq
#print axioms BlockDiagonalRegularMarkerClosureData.map_symm_eq
#print axioms BlockDiagonalRegularMarkerClosureData.map_fixedPointFree
#print axioms BlockDiagonalRegularMarkerClosureData.markerEndpointFPFDatum

end PermGroupBoolean.Q2fpf

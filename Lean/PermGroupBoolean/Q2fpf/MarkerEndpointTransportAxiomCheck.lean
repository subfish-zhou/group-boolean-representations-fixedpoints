import PermGroupBoolean.Q2fpf.MarkerEndpointTransport

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.ProductDirectFPF

variable {a b : ℕ}
variable {G H : Subgroup (Equiv.Perm (Fin a))}
variable {d : MarkerEndpointFPFDatum G}
variable {e : Equiv.Perm (Fin a)}
variable {e' : Fin a ≃ Fin b}
variable {f : BoolSeq a → BoolSeq a}

#check MarkerEndpointFPFDatum.transportEq
#check MarkerEndpointFPFDatum.transportEq'
#check MarkerEndpointFPFDatum.relabel
#check MarkerEndpointFPFDatum.transport
#check EndpointSwap.transportFunction
#check FixedPointFree.transportFunction
#check BooleanQ2.StructuralLift.Sym_transportFunction_eq

#print axioms MarkerEndpointFPFDatum.transportEq
#print axioms MarkerEndpointFPFDatum.transportEq'
#print axioms MarkerEndpointFPFDatum.relabel
#print axioms MarkerEndpointFPFDatum.transport
#print axioms EndpointSwap.transportFunction
#print axioms FixedPointFree.transportFunction
#print axioms BooleanQ2.StructuralLift.Sym_transportFunction_eq

end PermGroupBoolean.Q2fpf

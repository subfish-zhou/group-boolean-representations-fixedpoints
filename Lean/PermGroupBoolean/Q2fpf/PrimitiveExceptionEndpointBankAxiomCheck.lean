import PermGroupBoolean.Q2fpf.PrimitiveExceptionEndpointBank

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

#check relabelSubgroup
#check IsGMap.relabel
#check Representable.relabel
#check FixedPointFree.relabel
#check FPFRepresentable.relabel
#check representable_relabel_iff
#check fpfRepresentable_relabel_iff
#check mem_EndCl_relabel_iff
#check EndCl_relabelSubgroup
#check notRepresentable_relabel
#check SameCarrierConjugacy
#check SameCarrierConjugacy.representable_canonical
#check SameCarrierConjugacy.fpf_actual
#check SameCarrierConjugacy.notRepresentable_actual

#check DVSRow
#check DVSRow.degree
#check DVSRow.canonical
#check DVSRow.polarity
#check DVSRow.Terminal
#check DVSRow.endpointBank
#check PrimitiveOn
#check fpfRepresentable_of_primitive_dvsRow

#print axioms IsGMap.relabel
#print axioms Representable.relabel
#print axioms FixedPointFree.relabel
#print axioms FPFRepresentable.relabel
#print axioms representable_relabel_iff
#print axioms fpfRepresentable_relabel_iff
#print axioms mem_EndCl_relabel_iff
#print axioms EndCl_relabelSubgroup
#print axioms notRepresentable_relabel
#print axioms SameCarrierConjugacy.representable_canonical
#print axioms SameCarrierConjugacy.fpf_actual
#print axioms SameCarrierConjugacy.notRepresentable_actual
#print axioms DVSRow.endpointBank
#print axioms fpfRepresentable_of_primitive_dvsRow

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.K4UnaryPinEscape

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

#check EdgeMonochromatic
#check code_for_edge
#check code_for_edge_unique_iff
#check code_for_edge_monochrome
#check code_for_edge_unique
#check relabel_code
#check relabel_preserves_edge_eq
#check exists_code_unique_avoiding_root_pin

#check PairEqOnEdge
#check UnaryPin
#check pairEqOnEdge_iff_assignmentCode_eq
#check unaryPin_iff_assignmentCode_eq
#check assignment_of_code
#check SixEventInterface
#check six_event_noncover

#check ExternalAssignment
#check ExternalPairEq
#check ExternalUnaryPin
#check external_event
#check ExternalSixEventInterface
#check six_event_noncover_external

#print axioms code_for_edge_unique_iff
#print axioms relabel_preserves_edge_eq
#print axioms exists_code_unique_avoiding_root_pin
#print axioms pairEqOnEdge_iff_assignmentCode_eq
#print axioms unaryPin_iff_assignmentCode_eq
#print axioms six_event_noncover
#print axioms six_event_noncover_external

end PermGroupBoolean.Q2fpf

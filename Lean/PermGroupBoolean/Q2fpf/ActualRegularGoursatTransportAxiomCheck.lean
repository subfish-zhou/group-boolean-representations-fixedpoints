import PermGroupBoolean.Q2fpf.ActualRegularGoursatTransport

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {m n : ℕ}
variable {A : Subgroup (Equiv.Perm (Fin m))}
variable {B : Subgroup (Equiv.Perm (Fin n))}
variable {Q : Type*} [Fintype Q] [DecidableEq Q] [Group Q]
variable {G : Subgroup (Equiv.Perm (Fin (m + n)))}
variable {d : RegularGoursatFibreProductData A B Q}

#check ActualRegularGoursatTransportData
#check ActualRegularGoursatTransportData.relabel
#check ActualRegularGoursatTransportData.actual_to_target
#check ActualRegularGoursatTransportData.target_to_actual
#check ActualRegularGoursatTransportData.relabelSubgroup_eq_target
#check ActualRegularGoursatTransportData.sameCarrierConjugacy
#check ActualRegularGoursatTransportData.toFPFRepresentable
#check ActualRegularGoursatTransportData.q2fpf

#print axioms ActualRegularGoursatTransportData.relabelSubgroup_eq_target
#print axioms ActualRegularGoursatTransportData.sameCarrierConjugacy
#print axioms ActualRegularGoursatTransportData.toFPFRepresentable
#print axioms ActualRegularGoursatTransportData.q2fpf

end PermGroupBoolean.Q2fpf

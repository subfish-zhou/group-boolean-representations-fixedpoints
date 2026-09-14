import PermGroupBoolean.Q2fpf.ActualTwoBlockProductTransport

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {m n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin (m + n)))}
variable {A : Subgroup (Equiv.Perm (Fin m))}
variable {B : Subgroup (Equiv.Perm (Fin n))}

#check TwoBlockProductActionData
#check TwoBlockProductActionData.relabelSubgroup_eq_blockDiag
#check TwoBlockProductActionData.sameCarrierConjugacy
#check TwoBlockProductActionData.blockDiag_fpfRepresentable
#check TwoBlockProductActionData.toFPFRepresentable
#check TwoBlockProductActionData.q2fpf

#print axioms TwoBlockProductActionData.relabelSubgroup_eq_blockDiag
#print axioms TwoBlockProductActionData.blockDiag_fpfRepresentable
#print axioms TwoBlockProductActionData.toFPFRepresentable
#print axioms TwoBlockProductActionData.q2fpf

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.RegularDihedralConjugacy

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {m : ℕ} [NeZero m]
variable {G : Subgroup (Equiv.Perm (Fin (2 * m)))}
variable {hm : 3 ≤ m}

#check RegularDihedralActionData
#check RegularDihedralActionData.orbitPoint
#check RegularDihedralActionData.orbitEquiv
#check RegularDihedralActionData.toCayleyData
#check RegularDihedralActionData.relabel
#check RegularDihedralActionData.relabel_permCongr_r
#check RegularDihedralActionData.relabel_permCongr_s
#check RegularDihedralActionData.relabelSubgroup_eq_canonical
#check RegularDihedralActionData.sameCarrierConjugacy
#check RegularDihedralActionData.toFPFRepresentable
#check RegularDihedralPredicate
#check RegularDihedralActionData.toPredicate
#check regularDihedral_sameCarrierConjugacy
#check regularDihedralPredicate_fpfRepresentable
#check regularDihedralPredicate_q2fpf

#print axioms RegularDihedralActionData.toFPFRepresentable
#print axioms regularDihedralPredicate_fpfRepresentable
#print axioms regularDihedralPredicate_q2fpf

end PermGroupBoolean.Q2fpf

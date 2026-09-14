import PermGroupBoolean.Q2fpf.RegularDihedralDirectFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}

#check DihedralWordStep
#check dihedralStepTarget
#check dihedralWordTarget
#check dihedralPairRow
#check RegularDihedralCayleyData
#check RegularDihedralCayleyData.neighbor
#check RegularDihedralCayleyData.neighbor_lambda
#check RegularDihedralCayleyData.isBidirectionalArc_iff
#check RegularDihedralCayleyData.graphStab_top_eq
#check RegularDihedralCayleyData.directedLiteralData
#check RegularDihedralCayleyData.directedLiteralMap
#check RegularDihedralCayleyData.directedLiteralMap_apply_singleton
#check RegularDihedralCayleyData.directedLiteralMap_of_not_singleton
#check RegularDihedralCayleyData.directedLiteralMap_symmetry_exact
#check RegularDihedralCayleyData.directedLiteralMap_fixedPointFree
#check RegularDihedralCayleyData.toFPFRepresentable

#print axioms RegularDihedralCayleyData.directedLiteralMap_symmetry_exact
#print axioms RegularDihedralCayleyData.toFPFRepresentable

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.RegularGoursatFibreProductFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {m n : ℕ}
variable {A : Subgroup (Perm m)}
variable {B : Subgroup (Perm n)}
variable {Q : Type*} [Fintype Q] [DecidableEq Q] [Group Q]
variable (d : RegularGoursatFibreProductData A B Q)

#check RegularGoursatFibreProductData
#check RegularGoursatFibreProductData.rootMoverA
#check RegularGoursatFibreProductData.rootMoverB
#check RegularGoursatFibreProductData.left_pretransitive
#check RegularGoursatFibreProductData.right_pretransitive
#check RegularGoursatFibreProductData.left_isGMap
#check RegularGoursatFibreProductData.right_isGMap
#check RegularGoursatFibreProductData.target
#check RegularGoursatFibreProductData.mem_target_iff_phase_eq
#check RegularGoursatFibreProductData.sourceRow_rightAct
#check RegularGoursatFibreProductData.outputRow_rightAct
#check RegularGoursatFibreProductData.compiledMap
#check RegularGoursatFibreProductData.compiledMap_symm_eq
#check RegularGoursatFibreProductData.compiledMap_fixedPointFree
#check RegularGoursatFibreProductData.target_fpfRepresentable
#check RegularGoursatFibreProductData.q2fpf

variable [Nontrivial Q]

#check RegularGoursatFibreProductData.symm_le_ambient_nontrivial

#print axioms RegularGoursatFibreProductData.mem_target_iff_phase_eq
#print axioms RegularGoursatFibreProductData.sourceRow_rightAct
#print axioms RegularGoursatFibreProductData.outputRow_rightAct
#print axioms RegularGoursatFibreProductData.symm_le_ambient_nontrivial
#print axioms RegularGoursatFibreProductData.compiledMap_symm_eq
#print axioms RegularGoursatFibreProductData.target_fpfRepresentable
#print axioms RegularGoursatFibreProductData.q2fpf

end PermGroupBoolean.Q2fpf

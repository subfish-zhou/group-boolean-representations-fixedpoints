import PermGroupBoolean.Q2fpf.CyclicFibreProductFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {m n d : ℕ}
variable (hm2 : 2 ≤ m) (hn2 : 2 ≤ n) (hd2 : 2 ≤ d)
variable (hdm : d ∣ m) (hdn : d ∣ n)
variable [NeZero d]

#check Phase
#check leftFactor
#check rightFactor
#check leftPhase
#check rightPhase
#check sourceRow
#check outputRow
#check target
#check mem_target_iff_phase_eq
#check symm_le_ambient
#check canonicalTwoOrbitCyclicFibreProductData
#check canonicalTwoOrbitCyclicFibreProductMap
#check canonicalTwoOrbitCyclicFibreProduct_symm_exact
#check canonicalTwoOrbitCyclicFibreProduct_fixedPointFree
#check canonicalTwoOrbitCyclicFibreProduct_fpfRepresentable

#print axioms canonicalTwoOrbitCyclicFibreProduct_symm_exact
#print axioms symm_le_ambient
#print axioms canonicalTwoOrbitCyclicFibreProduct_fixedPointFree
#print axioms canonicalTwoOrbitCyclicFibreProduct_fpfRepresentable

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.UniversalHookedOutsideStabSeal

open PermGroupBoolean.Q2fpf

namespace PermGroupBoolean.Q2fpf

open HookedOutsideStabSealData

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}

#check groundOrbitHookedOutsideStabSealData
#check groundOrbitHookedOutsideStabSealData_m_ne_zero
#check universalHookedOutsideStabSealEndpoint

#print axioms groundOrbitHookedOutsideStabSealData
#print axioms groundOrbitHookedOutsideStabSealData_m_ne_zero
#print axioms universalHookedOutsideStabSealEndpoint

end PermGroupBoolean.Q2fpf

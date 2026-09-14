import PermGroupBoolean.Q2fpf.ArbitraryRegularActionFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}

#check IsRegularPermutationSubgroup
#check IsRegularPermutationSubgroup.root
#check IsRegularPermutationSubgroup.root_regular
#check IsRegularPermutationSubgroup.orbitPoint
#check IsRegularPermutationSubgroup.orbitPoint_bijective
#check IsRegularPermutationSubgroup.coord
#check IsRegularPermutationSubgroup.coord_bijective
#check IsRegularPermutationSubgroup.card_eq
#check IsRegularPermutationSubgroup.leftRegularPerm_eq
#check IsRegularPermutationSubgroup.actualRegularSubgroup_eq

#check arbitraryRegularMap
#check arbitraryRegularMap_symmetry_exact
#check arbitraryRegularMap_fixedPointFree
#check arbitraryRegularSubgroup_fpfRepresentable
#check arbitraryRegularSubgroup_q2fpf

#print axioms IsRegularPermutationSubgroup.actualRegularSubgroup_eq
#print axioms arbitraryRegularMap_symmetry_exact
#print axioms arbitraryRegularMap_fixedPointFree
#print axioms arbitraryRegularSubgroup_fpfRepresentable
#print axioms arbitraryRegularSubgroup_q2fpf

end PermGroupBoolean.Q2fpf

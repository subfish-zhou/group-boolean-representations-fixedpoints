import PermGroupBoolean.Q2fpf.RegularCycleDirectFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

#check regularCycleSingletonIndex
#check regularCycleDirectMap
#check regularCycleDirectMap_apply_singleton
#check regularCycleDirectMap_equivariant
#check regularCycle_zpowers_le_Sym
#check regularCycle_commute_of_mem_Sym
#check regularCycle_commute_iff_mem_zpowers
#check regularCycle_centralizer_eq_zpowers
#check regularCycleDirectMap_fixedPointFree
#check regularCycleDirectMap_symmetry_exact
#check regularCycle_fpfRepresentable

example (c : Equiv.Perm (Fin 2)) (hfull : c.support = Finset.univ) :
    FixedPointFree (regularCycleDirectMap c) := by
  exact regularCycleDirectMap_fixedPointFree c (by decide) hfull

#print axioms regularCycleDirectMap
#print axioms regularCycleDirectMap_fixedPointFree
#print axioms regularCycleDirectMap_symmetry_exact
#print axioms regularCycle_fpfRepresentable

end PermGroupBoolean.Q2fpf

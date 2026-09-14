import PermGroupBoolean.Q2fpf.ComplementPairCollisionCycle

open PermGroupBoolean.Q2fpf

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n}

#check SameComplementPair
#check complementPairClass
#check collisionCore
#check collisionCycleMap
#check pairCoherenceLocus
#check pairCoherenceLocus_mem_iff_rightAct_mem_of_mem_Sym

variable (d : ComplementPairCollisionCycleData (n := n) G f)
variable (hSymf : Sym f = G)

#check d.collisionCycleMap_isGMap
#check d.collisionCycleMap_fixedPointFree
#check d.pairCoherenceLocus_collisionCycleMap_eq_collisionCore
#check d.next_core_surjective_mod_pair
#check d.exists_core_predecessor_mod_pair
#check d.successor_pairClass_recovery_of_mem_pairCoherenceLocus
#check d.collisionCycleRollback
#check d.collisionCycleRollback_eq_original
#check d.mem_Sym_original_of_mem_Sym_collisionCycleMap
#check d.Sym_collisionCycleMap_le_original
#check d.Sym_collisionCycleMap_eq hSymf
#check d.toFPFRepresentable hSymf

#print axioms ComplementPairCollisionCycleData.collisionCycleMap_isGMap
#print axioms ComplementPairCollisionCycleData.collisionCycleMap_fixedPointFree
#print axioms ComplementPairCollisionCycleData.pairCoherenceLocus_collisionCycleMap_eq_collisionCore
#print axioms ComplementPairCollisionCycleData.exists_core_predecessor_mod_pair
#print axioms ComplementPairCollisionCycleData.successor_pairClass_recovery_of_mem_pairCoherenceLocus
#print axioms ComplementPairCollisionCycleData.collisionCycleRollback_eq_original
#print axioms ComplementPairCollisionCycleData.mem_Sym_original_of_mem_Sym_collisionCycleMap
#print axioms ComplementPairCollisionCycleData.Sym_collisionCycleMap_eq
#print axioms ComplementPairCollisionCycleData.toFPFRepresentable

end PermGroupBoolean.Q2fpf

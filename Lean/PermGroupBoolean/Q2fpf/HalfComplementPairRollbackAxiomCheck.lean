import PermGroupBoolean.Q2fpf.HalfComplementPairRollback

open PermGroupBoolean.Q2fpf

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n}
variable {u : BoolSeq n → BoolSeq n}
variable {σ : Equiv.Perm (Fin n)}
variable {x : BoolSeq n}

#check halfCollisionCore
#check halfCollisionPairLocus
#check halfComplementPairMap
#check HalfPairCoherencePattern
#check HalfPairCoherencePattern.ownerVisible
#check HalfPairCoherencePattern.rollback
#check HalfPairCoherencePattern.rollback_rightAct_of_mem_Sym

variable (P : HalfPairCoherencePattern n)
variable (d : HalfComplementPairRollbackData (n := n) G f)
variable (hSymf : Sym f = G)
variable [NeZero n]

#check HalfComplementPairRollbackData
#check HalfComplementPairRollbackData.compiledMap
#check HalfComplementPairRollbackData.collisionCore_eq_halfCollisionCore
#check HalfComplementPairRollbackData.compiledMap_safe_partner_literal
#check HalfComplementPairRollbackData.compiledMap_owner_eq_partner_iff_fixed
#check HalfComplementPairRollbackData.compiledMap_fixedPointFree
#check HalfComplementPairRollbackData.compiledMap_isGMap
#check HalfComplementPairRollbackData.rollback_compiledMap_eq_original
#check HalfComplementPairRollbackData.rollback_rightAct_of_mem_Sym
#check HalfComplementPairRollbackData.mem_Sym_original_of_mem_Sym_compiledMap
#check HalfComplementPairRollbackData.Sym_compiledMap_le_original
#check HalfComplementPairRollbackData.Sym_compiledMap_eq d hSymf
#check HalfComplementPairRollbackData.toFPFRepresentable d hSymf

#print axioms halfComplementPairMap
#print axioms HalfPairCoherencePattern.ownerVisible
#print axioms HalfPairCoherencePattern.rollback
#print axioms HalfPairCoherencePattern.rollback_rightAct_of_mem_Sym
#print axioms HalfComplementPairRollbackData.compiledMap
#print axioms HalfComplementPairRollbackData.collisionCore_eq_halfCollisionCore
#print axioms HalfComplementPairRollbackData.compiledMap_safe_partner_literal
#print axioms HalfComplementPairRollbackData.compiledMap_owner_eq_partner_iff_fixed
#print axioms HalfComplementPairRollbackData.compiledMap_fixedPointFree
#print axioms HalfComplementPairRollbackData.compiledMap_isGMap
#print axioms HalfComplementPairRollbackData.rollback_compiledMap_eq_original
#print axioms HalfComplementPairRollbackData.rollback_rightAct_of_mem_Sym
#print axioms HalfComplementPairRollbackData.mem_Sym_original_of_mem_Sym_compiledMap
#print axioms HalfComplementPairRollbackData.Sym_compiledMap_le_original
#print axioms HalfComplementPairRollbackData.Sym_compiledMap_eq
#print axioms HalfComplementPairRollbackData.toFPFRepresentable

end PermGroupBoolean.Q2fpf

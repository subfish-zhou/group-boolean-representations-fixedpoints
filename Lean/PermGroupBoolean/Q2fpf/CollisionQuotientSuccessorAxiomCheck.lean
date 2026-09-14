import PermGroupBoolean.Q2fpf.CollisionQuotientSuccessor

open PermGroupBoolean.Q2fpf

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {Γ : Type*} [Group Γ]
variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n}

variable (d : OrbitCopyDecomposition Γ)

#check d.exists_equivariant_fixedPointFree_successor
#check d.exists_equivariant_bijective_fixedPointFree_successor
#check d.pointAct_transitive
#check d.point_transitive
#check d.next_equivariant
#check d.next_ne_self
#check d.next_bijective

#print axioms OrbitCopyDecomposition.exists_equivariant_fixedPointFree_successor
#print axioms OrbitCopyDecomposition.exists_equivariant_bijective_fixedPointFree_successor
#print axioms OrbitCopyDecomposition.point_transitive
#print axioms OrbitCopyDecomposition.next_equivariant
#print axioms OrbitCopyDecomposition.next_ne_self
#print axioms OrbitCopyDecomposition.next_bijective

variable (q : ComplementPairQuotientSuccessorData (n := n) G f)

#check q.producedCycleSupply
#check q.next_complement
#check q.next_not_samePair
#check q.next_core_surjective_mod_pair
#check q.next_isGMap
#check assembleComplementPairCollisionCycleData

#print axioms ComplementPairQuotientSuccessorData.producedCycleSupply
#print axioms ComplementPairQuotientSuccessorData.next_complement
#print axioms ComplementPairQuotientSuccessorData.next_not_samePair
#print axioms ComplementPairQuotientSuccessorData.next_core_surjective_mod_pair
#print axioms ComplementPairQuotientSuccessorData.next_isGMap
#print axioms assembleComplementPairCollisionCycleData

end PermGroupBoolean.Q2fpf

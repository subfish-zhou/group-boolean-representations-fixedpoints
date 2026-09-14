import PermGroupBoolean.Q2fpf.SetTransitiveFourTargetEndCl

open PermGroupBoolean
open PermGroupBoolean.Q2fpf

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}
variable (G : Subgroup (Equiv.Perm (Fin n)))
variable (f : BoolSeq n → BoolSeq n)
variable (A : BoolSeq n)
variable (σ : Equiv.Perm (Fin n))

#check RankTransport
#check FourTargetFixedLocus
#check apply_eq_zero_or_one_or_self_or_complement
#check isGMap_rightAct_allPerm
#check mem_EndCl_of_rankTransport_fourTargetFixedLocus
#check EndCl_eq_top_of_rankTransport_fourTargetFixedLocus
#check not_representable_of_lt_top_of_rankTransport_fourTargetFixedLocus

#print axioms apply_eq_zero_or_one_or_self_or_complement
#print axioms isGMap_rightAct_allPerm
#print axioms mem_EndCl_of_rankTransport_fourTargetFixedLocus
#print axioms EndCl_eq_top_of_rankTransport_fourTargetFixedLocus
#print axioms not_representable_of_lt_top_of_rankTransport_fourTargetFixedLocus

end PermGroupBoolean.Q2fpf

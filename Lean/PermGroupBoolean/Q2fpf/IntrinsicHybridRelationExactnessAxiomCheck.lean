import PermGroupBoolean.Q2fpf.IntrinsicHybridRelationExactness

open PermGroupBoolean
open PermGroupBoolean.Q2fpf

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {f : BoolSeq n → BoolSeq n}
variable {σ : Equiv.Perm (Fin n)}

#check zeroLocus
#check oneLocus
#check fixedLocus
#check complementLocus
#check nontrivialDiscrepancyGraph
#check Sym_le_relationStabilizer_zeroLocus
#check Sym_le_relationStabilizer_oneLocus
#check Sym_le_relationStabilizer_fixedLocus
#check Sym_le_relationStabilizer_complementLocus
#check Sym_le_graphStabIn_nontrivialDiscrepancyGraph
#check mem_Sym_of_mem_intrinsicHybridStabilizers
#check intrinsicHybridStabilizer
#check intrinsicHybridStabilizer_eq_Sym

#print axioms Sym_le_relationStabilizer_zeroLocus
#print axioms Sym_le_relationStabilizer_oneLocus
#print axioms Sym_le_relationStabilizer_fixedLocus
#print axioms Sym_le_relationStabilizer_complementLocus
#print axioms Sym_le_graphStabIn_nontrivialDiscrepancyGraph
#print axioms mem_Sym_of_mem_intrinsicHybridStabilizers
#print axioms intrinsicHybridStabilizer_eq_Sym

end PermGroupBoolean.Q2fpf

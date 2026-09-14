import PermGroupBoolean.Q2fpf.TrivialGroupDirectFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

#check initialPrefixRow
#check initialPrefixRelation
#check initialPrefixRow_lambda_card
#check initialPrefixRow_rightAct_eq_of_mem_relationStabilizer
#check relationStabilizer_initialPrefixRelation_eq_bot
#check trivialGroup_fpfRepresentable

#print axioms relationStabilizer_initialPrefixRelation_eq_bot
#print axioms trivialGroup_fpfRepresentable

end PermGroupBoolean.Q2fpf

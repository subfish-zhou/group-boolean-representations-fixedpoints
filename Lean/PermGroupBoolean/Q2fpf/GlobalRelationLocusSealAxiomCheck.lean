import PermGroupBoolean.Q2fpf.GlobalRelationLocusSeal

open PermGroupBoolean
open PermGroupBoolean.Q2fpf

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable (Z : Set (BoolSeq n))
variable (G : Subgroup (Equiv.Perm (Fin n)))

#check globalRelationLocusSeal
#check globalRelationLocusSeal_fixedPointFree
#check relationStabilizer_le_Sym_globalRelationLocusSeal
#check globalRelationLocusSeal_isGMap
#check Sym_globalRelationLocusSeal_le_relationStabilizer
#check Sym_globalRelationLocusSeal_eq_relationStabilizer
#check FPFRepresentable_of_relationStabilizer_eq_globalRelationLocusSeal

#print axioms globalRelationLocusSeal_fixedPointFree
#print axioms globalRelationLocusSeal_isGMap
#print axioms Sym_globalRelationLocusSeal_eq_relationStabilizer
#print axioms FPFRepresentable_of_relationStabilizer_eq_globalRelationLocusSeal

end PermGroupBoolean.Q2fpf

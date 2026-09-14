import PermGroupBoolean.Q2fpf.ExtensionCellEndCl

open PermGroupBoolean
open PermGroupBoolean.Q2fpf

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}
variable (G H : Subgroup (Equiv.Perm (Fin n)))
variable (A B : BoolSeq n)
variable (f : BoolSeq n → BoolSeq n)
variable (σ : Equiv.Perm (Fin n))

#check SameStabilizerPointCells
#check stabilizerFixed_iff_of_sameStabilizerPointCells
#check same_boolSeq_orbits_of_sameStabilizerPointCells
#check isGMap_mono_of_sameStabilizerPointCells
#check le_EndCl_of_sameStabilizerPointCells
#check mem_EndCl_of_extension_sameStabilizerPointCells

#print axioms stabilizerFixed_iff_of_sameStabilizerPointCells
#print axioms same_boolSeq_orbits_of_sameStabilizerPointCells
#print axioms isGMap_mono_of_sameStabilizerPointCells
#print axioms le_EndCl_of_sameStabilizerPointCells
#print axioms mem_EndCl_of_extension_sameStabilizerPointCells

end PermGroupBoolean.Q2fpf

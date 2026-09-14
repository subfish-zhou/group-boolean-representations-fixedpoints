import PermGroupBoolean.Q2fpf.StrictPointedRelationCompiler

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable (Z : BoolSeq n → BoolSeq n)
variable (G : Subgroup (Equiv.Perm (Fin n)))

#check IsStrictPointedRowMap
#check strictPointedRelationCompiler
#check strictPointedRelationCompiler_fixedPointFree
#check Sym_strictPointedRelationCompiler_eq
#check strictPointedRelationCompiler_symm_eq
#check strictPointedRelationCompiler_fpfRepresentable_of_symm_eq

#print axioms strictPointedRelationCompiler_fixedPointFree
#print axioms Sym_strictPointedRelationCompiler_eq
#print axioms strictPointedRelationCompiler_fpfRepresentable_of_symm_eq

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.PointedWRelation

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable (G : Subgroup (Equiv.Perm (Fin n)))
variable (R : StrictPointedRelation n)
variable (σ : Equiv.Perm (Fin n))
variable (hσ : σ ∈ pointedWClosure G)
variable (α : ActiveFPFLabel G)
variable (hK : KActExact G)

#synth Finite (StrictPointedEdge n)
#synth Fintype (StrictPointedEdge n)
#synth Finite (StrictPointedEdgeOrbitQuotient (n := n) G)
#synth Fintype (StrictPointedEdgeOrbitQuotient (n := n) G)

#check StrictPointedEdge
#check strictPointedEdgeOrbitCount
#check rowOfStrictPointedRelation
#check isStrictPointedRowMap_rowOfStrictPointedRelation
#check rowOfStrictPointedRelation_isGMap
#check strictPointedRelationStabilizer_eq_Sym_rowOfStrictPointedRelation
#check Sym_rowOfStrictPointedRelation_eq_of_stabilizer_eq
#check fpfRepresentable_of_exactStrictPointedRelation
#check preservesStrictPointedOrbits
#check strictPointedOrbitClosure
#check pointedWClosure
#check le_pointedWClosure
#check mem_outsideStab_of_mem_pointedWClosure hσ
#check preservesLabel_of_mem_pointedWClosure hσ α
#check pointedWClosure_eq_of_kActExact (G := G) hK

#print axioms isStrictPointedRowMap_rowOfStrictPointedRelation
#print axioms rowOfStrictPointedRelation_isGMap
#print axioms strictPointedRelationStabilizer_eq_Sym_rowOfStrictPointedRelation
#print axioms fpfRepresentable_of_exactStrictPointedRelation
#print axioms mem_outsideStab_of_mem_pointedWClosure
#print axioms preservesLabel_of_mem_pointedWClosure
#print axioms pointedWClosure_eq_of_kActExact

end PermGroupBoolean.Q2fpf

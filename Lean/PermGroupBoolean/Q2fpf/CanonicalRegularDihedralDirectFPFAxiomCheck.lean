import PermGroupBoolean.Q2fpf.CanonicalRegularDihedralDirectFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {m : ℕ}
variable {hm : 3 ≤ m}

#check CanonicalRegularDihedralCoord
#check canonicalRegularDihedralCoordEquiv
#check canonicalRegularDihedralGroup
#check canonicalRegularDihedralR
#check canonicalRegularDihedralS
#check canonicalRegularDihedralData
#check canonicalRegularDihedralMap
#check canonicalRegularDihedralMap_symmetry_exact
#check canonicalRegularDihedralMap_fixedPointFree
#check canonicalRegularDihedral_FPFRepresentable

#print axioms canonicalRegularDihedralMap_symmetry_exact
#print axioms canonicalRegularDihedralMap_fixedPointFree
#print axioms canonicalRegularDihedral_FPFRepresentable

end PermGroupBoolean.Q2fpf

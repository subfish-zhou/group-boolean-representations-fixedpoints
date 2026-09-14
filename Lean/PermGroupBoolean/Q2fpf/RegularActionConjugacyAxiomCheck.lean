import PermGroupBoolean.Q2fpf.RegularActionConjugacy

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {G H : Subgroup (Equiv.Perm (Fin n))}

#check RegularActionConjugacyData
#check RegularActionConjugacyData.orbitPointG
#check RegularActionConjugacyData.orbitPointH
#check RegularActionConjugacyData.orbitEquivG
#check RegularActionConjugacyData.orbitEquivH
#check RegularActionConjugacyData.relabel
#check RegularActionConjugacyData.relabel_permCongr_iso
#check RegularActionConjugacyData.relabelSubgroup_eq
#check RegularActionConjugacyData.sameCarrierConjugacy
#check RegularActionConjugacyData.toFPFRepresentable
#check RegularActionConjugacyData.q2fpf

#print axioms RegularActionConjugacyData.relabelSubgroup_eq
#print axioms RegularActionConjugacyData.toFPFRepresentable
#print axioms RegularActionConjugacyData.q2fpf

end PermGroupBoolean.Q2fpf

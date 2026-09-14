import PermGroupBoolean.Q2fpf.GroupSubdirectPhaseSeam

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {A : Type*} [Fintype A] [DecidableEq A] [Group A]
variable {m n : ℕ}
variable {G : Subgroup (Perm (m + n))}
variable (d : GroupSubdirectPhaseSeamData A m n G)

#check GroupSubdirectPhaseSeamData
#check GroupSubdirectPhaseSeamData.leftPhase
#check GroupSubdirectPhaseSeamData.rightPhase
#check GroupSubdirectPhaseSeamData.sourceRow
#check GroupSubdirectPhaseSeamData.outputRow
#check GroupSubdirectPhaseSeamData.seamSource
#check GroupSubdirectPhaseSeamData.seamOutput
#check GroupSubdirectPhaseSeamData.directedSeam
#check GroupSubdirectPhaseSeamData.preserves_directedSeam_iff_phase_eq
#check GroupSubdirectPhaseSeamData.coupling_decoder
#check GroupSubdirectPhaseSeamData.toSubdirectSeamCodecData
#check GroupSubdirectPhaseSeamData.compiledMap
#check GroupSubdirectPhaseSeamData.compiledMap_fixedPointFree
#check GroupSubdirectPhaseSeamData.compiledMap_isGMap
#check GroupSubdirectPhaseSeamData.compiledMap_symm_eq
#check GroupSubdirectPhaseSeamData.compiledMap_fpfRepresentable

#print axioms GroupSubdirectPhaseSeamData.coupling_decoder
#print axioms GroupSubdirectPhaseSeamData.compiledMap_symm_eq
#print axioms GroupSubdirectPhaseSeamData.compiledMap_fpfRepresentable

end PermGroupBoolean.Q2fpf

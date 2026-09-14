import PermGroupBoolean.Q2fpf.AbelianSubdirectPhaseSeam

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {A : Type*} [Fintype A] [DecidableEq A] [CommGroup A]
variable {m n : ℕ}
variable {G : Subgroup (Perm (m + n))}
variable (d : AbelianSubdirectPhaseSeamData A m n G)

#check C2Phase
#check C3Phase
#check phaseSeamSource
#check phaseSeamOutput
#check phaseDirectedSeam
#check AbelianSubdirectPhaseSeamData
#check AbelianSubdirectPhaseSeamData.leftPhase
#check AbelianSubdirectPhaseSeamData.rightPhase
#check AbelianSubdirectPhaseSeamData.sourceRow
#check AbelianSubdirectPhaseSeamData.outputRow
#check AbelianSubdirectPhaseSeamData.seamSource
#check AbelianSubdirectPhaseSeamData.seamOutput
#check AbelianSubdirectPhaseSeamData.directedSeam
#check AbelianSubdirectPhaseSeamData.preserves_directedSeam_iff_phase_eq
#check AbelianSubdirectPhaseSeamData.coupling_decoder
#check AbelianSubdirectPhaseSeamData.toSubdirectSeamCodecData
#check AbelianSubdirectPhaseSeamData.compiledMap
#check AbelianSubdirectPhaseSeamData.compiledMap_fixedPointFree
#check AbelianSubdirectPhaseSeamData.compiledMap_isGMap
#check AbelianSubdirectPhaseSeamData.compiledMap_symm_eq
#check AbelianSubdirectPhaseSeamData.compiledMap_fpfRepresentable

#print axioms AbelianSubdirectPhaseSeamData.coupling_decoder
#print axioms AbelianSubdirectPhaseSeamData.compiledMap_symm_eq
#print axioms AbelianSubdirectPhaseSeamData.compiledMap_fpfRepresentable

end PermGroupBoolean.Q2fpf

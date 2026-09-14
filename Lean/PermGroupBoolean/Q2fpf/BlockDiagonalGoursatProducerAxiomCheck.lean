import PermGroupBoolean.Q2fpf.BlockDiagonalGoursatProducer

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct

variable {m n : ℕ}
variable {A : Subgroup (Perm m)}
variable {B : Subgroup (Perm n)}
variable {S : Subgroup (Perm (m + n))}
variable (d : BlockDiagonalGoursatProducer A B S)

#check blockDiagonalCoordinateHom
#check blockDiagonalCoordinateSubgroup
#check mem_blockDiagonalCoordinateSubgroup_iff
#check map_blockDiagonalCoordinateSubgroup_eq
#check BlockDiagonalGoursatData
#check BlockDiagonalGoursatProducer
#check blockDiagonalGoursatProducer
#check BlockDiagonalGoursatProducer.leftKernel
#check BlockDiagonalGoursatProducer.rightKernel
#check BlockDiagonalGoursatProducer.leftPhase
#check BlockDiagonalGoursatProducer.rightPhase
#check BlockDiagonalGoursatProducer.leftProjection_surjective
#check BlockDiagonalGoursatProducer.rightProjection_surjective
#check BlockDiagonalGoursatProducer.leftPhase_surjective
#check BlockDiagonalGoursatProducer.rightPhase_surjective
#check BlockDiagonalGoursatProducer.coordinate_mem_iff_phase_eq
#check BlockDiagonalGoursatProducer.blockDiagPerm_mem_iff_phase_eq

#synth Group d.Quotient
#synth Fintype d.Quotient
#synth DecidableEq d.Quotient

#print axioms blockDiagonalGoursatProducer
#print axioms BlockDiagonalGoursatData.mem_iff_phase_eq
#print axioms BlockDiagonalGoursatProducer.blockDiagPerm_mem_iff_phase_eq

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2nono.Mathieu_M24_ReverseSetup
import PermGroupBoolean.Q2nono.Mathieu_M24_ReverseCardBound

/-!
# Conditional close for the `M_24` Witt-block stabilizer reverse inclusion

This file deliberately keeps the M24 reverse direction conditional.  The
repository now has the tuple/fiber reduction for the stabilizer upper bound,
but it does not contain a finite certificate for either the `≤ 48` fiber bound
or the matching concrete generator-closure lower bound.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

noncomputable instance : Fintype Mathieu_M24_subgroup := by
  classical
  exact Subtype.fintype _

/-- The missing lower-bound certificate for the concrete generator closure. -/
def Mathieu_M24_card_ge_244823040_statement : Prop :=
  244823040 ≤ Fintype.card Mathieu_M24_subgroup

theorem Mathieu_M24_card_le_244823040_of_fiber_bound
    (hfiber : M24StabilizerFiber_card_le_48_statement) :
    Fintype.card Mathieu_M24_subgroup ≤ 244823040 := by
  have hle :
      Fintype.card Mathieu_M24_subgroup ≤
        Fintype.card M24WittOrbitStabilizer :=
    Fintype.card_le_of_injective
      (fun σ : Mathieu_M24_subgroup =>
        (⟨σ.1, Mathieu_M24_le_M24WittOrbitStabilizer σ.2⟩ :
          M24WittOrbitStabilizer))
      (by
        intro σ τ h
        apply Subtype.ext
        have hval :
            ((⟨σ.1, Mathieu_M24_le_M24WittOrbitStabilizer σ.2⟩ :
              M24WittOrbitStabilizer) : ConcretePerm 24) =
            ((⟨τ.1, Mathieu_M24_le_M24WittOrbitStabilizer τ.2⟩ :
              M24WittOrbitStabilizer) : ConcretePerm 24) :=
          congrArg (fun x : M24WittOrbitStabilizer =>
            (x : ConcretePerm 24)) h
        simpa using hval)
  exact hle.trans
    (M24WittOrbitStabilizer_card_le_244823040_of_fiber_bound hfiber)

theorem Mathieu_M24_card_eq_244823040_of_fiber_bound_and_group_card
    (hfiber : M24StabilizerFiber_card_le_48_statement)
    (hgroup : Mathieu_M24_card_ge_244823040_statement) :
    Fintype.card Mathieu_M24_subgroup = 244823040 :=
  le_antisymm
    (Mathieu_M24_card_le_244823040_of_fiber_bound hfiber)
    hgroup

theorem Mathieu_M24_subgroup_eq_M24WittOrbitStabilizer_of_card_bounds
    (hstabilizer : M24WittOrbitStabilizer_card_le_244823040_statement)
    (hgroup : Mathieu_M24_card_ge_244823040_statement) :
    Mathieu_M24_subgroup = M24WittOrbitStabilizer := by
  apply Subgroup.eq_of_le_of_card_ge Mathieu_M24_le_M24WittOrbitStabilizer
  have hcard :
      Fintype.card M24WittOrbitStabilizer ≤
        Fintype.card Mathieu_M24_subgroup :=
    hstabilizer.trans hgroup
  simpa only [Nat.card_eq_fintype_card] using hcard

theorem Mathieu_M24_subgroup_eq_M24WittOrbitStabilizer
    (hfiber : M24StabilizerFiber_card_le_48_statement)
    (hgroup : Mathieu_M24_card_ge_244823040_statement) :
    Mathieu_M24_subgroup = M24WittOrbitStabilizer := by
  exact
    Mathieu_M24_subgroup_eq_M24WittOrbitStabilizer_of_card_bounds
      (M24WittOrbitStabilizer_card_le_244823040_of_fiber_bound hfiber)
      hgroup

theorem M24WittOrbit_stabilizer_reverse_of_card_bounds
    (hstabilizer : M24WittOrbitStabilizer_card_le_244823040_statement)
    (hgroup : Mathieu_M24_card_ge_244823040_statement) :
    M24WittOrbit_stabilizer_reverse_statement := by
  intro σ hσ
  change σ ∈ M24WittOrbitStabilizer at hσ
  rw [← Mathieu_M24_subgroup_eq_M24WittOrbitStabilizer_of_card_bounds
    hstabilizer hgroup] at hσ
  exact hσ

theorem M24WittOrbit_stabilizer_reverse
    (hfiber : M24StabilizerFiber_card_le_48_statement)
    (hgroup : Mathieu_M24_card_ge_244823040_statement) :
    M24WittOrbit_stabilizer_reverse_statement := by
  exact
    M24WittOrbit_stabilizer_reverse_of_card_bounds
      (M24WittOrbitStabilizer_card_le_244823040_of_fiber_bound hfiber)
      hgroup

theorem M24WittOrbit_stabilizer_exact
    (hfiber : M24StabilizerFiber_card_le_48_statement)
    (hgroup : Mathieu_M24_card_ge_244823040_statement) :
    M24WittOrbit_stabilizer_exact_statement := by
  exact M24WittOrbit_stabilizer_exact_of_reverse
    (M24WittOrbit_stabilizer_reverse hfiber hgroup)

theorem NoNoRepresentable_Mathieu_M24
    (hfiber : M24StabilizerFiber_card_le_48_statement)
    (hgroup : Mathieu_M24_card_ge_244823040_statement) :
    NoNoRepresentable Mathieu_M24_subgroup := by
  exact
    NoNoRepresentable_Mathieu_M24_of_M24WittOrbit_stabilizer_reverse
      (M24WittOrbit_stabilizer_reverse hfiber hgroup)

end PermGroupBoolean.Q2nono

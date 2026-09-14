import PermGroupBoolean

/-!
# Axiom probe

Every theorem listed below should type-check against only the three Mathlib
standard axioms `propext`, `Classical.choice`, `Quot.sound` (and `sorryAx`
must NEVER appear).

The CI workflow runs this file and greps the build log for the expected
axiom set. To regenerate locally, run:

    lake env lean scripts/verify_axioms.lean

The expected output for every `#print axioms` invocation is exactly:

    '<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
-/

open BoolSeq BooleanQ2 BooleanQ2.TailFSurgery

-- =============================================================================
-- Top-level theorem of the library: every representable group is also
-- representable by a fixed-point-free function or by a no-no type function.
-- =============================================================================

#print axioms representable_imp_fpf_or_nono_representable

-- =============================================================================
-- Auxiliary theorems whose standard-only status is part of the headline claim.
-- =============================================================================

#print axioms tail_F_surgery_main
#print axioms tail_F_surgery_card_2
#print axioms tail_F_surgery_card_ge_3
#print axioms exists_tail_h_of_card_ge_3
#print axioms fpf_or_nono_representable_of_exact_no_fullyFixed_fixed
#print axioms NoNoType_iff_fix_disjoint_fullyFixed
#print axioms Sym_eq_iff_isGMap_and_breaksOutside
#print axioms representable_of_rep_targets_breaksOutside
#print axioms representable_of_quotient_targets_breaksOutside
#print axioms representable_of_rep_targets_breaksOutsideOnReps
#print axioms representable_of_rep_targets_breaksOutsideOnRepsF
#print axioms representable_of_rep_targets_targetWitnessBreaking

-- =============================================================================
-- C₃ ≤ S₃ calibration: explicit Representable C₃ witness and the negation
-- of the false "OrbitClosure G = G" criterion.
-- =============================================================================

#print axioms C3Calibration.representable_C3
#print axioms not_representable_iff_orbitClosure_eq_self

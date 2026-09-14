import PermGroupBoolean.Q2nono.Q2NonoDirect_DichotomyConsumer
import PermGroupBoolean.Q2nono.Q2NonoDirect_n5_uncovered
import PermGroupBoolean.Q2nono.Q2NonoDirect_n6
import Mathlib.GroupTheory.Perm.Sign

set_option maxHeartbeats 0

/-!
# Concrete non-FPF obstructions

This file records concrete `¬ FPFRepresentable` witnesses that are available
in the current exact-symmetry API.

Important calibration: full symmetric groups are *not* obstruction examples in
this codebase.  The coordinatewise Boolean complement has full symmetry and is
fixed-point-free.  The concrete obstructions below are alternating-type
vacuity checks: any equivariant Boolean transition map also commutes with an
odd transposition, so exact representability, hence exact fpf-representability,
is impossible.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace BooleanQ2

/-! ## Full symmetric groups are FPF-positive -/

theorem Sym_boolSeq_complement_eq_top {n : ℕ} :
    Sym (BoolSeq.complement : BoolSeq n → BoolSeq n) =
      (⊤ : Subgroup (Equiv.Perm (Fin n))) := by
  ext σ
  change
    (∀ x : BoolSeq n,
      BoolSeq.complement (x.rightAct σ) =
        (BoolSeq.complement x).rightAct σ) ↔ True
  constructor
  · intro _; trivial
  · intro _ x
    rfl

theorem boolSeq_complement_fixedPointFree {n : ℕ} [NeZero n] :
    FixedPointFree (BoolSeq.complement : BoolSeq n → BoolSeq n) := by
  intro x hx
  have h0 := congrFun hx (0 : Fin n)
  simp [BoolSeq.complement] at h0

/-- In the repository's exact-symmetry definition, every nonempty full
symmetric group is fpf-representable. -/
theorem FPFRepresentable_top {n : ℕ} [NeZero n] :
    FPFRepresentable (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
  ⟨BoolSeq.complement, Sym_boolSeq_complement_eq_top,
    boolSeq_complement_fixedPointFree⟩

end BooleanQ2

/-! ## Generic bridge from non-representability to non-FPF-representability -/

theorem not_FPFRepresentable_of_not_representable {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hnotRep : ¬ Representable G) :
    ¬ FPFRepresentable G := by
  rintro ⟨f, hSym, _hfpf⟩
  exact hnotRep ⟨f, hSym⟩

/-! ## Degree-six alternating obstructions

The concrete `A₅` point-stabilizer and natural `A₆` non-representability
certificates now live in `Q2NonoDirect_n6.lean`, where they also feed the
degree-six conjugacy-representative surface.  The wrappers below reuse those
`DirectN6` declarations.
-/

/-! ## Concrete `¬ FPFRepresentable` witnesses -/

theorem not_FPFRepresentable_S4_A4 :
    ¬ FPFRepresentable DirectN4.S4_A4_subgroup :=
  not_FPFRepresentable_of_not_representable
    DirectN4.not_representable_S4_A4

theorem not_FPFRepresentable_S5_A4_pointStabilizer :
    ¬ FPFRepresentable
      DirectN5Uncovered.S5_A4_pointStabilizer_subgroup :=
  not_FPFRepresentable_of_not_representable
    DirectN5Uncovered.not_representable_S5_A4_pointStabilizer

theorem not_FPFRepresentable_S5_A5 :
    ¬ FPFRepresentable DirectN5Uncovered.S5_A5_subgroup :=
  not_FPFRepresentable_of_not_representable
    DirectN5Uncovered.not_representable_S5_A5

theorem not_FPFRepresentable_S6_A5_pointStabilizer :
    ¬ FPFRepresentable DirectN6.S6_A5_pointStabilizer_subgroup :=
  not_FPFRepresentable_of_not_representable
    DirectN6.not_representable_S6_A5_pointStabilizer

theorem not_FPFRepresentable_S6_A6 :
    ¬ FPFRepresentable DirectN6.S6_A6_subgroup :=
  not_FPFRepresentable_of_not_representable
    DirectN6.not_representable_S6_A6

/-!
The dichotomy consumer can only produce `NoNoRepresentable` from these
obstructions under an explicit `Representable` hypothesis.  For the five
groups above that hypothesis is false; the conditional wrappers below record
the exact round-21c API application without asserting an impossible
unconditional no-no witness.
-/

theorem NoNoRepresentable_S4_A4_of_representable
    (hRep : Representable DirectN4.S4_A4_subgroup) :
    NoNoRepresentable DirectN4.S4_A4_subgroup := by
  exact NoNoRepresentable_of_not_FPFRepresentable
    DirectN4.S4_A4_subgroup
    (by
      intro hbot
      have hmem : finThreeCycle (0 : Fin 4) 1 2 ∈ DirectN4.S4_A4_subgroup := by
        change finThreeCycle (0 : Fin 4) 1 2 ∈ DirectN4.S4_A4_set
        native_decide
      have hEq : finThreeCycle (0 : Fin 4) 1 2 = 1 := by
        simpa [hbot] using hmem
      have hNe : finThreeCycle (0 : Fin 4) 1 2 ≠ (1 : S4Perm) := by
        native_decide
      exact hNe hEq)
    hRep
    not_FPFRepresentable_S4_A4

theorem NoNoRepresentable_S5_A4_pointStabilizer_of_representable
    (hRep : Representable DirectN5Uncovered.S5_A4_pointStabilizer_subgroup) :
    NoNoRepresentable DirectN5Uncovered.S5_A4_pointStabilizer_subgroup := by
  exact NoNoRepresentable_of_not_FPFRepresentable
    DirectN5Uncovered.S5_A4_pointStabilizer_subgroup
    (by
      intro hbot
      have hmem : finThreeCycle (0 : Fin 5) 1 2 ∈
          DirectN5Uncovered.S5_A4_pointStabilizer_subgroup := by
        change finThreeCycle (0 : Fin 5) 1 2 ∈
          DirectN5Uncovered.S5_A4_pointStabilizer_set
        native_decide
      have hEq : finThreeCycle (0 : Fin 5) 1 2 = 1 := by
        simpa [hbot] using hmem
      have hNe : finThreeCycle (0 : Fin 5) 1 2 ≠ (1 : S5Perm) := by
        native_decide
      exact hNe hEq)
    hRep
    not_FPFRepresentable_S5_A4_pointStabilizer

theorem NoNoRepresentable_S5_A5_of_representable
    (hRep : Representable DirectN5Uncovered.S5_A5_subgroup) :
    NoNoRepresentable DirectN5Uncovered.S5_A5_subgroup := by
  exact NoNoRepresentable_of_not_FPFRepresentable
    DirectN5Uncovered.S5_A5_subgroup
    (by
      intro hbot
      have hmem : finThreeCycle (0 : Fin 5) 1 2 ∈
          DirectN5Uncovered.S5_A5_subgroup := by
        change finThreeCycle (0 : Fin 5) 1 2 ∈ DirectN5Uncovered.S5_A5_set
        native_decide
      have hEq : finThreeCycle (0 : Fin 5) 1 2 = 1 := by
        simpa [hbot] using hmem
      have hNe : finThreeCycle (0 : Fin 5) 1 2 ≠ (1 : S5Perm) := by
        native_decide
      exact hNe hEq)
    hRep
    not_FPFRepresentable_S5_A5

theorem NoNoRepresentable_S6_A5_pointStabilizer_of_representable
    (hRep : Representable DirectN6.S6_A5_pointStabilizer_subgroup) :
    NoNoRepresentable DirectN6.S6_A5_pointStabilizer_subgroup := by
  exact NoNoRepresentable_of_not_FPFRepresentable
    DirectN6.S6_A5_pointStabilizer_subgroup
    (by
      intro hbot
      have hmem : finThreeCycle (0 : Fin 6) 1 2 ∈
          DirectN6.S6_A5_pointStabilizer_subgroup := by
        change finThreeCycle (0 : Fin 6) 1 2 ∈
          DirectN6.S6_A5_pointStabilizer_set
        native_decide
      have hEq : finThreeCycle (0 : Fin 6) 1 2 = 1 := by
        simpa [hbot] using hmem
      have hNe : finThreeCycle (0 : Fin 6) 1 2 ≠ (1 : S6Perm) := by
        native_decide
      exact hNe hEq)
    hRep
    not_FPFRepresentable_S6_A5_pointStabilizer

theorem NoNoRepresentable_S6_A6_of_representable
    (hRep : Representable DirectN6.S6_A6_subgroup) :
    NoNoRepresentable DirectN6.S6_A6_subgroup := by
  exact NoNoRepresentable_of_not_FPFRepresentable
    DirectN6.S6_A6_subgroup
    (by
      intro hbot
      have hmem : finThreeCycle (0 : Fin 6) 1 2 ∈ DirectN6.S6_A6_subgroup := by
        change finThreeCycle (0 : Fin 6) 1 2 ∈ DirectN6.S6_A6_set
        native_decide
      have hEq : finThreeCycle (0 : Fin 6) 1 2 = 1 := by
        simpa [hbot] using hmem
      have hNe : finThreeCycle (0 : Fin 6) 1 2 ≠ (1 : S6Perm) := by
        native_decide
      exact hNe hEq)
    hRep
    not_FPFRepresentable_S6_A6

end PermGroupBoolean.Q2nono

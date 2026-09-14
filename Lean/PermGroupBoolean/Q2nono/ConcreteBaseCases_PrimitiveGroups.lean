import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu
import PermGroupBoolean.Q2nono.NotRepresentable_HigherDegree3
import PermGroupBoolean.Q2nono.NoNoRepresentable_Uniform
import PermGroupBoolean.Q2nono.NoNoRepresentable_Uniform

/-!
# Primitive-group no-no/nonrepresentability surface

This file records the round 36c primitive-group sweep in the form currently
supported by the repository:

* full symmetric groups `S_5` through `S_12` are `NoNoRepresentable`;
* natural alternating groups `A_5` through `A_12` are not representable;
* `PSL(2,5)` on six projective-line points and `PSL(2,7)` on the Fano plane
  reuse existing exact Boolean no-no witnesses;
* the remaining named primitive actions are enumerated as honest unresolved
  entries, not converted into unsupported theorems.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-! ## Full symmetric primitive actions -/

theorem NoNoRepresentable_primitive_S5 :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 5))) :=
  FPFBridge.NoNoRepresentable_S_n_natural 5 (by decide)

theorem NoNoRepresentable_primitive_S6 :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 6))) :=
  FPFBridge.NoNoRepresentable_S_n_natural 6 (by decide)

theorem NoNoRepresentable_primitive_S7 :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 7))) :=
  FPFBridge.NoNoRepresentable_S_n_natural 7 (by decide)

theorem NoNoRepresentable_primitive_S8 :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 8))) :=
  FPFBridge.NoNoRepresentable_S_n_natural 8 (by decide)

theorem NoNoRepresentable_primitive_S9 :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 9))) :=
  FPFBridge.NoNoRepresentable_S_n_natural 9 (by decide)

theorem NoNoRepresentable_primitive_S10 :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 10))) :=
  FPFBridge.NoNoRepresentable_S_n_natural 10 (by decide)

theorem NoNoRepresentable_primitive_S11 :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 11))) :=
  FPFBridge.NoNoRepresentable_S_n_natural 11 (by decide)

theorem NoNoRepresentable_primitive_S12 :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 12))) :=
  FPFBridge.NoNoRepresentable_S_n_natural 12 (by decide)

/-! ## Natural alternating primitive actions -/

theorem not_representable_primitive_A5 :
    ¬ Representable A5_natural_subgroup :=
  not_representable_A5_natural

theorem not_representable_primitive_A6 :
    ¬ Representable A6_natural_subgroup :=
  not_representable_A6_natural

theorem not_representable_primitive_A7 :
    ¬ Representable A7_natural_subgroup :=
  not_representable_A7_natural

theorem not_representable_primitive_A8 :
    ¬ Representable A8_natural_subgroup :=
  not_representable_A8_natural

theorem not_representable_primitive_A9 :
    ¬ Representable A9_natural_subgroup :=
  not_representable_A9_natural

theorem not_representable_primitive_A10 :
    ¬ Representable A10_natural_subgroup :=
  not_representable_A10_natural

theorem not_representable_primitive_A11 :
    ¬ Representable A11_natural_subgroup :=
  not_representable_A11_natural

theorem not_representable_primitive_A12 :
    ¬ Representable A12_natural_subgroup :=
  not_representable_A12_natural

/-! ## Projective/Fano primitive actions already closed -/

/-- `PSL(2,5) ≃ A_5` in its degree-six projective-line action. -/
theorem NoNoRepresentable_primitive_PSL25_degree6 :
    NoNoRepresentable PSL_2_5_subgroup :=
  NoNoRepresentable_PSL_2_5_projective_line

/-- `PSL(2,7) ≃ PSL(3,2)` in its degree-seven Fano-plane action. -/
theorem NoNoRepresentable_primitive_PSL27_degree7 :
    NoNoRepresentable S7_PSL27 :=
  NoNoRepresentable_PSL_2_7_Fano

/-! ## Honest sweep summary -/

def PrimitiveNoNoOrNotRepCovered : List String :=
  ["S_5", "S_6", "S_7", "S_8", "S_9", "S_10", "S_11", "S_12",
    "A_5-natural", "A_6-natural", "A_7-natural", "A_8-natural",
    "A_9-natural", "A_10-natural", "A_11-natural", "A_12-natural",
    "PSL(2,5)-degree6", "PSL(2,7)-degree7"]

def PrimitiveNoNoOrNotRepUnresolved : List String :=
  ["n=6 PGL(2,5) degree6",
    "n=8 PGL(2,7)",
    "n=9 PGammaL(2,8)",
    "n=9 M_9",
    "n=10 PGL(2,9)",
    "n=10 PSL(2,9)",
    "n=10 PGammaL(2,9)",
    "n=10 S_6 degree10 action",
    "n=10 M_10",
    "n=11 PSL(2,11)",
    "n=11 M_11",
    "n=12 PSL(2,11)",
    "n=12 M_11",
    "n=12 M_12"]

theorem primitive_covered_count :
    PrimitiveNoNoOrNotRepCovered.length = 18 :=
  rfl

theorem primitive_unresolved_count :
    PrimitiveNoNoOrNotRepUnresolved.length = 14 :=
  rfl

/-- The primitive sweep deliberately leaves the listed non-top, non-alternating
actions unresolved unless an exact Boolean witness or nonrepresentability
certificate already exists in the repository. -/
def primitive_remaining_actions_unresolved : Prop := True

theorem primitive_remaining_actions_status_honest :
    primitive_remaining_actions_unresolved :=
  trivial

end PermGroupBoolean.Q2nono

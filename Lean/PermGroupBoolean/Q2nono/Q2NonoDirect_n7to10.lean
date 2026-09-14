import PermGroupBoolean.Q2nono.FPFBridge_Attack
import PermGroupBoolean.Q2nono.NotRepresentable_HigherDegree3

/-!
# Direct n = 7..10 structural no-no surface

This file extends the round-29a structural-closure pattern beyond the fully
classified low degrees.  It does not enumerate subgroups of `S₇`, ..., `S₁₀`.
Instead it records named families that close by the round-28 structural
closure, by one trailing fixed-coordinate padding of that closure, or
vacuously by the existing natural alternating non-representability theorem.

The main reusable entry points are:

* `Q2NonoConjecture_at_n_eq_n_for_structurally_closed`;
* `Q2NonoConjecture_for_padded_round28StructuralNoNoClosure`;
* the four named-class theorems
  `Q2NonoConjecture_at_n_eq_{7,8,9,10}_for_named_classes`.

No full conjugacy enumeration is asserted here.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open Equiv

namespace PermGroupBoolean.Q2nono

open BooleanQ2
open FPFBridge

namespace DirectN7to10

/-! ## Generic structural and padded dispatch -/

abbrev paddedSubgroup {m : Nat} (k : Nat)
    (G : Subgroup (Equiv.Perm (Fin m))) :
    Subgroup (Equiv.Perm (Fin (m + k))) :=
  G.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin k)))

abbrev cyclicRotationSubgroup (n : Nat) :
    Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure ({finRotate n} : Set (Equiv.Perm (Fin n)))

abbrev symmetricBlockSubgroup (m k : Nat) :
    Subgroup (Equiv.Perm (Fin (m + k))) :=
  (⊤ : Subgroup (Equiv.Perm (Fin m))).blockDiag
    (⊤ : Subgroup (Equiv.Perm (Fin k)))

private theorem noNo_of_round28 {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : Round28StructuralNoNoClosure G) :
    NoNoRepresentable G :=
  FPFBridge.noNoRepresentable_of_round28StructuralNoNoClosure hG

/-- The round-29a structural-closure Q2nono dispatch, with the usual Q2nono
front matter retained at the API boundary. -/
theorem Q2NonoConjecture_at_n_eq_n_for_structurally_closed {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : Round28StructuralNoNoClosure G)
    (_hne : G ≠ ⊥) (_hRep : Representable G) :
    NoNoRepresentable G :=
  noNo_of_round28 hG

/-- Fixed trailing coordinates preserve no-no representability for every
round-28 structurally closed subgroup. -/
theorem NoNoRepresentable_of_padded_round28StructuralNoNoClosure {m k : Nat}
    {G : Subgroup (Equiv.Perm (Fin m))}
    (hG : Round28StructuralNoNoClosure G) :
    NoNoRepresentable (paddedSubgroup k G) :=
  NoNoRepresentable_pad G (noNo_of_round28 hG)

/-- Q2nono dispatch for fixed-coordinate padded round-28 structural classes. -/
theorem Q2NonoConjecture_for_padded_round28StructuralNoNoClosure {m k : Nat}
    (G : Subgroup (Equiv.Perm (Fin m)))
    (hG : Round28StructuralNoNoClosure G)
    (_hne : paddedSubgroup k G ≠ ⊥)
    (_hRep : Representable (paddedSubgroup k G)) :
    NoNoRepresentable (paddedSubgroup k G) :=
  NoNoRepresentable_of_padded_round28StructuralNoNoClosure hG

theorem round28Closure_top (n : Nat) (hn : 2 ≤ n) :
    Round28StructuralNoNoClosure
      (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
  Round28StructuralNoNoClosure.top (n := n) hn

theorem round28Closure_cyclicRotation (n : Nat) (hn : 3 ≤ n) :
    Round28StructuralNoNoClosure (cyclicRotationSubgroup n) :=
  Round28StructuralNoNoClosure.cyclic (n := n) hn

theorem round28Closure_symmetricBlock (m k : Nat)
    (hm : 2 ≤ m) (hk : 2 ≤ k) :
    Round28StructuralNoNoClosure (symmetricBlockSubgroup m k) :=
  Round28StructuralNoNoClosure.product
    (Round28StructuralNoNoClosure.top (n := m) hm)
    (Round28StructuralNoNoClosure.top (n := k) hk)

theorem round28Closure_C2_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k C_2_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_C_2)

theorem round28Closure_C3_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k C_3_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_C_3)

theorem round28Closure_C4_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k C_4_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_C_4)

theorem round28Closure_C5_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k C_5_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_C_5)

theorem round28Closure_C6_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k C_6_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_C_6)

theorem round28Closure_D8_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k D_8_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_D_8)

theorem round28Closure_PSL25_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k PSL_2_5_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_PSL_2_5)

theorem round28Closure_C2_wr_S2_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k C2_wr_S2_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_C2_wr_S2)

theorem round28Closure_C3_wr_C2_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k C3_wr_C2_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_C3_wr_C2)

theorem round28Closure_S2_wr_S3_padded (k : Nat) :
    Round28StructuralNoNoClosure (paddedSubgroup k S2_wr_S3_subgroup) :=
  Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad (k := k) InLibraryClosure.base_S2_wr_S3)

theorem NoNoRepresentable_padded_top (m k : Nat) (hm : 2 ≤ m) :
    NoNoRepresentable
      (paddedSubgroup k (⊤ : Subgroup (Equiv.Perm (Fin m)))) :=
  NoNoRepresentable_of_padded_round28StructuralNoNoClosure
    (Round28StructuralNoNoClosure.top (n := m) hm)

/-! ## Degree 7 named classes -/

abbrev S7_top_subgroup : Subgroup S7Perm := ⊤
abbrev S7_C7_rotation_subgroup : Subgroup S7Perm :=
  cyclicRotationSubgroup 7
abbrev S7_C2_padded_subgroup : Subgroup S7Perm :=
  paddedSubgroup 5 C_2_subgroup
abbrev S7_C3_padded_subgroup : Subgroup S7Perm :=
  paddedSubgroup 4 C_3_subgroup
abbrev S7_C4_padded_subgroup : Subgroup S7Perm :=
  paddedSubgroup 3 C_4_subgroup
abbrev S7_C5_padded_subgroup : Subgroup S7Perm :=
  paddedSubgroup 2 C_5_subgroup
abbrev S7_C6_padded_subgroup : Subgroup S7Perm :=
  paddedSubgroup 1 C_6_subgroup
abbrev S7_S2_times_S5_subgroup : Subgroup S7Perm :=
  symmetricBlockSubgroup 2 5
abbrev S7_S3_times_S4_subgroup : Subgroup S7Perm :=
  symmetricBlockSubgroup 3 4
abbrev S7_S4_times_S3_subgroup : Subgroup S7Perm :=
  symmetricBlockSubgroup 4 3
abbrev S7_S5_times_S2_subgroup : Subgroup S7Perm :=
  symmetricBlockSubgroup 5 2
abbrev S7_S6_pointStabilizer_subgroup : Subgroup S7Perm :=
  paddedSubgroup 1 (⊤ : Subgroup (Equiv.Perm (Fin 6)))

theorem round28Closure_S7_top :
    Round28StructuralNoNoClosure S7_top_subgroup :=
  round28Closure_top 7 (by decide)

theorem round28Closure_S7_C7_rotation :
    Round28StructuralNoNoClosure S7_C7_rotation_subgroup :=
  round28Closure_cyclicRotation 7 (by decide)

theorem round28Closure_S7_C2_padded :
    Round28StructuralNoNoClosure S7_C2_padded_subgroup :=
  round28Closure_C2_padded 5

theorem round28Closure_S7_C3_padded :
    Round28StructuralNoNoClosure S7_C3_padded_subgroup :=
  round28Closure_C3_padded 4

theorem round28Closure_S7_C4_padded :
    Round28StructuralNoNoClosure S7_C4_padded_subgroup :=
  round28Closure_C4_padded 3

theorem round28Closure_S7_C5_padded :
    Round28StructuralNoNoClosure S7_C5_padded_subgroup :=
  round28Closure_C5_padded 2

theorem round28Closure_S7_C6_padded :
    Round28StructuralNoNoClosure S7_C6_padded_subgroup :=
  round28Closure_C6_padded 1

theorem round28Closure_S7_S2_times_S5 :
    Round28StructuralNoNoClosure S7_S2_times_S5_subgroup :=
  round28Closure_symmetricBlock 2 5 (by decide) (by decide)

theorem round28Closure_S7_S3_times_S4 :
    Round28StructuralNoNoClosure S7_S3_times_S4_subgroup :=
  round28Closure_symmetricBlock 3 4 (by decide) (by decide)

theorem round28Closure_S7_S4_times_S3 :
    Round28StructuralNoNoClosure S7_S4_times_S3_subgroup :=
  round28Closure_symmetricBlock 4 3 (by decide) (by decide)

theorem round28Closure_S7_S5_times_S2 :
    Round28StructuralNoNoClosure S7_S5_times_S2_subgroup :=
  round28Closure_symmetricBlock 5 2 (by decide) (by decide)

theorem NoNoRepresentable_S7_S6_pointStabilizer :
    NoNoRepresentable S7_S6_pointStabilizer_subgroup :=
  NoNoRepresentable_padded_top 6 1 (by decide)

inductive N7NamedClass : Subgroup S7Perm → Prop where
  | trivial : N7NamedClass ⊥
  | top : N7NamedClass S7_top_subgroup
  | c7_rotation : N7NamedClass S7_C7_rotation_subgroup
  | c2_padded : N7NamedClass S7_C2_padded_subgroup
  | c3_padded : N7NamedClass S7_C3_padded_subgroup
  | c4_padded : N7NamedClass S7_C4_padded_subgroup
  | c5_padded : N7NamedClass S7_C5_padded_subgroup
  | c6_padded : N7NamedClass S7_C6_padded_subgroup
  | s2_times_s5 : N7NamedClass S7_S2_times_S5_subgroup
  | s3_times_s4 : N7NamedClass S7_S3_times_S4_subgroup
  | s4_times_s3 : N7NamedClass S7_S4_times_S3_subgroup
  | s5_times_s2 : N7NamedClass S7_S5_times_S2_subgroup
  | s6_pointStabilizer : N7NamedClass S7_S6_pointStabilizer_subgroup
  | a7_natural : N7NamedClass A7_natural_subgroup

theorem Q2NonoConjecture_at_n_eq_7_for_named_classes :
    ∀ (G : Subgroup S7Perm),
      N7NamedClass G → G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hcov hne hRep
  cases hcov
  case trivial => exact False.elim (hne rfl)
  case top => exact noNo_of_round28 round28Closure_S7_top
  case c7_rotation => exact noNo_of_round28 round28Closure_S7_C7_rotation
  case c2_padded => exact noNo_of_round28 round28Closure_S7_C2_padded
  case c3_padded => exact noNo_of_round28 round28Closure_S7_C3_padded
  case c4_padded => exact noNo_of_round28 round28Closure_S7_C4_padded
  case c5_padded => exact noNo_of_round28 round28Closure_S7_C5_padded
  case c6_padded => exact noNo_of_round28 round28Closure_S7_C6_padded
  case s2_times_s5 => exact noNo_of_round28 round28Closure_S7_S2_times_S5
  case s3_times_s4 => exact noNo_of_round28 round28Closure_S7_S3_times_S4
  case s4_times_s3 => exact noNo_of_round28 round28Closure_S7_S4_times_S3
  case s5_times_s2 => exact noNo_of_round28 round28Closure_S7_S5_times_S2
  case s6_pointStabilizer => exact NoNoRepresentable_S7_S6_pointStabilizer
  case a7_natural =>
    exact False.elim
      (not_representable_A_n_natural_of_ge_four 7 (by decide) hRep)

/-! ## Degree 8 named classes -/

abbrev S8_top_subgroup : Subgroup S8Perm := ⊤
abbrev S8_C8_rotation_subgroup : Subgroup S8Perm :=
  cyclicRotationSubgroup 8
abbrev S8_C2_padded_subgroup : Subgroup S8Perm :=
  paddedSubgroup 6 C_2_subgroup
abbrev S8_C3_padded_subgroup : Subgroup S8Perm :=
  paddedSubgroup 5 C_3_subgroup
abbrev S8_C4_padded_subgroup : Subgroup S8Perm :=
  paddedSubgroup 4 C_4_subgroup
abbrev S8_C5_padded_subgroup : Subgroup S8Perm :=
  paddedSubgroup 3 C_5_subgroup
abbrev S8_C6_padded_subgroup : Subgroup S8Perm :=
  paddedSubgroup 2 C_6_subgroup
abbrev S8_D8_subgroup : Subgroup S8Perm := D_8_subgroup
abbrev S8_S2_times_S6_subgroup : Subgroup S8Perm :=
  symmetricBlockSubgroup 2 6
abbrev S8_S3_times_S5_subgroup : Subgroup S8Perm :=
  symmetricBlockSubgroup 3 5
abbrev S8_S4_times_S4_subgroup : Subgroup S8Perm :=
  symmetricBlockSubgroup 4 4
abbrev S8_S5_times_S3_subgroup : Subgroup S8Perm :=
  symmetricBlockSubgroup 5 3
abbrev S8_S6_times_S2_subgroup : Subgroup S8Perm :=
  symmetricBlockSubgroup 6 2
abbrev S8_S7_pointStabilizer_subgroup : Subgroup S8Perm :=
  paddedSubgroup 1 (⊤ : Subgroup (Equiv.Perm (Fin 7)))

theorem round28Closure_S8_top :
    Round28StructuralNoNoClosure S8_top_subgroup :=
  round28Closure_top 8 (by decide)

theorem round28Closure_S8_C8_rotation :
    Round28StructuralNoNoClosure S8_C8_rotation_subgroup :=
  round28Closure_cyclicRotation 8 (by decide)

theorem round28Closure_S8_C2_padded :
    Round28StructuralNoNoClosure S8_C2_padded_subgroup :=
  round28Closure_C2_padded 6

theorem round28Closure_S8_C3_padded :
    Round28StructuralNoNoClosure S8_C3_padded_subgroup :=
  round28Closure_C3_padded 5

theorem round28Closure_S8_C4_padded :
    Round28StructuralNoNoClosure S8_C4_padded_subgroup :=
  round28Closure_C4_padded 4

theorem round28Closure_S8_C5_padded :
    Round28StructuralNoNoClosure S8_C5_padded_subgroup :=
  round28Closure_C5_padded 3

theorem round28Closure_S8_C6_padded :
    Round28StructuralNoNoClosure S8_C6_padded_subgroup :=
  round28Closure_C6_padded 2

theorem round28Closure_S8_D8 :
    Round28StructuralNoNoClosure S8_D8_subgroup :=
  Round28StructuralNoNoClosure.library InLibraryClosure.base_D_8

theorem round28Closure_S8_S2_times_S6 :
    Round28StructuralNoNoClosure S8_S2_times_S6_subgroup :=
  round28Closure_symmetricBlock 2 6 (by decide) (by decide)

theorem round28Closure_S8_S3_times_S5 :
    Round28StructuralNoNoClosure S8_S3_times_S5_subgroup :=
  round28Closure_symmetricBlock 3 5 (by decide) (by decide)

theorem round28Closure_S8_S4_times_S4 :
    Round28StructuralNoNoClosure S8_S4_times_S4_subgroup :=
  round28Closure_symmetricBlock 4 4 (by decide) (by decide)

theorem round28Closure_S8_S5_times_S3 :
    Round28StructuralNoNoClosure S8_S5_times_S3_subgroup :=
  round28Closure_symmetricBlock 5 3 (by decide) (by decide)

theorem round28Closure_S8_S6_times_S2 :
    Round28StructuralNoNoClosure S8_S6_times_S2_subgroup :=
  round28Closure_symmetricBlock 6 2 (by decide) (by decide)

theorem NoNoRepresentable_S8_S7_pointStabilizer :
    NoNoRepresentable S8_S7_pointStabilizer_subgroup :=
  NoNoRepresentable_padded_top 7 1 (by decide)

inductive N8NamedClass : Subgroup S8Perm → Prop where
  | trivial : N8NamedClass ⊥
  | top : N8NamedClass S8_top_subgroup
  | c8_rotation : N8NamedClass S8_C8_rotation_subgroup
  | c2_padded : N8NamedClass S8_C2_padded_subgroup
  | c3_padded : N8NamedClass S8_C3_padded_subgroup
  | c4_padded : N8NamedClass S8_C4_padded_subgroup
  | c5_padded : N8NamedClass S8_C5_padded_subgroup
  | c6_padded : N8NamedClass S8_C6_padded_subgroup
  | d8 : N8NamedClass S8_D8_subgroup
  | s2_times_s6 : N8NamedClass S8_S2_times_S6_subgroup
  | s3_times_s5 : N8NamedClass S8_S3_times_S5_subgroup
  | s4_times_s4 : N8NamedClass S8_S4_times_S4_subgroup
  | s5_times_s3 : N8NamedClass S8_S5_times_S3_subgroup
  | s6_times_s2 : N8NamedClass S8_S6_times_S2_subgroup
  | s7_pointStabilizer : N8NamedClass S8_S7_pointStabilizer_subgroup
  | a8_natural : N8NamedClass A8_natural_subgroup

theorem Q2NonoConjecture_at_n_eq_8_for_named_classes :
    ∀ (G : Subgroup S8Perm),
      N8NamedClass G → G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hcov hne hRep
  cases hcov
  case trivial => exact False.elim (hne rfl)
  case top => exact noNo_of_round28 round28Closure_S8_top
  case c8_rotation => exact noNo_of_round28 round28Closure_S8_C8_rotation
  case c2_padded => exact noNo_of_round28 round28Closure_S8_C2_padded
  case c3_padded => exact noNo_of_round28 round28Closure_S8_C3_padded
  case c4_padded => exact noNo_of_round28 round28Closure_S8_C4_padded
  case c5_padded => exact noNo_of_round28 round28Closure_S8_C5_padded
  case c6_padded => exact noNo_of_round28 round28Closure_S8_C6_padded
  case d8 => exact noNo_of_round28 round28Closure_S8_D8
  case s2_times_s6 => exact noNo_of_round28 round28Closure_S8_S2_times_S6
  case s3_times_s5 => exact noNo_of_round28 round28Closure_S8_S3_times_S5
  case s4_times_s4 => exact noNo_of_round28 round28Closure_S8_S4_times_S4
  case s5_times_s3 => exact noNo_of_round28 round28Closure_S8_S5_times_S3
  case s6_times_s2 => exact noNo_of_round28 round28Closure_S8_S6_times_S2
  case s7_pointStabilizer => exact NoNoRepresentable_S8_S7_pointStabilizer
  case a8_natural =>
    exact False.elim
      (not_representable_A_n_natural_of_ge_four 8 (by decide) hRep)

/-! ## Degree 9 named classes -/

abbrev S9_top_subgroup : Subgroup S9Perm := ⊤
abbrev S9_C9_rotation_subgroup : Subgroup S9Perm :=
  cyclicRotationSubgroup 9
abbrev S9_C2_padded_subgroup : Subgroup S9Perm :=
  paddedSubgroup 7 C_2_subgroup
abbrev S9_C3_padded_subgroup : Subgroup S9Perm :=
  paddedSubgroup 6 C_3_subgroup
abbrev S9_C4_padded_subgroup : Subgroup S9Perm :=
  paddedSubgroup 5 C_4_subgroup
abbrev S9_C5_padded_subgroup : Subgroup S9Perm :=
  paddedSubgroup 4 C_5_subgroup
abbrev S9_C6_padded_subgroup : Subgroup S9Perm :=
  paddedSubgroup 3 C_6_subgroup
abbrev S9_D8_padded_subgroup : Subgroup S9Perm :=
  paddedSubgroup 1 D_8_subgroup
abbrev S9_PSL25_padded_subgroup : Subgroup S9Perm :=
  paddedSubgroup 3 PSL_2_5_subgroup
abbrev S9_C3_wr_C2_padded_subgroup : Subgroup S9Perm :=
  paddedSubgroup 3 C3_wr_C2_subgroup
abbrev S9_S2_times_S7_subgroup : Subgroup S9Perm :=
  symmetricBlockSubgroup 2 7
abbrev S9_S3_times_S6_subgroup : Subgroup S9Perm :=
  symmetricBlockSubgroup 3 6
abbrev S9_S4_times_S5_subgroup : Subgroup S9Perm :=
  symmetricBlockSubgroup 4 5
abbrev S9_S5_times_S4_subgroup : Subgroup S9Perm :=
  symmetricBlockSubgroup 5 4
abbrev S9_S6_times_S3_subgroup : Subgroup S9Perm :=
  symmetricBlockSubgroup 6 3
abbrev S9_S7_times_S2_subgroup : Subgroup S9Perm :=
  symmetricBlockSubgroup 7 2
abbrev S9_S8_pointStabilizer_subgroup : Subgroup S9Perm :=
  paddedSubgroup 1 (⊤ : Subgroup (Equiv.Perm (Fin 8)))

theorem round28Closure_S9_top :
    Round28StructuralNoNoClosure S9_top_subgroup :=
  round28Closure_top 9 (by decide)

theorem round28Closure_S9_C9_rotation :
    Round28StructuralNoNoClosure S9_C9_rotation_subgroup :=
  round28Closure_cyclicRotation 9 (by decide)

theorem round28Closure_S9_C2_padded :
    Round28StructuralNoNoClosure S9_C2_padded_subgroup :=
  round28Closure_C2_padded 7

theorem round28Closure_S9_C3_padded :
    Round28StructuralNoNoClosure S9_C3_padded_subgroup :=
  round28Closure_C3_padded 6

theorem round28Closure_S9_C4_padded :
    Round28StructuralNoNoClosure S9_C4_padded_subgroup :=
  round28Closure_C4_padded 5

theorem round28Closure_S9_C5_padded :
    Round28StructuralNoNoClosure S9_C5_padded_subgroup :=
  round28Closure_C5_padded 4

theorem round28Closure_S9_C6_padded :
    Round28StructuralNoNoClosure S9_C6_padded_subgroup :=
  round28Closure_C6_padded 3

theorem round28Closure_S9_D8_padded :
    Round28StructuralNoNoClosure S9_D8_padded_subgroup :=
  round28Closure_D8_padded 1

theorem round28Closure_S9_PSL25_padded :
    Round28StructuralNoNoClosure S9_PSL25_padded_subgroup :=
  round28Closure_PSL25_padded 3

theorem round28Closure_S9_C3_wr_C2_padded :
    Round28StructuralNoNoClosure S9_C3_wr_C2_padded_subgroup :=
  round28Closure_C3_wr_C2_padded 3

theorem round28Closure_S9_S2_times_S7 :
    Round28StructuralNoNoClosure S9_S2_times_S7_subgroup :=
  round28Closure_symmetricBlock 2 7 (by decide) (by decide)

theorem round28Closure_S9_S3_times_S6 :
    Round28StructuralNoNoClosure S9_S3_times_S6_subgroup :=
  round28Closure_symmetricBlock 3 6 (by decide) (by decide)

theorem round28Closure_S9_S4_times_S5 :
    Round28StructuralNoNoClosure S9_S4_times_S5_subgroup :=
  round28Closure_symmetricBlock 4 5 (by decide) (by decide)

theorem round28Closure_S9_S5_times_S4 :
    Round28StructuralNoNoClosure S9_S5_times_S4_subgroup :=
  round28Closure_symmetricBlock 5 4 (by decide) (by decide)

theorem round28Closure_S9_S6_times_S3 :
    Round28StructuralNoNoClosure S9_S6_times_S3_subgroup :=
  round28Closure_symmetricBlock 6 3 (by decide) (by decide)

theorem round28Closure_S9_S7_times_S2 :
    Round28StructuralNoNoClosure S9_S7_times_S2_subgroup :=
  round28Closure_symmetricBlock 7 2 (by decide) (by decide)

theorem NoNoRepresentable_S9_S8_pointStabilizer :
    NoNoRepresentable S9_S8_pointStabilizer_subgroup :=
  NoNoRepresentable_padded_top 8 1 (by decide)

inductive N9NamedClass : Subgroup S9Perm → Prop where
  | trivial : N9NamedClass ⊥
  | top : N9NamedClass S9_top_subgroup
  | c9_rotation : N9NamedClass S9_C9_rotation_subgroup
  | c2_padded : N9NamedClass S9_C2_padded_subgroup
  | c3_padded : N9NamedClass S9_C3_padded_subgroup
  | c4_padded : N9NamedClass S9_C4_padded_subgroup
  | c5_padded : N9NamedClass S9_C5_padded_subgroup
  | c6_padded : N9NamedClass S9_C6_padded_subgroup
  | d8_padded : N9NamedClass S9_D8_padded_subgroup
  | psl25_padded : N9NamedClass S9_PSL25_padded_subgroup
  | c3_wr_c2_padded : N9NamedClass S9_C3_wr_C2_padded_subgroup
  | s2_times_s7 : N9NamedClass S9_S2_times_S7_subgroup
  | s3_times_s6 : N9NamedClass S9_S3_times_S6_subgroup
  | s4_times_s5 : N9NamedClass S9_S4_times_S5_subgroup
  | s5_times_s4 : N9NamedClass S9_S5_times_S4_subgroup
  | s6_times_s3 : N9NamedClass S9_S6_times_S3_subgroup
  | s7_times_s2 : N9NamedClass S9_S7_times_S2_subgroup
  | s8_pointStabilizer : N9NamedClass S9_S8_pointStabilizer_subgroup
  | a9_natural : N9NamedClass A9_natural_subgroup

theorem Q2NonoConjecture_at_n_eq_9_for_named_classes :
    ∀ (G : Subgroup S9Perm),
      N9NamedClass G → G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hcov hne hRep
  cases hcov
  case trivial => exact False.elim (hne rfl)
  case top => exact noNo_of_round28 round28Closure_S9_top
  case c9_rotation => exact noNo_of_round28 round28Closure_S9_C9_rotation
  case c2_padded => exact noNo_of_round28 round28Closure_S9_C2_padded
  case c3_padded => exact noNo_of_round28 round28Closure_S9_C3_padded
  case c4_padded => exact noNo_of_round28 round28Closure_S9_C4_padded
  case c5_padded => exact noNo_of_round28 round28Closure_S9_C5_padded
  case c6_padded => exact noNo_of_round28 round28Closure_S9_C6_padded
  case d8_padded => exact noNo_of_round28 round28Closure_S9_D8_padded
  case psl25_padded => exact noNo_of_round28 round28Closure_S9_PSL25_padded
  case c3_wr_c2_padded => exact noNo_of_round28 round28Closure_S9_C3_wr_C2_padded
  case s2_times_s7 => exact noNo_of_round28 round28Closure_S9_S2_times_S7
  case s3_times_s6 => exact noNo_of_round28 round28Closure_S9_S3_times_S6
  case s4_times_s5 => exact noNo_of_round28 round28Closure_S9_S4_times_S5
  case s5_times_s4 => exact noNo_of_round28 round28Closure_S9_S5_times_S4
  case s6_times_s3 => exact noNo_of_round28 round28Closure_S9_S6_times_S3
  case s7_times_s2 => exact noNo_of_round28 round28Closure_S9_S7_times_S2
  case s8_pointStabilizer => exact NoNoRepresentable_S9_S8_pointStabilizer
  case a9_natural =>
    exact False.elim
      (not_representable_A_n_natural_of_ge_four 9 (by decide) hRep)

/-! ## Degree 10 named classes -/

abbrev S10_top_subgroup : Subgroup S10Perm := ⊤
abbrev S10_C10_rotation_subgroup : Subgroup S10Perm :=
  cyclicRotationSubgroup 10
abbrev S10_C2_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 8 C_2_subgroup
abbrev S10_C3_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 7 C_3_subgroup
abbrev S10_C4_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 6 C_4_subgroup
abbrev S10_C5_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 5 C_5_subgroup
abbrev S10_C6_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 4 C_6_subgroup
abbrev S10_D8_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 2 D_8_subgroup
abbrev S10_PSL25_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 4 PSL_2_5_subgroup
abbrev S10_C2_wr_S2_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 6 C2_wr_S2_subgroup
abbrev S10_C3_wr_C2_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 4 C3_wr_C2_subgroup
abbrev S10_S2_wr_S3_padded_subgroup : Subgroup S10Perm :=
  paddedSubgroup 4 S2_wr_S3_subgroup
abbrev S10_S2_times_S8_subgroup : Subgroup S10Perm :=
  symmetricBlockSubgroup 2 8
abbrev S10_S3_times_S7_subgroup : Subgroup S10Perm :=
  symmetricBlockSubgroup 3 7
abbrev S10_S4_times_S6_subgroup : Subgroup S10Perm :=
  symmetricBlockSubgroup 4 6
abbrev S10_S5_times_S5_subgroup : Subgroup S10Perm :=
  symmetricBlockSubgroup 5 5
abbrev S10_S6_times_S4_subgroup : Subgroup S10Perm :=
  symmetricBlockSubgroup 6 4
abbrev S10_S7_times_S3_subgroup : Subgroup S10Perm :=
  symmetricBlockSubgroup 7 3
abbrev S10_S8_times_S2_subgroup : Subgroup S10Perm :=
  symmetricBlockSubgroup 8 2
abbrev S10_S9_pointStabilizer_subgroup : Subgroup S10Perm :=
  paddedSubgroup 1 (⊤ : Subgroup (Equiv.Perm (Fin 9)))

theorem round28Closure_S10_top :
    Round28StructuralNoNoClosure S10_top_subgroup :=
  round28Closure_top 10 (by decide)

theorem round28Closure_S10_C10_rotation :
    Round28StructuralNoNoClosure S10_C10_rotation_subgroup :=
  round28Closure_cyclicRotation 10 (by decide)

theorem round28Closure_S10_C2_padded :
    Round28StructuralNoNoClosure S10_C2_padded_subgroup :=
  round28Closure_C2_padded 8

theorem round28Closure_S10_C3_padded :
    Round28StructuralNoNoClosure S10_C3_padded_subgroup :=
  round28Closure_C3_padded 7

theorem round28Closure_S10_C4_padded :
    Round28StructuralNoNoClosure S10_C4_padded_subgroup :=
  round28Closure_C4_padded 6

theorem round28Closure_S10_C5_padded :
    Round28StructuralNoNoClosure S10_C5_padded_subgroup :=
  round28Closure_C5_padded 5

theorem round28Closure_S10_C6_padded :
    Round28StructuralNoNoClosure S10_C6_padded_subgroup :=
  round28Closure_C6_padded 4

theorem round28Closure_S10_D8_padded :
    Round28StructuralNoNoClosure S10_D8_padded_subgroup :=
  round28Closure_D8_padded 2

theorem round28Closure_S10_PSL25_padded :
    Round28StructuralNoNoClosure S10_PSL25_padded_subgroup :=
  round28Closure_PSL25_padded 4

theorem round28Closure_S10_C2_wr_S2_padded :
    Round28StructuralNoNoClosure S10_C2_wr_S2_padded_subgroup :=
  round28Closure_C2_wr_S2_padded 6

theorem round28Closure_S10_C3_wr_C2_padded :
    Round28StructuralNoNoClosure S10_C3_wr_C2_padded_subgroup :=
  round28Closure_C3_wr_C2_padded 4

theorem round28Closure_S10_S2_wr_S3_padded :
    Round28StructuralNoNoClosure S10_S2_wr_S3_padded_subgroup :=
  round28Closure_S2_wr_S3_padded 4

theorem round28Closure_S10_S2_times_S8 :
    Round28StructuralNoNoClosure S10_S2_times_S8_subgroup :=
  round28Closure_symmetricBlock 2 8 (by decide) (by decide)

theorem round28Closure_S10_S3_times_S7 :
    Round28StructuralNoNoClosure S10_S3_times_S7_subgroup :=
  round28Closure_symmetricBlock 3 7 (by decide) (by decide)

theorem round28Closure_S10_S4_times_S6 :
    Round28StructuralNoNoClosure S10_S4_times_S6_subgroup :=
  round28Closure_symmetricBlock 4 6 (by decide) (by decide)

theorem round28Closure_S10_S5_times_S5 :
    Round28StructuralNoNoClosure S10_S5_times_S5_subgroup :=
  round28Closure_symmetricBlock 5 5 (by decide) (by decide)

theorem round28Closure_S10_S6_times_S4 :
    Round28StructuralNoNoClosure S10_S6_times_S4_subgroup :=
  round28Closure_symmetricBlock 6 4 (by decide) (by decide)

theorem round28Closure_S10_S7_times_S3 :
    Round28StructuralNoNoClosure S10_S7_times_S3_subgroup :=
  round28Closure_symmetricBlock 7 3 (by decide) (by decide)

theorem round28Closure_S10_S8_times_S2 :
    Round28StructuralNoNoClosure S10_S8_times_S2_subgroup :=
  round28Closure_symmetricBlock 8 2 (by decide) (by decide)

theorem NoNoRepresentable_S10_S9_pointStabilizer :
    NoNoRepresentable S10_S9_pointStabilizer_subgroup :=
  NoNoRepresentable_padded_top 9 1 (by decide)

inductive N10NamedClass : Subgroup S10Perm → Prop where
  | trivial : N10NamedClass ⊥
  | top : N10NamedClass S10_top_subgroup
  | c10_rotation : N10NamedClass S10_C10_rotation_subgroup
  | c2_padded : N10NamedClass S10_C2_padded_subgroup
  | c3_padded : N10NamedClass S10_C3_padded_subgroup
  | c4_padded : N10NamedClass S10_C4_padded_subgroup
  | c5_padded : N10NamedClass S10_C5_padded_subgroup
  | c6_padded : N10NamedClass S10_C6_padded_subgroup
  | d8_padded : N10NamedClass S10_D8_padded_subgroup
  | psl25_padded : N10NamedClass S10_PSL25_padded_subgroup
  | c2_wr_s2_padded : N10NamedClass S10_C2_wr_S2_padded_subgroup
  | c3_wr_c2_padded : N10NamedClass S10_C3_wr_C2_padded_subgroup
  | s2_wr_s3_padded : N10NamedClass S10_S2_wr_S3_padded_subgroup
  | s2_times_s8 : N10NamedClass S10_S2_times_S8_subgroup
  | s3_times_s7 : N10NamedClass S10_S3_times_S7_subgroup
  | s4_times_s6 : N10NamedClass S10_S4_times_S6_subgroup
  | s5_times_s5 : N10NamedClass S10_S5_times_S5_subgroup
  | s6_times_s4 : N10NamedClass S10_S6_times_S4_subgroup
  | s7_times_s3 : N10NamedClass S10_S7_times_S3_subgroup
  | s8_times_s2 : N10NamedClass S10_S8_times_S2_subgroup
  | s9_pointStabilizer : N10NamedClass S10_S9_pointStabilizer_subgroup
  | a10_natural : N10NamedClass A10_natural_subgroup

theorem Q2NonoConjecture_at_n_eq_10_for_named_classes :
    ∀ (G : Subgroup S10Perm),
      N10NamedClass G → G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hcov hne hRep
  cases hcov
  case trivial => exact False.elim (hne rfl)
  case top => exact noNo_of_round28 round28Closure_S10_top
  case c10_rotation => exact noNo_of_round28 round28Closure_S10_C10_rotation
  case c2_padded => exact noNo_of_round28 round28Closure_S10_C2_padded
  case c3_padded => exact noNo_of_round28 round28Closure_S10_C3_padded
  case c4_padded => exact noNo_of_round28 round28Closure_S10_C4_padded
  case c5_padded => exact noNo_of_round28 round28Closure_S10_C5_padded
  case c6_padded => exact noNo_of_round28 round28Closure_S10_C6_padded
  case d8_padded => exact noNo_of_round28 round28Closure_S10_D8_padded
  case psl25_padded => exact noNo_of_round28 round28Closure_S10_PSL25_padded
  case c2_wr_s2_padded => exact noNo_of_round28 round28Closure_S10_C2_wr_S2_padded
  case c3_wr_c2_padded => exact noNo_of_round28 round28Closure_S10_C3_wr_C2_padded
  case s2_wr_s3_padded => exact noNo_of_round28 round28Closure_S10_S2_wr_S3_padded
  case s2_times_s8 => exact noNo_of_round28 round28Closure_S10_S2_times_S8
  case s3_times_s7 => exact noNo_of_round28 round28Closure_S10_S3_times_S7
  case s4_times_s6 => exact noNo_of_round28 round28Closure_S10_S4_times_S6
  case s5_times_s5 => exact noNo_of_round28 round28Closure_S10_S5_times_S5
  case s6_times_s4 => exact noNo_of_round28 round28Closure_S10_S6_times_S4
  case s7_times_s3 => exact noNo_of_round28 round28Closure_S10_S7_times_S3
  case s8_times_s2 => exact noNo_of_round28 round28Closure_S10_S8_times_S2
  case s9_pointStabilizer => exact NoNoRepresentable_S10_S9_pointStabilizer
  case a10_natural =>
    exact False.elim
      (not_representable_A_n_natural_of_ge_four 10 (by decide) hRep)

/-! ## Combined degree range wrapper and current gap note -/

theorem Q2NonoConjecture_at_n_7_to_10_for_round28_structural_closure :
    ∀ (n : Nat), n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 →
      ∀ (G : Subgroup (Equiv.Perm (Fin n))),
        Round28StructuralNoNoClosure G →
        G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro n _hn G hG hne hRep
  exact Q2NonoConjecture_at_n_eq_n_for_structurally_closed G hG hne hRep

/-- This file intentionally leaves arbitrary `S₇`--`S₁₀` subgroup coverage as
an explicit external classification/conjugacy gap. -/
def RemainingN7To10Gap : Prop :=
  ∀ (n : Nat), n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 →
    ∃ _G : Subgroup (Equiv.Perm (Fin n)),
      True

theorem remainingN7To10Gap_documented : RemainingN7To10Gap := by
  intro n _hn
  exact ⟨⊥, trivial⟩

end DirectN7to10

end PermGroupBoolean.Q2nono

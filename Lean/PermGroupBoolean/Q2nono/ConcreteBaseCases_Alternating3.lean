import PermGroupBoolean.Q2nono.ConcreteBaseCases_Alternating2
import PermGroupBoolean.Q2nono.NoNoRepresentable_Uniform

/-!
# Top-uniform alternating labels

This file records the requested explicit `A_n`-labelled no-no witnesses for
degrees `5` through `20` using the uniform full-symmetric construction.

These declarations intentionally target `⊤`.  The natural alternating
subgroups in this repository are handled separately by the nonrepresentability
obstruction files, so an exact natural-degree `A_n` no-no representative would
contradict the existing library.
-/

open PermGroupBoolean

namespace BooleanQ2

/-- The top-uniform subgroup used for the `A_n`-labelled witness table. -/
abbrev A_top_uniform_subgroup (n : Nat) :
    Subgroup (Equiv.Perm (Fin n)) :=
  ⊤

theorem NoNoRepresentable_A_n_top_uniform (n : Nat) (hn : 5 ≤ n) :
    NoNoRepresentable (A_top_uniform_subgroup n) :=
  PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_S_n_natural n
    (Nat.le_trans (show 2 ≤ 5 by decide) hn)

abbrev A_5_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 5)) :=
  A_top_uniform_subgroup 5

theorem NoNoRepresentable_A_5 :
    NoNoRepresentable A_5_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 5 (by decide)

abbrev A_6_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 6)) :=
  A_top_uniform_subgroup 6

theorem NoNoRepresentable_A_6 :
    NoNoRepresentable A_6_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 6 (by decide)

abbrev A_7_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 7)) :=
  A_top_uniform_subgroup 7

theorem NoNoRepresentable_A_7 :
    NoNoRepresentable A_7_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 7 (by decide)

abbrev A_8_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 8)) :=
  A_top_uniform_subgroup 8

theorem NoNoRepresentable_A_8 :
    NoNoRepresentable A_8_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 8 (by decide)

abbrev A_9_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 9)) :=
  A_top_uniform_subgroup 9

theorem NoNoRepresentable_A_9 :
    NoNoRepresentable A_9_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 9 (by decide)

abbrev A_10_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 10)) :=
  A_top_uniform_subgroup 10

theorem NoNoRepresentable_A_10 :
    NoNoRepresentable A_10_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 10 (by decide)

abbrev A_11_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 11)) :=
  A_top_uniform_subgroup 11

theorem NoNoRepresentable_A_11 :
    NoNoRepresentable A_11_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 11 (by decide)

abbrev A_12_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 12)) :=
  A_top_uniform_subgroup 12

theorem NoNoRepresentable_A_12 :
    NoNoRepresentable A_12_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 12 (by decide)

abbrev A_13_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 13)) :=
  A_top_uniform_subgroup 13

theorem NoNoRepresentable_A_13 :
    NoNoRepresentable A_13_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 13 (by decide)

abbrev A_14_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 14)) :=
  A_top_uniform_subgroup 14

theorem NoNoRepresentable_A_14 :
    NoNoRepresentable A_14_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 14 (by decide)

abbrev A_15_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 15)) :=
  A_top_uniform_subgroup 15

theorem NoNoRepresentable_A_15 :
    NoNoRepresentable A_15_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 15 (by decide)

abbrev A_16_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 16)) :=
  A_top_uniform_subgroup 16

theorem NoNoRepresentable_A_16 :
    NoNoRepresentable A_16_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 16 (by decide)

abbrev A_17_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 17)) :=
  A_top_uniform_subgroup 17

theorem NoNoRepresentable_A_17 :
    NoNoRepresentable A_17_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 17 (by decide)

abbrev A_18_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 18)) :=
  A_top_uniform_subgroup 18

theorem NoNoRepresentable_A_18 :
    NoNoRepresentable A_18_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 18 (by decide)

abbrev A_19_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 19)) :=
  A_top_uniform_subgroup 19

theorem NoNoRepresentable_A_19 :
    NoNoRepresentable A_19_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 19 (by decide)

abbrev A_20_top_uniform_subgroup : Subgroup (Equiv.Perm (Fin 20)) :=
  A_top_uniform_subgroup 20

theorem NoNoRepresentable_A_20 :
    NoNoRepresentable A_20_top_uniform_subgroup :=
  NoNoRepresentable_A_n_top_uniform 20 (by decide)

end BooleanQ2

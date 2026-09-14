import PermGroupBoolean.Q2nono.Q2NonoDirect_n5
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic

set_option linter.unusedTactic false

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace S5SubgroupClassifier

/-!
# Subgroup enumeration infrastructure for `S₅`

This file provides the reusable data layer requested after round 23a:

* named concrete permutations of `S₅`;
* all 156 concrete subgroup carriers from the round-22c artifact;
* an executable carrier enumeration with cardinality `156`;
* a finite witness type `S5GroupWitness = Fin 156` for future case splits;
* closure exactness and injectivity for the witness-to-subgroup map;
* explicit wiring for `DecidableEq (Subgroup S5Perm)` and Mathlib's generic
  noncomputable `Fintype (Subgroup S5Perm)`.

It deliberately stops short of the full arbitrary-subgroup surjectivity proof.
The previous 156-leaf classifier exceeded the build budget, and a compact
closure-based audit was still too slow in this round.  This is the documented
fallback: enumeration plus finite witness infrastructure and carrier exactness,
without surjectivity over all `Subgroup S5Perm`.
-/

/-! ## The 120 concrete permutations of `S₅` -/

def s5p01234 : S5Perm :=
  1

def s5p01243 : S5Perm :=
  Equiv.swap (3 : Fin 5) 4

def s5p01324 : S5Perm :=
  Equiv.swap (2 : Fin 5) 3

def s5p01342 : S5Perm :=
  (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p01423 : S5Perm :=
  (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p01432 : S5Perm :=
  Equiv.swap (2 : Fin 5) 4

def s5p02134 : S5Perm :=
  Equiv.swap (1 : Fin 5) 2

def s5p02143 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4)

def s5p02314 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3)

def s5p02341 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p02413 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p02431 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4)

def s5p03124 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3)

def s5p03142 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p03214 : S5Perm :=
  Equiv.swap (1 : Fin 5) 3

def s5p03241 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p03412 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4)

def s5p03421 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p04123 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p04132 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4)

def s5p04213 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p04231 : S5Perm :=
  Equiv.swap (1 : Fin 5) 4

def s5p04312 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p04321 : S5Perm :=
  (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)

def s5p10234 : S5Perm :=
  Equiv.swap (0 : Fin 5) 1

def s5p10243 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (3 : Fin 5) 4)

def s5p10324 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3)

def s5p10342 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p10423 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p10432 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 4)

def s5p12034 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2)

def s5p12043 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4)

def s5p12304 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3)

def s5p12340 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p12403 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p12430 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4)

def s5p13024 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3)

def s5p13042 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p13204 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3)

def s5p13240 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p13402 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4)

def s5p13420 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p14023 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p14032 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4)

def s5p14203 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p14230 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4)

def s5p14302 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p14320 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)

def s5p20134 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 2)

def s5p20143 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4)

def s5p20314 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3)

def s5p20341 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p20413 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p20431 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4)

def s5p21034 : S5Perm :=
  Equiv.swap (0 : Fin 5) 2

def s5p21043 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4)

def s5p21304 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3)

def s5p21340 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p21403 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p21430 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4)

def s5p23014 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3)

def s5p23041 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p23104 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3)

def s5p23140 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p23401 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p23410 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4)

def s5p24013 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p24031 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 4)

def s5p24103 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p24130 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4)

def s5p24301 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)

def s5p24310 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p30124 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3)

def s5p30142 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p30214 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 3)

def s5p30241 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p30412 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4)

def s5p30421 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p31024 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3)

def s5p31042 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p31204 : S5Perm :=
  Equiv.swap (0 : Fin 5) 3

def s5p31240 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p31402 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4)

def s5p31420 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p32014 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3)

def s5p32041 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p32104 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2)

def s5p32140 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4)

def s5p32401 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4)

def s5p32410 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p34012 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p34021 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)

def s5p34102 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4)

def s5p34120 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p34201 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4)

def s5p34210 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p40123 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p40132 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4)

def s5p40213 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p40231 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 4)

def s5p40312 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p40321 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)

def s5p41023 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p41032 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 4)

def s5p41203 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p41230 : S5Perm :=
  Equiv.swap (0 : Fin 5) 4

def s5p41302 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p41320 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)

def s5p42013 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p42031 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4)

def s5p42103 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4)

def s5p42130 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2)

def s5p42301 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p42310 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3)

def s5p43012 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4)

def s5p43021 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (3 : Fin 5) 4)

def s5p43102 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p43120 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (2 : Fin 5) 3)

def s5p43201 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4)

def s5p43210 : S5Perm :=
  (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3)

/-! ## The 156 concrete subgroup carriers of `S₅` -/

def S5_subgroup_000_list : List S5Perm :=
  [s5p01234]

def S5_subgroup_000_set : Finset S5Perm :=
  S5_subgroup_000_list.toFinset

def S5_subgroup_001_list : List S5Perm :=
  [s5p01234, s5p01243]

def S5_subgroup_001_set : Finset S5Perm :=
  S5_subgroup_001_list.toFinset

def S5_subgroup_002_list : List S5Perm :=
  [s5p01234, s5p01324]

def S5_subgroup_002_set : Finset S5Perm :=
  S5_subgroup_002_list.toFinset

def S5_subgroup_003_list : List S5Perm :=
  [s5p01234, s5p01432]

def S5_subgroup_003_set : Finset S5Perm :=
  S5_subgroup_003_list.toFinset

def S5_subgroup_004_list : List S5Perm :=
  [s5p01234, s5p02134]

def S5_subgroup_004_set : Finset S5Perm :=
  S5_subgroup_004_list.toFinset

def S5_subgroup_005_list : List S5Perm :=
  [s5p01234, s5p02143]

def S5_subgroup_005_set : Finset S5Perm :=
  S5_subgroup_005_list.toFinset

def S5_subgroup_006_list : List S5Perm :=
  [s5p01234, s5p03214]

def S5_subgroup_006_set : Finset S5Perm :=
  S5_subgroup_006_list.toFinset

def S5_subgroup_007_list : List S5Perm :=
  [s5p01234, s5p03412]

def S5_subgroup_007_set : Finset S5Perm :=
  S5_subgroup_007_list.toFinset

def S5_subgroup_008_list : List S5Perm :=
  [s5p01234, s5p04231]

def S5_subgroup_008_set : Finset S5Perm :=
  S5_subgroup_008_list.toFinset

def S5_subgroup_009_list : List S5Perm :=
  [s5p01234, s5p04321]

def S5_subgroup_009_set : Finset S5Perm :=
  S5_subgroup_009_list.toFinset

def S5_subgroup_010_list : List S5Perm :=
  [s5p01234, s5p10234]

def S5_subgroup_010_set : Finset S5Perm :=
  S5_subgroup_010_list.toFinset

def S5_subgroup_011_list : List S5Perm :=
  [s5p01234, s5p10243]

def S5_subgroup_011_set : Finset S5Perm :=
  S5_subgroup_011_list.toFinset

def S5_subgroup_012_list : List S5Perm :=
  [s5p01234, s5p10324]

def S5_subgroup_012_set : Finset S5Perm :=
  S5_subgroup_012_list.toFinset

def S5_subgroup_013_list : List S5Perm :=
  [s5p01234, s5p10432]

def S5_subgroup_013_set : Finset S5Perm :=
  S5_subgroup_013_list.toFinset

def S5_subgroup_014_list : List S5Perm :=
  [s5p01234, s5p21034]

def S5_subgroup_014_set : Finset S5Perm :=
  S5_subgroup_014_list.toFinset

def S5_subgroup_015_list : List S5Perm :=
  [s5p01234, s5p21043]

def S5_subgroup_015_set : Finset S5Perm :=
  S5_subgroup_015_list.toFinset

def S5_subgroup_016_list : List S5Perm :=
  [s5p01234, s5p23014]

def S5_subgroup_016_set : Finset S5Perm :=
  S5_subgroup_016_list.toFinset

def S5_subgroup_017_list : List S5Perm :=
  [s5p01234, s5p24031]

def S5_subgroup_017_set : Finset S5Perm :=
  S5_subgroup_017_list.toFinset

def S5_subgroup_018_list : List S5Perm :=
  [s5p01234, s5p31204]

def S5_subgroup_018_set : Finset S5Perm :=
  S5_subgroup_018_list.toFinset

def S5_subgroup_019_list : List S5Perm :=
  [s5p01234, s5p31402]

def S5_subgroup_019_set : Finset S5Perm :=
  S5_subgroup_019_list.toFinset

def S5_subgroup_020_list : List S5Perm :=
  [s5p01234, s5p32104]

def S5_subgroup_020_set : Finset S5Perm :=
  S5_subgroup_020_list.toFinset

def S5_subgroup_021_list : List S5Perm :=
  [s5p01234, s5p34201]

def S5_subgroup_021_set : Finset S5Perm :=
  S5_subgroup_021_list.toFinset

def S5_subgroup_022_list : List S5Perm :=
  [s5p01234, s5p41230]

def S5_subgroup_022_set : Finset S5Perm :=
  S5_subgroup_022_list.toFinset

def S5_subgroup_023_list : List S5Perm :=
  [s5p01234, s5p41320]

def S5_subgroup_023_set : Finset S5Perm :=
  S5_subgroup_023_list.toFinset

def S5_subgroup_024_list : List S5Perm :=
  [s5p01234, s5p42130]

def S5_subgroup_024_set : Finset S5Perm :=
  S5_subgroup_024_list.toFinset

def S5_subgroup_025_list : List S5Perm :=
  [s5p01234, s5p43210]

def S5_subgroup_025_set : Finset S5Perm :=
  S5_subgroup_025_list.toFinset

def S5_subgroup_026_list : List S5Perm :=
  [s5p01234, s5p01342, s5p01423]

def S5_subgroup_026_set : Finset S5Perm :=
  S5_subgroup_026_list.toFinset

def S5_subgroup_027_list : List S5Perm :=
  [s5p01234, s5p02314, s5p03124]

def S5_subgroup_027_set : Finset S5Perm :=
  S5_subgroup_027_list.toFinset

def S5_subgroup_028_list : List S5Perm :=
  [s5p01234, s5p02431, s5p04132]

def S5_subgroup_028_set : Finset S5Perm :=
  S5_subgroup_028_list.toFinset

def S5_subgroup_029_list : List S5Perm :=
  [s5p01234, s5p03241, s5p04213]

def S5_subgroup_029_set : Finset S5Perm :=
  S5_subgroup_029_list.toFinset

def S5_subgroup_030_list : List S5Perm :=
  [s5p01234, s5p12034, s5p20134]

def S5_subgroup_030_set : Finset S5Perm :=
  S5_subgroup_030_list.toFinset

def S5_subgroup_031_list : List S5Perm :=
  [s5p01234, s5p13204, s5p30214]

def S5_subgroup_031_set : Finset S5Perm :=
  S5_subgroup_031_list.toFinset

def S5_subgroup_032_list : List S5Perm :=
  [s5p01234, s5p21304, s5p31024]

def S5_subgroup_032_set : Finset S5Perm :=
  S5_subgroup_032_list.toFinset

def S5_subgroup_033_list : List S5Perm :=
  [s5p01234, s5p14230, s5p40231]

def S5_subgroup_033_set : Finset S5Perm :=
  S5_subgroup_033_list.toFinset

def S5_subgroup_034_list : List S5Perm :=
  [s5p01234, s5p21430, s5p41032]

def S5_subgroup_034_set : Finset S5Perm :=
  S5_subgroup_034_list.toFinset

def S5_subgroup_035_list : List S5Perm :=
  [s5p01234, s5p31240, s5p41203]

def S5_subgroup_035_set : Finset S5Perm :=
  S5_subgroup_035_list.toFinset

def S5_subgroup_036_list : List S5Perm :=
  [s5p01234, s5p01243, s5p02134, s5p02143]

def S5_subgroup_036_set : Finset S5Perm :=
  S5_subgroup_036_list.toFinset

def S5_subgroup_037_list : List S5Perm :=
  [s5p01234, s5p01432, s5p03214, s5p03412]

def S5_subgroup_037_set : Finset S5Perm :=
  S5_subgroup_037_list.toFinset

def S5_subgroup_038_list : List S5Perm :=
  [s5p01234, s5p02341, s5p03412, s5p04123]

def S5_subgroup_038_set : Finset S5Perm :=
  S5_subgroup_038_list.toFinset

def S5_subgroup_039_list : List S5Perm :=
  [s5p01234, s5p02143, s5p03421, s5p04312]

def S5_subgroup_039_set : Finset S5Perm :=
  S5_subgroup_039_list.toFinset

def S5_subgroup_040_list : List S5Perm :=
  [s5p01234, s5p02413, s5p03142, s5p04321]

def S5_subgroup_040_set : Finset S5Perm :=
  S5_subgroup_040_list.toFinset

def S5_subgroup_041_list : List S5Perm :=
  [s5p01234, s5p02143, s5p03412, s5p04321]

def S5_subgroup_041_set : Finset S5Perm :=
  S5_subgroup_041_list.toFinset

def S5_subgroup_042_list : List S5Perm :=
  [s5p01234, s5p01324, s5p04231, s5p04321]

def S5_subgroup_042_set : Finset S5Perm :=
  S5_subgroup_042_list.toFinset

def S5_subgroup_043_list : List S5Perm :=
  [s5p01234, s5p01243, s5p10234, s5p10243]

def S5_subgroup_043_set : Finset S5Perm :=
  S5_subgroup_043_list.toFinset

def S5_subgroup_044_list : List S5Perm :=
  [s5p01234, s5p01324, s5p10234, s5p10324]

def S5_subgroup_044_set : Finset S5Perm :=
  S5_subgroup_044_list.toFinset

def S5_subgroup_045_list : List S5Perm :=
  [s5p01234, s5p01432, s5p10234, s5p10432]

def S5_subgroup_045_set : Finset S5Perm :=
  S5_subgroup_045_list.toFinset

def S5_subgroup_046_list : List S5Perm :=
  [s5p01234, s5p01243, s5p21034, s5p21043]

def S5_subgroup_046_set : Finset S5Perm :=
  S5_subgroup_046_list.toFinset

def S5_subgroup_047_list : List S5Perm :=
  [s5p01234, s5p03214, s5p21034, s5p23014]

def S5_subgroup_047_set : Finset S5Perm :=
  S5_subgroup_047_list.toFinset

def S5_subgroup_048_list : List S5Perm :=
  [s5p01234, s5p04231, s5p21034, s5p24031]

def S5_subgroup_048_set : Finset S5Perm :=
  S5_subgroup_048_list.toFinset

def S5_subgroup_049_list : List S5Perm :=
  [s5p01234, s5p12304, s5p23014, s5p30124]

def S5_subgroup_049_set : Finset S5Perm :=
  S5_subgroup_049_list.toFinset

def S5_subgroup_050_list : List S5Perm :=
  [s5p01234, s5p01432, s5p31204, s5p31402]

def S5_subgroup_050_set : Finset S5Perm :=
  S5_subgroup_050_list.toFinset

def S5_subgroup_051_list : List S5Perm :=
  [s5p01234, s5p10324, s5p23104, s5p32014]

def S5_subgroup_051_set : Finset S5Perm :=
  S5_subgroup_051_list.toFinset

def S5_subgroup_052_list : List S5Perm :=
  [s5p01234, s5p13024, s5p20314, s5p32104]

def S5_subgroup_052_set : Finset S5Perm :=
  S5_subgroup_052_list.toFinset

def S5_subgroup_053_list : List S5Perm :=
  [s5p01234, s5p10324, s5p23014, s5p32104]

def S5_subgroup_053_set : Finset S5Perm :=
  S5_subgroup_053_list.toFinset

def S5_subgroup_054_list : List S5Perm :=
  [s5p01234, s5p02134, s5p31204, s5p32104]

def S5_subgroup_054_set : Finset S5Perm :=
  S5_subgroup_054_list.toFinset

def S5_subgroup_055_list : List S5Perm :=
  [s5p01234, s5p04231, s5p31204, s5p34201]

def S5_subgroup_055_set : Finset S5Perm :=
  S5_subgroup_055_list.toFinset

def S5_subgroup_056_list : List S5Perm :=
  [s5p01234, s5p12430, s5p24031, s5p40132]

def S5_subgroup_056_set : Finset S5Perm :=
  S5_subgroup_056_list.toFinset

def S5_subgroup_057_list : List S5Perm :=
  [s5p01234, s5p13240, s5p34201, s5p40213]

def S5_subgroup_057_set : Finset S5Perm :=
  S5_subgroup_057_list.toFinset

def S5_subgroup_058_list : List S5Perm :=
  [s5p01234, s5p21340, s5p31402, s5p41023]

def S5_subgroup_058_set : Finset S5Perm :=
  S5_subgroup_058_list.toFinset

def S5_subgroup_059_list : List S5Perm :=
  [s5p01234, s5p21043, s5p31420, s5p41302]

def S5_subgroup_059_set : Finset S5Perm :=
  S5_subgroup_059_list.toFinset

def S5_subgroup_060_list : List S5Perm :=
  [s5p01234, s5p21403, s5p31042, s5p41320]

def S5_subgroup_060_set : Finset S5Perm :=
  S5_subgroup_060_list.toFinset

def S5_subgroup_061_list : List S5Perm :=
  [s5p01234, s5p21043, s5p31402, s5p41320]

def S5_subgroup_061_set : Finset S5Perm :=
  S5_subgroup_061_list.toFinset

def S5_subgroup_062_list : List S5Perm :=
  [s5p01234, s5p01324, s5p41230, s5p41320]

def S5_subgroup_062_set : Finset S5Perm :=
  S5_subgroup_062_list.toFinset

def S5_subgroup_063_list : List S5Perm :=
  [s5p01234, s5p10432, s5p24130, s5p42031]

def S5_subgroup_063_set : Finset S5Perm :=
  S5_subgroup_063_list.toFinset

def S5_subgroup_064_list : List S5Perm :=
  [s5p01234, s5p14032, s5p20431, s5p42130]

def S5_subgroup_064_set : Finset S5Perm :=
  S5_subgroup_064_list.toFinset

def S5_subgroup_065_list : List S5Perm :=
  [s5p01234, s5p10432, s5p24031, s5p42130]

def S5_subgroup_065_set : Finset S5Perm :=
  S5_subgroup_065_list.toFinset

def S5_subgroup_066_list : List S5Perm :=
  [s5p01234, s5p02134, s5p41230, s5p42130]

def S5_subgroup_066_set : Finset S5Perm :=
  S5_subgroup_066_list.toFinset

def S5_subgroup_067_list : List S5Perm :=
  [s5p01234, s5p10243, s5p34210, s5p43201]

def S5_subgroup_067_set : Finset S5Perm :=
  S5_subgroup_067_list.toFinset

def S5_subgroup_068_list : List S5Perm :=
  [s5p01234, s5p14203, s5p30241, s5p43210]

def S5_subgroup_068_set : Finset S5Perm :=
  S5_subgroup_068_list.toFinset

def S5_subgroup_069_list : List S5Perm :=
  [s5p01234, s5p10243, s5p34201, s5p43210]

def S5_subgroup_069_set : Finset S5Perm :=
  S5_subgroup_069_list.toFinset

def S5_subgroup_070_list : List S5Perm :=
  [s5p01234, s5p03214, s5p41230, s5p43210]

def S5_subgroup_070_set : Finset S5Perm :=
  S5_subgroup_070_list.toFinset

def S5_subgroup_071_list : List S5Perm :=
  [s5p01234, s5p12340, s5p23401, s5p34012, s5p40123]

def S5_subgroup_071_set : Finset S5Perm :=
  S5_subgroup_071_list.toFinset

def S5_subgroup_072_list : List S5Perm :=
  [s5p01234, s5p13420, s5p24103, s5p32041, s5p40312]

def S5_subgroup_072_set : Finset S5Perm :=
  S5_subgroup_072_list.toFinset

def S5_subgroup_073_list : List S5Perm :=
  [s5p01234, s5p14302, s5p23140, s5p30421, s5p42013]

def S5_subgroup_073_set : Finset S5Perm :=
  S5_subgroup_073_list.toFinset

def S5_subgroup_074_list : List S5Perm :=
  [s5p01234, s5p13042, s5p20413, s5p34120, s5p42301]

def S5_subgroup_074_set : Finset S5Perm :=
  S5_subgroup_074_list.toFinset

def S5_subgroup_075_list : List S5Perm :=
  [s5p01234, s5p12403, s5p24310, s5p30142, s5p43021]

def S5_subgroup_075_set : Finset S5Perm :=
  S5_subgroup_075_list.toFinset

def S5_subgroup_076_list : List S5Perm :=
  [s5p01234, s5p14023, s5p20341, s5p32410, s5p43102]

def S5_subgroup_076_set : Finset S5Perm :=
  S5_subgroup_076_list.toFinset

def S5_subgroup_077_list : List S5Perm :=
  [s5p01234, s5p01243, s5p01324, s5p01342, s5p01423, s5p01432]

def S5_subgroup_077_set : Finset S5Perm :=
  S5_subgroup_077_list.toFinset

def S5_subgroup_078_list : List S5Perm :=
  [s5p01234, s5p01324, s5p02134, s5p02314, s5p03124, s5p03214]

def S5_subgroup_078_set : Finset S5Perm :=
  S5_subgroup_078_list.toFinset

def S5_subgroup_079_list : List S5Perm :=
  [s5p01234, s5p01432, s5p02134, s5p02431, s5p04132, s5p04231]

def S5_subgroup_079_set : Finset S5Perm :=
  S5_subgroup_079_list.toFinset

def S5_subgroup_080_list : List S5Perm :=
  [s5p01234, s5p01243, s5p03214, s5p03241, s5p04213, s5p04231]

def S5_subgroup_080_set : Finset S5Perm :=
  S5_subgroup_080_list.toFinset

def S5_subgroup_081_list : List S5Perm :=
  [s5p01234, s5p01342, s5p01423, s5p10234, s5p10342, s5p10423]

def S5_subgroup_081_set : Finset S5Perm :=
  S5_subgroup_081_list.toFinset

def S5_subgroup_082_list : List S5Perm :=
  [s5p01234, s5p01342, s5p01423, s5p10243, s5p10324, s5p10432]

def S5_subgroup_082_set : Finset S5Perm :=
  S5_subgroup_082_list.toFinset

def S5_subgroup_083_list : List S5Perm :=
  [s5p01234, s5p01243, s5p12034, s5p12043, s5p20134, s5p20143]

def S5_subgroup_083_set : Finset S5Perm :=
  S5_subgroup_083_list.toFinset

def S5_subgroup_084_list : List S5Perm :=
  [s5p01234, s5p02134, s5p10234, s5p12034, s5p20134, s5p21034]

def S5_subgroup_084_set : Finset S5Perm :=
  S5_subgroup_084_list.toFinset

def S5_subgroup_085_list : List S5Perm :=
  [s5p01234, s5p02143, s5p10243, s5p12034, s5p20134, s5p21043]

def S5_subgroup_085_set : Finset S5Perm :=
  S5_subgroup_085_list.toFinset

def S5_subgroup_086_list : List S5Perm :=
  [s5p01234, s5p03241, s5p04213, s5p21034, s5p23041, s5p24013]

def S5_subgroup_086_set : Finset S5Perm :=
  S5_subgroup_086_list.toFinset

def S5_subgroup_087_list : List S5Perm :=
  [s5p01234, s5p03241, s5p04213, s5p21043, s5p23014, s5p24031]

def S5_subgroup_087_set : Finset S5Perm :=
  S5_subgroup_087_list.toFinset

def S5_subgroup_088_list : List S5Perm :=
  [s5p01234, s5p01432, s5p13204, s5p13402, s5p30214, s5p30412]

def S5_subgroup_088_set : Finset S5Perm :=
  S5_subgroup_088_list.toFinset

def S5_subgroup_089_list : List S5Perm :=
  [s5p01234, s5p03214, s5p10234, s5p13204, s5p30214, s5p31204]

def S5_subgroup_089_set : Finset S5Perm :=
  S5_subgroup_089_list.toFinset

def S5_subgroup_090_list : List S5Perm :=
  [s5p01234, s5p01324, s5p21034, s5p21304, s5p31024, s5p31204]

def S5_subgroup_090_set : Finset S5Perm :=
  S5_subgroup_090_list.toFinset

def S5_subgroup_091_list : List S5Perm :=
  [s5p01234, s5p03412, s5p10432, s5p13204, s5p30214, s5p31402]

def S5_subgroup_091_set : Finset S5Perm :=
  S5_subgroup_091_list.toFinset

def S5_subgroup_092_list : List S5Perm :=
  [s5p01234, s5p04231, s5p21304, s5p24301, s5p31024, s5p34021]

def S5_subgroup_092_set : Finset S5Perm :=
  S5_subgroup_092_list.toFinset

def S5_subgroup_093_list : List S5Perm :=
  [s5p01234, s5p02431, s5p04132, s5p31204, s5p32401, s5p34102]

def S5_subgroup_093_set : Finset S5Perm :=
  S5_subgroup_093_list.toFinset

def S5_subgroup_094_list : List S5Perm :=
  [s5p01234, s5p04321, s5p21304, s5p24031, s5p31024, s5p34201]

def S5_subgroup_094_set : Finset S5Perm :=
  S5_subgroup_094_list.toFinset

def S5_subgroup_095_list : List S5Perm :=
  [s5p01234, s5p02431, s5p04132, s5p31402, s5p32104, s5p34201]

def S5_subgroup_095_set : Finset S5Perm :=
  S5_subgroup_095_list.toFinset

def S5_subgroup_096_list : List S5Perm :=
  [s5p01234, s5p01324, s5p14230, s5p14320, s5p40231, s5p40321]

def S5_subgroup_096_set : Finset S5Perm :=
  S5_subgroup_096_list.toFinset

def S5_subgroup_097_list : List S5Perm :=
  [s5p01234, s5p04231, s5p10234, s5p14230, s5p40231, s5p41230]

def S5_subgroup_097_set : Finset S5Perm :=
  S5_subgroup_097_list.toFinset

def S5_subgroup_098_list : List S5Perm :=
  [s5p01234, s5p01432, s5p21034, s5p21430, s5p41032, s5p41230]

def S5_subgroup_098_set : Finset S5Perm :=
  S5_subgroup_098_list.toFinset

def S5_subgroup_099_list : List S5Perm :=
  [s5p01234, s5p01243, s5p31204, s5p31240, s5p41203, s5p41230]

def S5_subgroup_099_set : Finset S5Perm :=
  S5_subgroup_099_list.toFinset

def S5_subgroup_100_list : List S5Perm :=
  [s5p01234, s5p04321, s5p10324, s5p14230, s5p40231, s5p41320]

def S5_subgroup_100_set : Finset S5Perm :=
  S5_subgroup_100_list.toFinset

def S5_subgroup_101_list : List S5Perm :=
  [s5p01234, s5p02134, s5p31240, s5p32140, s5p41203, s5p42103]

def S5_subgroup_101_set : Finset S5Perm :=
  S5_subgroup_101_list.toFinset

def S5_subgroup_102_list : List S5Perm :=
  [s5p01234, s5p02143, s5p31240, s5p32104, s5p41203, s5p42130]

def S5_subgroup_102_set : Finset S5Perm :=
  S5_subgroup_102_list.toFinset

def S5_subgroup_103_list : List S5Perm :=
  [s5p01234, s5p03214, s5p21430, s5p23410, s5p41032, s5p43012]

def S5_subgroup_103_set : Finset S5Perm :=
  S5_subgroup_103_list.toFinset

def S5_subgroup_104_list : List S5Perm :=
  [s5p01234, s5p02314, s5p03124, s5p41230, s5p42310, s5p43120]

def S5_subgroup_104_set : Finset S5Perm :=
  S5_subgroup_104_list.toFinset

def S5_subgroup_105_list : List S5Perm :=
  [s5p01234, s5p03412, s5p21430, s5p23014, s5p41032, s5p43210]

def S5_subgroup_105_set : Finset S5Perm :=
  S5_subgroup_105_list.toFinset

def S5_subgroup_106_list : List S5Perm :=
  [s5p01234, s5p02314, s5p03124, s5p41320, s5p42130, s5p43210]

def S5_subgroup_106_set : Finset S5Perm :=
  S5_subgroup_106_list.toFinset

def S5_subgroup_107_list : List S5Perm :=
  [s5p01234, s5p01432, s5p02143, s5p02341, s5p03214, s5p03412, s5p04123, s5p04321]

def S5_subgroup_107_set : Finset S5Perm :=
  S5_subgroup_107_list.toFinset

def S5_subgroup_108_list : List S5Perm :=
  [s5p01234, s5p01324, s5p02143, s5p02413, s5p03142, s5p03412, s5p04231, s5p04321]

def S5_subgroup_108_set : Finset S5Perm :=
  S5_subgroup_108_list.toFinset

def S5_subgroup_109_list : List S5Perm :=
  [s5p01234, s5p01243, s5p02134, s5p02143, s5p03412, s5p03421, s5p04312, s5p04321]

def S5_subgroup_109_set : Finset S5Perm :=
  S5_subgroup_109_list.toFinset

def S5_subgroup_110_list : List S5Perm :=
  [s5p01234, s5p03214, s5p10324, s5p12304, s5p21034, s5p23014, s5p30124, s5p32104]

def S5_subgroup_110_set : Finset S5Perm :=
  S5_subgroup_110_list.toFinset

def S5_subgroup_111_list : List S5Perm :=
  [s5p01234, s5p02134, s5p10324, s5p13024, s5p20314, s5p23014, s5p31204, s5p32104]

def S5_subgroup_111_set : Finset S5Perm :=
  S5_subgroup_111_list.toFinset

def S5_subgroup_112_list : List S5Perm :=
  [s5p01234, s5p01324, s5p10234, s5p10324, s5p23014, s5p23104, s5p32014, s5p32104]

def S5_subgroup_112_set : Finset S5Perm :=
  S5_subgroup_112_list.toFinset

def S5_subgroup_113_list : List S5Perm :=
  [s5p01234, s5p01432, s5p21043, s5p21340, s5p31204, s5p31402, s5p41023, s5p41320]

def S5_subgroup_113_set : Finset S5Perm :=
  S5_subgroup_113_list.toFinset

def S5_subgroup_114_list : List S5Perm :=
  [s5p01234, s5p01324, s5p21043, s5p21403, s5p31042, s5p31402, s5p41230, s5p41320]

def S5_subgroup_114_set : Finset S5Perm :=
  S5_subgroup_114_list.toFinset

def S5_subgroup_115_list : List S5Perm :=
  [s5p01234, s5p01243, s5p21034, s5p21043, s5p31402, s5p31420, s5p41302, s5p41320]

def S5_subgroup_115_set : Finset S5Perm :=
  S5_subgroup_115_list.toFinset

def S5_subgroup_116_list : List S5Perm :=
  [s5p01234, s5p04231, s5p10432, s5p12430, s5p21034, s5p24031, s5p40132, s5p42130]

def S5_subgroup_116_set : Finset S5Perm :=
  S5_subgroup_116_list.toFinset

def S5_subgroup_117_list : List S5Perm :=
  [s5p01234, s5p02134, s5p10432, s5p14032, s5p20431, s5p24031, s5p41230, s5p42130]

def S5_subgroup_117_set : Finset S5Perm :=
  S5_subgroup_117_list.toFinset

def S5_subgroup_118_list : List S5Perm :=
  [s5p01234, s5p01432, s5p10234, s5p10432, s5p24031, s5p24130, s5p42031, s5p42130]

def S5_subgroup_118_set : Finset S5Perm :=
  S5_subgroup_118_list.toFinset

def S5_subgroup_119_list : List S5Perm :=
  [s5p01234, s5p04231, s5p10243, s5p13240, s5p31204, s5p34201, s5p40213, s5p43210]

def S5_subgroup_119_set : Finset S5Perm :=
  S5_subgroup_119_list.toFinset

def S5_subgroup_120_list : List S5Perm :=
  [s5p01234, s5p03214, s5p10243, s5p14203, s5p30241, s5p34201, s5p41230, s5p43210]

def S5_subgroup_120_set : Finset S5Perm :=
  S5_subgroup_120_list.toFinset

def S5_subgroup_121_list : List S5Perm :=
  [s5p01234, s5p01243, s5p10234, s5p10243, s5p34201, s5p34210, s5p43201, s5p43210]

def S5_subgroup_121_set : Finset S5Perm :=
  S5_subgroup_121_list.toFinset

def S5_subgroup_122_list : List S5Perm :=
  [s5p01234, s5p03412, s5p10243, s5p14302, s5p23140, s5p24031, s5p30421, s5p32104,
    s5p41320,  s5p42013]

def S5_subgroup_122_set : Finset S5Perm :=
  S5_subgroup_122_list.toFinset

def S5_subgroup_123_list : List S5Perm :=
  [s5p01234, s5p04321, s5p10243, s5p13420, s5p23014, s5p24103, s5p31402, s5p32041,
    s5p40312,  s5p42130]

def S5_subgroup_123_set : Finset S5Perm :=
  S5_subgroup_123_list.toFinset

def S5_subgroup_124_list : List S5Perm :=
  [s5p01234, s5p03412, s5p10324, s5p12403, s5p21043, s5p24310, s5p30142, s5p34201,
    s5p42130,  s5p43021]

def S5_subgroup_124_set : Finset S5Perm :=
  S5_subgroup_124_list.toFinset

def S5_subgroup_125_list : List S5Perm :=
  [s5p01234, s5p02143, s5p10432, s5p14023, s5p20341, s5p23014, s5p32410, s5p34201,
    s5p41320,  s5p43102]

def S5_subgroup_125_set : Finset S5Perm :=
  S5_subgroup_125_list.toFinset

def S5_subgroup_126_list : List S5Perm :=
  [s5p01234, s5p04321, s5p10432, s5p12340, s5p21043, s5p23401, s5p32104, s5p34012,
    s5p40123,  s5p43210]

def S5_subgroup_126_set : Finset S5Perm :=
  S5_subgroup_126_list.toFinset

def S5_subgroup_127_list : List S5Perm :=
  [s5p01234, s5p02143, s5p10324, s5p13042, s5p20413, s5p24031, s5p31402, s5p34120,
    s5p42301,  s5p43210]

def S5_subgroup_127_set : Finset S5Perm :=
  S5_subgroup_127_list.toFinset

def S5_subgroup_128_list : List S5Perm :=
  [s5p01234, s5p01342, s5p01423, s5p02143, s5p02314, s5p02431, s5p03124, s5p03241,
    s5p03412,  s5p04132, s5p04213, s5p04321]

def S5_subgroup_128_set : Finset S5Perm :=
  S5_subgroup_128_list.toFinset

def S5_subgroup_129_list : List S5Perm :=
  [s5p01234, s5p01243, s5p01324, s5p01342, s5p01423, s5p01432, s5p10234, s5p10243,
    s5p10324,  s5p10342, s5p10423, s5p10432]

def S5_subgroup_129_set : Finset S5Perm :=
  S5_subgroup_129_list.toFinset

def S5_subgroup_130_list : List S5Perm :=
  [s5p01234, s5p01243, s5p02134, s5p02143, s5p10234, s5p10243, s5p12034, s5p12043,
    s5p20134,  s5p20143, s5p21034, s5p21043]

def S5_subgroup_130_set : Finset S5Perm :=
  S5_subgroup_130_list.toFinset

def S5_subgroup_131_list : List S5Perm :=
  [s5p01234, s5p01243, s5p03214, s5p03241, s5p04213, s5p04231, s5p21034, s5p21043,
    s5p23014,  s5p23041, s5p24013, s5p24031]

def S5_subgroup_131_set : Finset S5Perm :=
  S5_subgroup_131_list.toFinset

def S5_subgroup_132_list : List S5Perm :=
  [s5p01234, s5p01432, s5p03214, s5p03412, s5p10234, s5p10432, s5p13204, s5p13402,
    s5p30214,  s5p30412, s5p31204, s5p31402]

def S5_subgroup_132_set : Finset S5Perm :=
  S5_subgroup_132_list.toFinset

def S5_subgroup_133_list : List S5Perm :=
  [s5p01234, s5p02314, s5p03124, s5p10324, s5p12034, s5p13204, s5p20134, s5p21304,
    s5p23014,  s5p30214, s5p31024, s5p32104]

def S5_subgroup_133_set : Finset S5Perm :=
  S5_subgroup_133_list.toFinset

def S5_subgroup_134_list : List S5Perm :=
  [s5p01234, s5p01324, s5p04231, s5p04321, s5p21034, s5p21304, s5p24031, s5p24301,
    s5p31024,  s5p31204, s5p34021, s5p34201]

def S5_subgroup_134_set : Finset S5Perm :=
  S5_subgroup_134_list.toFinset

def S5_subgroup_135_list : List S5Perm :=
  [s5p01234, s5p01432, s5p02134, s5p02431, s5p04132, s5p04231, s5p31204, s5p31402,
    s5p32104,  s5p32401, s5p34102, s5p34201]

def S5_subgroup_135_set : Finset S5Perm :=
  S5_subgroup_135_list.toFinset

def S5_subgroup_136_list : List S5Perm :=
  [s5p01234, s5p01342, s5p01423, s5p21043, s5p21304, s5p21430, s5p31024, s5p31240,
    s5p31402,  s5p41032, s5p41203, s5p41320]

def S5_subgroup_136_set : Finset S5Perm :=
  S5_subgroup_136_list.toFinset

def S5_subgroup_137_list : List S5Perm :=
  [s5p01234, s5p01324, s5p04231, s5p04321, s5p10234, s5p10324, s5p14230, s5p14320,
    s5p40231,  s5p40321, s5p41230, s5p41320]

def S5_subgroup_137_set : Finset S5Perm :=
  S5_subgroup_137_list.toFinset

def S5_subgroup_138_list : List S5Perm :=
  [s5p01234, s5p02431, s5p04132, s5p10432, s5p12034, s5p14230, s5p20134, s5p21430,
    s5p24031,  s5p40231, s5p41032, s5p42130]

def S5_subgroup_138_set : Finset S5Perm :=
  S5_subgroup_138_list.toFinset

def S5_subgroup_139_list : List S5Perm :=
  [s5p01234, s5p01243, s5p02134, s5p02143, s5p31204, s5p31240, s5p32104, s5p32140,
    s5p41203,  s5p41230, s5p42103, s5p42130]

def S5_subgroup_139_set : Finset S5Perm :=
  S5_subgroup_139_list.toFinset

def S5_subgroup_140_list : List S5Perm :=
  [s5p01234, s5p03241, s5p04213, s5p10243, s5p13204, s5p14230, s5p30214, s5p31240,
    s5p34201,  s5p40231, s5p41203, s5p43210]

def S5_subgroup_140_set : Finset S5Perm :=
  S5_subgroup_140_list.toFinset

def S5_subgroup_141_list : List S5Perm :=
  [s5p01234, s5p01432, s5p03214, s5p03412, s5p21034, s5p21430, s5p23014, s5p23410,
    s5p41032,  s5p41230, s5p43012, s5p43210]

def S5_subgroup_141_set : Finset S5Perm :=
  S5_subgroup_141_list.toFinset

def S5_subgroup_142_list : List S5Perm :=
  [s5p01234, s5p01324, s5p02134, s5p02314, s5p03124, s5p03214, s5p41230, s5p41320,
    s5p42130,  s5p42310, s5p43120, s5p43210]

def S5_subgroup_142_set : Finset S5Perm :=
  S5_subgroup_142_list.toFinset

def S5_subgroup_143_list : List S5Perm :=
  [s5p01234, s5p02341, s5p03412, s5p04123, s5p10324, s5p12403, s5p13240, s5p14032,
    s5p20431,  s5p21043, s5p23104, s5p24310, s5p30142, s5p31420, s5p32014, s5p34201,
    s5p40213,  s5p41302, s5p42130, s5p43021]

def S5_subgroup_143_set : Finset S5Perm :=
  S5_subgroup_143_list.toFinset

def S5_subgroup_144_list : List S5Perm :=
  [s5p01234, s5p02143, s5p03421, s5p04312, s5p10432, s5p12304, s5p13240, s5p14023,
    s5p20341,  s5p21403, s5p23014, s5p24130, s5p30124, s5p31042, s5p32410, s5p34201,
    s5p40213,  s5p41320, s5p42031, s5p43102]

def S5_subgroup_144_set : Finset S5Perm :=
  S5_subgroup_144_list.toFinset

def S5_subgroup_145_list : List S5Perm :=
  [s5p01234, s5p02341, s5p03412, s5p04123, s5p10243, s5p12430, s5p13024, s5p14302,
    s5p20314,  s5p21403, s5p23140, s5p24031, s5p30421, s5p31042, s5p32104, s5p34210,
    s5p40132,  s5p41320, s5p42013, s5p43201]

def S5_subgroup_145_set : Finset S5Perm :=
  S5_subgroup_145_list.toFinset

def S5_subgroup_146_list : List S5Perm :=
  [s5p01234, s5p02413, s5p03142, s5p04321, s5p10243, s5p12304, s5p13420, s5p14032,
    s5p20431,  s5p21340, s5p23014, s5p24103, s5p30124, s5p31402, s5p32041, s5p34210,
    s5p40312,  s5p41023, s5p42130, s5p43201]

def S5_subgroup_146_set : Finset S5Perm :=
  S5_subgroup_146_list.toFinset

def S5_subgroup_147_list : List S5Perm :=
  [s5p01234, s5p02413, s5p03142, s5p04321, s5p10432, s5p12340, s5p13024, s5p14203,
    s5p20314,  s5p21043, s5p23401, s5p24130, s5p30241, s5p31420, s5p32104, s5p34012,
    s5p40123,  s5p41302, s5p42031, s5p43210]

def S5_subgroup_147_set : Finset S5Perm :=
  S5_subgroup_147_list.toFinset

def S5_subgroup_148_list : List S5Perm :=
  [s5p01234, s5p02143, s5p03421, s5p04312, s5p10324, s5p12430, s5p13042, s5p14203,
    s5p20413,  s5p21340, s5p23104, s5p24031, s5p30241, s5p31402, s5p32014, s5p34120,
    s5p40132,  s5p41023, s5p42301, s5p43210]

def S5_subgroup_148_set : Finset S5Perm :=
  S5_subgroup_148_list.toFinset

def S5_subgroup_149_list : List S5Perm :=
  [s5p01234, s5p01243, s5p01324, s5p01342, s5p01423, s5p01432, s5p02134, s5p02143,
    s5p02314,  s5p02341, s5p02413, s5p02431, s5p03124, s5p03142, s5p03214, s5p03241,
    s5p03412,  s5p03421, s5p04123, s5p04132, s5p04213, s5p04231, s5p04312, s5p04321]

def S5_subgroup_149_set : Finset S5Perm :=
  S5_subgroup_149_list.toFinset

def S5_subgroup_150_list : List S5Perm :=
  [s5p01234, s5p01324, s5p02134, s5p02314, s5p03124, s5p03214, s5p10234, s5p10324,
    s5p12034,  s5p12304, s5p13024, s5p13204, s5p20134, s5p20314, s5p21034, s5p21304,
    s5p23014,  s5p23104, s5p30124, s5p30214, s5p31024, s5p31204, s5p32014, s5p32104]

def S5_subgroup_150_set : Finset S5Perm :=
  S5_subgroup_150_list.toFinset

def S5_subgroup_151_list : List S5Perm :=
  [s5p01234, s5p01243, s5p01324, s5p01342, s5p01423, s5p01432, s5p21034, s5p21043,
    s5p21304,  s5p21340, s5p21403, s5p21430, s5p31024, s5p31042, s5p31204, s5p31240,
    s5p31402,  s5p31420, s5p41023, s5p41032, s5p41203, s5p41230, s5p41302, s5p41320]

def S5_subgroup_151_set : Finset S5Perm :=
  S5_subgroup_151_list.toFinset

def S5_subgroup_152_list : List S5Perm :=
  [s5p01234, s5p01432, s5p02134, s5p02431, s5p04132, s5p04231, s5p10234, s5p10432,
    s5p12034,  s5p12430, s5p14032, s5p14230, s5p20134, s5p20431, s5p21034, s5p21430,
    s5p24031,  s5p24130, s5p40132, s5p40231, s5p41032, s5p41230, s5p42031, s5p42130]

def S5_subgroup_152_set : Finset S5Perm :=
  S5_subgroup_152_list.toFinset

def S5_subgroup_153_list : List S5Perm :=
  [s5p01234, s5p01243, s5p03214, s5p03241, s5p04213, s5p04231, s5p10234, s5p10243,
    s5p13204,  s5p13240, s5p14203, s5p14230, s5p30214, s5p30241, s5p31204, s5p31240,
    s5p34201,  s5p34210, s5p40213, s5p40231, s5p41203, s5p41230, s5p43201, s5p43210]

def S5_subgroup_153_set : Finset S5Perm :=
  S5_subgroup_153_list.toFinset

def S5_subgroup_154_list : List S5Perm :=
  [s5p01234, s5p01342, s5p01423, s5p02143, s5p02314, s5p02431, s5p03124, s5p03241,
    s5p03412,  s5p04132, s5p04213, s5p04321, s5p10243, s5p10324, s5p10432, s5p12034,
    s5p12340,  s5p12403, s5p13042, s5p13204, s5p13420, s5p14023, s5p14230, s5p14302,
    s5p20134,  s5p20341, s5p20413, s5p21043, s5p21304, s5p21430, s5p23014, s5p23140,
    s5p23401,  s5p24031, s5p24103, s5p24310, s5p30142, s5p30214, s5p30421, s5p31024,
    s5p31240,  s5p31402, s5p32041, s5p32104, s5p32410, s5p34012, s5p34120, s5p34201,
    s5p40123,  s5p40231, s5p40312, s5p41032, s5p41203, s5p41320, s5p42013, s5p42130,
    s5p42301,  s5p43021, s5p43102, s5p43210]

def S5_subgroup_154_set : Finset S5Perm :=
  S5_subgroup_154_list.toFinset

def S5_subgroup_155_list : List S5Perm :=
  [s5p01234, s5p01243, s5p01324, s5p01342, s5p01423, s5p01432, s5p02134, s5p02143,
    s5p02314,  s5p02341, s5p02413, s5p02431, s5p03124, s5p03142, s5p03214, s5p03241,
    s5p03412,  s5p03421, s5p04123, s5p04132, s5p04213, s5p04231, s5p04312, s5p04321,
    s5p10234,  s5p10243, s5p10324, s5p10342, s5p10423, s5p10432, s5p12034, s5p12043,
    s5p12304,  s5p12340, s5p12403, s5p12430, s5p13024, s5p13042, s5p13204, s5p13240,
    s5p13402,  s5p13420, s5p14023, s5p14032, s5p14203, s5p14230, s5p14302, s5p14320,
    s5p20134,  s5p20143, s5p20314, s5p20341, s5p20413, s5p20431, s5p21034, s5p21043,
    s5p21304,  s5p21340, s5p21403, s5p21430, s5p23014, s5p23041, s5p23104, s5p23140,
    s5p23401,  s5p23410, s5p24013, s5p24031, s5p24103, s5p24130, s5p24301, s5p24310,
    s5p30124,  s5p30142, s5p30214, s5p30241, s5p30412, s5p30421, s5p31024, s5p31042,
    s5p31204,  s5p31240, s5p31402, s5p31420, s5p32014, s5p32041, s5p32104, s5p32140,
    s5p32401,  s5p32410, s5p34012, s5p34021, s5p34102, s5p34120, s5p34201, s5p34210,
    s5p40123,  s5p40132, s5p40213, s5p40231, s5p40312, s5p40321, s5p41023, s5p41032,
    s5p41203,  s5p41230, s5p41302, s5p41320, s5p42013, s5p42031, s5p42103, s5p42130,
    s5p42301,  s5p42310, s5p43012, s5p43021, s5p43102, s5p43120, s5p43201, s5p43210]

def S5_subgroup_155_set : Finset S5Perm :=
  S5_subgroup_155_list.toFinset

/-! ## Finite witness table -/

def s5SubgroupCarrierList : List (Finset S5Perm) :=
  [S5_subgroup_000_set, S5_subgroup_001_set, S5_subgroup_002_set, S5_subgroup_003_set,
   S5_subgroup_004_set, S5_subgroup_005_set, S5_subgroup_006_set, S5_subgroup_007_set,
   S5_subgroup_008_set, S5_subgroup_009_set, S5_subgroup_010_set, S5_subgroup_011_set,
   S5_subgroup_012_set, S5_subgroup_013_set, S5_subgroup_014_set, S5_subgroup_015_set,
   S5_subgroup_016_set, S5_subgroup_017_set, S5_subgroup_018_set, S5_subgroup_019_set,
   S5_subgroup_020_set, S5_subgroup_021_set, S5_subgroup_022_set, S5_subgroup_023_set,
   S5_subgroup_024_set, S5_subgroup_025_set, S5_subgroup_026_set, S5_subgroup_027_set,
   S5_subgroup_028_set, S5_subgroup_029_set, S5_subgroup_030_set, S5_subgroup_031_set,
   S5_subgroup_032_set, S5_subgroup_033_set, S5_subgroup_034_set, S5_subgroup_035_set,
   S5_subgroup_036_set, S5_subgroup_037_set, S5_subgroup_038_set, S5_subgroup_039_set,
   S5_subgroup_040_set, S5_subgroup_041_set, S5_subgroup_042_set, S5_subgroup_043_set,
   S5_subgroup_044_set, S5_subgroup_045_set, S5_subgroup_046_set, S5_subgroup_047_set,
   S5_subgroup_048_set, S5_subgroup_049_set, S5_subgroup_050_set, S5_subgroup_051_set,
   S5_subgroup_052_set, S5_subgroup_053_set, S5_subgroup_054_set, S5_subgroup_055_set,
   S5_subgroup_056_set, S5_subgroup_057_set, S5_subgroup_058_set, S5_subgroup_059_set,
   S5_subgroup_060_set, S5_subgroup_061_set, S5_subgroup_062_set, S5_subgroup_063_set,
   S5_subgroup_064_set, S5_subgroup_065_set, S5_subgroup_066_set, S5_subgroup_067_set,
   S5_subgroup_068_set, S5_subgroup_069_set, S5_subgroup_070_set, S5_subgroup_071_set,
   S5_subgroup_072_set, S5_subgroup_073_set, S5_subgroup_074_set, S5_subgroup_075_set,
   S5_subgroup_076_set, S5_subgroup_077_set, S5_subgroup_078_set, S5_subgroup_079_set,
   S5_subgroup_080_set, S5_subgroup_081_set, S5_subgroup_082_set, S5_subgroup_083_set,
   S5_subgroup_084_set, S5_subgroup_085_set, S5_subgroup_086_set, S5_subgroup_087_set,
   S5_subgroup_088_set, S5_subgroup_089_set, S5_subgroup_090_set, S5_subgroup_091_set,
   S5_subgroup_092_set, S5_subgroup_093_set, S5_subgroup_094_set, S5_subgroup_095_set,
   S5_subgroup_096_set, S5_subgroup_097_set, S5_subgroup_098_set, S5_subgroup_099_set,
   S5_subgroup_100_set, S5_subgroup_101_set, S5_subgroup_102_set, S5_subgroup_103_set,
   S5_subgroup_104_set, S5_subgroup_105_set, S5_subgroup_106_set, S5_subgroup_107_set,
   S5_subgroup_108_set, S5_subgroup_109_set, S5_subgroup_110_set, S5_subgroup_111_set,
   S5_subgroup_112_set, S5_subgroup_113_set, S5_subgroup_114_set, S5_subgroup_115_set,
   S5_subgroup_116_set, S5_subgroup_117_set, S5_subgroup_118_set, S5_subgroup_119_set,
   S5_subgroup_120_set, S5_subgroup_121_set, S5_subgroup_122_set, S5_subgroup_123_set,
   S5_subgroup_124_set, S5_subgroup_125_set, S5_subgroup_126_set, S5_subgroup_127_set,
   S5_subgroup_128_set, S5_subgroup_129_set, S5_subgroup_130_set, S5_subgroup_131_set,
   S5_subgroup_132_set, S5_subgroup_133_set, S5_subgroup_134_set, S5_subgroup_135_set,
   S5_subgroup_136_set, S5_subgroup_137_set, S5_subgroup_138_set, S5_subgroup_139_set,
   S5_subgroup_140_set, S5_subgroup_141_set, S5_subgroup_142_set, S5_subgroup_143_set,
   S5_subgroup_144_set, S5_subgroup_145_set, S5_subgroup_146_set, S5_subgroup_147_set,
   S5_subgroup_148_set, S5_subgroup_149_set, S5_subgroup_150_set, S5_subgroup_151_set,
   S5_subgroup_152_set, S5_subgroup_153_set, S5_subgroup_154_set, S5_subgroup_155_set]

def s5SubgroupCarriers : Finset (Finset S5Perm) :=
  s5SubgroupCarrierList.toFinset

theorem s5SubgroupCarrierList_length : s5SubgroupCarrierList.length = 156 := by
  native_decide

theorem s5SubgroupCarriers_card : s5SubgroupCarriers.card = 156 := by
  native_decide

/-- Concrete finite tag type for the 156 carrier table. -/
abbrev S5GroupWitness := Fin 156

theorem s5GroupWitness_card : Fintype.card S5GroupWitness = 156 := by
  simp [S5GroupWitness]

/-- Carrier lookup for future finite case splits. -/
def S5GroupWitness.carrier (w : S5GroupWitness) : Finset S5Perm :=
  s5SubgroupCarrierList.getD w.val S5_subgroup_000_set

/-- The 156 witness carriers are pairwise distinct. -/
theorem s5GroupWitness_carrier_injective :
    Function.Injective S5GroupWitness.carrier := by
  intro w1 w2 h
  native_decide +revert

theorem s5GroupWitness_carrier_ne_of_ne {w1 w2 : S5GroupWitness}
    (h : w1 ≠ w2) : w1.carrier ≠ w2.carrier := by
  intro hcarrier
  exact h (s5GroupWitness_carrier_injective hcarrier)

/-- Subgroup generated by a witness carrier.

The later surjectivity certificate should prove that this closure is exactly
the listed carrier for every witness. -/
def S5GroupWitness.toSubgroup (w : S5GroupWitness) : Subgroup S5Perm :=
  Subgroup.closure (w.carrier : Set S5Perm)

def s5FinsetInvClosed (S : Finset S5Perm) : Prop :=
  ∀ (σ : S5Perm) (_ : σ ∈ S), σ⁻¹ ∈ S

def s5FinsetMulClosed (S : Finset S5Perm) : Prop :=
  ∀ (σ : S5Perm) (_ : σ ∈ S) (τ : S5Perm) (_ : τ ∈ S), σ * τ ∈ S

instance (S : Finset S5Perm) : Decidable (s5FinsetInvClosed S) := by
  unfold s5FinsetInvClosed
  infer_instance

instance (S : Finset S5Perm) : Decidable (s5FinsetMulClosed S) := by
  unfold s5FinsetMulClosed
  infer_instance

theorem s5GroupWitness_carrier_fastSubgroupAudit (w : S5GroupWitness) :
    (1 : S5Perm) ∈ w.carrier ∧
      s5FinsetInvClosed w.carrier ∧
      s5FinsetMulClosed w.carrier := by
  native_decide +revert

def S5GroupWitness.carrierSubgroup (w : S5GroupWitness) : Subgroup S5Perm where
  carrier := {σ : S5Perm | σ ∈ w.carrier}
  one_mem' := by
    exact (s5GroupWitness_carrier_fastSubgroupAudit w).1
  mul_mem' := by
    intro σ τ hσ hτ
    exact (s5GroupWitness_carrier_fastSubgroupAudit w).2.2 σ hσ τ hτ
  inv_mem' := by
    intro σ hσ
    exact (s5GroupWitness_carrier_fastSubgroupAudit w).2.1 σ hσ

theorem s5GroupWitness_toSubgroup_eq_carrierSubgroup (w : S5GroupWitness) :
    S5GroupWitness.toSubgroup w = S5GroupWitness.carrierSubgroup w := by
  dsimp [S5GroupWitness.toSubgroup]
  apply Subgroup.closure_eq_of_le
  · intro σ hσ
    exact hσ
  · intro σ hσ
    exact Subgroup.subset_closure hσ

theorem s5GroupWitness_mem_toSubgroup_iff_carrier (w : S5GroupWitness) (σ : S5Perm) :
    σ ∈ S5GroupWitness.toSubgroup w ↔ σ ∈ w.carrier := by
  rw [s5GroupWitness_toSubgroup_eq_carrierSubgroup w]
  rfl

theorem s5GroupWitness_carrier_closed (w : S5GroupWitness) :
    ∀ σ ∈ S5GroupWitness.toSubgroup w, σ ∈ w.carrier := by
  intro σ hσ
  exact (s5GroupWitness_mem_toSubgroup_iff_carrier w σ).1 hσ

theorem s5GroupWitness_carrier_isSubgroup (w : S5GroupWitness) :
    w.carrier = (S5GroupWitness.toSubgroup w).carrier := by
  ext σ
  exact (s5GroupWitness_mem_toSubgroup_iff_carrier w σ).symm

/-- Once the closure/carrier exactness audit is available, carrier injectivity
immediately gives injectivity of `S5GroupWitness.toSubgroup`. -/
theorem s5GroupWitness_toSubgroup_injective_of_mem_iff_carrier
    (hExact : ∀ (w : S5GroupWitness) (σ : S5Perm),
      σ ∈ S5GroupWitness.toSubgroup w ↔ σ ∈ w.carrier) :
    Function.Injective S5GroupWitness.toSubgroup := by
  intro w1 w2 hsub
  apply s5GroupWitness_carrier_injective
  ext σ
  rw [← hExact w1 σ, ← hExact w2 σ, hsub]

theorem s5GroupWitness_toSubgroup_injective :
    Function.Injective S5GroupWitness.toSubgroup :=
  s5GroupWitness_toSubgroup_injective_of_mem_iff_carrier
    s5GroupWitness_mem_toSubgroup_iff_carrier

/-- Executable predicate for a carrier-shaped subgroup of `S₅`.
The file currently exposes this predicate and the 156-carrier table; the full
surjectivity/uniqueness classifier is intentionally left to a later compact
certificate. -/
def IsS5SubgroupCarrier (S : Finset S5Perm) : Prop :=
  (1 : S5Perm) ∈ S ∧
    (∀ σ : S5Perm, σ ∈ S → σ⁻¹ ∈ S) ∧
    (∀ σ τ : S5Perm, σ ∈ S → τ ∈ S → σ * τ ∈ S)

instance (S : Finset S5Perm) : Decidable (IsS5SubgroupCarrier S) := by
  unfold IsS5SubgroupCarrier
  infer_instance

/-- Mathlib's generic `SetLike` machinery supplies this once imported. -/
noncomputable def s5SubgroupFintype : Fintype (Subgroup S5Perm) := by
  infer_instance

noncomputable instance s5SubgroupDecidableEq : DecidableEq (Subgroup S5Perm) :=
  Classical.decEq _

end S5SubgroupClassifier

end PermGroupBoolean.Q2nono

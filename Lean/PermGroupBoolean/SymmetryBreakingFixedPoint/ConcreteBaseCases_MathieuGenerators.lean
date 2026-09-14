import PermGroupBoolean.SymmetryBreakingFixedPoint.ConcreteBaseCases_NonCyclic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Mathieu group generator definitions

This lightweight file records the standard permutation-generator
presentations of the five Mathieu groups used by the concrete certificate
layer.  It intentionally avoids the heavier symmetry-breaking fixed-point and RelationConstruction imports so these
generator closures can be reused by low-level certificate files.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanFixedPointSymmetry

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

/-- Adjacent-transposition expansion of a cycle written in the usual order.
For example, `[0,1,2,3]` denotes `(0 1 2 3)`. -/
def concreteCycleOfList {n : Nat} (xs : List (Fin n)) : ConcretePerm n :=
  (xs.zip xs.tail).foldl
    (fun σ p => σ * Equiv.swap p.1 p.2) 1

/-! ## `M_11 ≤ S_11` -/

def M11_gen_cycle : ConcretePerm 11 :=
  finRotate 11

def M11_gen_fourcycles : ConcretePerm 11 :=
  concreteCycleOfList [(2 : Fin 11), 6, 10, 7] *
    concreteCycleOfList [(3 : Fin 11), 9, 4, 5]

/-- GAP/Wikipedia-style natural degree-11 generator closure for `M_11`. -/
def Mathieu_M11_subgroup : Subgroup (ConcretePerm 11) :=
  Subgroup.closure ({M11_gen_cycle, M11_gen_fourcycles} : Set (ConcretePerm 11))

theorem M11_gen_cycle_mem :
    M11_gen_cycle ∈ Mathieu_M11_subgroup :=
  Subgroup.subset_closure (by simp)

theorem M11_gen_fourcycles_mem :
    M11_gen_fourcycles ∈ Mathieu_M11_subgroup :=
  Subgroup.subset_closure (by simp)

/-! ## `M_12 ≤ S_12` -/

def M12_gen_cycle : ConcretePerm 12 :=
  concreteCycleOfList
    [(0 : Fin 12), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def M12_gen_fourcycles : ConcretePerm 12 :=
  concreteCycleOfList [(2 : Fin 12), 6, 10, 7] *
    concreteCycleOfList [(3 : Fin 12), 9, 4, 5]

def M12_gen_involution : ConcretePerm 12 :=
  Equiv.swap (0 : Fin 12) 11 *
    Equiv.swap (1 : Fin 12) 10 *
    Equiv.swap (2 : Fin 12) 5 *
    Equiv.swap (3 : Fin 12) 7 *
    Equiv.swap (4 : Fin 12) 8 *
    Equiv.swap (6 : Fin 12) 9

/-- Natural degree-12 generator closure for `M_12`. -/
def Mathieu_M12_subgroup : Subgroup (ConcretePerm 12) :=
  Subgroup.closure
    ({M12_gen_cycle, M12_gen_fourcycles, M12_gen_involution} :
      Set (ConcretePerm 12))

theorem M12_gen_cycle_mem :
    M12_gen_cycle ∈ Mathieu_M12_subgroup :=
  Subgroup.subset_closure (by simp)

theorem M12_gen_fourcycles_mem :
    M12_gen_fourcycles ∈ Mathieu_M12_subgroup :=
  Subgroup.subset_closure (by simp)

theorem M12_gen_involution_mem :
    M12_gen_involution ∈ Mathieu_M12_subgroup :=
  Subgroup.subset_closure (by simp)

/-! ## `M_22 ≤ S_22` -/

/-- ATLAS standard generator `a = b11` for the degree-22 action of `M_22`. -/
def M22_gen_standard_a : ConcretePerm 22 :=
  Equiv.swap (0 : Fin 22) 12 *
    Equiv.swap (1 : Fin 22) 7 *
    Equiv.swap (2 : Fin 22) 15 *
    Equiv.swap (3 : Fin 22) 11 *
    Equiv.swap (5 : Fin 22) 21 *
    Equiv.swap (6 : Fin 22) 16 *
    Equiv.swap (8 : Fin 22) 9 *
    Equiv.swap (10 : Fin 22) 13

/-- ATLAS standard generator `b = b21` for the degree-22 action of `M_22`. -/
def M22_gen_standard_b : ConcretePerm 22 :=
  concreteCycleOfList [(0 : Fin 22), 21, 2, 20] *
    concreteCycleOfList [(1 : Fin 22), 17, 3, 12] *
    Equiv.swap (4 : Fin 22) 11 *
    concreteCycleOfList [(5 : Fin 22), 10, 6, 14] *
    concreteCycleOfList [(7 : Fin 22), 13, 19, 9] *
    Equiv.swap (16 : Fin 22) 18

/-- Natural degree-22 ATLAS standard-generator closure for `M_22`. -/
def Mathieu_M22_subgroup : Subgroup (ConcretePerm 22) :=
  Subgroup.closure
    ({M22_gen_standard_a, M22_gen_standard_b} : Set (ConcretePerm 22))

theorem M22_gen_standard_a_mem :
    M22_gen_standard_a ∈ Mathieu_M22_subgroup :=
  Subgroup.subset_closure (by simp)

theorem M22_gen_standard_b_mem :
    M22_gen_standard_b ∈ Mathieu_M22_subgroup :=
  Subgroup.subset_closure (by simp)

/-! ## `M_23 ≤ S_23` -/

def M23_gen_cycle : ConcretePerm 23 :=
  finRotate 23

def M23_gen_fivecycles : ConcretePerm 23 :=
  concreteCycleOfList [(2 : Fin 23), 16, 9, 6, 8] *
    concreteCycleOfList [(3 : Fin 23), 12, 13, 18, 4] *
    concreteCycleOfList [(7 : Fin 23), 17, 10, 11, 22] *
    concreteCycleOfList [(14 : Fin 23), 19, 21, 20, 15]

/-- Natural degree-23 generator closure for `M_23`. -/
def Mathieu_M23_subgroup : Subgroup (ConcretePerm 23) :=
  Subgroup.closure ({M23_gen_cycle, M23_gen_fivecycles} : Set (ConcretePerm 23))

theorem M23_gen_cycle_mem :
    M23_gen_cycle ∈ Mathieu_M23_subgroup :=
  Subgroup.subset_closure (by simp)

theorem M23_gen_fivecycles_mem :
    M23_gen_fivecycles ∈ Mathieu_M23_subgroup :=
  Subgroup.subset_closure (by simp)

/-! ## `M_24 ≤ S_24` -/

def M24_gen_cycle : ConcretePerm 24 :=
  concreteCycleOfList
    [(0 : Fin 24), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
      13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

def M24_gen_fivecycles : ConcretePerm 24 :=
  concreteCycleOfList [(2 : Fin 24), 16, 9, 6, 8] *
    concreteCycleOfList [(3 : Fin 24), 12, 13, 18, 4] *
    concreteCycleOfList [(7 : Fin 24), 17, 10, 11, 22] *
    concreteCycleOfList [(14 : Fin 24), 19, 21, 20, 15]

def M24_gen_involution : ConcretePerm 24 :=
  Equiv.swap (0 : Fin 24) 23 *
    Equiv.swap (1 : Fin 24) 22 *
    Equiv.swap (2 : Fin 24) 11 *
    Equiv.swap (3 : Fin 24) 15 *
    Equiv.swap (4 : Fin 24) 17 *
    Equiv.swap (5 : Fin 24) 9 *
    Equiv.swap (6 : Fin 24) 19 *
    Equiv.swap (7 : Fin 24) 13 *
    Equiv.swap (8 : Fin 24) 20 *
    Equiv.swap (10 : Fin 24) 16 *
    Equiv.swap (12 : Fin 24) 21 *
    Equiv.swap (14 : Fin 24) 18

/-- Natural degree-24 generator closure for `M_24`. -/
def Mathieu_M24_subgroup : Subgroup (ConcretePerm 24) :=
  Subgroup.closure
    ({M24_gen_cycle, M24_gen_fivecycles, M24_gen_involution} :
      Set (ConcretePerm 24))

theorem M24_gen_cycle_mem :
    M24_gen_cycle ∈ Mathieu_M24_subgroup :=
  Subgroup.subset_closure (by simp)

theorem M24_gen_fivecycles_mem :
    M24_gen_fivecycles ∈ Mathieu_M24_subgroup :=
  Subgroup.subset_closure (by simp)

theorem M24_gen_involution_mem :
    M24_gen_involution ∈ Mathieu_M24_subgroup :=
  Subgroup.subset_closure (by simp)

end PermGroupBoolean.SymmetryBreakingFixedPoint

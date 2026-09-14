import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu6

/-!
# Fresh setup for the reverse `M_23` Witt-block stabilizer certificate

This file intentionally contains definitions only.  The proof and bookkeeping
layer is in `Mathieu_M23_ReverseCardBound`.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-- The ordered four-point seed inside the base degree-23 Witt heptad. -/
structure M23Tuple4 where
  a : Fin 23
  b : Fin 23
  c : Fin 23
  d : Fin 23
  deriving DecidableEq, Repr, Fintype

/-- Pairwise-distinct ordered 4-tuples of points. -/
def M23Tuple4.distinct (t : M23Tuple4) : Prop :=
  t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.a ≠ t.d ∧
    t.b ≠ t.c ∧ t.b ≠ t.d ∧ t.c ≠ t.d

/-- The image tuple of `(0,2,4,5)` under a permutation. -/
def M23Tuple4.ofPerm (σ : ConcretePerm 23) : M23Tuple4 :=
  ⟨σ 0, σ 2, σ 4, σ 5⟩

/-- The base ordered 4-tuple. -/
def M23Tuple4.base : M23Tuple4 :=
  ⟨0, 2, 4, 5⟩

/-- A compact base-23 code for ordered 4-tuples. -/
def M23Tuple4.code (t : M23Tuple4) : Nat :=
  t.a.val + 23 * t.b.val + 529 * t.c.val + 12167 * t.d.val

/-- Evaluate a permutation on an ordered 4-tuple. -/
def M23Tuple4.act (σ : ConcretePerm 23) (t : M23Tuple4) : M23Tuple4 :=
  ⟨σ t.a, σ t.b, σ t.c, σ t.d⟩

/-- The four fixed seed points in the base heptad. -/
def M23Seed4 : Finset (Fin 23) :=
  ({0, 2, 4, 5} : Finset (Fin 23))

/-- The non-seed points in the base Witt heptad `{0,2,4,5,6,10,11}`. -/
def M23BaseTail : Finset (Fin 23) :=
  ({6, 10, 11} : Finset (Fin 23))

/-- The sixteen points outside the base Witt heptad `{0,2,4,5,6,10,11}`. -/
def M23OutsideSet : Finset (Fin 23) :=
  ({1, 3, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22} :
    Finset (Fin 23))

/-- Cheap executable one-way block-preservation predicate for the listed blocks. -/
def M23PermMapsWittBlocks (σ : ConcretePerm 23) : Bool :=
  M23WittOrbitMasks.all
    (fun m => decide (((maskSeq (n := 23) m).rightAct σ) ∈ M23WittOrbit))

/-- The symmetric generator alphabet used by optional word certificates. -/
def M23WordGen (k : Nat) : ConcretePerm 23 :=
  match k with
  | 0 => M23_gen_cycle
  | 1 => M23_gen_cycle⁻¹
  | 2 => M23_gen_fivecycles
  | 3 => M23_gen_fivecycles⁻¹
  | _ => 1

/-- Left-multiply an accumulated word by base-4 encoded generator digits. -/
def M23EvalWordAux : Nat → Nat → ConcretePerm 23 → ConcretePerm 23
  | 0, _code, acc => acc
  | k + 1, code, acc =>
      M23EvalWordAux k (code / 4) (M23WordGen (code % 4) * acc)

/-- Evaluate a base-4 encoded word of a given length. -/
def M23EvalWord (len code : Nat) : ConcretePerm 23 :=
  M23EvalWordAux len code 1

end PermGroupBoolean.Q2nono

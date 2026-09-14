import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu5

/-!
# Fresh setup for the reverse `M_22` Witt-block stabilizer certificate

This file intentionally contains definitions only.  The proof and bookkeeping
layer is in `Mathieu_M22_ReverseCardBound`.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-- The ordered first-three seed for the degree-22 Witt design action. -/
structure M22Tuple3 where
  a : Fin 22
  b : Fin 22
  c : Fin 22
  deriving DecidableEq, Repr, Fintype

/-- Pairwise-distinct ordered 3-tuples of points. -/
def M22Tuple3.distinct (t : M22Tuple3) : Prop :=
  t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c

/-- The image tuple of `(0,1,2)` under a permutation. -/
def M22Tuple3.ofPerm (σ : ConcretePerm 22) : M22Tuple3 :=
  ⟨σ 0, σ 1, σ 2⟩

/-- The base ordered 3-tuple. -/
def M22Tuple3.base : M22Tuple3 :=
  ⟨0, 1, 2⟩

/-- A compact base-22 code for ordered 3-tuples. -/
def M22Tuple3.code (t : M22Tuple3) : Nat :=
  t.a.val + 22 * t.b.val + 484 * t.c.val

/-- Evaluate a permutation on an ordered 3-tuple. -/
def M22Tuple3.act (σ : ConcretePerm 22) (t : M22Tuple3) : M22Tuple3 :=
  ⟨σ t.a, σ t.b, σ t.c⟩

/-- The three fixed seed points. -/
def M22Seed3 : Finset (Fin 22) :=
  ({0, 1, 2} : Finset (Fin 22))

/-- The non-seed points in the base Witt block `{0,1,2,9,17,19}`. -/
def M22BaseTail : Finset (Fin 22) :=
  ({9, 17, 19} : Finset (Fin 22))

/-- The sixteen points outside the base Witt block `{0,1,2,9,17,19}`. -/
def M22OutsideSet : Finset (Fin 22) :=
  ({3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21} :
    Finset (Fin 22))

/-- Cheap executable one-way block-preservation predicate for the listed blocks. -/
def M22PermMapsWittBlocks (σ : ConcretePerm 22) : Bool :=
  M22WittOrbitMasks.all
    (fun m => decide (((maskSeq (n := 22) m).rightAct σ) ∈ M22WittOrbit))

/-- The symmetric generator alphabet used by optional word certificates. -/
def M22WordGen (k : Nat) : ConcretePerm 22 :=
  match k with
  | 0 => M22_gen_standard_a
  | 1 => M22_gen_standard_a⁻¹
  | 2 => M22_gen_standard_b
  | 3 => M22_gen_standard_b⁻¹
  | _ => 1

/-- Left-multiply an accumulated word by base-4 encoded generator digits. -/
def M22EvalWordAux : Nat → Nat → ConcretePerm 22 → ConcretePerm 22
  | 0, _code, acc => acc
  | k + 1, code, acc =>
      M22EvalWordAux k (code / 4) (M22WordGen (code % 4) * acc)

/-- Evaluate a base-4 encoded word of a given length. -/
def M22EvalWord (len code : Nat) : ConcretePerm 22 :=
  M22EvalWordAux len code 1

end PermGroupBoolean.Q2nono

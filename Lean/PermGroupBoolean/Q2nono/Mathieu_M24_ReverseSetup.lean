import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu7

/-!
# Fresh setup for the reverse `M_24` Witt-block stabilizer certificate

This file intentionally contains definitions only.  The proof and bookkeeping
layer is in `Mathieu_M24_ReverseCardBound`.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-- The ordered five-point seed inside the base degree-24 Witt octad. -/
structure M24Tuple5 where
  a : Fin 24
  b : Fin 24
  c : Fin 24
  d : Fin 24
  e : Fin 24
  deriving DecidableEq, Repr, Fintype

/-- Pairwise-distinct ordered 5-tuples of points. -/
def M24Tuple5.distinct (t : M24Tuple5) : Prop :=
  t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.a ≠ t.d ∧ t.a ≠ t.e ∧
    t.b ≠ t.c ∧ t.b ≠ t.d ∧ t.b ≠ t.e ∧
      t.c ≠ t.d ∧ t.c ≠ t.e ∧ t.d ≠ t.e

/-- The image tuple of `(0,1,2,3,4)` under a permutation. -/
def M24Tuple5.ofPerm (σ : ConcretePerm 24) : M24Tuple5 :=
  ⟨σ 0, σ 1, σ 2, σ 3, σ 4⟩

/-- The base ordered 5-tuple. -/
def M24Tuple5.base : M24Tuple5 :=
  ⟨0, 1, 2, 3, 4⟩

/-- A compact base-24 code for ordered 5-tuples. -/
def M24Tuple5.code (t : M24Tuple5) : Nat :=
  t.a.val + 24 * t.b.val + 576 * t.c.val + 13824 * t.d.val + 331776 * t.e.val

/-- Evaluate a permutation on an ordered 5-tuple. -/
def M24Tuple5.act (σ : ConcretePerm 24) (t : M24Tuple5) : M24Tuple5 :=
  ⟨σ t.a, σ t.b, σ t.c, σ t.d, σ t.e⟩

/-- The five fixed seed points in the base octad. -/
def M24Seed5 : Finset (Fin 24) :=
  ({0, 1, 2, 3, 4} : Finset (Fin 24))

/-- The non-seed points in the base Witt octad `{0,1,2,3,4,7,10,12}`. -/
def M24BaseTail : Finset (Fin 24) :=
  ({7, 10, 12} : Finset (Fin 24))

/-- The sixteen points outside the base Witt octad `{0,1,2,3,4,7,10,12}`. -/
def M24OutsideSet : Finset (Fin 24) :=
  ({5, 6, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} :
    Finset (Fin 24))

/-- Cheap executable one-way block-preservation predicate for the listed blocks. -/
def M24PermMapsWittBlocks (σ : ConcretePerm 24) : Bool :=
  M24WittOrbitMasks.all
    (fun m => decide (((maskSeq (n := 24) m).rightAct σ) ∈ M24WittOrbit))

/-- The symmetric generator alphabet used by optional word certificates. -/
def M24WordGen (k : Nat) : ConcretePerm 24 :=
  match k with
  | 0 => M24_gen_cycle
  | 1 => M24_gen_cycle⁻¹
  | 2 => M24_gen_fivecycles
  | 3 => M24_gen_fivecycles⁻¹
  | 4 => M24_gen_involution
  | 5 => M24_gen_involution⁻¹
  | _ => 1

/-- Left-multiply an accumulated word by base-6 encoded generator digits. -/
def M24EvalWordAux : Nat → Nat → ConcretePerm 24 → ConcretePerm 24
  | 0, _code, acc => acc
  | k + 1, code, acc =>
      M24EvalWordAux k (code / 6) (M24WordGen (code % 6) * acc)

/-- Evaluate a base-6 encoded word of a given length. -/
def M24EvalWord (len code : Nat) : ConcretePerm 24 :=
  M24EvalWordAux len code 1

end PermGroupBoolean.Q2nono

import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu3

/-!
# Fresh setup for the reverse `M_11` Witt-block stabilizer certificate

This file intentionally contains definitions only.  The proof layers are in
`Mathieu_M11_ReverseCardBound` and `Mathieu_M11_Reverse`.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-- The ordered first-four seed used for the sharp-4-transitivity boundary. -/
structure M11Tuple4 where
  a : Fin 11
  b : Fin 11
  c : Fin 11
  d : Fin 11
  deriving DecidableEq, Repr, Fintype

/-- Pairwise-distinct ordered 4-tuples of points. -/
def M11Tuple4.distinct (t : M11Tuple4) : Prop :=
  t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.a ≠ t.d ∧
    t.b ≠ t.c ∧ t.b ≠ t.d ∧ t.c ≠ t.d

/-- The image tuple of `(0,1,2,3)` under a permutation. -/
def M11Tuple4.ofPerm (σ : S11Perm) : M11Tuple4 :=
  ⟨σ 0, σ 1, σ 2, σ 3⟩

/-- The base ordered 4-tuple. -/
def M11Tuple4.base : M11Tuple4 :=
  ⟨0, 1, 2, 3⟩

/-- A compact base-11 code for ordered 4-tuples. -/
def M11Tuple4.code (t : M11Tuple4) : Nat :=
  t.a.val + 11 * t.b.val + 121 * t.c.val + 1331 * t.d.val

/-- Evaluate a permutation on an ordered 4-tuple. -/
def M11Tuple4.act (σ : S11Perm) (t : M11Tuple4) : M11Tuple4 :=
  ⟨σ t.a, σ t.b, σ t.c, σ t.d⟩

/-- The four fixed seed points. -/
def M11Seed4 : Finset (Fin 11) :=
  ({0, 1, 2, 3} : Finset (Fin 11))

/-- The six points outside the base Witt block `{0,1,2,3,9}`. -/
def M11OutsideSet : Finset (Fin 11) :=
  ({4, 5, 6, 7, 8, 10} : Finset (Fin 11))

/-- Extend a permutation of the six outside points by the identity elsewhere. -/
def M11ExtendOutside
    (ρ : Equiv.Perm {i : Fin 11 // i ∈ M11OutsideSet}) : S11Perm :=
  Equiv.Perm.ofSubtype ρ

/-- Cheap executable one-way block-preservation predicate for the listed blocks. -/
def M11PermMapsWittBlocks (σ : S11Perm) : Bool :=
  M11WittOrbitMasks.all
    (fun m => decide (((maskSeq (n := 11) m).rightAct σ) ∈ M11WittOrbit))

/-- The symmetric generator alphabet used by the optional tuple-word certificate. -/
def M11WordGen (k : Nat) : S11Perm :=
  match k with
  | 0 => M11_gen_cycle
  | 1 => M11_gen_cycle⁻¹
  | 2 => M11_gen_fourcycles
  | 3 => M11_gen_fourcycles⁻¹
  | _ => 1

/-- Left-multiply an accumulated word by base-4 encoded generator digits. -/
def M11EvalWordAux : Nat → Nat → S11Perm → S11Perm
  | 0, _code, acc => acc
  | k + 1, code, acc =>
      M11EvalWordAux k (code / 4) (M11WordGen (code % 4) * acc)

/-- Evaluate a base-4 encoded word of a given length. -/
def M11EvalWord (len code : Nat) : S11Perm :=
  M11EvalWordAux len code 1

end PermGroupBoolean.Q2nono

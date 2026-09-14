import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu4

/-!
# Fresh setup for the reverse `M_12` Witt-block stabilizer certificate

This file intentionally contains definitions only.  The proof layer is in
`Mathieu_M12_ReverseCardBound`.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-- The ordered first-five seed used for the sharp-5-transitivity boundary. -/
structure M12Tuple5 where
  a : Fin 12
  b : Fin 12
  c : Fin 12
  d : Fin 12
  e : Fin 12
  deriving DecidableEq, Repr, Fintype

/-- Pairwise-distinct ordered 5-tuples of points. -/
def M12Tuple5.distinct (t : M12Tuple5) : Prop :=
  t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.a ≠ t.d ∧ t.a ≠ t.e ∧
    t.b ≠ t.c ∧ t.b ≠ t.d ∧ t.b ≠ t.e ∧
      t.c ≠ t.d ∧ t.c ≠ t.e ∧ t.d ≠ t.e

/-- The image tuple of `(0,1,2,3,4)` under a permutation. -/
def M12Tuple5.ofPerm (σ : S12Perm) : M12Tuple5 :=
  ⟨σ 0, σ 1, σ 2, σ 3, σ 4⟩

/-- The base ordered 5-tuple. -/
def M12Tuple5.base : M12Tuple5 :=
  ⟨0, 1, 2, 3, 4⟩

/-- A compact base-12 code for ordered 5-tuples. -/
def M12Tuple5.code (t : M12Tuple5) : Nat :=
  t.a.val + 12 * t.b.val + 144 * t.c.val + 1728 * t.d.val + 20736 * t.e.val

/-- Evaluate a permutation on an ordered 5-tuple. -/
def M12Tuple5.act (σ : S12Perm) (t : M12Tuple5) : M12Tuple5 :=
  ⟨σ t.a, σ t.b, σ t.c, σ t.d, σ t.e⟩

/-- The five fixed seed points. -/
def M12Seed5 : Finset (Fin 12) :=
  ({0, 1, 2, 3, 4} : Finset (Fin 12))

/-- The six points outside the base Witt block `{0,1,2,3,4,6}`. -/
def M12OutsideSet : Finset (Fin 12) :=
  ({5, 7, 8, 9, 10, 11} : Finset (Fin 12))

/-- Extend a permutation of the six outside points by the identity elsewhere. -/
def M12ExtendOutside
    (ρ : Equiv.Perm {i : Fin 12 // i ∈ M12OutsideSet}) : S12Perm :=
  Equiv.Perm.ofSubtype ρ

/-- Cheap executable one-way block-preservation predicate for the listed blocks. -/
def M12PermMapsWittBlocks (σ : S12Perm) : Bool :=
  M12WittOrbitMasks.all
    (fun m => decide (((maskSeq (n := 12) m).rightAct σ) ∈ M12WittOrbit))

/-- The symmetric generator alphabet used by the optional tuple-word certificate. -/
def M12WordGen (k : Nat) : S12Perm :=
  match k with
  | 0 => M12_gen_cycle
  | 1 => M12_gen_cycle⁻¹
  | 2 => M12_gen_fourcycles
  | 3 => M12_gen_fourcycles⁻¹
  | 4 => M12_gen_involution
  | 5 => M12_gen_involution⁻¹
  | _ => 1

/-- Left-multiply an accumulated word by base-6 encoded generator digits. -/
def M12EvalWordAux : Nat → Nat → S12Perm → S12Perm
  | 0, _code, acc => acc
  | k + 1, code, acc =>
      M12EvalWordAux k (code / 6) (M12WordGen (code % 6) * acc)

/-- Evaluate a base-6 encoded word of a given length. -/
def M12EvalWord (len code : Nat) : S12Perm :=
  M12EvalWordAux len code 1

end PermGroupBoolean.Q2nono

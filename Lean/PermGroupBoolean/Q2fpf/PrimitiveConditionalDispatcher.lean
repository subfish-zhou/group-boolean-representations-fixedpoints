import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.PrimitiveExceptionEndpointBank
import PermGroupBoolean.Q2fpf.NaturalAlternatingEndCl


open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-- Typed Dalla Volta--Siemons primitive classification target:
an honest relation witness, the natural alternating obstruction, or a DVS
exception row together with degree-aligned same-carrier conjugacy. -/
inductive PrimitiveDVSClassificationOutcome {n : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop where
  | relation
      (R : Set (BoolSeq n))
      (hRelation : relationStabilizer R = G) :
      PrimitiveDVSClassificationOutcome G
  | naturalAlternating
      (hn : 4 ≤ n)
      (hAlt :
        G =
          (alternatingGroup (Fin n) :
            Subgroup (Equiv.Perm (Fin n)))) :
      PrimitiveDVSClassificationOutcome G
  | dvsException
      (r : DVSRow)
      (hDegree : r.degree = n)
      (hConjugacy : SameCarrierConjugacy G (hDegree ▸ r.canonical)) :
      PrimitiveDVSClassificationOutcome G

/-- Consume one typed primitive outcome together with the explicit
representability assumption required to eliminate the negative branches. -/
theorem PrimitiveDVSClassificationOutcome.toFPFRepresentable
    {n : Nat} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hOutcome : PrimitiveDVSClassificationOutcome G)
    (hPrimitive : PrimitiveOn G)
    (hRepresentable : Representable G) :
    FPFRepresentable G := by
  cases hOutcome with
  | relation R hRelation =>
      exact FPFRepresentable_of_relationStabilizer_eq hRelation
  | naturalAlternating hn hAlt =>
      cases hAlt
      exact False.elim
        ((not_representable_natural_alternating_of_ge_four n hn) hRepresentable)
  | dvsException r hDegree hConjugacy =>
      cases hDegree
      exact fpfRepresentable_of_primitive_dvsRow
        r G hPrimitive hRepresentable hConjugacy

/-! Historical names retained as transparent compatibility wrappers. -/

abbrev PrimitiveConditionalOutcome {n : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) :=
  PrimitiveDVSClassificationOutcome G

abbrev PrimitiveConditionalOutcome.relation {n : Nat} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (R : Set (BoolSeq n))
    (hRelation : relationStabilizer R = G) :
    PrimitiveConditionalOutcome G :=
  PrimitiveDVSClassificationOutcome.relation R hRelation

abbrev PrimitiveConditionalOutcome.naturalAlternating {n : Nat} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 4 ≤ n)
    (hAlt : G = (alternatingGroup (Fin n) :
      Subgroup (Equiv.Perm (Fin n)))) :
    PrimitiveConditionalOutcome G :=
  PrimitiveDVSClassificationOutcome.naturalAlternating hn hAlt

abbrev PrimitiveConditionalOutcome.dvsException {n : Nat} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (r : DVSRow)
    (hDegree : r.degree = n)
    (hConjugacy : SameCarrierConjugacy G (hDegree ▸ r.canonical)) :
    PrimitiveConditionalOutcome G :=
  PrimitiveDVSClassificationOutcome.dvsException r hDegree hConjugacy

theorem PrimitiveConditionalOutcome.toFPFRepresentable
  {n : Nat} [NeZero n]
  {G : Subgroup (Equiv.Perm (Fin n))}
  (hOutcome : PrimitiveConditionalOutcome G)
  (hPrimitive : PrimitiveOn G)
  (hRepresentable : Representable G) :
  FPFRepresentable G :=
  PrimitiveDVSClassificationOutcome.toFPFRepresentable
  hOutcome hPrimitive hRepresentable

end PermGroupBoolean.Q2fpf

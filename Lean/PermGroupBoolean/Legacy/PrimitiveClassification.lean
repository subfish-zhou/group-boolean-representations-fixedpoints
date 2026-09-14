import PermGroupBoolean.Q2fpf.PrimitiveConditionalDispatcher

/-! 历史失效全称分类API：C3反例见 ClassifierBoundary。这里不修改旧命题，也不把它称为可满足前提。 -/
open PermGroupBoolean BooleanQ2
namespace PermGroupBoolean.Q2fpf

/-- Honest producer assumption: every primitive subgroup on its literal
`Fin n` carrier is assigned one of the three typed DVS outcomes. -/
def PrimitiveDVSClassificationHypothesis : Prop :=
  ∀ {n : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    PrimitiveOn G → PrimitiveDVSClassificationOutcome G


/-- Conditional primitive theorem: consume the explicit DVS classifier
producer hypothesis and route representability through the three endpoints. -/
theorem fpfRepresentable_of_primitiveDVSClassification
    (hOutcomes : PrimitiveDVSClassificationHypothesis)
    {n : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hPrimitive : PrimitiveOn G)
    (hRepresentable : Representable G) :
    FPFRepresentable G :=
  PrimitiveDVSClassificationOutcome.toFPFRepresentable
    (hOutcomes G hPrimitive) hPrimitive hRepresentable


abbrev PrimitiveExhaustiveOutcomeHypothesis : Prop :=
  PrimitiveDVSClassificationHypothesis


theorem fpfRepresentable_of_primitiveConditionalDispatcher
  (hOutcomes : PrimitiveExhaustiveOutcomeHypothesis)
  {n : Nat} [NeZero n]
  (G : Subgroup (Equiv.Perm (Fin n)))
  (hPrimitive : PrimitiveOn G)
  (hRepresentable : Representable G) :
  FPFRepresentable G :=
  fpfRepresentable_of_primitiveDVSClassification
  hOutcomes G hPrimitive hRepresentable


end PermGroupBoolean.Q2fpf

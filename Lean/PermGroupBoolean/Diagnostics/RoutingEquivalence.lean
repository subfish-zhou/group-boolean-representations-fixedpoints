import PermGroupBoolean.Q2fpf.Q2fpfMain
open PermGroupBoolean
open PermGroupBoolean.Q2fpf
open BooleanQ2

/-- Diagnostic: the mixed routing hypothesis does not reduce the mathematical
strength of the original goal. It permits the conclusion as its first branch. -/
theorem audit_mixedRouting_iff_target :
    Q2fpfMixedRoutingHypothesis ↔ Q2FpfConjecture := by
  constructor
  · exact q2fpf_mixed
  · intro h n inst G hG hRep
    exact Or.inl (h n G hG hRep)

#print axioms audit_mixedRouting_iff_target

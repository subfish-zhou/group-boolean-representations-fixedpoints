import PermGroupBoolean.Q2fpf.PrimitiveConditionalDispatcher

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-- A typed DVS outcome is already a complete endpoint certificate for the
actual same-carrier action.  Primitivity is needed by the external producer of
the outcome, not by this consumer: an exact relation compiles directly, the
natural alternating branch contradicts representability, and every exception
row is discharged by the finite endpoint bank plus its explicit
same-carrier-conjugacy certificate. -/
theorem PrimitiveDVSClassificationOutcome.toFPFRepresentableDirect
    {n : Nat} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hOutcome : PrimitiveDVSClassificationOutcome G)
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
      cases r with
      | L01_F20_AGL15 =>
          exact hConjugacy.fpf_actual
            (DVSRow.endpointBank .L01_F20_AGL15)
      | L02_PGL25 =>
          exact False.elim
            ((DVSRow.endpointBank .L02_PGL25)
              (hConjugacy.representable_canonical hRepresentable))
      | L03_PSL28 =>
          exact False.elim
            ((DVSRow.endpointBank .L03_PSL28)
              (hConjugacy.representable_canonical hRepresentable))
      | L04_PGammaL28 =>
          exact hConjugacy.fpf_actual
            (DVSRow.endpointBank .L04_PGammaL28)
      | L05_C5 =>
          exact hConjugacy.fpf_actual
            (DVSRow.endpointBank .L05_C5)
      | L06_AGL18 =>
          exact hConjugacy.fpf_actual
            (DVSRow.endpointBank .L06_AGL18)
      | L07_AGammaL18 =>
          exact hConjugacy.fpf_actual
            (DVSRow.endpointBank .L07_AGammaL18)
      | L08_AGL19 =>
          exact hConjugacy.fpf_actual
            (DVSRow.endpointBank .L08_AGL19)
      | L09_ASL23 =>
          exact hConjugacy.fpf_actual
            (DVSRow.endpointBank .L09_ASL23)
      | L10_PGL29 =>
          exact False.elim
            ((DVSRow.endpointBank .L10_PGL29)
              (hConjugacy.representable_canonical hRepresentable))

end PermGroupBoolean.Q2fpf

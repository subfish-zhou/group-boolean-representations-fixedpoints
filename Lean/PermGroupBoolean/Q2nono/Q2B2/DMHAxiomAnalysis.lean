/-
# Q2B2.DMHAxiomAnalysis - Round 53c / 55a DMH axiom reduction audit

Scope: `Cert.DMH_primitive_trichotomy` and
`Cert.DMH_exception_list_B2_external` from `Q2B2/Certificates.lean`.

This file is intentionally a checked report plus small reduction wrappers.
It introduces no axiom and no opaque constant.

## Literature check

Primary source:

* Alice Devillers, Luke Morgan, Scott Harper, "The distinguishing number
  of quasiprimitive and semiprimitive groups", arXiv:1808.08705v2
  (2019), Theorem 1, introduction, and Section 3.

What Theorem 1 says for primitive groups:

* If `G <= Sym(n)` is primitive, then either
  (i) `G = Sym(n)` and `D(G) = n`;
  (ii) `G = Alt(n)` and `D(G) = n - 1`;
  (iii) `G` is in the published list `P` of 43 permutation groups of
        degree at most 32;
  (iv) `D(G) = 2`.

The paper's introduction also records the standard equivalence used by
the Lean statement: `D(G) = 2` iff `G` has a regular orbit on the power
set of the domain.  The local `HasRegularSet` predicate is this
regular-orbit branch in subset form.  Thus `DMH_primitive_trichotomy`
is a consequence-form statement of DMH Theorem 1 plus the equivalence in
the introduction; it is not stronger in the regular branch.

DMH Theorem 1 is itself presented as Seress' primitive regular-orbit
classification: A. Seress, "Primitive groups with no regular orbits on
the set of subsets", Bull. London Math. Soc. 29 (1997), 697-704,
Theorem 2.  DMH Section 3 reproduces the published list as Tables 1 and 2.

## Round 53c / 55a result

Round 55a demotes `DMH_primitive_trichotomy` from a hard project-local axiom to
a theorem from the explicit hypothesis `DMHPrimitiveTrichotomyHypothesis`.
This still does not formalize Seress' CFSG-level primitive classification
argument or import a verified finite primitive-group database route; it makes
the literature dependency caller-supplied data, matching the Babai/GK pattern.

`DMH_exception_list_B2_external`, however, was not a published theorem: it
was a bridge from a Lean-local opaque predicate to the published-list
predicate.  Round 53c removes that assumption by making
`InDMHFiniteExceptionList` a definitional abbreviation for
`InPublishedDMHFiniteExceptionList`; the former bridge name is now an
identity theorem retained for compatibility.
-/

import PermGroupBoolean.Q2nono.Q2B2.A57_NodeBWrapper

namespace PermGroupBoolean.Q2nono.Q2B2.DMHAxiomAnalysis

open PermGroupBoolean.Q2nono.Q2B2.Cert

universe u

/-- Machine-readable summary for a DMH boundary finding. -/
structure DMHBoundaryReport where
  name : String
  status : String
  exactness : String
  reduction : String
  citation : String
  nextStep : String
deriving Repr

/-- Round 53c / 55a finding for `Cert.DMH_primitive_trichotomy`. -/
def primitiveTrichotomyReport : DMHBoundaryReport where
  name := "DMH_primitive_trichotomy"
  status := "Demoted to theorem-from-hypothesis."
  exactness :=
    "Matches DMH Theorem 1 after replacing the paper's D(G)=2 branch by the paper's equivalent regular-orbit-on-power-set formulation."
  reduction :=
    "Round 55a makes the remaining literature boundary explicit as DMHPrimitiveTrichotomyHypothesis; the finite-exception branch is definitionally the published predicate through InDMHFiniteExceptionList."
  citation :=
    "Devillers-Morgan-Harper 2019, arXiv:1808.08705v2, Theorem 1 and introduction; Seress 1997, Theorem 2."
  nextStep :=
    "Formalize Seress/primitive classification or replace the generic theorem by a verified primitive-group database plus proof-producing regular-set checks."

/-- Round 53c finding for `Cert.DMH_exception_list_B2_external`. -/
def formerBridgeReport : DMHBoundaryReport where
  name := "DMH_exception_list_B2_external"
  status := "Eliminated as an axiom."
  exactness :=
    "Not a published theorem: the literature has the list P, not the Lean-local predicate bridge."
  reduction :=
    "InDMHFiniteExceptionList is now an abbrev for InPublishedDMHFiniteExceptionList, so this declaration is theorem-level identity."
  citation :=
    "DMH 2019, Section 3 Tables 1 and 2; Seress 1997 primitive finite exception list."
  nextStep :=
    "Replace the remaining opaque published-list predicate by explicit Lean data for the 43 table entries, then attach case-by-case B2 routing certificates."

/-- The two DMH-specific Round 53c reports. -/
def reports : List DMHBoundaryReport :=
  [primitiveTrichotomyReport, formerBridgeReport]

/-! ## Published finite-list table split

The following lists are documentation data, not membership predicates.  They
record the DMH Section 3 split of the 43 published primitive exceptions into
15 affine actions and 28 almost-simple actions.  This is the finite case split
that a future constructive replacement should target.
-/

/-- DMH Table 1 affine primitive exceptions, recorded by Magma primitive-group ID. -/
def dmhAffineExceptionIDs : List String :=
  [ "[5,2] D10"
  , "[5,3] F20"
  , "[7,4] F21"
  , "[8,2] 2^3.F21"
  , "[9,4] 3^2.D8"
  , "[9,5] 3^2.8.2"
  , "[9,6] 3^2.SL(2,3)"
  , "[9,7] 3^2.GL(2,3)"
  , "[16,16] 2^4.GammaL(2,4)"
  , "[16,17] 2^4.Alt(6)"
  , "[16,18] 2^4.Sym(6)"
  , "[16,19] 2^4.Alt(7)"
  , "[16,20] 2^4.Alt(8)"
  , "[32,3] 2^5.GL(5,2)"
  , "[8,3] 2^3.GL(3,2)"
  ]

/-- DMH Table 2 almost-simple primitive exceptions, recorded by Magma primitive-group ID. -/
def dmhAlmostSimpleExceptionIDs : List String :=
  [ "[6,1] PSL(2,5)"
  , "[8,4] PSL(2,7)"
  , "[8,5] PGL(2,7)"
  , "[9,8] PSL(2,8)"
  , "[9,9] PGammaL(2,8)"
  , "[10,2] Sym(5)"
  , "[10,3] Alt(6)"
  , "[10,4] Sym(6)"
  , "[10,5] Alt(6).2_2"
  , "[10,6] Alt(6).2_3"
  , "[10,7] Alt(6).2"
  , "[11,5] PSL(2,11)"
  , "[12,2] PGL(2,11)"
  , "[12,3] M11"
  , "[13,7] PSL(3,3)"
  , "[14,2] PGL(2,13)"
  , "[15,4] Alt(8)"
  , "[17,7] PSL(2,16).2"
  , "[17,8] PGammaL(2,16)"
  , "[21,7] PGammaL(3,4)"
  , "[22,1] M22"
  , "[22,2] M22.2"
  , "[23,5] M23"
  , "[24,3] M24"
  , "[6,2] PGL(2,5)"
  , "[7,5] PSL(3,2)"
  , "[11,6] M11"
  , "[12,4] M12"
  ]

/-- DMH Table 1 contains 15 affine actions. -/
theorem dmhAffineExceptionID_count :
    dmhAffineExceptionIDs.length = 15 := by
  native_decide

/-- DMH Table 2 contains 28 almost-simple actions. -/
theorem dmhAlmostSimpleExceptionID_count :
    dmhAlmostSimpleExceptionIDs.length = 28 := by
  native_decide

/-- The published DMH finite primitive exception list has 43 actions. -/
theorem dmhPublishedExceptionID_count :
    dmhAffineExceptionIDs.length + dmhAlmostSimpleExceptionIDs.length = 43 := by
  native_decide

/-! ## Checked reduction wrappers -/

/-- The published-predicate primitive trichotomy shape that should be the only
DMH literature axiom needed by downstream B2 code. -/
def DMHPublishedTrichotomyConclusion
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)) : Prop :=
  Q = ⊤ ∨
    Q = alternatingGroup Omega0 ∨
    InPublishedDMHFiniteExceptionList Q ∨
    HasRegularSet Q

/-- Candidate one-axiom DMH literature boundary after Round 53c. -/
def DMHPublishedTrichotomyHypothesis : Prop :=
  ∀ {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)),
      MulAction.IsPreprimitive Q Omega0 →
        DMHPublishedTrichotomyConclusion Q

/-- The former bridge is now available without any external assumption because
`InDMHFiniteExceptionList` is definitionally the published-list predicate. -/
theorem former_bridge_from_alias
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)) :
    InDMHFiniteExceptionList Q → InPublishedDMHFiniteExceptionList Q := by
  intro hQ
  exact hQ

/-- An explicit DMH primitive-trichotomy hypothesis already has the
published-predicate branch, definitionally, after Round 53c. -/
theorem published_trichotomy_of_current
    (hDMH : DMHPrimitiveTrichotomyHypothesis.{u})
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0))
    (hPrim : MulAction.IsPreprimitive Q Omega0) :
    DMHPublishedTrichotomyConclusion Q := by
  rcases DMH_primitive_trichotomy hDMH Q hPrim with hTop | hAlt | hPub | hReg
  · exact Or.inl hTop
  · exact Or.inr (Or.inl hAlt)
  · exact Or.inr (Or.inr (Or.inl hPub))
  · exact Or.inr (Or.inr (Or.inr hReg))

/-- Downstream B2 shape after the caller supplies the project-specific routing
for published DMH exceptions. -/
def DMHDownstreamConclusion
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)) : Prop :=
  Q = ⊤ ∨
    Q = alternatingGroup Omega0 ∨
    DMHExceptionB2Routed Q ∨
    HasRegularSet Q

/-- A single published-list DMH trichotomy plus the explicit routing hypothesis
is enough for the B2 downstream conclusion; no local-list bridge is needed. -/
theorem downstream_from_published_trichotomy
    (hLit : DMHPublishedTrichotomyHypothesis.{u})
    (hRoute : DMHExceptionB2RoutingHypothesis.{u})
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0))
    (hPrim : MulAction.IsPreprimitive Q Omega0) :
    DMHDownstreamConclusion Q := by
  rcases hLit Q hPrim with hTop | hAlt | hPub | hReg
  · exact Or.inl hTop
  · exact Or.inr (Or.inl hAlt)
  · exact Or.inr (Or.inr (Or.inl (hRoute Q hPub)))
  · exact Or.inr (Or.inr (Or.inr hReg))

/-- The A57 DMH dispatcher can be powered by the one published-list
trichotomy hypothesis plus explicit B2 routing. -/
theorem nodeB_from_published_trichotomy
    (hLit : DMHPublishedTrichotomyHypothesis.{u})
    (hRoute : DMHExceptionB2RoutingHypothesis.{u})
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0))
    (hPrim : MulAction.IsPreprimitive Q Omega0) :
    NodeBWrapper.DMHNodeBResult Q := by
  rcases hLit Q hPrim with hTop | hAlt | hPub | hReg
  · exact .natural_top hTop
  · exact .natural_alt hAlt
  · exact .dmh_exception_routed (hRoute Q hPub)
  · exact .regular hReg

/-- Current A57-style DMH dispatch, with the reduced cone: it consumes the
explicit primitive-trichotomy hypothesis and the explicit routing hypothesis,
but not the former bridge as an axiom. -/
theorem nodeB_of_current_reduced_cone
    (hDMH : DMHPrimitiveTrichotomyHypothesis.{u})
    (hRoute : DMHExceptionB2RoutingHypothesis.{u})
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0))
    (hPrim : MulAction.IsPreprimitive Q Omega0) :
    NodeBWrapper.DMHNodeBResult Q := by
  rcases published_trichotomy_of_current hDMH Q hPrim with hTop | hAlt | hPub | hReg
  · exact .natural_top hTop
  · exact .natural_alt hAlt
  · exact .dmh_exception_routed (hRoute Q hPub)
  · exact .regular hReg

end PermGroupBoolean.Q2nono.Q2B2.DMHAxiomAnalysis

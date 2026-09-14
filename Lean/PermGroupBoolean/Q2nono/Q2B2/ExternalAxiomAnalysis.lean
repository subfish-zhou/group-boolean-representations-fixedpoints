/-
# Q2B2.ExternalAxiomAnalysis - Round 52c / 53b / 53c / 54a / 54b / 55a / 55b external axiom audit

This file is a compile-checked report on the external published-literature
boundary in `Q2B2/Certificates.lean`.  Round 53c eliminated
`Cert.DMH_exception_list_B2_external` as an axiom; it remains listed here as
a former bridge/theorem because older downstream cone comments refer to it.
Round 54b demoted `Cert.GK_primitive_bool_relation_dichotomy` to a theorem from
an explicit hypothesis and did the same bridge elimination for
`Cert.GK_exception_B2_external`.
Round 55a demoted `Cert.DMH_primitive_trichotomy` to a theorem from an explicit
`Cert.DMHPrimitiveTrichotomyHypothesis`.
Round 55b demoted `Cert.Whitney_line_graph` to a theorem from an explicit
`Cert.WhitneyLineGraphHypothesis`.

* `Cert.DMH_primitive_trichotomy` (former axiom, now theorem-level from an
  explicit `Cert.DMHPrimitiveTrichotomyHypothesis`)
* `Cert.DMH_exception_list_B2_external` (former axiom, now theorem-level)
* `Cert.Babai_DRR` (former axiom, now theorem-level from an explicit
  `Cert.BabaiDRRHypothesis`)
* `Cert.GK_primitive_bool_relation_dichotomy` (former axiom, now theorem-level
  from an explicit `Cert.GKPrimitiveBoolRelationDichotomyHypothesis`)
* `Cert.GK_exception_B2_external` (former axiom, now theorem-level)
* `Cert.Whitney_line_graph` (former axiom, now theorem-level from an explicit
  `Cert.WhitneyLineGraphHypothesis`)

It deliberately does not modify `Certificates.lean`.  The Lean content below
records the audit as data and proves a few conditional reduction wrappers showing
which weaker shapes would suffice downstream.  These wrappers introduce no axiom;
they either consume current certificate axioms or take replacement hypotheses as
explicit parameters.

Round 53a update: the former `Cert.Mathieu_tail_B2_external` axiom is no longer
part of this external boundary.  `Cert.MathieuM11`, `Cert.MathieuM12`, and
`Cert.MathieuM22` are concrete standard-generator closures, and
`Cert.InPublishedMathieuTail` is a finite Lean tag with constructors for those
three actions.  `Cert.Mathieu_tail_B2_external` remains as a theorem preserving
the old API name, with no project-local axiom in its cone.

Round 53b update: `Cert.Whitney_line_graph` could not be eliminated via Mathlib.
The local Mathlib checkout has only the basic `SimpleGraph.lineGraph` API, not
Whitney reconstruction or the automorphism-descent theorem needed by the
graph-cell branch.

Round 54a update: `Cert.Babai_DRR` is no longer a project-local axiom.  It is
a theorem that consumes an explicit `Cert.BabaiDRRHypothesis`.  This is an
honest boundary reduction, not a formalization of Babai's proof: this Mathlib
checkout has Cayley's theorem (`Equiv.Perm.subgroupOfMulAction`) and finite
group infrastructure, but no directed regular representation theorem and no
library proof that a directed Cayley digraph can be chosen with full
automorphism group equal to the regular subgroup.

Round 54b update: `Cert.GK_primitive_bool_relation_dichotomy` is no longer a
project-local axiom.  It is a theorem that consumes an explicit
`Cert.GKPrimitiveBoolRelationDichotomyHypothesis`.  This is an honest boundary
reduction, not a formalization of the Grech--Kisielewicz/DVS primitive
classification proof.  `Cert.GK_exception_B2_external` is also no longer a
project-local axiom: `Cert.InGKBooleanRelationExceptionList` is now a
definitional alias of `Cert.InPublishedGKBooleanRelationExceptionList`, so the
bridge theorem is the identity map.

Round 55a update: `Cert.DMH_primitive_trichotomy` is no longer a project-local
axiom.  It is a theorem that consumes an explicit
`Cert.DMHPrimitiveTrichotomyHypothesis`.  This is an honest boundary reduction,
not a formalization of the Devillers--Morgan--Harper/Seress primitive
classification proof.

Round 55b update: `Cert.Whitney_line_graph` is no longer a project-local axiom.
It is a theorem that consumes an explicit `Cert.WhitneyLineGraphHypothesis`.
This is an honest boundary reduction, not a formalization of Whitney's proof:
the proposition still packages the connected simple graph reconstruction and
automorphism-descent statement needed by the graph-cell branch.

Round 56a update: `Cert.BabaiDRRException` is no longer opaque.  It is the
concrete finite isomorphism-membership predicate for
`{Q8, V4 = C2^2, C2^3, C2^4, C3^2}`.  The remaining Babai literature boundary
is the non-exception directed Cayley-digraph existence theorem supplied
through `Cert.BabaiDRRHypothesis`.

## Citation notes checked for this round

* DMH: A. Devillers, L. Morgan, S. Harper, "The distinguishing number of
  quasiprimitive and semiprimitive groups", arXiv:1808.08705v2, Theorem 1
  and Section 3.  Theorem 1 itself cites Seress' primitive regular-set
  classification as [24, Theorem 2].
* Babai: L. Babai, "Finite digraphs with given regular automorphism groups",
  Periodica Mathematica Hungarica 11(4), 257-270 (1980), Theorem 2.1.
  Springer DOI 10.1007/BF02107568 gives the same title and abstract:
  with five exceptions every finite regular permutation group occurs as the
  automorphism group of a digraph.
* GK: M. Grech and A. Kisielewicz, "Subgroups of simple primitive permutation
  groups defined by unordered relations", arXiv:1907.06549v3, Section 2,
  main displayed Theorem after Lemma 3.1.  In v3 the main theorem is displayed
  as "Theorem." rather than "Theorem 6.1".
* DVS: J. Siemons and F. Dalla Volta, "Orbit equivalence and permutation groups
  defined by unordered relations", Journal of Algebraic Combinatorics 35
  (2012), 547-564, Theorem 2.2, Theorem 4.2, and Corollary 4.3.
  This corrects the older local comment in `Certificates.lean` that said 1995.
* Whitney: H. Whitney, "Congruent Graphs and the Connectivity of Graphs",
  American Journal of Mathematics 54(1), 150-168 (1932), doi:10.2307/2371086.
  The specific missing formal theorem is the connected simple graph line-graph
  reconstruction/isomorphism theorem with the unique `K_3`/`K_{1,3}` exception,
  plus the automorphism-descent/uniqueness corollary consumed by the graph-cell
  branch.

## Axiom-by-axiom findings

### `DMH_primitive_trichotomy` (former axiom)

1. Statement: a finite primitive permutation group `Q` on `Omega0` is the full
   symmetric group, the alternating group, a member of the DMH/Seress finite
   exception list, or has a regular subset of `Omega0`.
2. Exactness: this is not word-for-word DMH Theorem 1.  DMH Theorem 1 states
   the fourth branch as `D(G) = 2`; this file's axiom uses the equivalent
   regular-subset formulation of a distinguishing 2-partition.  It is therefore
   a close consequence/application, not the literal published statement.
3. Weaker literature replacement: partially completed.  Round 55a makes this
   theorem-from-hypothesis rather than a project-local axiom.  A more direct
   literature hypothesis would use Seress' regular-set classification, as cited
   by DMH Theorem 1 and reproduced in DVS Theorem 2.2, plus the set-transitive
   classification separating Sym/Alt.
4. Constructive replacement: only for finite tails.  The 43 exceptions have
   degree at most 32 and could be represented by explicit named actions plus
   certificates.  The generic non-exception regular-set branch still depends on
   Seress/CFSG-level classification unless that proof is formalized.

### `DMH_exception_list_B2_external`

1. Statement: the project-facing predicate `InDMHFiniteExceptionList Q`
   implies membership in the published DMH finite exception list.
2. Exactness: not a published theorem.  Published literature has the list; it
   does not know the Lean-local predicate.  Round 53c therefore made the local
   predicate a definitional alias of the published predicate, and this
   declaration is now the identity theorem.
3. Weaker literature replacement: completed for this bridge.  The better
   replacement was structural: make the primitive trichotomy branch use the
   published predicate directly.  The compatibility theorem is retained only
   for existing callers.
4. Constructive replacement: yes.  Replace the opaque predicate by an explicit
   finite inductive/list of the 43 published actions and prove the B2 routing
   for each listed action.

### `Babai_DRR` (former axiom)

1. Statement: the former axiom said every finite group `R` is either in the
   five Babai DRR exceptions or has a connection set `S` whose directed Cayley
   digraph has automorphism group equal to the right-regular subgroup.
2. Exactness: close, but not literal.  Babai Theorem 2.1 lists the five
   exceptional abstract groups explicitly: `Q8`, elementary abelian groups of
   orders `4`, `8`, `16`, and elementary abelian order `9`.  The former Lean
   axiom originally used an opaque predicate `BabaiDRRException` and an opaque
   right-regular embedding.  Round 56a made the exception predicate concrete;
   Round 57b made `rightRegularSubgroup` concrete as the right-multiplication
   permutation subgroup.  The full split is still a consequence/application
   rather than a literal imported theorem.
3. Weaker literature replacement: yes.  The non-exception implication
   `not BabaiDRRException R -> exists S, ...` is the theorem shape needed for
   the generic DRR branch when exception handling is provided elsewhere.  Round
   54a keeps both the full split and this weaker shape as explicit hypotheses,
   not as axioms.
4. Constructive replacement: not generically.  For particular finite groups
   needed downstream, a concrete connection set plus finite automorphism check
   can replace the generic theorem.  For all finite groups, constructive
   replacement would amount to formalizing Babai's proof or importing a
   verified implementation of it.  Mathlib's Cayley theorem is a starting point
   for representing regular actions, but it does not enumerate Babai's
   exceptions or prove DRR existence.

### `GK_primitive_bool_relation_dichotomy` (former axiom)

1. Statement: the former axiom said a finite primitive permutation group is
   either the automorphism group of some Boolean set-family, or it lies in a
   GK/DVS exception list.
2. Exactness: this is a consequence-level umbrella, not exactly GK's theorem.
   GK v3 proves that if `G` is a finite simple primitive group other than
   `A_n`, then every subgroup of `G` is a relation group, with four exceptions.
   DVS proves the broader primitive relation-group/orbit-closure classification.
   The former Lean axiom combined those sources and packaged unordered
   relations as `Set (Finset Omega0)`.
3. Weaker literature replacement: yes.  Use DVS Theorem 4.2 and Corollary 4.3
   for primitive groups, and use the GK main theorem only for simple primitive
   subgroup cases.  Round 54b keeps this as an explicit hypothesis, not an
   axiom, and the exception branch now names the published predicate
   definitionally.
4. Constructive replacement: finite exceptions can be made constructive.  For
   concrete groups, Boolean set-family witnesses can be supplied as data.  For
   the generic non-exception primitive case, a constructive replacement requires
   formalizing the classification proof or a verified exhaustive database route.

### `GK_exception_B2_external`

1. Statement: the project-facing predicate
   `InGKBooleanRelationExceptionList Q` implies the published GK/DVS exception
   predicate.
2. Exactness: former Lean-local predicate bridge, not a published theorem.
   Round 54b made the local predicate a definitional alias of the published
   predicate, so this declaration is now the identity theorem.
3. Weaker literature replacement: completed for this bridge.  The primitive
   dichotomy branch now names the published predicate definitionally.
4. Constructive replacement: remaining constructive work is to define the
   published finite exception taxonomy as Lean data and attach explicit B2
   routing data for each case.

### `Whitney_line_graph` (former axiom)

1. Statement: the paper-side graph-cell branch uses Whitney reconstruction for
   connected simple graphs: away from the `K_3`/`K_{1,3}` exceptional pair, an
   isomorphism of line graphs reconstructs the hidden graph, and line-graph
   automorphisms descend uniquely to hidden-graph automorphisms.
2. Mathlib search result: no replacement was found.  In this checkout,
   `Mathlib.Combinatorics.SimpleGraph.LineGraph` provides
   `SimpleGraph.lineGraph`, `SimpleGraph.lineGraph_adj_iff_exists`, and
   `SimpleGraph.lineGraph_bot` only.  There is no `Whitney` graph theorem, no
   line-graph reconstruction theorem, and no forward `SimpleGraph.Iso.lineGraph`
   declaration to build on directly.
3. Exactness: the Lean theorem now consumes an explicit opaque proposition
   standing for the consequence used by M1/M2, not a typed statement of
   Whitney's theorem over `SimpleGraph`.  Removing the hypothesis honestly
   requires first replacing `WhitneyLineGraphReconstructionStatement` by a
   concrete typed theorem shape and then proving that theorem.
4. Constructive replacement: possible but not present.  A future local proof must
   formalize the connected simple graph reconstruction, the exceptional
   `K_3`/`K_{1,3}` split, and the automorphism-descent uniqueness corollary; A39
   already proves the project-specific claw exclusion once the Whitney split is
   available.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates

namespace PermGroupBoolean.Q2nono.Q2B2.ExternalAxiomAnalysis

open PermGroupBoolean.Q2nono.Q2B2.Cert

universe u

/-- Machine-readable summary for one external axiom audit entry. -/
structure ExternalAxiomReport where
  name : String
  states : String
  exactness : String
  weakerLiteratureReplacement : String
  constructiveReplacement : String
  citation : String
  downstreamNote : String
deriving Repr

/-- Audit entry for `Cert.DMH_primitive_trichotomy`. -/
def dmhPrimitiveTrichotomyReport : ExternalAxiomReport where
  name := "DMH_primitive_trichotomy (former axiom)"
  states :=
    "Primitive Q is Sym, Alt, in the DMH finite primitive exception list, or has a regular subset."
  exactness :=
    "Application/consequence: DMH Theorem 1 has a D(G)=2 branch; Lean uses the equivalent regular-subset branch."
  weakerLiteratureReplacement :=
    "Round 55a demoted this to explicit DMHPrimitiveTrichotomyHypothesis; a still more direct literature hypothesis would cite Seress regular-set classification plus set-transitive classification."
  constructiveReplacement :=
    "Partial: the 43 exceptions can be explicit finite data; the generic regular-set branch still needs the Seress/CFSG theorem or a formal proof."
  citation :=
    "Devillers-Morgan-Harper 2019, Theorem 1 and Section 3; Seress 1997, Theorem 2 as cited there; DVS 2012, Theorem 2.2."
  downstreamNote :=
    "B2 only consumes the top/alt/regular branches and a routed exception branch."

/-- Audit entry for the former bridge axiom `Cert.DMH_exception_list_B2_external`. -/
def dmhExceptionListReport : ExternalAxiomReport where
  name := "DMH_exception_list_B2_external"
  states :=
    "A local `InDMHFiniteExceptionList Q` witness is a witness for the published DMH finite exception list."
  exactness :=
    "Former project predicate bridge, not a literal published theorem; Round 53c made it theorem-level by definitional aliasing."
  weakerLiteratureReplacement :=
    "Completed for this bridge: the local predicate now aliases the published predicate directly."
  constructiveReplacement :=
    "Remaining constructive work: encode the 43 published actions as Lean data and prove routing case by case."
  citation :=
    "DMH 2019, Theorem 1 and Section 3; Seress 1997 finite primitive no-regular-set list."
  downstreamNote :=
    "The compatibility theorem is used only to feed the explicit `DMHExceptionB2RoutingHypothesis`."

/-- Audit entry for the former axiom `Cert.Babai_DRR`. -/
def babaiDRRReport : ExternalAxiomReport where
  name := "Babai_DRR (former axiom)"
  states :=
    "A supplied BabaiDRRHypothesis says a finite group is a Babai DRR exception or admits a directed Cayley digraph whose automorphism group is its right-regular subgroup."
  exactness :=
    "Close consequence: Babai lists the five exception groups explicitly; Lean now uses that concrete finite isomorphism-membership predicate, and Round 57b made rightRegularSubgroup the concrete right-multiplication permutation subgroup. Round 54a demoted the full split from axiom to theorem-from-hypothesis."
  weakerLiteratureReplacement :=
    "The non-exception implication `not BabaiDRRException R -> exists S, ...` is enough when exception handling is separate; it is exposed as an explicit hypothesis shape."
  constructiveReplacement :=
    "Specific finite groups can be replaced by explicit connection sets and finite automorphism checks; Mathlib has Cayley's theorem but no generic constructive replacement without formalizing Babai."
  citation :=
    "Babai 1980, Periodica Mathematica Hungarica 11(4), Theorem 2.1."
  downstreamNote :=
    "A57 now consumes an explicit BabaiDRRHypothesis; A09 separately exposes small exception certificates."

/-- Audit entry for the former axiom `Cert.GK_primitive_bool_relation_dichotomy`. -/
def gkPrimitiveBoolRelationReport : ExternalAxiomReport where
  name := "GK_primitive_bool_relation_dichotomy (former axiom)"
  states :=
    "A supplied GKPrimitiveBoolRelationDichotomyHypothesis says primitive Q is the automorphism group of a Boolean set-family or is in a GK/DVS exception list."
  exactness :=
    "Consequence-level umbrella: combines DVS primitive relation-group/orbit-closure results with GK's simple-primitive-subgroup theorem. Round 54b demoted this from axiom to theorem-from-hypothesis."
  weakerLiteratureReplacement :=
    "Use DVS Theorem 4.2 and Corollary 4.3 for primitive groups, and GK Section 2 main theorem only for simple primitive subgroup cases."
  constructiveReplacement :=
    "Finite exceptions and concrete Boolean-family witnesses can be encoded; the generic non-exception case still needs the classification proof."
  citation :=
    "Grech-Kisielewicz arXiv:1907.06549v3, Section 2 main displayed Theorem; DVS 2012, Theorem 4.2 and Corollary 4.3."
  downstreamNote :=
    "B2 consumes only the Boolean-family branch and a routed exception branch."

/-- Audit entry for the former bridge axiom `Cert.GK_exception_B2_external`. -/
def gkExceptionListReport : ExternalAxiomReport where
  name := "GK_exception_B2_external (former axiom)"
  states :=
    "A local `InGKBooleanRelationExceptionList Q` witness is a witness for the published GK/DVS exception list."
  exactness :=
    "Former project predicate bridge, not a literal published theorem; Round 54b made it theorem-level by definitional aliasing."
  weakerLiteratureReplacement :=
    "Completed for this bridge: the local predicate now aliases the published predicate directly."
  constructiveReplacement :=
    "Remaining constructive work: encode the finite published exception taxonomy and attach B2 route data for each case."
  citation :=
    "Grech-Kisielewicz 2019, Section 2 main Theorem; DVS 2012, Theorem 4.2 and Corollary 4.3."
  downstreamNote :=
    "The compatibility theorem is used only to feed the explicit `GKExceptionB2RoutingHypothesis`."

/-- Audit entry for the former axiom `Cert.Whitney_line_graph`. -/
def whitneyLineGraphReport : ExternalAxiomReport where
  name := "Whitney_line_graph (former axiom)"
  states :=
    "A supplied WhitneyLineGraphHypothesis gives connected simple graph line-graph reconstruction with the unique K3/K1,3 exception, plus automorphism descent for the graph-cell branch."
  exactness :=
    "Consequence-level opaque proposition supplied explicitly; not yet a typed SimpleGraph theorem in this repository. Round 55b demoted this from axiom to theorem-from-hypothesis."
  weakerLiteratureReplacement :=
    "No Mathlib replacement found in Round 53b; Mathlib has only SimpleGraph.lineGraph, lineGraph_adj_iff_exists, and lineGraph_bot in Mathlib.Combinatorics.SimpleGraph.LineGraph."
  constructiveReplacement :=
    "Formalize Whitney reconstruction for connected simple graphs, including the K3/K1,3 exceptional split and automorphism-descent uniqueness; then restate the certificate as that typed theorem."
  citation :=
    "Whitney 1932, American Journal of Mathematics 54(1), 150-168, doi:10.2307/2371086."
  downstreamNote :=
    "A10/A72/A91 use the Whitney split to get the hidden K3 case; A39 already excludes the K1,3 claw under ConnectedHomogeneousShadow, and BabaiWhitneyAnchors contains a concrete L(K3) ≅ L(K1,3) anchor."

/-- Round 52c through Round 55b reports in certificate-file order for the audited entries. -/
def reports : List ExternalAxiomReport :=
  [ dmhPrimitiveTrichotomyReport
  , dmhExceptionListReport
  , babaiDRRReport
  , gkPrimitiveBoolRelationReport
  , gkExceptionListReport
  , whitneyLineGraphReport
  ]

/-! ## Partial reduction attempts

These definitions do not replace any axiom.  They expose weaker shapes that would
be sufficient for the downstream wrappers if a future round chooses to restate
the external inputs.
-/

/-- DMH trichotomy with the published exception predicate directly in the branch. -/
def DMHPublishedPrimitiveTrichotomyConclusion
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)) : Prop :=
  Q = ⊤ ∨
    Q = alternatingGroup Omega0 ∨
    InPublishedDMHFiniteExceptionList Q ∨
    HasRegularSet Q

/-- Candidate replacement shape for the DMH literature axiom. -/
def DMHPublishedPrimitiveTrichotomyHypothesis : Prop :=
  ∀ {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)),
      MulAction.IsPreprimitive Q Omega0 →
        DMHPublishedPrimitiveTrichotomyConclusion Q

/-- An explicit DMH primitive-trichotomy hypothesis proves the
published-predicate shape; the former local-list bridge is theorem-level after
Round 53c. -/
theorem dmh_published_trichotomy_of_current
    (hDMH : DMHPrimitiveTrichotomyHypothesis.{u})
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0))
    (hPrim : MulAction.IsPreprimitive Q Omega0) :
    DMHPublishedPrimitiveTrichotomyConclusion Q := by
  rcases DMH_primitive_trichotomy hDMH Q hPrim with hTop | hAlt | hExc | hReg
  · exact Or.inl hTop
  · exact Or.inr (Or.inl hAlt)
  · exact Or.inr (Or.inr (Or.inl (DMH_exception_list_B2_external Q hExc)))
  · exact Or.inr (Or.inr (Or.inr hReg))

/-- The exact DMH downstream shape needed after a caller supplies B2 exception routing. -/
def DMHDownstreamConclusion
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)) : Prop :=
  Q = ⊤ ∨
    Q = alternatingGroup Omega0 ∨
    DMHExceptionB2Routed Q ∨
    HasRegularSet Q

/-- A published-predicate DMH trichotomy plus routing is enough for downstream B2. -/
theorem dmh_downstream_from_published_trichotomy
    (hLit : DMHPublishedPrimitiveTrichotomyHypothesis.{u})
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

/-- An explicit DMH primitive-trichotomy hypothesis also proves the
downstream-only shape. -/
theorem dmh_downstream_of_current
    (hDMH : DMHPrimitiveTrichotomyHypothesis.{u})
    (hRoute : DMHExceptionB2RoutingHypothesis.{u})
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0))
    (hPrim : MulAction.IsPreprimitive Q Omega0) :
    DMHDownstreamConclusion Q := by
  rcases dmh_published_trichotomy_of_current hDMH Q hPrim with hTop | hAlt | hPub | hReg
  · exact Or.inl hTop
  · exact Or.inr (Or.inl hAlt)
  · exact Or.inr (Or.inr (Or.inl (hRoute Q hPub)))
  · exact Or.inr (Or.inr (Or.inr hReg))

/-- GK dichotomy with the published exception predicate directly in the branch. -/
def GKPublishedPrimitiveDichotomyConclusion
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)) : Prop :=
  (∃ R : BoolSetFamily Omega0, BoolSetFamily.Aut R = Q) ∨
    InPublishedGKBooleanRelationExceptionList Q

/-- Candidate replacement shape for the GK/DVS literature axiom. -/
def GKPublishedPrimitiveDichotomyHypothesis : Prop :=
  ∀ {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)),
      MulAction.IsPreprimitive Q Omega0 →
        GKPublishedPrimitiveDichotomyConclusion Q

/-- A supplied GK primitive dichotomy proves the published-predicate shape; the
former local-list bridge is theorem-level after Round 54b. -/
theorem gk_published_dichotomy_of_hypothesis
    (hGK : GKPrimitiveBoolRelationDichotomyHypothesis.{u})
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0))
    (hPrim : MulAction.IsPreprimitive Q Omega0) :
    GKPublishedPrimitiveDichotomyConclusion Q := by
  rcases Cert.GK_primitive_bool_relation_dichotomy hGK (Q := Q) hPrim with hBool | hExc
  · exact Or.inl hBool
  · exact Or.inr hExc

/-- The exact GK downstream shape needed after a caller supplies B2 exception routing. -/
def GKDownstreamConclusion
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0)) : Prop :=
  (∃ R : BoolSetFamily Omega0, BoolSetFamily.Aut R = Q) ∨
    GKExceptionB2Routed Q

/-- A published-predicate GK dichotomy plus routing is enough for downstream B2. -/
theorem gk_downstream_from_published_dichotomy
    (hLit : GKPublishedPrimitiveDichotomyHypothesis.{u})
    (hRoute : GKExceptionB2RoutingHypothesis.{u})
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0))
    (hPrim : MulAction.IsPreprimitive Q Omega0) :
    GKDownstreamConclusion Q := by
  rcases hLit Q hPrim with hBool | hPub
  · exact Or.inl hBool
  · exact Or.inr (hRoute Q hPub)

/-- A supplied GK primitive dichotomy plus routing proves the downstream-only shape. -/
theorem gk_downstream_from_split_hypothesis
    (hGK : GKPrimitiveBoolRelationDichotomyHypothesis.{u})
    (hRoute : GKExceptionB2RoutingHypothesis.{u})
    {Omega0 : Type u} [Fintype Omega0] [DecidableEq Omega0]
    (Q : Subgroup (Equiv.Perm Omega0))
    (hPrim : MulAction.IsPreprimitive Q Omega0) :
    GKDownstreamConclusion Q := by
  rcases gk_published_dichotomy_of_hypothesis hGK Q hPrim with hBool | hPub
  · exact Or.inl hBool
  · exact Or.inr (hRoute Q hPub)

/-- The Babai conclusion as consumed by A57 when a Babai hypothesis is supplied. -/
def BabaiDRRConclusion
    (R : Type u) [Fintype R] [Group R] [DecidableEq R] : Prop :=
  BabaiDRRException R ∨
    ∃ S : Set R,
      Digraph.Aut (CayleyDigraph R S) = rightRegularSubgroup R

/-- Candidate non-exception-only replacement shape for the Babai literature axiom. -/
def BabaiNonexceptionDRRHypothesis : Prop :=
  ∀ (R : Type u) [Fintype R] [Group R] [DecidableEq R],
    ¬ BabaiDRRException R →
      ∃ S : Set R,
        Digraph.Aut (CayleyDigraph R S) = rightRegularSubgroup R

/-- A supplied full Babai split implies the non-exception implication shape. -/
theorem babai_nonexception_drr_of_split_hypothesis
    (hBabai : BabaiDRRHypothesis.{u})
    (R : Type u) [Fintype R] [Group R] [DecidableEq R] :
    ¬ BabaiDRRException R →
      ∃ S : Set R,
        Digraph.Aut (CayleyDigraph R S) = rightRegularSubgroup R := by
  intro hNot
  rcases Babai_DRR hBabai R with hExc | hReal
  · exact False.elim (hNot hExc)
  · exact hReal

/-- Classically, the non-exception implication recovers the A57 split. -/
theorem babai_dispatch_from_nonexception_lit
    (hLit : BabaiNonexceptionDRRHypothesis.{u})
    (R : Type u) [Fintype R] [Group R] [DecidableEq R] :
    BabaiDRRConclusion R := by
  classical
  by_cases hExc : BabaiDRRException R
  · exact Or.inl hExc
  · exact Or.inr (hLit R hExc)

/-- A supplied full Babai split directly proves the A57 split. -/
theorem babai_dispatch_from_split_hypothesis
    (hBabai : BabaiDRRHypothesis.{u})
    (R : Type u) [Fintype R] [Group R] [DecidableEq R] :
    BabaiDRRConclusion R :=
  Babai_DRR hBabai R

/-- The Whitney conclusion as consumed when a Whitney hypothesis is supplied. -/
def WhitneyLineGraphConclusion : Prop :=
  WhitneyLineGraphReconstructionStatement

/-- A supplied Whitney reconstruction hypothesis directly proves the former
certificate conclusion. -/
theorem whitney_line_graph_from_hypothesis
    (hWhitney : WhitneyLineGraphHypothesis) :
    WhitneyLineGraphConclusion :=
  Whitney_line_graph hWhitney

end PermGroupBoolean.Q2nono.Q2B2.ExternalAxiomAnalysis

/-
# RelationConstruction.A57_NodeBWrapper — Node B primitive classification axiom-boundary wrapper (MOUNT-1 P6)

## Purpose

MOUNT-1 Payload 6 asks for a Node B dispatcher over the primitive local quotient action
`Q ⤳ Ω`, **reusing existing `Certificates.lean` external axioms** and taking
the project-local DMH/GK exception routings and GK primitive classification as
explicit hypotheses.

This file is that wrapper.  It packages the two existing external-axiom dichotomies
(DMH primitive trichotomy + GK Boolean-relation dichotomy) into typed inductive results
that can be pattern-matched by downstream classification code (Payload 5 `classification5Way_of_NF`),
**without leaking to specific `LocalData`-shaped branch predicates** (`NaturalOrGKBranch` /
`AffineExceptionBranch` / etc. from `A06_LocalFactor`).  Those constructors need `LD`-side
context that this file deliberately does not import — routing typed dispatch results into
`A06` branches is the P5 assembly's job, not P6's.

## Honest boundary

* This file introduces NO new axiom.  It CALLS the theorem-level
  `Cert.DMH_primitive_trichotomy` from an explicit
  `Cert.DMHPrimitiveTrichotomyHypothesis`, the theorem-level
  `Cert.DMH_exception_list_B2_external`,
  the theorem-level `Cert.GK_primitive_bool_relation_dichotomy`,
  the theorem-level `Cert.GK_exception_B2_external`, and the conditional routed
  theorems in `Certificates.lean`.
* The DMH primitive classification, DMH/GK B2 routing clauses, GK primitive
  classification, and Babai DRR theorem are not axioms here;
  callers supply `Cert.DMHPrimitiveTrichotomyHypothesis`,
  `Cert.DMHExceptionB2RoutingHypothesis`,
  `Cert.GKPrimitiveBoolRelationDichotomyHypothesis`,
  `Cert.GKExceptionB2RoutingHypothesis`, and `Cert.BabaiDRRHypothesis`.
* The two dispatcher theorems' `#print axioms` cones will list the Cert axioms they
  actually consume.  That is expected and correct: the Cert list is the axiom ledger of
  Node B, exposed transparently rather than opaquely re-wrapped as a fresh axiom.
* The typed result `PrimitiveNodeBResult` is a Lean `inductive`, **not** an axiom or an
  opaque predicate.  Its constructors carry the exact Cert-produced witnesses.

## Ledger seam

Axiom-boundary wrapper.  Imports `Certificates.lean` only (via `A03_External` or direct).
No modification to any existing axiom.  NO `sorry`, NO `admit`, NO new `axiom`, NO
`opaque`, NO `native_decide`, NO `True`, NO `Cert.*` new declaration (only USES existing).
Expected `#print axioms` cones: the specific Cert declarations each dispatcher actually
consumes, plus the standard `[propext, Classical.choice, Quot.sound]` from the Lean core.
Cert count invariant: **9** (2026-07-03: Round 53a replaced 3 Witt
block_size axioms by `native_decide` theorems using concrete
Golay-derived `Witt24/23/22Blocks` Finsets; Round 53c eliminated
`DMH_exception_list_B2_external` as an axiom by making the project DMH
list predicate a definitional alias of the published-list predicate;
Round 54a demoted `Cert.Babai_DRR` to theorem-from-hypothesis; Round
54b demoted `Cert.GK_primitive_bool_relation_dichotomy` to
theorem-from-hypothesis and eliminated the GK local-list bridge the same
way as the DMH bridge; Round 55a demoted
`Cert.DMH_primitive_trichotomy` to theorem-from-hypothesis).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Certificates

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace NodeBWrapper

open PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert

/-! ### A57.1 : DMH-side typed result. -/

/-- **A57.1 — `DMHNodeBResult`**: the typed Lean packaging of the four-way outcome
`Cert.DMH_primitive_trichotomy` produces from an explicit
`Cert.DMHPrimitiveTrichotomyHypothesis` on a primitive `Q ⤳ Ω₀`.  Each
constructor carries the exact witness the supplied theorem hands back.  This is
a `Prop`-valued inductive because the constituent witnesses (`Q = ⊤`,
`HasRegularSet Q`, `DMHExceptionB2Routed Q`) are all `Prop`. -/
inductive DMHNodeBResult {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop where
  /-- `Q` is the full symmetric group. -/
  | natural_top : Q = ⊤ → DMHNodeBResult Q
  /-- `Q` is the alternating group. -/
  | natural_alt : Q = alternatingGroup Ω₀ → DMHNodeBResult Q
  /-- `Q` is a DMH finite exception whose B2 routing has been consumed. -/
  | dmh_exception_routed : DMHExceptionB2Routed Q → DMHNodeBResult Q
  /-- `Q` has a regular subset (Cayley-like / DRR route). -/
  | regular : HasRegularSet Q → DMHNodeBResult Q

/-- **A57.1 — `primitiveNodeB_dispatch_DMH`**: the DMH-side Node B dispatcher.
Consumes explicit `Cert.DMHPrimitiveTrichotomyHypothesis` data and, on the
exception case, the conditional `Cert.DMH_exception_list_B2_routed` theorem
with caller-supplied `hDMHRoute`.  Returns a `DMHNodeBResult` — a typed 4-way
choice for downstream classification.

Axiom cone (expected): standard only plus whatever axioms occur in the caller's
supplied DMH primitive-classification hypothesis.  The finite-list bridge is
theorem-level after Round 53c; the B2 routing itself is a theorem hypothesis,
not an axiom. -/
theorem primitiveNodeB_dispatch_DMH
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (hDMHPrimitive :
      PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.DMHPrimitiveTrichotomyHypothesis.{u})
    (hDMHRoute :
      PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.DMHExceptionB2RoutingHypothesis.{u})
    (Q : Subgroup (Equiv.Perm Ω₀))
    (hPrim : MulAction.IsPreprimitive Q Ω₀) :
    DMHNodeBResult Q := by
  rcases DMH_primitive_trichotomy hDMHPrimitive Q hPrim with hTop | hAlt | hFinite | hReg
  · exact .natural_top hTop
  · exact .natural_alt hAlt
  · exact .dmh_exception_routed (DMH_exception_list_B2_routed hDMHRoute Q hFinite)
  · exact .regular hReg

/-! ### A57.2 : GK-side typed result. -/

/-- **A57.2 — `GKNodeBResult`**: the typed Lean packaging of the two-way GK
Boolean-relation outcome produced from an explicit
`Cert.GKPrimitiveBoolRelationDichotomyHypothesis` on a primitive `Q ⤳ Ω₀`.
Either `Q` is realized as the automorphism group of a Boolean set-family (the
visible Hom-label route), or it falls into the GK exception list with routing
already applied. -/
inductive GKNodeBResult {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) : Prop where
  /-- `Q` is the automorphism group of some Boolean set-family on `Ω₀`. -/
  | bool_family_aut : (∃ R : BoolSetFamily Ω₀, BoolSetFamily.Aut R = Q) →
      GKNodeBResult Q
  /-- `Q` is a GK Boolean-relation exception whose B2 routing has been consumed. -/
  | gk_exception_routed : GKExceptionB2Routed Q → GKNodeBResult Q

/-- **A57.2 — `primitiveNodeB_dispatch_GK`**: the GK-side Node B dispatcher.
Consumes explicit `Cert.GKPrimitiveBoolRelationDichotomyHypothesis` data and,
on the exception case, the conditional `Cert.GK_exception_B2_routed` theorem
with caller-supplied `hGKRoute`.  Returns a `GKNodeBResult` — a typed 2-way
choice.

Axiom cone (expected): standard only plus whatever axioms occur in the caller's
supplied GK primitive-classification hypothesis.  The GK exception-list bridge
is theorem-level after Round 54b; the B2 routing itself is a theorem
hypothesis, not an axiom. -/
theorem primitiveNodeB_dispatch_GK
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (hGKPrimitive :
      PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.GKPrimitiveBoolRelationDichotomyHypothesis.{u})
    (hGKRoute :
      PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.GKExceptionB2RoutingHypothesis.{u})
    (Q : Subgroup (Equiv.Perm Ω₀))
    (hPrim : MulAction.IsPreprimitive Q Ω₀) :
    GKNodeBResult Q := by
  rcases Cert.GK_primitive_bool_relation_dichotomy hGKPrimitive (Q := Q) hPrim with hBool | hExc
  · exact .bool_family_aut hBool
  · exact .gk_exception_routed (GK_exception_B2_routed hGKRoute Q hExc)

/-! ### A57.3 : Babai DRR-side typed result (regular-quotient sub-dispatch). -/

/-- **A57.3 — `BabaiNodeBResult`**: typed Lean packaging of a supplied
`Cert.BabaiDRRHypothesis` for a group `R`.  Either `R` is one of the five
DRR exceptions, or an explicit connection set witnesses the directed regular
representation.  Used as the sub-dispatch inside the `regular` case of
`DMHNodeBResult` when the caller wants finer-grained DRR data. -/
inductive BabaiNodeBResult (R : Type u) [Fintype R] [Group R] [DecidableEq R] : Prop where
  /-- `R` is one of the five Babai-DRR exceptions (`Q8, V4, C2^3, C2^4, C3^2`). -/
  | drr_exception : BabaiDRRException R → BabaiNodeBResult R
  /-- Some connection set witnesses the directed regular representation. -/
  | drr_realized : (∃ S : Set R, Digraph.Aut (CayleyDigraph R S) = rightRegularSubgroup R) →
      BabaiNodeBResult R

/-- **A57.3 — `primitiveNodeB_dispatch_Babai`**: the Babai-DRR sub-dispatcher.
Consumes an explicit `Cert.BabaiDRRHypothesis`; it does not depend on a
project-local Babai axiom.  This is an optional refinement of the `regular`
case of `primitiveNodeB_dispatch_DMH` — call it when the downstream code needs
to distinguish `V4`/`Q8` etc. from generic DRR groups.

Axiom cone (expected): standard only plus whatever axioms occur in the caller's
supplied hypothesis.  **No new axiom.** -/
theorem primitiveNodeB_dispatch_Babai
    (hBabai : PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.BabaiDRRHypothesis.{u})
    (R : Type u) [Fintype R] [Group R] [DecidableEq R] :
    BabaiNodeBResult R := by
  rcases Babai_DRR hBabai R with hExc | hReal
  · exact .drr_exception hExc
  · exact .drr_realized hReal

end NodeBWrapper

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

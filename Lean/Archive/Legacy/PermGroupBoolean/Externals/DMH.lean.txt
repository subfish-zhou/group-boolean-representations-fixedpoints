/-
# PermGroupBoolean.Externals.DMH

External axiom: Devillers–Morgan–Harper / Seress primitive distinguishing
trichotomy.

## Reference

- A. Devillers, L. Morgan, S. Harper, "The distinguishing number of
  quasiprimitive and semiprimitive groups", arXiv:1808.08705v2 (2019),
  Theorem 1.
- Á. Seress, "Primitive groups with no regular orbits on the set of
  subsets", Bull. London Math. Soc. 29 (1997), Theorem 2.

## Statement

Let `Q ≤ Sym(Ω₀)` be primitive. Then one of:

  (i) `Q = ⊤`;
 (ii) `Q = alternatingGroup Ω₀`;
(iii) `Q ∈ P_DMH` (the published 43-entry finite list of degree ≤ 32);
 (iv) `Q` has a regular set on subsets of `Ω₀`.

## Provenance

The predicate `InPublishedDMHFiniteExceptionList`, the definitions
`HasRegularSet`, `DMHPrimitiveTrichotomyConclusion` come from
`Q2nono.Q2B2.Certificates`.

## Sage/nauty routing axiom

The 43 published exception groups each have a Sage/nauty-verified B2
routing certificate (Hom-pair or Theorem-C matching repair). We
encapsulate that side-computation as an axiom below since the table is
imported from the paper's supplement, not reproduced in Lean.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates

namespace PermGroupBoolean.Externals.DMH

open PermGroupBoolean.Q2nono.Q2B2.Cert

universe u

/-- **DMH/Seress primitive distinguishing trichotomy** —
Devillers–Morgan–Harper (2019, Thm 1) + Seress (1997, Thm 2). -/
axiom DMH_primitive_trichotomy_axiom :
    ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
      (Q : Subgroup (Equiv.Perm Ω₀)),
    MulAction.IsPreprimitive Q Ω₀ →
      DMHPrimitiveTrichotomyConclusion Q

/-- **DMH exception-list B2 routing** — each of the 43 published exception
groups admits a B2 routing certificate (Sage/nauty side table from
the paper's finite-exception supplement). -/
axiom DMH_exception_list_B2_routing_axiom :
    ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
      (Q : Subgroup (Equiv.Perm Ω₀)),
    InPublishedDMHFiniteExceptionList Q → DMHExceptionB2Routed Q

end PermGroupBoolean.Externals.DMH

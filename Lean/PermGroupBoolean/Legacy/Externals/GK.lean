/-
# PermGroupBoolean.Externals.GK

External axioms: Grech–Kisielewicz / Dalla Volta–Siemons primitive
Boolean-relation dichotomy + exception-list B2 routing.

## References

- M. Grech, A. Kisielewicz, "Subgroups of simple primitive permutation
  groups defined by unordered relations", arXiv:1907.06549v3 (2019),
  Theorem 6.1 / main classification.
- M. Dalla Volta, J. Siemons, "Orbit equivalence and permutation groups
  defined by unordered relations", Journal of Algebraic Combinatorics
  35 (2012).

## Statement (dichotomy)

A primitive finite permutation group is either definable as the
automorphism group of some Boolean set-family on `Ω₀`, or belongs to
the GK exception list.

The GK/DVS statement uses **Boolean set-families** (`Set (Finset Ω)`),
not ordered k-tuples (which would prove a strictly stronger statement).

## Provenance

The predicates `InPublishedGKBooleanRelationExceptionList`,
`GKExceptionB2Routed`, `GKPrimitiveBoolRelationDichotomyConclusion`
come from `Q2nono.Q2B2.Certificates`.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates

namespace PermGroupBoolean.Externals.GK

open PermGroupBoolean.Q2nono.Q2B2.Cert

universe u

/-- **GK/DVS primitive Boolean-relation dichotomy** —
Grech–Kisielewicz (2019, arXiv:1907.06549v3, Thm 6.1) +
Dalla Volta–Siemons (2012). -/
axiom GK_primitive_bool_relation_dichotomy_axiom :
    ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
      (Q : Subgroup (Equiv.Perm Ω₀)),
    MulAction.IsPreprimitive Q Ω₀ →
      GKPrimitiveBoolRelationDichotomyConclusion Q

/-- **GK exception-list B2 routing** — each GK exception admits a B2 routing
certificate (explicit Hom-pair, Theorem-C matching repair, or Boolean-closure
larger contradiction with K(G)=G). Side computation from the published
supplement. -/
axiom GK_exception_list_B2_routing_axiom :
    ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
      (Q : Subgroup (Equiv.Perm Ω₀)),
    InPublishedGKBooleanRelationExceptionList Q → GKExceptionB2Routed Q

end PermGroupBoolean.Externals.GK

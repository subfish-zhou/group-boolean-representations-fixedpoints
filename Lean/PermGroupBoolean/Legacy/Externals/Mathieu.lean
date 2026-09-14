/-
# PermGroupBoolean.Externals.Mathieu

External axiom: Mathieu tail B2 routing.

## References

- E. Witt, "Über Steinersche Systeme", Abh. Math. Sem. Univ. Hamburg
  12 (1938).
- J. H. Conway, N. J. A. Sloane, "Sphere Packings, Lattices and Groups",
  Ch. 10: `M24 = Aut(S(5,8,24))`, `M23 = Aut(S(4,7,23))`; smaller
  Mathieu groups obtained as point/block stabilizer descendants.

## Statement

Each of the smaller Mathieu tail groups `M11`, `M12`, `M22` admits
a B2 routing certificate (Sage/nauty side computation from the
standard Witt/Steiner system supplement).

## Provenance

The predicate `MathieuTailB2Routed` and the inductive
`InPublishedMathieuTail` come from `Q2nono.Q2B2.Certificates`.

Note: the smaller Mathieu group membership facts (`M11`, `M12`, `M22`)
are constructive Lean theorems in `Q2B2.Certificates.Mathieu_tail_B2_external`
—— those are NOT axioms. The axiom below encodes only the B2 routing
consequence for the tail.

The larger Mathieu groups (`M23`, `M24`) and the Witt automorphism
equalities are handled by `Q2B2.AutWittAnalysis` outside this file.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates

namespace PermGroupBoolean.Externals.Mathieu

open PermGroupBoolean.Q2nono.Q2B2.Cert

/-- **Mathieu smaller tail B2 routing** — each of `M11`, `M12`, `M22`
admits a B2 routing certificate. Sage/nauty side computation from the
standard Witt/Steiner system supplement (Witt 1938; Conway–Sloane Ch. 10). -/
axiom Mathieu_tail_B2_routing_axiom :
    ∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))),
      InPublishedMathieuTail n G → MathieuTailB2Routed n G

end PermGroupBoolean.Externals.Mathieu

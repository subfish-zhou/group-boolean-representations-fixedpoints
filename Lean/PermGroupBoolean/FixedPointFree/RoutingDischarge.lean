/-
# FixedPointFree/RoutingDischarge.lean — formal reduction of branch routing to recoverability

This module records the non-circular part of the former branch-valued
`qcertRouting` elimination.

The 5-way `QCertBranch` wrapper adds no extra Lean content once a
`RecoverableActiveBaseSelection G` is available: such a selection is exactly a
pre-assembled `TensorDiagonalAssemblyCert G`, hence gives the tensor/diagonal
branch. Conversely, `Routing.lean` already proves that any branch gives a
recoverable selection.

Thus eliminating the old branch-valued routing target is equivalent to proving
the direct finite
selection theorem

```
G ≠ ⊥ → KActExact G → RecoverableActiveBaseSelection G
```

without using any branch-routing axiom. The remaining missing content is the
classification/finite-certificate production of a pairwise-disjoint exact
active label family.
-/

import PermGroupBoolean.FixedPointFree.Routing

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

variable {n : ℕ}

/-- Any already-recoverable active base selection can be viewed as the
tensor/diagonal QCert branch. -/
theorem qcertBranch_of_recoverable
    (G : Subgroup (Equiv.Perm (Fin n))) :
    RecoverableActiveBaseSelection G → QCertBranch G := by
  rintro ⟨labels, hNonempty, hDisjoint, hExact⟩
  exact QCertBranch.tensorDiagonal
    ⟨labels, hNonempty, hDisjoint, hExact⟩

/-- For a fixed subgroup, the branch-routing target is equivalent to the direct
recoverability target. This theorem is intentionally hypothesis-parametric:
it does not use any external routing axiom. -/
theorem qcertRoutingTarget_iff_recoverableTarget
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (G ≠ ⊥ → KActExact G → QCertBranch G) ↔
      (G ≠ ⊥ → KActExact G → RecoverableActiveBaseSelection G) := by
  constructor
  · intro hRoute hG hK
    exact qcertBranch_to_recoverable G (hRoute hG hK)
  · intro hRec hG hK
    exact qcertBranch_of_recoverable G (hRec hG hK)

end PermGroupBoolean.FixedPointFree

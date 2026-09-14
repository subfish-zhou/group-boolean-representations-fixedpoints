/-
# FixedPointFree/RelationDomainDischarge.lean — Layer 3 W9: discharge relationDomain_to_recoverable

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W9
Trigger: Noi 2026-07-02 audit (`2026-07-02-noi-audit-yachiyo-fixedPointFree-W8.md`) §5-§6
directed W9 = RelationDomain interface adjustment + discharge via label-cover
fields. Uses W8-factored generic lower-bound helper
`subgroup_le_residualGraphStab_of_labels` + W6a residual-exact helper +
new `RelationDomainCert.labels + selected_eq_complementDomain` fields.

## Cone effect

Before W9: `relationDomain_to_recoverable` axiom.
After W9: theorem. Round 58a later makes the direct QCert boundary
hypothesis-parametric, so this conversion contributes no project axiom.
-/

import PermGroupBoolean.FixedPointFree.Definitions
import PermGroupBoolean.FixedPointFree.Cert
import PermGroupBoolean.FixedPointFree.Bridge2Helpers

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- **`relationDomain_to_recoverable_from_cert`** (Layer 3 W9, 0 sorry).

Uses the W9 label-cover fields (`labels`, `labels_nonempty`,
`labels_disjoint`, `selected_eq_complementDomain`) plus
`c.graphStab_exact` to produce a `RecoverableActiveBaseSelection` witness.

Selected exactness is derived by rewriting `selected_eq_complementDomain`
then applying `c.graphStab_exact`. Residual exactness follows from
`graphStab_residual_eq_G_of_selected_le` (W9 packaging in Bridge2Helpers). -/
theorem relationDomain_to_recoverable_from_cert
    {G : Subgroup (Equiv.Perm (Fin n))} (c : RelationDomainCert G) :
    RecoverableActiveBaseSelection G := by
  refine ⟨c.labels, c.labels_nonempty, c.labels_disjoint, ?_⟩
  -- Step 1: selectedGraph c.labels = complementDomainGraph c.D  (from c.selected_eq_complementDomain)
  have hSelExact : graphStabIn (outsideStab G) (selectedGraph c.labels) = G := by
    rw [c.selected_eq_complementDomain]
    exact c.graphStab_exact
  have hSelLe : graphStabIn (outsideStab G) (selectedGraph c.labels) ≤ G :=
    le_of_eq hSelExact
  -- Step 2: residual exactness via W9 packaging.
  exact graphStab_residual_eq_G_of_selected_le c.labels hSelLe

end PermGroupBoolean.FixedPointFree

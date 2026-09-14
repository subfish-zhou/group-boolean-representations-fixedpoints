/-
# FixedPointFree/Routing.lean — QCertBranch inductive + branch conversions (W4/R42a)

Author: 八千代 (Yachiyo)
Date: 2026-07-02 (W3 initial → W4 real cert structures)
Trigger: Noi 2026-07-02 audit (§3-§4 shape, W4 order §8) locked
Layer 2 split. W3 landed with 4 placeholder `True` defs; W4 promotes them
to the 5 real cert structures in `Cert.lean` per noi §5.1/§5.3/§5.4/§5.5.

## W4 improvements over W3

- Deleted 4 placeholder Prop defs (`RelationDomainCert / RegularDRRCert /
  FiniteStabilizerCert / TensorDiagonalAssemblyCert := True`); now imports
  real Type-valued structures from `Cert.lean`.
- `regularDRR_to_recoverable` demoted from axiom to **theorem** via
  `regularDRR_to_recoverable (c) := homPair_to_recoverable c.homPair`
  (per noi §5.3 wrapper reduction).
- 5 conversion axioms → **0 conversion axioms**.
- Round 42a deleted the branch-valued routing axiom from this file.

## Axiom cone contribution (R42a)

This file contributes no project axiom. It keeps the 5-way `QCertBranch`
type and proves that each branch converts to `RecoverableActiveBaseSelection`.
The remaining recoverability boundary is now the explicit
`QCertRecoverabilityHypothesis` in `QCertLiterature.lean`, consumed by
`QCert.lean` through a theorem-level compatibility wrapper.

`RoutingDischarge.lean` records that, once these conversions are theorem-level,
the old branch-valued routing target is equivalent to the direct recoverability
target.
-/

import PermGroupBoolean.FixedPointFree.Definitions
import PermGroupBoolean.FixedPointFree.Cert
import PermGroupBoolean.FixedPointFree.HomPairDischarge -- W7: homPair_to_recoverable now theorem
import PermGroupBoolean.FixedPointFree.FiniteStabDischarge -- W8: finiteStab_to_recoverable now theorem
import PermGroupBoolean.FixedPointFree.RelationDomainDischarge -- W9: relationDomain_to_recoverable now theorem

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

variable {n : ℕ}

/-! ## Section B — `QCertBranch` inductive (5-way, noi §3 shape) -/

/-- **`QCertBranch G`** — a typed certificate target: one of the 5 certificate
types applies. Each branch has a conversion to
`RecoverableActiveBaseSelection`. Round 42a removed the external branch
producer from this file; the remaining external boundary is direct
recoverability in `QCertLiterature.lean`. -/
inductive QCertBranch (G : Subgroup (Equiv.Perm (Fin n))) : Prop
  | relationDomain : RelationDomainCert G → QCertBranch G
  | homPair : HomPairCert G → QCertBranch G
  | regularDRR : RegularDRRCert G → QCertBranch G
  | finiteStab : FiniteStabilizerCert G → QCertBranch G
  | tensorDiagonal : TensorDiagonalAssemblyCert G → QCertBranch G

/-! ## Section R — Branch conversion theorems -/

/-- **`homPair_to_recoverable`** — Layer 3 W7 **theorem** (was axiom at W3-W6b).

Discharged via `homPair_to_recoverable_from_homPair` in `HomPairDischarge.lean`:
constructs `homPairActiveLabel c : ActiveFixedPointFreeLabel G` from the certificate's
`(A, B, wellDefined)`, uses `[α]` as label family, and transports selected
exactness (from `c.graphStab_exact`) through `graphStab_residual_le_of_selected_le`
+ label G-equivariance to residual exactness. -/
theorem homPair_to_recoverable {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    HomPairCert G → RecoverableActiveBaseSelection G :=
  homPair_to_recoverable_from_homPair

/-- **`relationDomain_to_recoverable`** — Layer 3 W9 **theorem** (was axiom).

Discharged via `relationDomain_to_recoverable_from_cert` in
`RelationDomainDischarge.lean`. Uses `c.labels + selected_eq_complementDomain`
label-cover fields (W9 interface adjustment per noi §6.1) plus
`c.graphStab_exact` to transport selected exactness through the W9
packaging `graphStab_residual_eq_G_of_selected_le`. -/
theorem relationDomain_to_recoverable {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) :
    RelationDomainCert G → RecoverableActiveBaseSelection G :=
  relationDomain_to_recoverable_from_cert

/-- **`regularDRR_to_recoverable`** — Layer 2 **theorem** (not axiom, W4).

Follows noi §5.3 wrapper reduction: `RegularDRRCert G` contains a
`HomPairCert G` field directly, so we compose with `homPair_to_recoverable`. -/
theorem regularDRR_to_recoverable {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) :
    RegularDRRCert G → RecoverableActiveBaseSelection G := fun c =>
  homPair_to_recoverable G c.homPair

/-- **`finiteStab_to_recoverable`** — Layer 3 W8 **theorem** (was axiom).

Discharged via `finiteStab_to_recoverable_from_finiteStab` in
`FiniteStabDischarge.lean` (multi-pair analogue of W7 HomPair discharge).
Uses `finiteStabLabels c` as label family, transports selected exactness
(from `c.graphStab_exact` via `orbitalUnionGraph = selectedGraph labels`)
to residual exactness via `graphStab_residual_le_of_selected_le`. -/
theorem finiteStab_to_recoverable {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) :
    FiniteStabilizerCert G → RecoverableActiveBaseSelection G :=
  finiteStab_to_recoverable_from_finiteStab

/-- **`tensorDiagonal_to_recoverable`** — Layer 3 W23 THEOREM (was axiom).

Given a `TensorDiagonalAssemblyCert G` with `assembledLabels + assembled_disjoint
+ assembled_exact`, produce a `RecoverableActiveBaseSelection` witness by
`⟨c.assembledLabels, c.nonempty_labels, c.assembled_disjoint, c.assembled_exact⟩`.

Layer 3 discharge (W23 2026-07-02): this is trivial from the pre-assembled
structure — essentially unwrapping. The `TensorDiagonalAssemblyCert` fields
were designed to exactly match `RecoverableActiveBaseSelection` fields, so
the axiom was really just a placeholder for the assembly convention. -/
theorem tensorDiagonal_to_recoverable {n : ℕ}
    (_G : Subgroup (Equiv.Perm (Fin n))) :
    TensorDiagonalAssemblyCert _G → RecoverableActiveBaseSelection _G := by
  intro c
  refine ⟨c.assembledLabels, c.nonempty_labels, c.assembled_disjoint,
    c.assembled_exact⟩

/-! ## Section D — `qcertBranch_to_recoverable` dispatcher (theorem, not axiom) -/

/-- **Case dispatcher**: any `QCertBranch G` gives `RecoverableActiveBaseSelection G`
by 5-way case-split calling the appropriate conversion. -/
theorem qcertBranch_to_recoverable {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (b : QCertBranch G) :
    RecoverableActiveBaseSelection G := by
  cases b with
  | relationDomain c => exact relationDomain_to_recoverable G c
  | homPair c => exact homPair_to_recoverable G c
  | regularDRR c => exact regularDRR_to_recoverable G c
  | finiteStab c => exact finiteStab_to_recoverable G c
  | tensorDiagonal c => exact tensorDiagonal_to_recoverable G c

end PermGroupBoolean.FixedPointFree

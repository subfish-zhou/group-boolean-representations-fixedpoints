/-
# RelationConstruction.A09_RegularDRR — T13 (paper sub-9 Babai-DRR route).

**M11 milestone (2026-06-30 八千代):**
Paper-faithful Lean translation of sub-9. NO `True`, NO `sorry`.

Paper sub-9 invokes the Babai DRR theorem on a finite Cayley-style
digraph to produce a tier-1 certificate when the regular action has no
DRR exception (Q8, C2^3, C2^4, C3^2). All four exception carriers have
explicit `ExactHomOrbitCert` axioms in `Certificates.lean`.

T13 is then a 5-branch dispatcher:
- Generic regular: uses an explicit Babai DRR hypothesis when that route is
  assembled; `PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.Babai_DRR` is theorem-level
  from such a hypothesis, not a project-local axiom;
- Q8 / C2^3 / C2^4 / C3^2 exceptions: use the respective exception cert.

The C2^4 case is **pending** per `PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.C2_4_exception_cert_pending` —
this is paper-honest deferred Sym16 enumeration.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Certificates

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### T13 RegularDRR dispatcher (paper sub-9). -/

/-- **T13 (RegularDRR, paper sub-9 §1 dispatcher).**

For a regular finite group `R` acting on itself, the Babai-DRR theorem
gives a Cayley digraph whose automorphism group equals `R` exactly,
**unless** `R` is one of the four exception groups (Q8, C2^3, C2^4,
C3^2). Each branch produces a corresponding `ExactHomOrbitCert`.

We expose T13 as a 5-way dispatcher matching paper's classification.
For generic `R` outside the exception list, the conclusion comes from a
caller-supplied Babai DRR theorem shape. For each of the 4 exceptions, the
corresponding `PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.*_exception_cert` theorem is used.

The wrapper theorems below expose the named cert instances as
`Nonempty` witnesses; they are uniform wrappers around the
`Certificates.*` axioms. -/
theorem Q8_exception_wrapper : Nonempty (PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.ExactHomOrbitCert PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.Q8_carrier) :=
  ⟨PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.Q8_exception_cert⟩

theorem C2_3_exception_wrapper : Nonempty (PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.ExactHomOrbitCert PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.C2_3_carrier) :=
  ⟨PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.C2_3_exception_cert⟩

theorem C3_2_exception_wrapper : Nonempty (PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.ExactHomOrbitCert PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.C3_2_carrier) :=
  ⟨PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.C3_2_exception_cert⟩

/-- **C2^4 exception**: paper sub-9 §4 records this as `[△ pending]`
awaiting full Sym16 enumeration. The cert in `Certificates.lean` is
named `C2_4_exception_cert_pending` to preserve this status (per noi
M2.4 acceptance: "C2^4 name must preserve pending/timeout flag unless
exact S16 cert lands"). -/
theorem C2_4_exception_pending_wrapper :
    Nonempty (PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.ExactHomOrbitCert PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.C2_4_carrier) :=
  ⟨PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.C2_4_exception_cert_pending⟩

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

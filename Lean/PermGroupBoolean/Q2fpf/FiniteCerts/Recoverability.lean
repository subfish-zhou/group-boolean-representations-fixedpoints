/-
# Q2fpf/FiniteCerts/Recoverability.lean -- aggregate finite QCert cases

This file packages the concrete finite certificates that already construct
`RecoverableActiveBaseSelection` witnesses.  It is intentionally a small
dispatcher over theorem-level finite files; it introduces no external axiom.
-/

import PermGroupBoolean.Q2fpf.FiniteCerts.C2_3
import PermGroupBoolean.Q2fpf.FiniteCerts.C2_4
import PermGroupBoolean.Q2fpf.FiniteCerts.C3_2
import PermGroupBoolean.Q2fpf.FiniteCerts.C4
import PermGroupBoolean.Q2fpf.FiniteCerts.C5
import PermGroupBoolean.Q2fpf.FiniteCerts.C6
import PermGroupBoolean.Q2fpf.FiniteCerts.C7
import PermGroupBoolean.Q2fpf.FiniteCerts.D4
import PermGroupBoolean.Q2fpf.FiniteCerts.D5
import PermGroupBoolean.Q2fpf.FiniteCerts.D6
import PermGroupBoolean.Q2fpf.FiniteCerts.Q8
import PermGroupBoolean.Q2fpf.FiniteCerts.S3
import PermGroupBoolean.Q2fpf.FiniteCerts.S4
import PermGroupBoolean.Q2fpf.FiniteCerts.V4

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

/-- The concrete finite QCert models for which this subtree already has a
Lean-checked `RecoverableActiveBaseSelection` witness.

This is deliberately an exact-model predicate: it covers the named subgroups as
defined in `Q2fpf/FiniteCerts/*`, not arbitrary conjugate or merely isomorphic
copies.  Those still belong to the remaining general classification boundary
until transport/classification lemmas are added. -/
inductive KnownFiniteRecoverabilityCase :
    {n : ℕ} → Subgroup (Equiv.Perm (Fin n)) → Prop
  | c23 : KnownFiniteRecoverabilityCase FiniteCerts.C23
  | c24 : KnownFiniteRecoverabilityCase FiniteCerts.C24
  | c32 : KnownFiniteRecoverabilityCase FiniteCerts.C32
  | c4 : KnownFiniteRecoverabilityCase FiniteCerts.C4
  | c5 : KnownFiniteRecoverabilityCase FiniteCerts.C5
  | c6 : KnownFiniteRecoverabilityCase FiniteCerts.C6
  | c7 : KnownFiniteRecoverabilityCase FiniteCerts.C7
  | d4 : KnownFiniteRecoverabilityCase FiniteCerts.D4
  | d5 : KnownFiniteRecoverabilityCase FiniteCerts.D5
  | d6 : KnownFiniteRecoverabilityCase FiniteCerts.D6
  | q8 : KnownFiniteRecoverabilityCase FiniteCerts.Q8
  | s3 : KnownFiniteRecoverabilityCase FiniteCerts.S3
  | s4 : KnownFiniteRecoverabilityCase FiniteCerts.S4
  | v4 : KnownFiniteRecoverabilityCase FiniteCerts.V4_group

/-- Each known finite QCert model is recoverable constructively from its
checked finite certificate. -/
theorem recoverable_of_knownFiniteRecoverabilityCase
    {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (h : KnownFiniteRecoverabilityCase G) :
    RecoverableActiveBaseSelection G := by
  cases h with
  | c23 => exact FiniteCerts.C23_recoverable
  | c24 => exact FiniteCerts.C24_recoverable
  | c32 => exact FiniteCerts.C32_recoverable
  | c4 => exact FiniteCerts.C4_recoverable
  | c5 => exact FiniteCerts.C5_recoverable
  | c6 => exact FiniteCerts.C6_recoverable
  | c7 => exact FiniteCerts.C7_recoverable
  | d4 => exact FiniteCerts.D4_recoverable
  | d5 => exact FiniteCerts.D5_recoverable
  | d6 => exact FiniteCerts.D6_recoverable
  | q8 => exact FiniteCerts.Q8_recoverable
  | s3 => exact FiniteCerts.S3_recoverable
  | s4 => exact FiniteCerts.S4_recoverable
  | v4 => exact FiniteCerts.V4_recoverable

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.FiniteCerts.Recoverability
import PermGroupBoolean.Q2fpf.LiteralConjugacyTransport

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

/-!
# Q2fpf/FiniteCerts/RecoverabilityConjugacy

The finite recoverability ledger is closed under same-carrier relabeling.
-/

/-- A subgroup is a relabeling of one of the finite ledger's canonical models. -/
def KnownFiniteRecoverabilityConjugacyCase {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ (canonical : Subgroup (Equiv.Perm (Fin n)))
    (e : Equiv.Perm (Fin n)),
    KnownFiniteRecoverabilityCase canonical ∧
      G = relabelSubgroup e canonical

/-- Every finite ledger case remains recoverable on the same carrier after
relabeling. -/
theorem recoverable_of_knownFiniteRecoverabilityConjugacyCase
    {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (h : KnownFiniteRecoverabilityConjugacyCase G) :
    RecoverableActiveBaseSelection G := by
  rcases h with ⟨canonical, e, hcanonical, rfl⟩
  exact RecoverableActiveBaseSelection.relabel e
    (recoverable_of_knownFiniteRecoverabilityCase hcanonical)

end PermGroupBoolean.Q2fpf

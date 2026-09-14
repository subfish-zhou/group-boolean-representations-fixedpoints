/- QCertRecoverabilityHypothesis是未闭项目义务，不是本交付核准的已发表结论。具体有限certificates保留；以下参数化接口数学未修改。 原历史说明见 Archive/Legacy。 -/

import PermGroupBoolean.Q2fpf.Definitions
import PermGroupBoolean.Q2fpf.FiniteCerts.RecoverabilityConjugacy

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

/-- Caller-supplied QCert recoverability hypothesis, narrowed to the
non-finite remainder actually used by the Q2fpf consumer.

This is the replacement for the former branch-valued `qcertRouting` axiom.
It does not assert `FPFRepresentable -> NoNoRepresentable`, does not import
Q2nono, and does not manufacture a `QCertBranch`; it names only the
published/certified classification consequence still needed downstream after
the named concrete finite certificate models have been discharged in Lean:

if `G` is nontrivial, `n` is nonzero, `KActExact G` holds, and `G` is not in
the same-carrier conjugacy closure of the finite certificates, then
there is a finite active FPF label selection whose residual graph has exact
stabilizer `G` inside `outsideStab G`.
-/
def QCertRecoverabilityHypothesis : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → KActExact G → ¬ KnownFiniteRecoverabilityConjugacyCase G →
      RecoverableActiveBaseSelection G

/-- The former exact-model boundary, retained as a source-compatible type
alias for callers that still provide the old hypothesis surface. -/
def QCertRecoverabilityHypothesisLegacy : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → KActExact G → ¬ KnownFiniteRecoverabilityCase G →
      RecoverableActiveBaseSelection G

theorem not_knownFiniteRecoverabilityCase_of_not_conjugacy
    {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (h : ¬ KnownFiniteRecoverabilityConjugacyCase G) :
    ¬ KnownFiniteRecoverabilityCase G := by
  intro hExact
  apply h
  exact ⟨G, 1, hExact, by
    rw [relabelSubgroup_eq_map_conj]
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, by simp⟩
    · rintro ⟨y, hy, hxy⟩
      rw [← hxy]
      simpa using hy⟩

/-- Adapt the former exact-model hypothesis to the conjugacy-closed boundary. -/
theorem qcertRecoverabilityHypothesis_of_legacy
    (hLegacy : QCertRecoverabilityHypothesisLegacy) :
    QCertRecoverabilityHypothesis := by
  intro n inst G hG hK hConj
  exact hLegacy G hG hK
    (not_knownFiniteRecoverabilityCase_of_not_conjugacy hConj)

/-- Compatibility wrapper for the former external-boundary name.

This theorem has no external content of its own: it simply projects the
caller-supplied `QCertRecoverabilityHypothesis`.  Keeping the historical name
helps downstream files show exactly where the old axiom was consumed while
removing the axiom declaration from the project. -/
theorem qcertRecoverability_external
    (hQCert : QCertRecoverabilityHypothesis)
    {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≠ ⊥ → KActExact G → ¬ KnownFiniteRecoverabilityConjugacyCase G →
      RecoverableActiveBaseSelection G := by
  intro hG hK hFinite
  exact hQCert G hG hK hFinite

end PermGroupBoolean.Q2fpf

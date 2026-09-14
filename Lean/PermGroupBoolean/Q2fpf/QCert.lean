/- 有限真实证书与显式QCert条件的合成。未证明非有限余项，不能称一般FPF闭合。 原历史说明见 Archive/Legacy。 -/

import PermGroupBoolean.Q2fpf.Definitions
import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.Routing
import PermGroupBoolean.Q2fpf.QCertLiterature

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

/-- **`FPFActiveQCert` (Layer 2 theorem, Round 58a hypothesis-parametric).**

Noi's QCert theorem, exposed under the historical public name used by the
consumer chain. The named concrete finite models are discharged by
`recoverable_of_knownFiniteRecoverabilityCase`.  The remaining external input
is the caller-supplied `QCertRecoverabilityHypothesis`, restricted to the
non-finite remainder; branch conversions remain theorem-level in `Routing.lean`
for typed certificate consumers.

Proof: case-split on the conjugacy-closed finite certificate predicate. -/
theorem FPFActiveQCert
    (hQCert : QCertRecoverabilityHypothesis)
    {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n)))
    (hG_nontrivial : G ≠ ⊥) :
    KActExact G → RecoverableActiveBaseSelection G := by
  intro hK
  by_cases hFinite : KnownFiniteRecoverabilityConjugacyCase G
  · exact recoverable_of_knownFiniteRecoverabilityConjugacyCase hFinite
  · exact qcertRecoverability_external hQCert G hG_nontrivial hK hFinite

end PermGroupBoolean.Q2fpf

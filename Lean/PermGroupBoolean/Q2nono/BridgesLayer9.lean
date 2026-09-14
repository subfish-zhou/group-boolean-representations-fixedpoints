/-
# Q2nono/BridgesLayer9.lean — combined Q2 dichotomy + Q2nono top theorem (conditional)

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 18:00 (original) / 2026-07-02 UTC 18:35 (subfish no-axiom
policy: Layer 8 axioms deleted, Layer 9 converted to conditional form)

## Goal

Layer 9 = top-level **conditional** combined theorem showing Q2nono
(when supplied with paper packets) strictly implies the existing Q2
dichotomy.

## 2026-07-02 policy revision

The `q2nono_theorem_final` this file used to reference has been REMOVED per
子鱼's ruling: only external published-literature results may be axiomatized.
The two paper packets `DirectCutPacket` and `ReserveMarkerPreconditionsPacket`
are now exposed as **hypotheses** in `q2nono_conditional` (Layer 8).

Consequently, Layer 9's Q2nono-strengthening theorems are **also conditional**
on the same two hypotheses. They compose `q2nono_conditional` with the
existing (unconditional, standard cone) Q2 dichotomy.

## Contents

```lean
theorem q2_dichotomy_via_q2nono_conditional
    (hDirect : DirectCutPacket) (hMarkerPre : ReserveMarkerPreconditionsPacket) :
    ∀ n G, Representable G → FPFRepresentable G ∨ NoNoRepresentable G

theorem q2nono_strictly_refines_q2_conditional
    (hDirect : DirectCutPacket) (hMarkerPre : ReserveMarkerPreconditionsPacket) :
    ∀ n G, Representable G →
      NoNoRepresentable G ∧ (FPFRepresentable G ∨ NoNoRepresentable G)
```

Since Q2nono says every representable nontrivial G is NoNoRepresentable, and
Q2 dichotomy already says every representable G is FPFRepresentable ∨
NoNoRepresentable, Q2nono strictly refines the disjunction: the second
disjunct is always available (in addition to whichever the dichotomy picks).
-/

import PermGroupBoolean.Q2nono.BridgesLayer8
import PermGroupBoolean.Q2.TailFSurgeryAssemble

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-- **Layer 9 (conditional)**: Q2nono strengthens Q2 dichotomy — every
representable nontrivial G is nono-representable (right disjunct of Q2
dichotomy always available), **conditional on the two paper packets**. -/
theorem q2_dichotomy_via_q2nono_conditional
    (hDirect : DirectCutPacket)
    (hMarkerPre : ReserveMarkerPreconditionsPacket) :
    ∀ (n : ℕ) [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      FPFRepresentable G ∨ NoNoRepresentable G := by
  intro n _ G hG_nontrivial hRep
  right
  exact q2nono_conditional hDirect hMarkerPre n G hG_nontrivial hRep

/-- **Combined theorem (conditional)**: given the two paper packets, both
branches of Q2 dichotomy have alternatives.

In particular:
- The **existing** Q2 dichotomy
  (`TailFSurgery.representable_imp_fpf_or_nono_representable`) is proven
  UNCONDITIONALLY in standard cone.
- The Q2nono strengthening says the second branch is *always* available,
  independent of which branch the existing dichotomy picks — but this
  strengthening is CONDITIONAL on the two paper packets.

Together they say: every representable nontrivial G has **both** kinds of
witnesses (fpf and nono), whenever both exist. Q2nono is the stronger
statement that a nono witness always exists (conditionally). -/
theorem q2nono_strictly_refines_q2_conditional
    (hDirect : DirectCutPacket)
    (hMarkerPre : ReserveMarkerPreconditionsPacket) :
    ∀ (n : ℕ) [NeZero n] (G : Subgroup (Equiv.Perm (Fin n)))
      [Fintype G] [DecidableEq (Equiv.Perm (Fin n))],
      G ≠ ⊥ → Representable G →
      NoNoRepresentable G ∧ (FPFRepresentable G ∨ NoNoRepresentable G) := by
  intro n _ G _ _ hG_nontrivial hRep
  refine ⟨?_, ?_⟩
  · -- Q2nono side (conditional on paper packets)
    exact q2nono_conditional hDirect hMarkerPre n G hG_nontrivial hRep
  · -- Q2 dichotomy side (via TailFSurgery, unconditional)
    exact TailFSurgery.representable_imp_fpf_or_nono_representable hRep

end PermGroupBoolean.Q2nono

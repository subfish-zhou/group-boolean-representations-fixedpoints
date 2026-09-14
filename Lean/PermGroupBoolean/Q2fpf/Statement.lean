/-
# Q2fpf — top-level conjecture statement (fpf representation open direction)

Author: 八千代 (Yachiyo)
Date: 2026-07-02
Trigger: 子鱼 2026-07-02 repo cleanup — reserve top-level subdir for the Q2fpf
direction parallel to Q2 dichotomy and Q2nono stronger conjecture.

## Status

**Placeholder.** Q2fpf is the dual strengthening direction to Q2nono:

```text
Q2fpf:  ∀ nontrivial representable G, FPFRepresentable G
      (removes the no-no branch, leaves only the fpf branch)
```

Unlike Q2nono, we have **no paper proof outline** for Q2fpf yet. It is
listed here as a named `Prop` so:

1. The codebase records the three-way `Q2 / Q2nono / Q2fpf` symmetry
   explicitly.
2. If a paper attempt arises (e.g. via the old fork `Q2FPFConditional.lean`
   material — 2600+ LOC of `FPFRepresentable_of_representable_conditional`,
   noi 2026-06-28 marked as **non-mainline** but potentially salvageable),
   the top-level target already has a name.

No proof, no builder file — statement-only, kept minimal until direction
is committed to.

## Comparison table

| Conjecture | Signature | Status | Lean location |
|---|---|---|---|
| Q2 dichotomy | `Representable → FPFRep ∨ NoNoRep` | [✓ CLOSED] | `Q2.TailFSurgeryAssemble` |
| Q2nono | `Representable → NoNoRep` (nontrivial) | [✗ OPEN, 4 blockers] | `Q2nono.Q2nonoMain` |
| Q2fpf | `Representable → FPFRep` (nontrivial) | **[✗ NOT ATTEMPTED]** | this file (statement only) |

NO `sorry`, NO `admit`, NO new `axiom` in this file. Statement-only.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.Q2.Q2

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-- **Q2fpf conjecture** (fpf strengthening — status: not yet attempted).

The dual strengthening of Cao–Hsiung's Q2 dichotomy in the fpf direction:
every nontrivial representable group is fpf-representable. No paper proof
outline; kept as named target for symmetry with `Q2NonoConjecture`. -/
def Q2FpfConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G → FPFRepresentable G

end PermGroupBoolean.Q2fpf

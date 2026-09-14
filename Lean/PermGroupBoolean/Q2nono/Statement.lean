/-
# Q2nono — top-level conjecture statement (stronger no-no representation)

Author: 八千代 (Yachiyo)
Date: 2026-07-02
Trigger: 子鱼 2026-07-02 repo cleanup — merge P2/P4 into P1 mainline, promote
`Q2nono` to a top-level named conjecture parallel to Q2 dichotomy.

## Q2nono statement

Paper Q2nono is the **strengthening** of Cao–Hsiung's Q2 dichotomy that removes
the fpf branch entirely:

```text
Q2nono:  ∀ nontrivial representable G, NoNoRepresentable G
      i.e.  every ≥2-order Boolean-representable permutation group is also
            representable by a no-no type function.
```

This is strictly stronger than the Q2 dichotomy
`representable_imp_fpf_or_nono_representable` (which allows the fpf branch to
witness). 6/28 noi computed `S₄/S₅/S₆` full-subgroup scan and found **0 counter-
examples** — every K(G)=G nontrivial subgroup has a `SUCCESS0` or `SUCCESS1`
reserve-cover1 witness. This gives strong probe support for the conjecture;
the ∀-form Lean proof is **NOT yet closed** (see `Q2nonoMain.lean`).

## Nontriviality condition (子鱼 2026-07-02 pick)

> "nontrivial 指的应该是非1吧，因为你之前证明过说明1是没有nono型表示的，2阶以上的群都可以。"

So the nontrivial condition is **`G ≠ ⊥`** (i.e. `G` is not the trivial group),
equivalent to `2 ≤ Fintype.card G`. The trivial `G = ⊥` is excluded because its
`NoNoRepresentable` is impossible: `NoNoType f` requires `∃ σ ∈ Sym f, σ ≠ 1`
that moves a fix point of `f`, but `Sym f = ⊥` has no non-identity element.

## What this file provides

- `Q2NonoConjecture` : the paper Q2nono `∀`-statement as a `Prop`.

The actual theorem `q2nono_theorem : Q2NonoConjecture` — closed or open — lives
in `Q2nonoMain.lean` next to this file.

NO `sorry`, NO `admit`, NO new `axiom` in this file. Statement-only.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.Q2.Q2

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-- **Q2nono conjecture** (Cao–Hsiung stronger no-no representation, 2026-06-28
noi patch on top of paper Q2):

> Every ≥2-order Boolean-representable permutation group is representable by a
> no-no type Boolean transition function.

Equivalently: the fpf branch of the Q2 dichotomy is never the *only* witness —
every representable nontrivial group additionally has a no-no representative.

The `NeZero n` instance excludes the empty-carrier degenerate case; the
`G ≠ ⊥` clause excludes the trivial group (for which `NoNoRepresentable` is
provably false — see file docstring). -/
def Q2NonoConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G → NoNoRepresentable G

end PermGroupBoolean.Q2nono

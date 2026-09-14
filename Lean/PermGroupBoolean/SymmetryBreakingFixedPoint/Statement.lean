/-
# SymmetryBreakingFixedPoint — top-level conjecture statement (stronger symmetry-breaking fixed-point representation)

Author: 八千代 (Yachiyo)
Date: 2026-07-02
Trigger: 子鱼 2026-07-02 repo cleanup — merge P2/P4 into P1 mainline, promote
`SymmetryBreakingFixedPoint` to a top-level named conjecture parallel to FixedPointNormalization dichotomy.

## SymmetryBreakingFixedPoint statement

Paper SymmetryBreakingFixedPoint is the **strengthening** of Cao–Hsiung's FixedPointNormalization dichotomy that removes
the fixedPointFree branch entirely:

```text
SymmetryBreakingFixedPoint:  ∀ nontrivial representable G, SymmetryBreakingFixedPointRepresentable G
      i.e.  every ≥2-order Boolean-representable permutation group is also
            representable by a symmetry-breaking fixed-point type function.
```

This is strictly stronger than the FixedPointNormalization dichotomy
`representable_imp_fixedPointFree_or_symmetryBreakingFixedPoint_representable` (which allows the fixedPointFree branch to
witness). 6/28 noi computed `S₄/S₅/S₆` full-subgroup scan and found **0 counter-
examples** — every K(G)=G nontrivial subgroup has a `SUCCESS0` or `SUCCESS1`
reserve-cover1 witness. This gives strong probe support for the conjecture;
the ∀-form Lean proof is **NOT yet closed** (see `SymmetryBreakingFixedPointMain.lean`).

## Nontriviality condition (子鱼 2026-07-02 pick)

> "nontrivial 指的应该是非1吧，因为你之前证明过说明1是没有symmetryBreakingFixedPoint型表示的，2阶以上的群都可以。"

So the nontrivial condition is **`G ≠ ⊥`** (i.e. `G` is not the trivial group),
equivalent to `2 ≤ Fintype.card G`. The trivial `G = ⊥` is excluded because its
`SymmetryBreakingFixedPointRepresentable` is impossible: `SymmetryBreakingFixedPointType f` requires `∃ σ ∈ Sym f, σ ≠ 1`
that moves a fix point of `f`, but `Sym f = ⊥` has no non-identity element.

## What this file provides

- `UniversalSymmetryBreakingFixedPointRepresentability` : the paper SymmetryBreakingFixedPoint `∀`-statement as a `Prop`.

The actual theorem `symmetryBreakingFixedPoint_theorem : UniversalSymmetryBreakingFixedPointRepresentability` — closed or open — lives
in `SymmetryBreakingFixedPointMain.lean` next to this file.

NO `sorry`, NO `admit`, NO new `axiom` in this file. Statement-only.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open BooleanFixedPointSymmetry

/-- **SymmetryBreakingFixedPoint conjecture** (Cao–Hsiung stronger symmetry-breaking fixed-point representation, 2026-06-28
noi patch on top of paper FixedPointNormalization):

> Every ≥2-order Boolean-representable permutation group is representable by a
> symmetry-breaking fixed-point type Boolean transition function.

Equivalently: the fixedPointFree branch of the FixedPointNormalization dichotomy is never the *only* witness —
every representable nontrivial group additionally has a symmetry-breaking fixed-point representative.

The `NeZero n` instance excludes the empty-carrier degenerate case; the
`G ≠ ⊥` clause excludes the trivial group (for which `SymmetryBreakingFixedPointRepresentable` is
provably false — see file docstring). -/
def UniversalSymmetryBreakingFixedPointRepresentability : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G → SymmetryBreakingFixedPointRepresentable G

end PermGroupBoolean.SymmetryBreakingFixedPoint

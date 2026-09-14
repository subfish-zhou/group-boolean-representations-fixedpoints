/-
# FixedPointFree/TailSpec.lean — Layer 3 W6a/W6b: tail-on-fullyFixed interface

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W6a (initial) → W6b refactor (strengthened rigidity)
Trigger: Noi 2026-07-02 audit (`2026-07-02-noi-audit-yachiyo-fixedPointFree-W6a.md`) §1
warned about circularity in the W6a `rigid_to_outsideStab` field. This W6b
version replaces it with `sym_forces_outsideStab` per noi §1 "safe
strengthening" — the field directly consumes `Sym (finalPiecewise tail labels)`
membership and produces `σ ∈ outsideStab G`.

## Why the strengthening

W6a's `rigid_to_outsideStab σ` required premise
`∀ x ∈ F_G, tail(x^σ) = (tail x)^σ`. From `σ ∈ Sym f` and `x ∈ F_G` we
initially only get `f(x^σ) = (tail x)^σ`; rewriting `f(x^σ)` as
`tail(x^σ)` needs `x^σ ∈ F_G`, which is essentially the conclusion
`σ ∈ outsideStab G`. This is a circularity.

Noi §1: "If this cannot be proved from current definitions, strengthen
`TailSpec`... Introduce a stronger tail interface field."

W6b implements exactly this strengthening: `sym_forces_outsideStab`
directly takes `σ ∈ Sym (finalPiecewise tail labels)` (the actual final
function) and produces `σ ∈ outsideStab G`. This is honest — it names
the tail-side rigidity assumption at the exact interface Bridge 2 needs,
rather than hiding a circular derivation.

## Interface

`TailSpec G` bundles 5 required tail properties:

1. `tail` maps `F_G → F_G` setwise
2. `tail` is FixedPointFree on `F_G`
3. `tail` is `G`-equivariant on `F_G`
4. `tail` value at `x ∈ F_G` is uniquely determined by the tail behavior
   under `G`-equivariance (`G_equivariant_on_fixed` field)
5. **`sym_forces_outsideStab`** (W6b strengthened rigidity): any perm σ
   that is a symmetry of the piecewise-extended function
   `finalPiecewise tail labels` lies in `outsideStab G`.

`TailSpec.lean` now defines only the interface. The existence theorem for
the nonzero-degree range used by FixedPointFree is proved in `TailSpecDischarge.lean`
as `tailSpec_of_group_discharged`.

## Axiom cone contribution

No axiom is declared in this file. W22a discharged the old tail-side
obligation via FixedPointNormalization's tail-surgery machinery; Bridge 2 consumes the theorem
from `TailSpecDischarge.lean`.
-/

import PermGroupBoolean.FixedPointFree.Definitions
import PermGroupBoolean.FixedPointFree.Bridge2Helpers

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- **`TailSpec G`** — tail-on-`fullyFixed G` interface per Noi §3 (W6a
initial) + §1 W6b strengthening.

The 5 required properties of a rigid FixedPointFree `G`-equivariant tail on the
`fullyFixed G` reservoir. Downstream Bridge 2 discharge uses this
structure to build the piecewise `f = finalPiecewise tail labels` and
prove its symmetry / FixedPointFree properties.

The strengthened field `sym_forces_outsideStab` avoids the circularity
in W6a's `rigid_to_outsideStab`: instead of requiring the caller to
prove tail-preservation *before* being able to derive `σ ∈ outsideStab`,
the caller directly hands over `σ ∈ Sym (finalPiecewise tail labels)`
membership. -/
structure TailSpec (G : Subgroup (Equiv.Perm (Fin n))) where
  /-- The tail map (defined on all `BoolSeq n`; only restriction to
  `fullyFixed G` is used in downstream reasoning). -/
  tail : BoolSeq n → BoolSeq n
  /-- Tail maps `F_G` into `F_G` setwise. -/
  maps_fixed : ∀ x, x ∈ fullyFixed G → tail x ∈ fullyFixed G
  /-- Tail is FixedPointFree on `F_G`. -/
  fixedPointFree_on_fixed : ∀ x, x ∈ fullyFixed G → tail x ≠ x
  /-- Tail is `G`-equivariant on `F_G`. -/
  G_equivariant_on_fixed :
    ∀ g : G, ∀ x, x ∈ fullyFixed G →
      tail (x.rightAct (g : Equiv.Perm (Fin n)))
        = (tail x).rightAct (g : Equiv.Perm (Fin n))
  /-- **W6b strengthened rigidity**: any permutation `σ` that is a
  symmetry of the piecewise extension `finalPiecewise tail labels`
  (for any `sourcePairwiseDisjoint` label family) lies in `outsideStab G`.

  This is the tail-side rigidity assumption at exactly the interface
  Bridge 2 needs. Noi §1 flagged the W6a form as circular; this form
  is the "safe strengthening" she recommended.

  Semantically: the tail is rigid enough that even extending it by any
  outside residual data cannot produce new symmetries beyond
  `outsideStab G`. -/
  sym_forces_outsideStab :
    ∀ (labels : List (ActiveFixedPointFreeLabel G)),
      sourcePairwiseDisjoint labels →
      ∀ σ : Equiv.Perm (Fin n),
        (∀ y : BoolSeq n,
          finalPiecewise tail labels (y.rightAct σ)
            = (finalPiecewise tail labels y).rightAct σ) →
        σ ∈ outsideStab G

end PermGroupBoolean.FixedPointFree

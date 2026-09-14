/-
# RelationConstruction.A18_UniqueVisibleDirectionConcrete — Sub-B1 concrete UVD spec (八千代 audit-build)

Builds Noi's Sub-B1 concrete replacement for the opaque `UniqueVisibleDirection`
marker, to PROVE the spec + its direction-product-split exclusion typecheck.

  [✓ Lean]  `UniqueVisibleDirectionConcrete` = `rep + same_K` (Type-valued,
            carries an actual representative atom, no opaque predicate).
  [✓ Lean]  `productSplitByDirection_excluded_of_uvd`: a unique visible
            direction excludes a concrete direction-based product split. This
            is the direct, non-circular replacement for the old opaque semantic
            claim "unique visible direction excludes product split" — proved
            from the explicit `same_K` enumeration, NOT from `CutsToG`.
  [△ paper] whether the paper's "product split" means `B ≠ A` (A13/NF4 form) or
            `A.K ≠ B.K` (direction form). Noi recommends the direction form for
            the UVD bridge and keeping A13's stronger NF4 exclusion separate.

This file is ADDITIVE and does NOT touch the legacy opaque `UniqueVisibleDirection`
or the A13 path (A13 already drops `_hUnique` via NF4 — Sub-B1 must not
reintroduce it there).

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.LocalNormalForm

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

variable {BA : BoolAction} {LD : LocalData BA}

/-- Two residual atoms have the **same visible direction** iff their intermediate
subgroups coincide. Lean-light + paper-faithful: all atoms live between the same
`G` and `H`, so equality of subgroups above `G` is exactly equality of quotient
images in `Q = H/G`. -/
def SameVisibleDirection (A B : ResidualAtom LD) : Prop := A.K = B.K

/-- **Sub-B1 (Noi spec).** Concrete `UniqueVisibleDirection` replacement: a
representative residual atom whose direction every atom shares. Type-valued,
no opaque predicate. -/
structure UniqueVisibleDirectionConcrete (LD : LocalData BA) : Type _ where
  rep : ResidualAtom LD
  same_K : ∀ A : ResidualAtom LD, A.K = rep.K

/-- Concrete direction-based product split: a second atom in a *different*
visible direction sharing an independent-factor decomposition. (Distinct from
A13's `ProductSplitPhaseConcrete`, which uses `B ≠ A` rather than `A.K ≠ B.K`.) -/
def ProductSplitPhaseByDirectionConcrete
    (LD : LocalData BA) (A : ResidualAtom LD) (_Φ : PrimePhaseModel LD A) : Prop :=
  ∃ B : ResidualAtom LD,
    A.K ≠ B.K ∧ Nonempty (IndependentVennFactors LD A B)

/-- **Sub-B1 exclusion (Noi spec, verified).** A unique visible direction
excludes the concrete direction-product-split. Non-circular: proves absence of a
second direction from the explicit `same_K` enumeration, not from `CutsToG`. -/
theorem productSplitByDirection_excluded_of_uvd
    (U : UniqueVisibleDirectionConcrete LD)
    (A : ResidualAtom LD) (Φ : PrimePhaseModel LD A) :
    ¬ ProductSplitPhaseByDirectionConcrete LD A Φ := by
  rintro ⟨B, hdiff, _hInd⟩
  have hA : A.K = U.rep.K := U.same_K A
  have hB : B.K = U.rep.K := U.same_K B
  exact hdiff (hA.trans hB.symm)

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

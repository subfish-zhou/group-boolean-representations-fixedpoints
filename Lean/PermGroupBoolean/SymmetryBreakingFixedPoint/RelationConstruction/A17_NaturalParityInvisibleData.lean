/-
# RelationConstruction.A17_NaturalParityInvisibleData — Sub-D1 cut-derivation skeleton (八千代 audit-build)

Builds Noi's Sub-D1 `NaturalParityInvisibleData` T4-mount to PROVE the
cut-derivation engine typechecks. The honest split this file establishes:

  [✓ Lean]   selector_rigid (= IsQRegular selector) → CutsToG, via the SAME
             T4 engine (`atomActionLift_regular`) A12 uses. NO raw beta_cutsToG.
  [△ paper]  the natural A_n model (natCoord / natural_action) + the
             selector-rigidity lemma `St_{A_n}(selector)=1` are paper inputs
             carried as fields, NOT derived here.

So Branch 1's naturalParityInvisible route is an **A12-style Layer① cut-engine**
mount: once the paper supplies selector rigidity, the cut is a real T4 proof,
not an injected field. Parity-invisibility itself is recorded as a diagnostic
`Prop` field (it explains why the route is not relation-group/GK), and is NOT
the thing that cuts — matching Noi's correction.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A06_LocalFactor

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA}

/-- **Sub-D1 (Noi spec, D1'-refined).** Natural `A_n` parity-invisible cut data on
the first faithful layer. Fields = paper hypotheses MINUS the conclusion
(conservative packaging rule). The cutting datum is `selector` + `selector_rigid`;
the natural model and parity-invisibility are carried as diagnostic fields.

**D1' boundary (Noi 2026-06-30, 八千代-verified numerically):** the `selector` must
be a **Boolean full-flag** `{F_0,…,F_{n-2}}` (`F_i = {0,…,i}`) living in a
Boolean/Venn-cell layer of `Ω0`, NOT a plain point-subset of the natural n-point
orbit. A plain k-point subset has setwise stabilizer `(S_k × S_{n-k}) ∩ A_n`,
which is nontrivial for every `0≤k≤n` when `n≥5` (verified: min over all subsets =
6/18/72 for n=5/6/7) — so a point-subset selector can NEVER satisfy
`selector_rigid`. The full-flag selector instead has `Stab_{Sym(X)} = 1`
(distinct cardinalities `|F_i|=i+1` force pointwise fixing — verified 1/1/1/1 for
n=5..8), a fortiori `Stab_{A_n} = 1`. The `natCoord : Ω0 → Fin n` field below is
therefore a paper DIAGNOSTIC only; the engine-load-bearing requirement is that
`selector` is the flag image and `selector_rigid` holds. -/
structure NaturalParityInvisibleData (L : SeparatedFirstFaithfulLayer LD) : Type _ where
  n : Nat
  hn : 5 ≤ n
  /-- paper sub-6 §1: quotient `Q=H/G` acts as natural `A_n`. Carried abstractly
  (no commitment to a concrete `AlternatingGroup` API yet). NOTE (D1'): this
  point-coordinate map alone does NOT support a rigid selector; the selector must
  live in the Boolean flag layer, not the bare n-point orbit. -/
  natCoord : L.Ω0 → Fin n
  natCoord_surj : Function.Surjective natCoord
  natural_action : Prop
  /-- paper sub-6 §1 parity-invisibility diagnostic. NOT the cut — explains why
  untagged Boolean/Hom orbit data is `S_n`-closed. -/
  parity_invisible : Prop
  /-- the actual cutting datum: a selector/flag marker on the layer. Per D1' this
  must be the Boolean full-flag `{ι(F_0),…,ι(F_{n-2})}` image, whose `A_n`
  stabilizer is trivial; a plain point-subset is invalid for `n≥5`. -/
  selector : Finset L.Ω0
  /-- paper sub-6 §1 selector-rigidity lemma, stated group-theoretically:
  every quotient element preserving the selector is the identity coset. This is
  **exactly** `L.IsQRegular selector` (definitional), and is weaker than
  `CutsToG`: it talks only about the finite quotient action. -/
  selector_rigid : ∀ h : LD.H, L.qSetwise h selector = selector → (h : BA.K0) ∈ LD.G

namespace NaturalParityInvisibleData

variable {L : SeparatedFirstFaithfulLayer LD}

/-- The selector-rigidity field is definitionally `IsQRegular`. -/
theorem selector_isQRegular (D : NaturalParityInvisibleData L) :
    L.IsQRegular D.selector :=
  D.selector_rigid

/-- The natural selector's Hom-label. -/
def betaD (D : NaturalParityInvisibleData L) : HomLabel BA :=
  L.labelOfSubset D.selector

/-- **The cut, DERIVED via T4 (not an injected field).** Identical engine to
A12's `RegularCellCut.cutsToG`: selector rigidity ⇒ `CutsToG`. -/
theorem cutsToG (D : NaturalParityInvisibleData L) :
    CutsToG LD D.betaD :=
  L.atomActionLift_regular D.selector D.selector_rigid

/-- Admissibility of the natural selector label (source = target). -/
theorem betaD_admissible (D : NaturalParityInvisibleData L) :
    Admissible LD D.betaD :=
  L.labelOfSubset_admissible D.selector

/-- **Branch constructor — raw-field-free.** Builds `NaturalOrGKBranch` with
`beta_cutsToG` filled by the **T4 proof**, exactly as A12 does for the regular
branch. This is a genuine Layer① cut-engine mount: the cut comes from selector
rigidity through `atomActionLift_regular`, not from a raw `beta_cutsToG` field. -/
def toNaturalOrGKBranch (D : NaturalParityInvisibleData L) : NaturalOrGKBranch LD where
  route := NaturalGKRoute.naturalParityInvisible
  beta := D.betaD
  beta_admissible := D.betaD_admissible
  beta_cutsToG := D.cutsToG

/-- The branch existence predicate is satisfied. -/
theorem localFactor_naturalOrGK (D : NaturalParityInvisibleData L) :
    LocalFactor_NaturalOrGK LD :=
  ⟨D.toNaturalOrGKBranch⟩

end NaturalParityInvisibleData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

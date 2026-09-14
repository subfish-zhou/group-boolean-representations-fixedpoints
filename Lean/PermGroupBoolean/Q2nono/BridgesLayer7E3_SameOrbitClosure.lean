/-
# Q2nono/BridgesLayer7E3_SameOrbitClosure.lean

Round 18b: close the large-atom same-orbit pair obligation.

The orbit predicate from round 12c uses the local subgroup `LD.G` acting on
the witnessing Hom-labels of the two selected residual atoms.  But every
residual atom `A` has `LD.G < A.K` and
`A.K = LD.H ⊓ LabelStab A.β`; hence every `g ∈ LD.G` fixes both components of
`A.β`.  A same-`LD.G`-orbit witness from the left atom's label to the right
atom's label therefore makes the two labels equal, contradicting the
finite-pair distinctness.

So the same-orbit branch is vacuous in the current Q2B2 residual-atom
encoding.  No semantic `ReserveMarkerSemantics` fields are constructed here.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7E2_AtomPairOrbitClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace Q2B2

variable {BA : BoolAction} {LD : LocalData BA}

namespace HomLabel

/-- Hom-labels are equal when both Boolean-set components are equal. -/
theorem ext_components {β γ : HomLabel BA}
    (hX : β.X = γ.X) (hY : β.Y = γ.Y) :
    β = γ := by
  cases β with
  | mk X Y =>
    cases γ with
    | mk X' Y' =>
      dsimp at hX hY
      subst X'
      subst Y'
      rfl

end HomLabel

/-! ### `LD.G` fixes every residual atom label -/

/-- Every local `G` element lies in the label stabilizer of a residual atom's
witnessing Hom-label. -/
theorem ResidualAtom.mem_labelStab_of_mem_G
    (A : ResidualAtom LD) {g : BA.K0} (hg : g ∈ LD.G) :
    g ∈ LabelStab A.β := by
  have hgK : g ∈ A.K := A.hGsub.le hg
  have hgInf : g ∈ LD.H ⊓ LabelStab A.β := by
    rw [← A.hKeq]
    exact hgK
  exact hgInf.2

/-- Every local `G` element fixes the source component of a residual atom's
witnessing Hom-label. -/
theorem ResidualAtom.smulSet_beta_X_eq_of_mem_G
    (A : ResidualAtom LD) {g : BA.K0} (hg : g ∈ LD.G) :
    BA.smulSet g A.β.X = A.β.X := by
  have hLabel : g ∈ LabelStab A.β :=
    A.mem_labelStab_of_mem_G hg
  exact BoolAction.mem_stab.mp hLabel.1

/-- Every local `G` element fixes the target component of a residual atom's
witnessing Hom-label. -/
theorem ResidualAtom.smulSet_beta_Y_eq_of_mem_G
    (A : ResidualAtom LD) {g : BA.K0} (hg : g ∈ LD.G) :
    BA.smulSet g A.β.Y = A.β.Y := by
  have hLabel : g ∈ LabelStab A.β :=
    A.mem_labelStab_of_mem_G hg
  exact BoolAction.mem_stab.mp hLabel.2

end Q2B2

/-! ### Same-orbit contradiction -/

/-- A finite residual-atom pair cannot have its two labels in the same
`LD.G`-orbit.  The `LD.G` action fixes the left atom's label pointwise, so a
same-orbit transport to the right label collapses the pair. -/
theorem not_sameGOrbit_residualAtomFinPair
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (pair : ResidualAtomFinPair LD) :
    ¬ SameGOrbit pair LD.G := by
  intro hOrbit
  rcases hOrbit with ⟨g, hgG, hX, hY⟩
  have hfixX :
      BA.smulSet g pair.leftAtom.β.X = pair.leftAtom.β.X :=
    Q2B2.ResidualAtom.smulSet_beta_X_eq_of_mem_G pair.leftAtom hgG
  have hfixY :
      BA.smulSet g pair.leftAtom.β.Y = pair.leftAtom.β.Y :=
    Q2B2.ResidualAtom.smulSet_beta_Y_eq_of_mem_G pair.leftAtom hgG
  have hβX : pair.leftAtom.β.X = pair.rightAtom.β.X :=
    hfixX.symm.trans hX
  have hβY : pair.leftAtom.β.Y = pair.rightAtom.β.Y :=
    hfixY.symm.trans hY
  have hβ : pair.leftAtom.β = pair.rightAtom.β := by
    exact Q2B2.HomLabel.ext_components hβX hβY
  exact pair.leftAtom_ne_rightAtom (Q2B2.ResidualAtom.ext_beta hβ)

/-- The same-orbit branch of the large-atom pair split closes by contradiction
in the current Q2B2 residual-atom encoding. -/
theorem reserveMarkerSemanticsSameOrbitPairPacket_closed :
    ReserveMarkerSemanticsSameOrbitPairPacket := by
  intro _n _ G _hG_nontrivial _hRep BA LD β pair hSame _hAdm _hCut
  exact False.elim
    (not_sameGOrbit_residualAtomFinPair (BA := BA) (LD := LD) pair hSame)

#print axioms Q2B2.ResidualAtom.mem_labelStab_of_mem_G
#print axioms Q2B2.HomLabel.ext_components
#print axioms Q2B2.ResidualAtom.smulSet_beta_X_eq_of_mem_G
#print axioms Q2B2.ResidualAtom.smulSet_beta_Y_eq_of_mem_G
#print axioms not_sameGOrbit_residualAtomFinPair
#print axioms reserveMarkerSemanticsSameOrbitPairPacket_closed

end PermGroupBoolean.Q2nono

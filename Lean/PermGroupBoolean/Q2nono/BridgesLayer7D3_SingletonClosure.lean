/-
# Q2nono/BridgesLayer7D3_SingletonClosure.lean

Round 16b: Lean-side closure of the `m = 1` singleton residual-atom case.

The attempted direct reserve-marker construction exposes a sharper fact about
the current Q2B2 encoding.  In the presence of a genuine cut label, a residual
atom cannot be unique: complementing one endpoint of the atom's witnessing
Hom-label preserves its stabilizer and admissibility, but gives a distinct
Hom-label once the Boolean universe is nonempty.  The cut label rules out an
empty Boolean universe, because then every label stabilizer is `⊤` and the cut
would force `LD.H = LD.G`, contradicting the residual atom above `LD.G`.

Thus the singleton semantic packet closes by contradiction.  This is a
Lean-side encoding closure, not a paper reserve-geometry construction.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7D_Case1Closure

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace Q2B2

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### Stabilizers and complements in an arbitrary `BoolAction` -/

/-- Acting by an ambient group element is injective on the Boolean universe. -/
theorem boolAction_smul_injective (BA : BoolAction) (g : BA.K0) :
    Function.Injective (BA.smul g) := by
  intro x y hxy
  have h := congrArg (BA.smul g⁻¹) hxy
  rw [← BA.mul_smul, ← BA.mul_smul, inv_mul_cancel,
    BA.one_smul, BA.one_smul] at h
  exact h

/-- The image of a complement is the complement of the image. -/
theorem boolAction_smulSet_compl (BA : BoolAction) (g : BA.K0)
    (S : BSet BA) :
    BA.smulSet g Sᶜ = (BA.smulSet g S)ᶜ := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hyS, hyx⟩
    have hyNotS : y ∉ S := by
      simpa using hyS
    have hxNotImage : x ∉ BA.smulSet g S := by
      intro hxImage
      rcases Finset.mem_image.mp hxImage with ⟨z, hzS, hzx⟩
      have hyz : y = z :=
        boolAction_smul_injective BA g (by rw [hyx, hzx])
      exact hyNotS (hyz ▸ hzS)
    simpa using hxNotImage
  · intro hx
    have hxNotImage : x ∉ BA.smulSet g S := by
      simpa using hx
    refine Finset.mem_image.mpr ⟨BA.smul g⁻¹ x, ?_, ?_⟩
    · have hpreNot : BA.smul g⁻¹ x ∉ S := by
        intro hpre
        exact hxNotImage (Finset.mem_image.mpr
          ⟨BA.smul g⁻¹ x, hpre, by
            rw [← BA.mul_smul, mul_inv_cancel, BA.one_smul]⟩)
      simpa using hpreNot
    · rw [← BA.mul_smul, mul_inv_cancel, BA.one_smul]

/-- The empty Boolean subset has full stabilizer. -/
theorem boolAction_stab_empty_eq_top (BA : BoolAction) :
    BA.stab (∅ : BSet BA) = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true]
  exact BoolAction.mem_stab.mpr (by
    unfold BoolAction.smulSet
    exact Finset.image_empty _)

/-- A finite subset and its complement have the same setwise stabilizer. -/
theorem boolAction_stab_compl (BA : BoolAction) (S : BSet BA) :
    BA.stab Sᶜ = BA.stab S := by
  classical
  ext g
  constructor
  · intro hg
    have hcompl : (BA.smulSet g S)ᶜ = Sᶜ := by
      rw [← boolAction_smulSet_compl BA g S, BoolAction.mem_stab.mp hg]
    exact BoolAction.mem_stab.mpr (compl_injective hcompl)
  · intro hg
    exact BoolAction.mem_stab.mpr (by
      rw [boolAction_smulSet_compl BA g S, BoolAction.mem_stab.mp hg])

/-- Complementing the source endpoint preserves the Hom-label stabilizer. -/
theorem labelStab_complX_eq (β : HomLabel BA) :
    LabelStab ({ X := β.Xᶜ, Y := β.Y } : HomLabel BA) = LabelStab β := by
  unfold LabelStab
  rw [boolAction_stab_compl BA β.X]

/-- If the Boolean universe is empty, every Hom-label has full stabilizer. -/
theorem labelStab_eq_top_of_isEmpty [IsEmpty BA.Ω] (β : HomLabel BA) :
    LabelStab β = ⊤ := by
  have hX : β.X = (∅ : BSet BA) := by
    ext x
    exact False.elim (IsEmpty.false x)
  have hY : β.Y = (∅ : BSet BA) := by
    ext x
    exact False.elim (IsEmpty.false x)
  rw [LabelStab, hX, hY, boolAction_stab_empty_eq_top BA, inf_top_eq]

/-- A cut label plus any residual atom forces the Boolean universe to be
nonempty. -/
theorem nonempty_of_residualAtom_of_cutsToG
    (A : ResidualAtom LD) {β : HomLabel BA} (hCut : CutsToG LD β) :
    Nonempty BA.Ω := by
  classical
  by_contra hEmpty
  haveI : IsEmpty BA.Ω := not_nonempty_iff.mp hEmpty
  have hHG : LD.H = LD.G := by
    unfold CutsToG at hCut
    rw [labelStab_eq_top_of_isEmpty (BA := BA) β, inf_top_eq] at hCut
    exact hCut
  have hKleG : A.K ≤ LD.G := by
    intro k hk
    rw [← hHG]
    exact A.hKsubH hk
  exact A.hGsub.2 hKleG

/-- In a nonempty finite Boolean universe, no finite subset is equal to its
complement. -/
theorem bset_compl_ne_self [Nonempty BA.Ω] (S : BSet BA) :
    Sᶜ ≠ S := by
  classical
  rcases ‹Nonempty BA.Ω› with ⟨x⟩
  intro h
  by_cases hx : x ∈ S
  · have hxCompl : x ∈ Sᶜ := by
      rw [h]
      exact hx
    have hxNot : x ∉ S := by
      simpa using hxCompl
    exact hxNot hx
  · have hxCompl : x ∈ Sᶜ := by
      simpa using hx
    rw [h] at hxCompl
    exact hx hxCompl

/-! ### Duplicating a residual atom by complementing one endpoint -/

/-- Complementing the source endpoint of a residual atom's witnessing label
produces another residual atom with the same visible subgroup. -/
noncomputable def ResidualAtom.complX (A : ResidualAtom LD) :
    ResidualAtom LD where
  K := A.K
  hGsub := A.hGsub
  hKsubH := A.hKsubH
  β := { X := A.β.Xᶜ, Y := A.β.Y }
  hβAdm := by
    intro g hg _hX
    have hgK : g ∈ A.K := A.hGsub.le hg
    have hgInf : g ∈ LD.H ⊓ LabelStab A.β := by
      rw [← A.hKeq]
      exact hgK
    exact BoolAction.mem_stab.mp hgInf.2.2
  hKeq := by
    rw [labelStab_complX_eq, A.hKeq]
  minimal_above_G := by
    intro K' β' hGK' hK'K hβ'Adm hK'eq
    exact A.minimal_above_G K' β' hGK' hK'K hβ'Adm hK'eq

@[simp] theorem ResidualAtom.complX_beta (A : ResidualAtom LD) :
    A.complX.β = ({ X := A.β.Xᶜ, Y := A.β.Y } : HomLabel BA) :=
  rfl

/-- A residual atom and its source-complement duplicate are distinct whenever
the Boolean universe is nonempty. -/
theorem ResidualAtom.complX_ne_self [Nonempty BA.Ω] (A : ResidualAtom LD) :
    A.complX ≠ A := by
  intro hAtom
  have hβ := congrArg ResidualAtom.β hAtom
  have hX : A.β.Xᶜ = A.β.X := by
    simpa using congrArg HomLabel.X hβ
  exact bset_compl_ne_self (BA := BA) A.β.X hX

/-- A cut label is incompatible with uniqueness of residual atoms. -/
theorem not_unique_residualAtom_of_cutsToG
    (A0 : ResidualAtom LD) (huniq : ∀ A : ResidualAtom LD, A = A0)
    {β : HomLabel BA} (hCut : CutsToG LD β) :
    False := by
  have hNonempty : Nonempty BA.Ω :=
    nonempty_of_residualAtom_of_cutsToG A0 hCut
  exact ResidualAtom.complX_ne_self (BA := BA) (LD := LD) A0
    (by
      letI : Nonempty BA.Ω := hNonempty
      exact huniq A0.complX)

/-- Cardinality-one residual atoms are incompatible with a cut label. -/
theorem not_residualAtomCount_one_and_cutsToG
    (hCount : ResidualAtomCount LD 1) {β : HomLabel BA}
    (hCut : CutsToG LD β) :
    False := by
  rcases residualAtomCount_one_exists_unique (LD := LD) hCount with
    ⟨A0, huniq⟩
  exact not_unique_residualAtom_of_cutsToG A0 huniq hCut

end Q2B2

/-! ### Singleton semantic packet closure -/

/-- The singleton-atom semantic bridge closes in the current Q2B2 encoding
because its inputs are contradictory once a cut label is present. -/
theorem reserveMarkerSemanticsCase1Singleton_closed :
    ReserveMarkerSemanticsCase1SingletonAtomPacket := by
  refine ⟨?_⟩
  intro _n _ G _hG_nontrivial _hRep BA LD β A0 huniq _hAdm hCut
  exact False.elim
    (Q2B2.not_unique_residualAtom_of_cutsToG
      (BA := BA) (LD := LD) A0 huniq hCut)

/-- The original `m = 1` atom-count semantic case is vacuous under the current
Q2B2 atom encoding: residual count one cannot coexist with a cut label. -/
theorem reserveMarkerSemanticsCase1Packet_closed :
    ReserveMarkerSemanticsCase1Packet := by
  intro _n _ G _hG_nontrivial _hRep BA LD β hCount _hAdm hCut
  exact False.elim
    (Q2B2.not_residualAtomCount_one_and_cutsToG
      (BA := BA) (LD := LD) hCount hCut)

#print axioms Q2B2.boolAction_smulSet_compl
#print axioms Q2B2.not_residualAtomCount_one_and_cutsToG
#print axioms reserveMarkerSemanticsCase1Singleton_closed
#print axioms reserveMarkerSemanticsCase1Packet_closed

end PermGroupBoolean.Q2nono

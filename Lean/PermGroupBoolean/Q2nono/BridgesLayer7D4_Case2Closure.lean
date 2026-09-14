/-
# Q2nono/BridgesLayer7D4_Case2Closure.lean

Round 17b: Lean-side closure of the `m = 2` residual-atom case.

The singleton closure in `BridgesLayer7D3_SingletonClosure` showed that
complementing the source endpoint of a residual atom's witnessing label
preserves the residual subgroup, admissibility, and minimality.  For `m = 2`
the same operation alone could simply swap the two atoms, so this file adds
the target-endpoint complement as a second independent duplicate.

In a nonempty Boolean universe, an atom `A`, its source-complement duplicate
`A.complX`, and its target-complement duplicate `A.complY` are pairwise
distinct.  A cut label plus any residual atom forces the Boolean universe to
be nonempty, so `ResidualAtomCount LD 2` is contradictory in the current Q2B2
encoding.  Consequently both round-12b K-subcase packets close vacuously.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7D2_Case2Closure
import PermGroupBoolean.Q2nono.BridgesLayer7D3_SingletonClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace Q2B2

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### Target-complement residual atom duplicate -/

/-- Complementing the target endpoint preserves the Hom-label stabilizer. -/
theorem labelStab_complY_eq (β : HomLabel BA) :
    LabelStab ({ X := β.X, Y := β.Yᶜ } : HomLabel BA) = LabelStab β := by
  unfold LabelStab
  rw [boolAction_stab_compl BA β.Y]

/-- Complementing the target endpoint of a residual atom's witnessing label
produces another residual atom with the same visible subgroup. -/
noncomputable def ResidualAtom.complY (A : ResidualAtom LD) :
    ResidualAtom LD where
  K := A.K
  hGsub := A.hGsub
  hKsubH := A.hKsubH
  β := { X := A.β.X, Y := A.β.Yᶜ }
  hβAdm := by
    intro g hg hX
    have hY : BA.smulSet g A.β.Y = A.β.Y := A.hβAdm g hg hX
    rw [boolAction_smulSet_compl BA g A.β.Y, hY]
  hKeq := by
    rw [labelStab_complY_eq, A.hKeq]
  minimal_above_G := by
    intro K' β' hGK' hK'K hβ'Adm hK'eq
    exact A.minimal_above_G K' β' hGK' hK'K hβ'Adm hK'eq

@[simp] theorem ResidualAtom.complY_beta (A : ResidualAtom LD) :
    A.complY.β = ({ X := A.β.X, Y := A.β.Yᶜ } : HomLabel BA) :=
  rfl

/-- A residual atom and its target-complement duplicate are distinct whenever
the Boolean universe is nonempty. -/
theorem ResidualAtom.complY_ne_self [Nonempty BA.Ω] (A : ResidualAtom LD) :
    A.complY ≠ A := by
  intro hAtom
  have hβ := congrArg ResidualAtom.β hAtom
  have hY : A.β.Yᶜ = A.β.Y := by
    simpa using congrArg HomLabel.Y hβ
  exact bset_compl_ne_self (BA := BA) A.β.Y hY

/-- The source-complement and target-complement duplicates are distinct in a
nonempty Boolean universe. -/
theorem ResidualAtom.complY_ne_complX [Nonempty BA.Ω] (A : ResidualAtom LD) :
    A.complY ≠ A.complX := by
  intro hAtom
  have hβ := congrArg ResidualAtom.β hAtom
  have hX : A.β.X = A.β.Xᶜ := by
    simpa using congrArg HomLabel.X hβ
  exact bset_compl_ne_self (BA := BA) A.β.X hX.symm

/-! ### Cardinality-two contradiction -/

/-- Two exhaustive residual atoms are incompatible with a cut label: the first
atom has two independent complement duplicates, giving a third atom. -/
theorem not_two_residualAtoms_and_cutsToG_pair
    (A₁ A₂ : ResidualAtom LD) (_hne : A₁ ≠ A₂)
    (hall : ∀ A : ResidualAtom LD, A = A₁ ∨ A = A₂)
    {β : HomLabel BA} (hCut : CutsToG LD β) :
    False := by
  have hNonempty : Nonempty BA.Ω :=
    nonempty_of_residualAtom_of_cutsToG A₁ hCut
  letI : Nonempty BA.Ω := hNonempty
  let B : ResidualAtom LD := A₁.complX
  have hBneA₁ : B ≠ A₁ := by
    dsimp [B]
    exact ResidualAtom.complX_ne_self (BA := BA) (LD := LD) A₁
  have hBeqA₂ : B = A₂ := by
    rcases hall B with hBA₁ | hBA₂
    · exact False.elim (hBneA₁ hBA₁)
    · exact hBA₂
  let C : ResidualAtom LD := A₁.complY
  have hCneA₁ : C ≠ A₁ := by
    dsimp [C]
    exact ResidualAtom.complY_ne_self (BA := BA) (LD := LD) A₁
  have hCneB : C ≠ B := by
    dsimp [C, B]
    exact ResidualAtom.complY_ne_complX (BA := BA) (LD := LD) A₁
  rcases hall C with hCA₁ | hCA₂
  · exact hCneA₁ hCA₁
  · exact hCneB (hCA₂.trans hBeqA₂.symm)

/-- Cardinality-two residual atoms are incompatible with a cut label. -/
theorem not_residualAtomCount_two_and_cutsToG
    (hCount : ResidualAtomCount LD 2) {β : HomLabel BA}
    (hCut : CutsToG LD β) :
    False := by
  rcases residualAtomCount_two_exists_pair (LD := LD) hCount with
    ⟨A₁, A₂, hne, hall⟩
  exact not_two_residualAtoms_and_cutsToG_pair
    (BA := BA) (LD := LD) A₁ A₂ hne hall hCut

end Q2B2

/-! ### Case-2 semantic packet closure -/

/-- The same-`K` two-atom semantic bridge closes in the current Q2B2 encoding
because its inputs are contradictory once a cut label is present. -/
theorem reserveMarkerSemanticsCase2SameKPacket_closed :
    ReserveMarkerSemanticsCase2SameKPacket := by
  refine ⟨?_⟩
  intro _n _ G _hG_nontrivial _hRep BA LD β A₁ A₂ hne hall _hK _hAdm hCut
  exact False.elim
    (Q2B2.not_two_residualAtoms_and_cutsToG_pair
      (BA := BA) (LD := LD) A₁ A₂ hne hall hCut)

/-- The distinct-`K` two-atom semantic bridge closes in the current Q2B2
encoding because its inputs are contradictory once a cut label is present. -/
theorem reserveMarkerSemanticsCase2DistinctKPacket_closed :
    ReserveMarkerSemanticsCase2DistinctKPacket := by
  refine ⟨?_⟩
  intro _n _ G _hG_nontrivial _hRep BA LD β A₁ A₂ hne hall _hK _hAdm hCut
  exact False.elim
    (Q2B2.not_two_residualAtoms_and_cutsToG_pair
      (BA := BA) (LD := LD) A₁ A₂ hne hall hCut)

/-- Both round-12b `K` subcase packets are vacuous under the current Q2B2
atom encoding. -/
theorem reserveMarkerSemanticsCase2KSubcasePacket_closed :
    ReserveMarkerSemanticsCase2KSubcasePacket :=
  ⟨reserveMarkerSemanticsCase2SameKPacket_closed,
    reserveMarkerSemanticsCase2DistinctKPacket_closed⟩

/-- The original `m = 2` atom-count semantic case is vacuous under the current
Q2B2 atom encoding: residual count two cannot coexist with a cut label. -/
theorem reserveMarkerSemanticsCase2Packet_closed :
    ReserveMarkerSemanticsCase2Packet := by
  intro _n _ G _hG_nontrivial _hRep BA LD β hCount _hAdm hCut
  exact False.elim
    (Q2B2.not_residualAtomCount_two_and_cutsToG
      (BA := BA) (LD := LD) hCount hCut)

#print axioms Q2B2.labelStab_complY_eq
#print axioms Q2B2.not_residualAtomCount_two_and_cutsToG
#print axioms reserveMarkerSemanticsCase2SameKPacket_closed
#print axioms reserveMarkerSemanticsCase2DistinctKPacket_closed
#print axioms reserveMarkerSemanticsCase2Packet_closed

end PermGroupBoolean.Q2nono

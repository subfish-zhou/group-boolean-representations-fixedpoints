/-
# Q2nono/BridgesLayer7E2_AtomPairOrbitClosure.lean

Round 12c: expose the concrete `G`-orbit relation on the finite residual-atom
pair introduced in `BridgesLayer7E_LargeAtomReduction`.

The previous pair-constructor packet quantified over
`pair : ResidualAtomFinPair LD`, but did not distinguish whether the two
selected residual atoms lie in the same local `LD.G`-orbit at the level of
their witnessing Hom-labels.  This file adds that missing Lean-facing
predicate and splits the pair-constructor obligation into its two honest
orbit subcases.

Important logical point: the two restricted subcase packets compose by
conjunction, not by an outer disjunction.  For an arbitrary input pair, Lean
case-splits on `SameGOrbit pair LD.G`; the same-orbit packet closes the first
branch and the different-orbit packet closes the second.  A top-level
`SameOrbitPacket ∨ DifferentOrbitPacket` would not be strong enough to handle
both possible input pairs.

No new axioms, no `sorry`, no vacuous `True` packet.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7E_LargeAtomReduction

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-! ### Residual-atom pair label accessors -/

namespace ResidualAtomFinPair

variable {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}

/-- The Hom-label witnessing the left residual atom selected by a finite pair. -/
noncomputable def leftLabel (p : ResidualAtomFinPair LD) :
    Q2B2.HomLabel BA :=
  p.leftAtom.β

/-- The Hom-label witnessing the right residual atom selected by a finite pair. -/
noncomputable def rightLabel (p : ResidualAtomFinPair LD) :
    Q2B2.HomLabel BA :=
  p.rightAtom.β

@[simp] theorem leftLabel_eq (p : ResidualAtomFinPair LD) :
    p.leftLabel = p.leftAtom.β :=
  rfl

@[simp] theorem rightLabel_eq (p : ResidualAtomFinPair LD) :
    p.rightLabel = p.rightAtom.β :=
  rfl

/-- The finite pair selects distinct residual-atom labels.  This is just the
existing atom distinctness transported through the residual-atom extensionality
lemma, whose key field is the witnessing Hom-label. -/
theorem leftLabel_ne_rightLabel (p : ResidualAtomFinPair LD) :
    p.leftLabel ≠ p.rightLabel := by
  intro hβ
  exact p.leftAtom_ne_rightAtom (Q2B2.ResidualAtom.ext_beta hβ)

end ResidualAtomFinPair

/-! ### Concrete orbit predicate on the atom pair -/

/-- The two residual atoms selected by `pair` have Hom-labels lying in the same
orbit under the subgroup `G ≤ BA.K0`.

The action is the concrete Boolean-set action already present in
`Q2B2.BoolAction`: a group element must transport both the `X` and `Y`
components of the left atom's witnessing label to the corresponding
components of the right atom's witnessing label.  In the semantic packets
below the relevant subgroup is `LD.G`, the local no-no kernel inside `BA.K0`.
-/
noncomputable def SameGOrbit {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA} (pair : ResidualAtomFinPair LD)
    (G : Subgroup BA.K0) : Prop :=
  ∃ g ∈ G,
    BA.smulSet g pair.leftAtom.β.X = pair.rightAtom.β.X ∧
    BA.smulSet g pair.leftAtom.β.Y = pair.rightAtom.β.Y

/-- The complementary orbit case for a residual-atom pair. -/
noncomputable def DifferentGOrbit {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA} (pair : ResidualAtomFinPair LD)
    (G : Subgroup BA.K0) : Prop :=
  ¬ SameGOrbit pair G

theorem differentGOrbit_iff_not_sameGOrbit {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA} (pair : ResidualAtomFinPair LD)
    (G : Subgroup BA.K0) :
    DifferentGOrbit pair G ↔ ¬ SameGOrbit pair G :=
  Iff.rfl

/-- Every atom pair is in exactly the same-orbit branch or the different-orbit
branch, at the level of propositions.  This is the logical case split used by
the constructor-packet reduction. -/
theorem sameGOrbit_or_differentGOrbit {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA} (pair : ResidualAtomFinPair LD)
    (G : Subgroup BA.K0) :
    SameGOrbit pair G ∨ DifferentGOrbit pair G := by
  classical
  exact em (SameGOrbit pair G)

/-! ### Orbit-restricted pair-constructor packets -/

/-- Pair-constructor obligation restricted to the case where the selected
residual atoms lie in the same local `LD.G`-orbit. -/
def ReserveMarkerSemanticsSameOrbitPairPacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
      (β : Q2B2.HomLabel BA) (pair : ResidualAtomFinPair LD),
      SameGOrbit pair LD.G →
      Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
      ∃ S : ReserveMarkerSemantics G LD β,
        ReserveMarkerSemanticsNoNoMove S

/-- Pair-constructor obligation restricted to the case where the selected
residual atoms lie in different local `LD.G`-orbits. -/
def ReserveMarkerSemanticsDifferentOrbitPairPacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
      (β : Q2B2.HomLabel BA) (pair : ResidualAtomFinPair LD),
      DifferentGOrbit pair LD.G →
      Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
      ∃ S : ReserveMarkerSemantics G LD β,
        ReserveMarkerSemanticsNoNoMove S

/-- Bundled same/different orbit split.  This is the sound replacement for an
outer disjunction of the two restricted packets: an arbitrary pair may land in
either branch, so both branch constructors are needed. -/
structure ReserveMarkerSemanticsOrbitSplitPairPacket : Prop where
  same_orbit : ReserveMarkerSemanticsSameOrbitPairPacket
  different_orbit : ReserveMarkerSemanticsDifferentOrbitPairPacket

/-! ### Reductions back to the original pair-constructor packet -/

/-- The original pair-constructor packet trivially implies the same-orbit
restricted packet. -/
theorem reserveMarkerSemanticsSameOrbitPairPacket_of_atomPairConstructor
    (h : ReserveMarkerSemanticsAtomPairConstructorPacket) :
    ReserveMarkerSemanticsSameOrbitPairPacket := by
  intro n _ G hG_nontrivial hRep BA LD β pair _hOrbit hAdm hCut
  exact h G hG_nontrivial hRep BA LD β pair hAdm hCut

/-- The original pair-constructor packet trivially implies the different-orbit
restricted packet. -/
theorem reserveMarkerSemanticsDifferentOrbitPairPacket_of_atomPairConstructor
    (h : ReserveMarkerSemanticsAtomPairConstructorPacket) :
    ReserveMarkerSemanticsDifferentOrbitPairPacket := by
  intro n _ G hG_nontrivial hRep BA LD β pair _hOrbit hAdm hCut
  exact h G hG_nontrivial hRep BA LD β pair hAdm hCut

/-- The original pair-constructor packet implies the bundled orbit split. -/
theorem reserveMarkerSemanticsOrbitSplitPairPacket_of_atomPairConstructor
    (h : ReserveMarkerSemanticsAtomPairConstructorPacket) :
    ReserveMarkerSemanticsOrbitSplitPairPacket where
  same_orbit :=
    reserveMarkerSemanticsSameOrbitPairPacket_of_atomPairConstructor h
  different_orbit :=
    reserveMarkerSemanticsDifferentOrbitPairPacket_of_atomPairConstructor h

/-- The sound orbit case split: if both restricted constructors are available,
then the unrestricted atom-pair constructor follows by excluded-middle on the
concrete `LD.G`-orbit predicate for the input pair. -/
theorem reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplit
    (hSame : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferent : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    ReserveMarkerSemanticsAtomPairConstructorPacket := by
  intro n _ G hG_nontrivial hRep BA LD β pair hAdm hCut
  classical
  rcases sameGOrbit_or_differentGOrbit pair LD.G with hOrbit | hOrbit
  · exact hSame G hG_nontrivial hRep BA LD β pair hOrbit hAdm hCut
  · exact hDifferent G hG_nontrivial hRep BA LD β pair hOrbit hAdm hCut

/-- Bundled version of `reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplit`. -/
theorem reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplitPacket
    (h : ReserveMarkerSemanticsOrbitSplitPairPacket) :
    ReserveMarkerSemanticsAtomPairConstructorPacket :=
  reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplit
    h.same_orbit h.different_orbit

/-- The pair-constructor packet is equivalent to the bundled same/different
orbit split.  The forward direction forgets the orbit hypothesis; the reverse
direction performs the concrete orbit case split. -/
theorem reserveMarkerSemanticsAtomPairConstructorPacket_iff_orbitSplitPacket :
    ReserveMarkerSemanticsAtomPairConstructorPacket ↔
      ReserveMarkerSemanticsOrbitSplitPairPacket :=
  ⟨reserveMarkerSemanticsOrbitSplitPairPacket_of_atomPairConstructor,
    reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplitPacket⟩

/-- Same equivalence in raw conjunction form, useful for callers that do not
want to construct the bundled structure explicitly. -/
theorem reserveMarkerSemanticsAtomPairConstructorPacket_iff_same_and_different :
    ReserveMarkerSemanticsAtomPairConstructorPacket ↔
      ReserveMarkerSemanticsSameOrbitPairPacket ∧
        ReserveMarkerSemanticsDifferentOrbitPairPacket := by
  constructor
  · intro h
    exact ⟨reserveMarkerSemanticsSameOrbitPairPacket_of_atomPairConstructor h,
      reserveMarkerSemanticsDifferentOrbitPairPacket_of_atomPairConstructor h⟩
  · intro h
    exact reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplit
      h.1 h.2

/-! ### Large-atom consumers with orbit subcases -/

/-- The orbit-split pair constructors close the canonical-card large-atom
packet via the previous round's finite pair extraction. -/
theorem reserveMarkerSemanticsCanonicalLargeAtomPacket_of_orbitSplit
    (hSame : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferent : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    ReserveMarkerSemanticsCanonicalLargeAtomPacket :=
  reserveMarkerSemanticsCanonicalLargeAtomPacket_of_atomPairConstructor
    (reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplit
      hSame hDifferent)

/-- The orbit-split pair constructors close the original `m ≥ 5` large-atom
packet. -/
theorem reserveMarkerSemanticsLargeAtomPacket_of_orbitSplit
    (hSame : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferent : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    ReserveMarkerSemanticsLargeAtomPacket :=
  reserveMarkerSemanticsLargeAtomPacket_of_atomPairConstructor
    (reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplit
      hSame hDifferent)

/-- Bundled version of `reserveMarkerSemanticsLargeAtomPacket_of_orbitSplit`. -/
theorem reserveMarkerSemanticsLargeAtomPacket_of_orbitSplitPacket
    (h : ReserveMarkerSemanticsOrbitSplitPairPacket) :
    ReserveMarkerSemanticsLargeAtomPacket :=
  reserveMarkerSemanticsLargeAtomPacket_of_orbitSplit
    h.same_orbit h.different_orbit

#print axioms ResidualAtomFinPair.leftLabel_ne_rightLabel
#print axioms sameGOrbit_or_differentGOrbit
#print axioms reserveMarkerSemanticsAtomPairConstructorPacket_iff_orbitSplitPacket
#print axioms reserveMarkerSemanticsAtomPairConstructorPacket_iff_same_and_different
#print axioms reserveMarkerSemanticsLargeAtomPacket_of_orbitSplit

end PermGroupBoolean.Q2nono

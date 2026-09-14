/-
# Q2nono/BridgesLayer7E4_DifferentOrbitClosure.lean

Round 18c: different-orbit large-atom pair analysis.

The attempted different-orbit closure exposes a sharper fact about the current
Q2B2 encoding.  For every residual atom `A`, its witnessing Hom-label `A.β` is
fixed by every element of `LD.G`: indeed `LD.G < A.K` and
`A.K = LD.H ⊓ LabelStab A.β`.  Consequently a finite pair of distinct residual
atoms can never lie in the same `LD.G`-orbit under the label action used in
`BridgesLayer7E2_AtomPairOrbitClosure`; the different-orbit hypothesis is
automatic.

Therefore the different-orbit packet is not contradictory and does not by
itself construct `ReserveMarkerSemantics`.  It is exactly equivalent to the
original unrestricted atom-pair constructor packet.  As a byproduct, the
same-orbit packet is vacuous in this Lean-facing encoding.

No `sorry`, no new `axiom`, no `opaque`, no vacuous `True` packet.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7E3_SameOrbitClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-! ### Label orbit bookkeeping -/

/-- The Hom-label orbit under a subgroup of the ambient Boolean action. -/
def LabelOrbit {BA : Q2B2.BoolAction}
    (G : Subgroup BA.K0) (β : Q2B2.HomLabel BA) :
    Set (Q2B2.HomLabel BA) :=
  {γ | ∃ g ∈ G,
    BA.smulSet g β.X = γ.X ∧
    BA.smulSet g β.Y = γ.Y}

/-- Two Hom-label orbits are disjoint, stated as an explicit predicate to
avoid importing any additional set-lattice API. -/
def LabelOrbitDisjoint {BA : Q2B2.BoolAction}
    (G : Subgroup BA.K0) (β₁ β₂ : Q2B2.HomLabel BA) : Prop :=
  ∀ γ : Q2B2.HomLabel BA,
    γ ∈ LabelOrbit G β₁ → γ ∈ LabelOrbit G β₂ → False

namespace Q2B2.ResidualAtom

variable {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}

/-- The `LD.G`-orbit of a residual atom's witnessing label is a singleton. -/
theorem labelOrbit_eq_singleton (A : Q2B2.ResidualAtom LD) :
    LabelOrbit LD.G A.β = {A.β} := by
  ext γ
  constructor
  · rintro ⟨g, hg, hX, hY⟩
    have hXfix :
        BA.smulSet g A.β.X = A.β.X :=
      Q2B2.ResidualAtom.smulSet_beta_X_eq_of_mem_G
        (BA := BA) (LD := LD) A hg
    have hYfix :
        BA.smulSet g A.β.Y = A.β.Y :=
      Q2B2.ResidualAtom.smulSet_beta_Y_eq_of_mem_G
        (BA := BA) (LD := LD) A hg
    rw [hXfix] at hX
    rw [hYfix] at hY
    exact Q2B2.HomLabel.ext_components hX.symm hY.symm
  · intro hγ
    have hγeq : γ = A.β := by
      simpa using hγ
    subst γ
    exact ⟨1, LD.G.one_mem, by simp, by simp⟩

end Q2B2.ResidualAtom

namespace ResidualAtomFinPair

variable {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}

/-- The label orbits of the two atoms selected by a finite residual-atom pair
are disjoint.  In the current encoding this is stronger than the requested
different-orbit hypothesis: each orbit is already a singleton. -/
theorem labelOrbit_disjoint (p : ResidualAtomFinPair LD) :
    LabelOrbitDisjoint LD.G p.leftAtom.β p.rightAtom.β := by
  intro γ hLeft hRight
  rw [Q2B2.ResidualAtom.labelOrbit_eq_singleton
      (BA := BA) (LD := LD) p.leftAtom] at hLeft
  rw [Q2B2.ResidualAtom.labelOrbit_eq_singleton
      (BA := BA) (LD := LD) p.rightAtom] at hRight
  have hγLeft : γ = p.leftAtom.β := by
    simpa using hLeft
  have hγRight : γ = p.rightAtom.β := by
    simpa using hRight
  have hβ : p.leftAtom.β = p.rightAtom.β := by
    rw [← hγLeft, hγRight]
  exact p.leftLabel_ne_rightLabel
    (by
      simpa [ResidualAtomFinPair.leftLabel, ResidualAtomFinPair.rightLabel]
        using hβ)

/-- Every distinct finite residual-atom pair is in the different-orbit branch. -/
theorem differentGOrbit (p : ResidualAtomFinPair LD) :
    DifferentGOrbit p LD.G :=
  not_sameGOrbit_residualAtomFinPair (BA := BA) (LD := LD) p

end ResidualAtomFinPair

theorem residualAtomFinPair_differentGOrbit
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (p : ResidualAtomFinPair LD) :
    DifferentGOrbit p LD.G :=
  p.differentGOrbit

/-! ### Packet consequences -/

/-- If the different-orbit packet is available, then the original unrestricted
atom-pair constructor is available, because the different-orbit hypothesis is
automatic for every finite residual-atom pair. -/
theorem reserveMarkerSemanticsAtomPairConstructorPacket_of_differentOrbitPairPacket
    (h : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    ReserveMarkerSemanticsAtomPairConstructorPacket := by
  intro n _ G hG_nontrivial hRep BA LD β pair hAdm hCut
  exact h G hG_nontrivial hRep BA LD β pair
    (ResidualAtomFinPair.differentGOrbit (BA := BA) (LD := LD) pair)
    hAdm hCut

/-- The different-orbit packet is exactly the original atom-pair constructor
packet in the current encoding.  The forward direction uses automatic
different-orbit; the reverse direction is the forgetful theorem from the
round-12c orbit split. -/
theorem reserveMarkerSemanticsDifferentOrbitPairPacket_iff_atomPairConstructor :
    ReserveMarkerSemanticsDifferentOrbitPairPacket ↔
      ReserveMarkerSemanticsAtomPairConstructorPacket :=
  ⟨reserveMarkerSemanticsAtomPairConstructorPacket_of_differentOrbitPairPacket,
    reserveMarkerSemanticsDifferentOrbitPairPacket_of_atomPairConstructor⟩

/-- Equivalent reduction with the original atom-pair constructor on the left. -/
theorem reserveMarkerSemanticsAtomPairConstructorPacket_iff_differentOrbitPairPacket :
    ReserveMarkerSemanticsAtomPairConstructorPacket ↔
      ReserveMarkerSemanticsDifferentOrbitPairPacket :=
  reserveMarkerSemanticsDifferentOrbitPairPacket_iff_atomPairConstructor.symm

/-- A disjoint-label-orbit constructor packet.  This records the strongest
orbit-disjointness fact available from the different-orbit branch; the
disjointness itself is automatic for residual atom pairs. -/
def ReserveMarkerSemanticsDisjointLabelOrbitPairPacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
      (β : Q2B2.HomLabel BA) (pair : ResidualAtomFinPair LD),
      LabelOrbitDisjoint LD.G pair.leftAtom.β pair.rightAtom.β →
      Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
      ∃ S : ReserveMarkerSemantics G LD β,
        ReserveMarkerSemanticsNoNoMove S

/-- The disjoint-label-orbit packet implies the different-orbit packet.
Because residual atom label orbits are singleton, the supplied different-orbit
hypothesis is not needed to obtain disjointness. -/
theorem reserveMarkerSemanticsDifferentOrbitPairPacket_of_disjointLabelOrbitPairPacket
    (h : ReserveMarkerSemanticsDisjointLabelOrbitPairPacket) :
    ReserveMarkerSemanticsDifferentOrbitPairPacket := by
  intro n _ G hG_nontrivial hRep BA LD β pair _hDifferent hAdm hCut
  exact h G hG_nontrivial hRep BA LD β pair
    (ResidualAtomFinPair.labelOrbit_disjoint (BA := BA) (LD := LD) pair)
    hAdm hCut

/-- The different-orbit packet also implies the disjoint-label-orbit packet:
the disjointness hypothesis is automatic, and the different-orbit hypothesis
needed by `h` is automatic as well. -/
theorem reserveMarkerSemanticsDisjointLabelOrbitPairPacket_of_differentOrbitPairPacket
    (h : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    ReserveMarkerSemanticsDisjointLabelOrbitPairPacket := by
  intro n _ G hG_nontrivial hRep BA LD β pair _hDisjoint hAdm hCut
  exact h G hG_nontrivial hRep BA LD β pair
    (ResidualAtomFinPair.differentGOrbit (BA := BA) (LD := LD) pair)
    hAdm hCut

/-- The disjoint-label-orbit formulation is equivalent to the different-orbit
packet, and hence to the original atom-pair constructor packet. -/
theorem reserveMarkerSemanticsDifferentOrbitPairPacket_iff_disjointLabelOrbitPairPacket :
    ReserveMarkerSemanticsDifferentOrbitPairPacket ↔
      ReserveMarkerSemanticsDisjointLabelOrbitPairPacket :=
  ⟨reserveMarkerSemanticsDisjointLabelOrbitPairPacket_of_differentOrbitPairPacket,
    reserveMarkerSemanticsDifferentOrbitPairPacket_of_disjointLabelOrbitPairPacket⟩

/-- With the same-orbit branch closed as impossible, the large-atom packet now
reduces to the different-orbit packet alone. -/
theorem reserveMarkerSemanticsLargeAtomPacket_of_differentOrbitPairPacket
    (hDifferent : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    ReserveMarkerSemanticsLargeAtomPacket :=
  reserveMarkerSemanticsLargeAtomPacket_of_orbitSplit
    reserveMarkerSemanticsSameOrbitPairPacket_closed
    hDifferent

#print axioms Q2B2.ResidualAtom.mem_labelStab_of_mem_G
#print axioms Q2B2.ResidualAtom.labelOrbit_eq_singleton
#print axioms not_sameGOrbit_residualAtomFinPair
#print axioms ResidualAtomFinPair.differentGOrbit
#print axioms reserveMarkerSemanticsSameOrbitPairPacket_closed
#print axioms reserveMarkerSemanticsDifferentOrbitPairPacket_iff_atomPairConstructor
#print axioms reserveMarkerSemanticsDifferentOrbitPairPacket_iff_disjointLabelOrbitPairPacket
#print axioms reserveMarkerSemanticsLargeAtomPacket_of_differentOrbitPairPacket

end PermGroupBoolean.Q2nono

/-
# Q2nono/BridgesLayer7C3_DegenerateHClosure.lean

Round 17a degenerate-H closure attempt.

The hoped-for contradiction

```
LD.H = LD.G ∧ Q2B2.CutsToG LD β
```

does not hold in the current Q2B2 encoding.  `CutsToG` is the equation
`LD.H ⊓ LabelStab β = LD.G`; when `LD.H = LD.G`, this is satisfiable as soon
as the label stabilizer contains the degenerate window.  The trivial Q2B2
context from round 12 gives a concrete witness.

Consequently this file records the honest remaining obligation: the full
degenerate-H packet reduces to the single trivial Q2B2 cut context.  This
narrower packet is still equivalent to `Q2NonoConjecture`, so closing it is
exactly the missing paper-side no-no construction rather than subgroup
bookkeeping.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7C2_DegenerateHClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace Q2B2

/-! ## The contradiction route is blocked -/

/-- The degenerate equation `LD.H = LD.G` can coexist with an admissible
cut label in the current Q2B2 encoding. -/
theorem exists_H_eq_G_and_admissible_cutsToG :
    ∃ (BA : BoolAction.{0}) (LD : LocalData BA) (β : HomLabel BA),
      LD.H = LD.G ∧ Admissible LD β ∧ CutsToG LD β := by
  exact ⟨degenerateHTrivialBoolAction,
    degenerateHTrivialLocalData,
    degenerateHTrivialLabel,
    rfl,
    degenerateHTrivialLabel_admissible,
    degenerateHTrivialLabel_cutsToG⟩

/-- Therefore no unconditional theorem can prove that
`LD.H = LD.G`, admissibility, and `CutsToG` are contradictory. -/
theorem not_forall_H_eq_G_and_admissible_cutsToG_false :
    ¬ (∀ (BA : BoolAction.{0}) (LD : LocalData BA) (β : HomLabel BA),
      LD.H = LD.G → Admissible LD β → CutsToG LD β → False) := by
  intro h
  rcases exists_H_eq_G_and_admissible_cutsToG with
    ⟨BA, LD, β, hHG, hAdm, hCut⟩
  exact h BA LD β hHG hAdm hCut

end Q2B2

/-! ## Strict trivial-context reduction -/

/-- The strict residual degenerate-H packet: construct the semantic
reserve-marker witness only for the one trivial Q2B2 cut context.

This removes all arbitrary `BA`, `LD`, `β`, `LD.H = LD.G`, admissibility, and
cut hypotheses from the degenerate case.  The only remaining content is the
actual no-no construction for the external nontrivial representable group
`G`. -/
def ReserveMarkerSemanticsTrivialDegenerateHCasePacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
      ∃ S : ReserveMarkerSemantics G
          degenerateHTrivialLocalData
          degenerateHTrivialLabel,
        ReserveMarkerSemanticsNoNoMove S

/-- The original degenerate-H packet immediately supplies the strict trivial
context packet. -/
theorem trivialDegenerateHCasePacket_of_reserveMarkerSemanticsDegenerateHCasePacket
    (hDeg : ReserveMarkerSemanticsDegenerateHCasePacket) :
    ReserveMarkerSemanticsTrivialDegenerateHCasePacket := by
  intro n _ G hG_nontrivial hRep
  exact hDeg G hG_nontrivial hRep
    degenerateHTrivialBoolAction
    degenerateHTrivialLocalData
    degenerateHTrivialLabel
    rfl
    degenerateHTrivialLabel_admissible
    degenerateHTrivialLabel_cutsToG

/-- The strict trivial-context packet already closes the top-level Q2nono
conjecture, because its semantic witness can be consumed by Layer 7. -/
theorem q2NonoConjecture_of_trivialDegenerateHCasePacket
    (hTrivial : ReserveMarkerSemanticsTrivialDegenerateHCasePacket) :
    Q2NonoConjecture := by
  intro n _ G hG_nontrivial hRep
  obtain ⟨S, hMove⟩ := hTrivial G hG_nontrivial hRep
  exact noNoRepresentable_of_markerConfig G
    (reserveMarkerConfigOfSemantics S)
    (reserveMarkerHypotheses_of_semantics S hMove)

/-- Conversely, a proof of Q2nono gives the strict trivial-context packet via
the canonical semantic package from an already-known no-no representative. -/
theorem trivialDegenerateHCasePacket_of_q2NonoConjecture
    (hQ2nono : Q2NonoConjecture) :
    ReserveMarkerSemanticsTrivialDegenerateHCasePacket := by
  intro n _ G hG_nontrivial hRep
  exact reserveMarkerSemantics_of_noNoRepresentable
    (hQ2nono n G hG_nontrivial hRep)
    degenerateHTrivialBoolAction
    degenerateHTrivialLocalData
    degenerateHTrivialLabel

/-- The strict trivial-context degenerate-H packet is exactly as strong as the
top-level Q2nono conjecture. -/
theorem trivialDegenerateHCasePacket_iff_q2NonoConjecture :
    ReserveMarkerSemanticsTrivialDegenerateHCasePacket ↔ Q2NonoConjecture := by
  constructor
  · exact q2NonoConjecture_of_trivialDegenerateHCasePacket
  · exact trivialDegenerateHCasePacket_of_q2NonoConjecture

/-- The original degenerate-H packet follows from the strict trivial-context
packet, but only because that strict packet already implies Q2nono. -/
theorem reserveMarkerSemanticsDegenerateHCasePacket_of_trivialDegenerateHCasePacket
    (hTrivial : ReserveMarkerSemanticsTrivialDegenerateHCasePacket) :
    ReserveMarkerSemanticsDegenerateHCasePacket :=
  reserveMarkerSemanticsDegenerateHCasePacket_of_q2NonoConjecture
    (q2NonoConjecture_of_trivialDegenerateHCasePacket hTrivial)

/-- Round 17a honest reduction: the arbitrary degenerate-H packet and the
strict trivial-context packet are equivalent in the current encoding. -/
theorem reserveMarkerSemanticsDegenerateHCasePacket_iff_trivialDegenerateHCasePacket :
    ReserveMarkerSemanticsDegenerateHCasePacket ↔
      ReserveMarkerSemanticsTrivialDegenerateHCasePacket := by
  constructor
  · exact trivialDegenerateHCasePacket_of_reserveMarkerSemanticsDegenerateHCasePacket
  · exact reserveMarkerSemanticsDegenerateHCasePacket_of_trivialDegenerateHCasePacket

#print axioms Q2B2.exists_H_eq_G_and_admissible_cutsToG
#print axioms Q2B2.not_forall_H_eq_G_and_admissible_cutsToG_false
#print axioms q2NonoConjecture_of_trivialDegenerateHCasePacket
#print axioms reserveMarkerSemanticsDegenerateHCasePacket_iff_trivialDegenerateHCasePacket

end PermGroupBoolean.Q2nono

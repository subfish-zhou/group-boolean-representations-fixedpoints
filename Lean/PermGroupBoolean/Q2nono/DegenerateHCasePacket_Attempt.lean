/-
# Q2nono/DegenerateHCasePacket_Attempt.lean

Round 23c attempt on `ReserveMarkerSemanticsDegenerateHCasePacket`.

The full packet is equivalent to `Q2NonoConjecture`, so this file avoids
claiming an unconditional construction.  It records the honest reusable
closures currently available:

* an already-known `NoNoRepresentable G` canonically supplies the degenerate-H
  semantic data for every abstract cut context;
* the concrete library closure, and the dichotomy-augmented library closure,
  therefore close the packet pointwise for covered groups;
* the `G = ⊥` and `¬ Representable G` fronts are vacuous;
* the known symmetric top groups `S₂` through `S₆` close through the existing
  no-no library.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7C3_DegenerateHClosure
import PermGroupBoolean.Q2nono.Q2NonoDirect_DichotomyConsumer

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-! ## Packet surface -/

/-- The semantic conclusion requested by one instantiated degenerate-H packet
input.  The full packet adds the front matter
`G ≠ ⊥`, `Representable G`, `LD.H = LD.G`, admissibility, and `CutsToG`. -/
def DegenerateHCaseSemanticConclusion {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    {BA : Q2B2.BoolAction.{0}} (LD : Q2B2.LocalData BA)
    (β : Q2B2.HomLabel BA) : Prop :=
  ∃ S : ReserveMarkerSemantics G LD β,
    ReserveMarkerSemanticsNoNoMove S

/-- Any established no-no representative supplies the degenerate-H semantic
conclusion for every abstract Q2B2 cut context. -/
theorem degenerateSemanticsFor_of_noNoRepresentable {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hNoNo : NoNoRepresentable G) :
    DegenerateSemanticsFor G := by
  intro BA LD β _hHG _hAdm _hCut
  exact reserveMarkerSemantics_of_noNoRepresentable hNoNo BA LD β

/-! ## Library and dichotomy-augmented closures -/

/-- The dichotomy-augmented direct closure is enough to construct the
degenerate-H semantic packet for each covered group. -/
theorem degenerateSemanticsFor_of_InLibraryClosure_via_Q2Dichotomy {n : ℕ}
    [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : InLibraryClosure_via_Q2Dichotomy G) :
    DegenerateSemanticsFor G := by
  exact degenerateSemanticsFor_of_noNoRepresentable
    (noNoRepresentable_of_InLibraryClosure_via_Q2Dichotomy hG)

/-- Pointwise packet form matching
`ReserveMarkerSemanticsDegenerateHCasePacket`, with the additional hypothesis
that the group lies in the dichotomy-augmented direct closure. -/
theorem reserveMarkerSemanticsDegenerateHCasePacket_of_InLibraryClosure_via_Q2Dichotomy :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G → InLibraryClosure_via_Q2Dichotomy G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        LD.H = LD.G →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S := by
  intro n _ G _hG_nontrivial _hRep hClosure
  exact degenerateSemanticsFor_of_InLibraryClosure_via_Q2Dichotomy hClosure

/-! ## Vacuous fronts -/

/-- The degenerate-H packet front for `G = ⊥` is vacuous because the packet
requires `G ≠ ⊥`. -/
theorem degenerateHCase_at_bot_vacuous {n : ℕ} [NeZero n] :
    (⊥ : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥ →
    Representable (⊥ : Subgroup (Equiv.Perm (Fin n))) →
    DegenerateSemanticsFor (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
  intro hbot _hRep
  exact False.elim (hbot rfl)

/-- A non-representable group satisfies the Q2nono/degenerate-H front
vacuously once the packet's `Representable G` hypothesis is supplied. -/
theorem degenerateHCase_of_not_representable {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hNotRep : ¬ Representable G) :
    G ≠ ⊥ → Representable G → DegenerateSemanticsFor G := by
  intro _hG_nontrivial hRep
  exact False.elim (hNotRep hRep)

/-! ## Closed top-group edge cases from the concrete library -/

/-- `S₂` is covered because the concrete `C₂` base case is `⊤` on `Fin 2`. -/
theorem degenerateSemanticsFor_top_fin2 :
    DegenerateSemanticsFor
      (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
  exact degenerateSemanticsFor_of_inLibraryClosure
    (InLibraryClosure.of_eq BooleanQ2.C_2_subgroup_eq_top
      InLibraryClosure.base_C_2)

/-- `S₃` is a concrete no-no library atom. -/
theorem degenerateSemanticsFor_top_fin3 :
    DegenerateSemanticsFor
      (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
  exact degenerateSemanticsFor_of_inLibraryClosure
    InLibraryClosure.base_S_3

/-- `S₄` is a concrete no-no library atom. -/
theorem degenerateSemanticsFor_top_fin4 :
    DegenerateSemanticsFor
      (⊤ : Subgroup (Equiv.Perm (Fin 4))) := by
  exact degenerateSemanticsFor_of_inLibraryClosure
    InLibraryClosure.base_S_4

/-- `S₅` is a concrete no-no library atom. -/
theorem degenerateSemanticsFor_top_fin5 :
    DegenerateSemanticsFor
      (⊤ : Subgroup (Equiv.Perm (Fin 5))) := by
  exact degenerateSemanticsFor_of_inLibraryClosure
    InLibraryClosure.base_S_5

/-- `S₆` is a concrete no-no library atom. -/
theorem degenerateSemanticsFor_top_fin6 :
    DegenerateSemanticsFor
      (⊤ : Subgroup (Equiv.Perm (Fin 6))) := by
  exact degenerateSemanticsFor_of_inLibraryClosure
    InLibraryClosure.base_S_6

end PermGroupBoolean.Q2nono

/-
# RelationConstruction.A85_FintypeExtraction — non-degenerate Fintype extraction from A82 to A83

Iter 28 (Noi CATCH iter 28 direction): the non-degenerate finite extraction — from a
`GStableDetectorMotionCoverageData` plus a `Fintype` structure on the outside-G subtype
and a nonemptiness witness, produce a `FiniteGStableSeparatorFamily` ready for A83's
`meet_eq_G` verifier.

Deliberately NARROW: only the non-degenerate case (outside-G nonempty). Degenerate
combine (via `by_cases` + A84) is iter 29 work.

## Design (matches Noi iter 28 spec)

Input:
- `C : GStableDetectorMotionCoverageData LD`
- `[Fintype {h : LD.H // (h : BA.K0) ∉ LD.G}]`
- `hne : Nonempty {h : LD.H // (h : BA.K0) ∉ LD.G}`

Output: `FiniteGStableSeparatorFamily LD`.

Proof:
1. Let `α := {h : LD.H // (h : BA.K0) ∉ LD.G}`.
2. `e : α ≃ Fin (card α)` via `Fintype.equivFin`.
3. `hn : 0 < card α` via `Fintype.card_pos` (from `hne`).
4. For each `a : α`, `C.exists_detector_label_with_G_le_of_not_mem_G a.1 a.2` gives
   `∃ β, Admissible ∧ G ≤ Stab ∧ h ∉ Stab`; extract via `.choose` / `.choose_spec`.
5. `F i := (chosen at e.symm i)`.
6. `hAll i`, `hGle i` — from `.choose_spec.1`, `.choose_spec.2.1`.
7. `hSep h hnotG` — set `a := ⟨h, hnotG⟩`, index `i := e a`; `e.symm (e a) = a`, so
   the label at `i` is chosen for `a` itself → excludes `h.val = a.val` from
   `.choose_spec.2.2`.

## Honest ledger

- Uses `Classical.choose` — standard cone `[propext, Classical.choice, Quot.sound]`.
- Marked `noncomputable`.
- `Fintype`+`Nonempty` on outside-G subtype is caller-supplied.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`.
- A73/A75-A84 all unchanged; A85 is a NEW extraction utility.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A83_FiniteGStableSeparator
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A82_GStableDetectorCase
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion

/-! ### A85.1 : the non-degenerate Fintype extraction. -/

/-- **A85.1 — `finiteSeparator_of_gstableCoverage_nonempty`** (Noi CATCH iter 28):
non-degenerate finite extraction from A82's pointwise coverage to A83's finite
separator family. Requires `Fintype` and `Nonempty` on the outside-G subtype of
`LD.H`. Uses `Classical.choose` to select one label per outside-G element and
`Fintype.equivFin` to index over `Fin (card α)`. -/
noncomputable def finiteSeparator_of_gstableCoverage_nonempty
    {BA : BoolAction} {LD : LocalData BA}
    (C : GStableDetectorMotionCoverageData LD)
    [Fintype {h : LD.H // (h : BA.K0) ∉ LD.G}]
    (hne : Nonempty {h : LD.H // (h : BA.K0) ∉ LD.G}) :
    FiniteGStableSeparatorFamily LD :=
  let α := {h : LD.H // (h : BA.K0) ∉ LD.G}
  let e : α ≃ Fin (Fintype.card α) := haveI : Nonempty α := hne; Fintype.equivFin α
  { n := Fintype.card α
    hn := haveI : Nonempty α := hne; Fintype.card_pos
    F := fun i => (C.exists_detector_label_with_G_le_of_not_mem_G
      (e.symm i).1 (e.symm i).2).choose
    hAll := fun i => (C.exists_detector_label_with_G_le_of_not_mem_G
      (e.symm i).1 (e.symm i).2).choose_spec.1
    hGle := fun i => (C.exists_detector_label_with_G_le_of_not_mem_G
      (e.symm i).1 (e.symm i).2).choose_spec.2.1
    hSep := fun h hnotG => by
      let a : α := ⟨h, hnotG⟩
      refine ⟨e a, ?_⟩
      have hsymm : e.symm (e a) = a := e.symm_apply_apply a
      rw [hsymm]
      exact (C.exists_detector_label_with_G_le_of_not_mem_G a.1 a.2).choose_spec.2.2 }

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

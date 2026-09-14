/-
# RelationConstruction.A84_EmptyOutsideGUtility — degenerate `LD.G = LD.H` edge case handler

Iter 27 (Noi CATCH iter 27 direction): the empty outside-G edge case utility for A83's
`FiniteGStableSeparatorFamily`. If `LD.G = LD.H`, the outside-G set is empty and no
motion-coverage step is needed, but A83 requires `hn : 0 < n`, so we must supply an
explicit trivial family.

Observation: the empty-support Hom label `⟨(∅ : BSet BA), ∅⟩` is:
- automatically admissible (via `admissible_source_eq` for `X = ∅`),
- has `HomOrbitalStab LD ⟨∅, ∅⟩ = LD.H`,
   since `BA.stab (∅ : BSet BA) = ⊤` (empty set is fixed by every permutation).

So under `LD.G = LD.H`, this label alone gives a `FiniteGStableSeparatorFamily` with
`n = 1` and trivially-vacuous `hSep` (since no `h : LD.H` is outside `LD.G = LD.H`).

Deliberately NARROW: just the utility. NO A84 full Fintype extraction (deferred).

## Design

`emptyLabel BA : HomLabel BA := ⟨∅, ∅⟩` — canonical trivial base label.

Two auxiliary theorems:
- `stab_empty : BA.stab (∅ : BSet BA) = ⊤`
- `homOrbitalStab_emptyLabel : HomOrbitalStab LD (emptyLabel BA) = LD.H`

Main utility:
- `trivialSeparator_of_G_eq_H (hGH : LD.G = LD.H) : FiniteGStableSeparatorFamily LD`
  — the `n = 1` family whose one label is `emptyLabel`. `hGle` follows from
  `HomOrbitalStab = LD.H = LD.G`; `hSep` is vacuous by `hGH`.

Consumer:
- `trivialDetectorCompleteness_of_G_eq_H (hGH : LD.G = LD.H) :
     DetectorCompletenessRecord LD` — chain through A83.4 producer.

## Honest ledger

- `emptyLabel` and `stab_empty`: pure Finset manipulation (`Finset.image_empty`).
- `homOrbitalStab_emptyLabel`: unfold `HomOrbitalStab := LD.H ⊓ LabelStab` and use
  `stab_empty`.
- `trivialSeparator_of_G_eq_H`: assembles `FiniteGStableSeparatorFamily` with
  `n = 1` + trivial fields; `hSep` is vacuous under `hGH`.
- `trivialDetectorCompleteness_of_G_eq_H`: pure chain via A83's
  `toDetectorCompletenessRecord`.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- A73/A75-A83 all unchanged; A84 is a NEW edge-case utility.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A83_FiniteGStableSeparator

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion

/-! ### A84.1 : the canonical empty-support label. -/

/-- **A84.1 — `emptyLabel`**: the canonical trivial base Hom label with empty source
and target support. Automatically admissible via `admissible_source_eq`; its
`HomOrbitalStab` equals `LD.H` (see A84.3). -/
def emptyLabel (BA : BoolAction) : HomLabel BA :=
  ⟨(∅ : BSet BA), (∅ : BSet BA)⟩

/-! ### A84.2 : the empty-set stabilizer is `⊤`. -/

/-- **A84.2 — `stab_empty`**: the setwise stabilizer of the empty set is all of
`BA.K0`. Every group element fixes the empty set. -/
theorem stab_empty (BA : BoolAction) : BA.stab (∅ : BSet BA) = ⊤ := by
  apply Subgroup.ext
  intro g
  simp only [Subgroup.mem_top, iff_true]
  show BA.smulSet g (∅ : BSet BA) = (∅ : BSet BA)
  unfold BoolAction.smulSet
  exact Finset.image_empty _

/-! ### A84.3 : the `HomOrbitalStab` of the empty label equals `LD.H`. -/

/-- **A84.3 — `homOrbitalStab_emptyLabel`**: for the empty label,
`HomOrbitalStab LD (emptyLabel BA) = LD.H`. Follows from `LabelStab = ⊤ ⊓ ⊤ = ⊤`
via `stab_empty`, then `LD.H ⊓ ⊤ = LD.H`. -/
theorem homOrbitalStab_emptyLabel {BA : BoolAction} (LD : LocalData BA) :
    HomOrbitalStab LD (emptyLabel BA) = LD.H := by
  rw [MultiTagFusion.homOrbitalStab_def]
  show LD.H ⊓ (BA.stab (∅ : BSet BA) ⊓ BA.stab (∅ : BSet BA)) = LD.H
  rw [stab_empty]
  simp

/-! ### A84.4 : the trivial separator family under `LD.G = LD.H`. -/

/-- **A84.4 — `trivialSeparator_of_G_eq_H`**: if `LD.G = LD.H`, the singleton family
`{emptyLabel BA}` is a valid `FiniteGStableSeparatorFamily`. The `hSep` field is
vacuous: no `h : LD.H` is outside `LD.G` under the hypothesis. -/
def trivialSeparator_of_G_eq_H {BA : BoolAction} {LD : LocalData BA}
    (hGH : LD.G = LD.H) : FiniteGStableSeparatorFamily LD where
  n := 1
  hn := Nat.one_pos
  F := fun _ => emptyLabel BA
  hAll := fun _ => admissible_source_eq LD (∅ : BSet BA)
  hGle := fun _ => by
    rw [homOrbitalStab_emptyLabel]
    exact hGH.le
  hSep := fun h hnotG => by
    -- Vacuous: `h.val ∈ LD.H` (from h : LD.H), and hGH gives `LD.H = LD.G`,
    -- so `h.val ∈ LD.G`, contradicting hnotG.
    exfalso
    apply hnotG
    rw [hGH]
    exact h.2

/-! ### A84.5 : the trivial DetectorCompletenessRecord under `LD.G = LD.H`. -/

/-- **A84.5 — `trivialDetectorCompleteness_of_G_eq_H`**: chain A84.4 through A83's
`toDetectorCompletenessRecord` producer to get A77-compatible completeness data in
the degenerate case. -/
def trivialDetectorCompleteness_of_G_eq_H {BA : BoolAction} {LD : LocalData BA}
    (hGH : LD.G = LD.H) : DetectorCompletenessRecord LD :=
  (trivialSeparator_of_G_eq_H hGH).toDetectorCompletenessRecord

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

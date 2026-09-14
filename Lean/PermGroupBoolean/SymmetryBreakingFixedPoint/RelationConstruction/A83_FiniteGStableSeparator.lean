/-
# RelationConstruction.A83_FiniteGStableSeparator — finite separator family verifier

Iter 26 (Noi CATCH iter 26 direction): the core Lean lemma for hMeet — given a
finite family of admissible, G-stable Hom labels that jointly separate every
out-of-G element of `LD.H`, prove `MeetStabFamily LD F = LD.G`. This is the payoff
theorem that turns pointwise separator data (A82's output style) into the meet
identity needed by A73's `DetectorRecord.hMeet` / A77's `DetectorCompletenessRecord.hMeet`.

Deliberately NARROW: verifier + producer only. NO Fintype-based extraction from
A82 (deferred to A84). NO empty-outside-G edge-case handler (folded into `hn : 0 < n`
below).

## Design (matches Noi iter 26 spec)

`FiniteGStableSeparatorFamily LD`:
- `n : ℕ`
- `hn : 0 < n` (needed to project meet membership into `LD.H` via any index; see
  design note below)
- `F : Fin n → HomLabel BA`
- `hAll : ∀ i, Admissible LD (F i)`
- `hGle : ∀ i, LD.G ≤ HomOrbitalStab LD (F i)`
- `hSep : ∀ (h : LD.H), (h : BA.K0) ∉ LD.G → ∃ i, (h : BA.K0) ∉ HomOrbitalStab LD (F i)`

Theorem `meet_eq_G : MeetStabFamily LD F = LD.G`:
- `LD.G ≤ meet`: from `hGle` — every G-element is in every `HomOrbitalStab (F i)`,
  so it's in the meet.
- `meet ≤ LD.G`: take `x ∈ meet`. First derive `x ∈ LD.H` via any index `i0`
  (using `hn`), since `HomOrbitalStab LD (F i0) = LD.H ⊓ LabelStab (F i0) ≤ LD.H`.
  Then by contradiction: if `x ∉ LD.G`, `hSep ⟨x, hxH⟩` gives an index `i` such
  that `x ∉ HomOrbitalStab (F i)`, contradicting `x ∈ meet`.

Producer `toDetectorCompletenessRecord : DetectorCompletenessRecord LD` (matches
A77's paper-side completeness shape).

## Design note: why `hn : 0 < n`?

Noi's spec offers two options: (a) `hn : 0 < n` + use any index to project meet
into `LD.H`, or (b) add an explicit `hMeetInH` field. Chose (a) because:
- It's the natural nonempty-family assumption in RelationConstruction (matches A77's
  `DetectorCompletenessRecord` shape exactly).
- The `n = 0` edge case is degenerate: `MeetStabFamily LD F` over an empty family
  is `⨅ i : Fin 0, _ = ⊤`, i.e. all of `BA.K0`, which equals `LD.G` only when
  `LD.G = ⊤` — vanishingly rare in RelationConstruction setup. Better handled by a separate
  small utility if ever needed.

## Honest ledger

- Every field caller-supplied; no new paper primitive.
- `meet_eq_G` proof: pure Subgroup lattice manipulation via `Subgroup.mem_iInf` +
  `HomOrbitalStab` definitional unfold + by-contradiction.
- `toDetectorCompletenessRecord`: pure field-forward from `n/hn/F/hAll/meet_eq_G`.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Downstream unchanged: A73/A75-A82 all unchanged; A83 is a NEW verifier layer,
  producing input for A77.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A77_DetectorReindex
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A82_GStableDetectorCase
import Mathlib.Algebra.Group.Subgroup.Lattice

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion

/-! ### A83.1 : the finite G-stable separator family record. -/

/-- **A83.1 — `FiniteGStableSeparatorFamily`** (Noi CATCH iter 26): the caller-packed
finite family of admissible, G-stable Hom labels that jointly separate every out-of-G
element of `LD.H`. Consumed by A83.3 `meet_eq_G` to conclude
`MeetStabFamily LD F = LD.G`. -/
structure FiniteGStableSeparatorFamily {BA : BoolAction} (LD : LocalData BA) where
  /-- Family length. -/
  n : ℕ
  /-- The family is nonempty (needed to project meet membership into `LD.H`). -/
  hn : 0 < n
  /-- The separator family. -/
  F : Fin n → HomLabel BA
  /-- Full-family admissibility. -/
  hAll : ∀ i, Admissible LD (F i)
  /-- G-stability: every G-element stabilises every label. -/
  hGle : ∀ i, LD.G ≤ HomOrbitalStab LD (F i)
  /-- Separator property: every out-of-G element is excluded by at least one label. -/
  hSep : ∀ (h : LD.H), (h : BA.K0) ∉ LD.G →
    ∃ i, (h : BA.K0) ∉ HomOrbitalStab LD (F i)

namespace FiniteGStableSeparatorFamily

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### A83.2 : the auxiliary projection to `LD.H`. -/

/-- **A83.2 (private)** — meet membership projects into `LD.H` via any index. Uses
`hn : 0 < n` to pick index `⟨0, hn⟩`, then unfolds `HomOrbitalStab LD (F 0) = LD.H ⊓
LabelStab (F 0) ≤ LD.H`. -/
private theorem mem_H_of_mem_meet
    (S : FiniteGStableSeparatorFamily LD) {x : BA.K0}
    (hx : x ∈ MeetStabFamily LD S.F) : x ∈ LD.H := by
  rw [MultiTagFusion.meetStabFamily_def, Subgroup.mem_iInf] at hx
  have h0 := hx ⟨0, S.hn⟩
  rw [MultiTagFusion.homOrbitalStab_def] at h0
  exact h0.1

/-! ### A83.3 : the payoff — meet identity. -/

/-- **A83.3 — `meet_eq_G`**: the payoff theorem. Given a `FiniteGStableSeparatorFamily`,
the H-relative stabilizer meet across the family equals `LD.G`.

Proof outline:
- `LD.G ≤ meet`: by `Subgroup.mem_iInf`, an element is in the meet iff it's in every
  `HomOrbitalStab (F i)`; `hGle i` gives exactly this for G-elements.
- `meet ≤ LD.G`: take `x ∈ meet`. First `x ∈ LD.H` via A83.2. If `x ∉ LD.G`,
  `hSep ⟨x, _⟩` gives an index `i` with `x ∉ HomOrbitalStab (F i)`, contradicting
  meet membership. So `x ∈ LD.G`. -/
theorem meet_eq_G (S : FiniteGStableSeparatorFamily LD) :
    MeetStabFamily LD S.F = LD.G := by
  apply le_antisymm
  · -- meet ≤ LD.G
    intro x hx
    -- First: x ∈ LD.H
    have hxH : x ∈ LD.H := S.mem_H_of_mem_meet hx
    -- Now: x ∈ LD.G by contradiction
    by_contra hxG
    obtain ⟨i, hi⟩ := S.hSep ⟨x, hxH⟩ hxG
    -- hx : x ∈ ⨅ i, HomOrbitalStab LD (F i)
    rw [MultiTagFusion.meetStabFamily_def, Subgroup.mem_iInf] at hx
    exact hi (hx i)
  · -- LD.G ≤ meet
    intro g hg
    rw [MultiTagFusion.meetStabFamily_def, Subgroup.mem_iInf]
    intro i
    exact S.hGle i hg

/-! ### A83.4 : the DetectorCompletenessRecord producer. -/

/-- **A83.4 — `toDetectorCompletenessRecord`**: produce A77's
`DetectorCompletenessRecord` from the finite G-stable separator family. Pure field
forward: `n/hn/F/hAll` pass through, `hMeet` is `A83.3 meet_eq_G`. -/
def toDetectorCompletenessRecord (S : FiniteGStableSeparatorFamily LD) :
    DetectorCompletenessRecord LD where
  n := S.n
  hn := S.hn
  F := S.F
  hAll := S.hAll
  hMeet := S.meet_eq_G

end FiniteGStableSeparatorFamily

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

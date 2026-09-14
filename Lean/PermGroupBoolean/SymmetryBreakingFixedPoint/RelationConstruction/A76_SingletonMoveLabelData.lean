/-
# RelationConstruction.A76_SingletonMoveLabelData — caller-packed singleton-move label interface (hMeet Case 1)

Iter 19 §2 (Noi CATCH 2026-07-01 §2 / iter 19 direction): the caller-packed label
interface for **hMeet Case 1** — "hG moves an atom/direction A to hA with hA≠A, while
no element of LD.G performs the same move". Provides the label data + admissibility +
stabilizer identification + separation, so hMeet Case 1 becomes a finite meet over
`SingletonMoveLabel`-produced labels.

## Design

Per CATCH §2 audit: A05_Tagged has no singleton API (only `SeparatedFirstFaithfulLayer`,
`ReservoirFusionHall`, `HallAllocationProblem`). So we take the "small new record" path.

`SingletonMoveLabelData LD` bundles:
- `AtomDir : Type` — the atom/direction carrier.
- `actH, actG` — the H- and G-actions on `AtomDir`.
- `label : AtomDir → AtomDir → HomLabel BA` — the singleton-move label constructor.
- `SingletonMoveStab : AtomDir → AtomDir → Subgroup BA.K0` — the caller-supplied
  form of the stabilizer (paper: `{x ∈ LD.H | x • A = A ∧ x • B = B}`, but we let
  the caller name it and only assert the equalities we need downstream).
- `admissible_of_G_orbit` — same-G-orbit ⇒ label admissible.
- `stabilizer_eq` — `HomOrbitalStab LD (label A B) = SingletonMoveStab A B`.
- `separates_H_move` — for `h : LD.H` that moves `A`, `h` is NOT in
  `SingletonMoveStab A (h · A)`.

Deliberately NOT proved here (hMeet Case 1 full finite-meet assembly is deferred to
a later A78 finite-meet layer). We provide two SMALL consumer theorems:
- `case1_excludes_motion` — the label `label A (actH h A)` for a moving `h : LD.H`
  has `h ∉ HomOrbitalStab LD (label ...)`, so it "cuts" that motion.
- `case1_detector_label` — combining `admissible_of_G_orbit` and
  `case1_excludes_motion`, we get an admissible label whose H-relative stabilizer
  excludes the offending motion.

## Honest ledger

- Every field caller-supplied; no new paper primitive claimed here.
- The two `case1_*` consumer theorems are **[✓ Lean]**, pure projection + `simp` from
  the caller-supplied stabilizer_eq and separates_H_move.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Downstream unchanged: A73 / A75 still consume their respective bundles. `LocalData`
  is NOT mutated. Case 2/3 records (`ProductSplitLabelData`, `DiagonalCouplingLabelData`)
  and the full hMeet assembly are explicitly deferred (CATCH §4).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A59_MultiTagFusionInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion

/-! ### A76.1 : the caller-packed singleton-move label record. -/

/-- **A76.1 — `SingletonMoveLabelData`** (Noi CATCH iter 19 §2): the caller-packed
singleton-move label interface for **hMeet Case 1**.

Every field is caller-supplied; downstream consumers project. Semantically the caller
is asserting that the singleton-source Hom label `label A B` associated with the pair
`(A, B)` is admissible whenever `A` and `B` lie in the same G-orbit, that its
H-relative stabilizer equals a caller-named form `SingletonMoveStab A B`, and that
`SingletonMoveStab` separates `H`-motions (any `h : LD.H` that moves an atom `A` is
not in the stabilizer of the moved pair).

The paper's `singletonSourceMove` construction (source = singleton cell for `A`,
target = singleton cell for `hA`, plus a tag/phase for admissibility) matches this
shape with `SingletonMoveStab A B := {x ∈ LD.H | x • A = A ∧ x • B = B}`. But the
record itself is agnostic to that particular formula — any caller-supplied
`SingletonMoveStab` that satisfies the field equalities is a valid inhabitant. -/
structure SingletonMoveLabelData {BA : BoolAction} (LD : LocalData BA) where
  /-- The atom/direction carrier (paper: singleton phases of the visible layer). -/
  AtomDir : Type
  /-- The `LD.H`-action on `AtomDir`. -/
  actH : LD.H → AtomDir → AtomDir
  /-- The `LD.G`-action on `AtomDir` (typically the restriction of `actH` to `LD.G`). -/
  actG : LD.G → AtomDir → AtomDir
  /-- The singleton-source Hom label constructor. -/
  label : AtomDir → AtomDir → HomLabel BA
  /-- The caller-named stabilizer form (paper: `{x ∈ LD.H | x • A = A ∧ x • B = B}`). -/
  SingletonMoveStab : AtomDir → AtomDir → Subgroup BA.K0
  /-- **[caller field]**: same-G-orbit ⇒ label admissible. -/
  admissible_of_G_orbit :
    ∀ A B, (∃ g : LD.G, actG g A = B) → Admissible LD (label A B)
  /-- **[caller field]**: H-relative stabilizer of the label equals the caller-named
  `SingletonMoveStab`. -/
  stabilizer_eq :
    ∀ A B, HomOrbitalStab LD (label A B) = SingletonMoveStab A B
  /-- **[caller field]**: `SingletonMoveStab A (h · A)` excludes moving `h : LD.H`. -/
  separates_H_move :
    ∀ (h : LD.H) A, actH h A ≠ A → (h : BA.K0) ∉ SingletonMoveStab A (actH h A)

namespace SingletonMoveLabelData

variable {BA : BoolAction} {LD : LocalData BA} (D : SingletonMoveLabelData LD)

/-! ### A76.2 : consumer theorem — Case 1 excludes the offending motion. -/

/-- **A76.2 — `case1_excludes_motion`**: for any `h : LD.H` that moves an atom `A`,
the H-relative stabilizer of the singleton-move label `label A (actH h A)` excludes
`h`. This is the "cut" step in the hMeet Case 1 argument: the label removes
`h : LD.H \ LD.G` from the finite meet.

Proof: rewrite `HomOrbitalStab` to `SingletonMoveStab` via `stabilizer_eq`, then
apply `separates_H_move`. -/
theorem case1_excludes_motion
    (h : LD.H) (A : D.AtomDir) (hmove : D.actH h A ≠ A) :
    (h : BA.K0) ∉ HomOrbitalStab LD (D.label A (D.actH h A)) := by
  rw [D.stabilizer_eq]
  exact D.separates_H_move h A hmove

/-! ### A76.3 : consumer theorem — Case 1 admissible detector label. -/

/-- **A76.3 — `case1_detector_label`**: combining `admissible_of_G_orbit` with
`case1_excludes_motion`, we get an admissible label whose H-relative stabilizer
excludes the offending motion. This is the packaged Case 1 "detector label" —
paper: "for each H-motion not in G, add β = label(A,hA); its HomOrbitalStab excludes
that motion".

Precondition: `hG_orbit` witnesses that `actH h A` lies in the G-orbit of `A`
(so the label is admissible — G-transport is set up). -/
theorem case1_detector_label
    (h : LD.H) (A : D.AtomDir)
    (hmove : D.actH h A ≠ A)
    (hG_orbit : ∃ g : LD.G, D.actG g A = D.actH h A) :
    ∃ β : HomLabel BA,
      Admissible LD β ∧ (h : BA.K0) ∉ HomOrbitalStab LD β :=
  ⟨D.label A (D.actH h A),
    D.admissible_of_G_orbit A (D.actH h A) hG_orbit,
    D.case1_excludes_motion h A hmove⟩

end SingletonMoveLabelData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

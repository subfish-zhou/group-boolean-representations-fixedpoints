/-
# RelationConstruction.A26_BadBoundUnion — Sub-G2a-F §5.2 bad_bound proof (八千代 build)

Builds Noi's Sub-G2a-F decomposition of A25's `bad_bound` field
`|Bad(p)| ≤ forbidden(p)` into the master union bound `(U)` + the four F1–F4
charging estimates. Per my build-to-audit pattern, this file COMPILES the
combinator and FULLY DISCHARGES the parts that are pure Lean, isolating exactly
the genuine §5.2 geometry residue:

  [✓ Lean]  `bad_code_bound` (F3): `BadCode = Raw ∩ Used ⊆ Used`, so
            `|BadCode| ≤ |Used| = codeBound`. PURE subset cardinality — NO
            geometry. Discharged here via `inter_subset_right`.
  [✓ Lean]  `bad_bound`: from `bad_subset_union` (U) + the four component bounds
            + `forbidden_eq`, via `card_le_card` ∘ `card_union_le` (×3) ∘ `omega`.
            This is the master union bound, FULLY Lean.
  [△ paper] `bad_rel_bound` (F1), `bad_mark_bound` (F2), `bad_noise_bound` (F4) —
            the irreducible §5.2 incidence-charging injections (relation-lift
            footprints, marker/base regions, clean-reservoir intersection
            `|R ∩ gR| < L`). Carried as fields. NOT axioms: concrete §5.2
            charging lemmas. F3 is NOT among the residues — it is derived.

Mount: `ReserveBankConstruction.bad_bound (A25) := (someBadDecomp).bad_bound`.
So A25's `bad_bound` field is replaced by the 3 geometry charging lemmas F1/F2/F4
+ the union/exactness structure, dropping F3 entirely.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A22_ReserveBankAbundanceData

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

open Finset

variable {Slot : Type*} [Fintype Slot] [DecidableEq Slot]
variable {Profile : Type*} [Fintype Profile] [DecidableEq Profile]

/-- **Sub-G2a-F (Noi spec).** §5.2 bad-slot decomposition data. `Bad` splits into
the four charging categories; F1/F2/F4 are carried geometry, F3 is derived from
`BadCode = Raw ∩ Used`. -/
structure BadSlotDecomposition
    (Profile Slot : Type*) [Fintype Profile] [DecidableEq Profile]
    [Fintype Slot] [DecidableEq Slot] where
  Raw : Profile → Finset Slot
  Bad : Profile → Finset Slot
  BadRel : Profile → Finset Slot
  BadMark : Profile → Finset Slot
  BadCode : Profile → Finset Slot
  BadNoise : Profile → Finset Slot
  /-- private-code occupancy region (F3 input). -/
  Used : Profile → Finset Slot
  relBound : Profile → Nat
  markBound : Profile → Nat
  codeBound : Profile → Nat
  noiseBound : Profile → Nat
  forbidden : Profile → Nat
  /-- master decomposition (U): `Bad` is covered by the four categories. -/
  bad_subset_union : ∀ p,
    Bad p ⊆ BadRel p ∪ BadMark p ∪ BadCode p ∪ BadNoise p
  /-- `forbidden` is the sum of the four budgets. -/
  forbidden_eq : ∀ p,
    forbidden p = relBound p + markBound p + codeBound p + noiseBound p
  /-- §5.2 F1 relation-lift charging (geometry). -/
  bad_rel_bound : ∀ p, (BadRel p).card ≤ relBound p
  /-- §5.2 F2 marker/base charging (geometry). -/
  bad_mark_bound : ∀ p, (BadMark p).card ≤ markBound p
  /-- §5.2 F4 clean-reservoir noise charging (geometry). -/
  bad_noise_bound : ∀ p, (BadNoise p).card ≤ noiseBound p
  /-- F3 structural input: bad-code slots are exactly the raw slots hitting the
  pre-used private-code region. PURE subset shape, no geometry. -/
  badCode_def : ∀ p, BadCode p = Raw p ∩ Used p
  /-- F3 budget definition: the code budget is the used-region cardinality. -/
  codeBound_def : ∀ p, codeBound p = (Used p).card

namespace BadSlotDecomposition

variable (D : BadSlotDecomposition Profile Slot)

/-- **F3 (DISCHARGED, pure subset cardinality).** `BadCode = Raw ∩ Used ⊆ Used`,
so `|BadCode| ≤ |Used| = codeBound`. No geometry input. -/
theorem bad_code_bound (p : Profile) : (D.BadCode p).card ≤ D.codeBound p := by
  rw [D.badCode_def p, D.codeBound_def p]
  exact card_le_card (inter_subset_right)

/-- **Sub-G2a-F main (Noi §1 master union bound, verified).** From (U) + F1 + F2 +
F3(derived) + F4 + `forbidden_eq`, the bad slots are bounded by `forbidden`:
`|Bad| ≤ |BadRel|+|BadMark|+|BadCode|+|BadNoise| ≤ forbidden`. -/
theorem bad_bound (p : Profile) : (D.Bad p).card ≤ D.forbidden p := by
  -- (U): Bad ⊆ union, so |Bad| ≤ |union|.
  have hsub : (D.Bad p).card ≤
      (D.BadRel p ∪ D.BadMark p ∪ D.BadCode p ∪ D.BadNoise p).card :=
    card_le_card (D.bad_subset_union p)
  -- union bound, peeling the left-associated ∪ three times.
  have hu : (D.BadRel p ∪ D.BadMark p ∪ D.BadCode p ∪ D.BadNoise p).card ≤
      (D.BadRel p).card + (D.BadMark p).card + (D.BadCode p).card
        + (D.BadNoise p).card := by
    calc (D.BadRel p ∪ D.BadMark p ∪ D.BadCode p ∪ D.BadNoise p).card
        ≤ (D.BadRel p ∪ D.BadMark p ∪ D.BadCode p).card + (D.BadNoise p).card :=
          card_union_le _ _
      _ ≤ ((D.BadRel p ∪ D.BadMark p).card + (D.BadCode p).card)
            + (D.BadNoise p).card :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (((D.BadRel p).card + (D.BadMark p).card) + (D.BadCode p).card)
            + (D.BadNoise p).card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
  -- the four component bounds (F3 derived, F1/F2/F4 fields).
  have h1 := D.bad_rel_bound p
  have h2 := D.bad_mark_bound p
  have h3 := D.bad_code_bound p
  have h4 := D.bad_noise_bound p
  rw [D.forbidden_eq p]
  omega

end BadSlotDecomposition

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

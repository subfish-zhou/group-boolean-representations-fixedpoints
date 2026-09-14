/-
# RelationConstruction.A19_ProfileReserveHallData — Sub-A1 profile-capacity Hall (八千代 audit-build)

Builds the core of Noi's Sub-A1 `ProfileReserveHallData` → `RawReserveHallData`
reduction, to PROVE the one non-trivial step typechecks: that the profile-capacity
Hall inequality (`profileHall`) discharges `RawReserveHallData.hallBound` via the
`biUnion Allowed = filter (prof ∈ Compat)` set equality (Noi: "just `Finset.ext`
+ `mem_biUnion` + `mem_filter`; no new math").

  [✓ Lean]  `Allowed ℓ := univ.filter (prof · ∈ Compat ℓ)` makes
            `J.biUnion Allowed = univ.filter (∃ ℓ∈J, prof · ∈ Compat ℓ)`, so
            `profileHall` ⇒ `hallBound` by rewrite. (This file proves exactly
            that bridge lemma + the cardinal inequality transport.)
  [△ paper] construction of `Slot/Profile/prof/Compat` + the capacity inequality
            `ReservoirHallBound_B2` from B2 reserve geometry — paper §5.2,
            carried as the `profileHall` field, NOT derived here.

This isolates the genuine new combinatorial lemma (`ReservoirHallBound_B2`) as an
explicit named field instead of hiding it inside `hallBound`, per Noi's "do not
hide it inside RawReserveHallData.hallBound."

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

open Finset

variable {RR : Type*}
variable {Slot : Type*} [Fintype Slot] [DecidableEq Slot]
variable {Profile : Type*} [DecidableEq Profile]

/-- The `Allowed` set induced by a profile/compat assignment (Noi's definition):
clones whose profile is compatible with `ℓ`. -/
def AllowedOf (prof : Slot → Profile) (Compat : RR → Finset Profile) (ℓ : RR) :
    Finset Slot :=
  univ.filter (fun c => prof c ∈ Compat ℓ)

/-- **The bridge set-equality (Noi: "just `Finset.ext` + `mem_biUnion` +
`mem_filter`").** For a finite family `J`, the union of `Allowed` over `J` equals
the clones compatible with at least one index in `J`. -/
theorem biUnion_allowedOf_eq_filter
    (prof : Slot → Profile) (Compat : RR → Finset Profile) (J : Finset RR) :
    J.biUnion (AllowedOf prof Compat) =
      univ.filter (fun c : Slot => ∃ ℓ ∈ J, prof c ∈ Compat ℓ) := by
  ext c
  simp only [AllowedOf, mem_biUnion, mem_filter, mem_univ, true_and]

/-- **`profileHall` ⇒ `hallBound` transport (verified).** If the profile-capacity
Hall inequality holds (RHS = compatible-clone count), then the `RawReserveHallData`
Hall lower bound (RHS = `(J.biUnion Allowed).card`) holds. Pure rewrite via the
bridge lemma — no new math, exactly as Noi claimed. -/
theorem hallBound_of_profileHall
    (prof : Slot → Profile) (Compat : RR → Finset Profile)
    (profileHall : ∀ J : Finset RR,
      J.card ≤ (univ.filter (fun c : Slot => ∃ ℓ ∈ J, prof c ∈ Compat ℓ)).card)
    (J : Finset RR) :
    J.card ≤ (J.biUnion (AllowedOf prof Compat)).card := by
  rw [biUnion_allowedOf_eq_filter]
  exact profileHall J

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

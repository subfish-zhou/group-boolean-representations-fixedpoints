/-
# RelationConstruction.A30_B2ReserveCapacity — Sub-BC1 seam-(a) (C_o) reserve capacity (八千代 build)

Builds Noi's Sub-BC1 §E: the orbit reserve-capacity clause `(C_o)` —
`∑_{p∈Profile(o)} req p ≤ |Reserve(o)|` — as a DERIVED theorem from explicit
reserve-allocation sizes, not a carried field. Per Noi §E this is "the easiest of
the five once the B2 construction model names `reserveSize`": capacity becomes
pure `Nat` arithmetic once `Reserve(o)` is allocated as
`(sum of requirements) + slack`.

  [✓ Lean]  `reserve_capacity_of_allocation`: from `Reserve_card o = reserveSize o`
            and `reserveSize o = (ProfileOfOrbit o).sum req + slack o`, the capacity
            clause `∑ req ≤ |Reserve o|` is immediate (Nat `le_add_right`).
  [△ paper] the allocation identity `reserveSize_def` (how §5.2 chooses the reserve
            block size = demand+forbidden budget plus slack) is the §5.2
            construction choice, carried as a field. The point: capacity is NOT a
            geometric estimate once allocation sizes are named — it is bookkeeping.

This feeds A27's `exists_disjoint_slicing` (which proves `raw_supply` + disjoint
blocks from `(C_o)` alone), so A30 → A27 → A25 `raw_supply` is now derived from
the B2 allocation model.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A28_B2ConstructionCore

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

open Finset

variable {Slot : Type*} [Fintype Slot] [DecidableEq Slot]
variable {Profile : Type*} [Fintype Profile] [DecidableEq Profile]
variable {ReserveOrbit : Type*} [Fintype ReserveOrbit] [DecidableEq ReserveOrbit]

/-- **Sub-BC1 §E reserve-allocation data.** The §5.2 reserve construction's orbit
allocation: each profile belongs to a reserve orbit, has a requirement `req`
(demand + forbidden budget), and the reserve block for an orbit is sized to host
the total requirement of its profiles plus nonnegative slack. -/
structure ReserveAllocationData
    (Profile ReserveOrbit : Type*)
    [Fintype Profile] [DecidableEq Profile]
    [Fintype ReserveOrbit] [DecidableEq ReserveOrbit] where
  orbitOf : Profile → ReserveOrbit
  req : Profile → Nat
  reserveSize : ReserveOrbit → Nat
  /-- the profiles assigned to a reserve orbit. -/
  ProfileOfOrbit : ReserveOrbit → Finset Profile
  profileOfOrbit_def : ∀ o p, p ∈ ProfileOfOrbit o ↔ orbitOf p = o
  /-- explicit slack: the surplus the §5.2 allocation leaves above the total
  requirement of an orbit's profiles. -/
  slack : ReserveOrbit → Nat
  /-- **§5.2 allocation choice (carried):** the reserve block is sized to host the
  total requirement of its profiles, plus slack. This is the construction's sizing
  decision, the one §5.2 input — once named, capacity is arithmetic. Honest Nat
  form (no truncated-subtraction pathology): `reserveSize = total req + slack`. -/
  reserveSize_def : ∀ o,
    reserveSize o = (ProfileOfOrbit o).sum req + slack o

/-- **(C_o) reserve capacity, DERIVED (verified).** From the allocation sizing,
the total requirement of an orbit's profiles is at most its reserve size. Pure
`Nat.le_add_right` after the allocation identity. This is the seam-(a) `(C_o)`
clause, now a theorem about the §5.2 allocation, not a carried geometric estimate. -/
theorem ReserveAllocationData.reserve_capacity
    (A : ReserveAllocationData Profile ReserveOrbit) (o : ReserveOrbit) :
    (A.ProfileOfOrbit o).sum A.req ≤ A.reserveSize o := by
  rw [A.reserveSize_def o]
  exact Nat.le_add_right _ _

/-- **Capacity transported to an explicit reserve Finset.** If the reserve orbit is
realized as a concrete `Finset Slot` of the allocated size, the capacity clause
holds for the realized block — the exact shape A27's slicing consumes. -/
theorem ReserveAllocationData.reserve_capacity_finset
    (A : ReserveAllocationData Profile ReserveOrbit)
    (Reserve : ReserveOrbit → Finset Slot)
    (hsize : ∀ o, (Reserve o).card = A.reserveSize o)
    (o : ReserveOrbit) :
    (A.ProfileOfOrbit o).sum A.req ≤ (Reserve o).card := by
  rw [hsize o]; exact A.reserve_capacity o

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

/-
# RelationConstruction.A33_ConcreteReserve — Sub-BC3-A33 Part III concrete reserve allocation (八千代 build)

Builds Noi's Sub-BC3-A33 Part III: the concrete reserve allocation that turns
A30's `ReserveAllocationData.reserveSize_def` from a carried field into a `rfl`
theorem of an explicit `Fin`-sized reserve. Per 子鱼's GO to (I) concrete
construction: `reserveSize o := sumReq o + slack o` is a DEFINITION, capacity is
arithmetic, and the reserve block is realized as `Finset (Fin (reserveSize o))`
with `Reserve_card` by `Finset.card_fin`.

  [✓ Lean]  `toReserveAllocationData`: instantiates A30's `ReserveAllocationData`
            with `reserveSize := fun o => sumReq o + slack o` and
            `reserveSize_def := rfl` — NO carried allocation field.
  [✓ Lean]  `concreteReserve o := (univ : Finset (Fin (reserveSize o)))`, with
            `concreteReserve_card : card = reserveSize o` by `card_fin`. Feeds
            A30's `reserve_capacity_finset` and thence A27's slicing.
  [✓ Lean]  `reserve_capacity_concrete`: end-to-end `sumReq o ≤ |concreteReserve o|`,
            the `(C_o)` clause, fully derived from the explicit allocation.

Per Noi §III: A27 already owns the slicing, so A33-reserve stops at the concrete
`Reserve` + capacity theorem. `reserveSize_def` is `rfl`, no truncated subtraction.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
NO carried `reserveSize_def` — it is `rfl` (anti-fake-progress).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A30_B2ReserveCapacity

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

open Finset

/-- **Sub-BC3-A33 Part III (Noi spec).** Concrete reserve allocation data. Each
profile has a requirement `req`; profiles are grouped by reserve orbit; the orbit
reserve is sized to the requested total plus explicit slack. All sizing is a
definition, so A30's `reserveSize_def` becomes `rfl`. -/
structure ConcreteReserveAllocation
    (Profile ReserveOrbit : Type*)
    [Fintype Profile] [DecidableEq Profile]
    [Fintype ReserveOrbit] [DecidableEq ReserveOrbit] where
  orbitOf : Profile → ReserveOrbit
  req : Profile → Nat
  slack : ReserveOrbit → Nat

namespace ConcreteReserveAllocation

variable {Profile ReserveOrbit : Type*}
    [Fintype Profile] [DecidableEq Profile]
    [Fintype ReserveOrbit] [DecidableEq ReserveOrbit]
variable (A : ConcreteReserveAllocation Profile ReserveOrbit)

/-- the profiles assigned to a reserve orbit (concrete filter). -/
def profileOfOrbit (o : ReserveOrbit) : Finset Profile :=
  univ.filter (fun p => A.orbitOf p = o)

@[simp] theorem mem_profileOfOrbit {o : ReserveOrbit} {p : Profile} :
    p ∈ A.profileOfOrbit o ↔ A.orbitOf p = o := by
  simp [profileOfOrbit]

/-- the requested total of an orbit. -/
def sumReq (o : ReserveOrbit) : Nat := (A.profileOfOrbit o).sum A.req

/-- **concrete reserve size = requested total + slack (a DEFINITION).** -/
def reserveSize (o : ReserveOrbit) : Nat := A.sumReq o + A.slack o

/-- **Export to A30 `ReserveAllocationData` (reserveSize_def DISCHARGED as rfl).** -/
def toReserveAllocationData : ReserveAllocationData Profile ReserveOrbit where
  orbitOf := A.orbitOf
  req := A.req
  reserveSize := A.reserveSize
  ProfileOfOrbit := A.profileOfOrbit
  profileOfOrbit_def := fun _ _ => A.mem_profileOfOrbit
  slack := A.slack
  reserveSize_def := fun _ => rfl

/-- concrete reserve block realized as `Fin (reserveSize o)`. -/
def concreteReserve (o : ReserveOrbit) : Finset (Fin (A.reserveSize o)) := univ

@[simp] theorem concreteReserve_card (o : ReserveOrbit) :
    (A.concreteReserve o).card = A.reserveSize o := by
  simp [concreteReserve]

/-- **(C_o) capacity for the concrete reserve, end-to-end DERIVED.** -/
theorem reserve_capacity_concrete (o : ReserveOrbit) :
    A.sumReq o ≤ (A.concreteReserve o).card := by
  rw [A.concreteReserve_card o]
  -- sumReq ≤ sumReq + slack = reserveSize
  exact Nat.le_add_right _ _

/-- the A30 capacity theorem, via the export (same statement, named through A30). -/
theorem reserve_capacity_via_A30 (o : ReserveOrbit) :
    (A.toReserveAllocationData.ProfileOfOrbit o).sum A.toReserveAllocationData.req
      ≤ A.toReserveAllocationData.reserveSize o :=
  A.toReserveAllocationData.reserve_capacity o

end ConcreteReserveAllocation

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

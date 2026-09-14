/-
# RelationConstruction.A22_ReserveBankAbundanceData — Sub-A1''' Lean floor (八千代 audit-build)

Builds Noi's Sub-A1''' `ReserveBankAbundanceData` bookkeeping bridge, the FLOOR of
the seam-(a) reduction tower. Per Noi this "adds no new theorem above A21; it only
names the §5.2 bank object" — but building it (i) verifies the one non-trivial
bookkeeping step `bank_exact ⇒ cap_eq`, and (ii) pushes the Lean floor down to a
single numerical field `bank_abundance`, below which is ONLY the irreducible §5.2
geometric estimate `rawCap(o) - forbidden(p) ≥ demand(p)`.

Complete seam-(a) tower (now ALL compiled, standard cone):
  bank_abundance (field = §5.2 estimate)   ← the ONLY paper obligation left
  ⇒ core_abundance      [A22 toCoreProfileAbundanceData, THIS FILE]
  ⇒ ReservoirHallBound_B2  [A21]
  ⇒ profileHall            [A20]
  ⇒ hallBound              [A19]
  ⇒ RawReserveHallData     [M16.3]
  ⇒ SDR / RFH cut path     [M16.0-M16.3]

  [✓ Lean]  `cap_eq_of_bank_exact`: profile-exactness (`c ∈ Bank p ↔ prof c = p`)
            gives `(Bank p).card = #{c | prof c = p}` — the bookkeeping Noi
            sketched (her `card_filter_eq` name corrected to an explicit
            `Finset.ext` + `congrArg card`).
  [✓ Lean]  `toCoreProfileAbundanceData`: packages a bank datum as an A21 datum,
            so `bank_abundance` feeds A21's `core_abundance` directly.
  [△ paper] `bank_abundance : ∀ p, #{ℓ|core ℓ=p} ≤ (Bank p).card` — the §5.2
            reserve-bank estimate `rawCap(o)-forbidden(p) ≥ demand(p)`, the SOLE
            irreducible seam-(a) geometry obligation.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A21_CoreProfileAbundanceData

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

open Finset

variable {RR : Type*} [Fintype RR] [DecidableEq RR]
variable {Slot : Type*} [Fintype Slot] [DecidableEq Slot]
variable {Profile : Type*} [Fintype Profile] [DecidableEq Profile]

/-- **Sub-A1''' (Noi spec).** Reserve-bank abundance data — the §5.2 floor object.
`Bank p` is the clean reserve bank of profile `p`; `bank_exact` is profile
exactness; `bank_abundance` is the sole numerical §5.2 estimate. -/
structure ReserveBankAbundanceData
    (RR Profile Slot : Type*) [Fintype RR] [DecidableEq RR]
    [Fintype Profile] [DecidableEq Profile]
    [Fintype Slot] [DecidableEq Slot] where
  prof : Slot → Profile
  Compat : RR → Finset Profile
  Bank : Profile → Finset Slot
  /-- profile exactness: a slot is in `Bank p` iff its profile is `p`. -/
  bank_exact : ∀ (p : Profile) (c : Slot), c ∈ Bank p ↔ prof c = p
  core : RR → Profile
  core_mem : ∀ ℓ : RR, core ℓ ∈ Compat ℓ
  /-- paper §5.2 reserve-bank estimate `rawCap(o)-forbidden(p) ≥ demand(p)`:
  each profile's demand fiber is bounded by its clean bank size. -/
  bank_abundance : ∀ p : Profile,
    (univ.filter (fun ℓ : RR => core ℓ = p)).card ≤ (Bank p).card

namespace ReserveBankAbundanceData

variable (D : ReserveBankAbundanceData RR Profile Slot)

/-- **The bookkeeping step (Noi's `cap_eq`, corrected).** Profile exactness gives
`Bank p = {c | prof c = p}` as Finsets, hence equal cardinalities. -/
theorem cap_eq_of_bank_exact (p : Profile) :
    (D.Bank p).card = (univ.filter (fun c : Slot => D.prof c = p)).card := by
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  exact D.bank_exact p c

/-- **Floor packaging.** A reserve-bank datum yields an A21 `CoreProfileAbundanceData`,
so the §5.2 `bank_abundance` estimate feeds the entire compiled Hall tower. -/
def toCoreProfileAbundanceData :
    CoreProfileAbundanceData RR Profile Slot where
  prof := D.prof
  Compat := D.Compat
  core := D.core
  core_mem := D.core_mem
  cap := fun p => (D.Bank p).card
  cap_eq := D.cap_eq_of_bank_exact
  core_abundance := D.bank_abundance

/-- **The full seam-(a) reduction, from the §5.2 floor.** From `bank_abundance`
alone, `profileHall` (and thence `hallBound`) follows through A22→A21→A20→A19. -/
theorem profileHall_of_bankAbundance :
    ∀ J : Finset RR,
      J.card ≤
        (univ.filter (fun c : Slot => ∃ ℓ ∈ J, D.prof c ∈ D.Compat ℓ)).card :=
  D.toCoreProfileAbundanceData.profileHall_of_coreAbundance

end ReserveBankAbundanceData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

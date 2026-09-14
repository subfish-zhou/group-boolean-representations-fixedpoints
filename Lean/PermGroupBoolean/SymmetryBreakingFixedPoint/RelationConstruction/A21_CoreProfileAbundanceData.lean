/-
# RelationConstruction.A21_CoreProfileAbundanceData — Sub-A1'' fiberwise reduction (八千代 audit-build)

Builds Noi's Sub-A1'' reduction of `ReservoirHallBound_B2` to a per-profile
fiberwise reserve count, to PROVE her three-step skeleton typechecks AND to chain
A21 → A20 → A19 end-to-end from the single `core_abundance` field.

Noi's layered chain (now compiled, minus the §5.2 fiber count itself):
  fiberwise reserve abundance by profile   (= core_abundance field, paper §5.2)
  ⇒ dual profile-region abundance ReservoirHallBound_B2   [THIS FILE, proved]
  ⇒ profileHall                                           [A20, proved]
  ⇒ hallBound                                             [A19, proved]
  ⇒ RawReserveHallData → SDR/RFH allocation               [M16.0-M16.3]

  [✓ Lean]  `reservoirHallBound_B2_of_coreProfileAbundance`: core abundance ⇒ the
            dual bound, via `Demand(U) ⊆ {ℓ|core ℓ∈U}` (core_mem) + core-fiber
            decomposition + termwise `sum_le_sum`.
  [✓ Lean]  `toReservoirProfileCapacityData`: packages an A21 datum as an A20
            datum, so A20's `profileHall_of_reservoirHallBound_B2` consumes it
            directly — the WHOLE seam-(a) reduction now flows from `core_abundance`.
  [△ paper] `core_abundance : ∀ p, #{ℓ|core ℓ=p} ≤ cap p` (the fiberwise §5.2
            reserve count) — carried as a field, the SOLE remaining paper geometry
            obligation for seam (a). Per Noi: "not a Hall argument, a per-profile
            fiber count."

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A20_ReservoirProfileCapacityData
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

open Finset

variable {RR : Type*} [Fintype RR] [DecidableEq RR]
variable {Slot : Type*} [Fintype Slot] [DecidableEq Slot]
variable {Profile : Type*} [Fintype Profile] [DecidableEq Profile]

/-- **Sub-A1'' (Noi spec).** Core-profile abundance data: each relation index has a
canonical compatible profile `core ℓ ∈ Compat ℓ`, and every core-profile fiber is
dominated by the reserve capacity of that profile. The `core_abundance` field is
the SOLE §5.2 geometry obligation (a per-profile fiber count, not a Hall argument). -/
structure CoreProfileAbundanceData
    (RR Profile Slot : Type*) [Fintype RR] [DecidableEq RR]
    [Fintype Profile] [DecidableEq Profile]
    [Fintype Slot] [DecidableEq Slot] where
  prof : Slot → Profile
  Compat : RR → Finset Profile
  core : RR → Profile
  core_mem : ∀ ℓ : RR, core ℓ ∈ Compat ℓ
  cap : Profile → Nat
  cap_eq : ∀ p, cap p = (univ.filter fun c : Slot => prof c = p).card
  /-- paper §5.2 fiberwise reserve count: each profile class has at least as many
  clean reserve slots as relation indices whose deterministic core recipe picks it. -/
  core_abundance : ∀ p : Profile,
    (univ.filter (fun ℓ : RR => core ℓ = p)).card ≤ cap p

namespace CoreProfileAbundanceData

variable (D : CoreProfileAbundanceData RR Profile Slot)

/-- **Sub-A1'' main (Noi 3-step skeleton, verified).** Core abundance implies the
dual `ReservoirHallBound_B2` over every profile region `U`. -/
theorem reservoirHallBound_B2_of_coreProfileAbundance :
    ∀ U : Finset Profile,
      (univ.filter (fun ℓ : RR => D.Compat ℓ ⊆ U)).card ≤ U.sum D.cap := by
  intro U
  -- step 1: Demand(U) ⊆ {ℓ | core ℓ ∈ U}, via core_mem
  have hc1 : (univ.filter (fun ℓ : RR => D.Compat ℓ ⊆ U)).card
      ≤ (univ.filter (fun ℓ : RR => D.core ℓ ∈ U)).card := by
    apply Finset.card_le_card
    intro ℓ hℓ
    rw [mem_filter] at hℓ ⊢
    exact ⟨hℓ.1, hℓ.2 (D.core_mem ℓ)⟩
  -- step 2: fiber decomposition over core
  have h2 : (univ.filter (fun ℓ : RR => D.core ℓ ∈ U)).card
      = ∑ p ∈ U, (univ.filter (fun ℓ : RR => D.core ℓ = p)).card := by
    rw [card_eq_sum_card_fiberwise
          (f := D.core) (s := univ.filter (fun ℓ : RR => D.core ℓ ∈ U)) (t := U)
          (fun ℓ hℓ => (mem_filter.mp hℓ).2)]
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    ext ℓ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, hcore⟩; exact hcore
    · intro hcore; exact ⟨hcore ▸ hp, hcore⟩
  -- step 3: termwise abundance
  have h3 : ∑ p ∈ U, (univ.filter (fun ℓ : RR => D.core ℓ = p)).card
      ≤ U.sum D.cap := by
    apply Finset.sum_le_sum
    intro p _
    exact D.core_abundance p
  calc (univ.filter (fun ℓ : RR => D.Compat ℓ ⊆ U)).card
      ≤ (univ.filter (fun ℓ : RR => D.core ℓ ∈ U)).card := hc1
    _ = ∑ p ∈ U, (univ.filter (fun ℓ : RR => D.core ℓ = p)).card := h2
    _ ≤ U.sum D.cap := h3

/-- **End-to-end packaging.** An A21 core-abundance datum yields an A20
`ReservoirProfileCapacityData`, so A20's `profileHall_of_reservoirHallBound_B2`
and thence A19's `hallBound` flow directly from `core_abundance`. -/
def toReservoirProfileCapacityData :
    ReservoirProfileCapacityData RR Profile Slot where
  prof := D.prof
  Compat := D.Compat
  cap := D.cap
  cap_eq := D.cap_eq
  reservoirHallBound_B2 := D.reservoirHallBound_B2_of_coreProfileAbundance

/-- **The full seam-(a) reduction, end-to-end.** From a single `core_abundance`
field, `profileHall` follows (A20 consumes the packaged dual bound). -/
theorem profileHall_of_coreAbundance :
    ∀ J : Finset RR,
      J.card ≤
        (univ.filter (fun c : Slot => ∃ ℓ ∈ J, D.prof c ∈ D.Compat ℓ)).card :=
  D.toReservoirProfileCapacityData.profileHall_of_reservoirHallBound_B2

end CoreProfileAbundanceData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

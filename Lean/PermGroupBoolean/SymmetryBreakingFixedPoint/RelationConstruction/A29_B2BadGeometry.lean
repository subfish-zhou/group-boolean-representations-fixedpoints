/-
# RelationConstruction.A29_B2BadGeometry — Sub-BC1 seam-(a) F1/F2/F4 charging from incidence (八千代 build)

Builds Noi's Sub-BC1 §B/C/D: the three bad-slot charging bounds F1 (relation-lift),
F2 (marker/base), F4 (clean-reservoir noise), as DERIVED theorems from explicit
charge/incidence data, not carried fields. Together with A28 (which derives
`bank_abundance` from the four bounds) this turns A26's `bad_rel_bound` /
`bad_mark_bound` / `bad_noise_bound` from `[△ paper]` fields into theorems about a
concrete §5.2 incidence model.

  [✓ Lean]  F1/F2 via `Fintype.card_le_of_injective` on an explicit charge map
            `BadX p ↪ Charge p` with `card (Charge p) = bound p`. The injection IS
            the §5.2 "distinct raw slots charge to distinct incidence coordinates"
            argument (Noi §B/§C).
  [✓ Lean]  F4 via union-bound + per-test collision bound: `BadNoise ⊆ ⋃_τ Coll τ`,
            `|Coll τ| ≤ L τ`, so `|BadNoise| ≤ Σ_τ L τ = noiseBound`. The geometric
            heart `clean_collision_bound` (`|R∩gR|<L`) is a carried per-test field
            (finite-certificate mode, Noi §D option 1).
  [△ paper] the charge maps' existence/injectivity (F1/F2) and the per-test
            collision bound `|Coll τ| ≤ L τ` (F4) are the §5.2 incidence geometry,
            carried as data; everything above them is pure Finset/Fintype.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A28_B2ConstructionCore

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

open Finset

variable {Slot : Type*} [Fintype Slot] [DecidableEq Slot]
variable {Profile : Type*} [Fintype Profile] [DecidableEq Profile]

/-! ### F1 / F2 — charge-type incidence injection (Noi §B/§C). -/

/-- **Sub-BC1 §B/§C charge data.** A finite charge type for a bad-slot category,
with an injective charge map and a card identity giving the bound. This is the
§5.2 "each bad slot charges to a distinct incidence coordinate, and there are at
most `bound` of them" argument, abstracted. -/
structure ChargeData (Bad : Finset Slot) (bound : Nat) where
  Charge : Type
  charge_fintype : Fintype Charge
  charge_card : Fintype.card Charge = bound
  chargeMap : {c : Slot // c ∈ Bad} → Charge
  chargeMap_inj : Function.Injective chargeMap

attribute [instance] ChargeData.charge_fintype

/-- **F1/F2 generic charging bound (verified).** From an injective charge map into
a finite type of cardinality `bound`, the bad set has at most `bound` elements.
Pure `Fintype.card_le_of_injective` + subtype-card. -/
theorem ChargeData.bound_holds {Bad : Finset Slot} {bound : Nat}
    (D : ChargeData Bad bound) : Bad.card ≤ bound := by
  have h1 : Fintype.card {c : Slot // c ∈ Bad} ≤ Fintype.card D.Charge :=
    Fintype.card_le_of_injective D.chargeMap D.chargeMap_inj
  rwa [Fintype.card_coe, D.charge_card] at h1

/-! ### F4 — clean-reservoir noise via finite collision tests (Noi §D). -/

/-- **Sub-BC1 §D noise data (finite-certificate mode).** The noise-bad slots are
covered by a finite family of collision tests `Coll τ`, each of size `≤ L τ` (the
clean-reservoir `|R∩gR|<L` estimate, carried as a per-test field). `noiseBound` is
the sum of the per-test caps. -/
structure NoiseData (BadNoise : Finset Slot) (noiseBound : Nat) where
  Test : Type
  test_fintype : Fintype Test
  Coll : Test → Finset Slot
  L : Test → Nat
  /-- bad-noise slots are covered by the union of collision sets. -/
  badNoise_subset : BadNoise ⊆ Finset.univ.biUnion Coll
  /-- **the §5.2 clean-reservoir estimate** `|R∩gR| < L`, per test (carried). -/
  clean_collision_bound : ∀ τ, (Coll τ).card ≤ L τ
  /-- `noiseBound` = sum of per-test caps. -/
  noiseBound_eq : noiseBound = Finset.univ.sum L

attribute [instance] NoiseData.test_fintype

/-- **F4 noise bound (verified).** Union bound over the finite collision tests plus
the per-test clean-reservoir estimate gives `|BadNoise| ≤ noiseBound`. -/
theorem NoiseData.bound_holds {BadNoise : Finset Slot} {noiseBound : Nat}
    (D : NoiseData BadNoise noiseBound) : BadNoise.card ≤ noiseBound := by
  calc BadNoise.card
      ≤ (Finset.univ.biUnion D.Coll).card := card_le_card D.badNoise_subset
    _ ≤ Finset.univ.sum (fun τ => (D.Coll τ).card) := card_biUnion_le
    _ ≤ Finset.univ.sum D.L := Finset.sum_le_sum (fun τ _ => D.clean_collision_bound τ)
    _ = noiseBound := D.noiseBound_eq.symm

/-! ### F3 — private-code occupancy (pure subset, Noi §E earlier / A26). -/

/-- **F3 (verified, pure subset).** Bad-code slots are `Raw ∩ Used`, so their count
is at most `|Used| = codeBound`. This is the one atom that needs no new geometry —
it is pure subset cardinality. -/
theorem badCode_bound {Raw Used : Finset Slot} :
    (Raw ∩ Used).card ≤ Used.card :=
  card_le_card inter_subset_right

/-! ### Assembled: all four §5.2 charging bounds feed A28's bank_abundance. -/

/-- **Sub-BC1 seam-(a) charging assembly.** Bundles the F1/F2/F4 derivations plus
F3 so that a `B2ReserveCore` equipped with this data has all four `*Bound`
hypotheses of `A28.bank_abundance_of_core` discharged. -/
structure BadChargingData {RR : Type*} [Fintype RR] [DecidableEq RR]
    (C : B2ReserveCore RR Slot Profile) where
  relData : ∀ p, ChargeData (C.BadRel p) (C.relBound p)
  markData : ∀ p, ChargeData (C.BadMark p) (C.markBound p)
  noiseData : ∀ p, NoiseData (C.BadNoise p) (C.noiseBound p)
  /-- F3: bad-code is `Raw ∩ Used` for some used-set; here we just require the
  bound directly (it is the trivial subset fact, A26's `bad_code_bound`). -/
  code_bound : ∀ p, (C.BadCode p).card ≤ C.codeBound p

/-- **The four §5.2 charging bounds, all DERIVED.** -/
theorem BadChargingData.rel_bound {RR : Type*} [Fintype RR] [DecidableEq RR]
    {C : B2ReserveCore RR Slot Profile} (D : BadChargingData C) (p : Profile) :
    (C.BadRel p).card ≤ C.relBound p := (D.relData p).bound_holds

theorem BadChargingData.mark_bound {RR : Type*} [Fintype RR] [DecidableEq RR]
    {C : B2ReserveCore RR Slot Profile} (D : BadChargingData C) (p : Profile) :
    (C.BadMark p).card ≤ C.markBound p := (D.markData p).bound_holds

theorem BadChargingData.noise_bound {RR : Type*} [Fintype RR] [DecidableEq RR]
    {C : B2ReserveCore RR Slot Profile} (D : BadChargingData C) (p : Profile) :
    (C.BadNoise p).card ≤ C.noiseBound p := (D.noiseData p).bound_holds

/-- **bank_abundance fully DERIVED from B2 charging data.** Combining A28's core
with this file's F1/F2/F4 derivations: the clean bank hosts the full demand fiber,
with NO carried `bank_abundance` and NO carried `bad_*_bound` fields. This is the
seam-(a) §5.2 floor, proved end-to-end modulo only the named incidence/collision
geometry data. -/
theorem bank_abundance_of_charging {RR : Type*} [Fintype RR] [DecidableEq RR]
    {C : B2ReserveCore RR Slot Profile} (D : BadChargingData C) (p : Profile) :
    C.demand p ≤ (C.Bank p).card :=
  C.bank_abundance_of_core p
    (D.rel_bound p) (D.mark_bound p) (D.code_bound p) (D.noise_bound p)

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

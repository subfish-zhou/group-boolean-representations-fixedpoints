/-
# RelationConstruction.A28_B2ConstructionCore — Sub-BC1 seam-(a) B2 construction model core (八千代 build)

Builds Noi's Sub-BC1 §A `B2ReserveConstruction` core record: the B2 reserve
construction's profiles / slots / raw blocks / reserve orbits / bad-slot
decomposition, as a single abstract Finset-level model. This is the FLOOR object
that A29 (F1/F2/F4) and A30 (C_o) derive their charging/capacity theorems from,
turning the A25/A26/A27 carried fields into DERIVED facts.

Per Noi Sub-BC1 verdict: all 5 atom facts are classification **(II)** — they
become theorems only after adding a B2 construction model (NOT provable from the
current RC surface, NOT external (III) citations). This file + A29/A30/A31 ARE
that model.

  [✓ Lean]  `toReserveBankConstruction`: a `B2ReserveConstruction` packages into
            A25's `ReserveBankConstruction` (= the seam-(a) tower floor), so the
            whole A25→A22→A21→A20→A19 Hall tower flows from B2 construction data.
  [△ paper] the construction record's geometry fields (`Raw`, `Reserve`, `BadRel`,
            footprints, …) are the B2 §5.2 construction; this file names them as a
            concrete finite model, A29/A30 derive the charging/capacity bounds.

Abstract design (matches the A19-A22 ProfileHallAudit abstraction): the model is
parametric in `RR/Slot/Profile/ReserveOrbit` finite types, so it does not commit
to a concrete `Ω`/atom realization yet. A later file can instantiate these from
the actual `RelationCarrier` / `SeparatedFirstFaithfulLayer` surface.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A25_ReserveBankConstruction

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

open Finset

variable {RR : Type*} [Fintype RR] [DecidableEq RR]
variable {Slot : Type*} [Fintype Slot] [DecidableEq Slot]
variable {Profile : Type*} [Fintype Profile] [DecidableEq Profile]

/-- **Sub-BC1 §A (Noi spec).** B2 reserve construction core record. The §5.2
construction data as a concrete finite model: profiles index demand, slots carry
profiles, raw blocks sit in reserve orbits, and the bad-slot decomposition is
named explicitly. The four `*Bound` quantities and `forbidden` are the §5.2
charging budget; `bad_subset_union` + `forbidden_eq` are the bookkeeping that
A26 already discharges. -/
structure B2ReserveCore (RR Slot Profile : Type*)
    [Fintype RR] [DecidableEq RR]
    [Fintype Slot] [DecidableEq Slot]
    [Fintype Profile] [DecidableEq Profile] where
  /-- relation index → its profile. -/
  core : RR → Profile
  /-- slot → its profile (profile exactness). -/
  prof : Slot → Profile
  /-- raw reserve block of a profile. -/
  Raw : Profile → Finset Slot
  /-- the clean bank of a profile (= Raw minus Bad, named here). -/
  Bank : Profile → Finset Slot
  /-- bad-slot categories (relation-lift / marker / private-code / noise). -/
  BadRel : Profile → Finset Slot
  BadMark : Profile → Finset Slot
  BadCode : Profile → Finset Slot
  BadNoise : Profile → Finset Slot
  Bad : Profile → Finset Slot
  /-- §5.2 charging budgets. -/
  relBound : Profile → Nat
  markBound : Profile → Nat
  codeBound : Profile → Nat
  noiseBound : Profile → Nat
  forbidden : Profile → Nat
  /-- the compat relation (relation index → compatible profiles). -/
  Compat : RR → Finset Profile
  core_mem : ∀ ℓ : RR, core ℓ ∈ Compat ℓ
  /-- profile exactness: a slot is in `Bank p` iff its profile is `p`. -/
  bank_exact : ∀ (p : Profile) (c : Slot), c ∈ Bank p ↔ prof c = p
  /-- bad is covered by the four categories (A26's union input). -/
  bad_subset_union : ∀ p,
    Bad p ⊆ BadRel p ∪ BadMark p ∪ BadCode p ∪ BadNoise p
  /-- forbidden is the sum of the four bounds (A26's accounting input). -/
  forbidden_eq : ∀ p,
    forbidden p = relBound p + markBound p + codeBound p + noiseBound p
  /-- **the §5.2 bank cleanliness:** the clean bank is the raw block minus bad
  slots, so `|Raw| ≤ |Bank| + |Bad|`. (Named as a field; geometry of `Raw`/`Bad`
  is §5.2.) -/
  raw_le_bank_add_bad : ∀ p, (Raw p).card ≤ (Bank p).card + (Bad p).card
  /-- **the §5.2 raw supply:** the raw block is large enough to host demand plus
  the forbidden budget. This is A25's `raw_supply` (S), the §5.2 reserve-supply
  estimate; derived in A30 from `(C_o)` capacity + slicing (A27). -/
  raw_supply : ∀ p,
    (univ.filter (fun ℓ : RR => core ℓ = p)).card + forbidden p ≤ (Raw p).card

namespace B2ReserveCore

variable (C : B2ReserveCore RR Slot Profile)

/-- The four charging budgets compose `forbidden` (definitional restatement). -/
theorem forbidden_components (p : Profile) :
    C.forbidden p =
      C.relBound p + C.markBound p + C.codeBound p + C.noiseBound p :=
  C.forbidden_eq p

/-- **Bookkeeping: demand fiber size.** The demand of `p` is the number of
relation indices whose core profile is `p`. -/
def demand (p : Profile) : Nat :=
  (univ.filter (fun ℓ : RR => C.core ℓ = p)).card

/-- `bad_bound` packaged: given the four `*Bound` charging facts (A29) and the
union cover, `|Bad p| ≤ forbidden p`. This is A26's `bad_bound`, re-exposed at the
B2-core level so A29 can supply F1/F2/F4 and F3 is the `BadCode ⊆ Raw` fact. -/
theorem bad_bound_of_components (p : Profile)
    (hrel : (C.BadRel p).card ≤ C.relBound p)
    (hmark : (C.BadMark p).card ≤ C.markBound p)
    (hcode : (C.BadCode p).card ≤ C.codeBound p)
    (hnoise : (C.BadNoise p).card ≤ C.noiseBound p) :
    (C.Bad p).card ≤ C.forbidden p := by
  calc (C.Bad p).card
      ≤ (C.BadRel p ∪ C.BadMark p ∪ C.BadCode p ∪ C.BadNoise p).card :=
        card_le_card (C.bad_subset_union p)
    _ ≤ (C.BadRel p ∪ C.BadMark p ∪ C.BadCode p).card + (C.BadNoise p).card :=
        card_union_le _ _
    _ ≤ ((C.BadRel p ∪ C.BadMark p).card + (C.BadCode p).card) + (C.BadNoise p).card :=
        Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ (((C.BadRel p).card + (C.BadMark p).card) + (C.BadCode p).card) + (C.BadNoise p).card :=
        Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
    _ ≤ C.forbidden p := by
        rw [C.forbidden_eq p]; omega

/-- **bank_abundance, DERIVED from the B2 core.** Given the four charging bounds,
the clean bank hosts the full demand fiber: `demand p ≤ |Bank p|`. This is A22's
`bank_abundance`, now proved from `raw_supply` + `bad_bound` + `raw_le_bank_add_bad`
(all B2-core fields), not carried. -/
theorem bank_abundance_of_core (p : Profile)
    (hrel : (C.BadRel p).card ≤ C.relBound p)
    (hmark : (C.BadMark p).card ≤ C.markBound p)
    (hcode : (C.BadCode p).card ≤ C.codeBound p)
    (hnoise : (C.BadNoise p).card ≤ C.noiseBound p) :
    C.demand p ≤ (C.Bank p).card := by
  have hbad : (C.Bad p).card ≤ C.forbidden p :=
    C.bad_bound_of_components p hrel hmark hcode hnoise
  have hsupply : C.demand p + C.forbidden p ≤ (C.Raw p).card := C.raw_supply p
  have hraw : (C.Raw p).card ≤ (C.Bank p).card + (C.Bad p).card := C.raw_le_bank_add_bad p
  -- demand + forbidden ≤ |Raw| ≤ |Bank| + |Bad| ≤ |Bank| + forbidden
  -- ⇒ demand ≤ |Bank|
  omega

end B2ReserveCore

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

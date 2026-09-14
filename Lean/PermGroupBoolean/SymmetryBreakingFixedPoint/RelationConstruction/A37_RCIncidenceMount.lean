/-
# RelationConstruction.A37_RCIncidenceMount — Sub-MOUNT-2 RelationCarrier → A32 incidence bridge (八千代 build)

Builds Noi's Sub-MOUNT-2 `RelationCarrierIncidenceMount`: the HONEST bridge from
A05's abstract `RelationCarrier` (Boolean `relationLift`) to A32's concrete
finite-footprint `ConcreteSlotGeometry`. Per Noi §9 `[✗]`: a direct theorem
`RelationCarrier → ConcreteSlotGeometry` would be FAKE — `RelationCarrier` lacks
slot/atom/footprint data. So this file adds the bridge RECORD (carrying `realize`/
`Raw`/`raw_disjoint` = the §5.2 tagged-reservoir/private-interval data) and the
clean EXPORT to A32. The `raw_disjoint` field is the §5.2 Hall/private-interval
disjointness (carried; its proof needs the actual A.5.2 placement names = paper).

  [✓ Lean]  `RelationCarrierIncidenceMount RC`: bridge record over an A05
            `RelationCarrier`, carrying `slotCarrier`/`prof`/`Raw`/`realize` +
            `raw_disjoint` (§5.2 private-interval disjointness).
  [✓ Lean]  `concreteSlotGeometryOfRC`: instantiates A32's `ConcreteSlotGeometry`
            from the mount — so A32's F1/F2/F4 derivations apply to RC-sourced
            geometry, NOT a fake direct `RC → geometry`.
  [✓ Lean]  `badFor_card_le_ofRC`: end-to-end F1/F2 bound for RC-sourced bad slots,
            via A32's `badFor_card_le`.
  [△ paper] the mount's existence for an actual RC — that A.5.2 Hall matching
            assigns disjoint private intervals giving `raw_disjoint` (§3/§7) and
            that `realize_sound` ties footprints to `relationLift` cells — is the
            §5.2 tagged-coding construction (carried; Noi §9 `[△ needs paper names]`).

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A32_ConcreteIncidence
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A05_Tagged

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

open Finset SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA}
variable {L : SeparatedFirstFaithfulLayer LD}

/-- **Sub-MOUNT-2 (Noi spec).** RelationCarrier → incidence bridge. Carries the
§5.2 slot/atom/footprint data that `RelationCarrier` (abstract Boolean lift) does
NOT expose. `raw_disjoint` is the private-interval disjointness from A.5.2 Hall
matching (carried geometry). `Atom Slot Profile : Type` (Type 0) to match A32. -/
structure RelationCarrierIncidenceMount (RC : L.RelationCarrier) where
  Atom : Type
  Slot : Type
  Profile : Type
  atomFin : Fintype Atom
  atomDec : DecidableEq Atom
  atomOrd : LinearOrder Atom
  slotFin : Fintype Slot
  slotDec : DecidableEq Slot
  profFin : Fintype Profile
  profDec : DecidableEq Profile
  /-- each slot is carried by a relation-carrier element (tagged demand). -/
  slotCarrier : Slot → RC.R
  prof : Slot → Profile
  Raw : Profile → Finset Slot
  /-- finite incidence footprint of a slot in the private tagged atom universe. -/
  realize : Slot → Finset Atom
  /-- relation / marker protected footprints (finite atom sets per profile). -/
  RelProtected : Profile → Finset Atom
  MarkProtected : Profile → Finset Atom
  /-- **§5.2 private-profile disjointness (Noi §3/§7):** distinct same-profile raw
  slots occupy disjoint footprints. From A.5.2 Hall matching injectivity +
  private-interval disjointness; carried as the one geometric field. -/
  raw_disjoint : ∀ {p : Profile} {c d : Slot} {a : Atom},
    c ∈ Raw p → d ∈ Raw p → a ∈ realize c → a ∈ realize d → c = d

namespace RelationCarrierIncidenceMount

variable {RC : L.RelationCarrier} (RCM : RelationCarrierIncidenceMount RC)

attribute [instance] RelationCarrierIncidenceMount.atomFin
  RelationCarrierIncidenceMount.atomDec RelationCarrierIncidenceMount.atomOrd
  RelationCarrierIncidenceMount.slotFin RelationCarrierIncidenceMount.slotDec
  RelationCarrierIncidenceMount.profFin RelationCarrierIncidenceMount.profDec

/-- **Export to A32 `ConcreteSlotGeometry` (Noi §8).** The bridge instantiates
A32's concrete geometry, so A32's least-atom charge / F1/F2/F4 derivations apply
to RC-sourced geometry. NOT a fake `RC → geometry` direct theorem: the slot/atom/
footprint data come from the MOUNT, the abstract `RC` only tags slots. -/
def concreteSlotGeometryOfRC :
    ConcreteSlotGeometry RCM.Atom RCM.Slot RCM.Profile where
  prof := RCM.prof
  Raw := RCM.Raw
  realize := RCM.realize
  raw_disjoint := RCM.raw_disjoint

/-- **F1/F2 bound for RC-sourced bad slots (end-to-end).** A32's `badFor_card_le`
applied to the RC bridge: the relation/marker bad slots of a profile are bounded
by the protected footprint cardinality, derived from `raw_disjoint`. -/
theorem badFor_card_le_ofRC (Protected : RCM.Profile → Finset RCM.Atom)
    (p : RCM.Profile) :
    ((RCM.concreteSlotGeometryOfRC).BadFor Protected p).card ≤ (Protected p).card :=
  (RCM.concreteSlotGeometryOfRC).badFor_card_le Protected p

/-- **F1 relation bound (named via `RelProtected`).** -/
theorem badRel_card_le_ofRC (p : RCM.Profile) :
    ((RCM.concreteSlotGeometryOfRC).BadFor RCM.RelProtected p).card
      ≤ (RCM.RelProtected p).card :=
  RCM.badFor_card_le_ofRC RCM.RelProtected p

/-- **F2 marker bound (named via `MarkProtected`).** -/
theorem badMark_card_le_ofRC (p : RCM.Profile) :
    ((RCM.concreteSlotGeometryOfRC).BadFor RCM.MarkProtected p).card
      ≤ (RCM.MarkProtected p).card :=
  RCM.badFor_card_le_ofRC RCM.MarkProtected p

end RelationCarrierIncidenceMount

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

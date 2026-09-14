/-
# RelationConstruction.A38_A52Placement — Sub-LP3 A.5.2 placement cert → A37 raw_disjoint (八千代 build)

Builds Noi's Sub-LP3: the A.5.2 finite placement certificate that fills A37's
`raw_disjoint` (and supplies the protected footprints) with a PROJECTION proof,
no new mathematics. Per LP3 §4: the atom universe carries the demand tag as a
coordinate, so `raw_disjoint` is "atom determines its slot" — any shared atom
forces `c = d` by first-coordinate equality.

Lean-friendly abstraction (avoids `LinearOrder (DemandTag × CodeSide × Level)`
product issue): the certificate carries an abstract `Atom` with its instances plus
a `tagOf : Atom → Slot` projection and `realize_tag : a ∈ realize c → tagOf a = c`.
This IS LP3 §3-§4's "first coordinate is the demand tag", stated structurally.

  [✓ Lean]  `A52PlacementCertificate RC`: DemandTag-indexed slots, `realize` with
            the tag-projection `realize_tag` (LP3 §3-§4 private-code namespace).
  [✓ Lean]  `raw_disjoint_proj`: `raw_disjoint` PROVED by first-coordinate (tag)
            equality — the LP3 §4 projection proof, no interval arithmetic needed.
  [✓ Lean]  `toIncidenceMount`: builds A37's `RelationCarrierIncidenceMount` with
            `raw_disjoint` DISCHARGED, so A37→A32 F1/F2 flow from the certificate.
  [△ paper] the certificate's existence for an actual B2 setting — that A.5.2 Hall
            matching produces the tagged `realize`/`privateInterval` with the tag
            coordinate (LP3 §1-§3) — is the §5.2 construction (carried).

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
NO carried `raw_disjoint` — it is DERIVED via the tag projection (anti-fake-progress).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A37_RCIncidenceMount

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

open Finset SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA}
variable {L : SeparatedFirstFaithfulLayer LD}

/-- **Sub-LP3 (Noi spec).** A.5.2 finite placement certificate. Slots ARE atomic
demand tags; each atom in a slot's footprint carries that slot's tag (`realize_tag`),
which is exactly LP3 §4's first-coordinate private-code namespace. From this single
property, `raw_disjoint` is a projection. -/
structure A52PlacementCertificate (RC : L.RelationCarrier) where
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
  prof : Slot → Profile
  slotCarrier : Slot → RC.R
  Raw : Profile → Finset Slot
  realize : Slot → Finset Atom
  RelProtected : Profile → Finset Atom
  MarkProtected : Profile → Finset Atom
  /-- **LP3 §4 tag coordinate:** every atom names the slot whose footprint it lies
  in. This is the private-code namespace property: distinct demands use distinct
  tag coordinates. -/
  tagOf : Atom → Slot
  /-- **LP3 §3-§4:** an atom in `realize c` has tag coordinate `c`. -/
  realize_tag : ∀ (c : Slot) (a : Atom), a ∈ realize c → tagOf a = c

namespace A52PlacementCertificate

variable {RC : L.RelationCarrier} (P : A52PlacementCertificate RC)

attribute [instance] A52PlacementCertificate.atomFin A52PlacementCertificate.atomDec
  A52PlacementCertificate.atomOrd A52PlacementCertificate.slotFin
  A52PlacementCertificate.slotDec A52PlacementCertificate.profFin
  A52PlacementCertificate.profDec

/-- **LP3 §4 `raw_disjoint` (DERIVED by tag projection).** If an atom `a` is in
both `realize c` and `realize d`, then `c = tagOf a = d`. This is the entire §4
proof: the tag coordinate is the private-code namespace, so a shared atom forces
the same slot. No interval arithmetic, no Hall injectivity re-derivation. -/
theorem raw_disjoint_proj {p : P.Profile} {c d : P.Slot} {a : P.Atom}
    (_hc : c ∈ P.Raw p) (_hd : d ∈ P.Raw p)
    (ha : a ∈ P.realize c) (hb : a ∈ P.realize d) : c = d := by
  have h1 : P.tagOf a = c := P.realize_tag c a ha
  have h2 : P.tagOf a = d := P.realize_tag d a hb
  rw [← h1, h2]

/-- **Export to A37 `RelationCarrierIncidenceMount` (raw_disjoint DISCHARGED).** The
certificate fills the bridge record, so A37→A32 F1/F2 charging flows from the
A.5.2 placement data, with `raw_disjoint` proved by the tag projection. -/
def toIncidenceMount : RelationCarrierIncidenceMount RC where
  Atom := P.Atom
  Slot := P.Slot
  Profile := P.Profile
  atomFin := P.atomFin
  atomDec := P.atomDec
  atomOrd := P.atomOrd
  slotFin := P.slotFin
  slotDec := P.slotDec
  profFin := P.profFin
  profDec := P.profDec
  slotCarrier := P.slotCarrier
  prof := P.prof
  Raw := P.Raw
  realize := P.realize
  RelProtected := P.RelProtected
  MarkProtected := P.MarkProtected
  raw_disjoint := P.raw_disjoint_proj

/-- **End-to-end F1 from the A.5.2 certificate.** The relation bad slots of a
profile are bounded by `|RelProtected p|`, via A37's bridge and A32's least-atom
charge — sourced entirely from the placement certificate. -/
theorem badRel_card_le_ofCert (p : P.Profile) :
    ((P.toIncidenceMount.concreteSlotGeometryOfRC).BadFor
        P.toIncidenceMount.RelProtected p).card
      ≤ (P.toIncidenceMount.RelProtected p).card :=
  P.toIncidenceMount.badRel_card_le_ofRC p

end A52PlacementCertificate

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

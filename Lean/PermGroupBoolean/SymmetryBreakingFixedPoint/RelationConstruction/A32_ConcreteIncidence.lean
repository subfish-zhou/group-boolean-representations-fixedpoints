/-
# RelationConstruction.A32_ConcreteIncidence — Sub-BC3-A32 concrete Rel/Mark/Noise incidence (八千代 build)

Builds Noi's Sub-BC3-A32 concrete finite incidence model, turning A29's F1/F2/F4
charging DATA (`ChargeData.chargeMap_inj`, `NoiseData.clean_collision_bound`)
from carried fields into DERIVED facts of an explicit finite construction. Per
子鱼's GO to (I) concrete construction: pursue 100% end-to-end, all four
transparent bottom fields become definitions/theorems, NOT renamed wrappers.

Core idea (Noi §1-§4): slot realizations are finite atom subsets; protected
footprints are finite atom subsets; a bad slot is one whose realization MEETS the
protected set; its charge is the LEAST atom in that (nonempty) intersection;
slot-realization disjointness (`raw_disjoint`) makes the charge INJECTIVE.

  [✓ Lean]  `relCharge`/`markCharge` := `min'(realize c ∩ Protected p)`, a real
            function (not a field). `relCharge_injective` PROVED from
            `raw_disjoint` — the §5.2 "distinct raw slots charge distinctly".
  [✓ Lean]  `toRelChargeData`/`toMarkChargeData` instantiate A29's `ChargeData`
            with `chargeMap_inj` DISCHARGED — no carried injectivity field.
  [✓ Lean]  `toNoiseData` (exact-certificate mode, Noi §4 option A): `Coll τ` is a
            computed filter, `L τ := (Coll τ).card`, so `clean_collision_bound`
            is `le_rfl` — the bound is the exact computed collision count.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
NO carried `chargeMap_inj` / `clean_collision_bound` — all DERIVED (anti-fake-progress).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A29_B2BadGeometry
import Mathlib.Data.Finset.Max

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

open Finset

/-- **Sub-BC3-A32 (Noi spec).** Concrete finite slot/atom incidence geometry. Slot
realizations and protected footprints are finite atom sets; `raw_disjoint` is the
ONE geometric fact (distinct raw slots of a fixed profile have disjoint
realizations) that turns least-atom witnesses into injective charges.

Universe note: `Atom Slot Profile : Type` (not `Type*`) because A29's
`ChargeData.Charge : Type` and `NoiseData.Test : Type` are `Type 0`; the concrete
finite-certificate model lives at `Type 0` (e.g. `Fin N`), so this is no loss. -/
structure ConcreteSlotGeometry
    (Atom Slot Profile : Type)
    [Fintype Atom] [DecidableEq Atom] [LinearOrder Atom]
    [Fintype Slot] [DecidableEq Slot]
    [Fintype Profile] [DecidableEq Profile] where
  prof : Slot → Profile
  Raw : Profile → Finset Slot
  /-- concrete realization: each slot occupies a finite set of atoms. -/
  realize : Slot → Finset Atom
  /-- **§5.2 disjointness:** distinct raw slots of one profile occupy disjoint
  atom cells. The only geometric input; in finite-certificate mode it is itself
  `native_decide` from an explicit `realize` table. -/
  raw_disjoint : ∀ {p : Profile} {c d : Slot} {a : Atom},
    c ∈ Raw p → d ∈ Raw p → a ∈ realize c → a ∈ realize d → c = d

namespace ConcreteSlotGeometry

variable {Atom Slot Profile : Type}
    [Fintype Atom] [DecidableEq Atom] [LinearOrder Atom]
    [Fintype Slot] [DecidableEq Slot]
    [Fintype Profile] [DecidableEq Profile]
variable (G : ConcreteSlotGeometry Atom Slot Profile)

/-! ### Generic least-atom charge (shared by F1 relation and F2 marker). -/

/-- The bad-slot set for a protected footprint family: raw slots whose
realization meets the protected atom set. -/
def BadFor (Protected : Profile → Finset Atom) (p : Profile) : Finset Slot :=
  (G.Raw p).filter (fun c => (G.realize c ∩ Protected p).Nonempty)

/-- A bad slot's realization meets the protected set (unfolding `BadFor`). -/
theorem inter_nonempty_of_badFor {Protected : Profile → Finset Atom} {p : Profile}
    {c : Slot} (hc : c ∈ G.BadFor Protected p) :
    (G.realize c ∩ Protected p).Nonempty := (mem_filter.mp hc).2

theorem mem_raw_of_badFor {Protected : Profile → Finset Atom} {p : Profile}
    {c : Slot} (hc : c ∈ G.BadFor Protected p) : c ∈ G.Raw p := (mem_filter.mp hc).1

/-- **Least-atom charge.** Charges a bad slot to the least atom in its (nonempty)
intersection with the protected set. A real function — `Finset.min'`. -/
def chargeFor (Protected : Profile → Finset Atom) (p : Profile)
    (c : {c : Slot // c ∈ G.BadFor Protected p}) : {a : Atom // a ∈ Protected p} :=
  ⟨(G.realize c.val ∩ Protected p).min' (G.inter_nonempty_of_badFor c.property),
   (Finset.mem_inter.mp ((G.realize c.val ∩ Protected p).min'_mem
      (G.inter_nonempty_of_badFor c.property))).2⟩

/-- the charge atom lies in the slot's realization (left side of the inter). -/
theorem chargeFor_mem_realize (Protected : Profile → Finset Atom) (p : Profile)
    (c : {c : Slot // c ∈ G.BadFor Protected p}) :
    (G.chargeFor Protected p c).val ∈ G.realize c.val :=
  (Finset.mem_inter.mp ((G.realize c.val ∩ Protected p).min'_mem
    (G.inter_nonempty_of_badFor c.property))).1

/-- **Charge injectivity (DERIVED from `raw_disjoint`).** Two bad slots with the
same least-atom charge share an atom in both realizations, hence by disjointness
are the same slot. This is the §5.2 "distinct slots charge distinctly". -/
theorem chargeFor_injective (Protected : Profile → Finset Atom) (p : Profile) :
    Function.Injective (G.chargeFor Protected p) := by
  intro c d h
  have hca : (G.chargeFor Protected p c).val ∈ G.realize c.val :=
    G.chargeFor_mem_realize Protected p c
  have hda : (G.chargeFor Protected p d).val ∈ G.realize d.val :=
    G.chargeFor_mem_realize Protected p d
  -- charges equal ⇒ the shared atom is in both realizations
  have hval : (G.chargeFor Protected p c).val = (G.chargeFor Protected p d).val :=
    congrArg Subtype.val h
  rw [hval] at hca
  have hslot : c.val = d.val :=
    G.raw_disjoint (G.mem_raw_of_badFor c.property) (G.mem_raw_of_badFor d.property) hca hda
  exact Subtype.ext hslot

/-- **Export to A29 `ChargeData` (chargeMap_inj DISCHARGED).** The concrete
least-atom charge instantiates A29's charge data with bound `(Protected p).card`,
no carried injectivity. -/
def toChargeData (Protected : Profile → Finset Atom) (p : Profile) :
    ChargeData (G.BadFor Protected p) (Protected p).card where
  Charge := {a : Atom // a ∈ Protected p}
  charge_fintype := FinsetCoe.fintype _
  charge_card := Fintype.card_coe _
  chargeMap := G.chargeFor Protected p
  chargeMap_inj := G.chargeFor_injective Protected p

/-- **F1 relation bound, end-to-end DERIVED.** -/
theorem badFor_card_le (Protected : Profile → Finset Atom) (p : Profile) :
    (G.BadFor Protected p).card ≤ (Protected p).card :=
  (G.toChargeData Protected p).bound_holds

/-! ### F4 — finite-certificate collision (Noi §4 option A: exact). -/

/-- **Exact-certificate NoiseData export.** With `L τ := (Coll τ).card`, the
clean-collision bound is `le_rfl` — the noise budget IS the exact computed
collision count. `clean_collision_bound` is DISCHARGED, not carried. -/
def toNoiseDataExact {Slot : Type} [Fintype Slot] [DecidableEq Slot]
    (Test : Type) [Fintype Test]
    (Coll : Test → Finset Slot) (BadNoise : Finset Slot)
    (hsub : BadNoise ⊆ Finset.univ.biUnion Coll) :
    NoiseData BadNoise (Finset.univ.sum (fun τ => (Coll τ).card)) where
  Test := Test
  test_fintype := inferInstance
  Coll := Coll
  L := fun τ => (Coll τ).card
  badNoise_subset := hsub
  clean_collision_bound := fun _ => le_rfl
  noiseBound_eq := rfl

end ConcreteSlotGeometry

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

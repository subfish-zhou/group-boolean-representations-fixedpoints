/-
# RelationConstruction.A25_ReserveBankConstruction — Sub-G2a-FULL §5.2 bank_abundance proof (八千代 build)

Builds Noi's Sub-G2a-FULL cardinal chain `|Bank(p)| ≥ rawCap(p) - forbidden(p) ≥
demand(p)`, PROVING `bank_abundance` (A22's floor field) from the §5.2 construction
fields `raw_supply` + `bad_bound` + `bank_def`. This pushes the seam-(a) residue
one level DOWN: from `bank_abundance` (which A22 carried as a field) to the explicit
§5.2 geometry inputs `raw_supply` (raw reserve supply, S) + `bad_bound` (forbidden
union bound, F). Per Noi: "the only non-Finset construction work is raw_supply and
the four components of bad_bound; those are explicit §5.2 lemmas, not Cert axioms."

  [✓ Lean]  `bank_abundance_of_construction`: `raw_supply` + `bad_bound` + `bank_def`
            ⇒ `bank_abundance` (= A22 field), via `le_card_sdiff` + ℕ-arithmetic.
            NO subtraction pathology (raw_supply gives forbidden ≤ rawCap).
  [✓ Lean]  `toReserveBankAbundanceData`: packages the construction as an A22
            datum, so the whole tower A25→A22→A21→A20→A19 flows from §5.2 fields.
  [△ paper] `raw_supply : ∀ p, demand p + forbidden p ≤ rawCap p` (S) and the four
            `(F1-F4)` bad-slot bounds composing `bad_bound` — these are the
            irreducible §5.2 reserve geometry, carried as fields. NOT axioms: they
            are concrete construction lemmas (Lemma 2.1 + 2.2 in Sub-G2a-FULL).

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A22_ReserveBankAbundanceData

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

open Finset

variable {RR : Type*} [Fintype RR] [DecidableEq RR]
variable {Slot : Type*} [Fintype Slot] [DecidableEq Slot]
variable {Profile : Type*} [Fintype Profile] [DecidableEq Profile]

/-- **Sub-G2a-FULL (Noi spec).** §5.2 reserve-bank construction data. The clean
bank is `Raw \ Bad`; `raw_supply` (S) and `bad_bound` (F) are the two §5.2
geometry inputs. `bank_abundance` is DERIVED here, not carried. -/
structure ReserveBankConstruction
    (RR Profile Slot : Type*) [Fintype RR] [DecidableEq RR]
    [Fintype Profile] [DecidableEq Profile]
    [Fintype Slot] [DecidableEq Slot] where
  prof : Slot → Profile
  Compat : RR → Finset Profile
  core : RR → Profile
  core_mem : ∀ ℓ : RR, core ℓ ∈ Compat ℓ
  Raw : Profile → Finset Slot
  Bad : Profile → Finset Slot
  forbidden : Profile → Nat
  /-- the clean bank is the raw pool minus the bad slots. -/
  Bank : Profile → Finset Slot
  bank_def : ∀ p, Bank p = Raw p \ Bad p
  /-- profile exactness (E): clean banks are exact `prof` fibers. -/
  bank_exact : ∀ (p : Profile) (c : Slot), c ∈ Bank p ↔ prof c = p
  /-- §5.2 Lemma 2.2 forbidden union bound (F): `|Bad(p)| ≤ forbidden(p)`. -/
  bad_bound : ∀ p, (Bad p).card ≤ forbidden p
  /-- §5.2 Lemma 2.1 raw reserve supply (S): `demand(p) + forbidden(p) ≤ rawCap(p)`,
  where `demand p = #{ℓ|core ℓ=p}` and `rawCap p = (Raw p).card`. -/
  raw_supply : ∀ p,
    (univ.filter (fun ℓ : RR => core ℓ = p)).card + forbidden p ≤ (Raw p).card

namespace ReserveBankConstruction

variable (D : ReserveBankConstruction RR Profile Slot)

/-- **Sub-G2a-FULL main (Noi §§3-4 cardinal chain, verified).** The §5.2
construction fields imply A22's `bank_abundance`:
`demand(p) ≤ rawCap(p) - forbidden(p) ≤ |Raw \ Bad| = |Bank(p)|`. -/
theorem bank_abundance_of_construction (p : Profile) :
    (univ.filter (fun ℓ : RR => D.core ℓ = p)).card ≤ (D.Bank p).card := by
  -- |Raw| - |Bad| ≤ |Raw \ Bad|   (Finset.le_card_sdiff)
  have hsdiff : (D.Raw p).card - (D.Bad p).card ≤ (D.Raw p \ D.Bad p).card :=
    Finset.le_card_sdiff (D.Bad p) (D.Raw p)
  rw [D.bank_def p]
  -- demand + forbidden ≤ rawCap, and |Bad| ≤ forbidden, so demand ≤ rawCap - |Bad|
  have hsupply := D.raw_supply p
  have hbad := D.bad_bound p
  -- pure ℕ arithmetic: demand ≤ rawCap - |Bad| ≤ |Raw \ Bad|
  omega

/-- **Floor packaging.** A §5.2 construction yields an A22 `ReserveBankAbundanceData`
(with `bank_abundance` now PROVED), so the whole Hall tower flows from `raw_supply`
+ `bad_bound`. -/
def toReserveBankAbundanceData :
    ReserveBankAbundanceData RR Profile Slot where
  prof := D.prof
  Compat := D.Compat
  Bank := D.Bank
  bank_exact := D.bank_exact
  core := D.core
  core_mem := D.core_mem
  bank_abundance := D.bank_abundance_of_construction

/-- **Full seam-(a) reduction from the §5.2 floor.** From `raw_supply` + `bad_bound`
(the irreducible §5.2 geometry), `profileHall` (and thence `hallBound`) follows
through A25→A22→A21→A20→A19 — NO axiom. -/
theorem profileHall_of_construction :
    ∀ J : Finset RR,
      J.card ≤
        (univ.filter (fun c : Slot => ∃ ℓ ∈ J, D.prof c ∈ D.Compat ℓ)).card :=
  D.toReserveBankAbundanceData.profileHall_of_bankAbundance

end ReserveBankConstruction

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

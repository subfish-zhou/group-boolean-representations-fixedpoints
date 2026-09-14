/-
# RelationConstruction.A20_ReservoirProfileCapacityData — Sub-A1' dual abundance bound (八千代 audit-build)

Builds Noi's Sub-A1' `ReservoirHallBound_B2` dual profile-abundance inequality +
its derivation of A19's `profileHall`, to PROVE her proof skeleton typechecks.

Chain (Noi's one-line):
  §5.2 dual reservoir abundance over profile regions U  (= reservoirHallBound_B2 field)
  ⇒ profileHall(J)         for U = N(J) = J.biUnion Compat    [THIS FILE, proved]
  ⇒ A19 hallBound          via biUnion_allowedOf_eq_filter    [A19, proved]
  ⇒ M16.3 RawReserveHallData.hallBound
  ⇒ existing Hall/SDR/RFH cut path.

  [✓ Lean]  `profileHall_of_reservoirHallBound_B2`: the dual bound ⇒ profileHall,
            via `J ⊆ Demand(N(J))` (Finset.card_le_card) + the fiber-capacity
            equality `#{c|prof c ∈ U} = Σ_{p∈U} cap p` (Finset.card_eq_sum over
            the `prof` fibers).
  [△ paper] `reservoirHallBound_B2` itself (the dual abundance inequality from B2
            reserve geometry, §5.2) is carried as a field — paper-content, NOT
            derived here.

So seam (a) RawReserveHall existence now has a fully-verified Lean reduction:
once §5.2 supplies the single dual inequality, `RawReserveHallData.hallBound` is a
theorem. This file proves the reduction; the §5.2 abundance proof is the only
remaining paper obligation.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A19_ProfileReserveHallData

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

open Finset

variable {RR : Type*} [Fintype RR] [DecidableEq RR]
variable {Slot : Type*} [Fintype Slot] [DecidableEq Slot]
variable {Profile : Type*} [Fintype Profile] [DecidableEq Profile]

/-- **Sub-A1' (Noi spec).** Reservoir profile-capacity data. The dual abundance
inequality `reservoirHallBound_B2` is the paper §5.2 content (carried as a field);
everything else is finite bookkeeping. -/
structure ReservoirProfileCapacityData
    (RR Profile Slot : Type*) [Fintype RR] [DecidableEq RR]
    [Fintype Slot] [DecidableEq Slot] [Fintype Profile] [DecidableEq Profile] where
  prof : Slot → Profile
  Compat : RR → Finset Profile
  cap : Profile → Nat
  cap_eq : ∀ p, cap p = (univ.filter fun c : Slot => prof c = p).card
  /-- paper §5.2 dual reservoir-abundance inequality: for every profile region
  `U`, the demand forced into `U` is at most the reserve capacity in `U`. -/
  reservoirHallBound_B2 : ∀ U : Finset Profile,
    (univ.filter (fun ℓ : RR => Compat ℓ ⊆ U)).card ≤ U.sum cap

namespace ReservoirProfileCapacityData

variable (D : ReservoirProfileCapacityData RR Profile Slot)

/-- Fiber-capacity equality: the number of slots whose profile lies in `U` equals
`Σ_{p∈U} cap p`. Standard disjoint-fiber decomposition. -/
theorem card_filter_prof_mem_eq_sum_cap (U : Finset Profile) :
    (univ.filter (fun c : Slot => D.prof c ∈ U)).card = U.sum D.cap := by
  -- rewrite each cap p as the fiber card, then assemble via card_biUnion over U
  rw [Finset.card_eq_sum_card_fiberwise
        (f := D.prof) (s := univ.filter (fun c : Slot => D.prof c ∈ U)) (t := U)
        (fun c hc => (mem_filter.mp hc).2)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [D.cap_eq p]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, hc⟩; exact hc
  · intro hc; exact ⟨hc ▸ hp, hc⟩

/-- **Sub-A1' main (Noi skeleton, verified).** The dual abundance bound implies
A19's `profileHall`. Proof: `J ⊆ Demand(N(J))` shrinks `|J|` into the demand
count, the dual bound caps the demand by capacity, and the fiber equality turns
capacity back into the compatible-slot count A19 wants. -/
theorem profileHall_of_reservoirHallBound_B2 :
    ∀ J : Finset RR,
      J.card ≤
        (univ.filter (fun c : Slot => ∃ ℓ ∈ J, D.prof c ∈ D.Compat ℓ)).card := by
  intro J
  set U : Finset Profile := J.biUnion D.Compat with hU
  -- J ⊆ Demand(U) = {ℓ | Compat ℓ ⊆ U}
  have hJsub : J ⊆ univ.filter (fun ℓ : RR => D.Compat ℓ ⊆ U) := by
    intro ℓ hℓ
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    intro p hp
    rw [hU, mem_biUnion]
    exact ⟨ℓ, hℓ, hp⟩
  have h1 : J.card ≤ (univ.filter (fun ℓ : RR => D.Compat ℓ ⊆ U)).card :=
    Finset.card_le_card hJsub
  have h2 := D.reservoirHallBound_B2 U
  have h3 : U.sum D.cap = (univ.filter (fun c : Slot => D.prof c ∈ U)).card :=
    (D.card_filter_prof_mem_eq_sum_cap U).symm
  -- combine: |J| ≤ demand ≤ Σ cap = #{prof ∈ U} = #{∃ ℓ∈J, prof ∈ Compat ℓ}
  have h4 : (univ.filter (fun c : Slot => D.prof c ∈ U)).card
      = (univ.filter (fun c : Slot => ∃ ℓ ∈ J, D.prof c ∈ D.Compat ℓ)).card := by
    apply congrArg Finset.card
    ext c
    simp only [mem_filter, mem_univ, true_and, hU, mem_biUnion]
  calc J.card ≤ (univ.filter (fun ℓ : RR => D.Compat ℓ ⊆ U)).card := h1
    _ ≤ U.sum D.cap := h2
    _ = (univ.filter (fun c : Slot => D.prof c ∈ U)).card := h3
    _ = (univ.filter (fun c : Slot => ∃ ℓ ∈ J, D.prof c ∈ D.Compat ℓ)).card := h4

end ReservoirProfileCapacityData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

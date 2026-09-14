/-
# RelationConstruction.A27_ReserveSlicing — Sub-G2a-S §5.2 raw_supply proof (八千代 build)

Builds Noi's Sub-G2a-S Lemma S0 (labelled reserve partition). The §5.2 raw-block
existence is a DISJOINT SLICING of the orbit reserve into labelled blocks of
prescribed sizes, given only the per-orbit capacity clause
`(C_o): Σ_{p∈Profile(o)} req(p) ≤ |Reserve(o)|`.

Per my build-to-audit pattern, this file PROVES the slicing combinatorics in
pure Lean (Finset induction), so the ONLY residue is the capacity clause `(C_o)`:

  [✓ Lean]  `exists_disjoint_slicing`: from `(C_o)` (Σ req ≤ |Reserve|), there
            exist pairwise-disjoint labelled blocks `block p ⊆ Reserve` with
            `(block p).card = req p` for every `p`. FULL Finset induction — this
            is Noi's S0 "partition" step, discharged. (gives raw_supply AND the
            cross-profile disjointness A25.bank_exact wants, from ONE clause.)
  [✓ Lean]  `raw_supply_of_capacity`: per-profile corollary
            `req p ≤ (block p).card`, i.e. A25's `raw_supply` field, with
            `req p = demand p + forbidden p`.
  [△ paper] `(C_o)`: `Σ_{p∈Profile(o)} (demand p + forbidden p) ≤ |Reserve(o)|`
            — the §5.2 reserve-capacity clause (finite/exact certificate reserve
            list, or random-labelled-block sampling). The SINGLE residue. NOT an
            axiom: a concrete construction-sizing assertion.

So A25's `raw_supply` field is replaced by the capacity clause `(C_o)` ALONE,
and the slicing/disjointness is now Lean-internal.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

open Finset

variable {Slot : Type*} [DecidableEq Slot]
variable {Profile : Type*} [DecidableEq Profile]

/-- **Sub-G2a-S Lemma S0 (labelled reserve partition), DISCHARGED.**
Given a finite reserve `S` and per-profile requirements `req`, if the total
requested capacity over the profile set `ps` fits in `S`
(`(C_o): ∑_{p∈ps} req p ≤ S.card`), then there is a family of pairwise-disjoint
blocks `block p ⊆ S`, each of exact size `req p`. Pure Finset induction. -/
theorem exists_disjoint_slicing (req : Profile → Nat) :
    ∀ (ps : Finset Profile) (S : Finset Slot),
      (∑ p ∈ ps, req p) ≤ S.card →
      ∃ block : Profile → Finset Slot,
        (∀ p ∈ ps, block p ⊆ S) ∧
        (∀ p ∈ ps, (block p).card = req p) ∧
        (∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → Disjoint (block p) (block q)) := by
  intro ps
  induction ps using Finset.induction with
  | empty =>
    intro S _
    exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    intro S hcap
    -- total over insert a s = req a + total over s (a ∉ s).
    rw [Finset.sum_insert ha] at hcap
    -- carve a block of size req a out of S (req a ≤ |S|).
    have hreqa : req a ≤ S.card := le_trans (Nat.le_add_right _ _) hcap
    obtain ⟨Ba, hBa_sub, hBa_card⟩ := Finset.exists_subset_card_eq hreqa
    -- remaining reserve S \ Ba has capacity for the rest.
    have hScard : (S \ Ba).card = S.card - Ba.card :=
      Finset.card_sdiff_of_subset hBa_sub
    have hrest : (∑ p ∈ s, req p) ≤ (S \ Ba).card := by
      rw [hScard, hBa_card]; omega
    obtain ⟨blk, hsub, hcard, hdisj⟩ := ih (S \ Ba) hrest
    -- assemble: a ↦ Ba, others ↦ blk. (blk q ⊆ S\Ba ⊆ S, disjoint from Ba.)
    refine ⟨fun q => if q = a then Ba else blk q, ?_, ?_, ?_⟩
    · -- subset of S
      intro p hp
      by_cases hpa : p = a
      · simp [hpa, hBa_sub]
      · simp only [hpa, if_false]
        rcases Finset.mem_insert.1 hp with h | h
        · exact absurd h hpa
        · exact (hsub p h).trans Finset.sdiff_subset
    · -- card = req
      intro p hp
      by_cases hpa : p = a
      · simp [hpa, hBa_card]
      · simp only [hpa, if_false]
        rcases Finset.mem_insert.1 hp with h | h
        · exact absurd h hpa
        · exact hcard p h
    · -- pairwise disjoint
      intro p hp q hq hpq
      have hblk_in_sdiff : ∀ r ∈ s, blk r ⊆ S \ Ba := hsub
      -- both in s case, or one is a.
      by_cases hpa : p = a
      · -- p = a, q ≠ a, q ∈ s. Ba disjoint from blk q ⊆ S\Ba.
        have hqa : q ≠ a := by rintro rfl; exact hpq (hpa.trans rfl)
        have hqs : q ∈ s := by
          rcases Finset.mem_insert.1 hq with h | h
          · exact absurd h hqa
          · exact h
        simp only [hpa, if_true, hqa, if_false]
        exact Finset.disjoint_of_subset_right (hblk_in_sdiff q hqs)
          (Finset.disjoint_sdiff)
      · by_cases hqa : q = a
        · -- q = a, p ≠ a, p ∈ s. blk p ⊆ S\Ba disjoint from Ba.
          have hps : p ∈ s := by
            rcases Finset.mem_insert.1 hp with h | h
            · exact absurd h hpa
            · exact h
          simp only [hqa, if_true, hpa, if_false]
          exact (Finset.disjoint_of_subset_right (hblk_in_sdiff p hps)
            (Finset.disjoint_sdiff)).symm
        · -- both in s.
          have hps : p ∈ s := by
            rcases Finset.mem_insert.1 hp with h | h
            · exact absurd h hpa
            · exact h
          have hqs : q ∈ s := by
            rcases Finset.mem_insert.1 hq with h | h
            · exact absurd h hqa
            · exact h
          simp only [hpa, if_false, hqa, if_false]
          exact hdisj p hps q hqs hpq

/-- **`raw_supply` per-profile corollary.** With `req p := demand p + forbidden p`,
the slicing's block for `p` has `(block p).card = req p`, so
`demand p + forbidden p ≤ (block p).card`. This is A25's `raw_supply` field,
now derived from `(C_o)` alone. -/
theorem raw_supply_of_capacity (req : Profile → Nat) (ps : Finset Profile)
    (S : Finset Slot) (hcap : (∑ p ∈ ps, req p) ≤ S.card) :
    ∃ block : Profile → Finset Slot,
      ∀ p ∈ ps, req p ≤ (block p).card := by
  obtain ⟨block, _, hcard, _⟩ := exists_disjoint_slicing req ps S hcap
  exact ⟨block, fun p hp => (hcard p hp).ge⟩

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.ProfileHallAudit

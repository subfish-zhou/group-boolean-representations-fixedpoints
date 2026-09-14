/-
Unconditional assembly

Assembles the two case-split theorems
 * `tail_F_surgery_card_2` (|F| = 2 base case)
 * `tail_F_surgery_card_ge_3` (|F| ≥ 3 tail-derangement case)
into the unconditional **the main theorem**:

 `Representable G → FixedPointFreeRepresentable G ∨ SymmetryBreakingFixedPointRepresentable G`

In words: every group representable by some Boolean transition function is
also representable by a fixed-point-free function or by a symmetry-breaking fixed-point type function.

The fully-fixed set `fullyFixed G` always contains the two constants `0ⁿ` and
`1ⁿ` (and these are distinct when `n ≥ 1`), so its cardinality is at least 2.
We build it as a `Finset` via decidability of membership and split on
`card = 2` vs `card ≥ 3`.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization
import PermGroupBoolean.FixedPointNormalization.TailFSurgery
import PermGroupBoolean.FixedPointNormalization.TailFSurgeryMain
import PermGroupBoolean.FixedPointNormalization.TailFSurgeryCard2
import PermGroupBoolean.FixedPointNormalization.TailFSurgeryTail
import Mathlib.Data.Fintype.Pi

open PermGroupBoolean

namespace BooleanFixedPointSymmetry
namespace TailFSurgery

open BoolSeq

variable {n : Nat}

/-! ## Decidability of `fullyFixed` membership -/

/-- Membership in `fullyFixed G` is decidable when `G` is a `Fintype` (we can
 check all group elements) and the ambient permutation type has decidable
 equality. `BoolSeq n = Fin n → Bool` has `DecidableEq`, so `x.rightAct σ = x`
 is decidable for each `σ`. -/
instance fullyFixed_decidablePred
    (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] :
    DecidablePred (· ∈ fullyFixed G) := fun x =>
  decidable_of_iff (∀ σ : G, x.rightAct (σ : Equiv.Perm (Fin n)) = x)
    (Iff.intro (fun h σ hσ => h ⟨σ, hσ⟩) (fun h σ => h (σ : Equiv.Perm (Fin n)) σ.2))

/-! ## `0ⁿ ≠ 1ⁿ` when `n ≥ 1` -/

/-- The constant-`false` and constant-`true` sequences differ when `n ≥ 1`. -/
theorem zero_ne_one_BoolSeq [NeZero n] :
    (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
  intro h
  have hi : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have := congrFun h ⟨0, hi⟩
  exact Bool.noConfusion this

/-! ## The fully-fixed set as a finset -/

/-- The fully-fixed set, packaged as a `Finset` via decidable membership. -/
noncomputable def fullyFixedFinset (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] : Finset (BoolSeq n) :=
  (Finset.univ : Finset (BoolSeq n)).filter (· ∈ fullyFixed G)

theorem mem_fullyFixedFinset_iff
    (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))]
    (x : BoolSeq n) :
    x ∈ fullyFixedFinset G ↔ x ∈ fullyFixed G := by
  unfold fullyFixedFinset
  simp [Finset.mem_filter]

theorem zero_in_fullyFixedFinset
    (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] :
    (fun _ => false : BoolSeq n) ∈ fullyFixedFinset G := by
  rw [mem_fullyFixedFinset_iff]; exact zero_mem_fullyFixed

theorem one_in_fullyFixedFinset
    (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] :
    (fun _ => true : BoolSeq n) ∈ fullyFixedFinset G := by
  rw [mem_fullyFixedFinset_iff]; exact one_mem_fullyFixed

/-- The two-element constant finset `{0ⁿ, 1ⁿ}` has cardinality 2 (when `n ≥ 1`). -/
theorem card_constants_finset [NeZero n] :
    ({(fun _ => false), (fun _ => true)} : Finset (BoolSeq n)).card = 2 := by
  rw [Finset.card_insert_of_notMem, Finset.card_singleton]
  rw [Finset.mem_singleton]
  exact zero_ne_one_BoolSeq

/-- `{0ⁿ, 1ⁿ} ⊆ fullyFixedFinset G`. -/
theorem constants_subset_fullyFixedFinset
    (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] :
    ({(fun _ => false), (fun _ => true)} : Finset (BoolSeq n))
      ⊆ fullyFixedFinset G := by
  intro x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h
  · rw [h]; exact zero_in_fullyFixedFinset G
  · rw [h]; exact one_in_fullyFixedFinset G

theorem fullyFixedFinset_card_ge_2
    (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n] :
    2 ≤ (fullyFixedFinset G).card := by
  calc 2 = ({(fun _ => false), (fun _ => true)} : Finset (BoolSeq n)).card :=
        (card_constants_finset).symm
    _ ≤ (fullyFixedFinset G).card :=
        Finset.card_le_card (constants_subset_fullyFixedFinset G)

/-- If `fullyFixedFinset G` has exactly two elements then it equals `{0ⁿ, 1ⁿ}`
 as a `Set`. -/
theorem fullyFixed_eq_constants_of_card_2
    (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n]
    (hcard : (fullyFixedFinset G).card = 2) :
    fullyFixed G = ({(fun _ => false), (fun _ => true)} : Set (BoolSeq n)) := by
  -- {0ⁿ,1ⁿ} ⊆ fullyFixedFinset G and both have card 2, hence equal as finsets.
  have hsub := constants_subset_fullyFixedFinset G
  have hle : (fullyFixedFinset G).card
      ≤ ({(fun _ => false), (fun _ => true)} : Finset (BoolSeq n)).card := by
    rw [hcard, card_constants_finset]
  have hfin_eq :
      ({(fun _ => false), (fun _ => true)} : Finset (BoolSeq n))
        = fullyFixedFinset G :=
    Finset.eq_of_subset_of_card_le hsub hle
  -- Transport to a Set equality via `mem_fullyFixedFinset_iff`.
  ext x
  rw [← mem_fullyFixedFinset_iff G x, ← hfin_eq]
  rw [Finset.mem_insert, Finset.mem_singleton]
  rfl

/-! ## the main theorem (unconditional) -/

/-- **the main theorem.** Every representable permutation group `G ≤ S_n` (with
 `n ≥ 1`) is representable by a fixed-point-free function OR by a symmetry-breaking fixed-point
 type function. This is the positive answer to Cao–Hsiung Question 2.

 Assembles the `|F| = 2` and `|F| ≥ 3` case-split theorems via a
 cardinality split on `fullyFixed G`. -/
theorem representable_imp_fixedPointFree_or_symmetryBreakingFixedPoint_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n]
    (hRep : Representable G) :
    FixedPointFreeRepresentable G ∨ SymmetryBreakingFixedPointRepresentable G := by
  have h2 : 2 ≤ (fullyFixedFinset G).card := fullyFixedFinset_card_ge_2 G
  by_cases h : (fullyFixedFinset G).card = 2
  · -- |F| = 2 ⇒ fullyFixed G = {0ⁿ, 1ⁿ}.
    have hF := fullyFixed_eq_constants_of_card_2 G h
    exact tail_F_surgery_card_2 hRep hF
  · -- |F| ≥ 3.
    have h3 : 3 ≤ (fullyFixedFinset G).card := by omega
    exact tail_F_surgery_card_ge_3 hRep (fullyFixedFinset G)
      (mem_fullyFixedFinset_iff G)
      (zero_in_fullyFixedFinset G) h3

/-- Compile a theorem for exact fixed-point-free representatives into a theorem
for arbitrary representatives.  This is the shared terminal wiring used by the
SymmetryBreakingFixedPoint branches: the FixedPointNormalization dichotomy either supplies the exact FixedPointFree base consumed
by `hTerminal`, or has already supplied the desired symmetry-breaking fixed-point representative. -/
theorem symmetryBreakingFixedPointRepresentable_of_representable_of_exactFixedPointFreeTerminal
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n]
    (hRep : Representable G)
    (hTerminal : ∀ base : BoolSeq n → BoolSeq n,
      Sym base = G → FixedPointFree base → SymmetryBreakingFixedPointRepresentable G) :
    SymmetryBreakingFixedPointRepresentable G := by
  rcases representable_imp_fixedPointFree_or_symmetryBreakingFixedPoint_representable (G := G) hRep with
    ⟨base, hbaseSym, hbaseFixedPointFree⟩ | hSymmetryBreakingFixedPoint
  · exact hTerminal base hbaseSym hbaseFixedPointFree
  · exact hSymmetryBreakingFixedPoint

end TailFSurgery
end BooleanFixedPointSymmetry

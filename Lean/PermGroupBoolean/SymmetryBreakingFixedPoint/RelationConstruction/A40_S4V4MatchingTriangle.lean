/-
# RelationConstruction.A40_S4V4MatchingTriangle — Sub-LP7 S4/V4 finite facts (八千代 build)

Builds Noi's Sub-LP7 §2 group-theory anchor as LOCAL Lean lemmas (Noi §5: "the finite
S4/V4 facts should be local Lean lemmas, not external axioms"). Models the `K3` hidden
support graph's three edges as the three perfect matchings of a 4-point set `Fin 4`,
and proves by `decide`:

  - each matching stabilizer in `S4` has order 8 (a `D4`);
  - any two distinct matching stabilizers intersect in the SAME 4-element subgroup `V4`
    (the Klein four normal subgroup);
  - the kernel of the `S4`-action on the three matchings is exactly that `V4`.

This is the corrected "two directions suffice" form (LP7 §2): two distinct matching
directions already cut to `V4`. 八千代 numerically pre-verified this (Sage: kernel = V4,
stabs = D4, S4/V4 ≅ S3); this file is the Lean certificate of those exact facts, fully
`decide`-checked on `Equiv.Perm (Fin 4)` (24 elements — tractable).

  [✓ Lean]  `Mab`/`Mac`/`Mbc`: the three perfect matchings of `Fin 4` (LP7 §1 dictionary).
  [✓ Lean]  `stab`: the decidable stabilizer Finset; `V4`: the common kernel Finset.
  [✓ Lean]  `stab_card_eq_eight`: |D_ab| = |D_ac| = |D_bc| = 8.
  [✓ Lean]  `stab_inter_eq_V4`: D_ab ∩ D_ac = D_ab ∩ D_bc = D_ac ∩ D_bc = V4 (the
            "two directions cut to V4" fact, LP7 §2).
  [✓ Lean]  `V4_card_eq_four`: |V4| = 4; `kernel_eq_V4`: ⋂ stabs = V4 (kernel = V4).
  [✓ Lean]  `V4_eq_doubleTranspositions`: V4 is exactly {1,(01)(23),(02)(13),(03)(12)}.
  [△ paper] identifying an actual `HiddenGraph ≅ K3` obstruction's local action with
            this `S4`-on-matchings action (LP7 §4 transport) and routing to Theorem C —
            that is Noi's lane / the existing A15 `MatchingTriangleBranch` bridge.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`, NO `True`.
Every fact is `decide`-checked (standard cone), the finite S4/V4 facts as LOCAL lemmas.
-/

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.S4V4

open Equiv

/-! ### LP7 §1 : the three perfect matchings of a 4-point set. -/

/-- Matching `M_ab = {{0,1},{2,3}}` (LP7 §1 dictionary, edge `ab` of `K3`). -/
abbrev Mab : Finset (Sym2 (Fin 4)) := {s(0,1), s(2,3)}
/-- Matching `M_ac = {{0,2},{1,3}}` (edge `ac`). -/
abbrev Mac : Finset (Sym2 (Fin 4)) := {s(0,2), s(1,3)}
/-- Matching `M_bc = {{0,3},{1,2}}` (edge `bc`). -/
abbrev Mbc : Finset (Sym2 (Fin 4)) := {s(0,3), s(1,2)}

/-- The action of a permutation on a matching: push each unordered pair through `σ`. -/
def actOn (σ : Equiv.Perm (Fin 4)) (M : Finset (Sym2 (Fin 4))) : Finset (Sym2 (Fin 4)) :=
  M.image (Sym2.map σ)

/-- The stabilizer of a matching, as a decidable `Finset` of `S4`. -/
def stab (M : Finset (Sym2 (Fin 4))) : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter (fun σ => actOn σ M = M)

/-- **V4** — the Klein four subgroup: the permutations fixing ALL three matchings
simultaneously. Defined as the common stabilizer; proved below to be exactly the
identity plus the three double transpositions, and to be the kernel of the action. -/
def V4 : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter (fun σ => actOn σ Mab = Mab ∧ actOn σ Mac = Mac ∧ actOn σ Mbc = Mbc)

/-! ### LP7 §2 : stabilizer orders and the V4 cut. -/

/-- **LP7 §2 — each matching stabilizer has order 8** (a `D4`). -/
theorem stab_Mab_card : (stab Mab).card = 8 := by decide
theorem stab_Mac_card : (stab Mac).card = 8 := by decide
theorem stab_Mbc_card : (stab Mbc).card = 8 := by decide

/-- **LP7 §2 — two distinct matching stabilizers cut to V4 (`ab,ac`).** This is the
"two directions suffice" fact: `D_ab ∩ D_ac = V4`. -/
theorem stab_inter_ab_ac : stab Mab ∩ stab Mac = V4 := by decide

/-- **LP7 §2 — `ab,bc` cut to V4.** -/
theorem stab_inter_ab_bc : stab Mab ∩ stab Mbc = V4 := by decide

/-- **LP7 §2 — `ac,bc` cut to V4.** -/
theorem stab_inter_ac_bc : stab Mac ∩ stab Mbc = V4 := by decide

/-- **V4 has order 4.** -/
theorem V4_card : V4.card = 4 := by decide

/-- **LP7 §2 — kernel of the S4-action on the three matchings = V4.** The kernel is the
set fixing all three matchings, which is exactly `V4` by definition; intersecting the
three stabilizers gives the same set, confirming `ker = V4` as a triple intersection. -/
theorem kernel_eq_V4 : stab Mab ∩ stab Mac ∩ stab Mbc = V4 := by decide

/-! ### LP7 §1 : V4 is the explicit double-transposition group. -/

/-- The three double transpositions of `Fin 4` (plus identity) named explicitly. -/
abbrev v4_id : Equiv.Perm (Fin 4) := 1
abbrev v4_ab : Equiv.Perm (Fin 4) := (Equiv.swap 0 1) * (Equiv.swap 2 3)
abbrev v4_ac : Equiv.Perm (Fin 4) := (Equiv.swap 0 2) * (Equiv.swap 1 3)
abbrev v4_ad : Equiv.Perm (Fin 4) := (Equiv.swap 0 3) * (Equiv.swap 1 2)

/-- **LP7 §1 — V4 is exactly `{1, (01)(23), (02)(13), (03)(12)}`.** The Klein four
subgroup is the identity together with the three double transpositions. -/
theorem V4_eq_doubleTranspositions :
    V4 = {v4_id, v4_ab, v4_ac, v4_ad} := by decide

/-- **Sanity — V4 is closed under multiplication** (it is the Klein four GROUP, every
product of its elements stays inside). Checked by `decide` over the explicit set. -/
theorem V4_mul_closed :
    ∀ σ ∈ V4, ∀ τ ∈ V4, σ * τ ∈ V4 := by decide

/-- **Sanity — V4 contains the identity and is closed under inverse.** -/
theorem V4_one_mem : (1 : Equiv.Perm (Fin 4)) ∈ V4 := by decide
theorem V4_inv_closed : ∀ σ ∈ V4, σ⁻¹ ∈ V4 := by decide

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.S4V4

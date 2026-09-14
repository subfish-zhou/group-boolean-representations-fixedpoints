/-
# Q2fpf/TailSpecDischarge.lean — Layer 3 W22a: `tailSpec_of_group` discharge

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W22a (per Noi audit `2026-07-02-noi-audit-yachiyo-q2fpf-W22-tailspec-recon.md`)

## What this file does

Replaces the `tailSpec_of_group` axiom (TailSpec.lean:125) with a **theorem**
constructed from Q2's existing `tail_F_surgery` machinery, closing Q2fpf's
last non-classification external seam.

## Strategy

Use Q2's `exists_tail_h_of_card_ge_3` (TailFSurgeryTail.lean:351) for
`|F_G| ≥ 3`, and hand-built `swapH` for `|F_G| = 2` (analogous to
TailFSurgeryCard2.lean:31).

### Key insight for `sym_forces_outsideStab` (W22a's hard field)

Observation: `(fun _ => false).rightAct σ = fun _ => false` for any σ (both
sides = the zero constant). Hence `zero_seq` is always σ-fixed.

Iterated `h`-orbit-covering closure: for `y ∈ F_G` with `y = h^[k] 0`,
inductive Sym-preservation forces `y` σ-fixed. Base = `0` (always
σ-fixed). Step = Sym + finalPiecewise-of-fixed. So σ ∈ outsideStab G
(pointwise fixes F_G).

**No residual analysis needed** — the pointwise-preservation argument
reduces to `zero_seq` being a σ-fixed base + h's cyclicity on F_G.

## Cone impact

Before W22a: `[propext, Classical.choice, Quot.sound, qcertRouting,
tailSpec_of_group, tensorDiagonal_to_recoverable]` = 3 external.
After W22a: the tail axiom is gone from the main theorem cone. Round 42a
later renamed/narrowed the remaining QCert boundary to
`qcertRecoverability_external`; Round 58a demoted that boundary to an
explicit theorem parameter.
-/

import PermGroupBoolean.Q2fpf.TailSpec
import PermGroupBoolean.Q2fpf.Bridge2Helpers
import PermGroupBoolean.Q2.TailFSurgeryTail
import PermGroupBoolean.Q2.TailFSurgeryCard2
import PermGroupBoolean.Q2.TailFSurgeryAssemble
import Mathlib.Tactic

open PermGroupBoolean
open PermGroupBoolean.BoolSeq

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.TailFSurgery

variable {n : ℕ}

/-! ## Section A — zero-seq is fixed by any right action

The all-`false` `BoolSeq n` is fixed by *any* permutation's right action.
Trivially from the definition `x.rightAct σ = fun i => x (σ i)`. -/

/-- **Key observation for W22a.** For all σ, `zero_seq.rightAct σ = zero_seq`. -/
theorem zero_seq_rightAct (σ : Equiv.Perm (Fin n)) :
    BoolSeq.rightAct ((fun _ => false) : BoolSeq n) σ = ((fun _ => false) : BoolSeq n) := by
  funext i; rfl

/-! ## Section B — Sym-inductive step for h-orbit-covering closure -/

/-- Induction step. If `y ∈ F_G` and `y.rightAct σ = y`, then
`(h y).rightAct σ = h y`. -/
theorem sym_h_step
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : BoolSeq n → BoolSeq n)
    (_h_maps : ∀ x, x ∈ fullyFixed G → h x ∈ fullyFixed G)
    (labels : List (ActiveFPFLabel G))
    (σ : Equiv.Perm (Fin n))
    (h_sym : ∀ y : BoolSeq n,
      finalPiecewise h labels (y.rightAct σ)
        = (finalPiecewise h labels y).rightAct σ)
    {y : BoolSeq n} (hy_F : y ∈ fullyFixed G) (hy_fix : y.rightAct σ = y) :
    (h y).rightAct σ = h y := by
  have hy_apply := h_sym y
  rw [hy_fix] at hy_apply
  rw [finalPiecewise_of_fixed h labels hy_F] at hy_apply
  exact hy_apply.symm

/-- Iterated version. For any `k`, `h^[k] 0 ∈ F_G ∧ (h^[k] 0).rightAct σ = h^[k] 0`. -/
theorem sym_h_iterate
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : BoolSeq n → BoolSeq n)
    (h_maps : ∀ x, x ∈ fullyFixed G → h x ∈ fullyFixed G)
    (h_zero_F : (fun _ => false : BoolSeq n) ∈ fullyFixed G)
    (labels : List (ActiveFPFLabel G))
    (σ : Equiv.Perm (Fin n))
    (h_sym : ∀ y : BoolSeq n,
      finalPiecewise h labels (y.rightAct σ)
        = (finalPiecewise h labels y).rightAct σ) :
    ∀ k : ℕ,
      h^[k] (fun _ => false : BoolSeq n) ∈ fullyFixed G ∧
      (h^[k] (fun _ => false : BoolSeq n)).rightAct σ
        = h^[k] (fun _ => false : BoolSeq n) := by
  intro k
  induction k with
  | zero =>
    refine ⟨h_zero_F, ?_⟩
    exact zero_seq_rightAct σ
  | succ k ih =>
    obtain ⟨hFk_mem, hFk_fix⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ', Function.comp_apply]
      exact h_maps _ hFk_mem
    · rw [Function.iterate_succ', Function.comp_apply]
      exact sym_h_step h h_maps labels σ h_sym hFk_mem hFk_fix

/-! ## Section C — pointwise preservation via orbit-covering -/

/-- **Main setwise/pointwise-preservation lemma** (Noi W22a §2 named lemma):
if `σ` is a Sym of `finalPiecewise h labels` and `h` covers `F_G` under
iteration from `zero_seq`, then σ fixes every point of `F_G`. -/
theorem sym_preserves_fullyFixed_pointwise_via_orbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : BoolSeq n → BoolSeq n)
    (h_maps : ∀ x, x ∈ fullyFixed G → h x ∈ fullyFixed G)
    (h_zero_F : (fun _ => false : BoolSeq n) ∈ fullyFixed G)
    (h_orbit : ∀ y ∈ fullyFixed G,
      ∃ k : ℕ, h^[k] (fun _ => false : BoolSeq n) = y)
    (labels : List (ActiveFPFLabel G))
    (σ : Equiv.Perm (Fin n))
    (h_sym : ∀ y : BoolSeq n,
      finalPiecewise h labels (y.rightAct σ)
        = (finalPiecewise h labels y).rightAct σ) :
    ∀ x, x ∈ fullyFixed G → x.rightAct σ = x := by
  intro x hx_F
  obtain ⟨k, hk_eq⟩ := h_orbit x hx_F
  obtain ⟨_hFk_mem, hFk_fix⟩ := sym_h_iterate h h_maps h_zero_F labels σ h_sym k
  rw [← hk_eq]
  exact hFk_fix

/-! ## Section D — assemble `TailSpec G` for `|F_G| ≥ 3` case -/

/-- **`TailSpec G` via Q2 tail machinery, `|F_G| ≥ 3` branch.**

Uses `exists_tail_h_of_card_ge_3` to build the tail; 5 TailSpec fields are
dispatched:

1. `tail` = Q2 h function.
2. `maps_fixed` = Q2 h_maps.
3. `fpf_on_fixed` = Q2 h_fpf.
4. `G_equivariant_on_fixed` = trivial (G fixes F_G pointwise).
5. `sym_forces_outsideStab` = via `sym_preserves_fullyFixed_pointwise_via_orbit`. -/
noncomputable def tailSpec_of_group_of_card_ge_3
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))]
    (hcard3 : 3 ≤ (fullyFixedFinset G).card) :
    TailSpec G :=
  let ex := exists_tail_h_of_card_ge_3 (G := G) (fullyFixedFinset G)
      (mem_fullyFixedFinset_iff G) (zero_in_fullyFixedFinset G) hcard3
  let h := Classical.choose ex
  let hprop := Classical.choose_spec ex
  let h_maps := hprop.1
  let h_fpf := hprop.2.1
  let h_orbit := hprop.2.2.2
  { tail := h
    , maps_fixed := h_maps
    , fpf_on_fixed := h_fpf
    , G_equivariant_on_fixed := by
        intro g x hx_F
        have hg_fix : x.rightAct (g : Equiv.Perm (Fin n)) = x := hx_F g g.property
        rw [hg_fix]
        have h_hx_F : h x ∈ fullyFixed G := h_maps x hx_F
        exact (h_hx_F g g.property).symm
    , sym_forces_outsideStab := by
        intro labels _hDisj σ h_sym
        have h_zero_F : ((fun _ => false) : BoolSeq n) ∈ fullyFixed G :=
          (mem_fullyFixedFinset_iff G _).mp (zero_in_fullyFixedFinset G)
        intro x hx_F
        exact sym_preserves_fullyFixed_pointwise_via_orbit
          (G := G) h h_maps h_zero_F h_orbit labels σ h_sym x hx_F }

/-! ## Section E — assemble `TailSpec G` for `|F_G| = 2` case (using swapH) -/

/-- swapH orbit-covers `{0ⁿ, 1ⁿ}`: `0 ↦ 1 ↦ 0`. -/
theorem swapH_orbit_covers_constants
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hF : fullyFixed G = ({(fun _ => false), (fun _ => true)} : Set (BoolSeq n))) :
    ∀ y ∈ fullyFixed G,
      ∃ k : ℕ, swapH^[k] (fun _ => false : BoolSeq n) = y := by
  intro y hy
  rw [hF] at hy
  rcases hy with h | h
  · exact ⟨0, by simp [h]⟩
  · refine ⟨1, ?_⟩
    rw [h, Function.iterate_one]
    exact swapH_zero

/-- **`TailSpec G` via Q2 swapH machinery, `|F_G| = 2` branch.** -/
noncomputable def tailSpec_of_group_of_card_2
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hF : fullyFixed G = ({(fun _ => false), (fun _ => true)} : Set (BoolSeq n))) :
    TailSpec G := by
  classical
  refine
    { tail := swapH
    , maps_fixed := swapH_maps_constants_to_constants hF
    , fpf_on_fixed := swapH_fpf_on_constants hF
    , G_equivariant_on_fixed := ?_
    , sym_forces_outsideStab := ?_ }
  · intro g x hx_F
    have hg_fix : x.rightAct (g : Equiv.Perm (Fin n)) = x := hx_F g g.property
    rw [hg_fix]
    have h_hx_F : swapH x ∈ fullyFixed G := swapH_maps_constants_to_constants hF x hx_F
    exact (h_hx_F g g.property).symm
  · intro labels _hDisj σ h_sym
    have h_zero_F : (fun _ => false : BoolSeq n) ∈ fullyFixed G := by
      rw [hF]; left; rfl
    intro x hx_F
    exact sym_preserves_fullyFixed_pointwise_via_orbit
      (G := G) swapH (swapH_maps_constants_to_constants hF) h_zero_F
      (swapH_orbit_covers_constants hF) labels σ h_sym x hx_F

/-! ## Section F — assemble unconditional `tailSpec_of_group` theorem -/

/-- **Discharge of `tailSpec_of_group`** (W22a).

Assembles the two card branches (`|F_G| = 2` via `swapH`, `|F_G| ≥ 3` via
`exists_tail_h_of_card_ge_3`) via `fullyFixedFinset_card_ge_2` split. -/
noncomputable def tailSpec_of_group_discharged
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n] :
    TailSpec G := by
  classical
  have _h2 : 2 ≤ (fullyFixedFinset G).card := fullyFixedFinset_card_ge_2 G
  by_cases h : (fullyFixedFinset G).card = 2
  · exact tailSpec_of_group_of_card_2 (fullyFixed_eq_constants_of_card_2 G h)
  · have h3 : 3 ≤ (fullyFixedFinset G).card := by omega
    exact tailSpec_of_group_of_card_ge_3 h3

/-- Proven replacement for the old `tailSpec_of_group` axiom, in the
nonzero-degree range used by `Q2FpfConjecture`.

The original axiom in `TailSpec.lean` had no `[NeZero n]` hypothesis. That
zero-degree statement is not needed downstream and is not compatible with the
FPF field of `TailSpec`. -/
noncomputable def tailSpec_of_group
    {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) :
    TailSpec G := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  exact tailSpec_of_group_discharged (G := G)

end PermGroupBoolean.Q2fpf

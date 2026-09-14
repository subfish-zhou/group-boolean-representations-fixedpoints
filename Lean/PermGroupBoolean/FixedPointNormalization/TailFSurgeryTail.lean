/-
Tail derangement existence (|F| ≥ 3 case)

For `|F| ≥ 3`, construct an explicit tail derangement `h : F → F` discharging the
four hypotheses of `tail_F_surgery_main`.

Construction (working in `Fin m`-coordinates via the bijection `Fin m ≃ F`):

 h_Fin(0) = 1,
 h_Fin(1) = 0,
 h_Fin(i) = i - 1 for 2 ≤ i ≤ m - 1.

Functional graph: a tail `(m-1) → (m-2) → ... → 2 → 1 ↔ 0`. Element `m-1` is
the unique vertex of indegree 0 in this graph.

Properties:
- fixedPointFree (every element is moved);
- orbit covering: forward h-orbit of `(m-1)` is all of `Fin m`;
- rigidity: any permutation of `Fin m` commuting with `h_Fin` is the identity
 (indegree analysis + induction along the tail).

We then transport to `h_F : F → F` via the `Finset.equivFin` bijection, placing
`0ⁿ` at the index `m-1` (the unique indeg-0 vertex). Finally we extend `h_F` to
all of `BoolSeq n` as the identity outside `F`, and discharge the four
hypotheses of `tail_F_surgery_main`.

This is the technically hardest phase: ~250 lines of finite combinatorics.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization
import PermGroupBoolean.FixedPointNormalization.TailFSurgery
import PermGroupBoolean.FixedPointNormalization.TailFSurgeryMain
import PermGroupBoolean.FixedPointNormalization.TailFSurgeryCard2

open PermGroupBoolean

namespace BooleanFixedPointSymmetry
namespace TailFSurgery

open BoolSeq

variable {n : Nat}

/-! ## §1 — `h_Fin` on `Fin m` (m ≥ 3) -/

/-- The tail map on `Fin m` for `m ≥ 3`:
 `h_Fin(0) = 1`, `h_Fin(1) = 0`, `h_Fin(i) = i-1` for `i ≥ 2`. -/
def h_Fin {m : ℕ} (hm : 3 ≤ m) : Fin m → Fin m := fun i =>
  if i.val = 0 then ⟨1, by omega⟩
  else if i.val = 1 then ⟨0, by omega⟩
  else ⟨i.val - 1, by omega⟩

@[simp] theorem h_Fin_zero {m : ℕ} (hm : 3 ≤ m) :
    h_Fin hm ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  unfold h_Fin; simp

@[simp] theorem h_Fin_one {m : ℕ} (hm : 3 ≤ m) :
    h_Fin hm ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  unfold h_Fin; simp

theorem h_Fin_ge_two {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (h_i : 2 ≤ i.val) :
    h_Fin hm i = ⟨i.val - 1, by omega⟩ := by
  unfold h_Fin
  have h_ne0 : i.val ≠ 0 := by omega
  have h_ne1 : i.val ≠ 1 := by omega
  simp [h_ne0, h_ne1]

/-- `h_Fin` is fixed-point-free. -/
theorem h_Fin_fixedPointFree {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : h_Fin hm i ≠ i := by
  unfold h_Fin
  split_ifs with h0 h1
  · -- h0 : i.val = 0, h_Fin i = ⟨1, _⟩. Need ⟨1,_⟩ ≠ i, i.e. 1 ≠ i.val = 0.
    intro h
    have h_val : (1 : ℕ) = i.val := by
      have := congrArg Fin.val h; simpa using this
    omega
  · -- ¬ h0 : i.val ≠ 0, h1 : i.val = 1, h_Fin i = ⟨0, _⟩. Need ⟨0,_⟩ ≠ i, i.e. 0 ≠ 1.
    intro h
    have h_val : (0 : ℕ) = i.val := by
      have := congrArg Fin.val h; simpa using this
    omega
  · -- ¬ h0 : i.val ≠ 0, ¬ h1 : i.val ≠ 1, h_Fin i = ⟨i.val - 1, _⟩.
    intro h
    have h_val : i.val - 1 = i.val := by
      have := congrArg Fin.val h; simpa using this
    omega

/-! ## §2 — Indegree analysis: `m-1` is unique indeg-0 vertex -/

/-- For `v` with `v.val < m - 1`, the vertex `v` has a preimage in `Fin m` under
 `h_Fin`. -/
theorem h_Fin_preimage_exists_of_lt {m : ℕ} (hm : 3 ≤ m) (v : Fin m)
    (h_v : v.val < m - 1) : ∃ x : Fin m, h_Fin hm x = v := by
  by_cases hv0 : v.val = 0
  · -- v = 0: preimage is ⟨1, _⟩.
    refine ⟨⟨1, by omega⟩, ?_⟩
    rw [h_Fin_one]
    apply Fin.ext; simp [hv0]
  · by_cases hv1 : v.val = 1
    · -- v = 1: preimage is ⟨0, _⟩.
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [h_Fin_zero]
      apply Fin.ext; simp [hv1]
    · -- v ≥ 2: preimage is ⟨v.val + 1, _⟩.
      have hv2 : 2 ≤ v.val := by omega
      have h_lt : v.val + 1 < m := by omega
      refine ⟨⟨v.val + 1, h_lt⟩, ?_⟩
      have : (2 : ℕ) ≤ (⟨v.val + 1, h_lt⟩ : Fin m).val := by simp; omega
      rw [h_Fin_ge_two hm _ this]
      apply Fin.ext; simp

/-- The vertex `m-1` has no preimage under `h_Fin`. -/
theorem h_Fin_no_preimage_top {m : ℕ} (hm : 3 ≤ m) :
    ∀ x : Fin m, h_Fin hm x ≠ ⟨m - 1, by omega⟩ := by
  intro x h_eq
  unfold h_Fin at h_eq
  split_ifs at h_eq with h0 h1
  · -- h_Fin x = ⟨1, _⟩. So 1 = m - 1, m = 2 < 3.
    have : (1 : ℕ) = m - 1 := congrArg Fin.val h_eq
    omega
  · -- h_Fin x = ⟨0, _⟩. So 0 = m - 1, m = 1 < 3.
    have : (0 : ℕ) = m - 1 := congrArg Fin.val h_eq
    omega
  · -- h_Fin x = ⟨x.val - 1, _⟩. So x.val - 1 = m - 1, x.val = m, contradiction.
    have h_val : x.val - 1 = m - 1 := congrArg Fin.val h_eq
    have : x.val = m := by omega
    exact absurd this (Nat.ne_of_lt x.isLt)

/-! ## §3 — Rigidity: any τ commuting with h_Fin equals identity

Key argument: indeg-0 uniqueness gives τ(m-1) = m-1. Then induction along
the tail gives τ(i) = i for all i. -/

theorem h_Fin_rigid {m : ℕ} (hm : 3 ≤ m) (τ : Fin m ≃ Fin m)
    (h_comm : ∀ i, τ (h_Fin hm i) = h_Fin hm (τ i)) :
    ∀ i, τ i = i := by
  -- Step 1: τ ⟨m-1, _⟩ = ⟨m-1, _⟩.
  have h_top : τ ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
    -- Suppose τ ⟨m-1, _⟩ = y. Show y = ⟨m-1, _⟩ by showing y has no preimage.
    set y := τ ⟨m - 1, by omega⟩ with hy_def
    -- Suppose y.val < m - 1. Then ∃ x, h_Fin x = y.
    by_contra h_y_ne
    have h_y_val : y.val ≠ m - 1 := by
      intro h_val_eq
      apply h_y_ne
      exact Fin.ext h_val_eq
    have h_y_lt : y.val < m - 1 := by
      have := y.isLt
      omega
    obtain ⟨x, hx⟩ := h_Fin_preimage_exists_of_lt hm y h_y_lt
    -- Then by commutation, h_Fin (τ⁻¹ x) = ?.
    -- Actually use commutation directly: τ (h_Fin (τ⁻¹ x)) = h_Fin (τ (τ⁻¹ x)) = h_Fin x = y
    -- So h_Fin (τ⁻¹ x) = τ⁻¹ y = τ⁻¹ τ ⟨m-1,_⟩ = ⟨m-1,_⟩.
    -- But h_Fin _ ≠ ⟨m-1,_⟩ by no-preimage.
    have h_preimage : h_Fin hm (τ.symm x) = ⟨m - 1, by omega⟩ := by
      have key : τ (h_Fin hm (τ.symm x)) = y := by
        rw [h_comm, Equiv.apply_symm_apply, hx]
      have key2 : τ (h_Fin hm (τ.symm x)) = τ ⟨m - 1, by omega⟩ := by
        rw [key, hy_def]
      exact τ.injective key2
    exact h_Fin_no_preimage_top hm (τ.symm x) h_preimage
  -- Step 2: For i with 2 ≤ i.val, τ ⟨i.val - 1, _⟩ = ⟨i.val - 1, _⟩ given τ ⟨i.val, _⟩ = ⟨i.val, _⟩.
  -- Strong induction from m-1 down.
  have h_descend : ∀ k : ℕ, (hk_lt : k < m) → (hk_ge : 2 ≤ k) →
      τ ⟨k, hk_lt⟩ = ⟨k, hk_lt⟩ →
      τ ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
    intro k hk_lt hk_ge h_k
    -- τ ⟨k-1, _⟩ = τ (h_Fin ⟨k, _⟩) = h_Fin (τ ⟨k, _⟩) = h_Fin ⟨k, _⟩ = ⟨k-1, _⟩.
    have h_step : h_Fin hm ⟨k, hk_lt⟩ = ⟨k - 1, by omega⟩ :=
      h_Fin_ge_two hm ⟨k, hk_lt⟩ hk_ge
    have : τ ⟨k - 1, by omega⟩ = τ (h_Fin hm ⟨k, hk_lt⟩) := by rw [h_step]
    rw [this, h_comm, h_k, h_step]
  -- Step 2: Reverse induction from m-1 down to 2: τ ⟨i, _⟩ = ⟨i, _⟩ for 2 ≤ i ≤ m-1.
  -- We use the identity (m-1) - j to index, with j = 0 giving the top.
  have h_all_ge_2 :
      ∀ j : ℕ, j ≤ m - 3 → τ ⟨m - 1 - j, by omega⟩ = ⟨m - 1 - j, by omega⟩ := by
    intro j hj_le
    induction j with
    | zero =>
      -- j = 0: ⟨m - 1, _⟩, by h_top.
      have : (⟨m - 1 - 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
        apply Fin.ext; simp
      rw [this]; exact h_top
    | succ j ih =>
      have hj_le' : j ≤ m - 3 := by omega
      have ih_apply := ih hj_le'
      -- We need τ ⟨m - 1 - (j + 1), _⟩ = ⟨m - 1 - (j + 1), _⟩.
      -- m - 1 - (j + 1) = m - 2 - j.
      -- Use h_descend with k := m - 1 - j (which is ≥ 2 since j ≤ m - 3 ⇒ m - 1 - j ≥ 2).
      have hk_ge : 2 ≤ m - 1 - j := by omega
      have hk_lt : m - 1 - j < m := by omega
      have h_d := h_descend (m - 1 - j) hk_lt hk_ge ih_apply
      -- h_d : τ ⟨(m - 1 - j) - 1, _⟩ = ⟨(m - 1 - j) - 1, _⟩
      -- = τ ⟨m - 2 - j, _⟩ = ⟨m - 2 - j, _⟩
      have idx_eq : m - 1 - j - 1 = m - 1 - (j + 1) := by omega
      have idx_eq' : (⟨m - 1 - j - 1, by omega⟩ : Fin m)
                    = ⟨m - 1 - (j + 1), by omega⟩ := by
        apply Fin.ext; simp; omega
      rw [idx_eq'] at h_d
      exact h_d
  -- Step 3: τ ⟨2, _⟩ = ⟨2, _⟩ via h_all_ge_2 with j = m - 3.
  have h_two : τ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    have h_d := h_all_ge_2 (m - 3) (le_refl _)
    have idx_eq : (⟨m - 1 - (m - 3), by omega⟩ : Fin m) = ⟨2, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [idx_eq] at h_d
    exact h_d
  have h_one : τ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    have h_step : h_Fin hm ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
      have h2 : (2 : ℕ) ≤ (⟨2, by omega⟩ : Fin m).val := by simp
      rw [h_Fin_ge_two hm _ h2]
      apply Fin.ext; simp
    have : τ ⟨1, by omega⟩ = τ (h_Fin hm ⟨2, by omega⟩) := by rw [h_step]
    rw [this, h_comm, h_two, h_step]
  -- Step 4: τ ⟨0, _⟩ = ⟨0, _⟩.
  -- τ ⟨0, _⟩ = τ (h_Fin ⟨1, _⟩) = h_Fin (τ ⟨1, _⟩) = h_Fin ⟨1, _⟩ = ⟨0, _⟩.
  have h_zero : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have h_step : h_Fin hm ⟨1, by omega⟩ = ⟨0, by omega⟩ := h_Fin_one hm
    have : τ ⟨0, by omega⟩ = τ (h_Fin hm ⟨1, by omega⟩) := by rw [h_step]
    rw [this, h_comm, h_one, h_step]
  -- Conclude: for each i : Fin m, by cases on i.val.
  intro i
  obtain ⟨v, hv⟩ := i
  -- Case v = 0
  by_cases h0 : v = 0
  · subst h0; exact h_zero
  by_cases h1 : v = 1
  · subst h1; exact h_one
  -- v ≥ 2
  have hv_ge : 2 ≤ v := by omega
  have hv_le : v ≤ m - 1 := by omega
  -- Set j := m - 1 - v, so 0 ≤ j ≤ m - 3 and v = m - 1 - j.
  set j := m - 1 - v with hj_def
  have hj_le_m3 : j ≤ m - 3 := by omega
  have h_d := h_all_ge_2 j hj_le_m3
  have idx_eq : (⟨m - 1 - j, by omega⟩ : Fin m) = ⟨v, hv⟩ := by
    apply Fin.ext; simp; omega
  rw [idx_eq] at h_d
  exact h_d

/-! ## §4 — Orbit covering: starting from m-1, h_Fin iterates cover Fin m -/

/-- `h_Fin^[k] ⟨m-1, _⟩` walks down the tail: at step `k`, position is `m - 1 - k`
 for `k ≤ m - 2`, then alternates between 1 and 0 for `k ≥ m - 2`. -/
theorem h_Fin_iter_tail {m : ℕ} (hm : 3 ≤ m) :
    ∀ k : ℕ, k ≤ m - 2 →
      (h_Fin hm)^[k] ⟨m - 1, by omega⟩ = ⟨m - 1 - k, by omega⟩ := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ m - 2 := by omega
    have h_ih : (h_Fin hm)^[k] ⟨m - 1, by omega⟩ = ⟨m - 1 - k, by omega⟩ := ih hk_le
    rw [Function.iterate_succ', Function.comp_apply, h_ih]
    -- Need h_Fin ⟨m-1-k, _⟩ = ⟨m-1-(k+1), _⟩ = ⟨m-2-k, _⟩.
    -- m - 1 - k ≥ 2 since k ≤ m - 3 ⇒ m - 1 - k ≥ 2. We have k + 1 ≤ m - 2 ⇒ k ≤ m - 3.
    have hkk : k + 1 ≤ m - 2 := hk
    have h_idx_ge : 2 ≤ m - 1 - k := by omega
    have h_idx_ge' : (2 : ℕ) ≤ (⟨m - 1 - k, by omega⟩ : Fin m).val := by simp; omega
    rw [h_Fin_ge_two hm _ h_idx_ge']
    apply Fin.ext; simp; omega

/-- The forward h-orbit of `⟨m-1, _⟩` covers every element of `Fin m`. -/
theorem h_Fin_orbit_covers {m : ℕ} (hm : 3 ≤ m) :
    ∀ v : Fin m, ∃ k : ℕ, (h_Fin hm)^[k] ⟨m - 1, by omega⟩ = v := by
  intro v
  obtain ⟨vv, hvv⟩ := v
  -- For v.val ≥ 1: at step k = m - 1 - v.val ≤ m - 2, we're at v.
  -- For v.val = 0: at step k = m - 1 - 1 = m - 2 we're at ⟨1, _⟩; one more step gives ⟨0, _⟩.
  by_cases h_v0 : vv = 0
  · -- Iterate m-1 times: first m-2 steps go m-1 → m-2 → ... → 1. Then one more: h_Fin(1) = 0.
    refine ⟨m - 1, ?_⟩
    have h_step : (h_Fin hm)^[m - 2] ⟨m - 1, by omega⟩ = ⟨1, by omega⟩ := by
      have := h_Fin_iter_tail hm (m - 2) le_rfl
      convert this using 2
      omega
    -- Compute (h_Fin hm)^[m - 1] directly: iterate_succ' decomposes [k+1] = h ∘ [k].
    -- We need m - 1 = (m - 2) + 1 which requires m ≥ 2 (true since m ≥ 3).
    have m1_eq : m - 1 = m - 2 + 1 := by omega
    -- Without rewriting m - 1, we instead prove directly.
    have h_total : (h_Fin hm)^[m - 2 + 1] ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
      rw [Function.iterate_succ', Function.comp_apply, h_step, h_Fin_one]
    -- Transport via m1_eq using a definitional equality of the iteration index.
    have idx_eq : (m - 1 : ℕ) = (m - 2 + 1 : ℕ) := m1_eq
    -- Use `(h_Fin hm)^[m - 1]` ≡ `(h_Fin hm)^[m - 2 + 1]` via `idx_eq`.
    -- Cleanest: substitute the natural number equality at the iteration count.
    have : (h_Fin hm)^[m - 1] = (h_Fin hm)^[m - 2 + 1] := by rw [idx_eq]
    rw [this, h_total]
    apply Fin.ext; simp [h_v0]
  · -- vv ≥ 1. Use k = m - 1 - vv, need k ≤ m - 2.
    refine ⟨m - 1 - vv, ?_⟩
    have h_kle : m - 1 - vv ≤ m - 2 := by omega
    have := h_Fin_iter_tail hm (m - 1 - vv) h_kle
    rw [this]; apply Fin.ext; simp; omega

/-! ## §5 — Build h on F via Fin-bijection (transport step)

The Fin m combinatorial work above (`h_Fin`, `h_Fin_fixedPointFree`, `h_Fin_rigid`,
`h_Fin_orbit_covers`) is the mathematical core of the tail derangement. Below we
transport these results back to `BoolSeq n` via a finite-set bijection that
places `0ⁿ` at index `m-1`.

We split the transport into two stages:
1. `buildTailH` — define the lifted function (Lean-level construction).
2. `exists_tail_h_of_card_ge_3` — package the four properties.

Both stages are completed below. The transport of the four properties
(`hh_maps`, `hh_fixedPointFree`, `hh_rigid`, `hh_orbit`) from the `Fin m` core to
`BoolSeq n` is carried out by an explicit Finset/Equiv pushforward, so the
whole development — including `exists_tail_h_of_card_ge_3` and its downstream
consumer `tail_F_surgery_card_ge_3` — is closed std-only (no `sorry`).
-/

/-- Internal: given the bijection `φ : Fin m ≃ F_finset` placing `0ⁿ` at index
 `m - 1`, build the corresponding tail derangement on `BoolSeq n` extending by
 identity. -/
noncomputable def buildTailH {m : ℕ} (hm : 3 ≤ m)
    (F_finset : Finset (BoolSeq n))
    (φ : Fin m ≃ F_finset) : BoolSeq n → BoolSeq n := by
  classical
  exact fun x =>
    if hx : x ∈ F_finset then
      (φ (h_Fin hm (φ.symm ⟨x, hx⟩))).val
    else x

theorem buildTailH_mem {m : ℕ} (hm : 3 ≤ m)
    (F_finset : Finset (BoolSeq n))
    (φ : Fin m ≃ F_finset) (x : BoolSeq n) (hx : x ∈ F_finset) :
    buildTailH hm F_finset φ x = (φ (h_Fin hm (φ.symm ⟨x, hx⟩))).val := by
  classical
  unfold buildTailH
  simp [hx]

/-- Right action by a fixed permutation is injective on `BoolSeq n`. -/
theorem rightAct_left_injective (τ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct τ) := by
  intro x y h
  funext j
  have := congrFun h (τ.symm j)
  simpa using this

/-- Given a finset enumeration `F` of `fullyFixed G` with `card ≥ 3` and
 `0ⁿ ∈ F`, there exists `h : BoolSeq n → BoolSeq n` discharging the four
 `tail_F_surgery_main` hypotheses.

 The construction transports the `Fin m` tail derangement `h_Fin` to
 `BoolSeq n` along a bijection `φ : Fin m ≃ F` placing `0ⁿ` at the unique
 indegree-0 vertex `m-1`. All four properties (maps, fixedPointFree, rigidity, orbit
 covering) are discharged std-only. -/
theorem exists_tail_h_of_card_ge_3 {G : Subgroup (Equiv.Perm (Fin n))}
    (F_finset : Finset (BoolSeq n))
    (hF_def : ∀ x, x ∈ F_finset ↔ x ∈ fullyFixed G)
    (h_zero_in : (fun _ => false : BoolSeq n) ∈ F_finset)
    (h_card : 3 ≤ F_finset.card) :
    ∃ h : BoolSeq n → BoolSeq n,
      (∀ x ∈ fullyFixed G, h x ∈ fullyFixed G) ∧
      (∀ x ∈ fullyFixed G, h x ≠ x) ∧
      (∀ τ : Equiv.Perm (Fin n),
          (∀ x ∈ fullyFixed G, x.rightAct τ ∈ fullyFixed G) →
          (∀ x ∈ fullyFixed G, h (x.rightAct τ) = (h x).rightAct τ) →
          (∀ x ∈ fullyFixed G, x.rightAct τ = x)) ∧
      (∀ y ∈ fullyFixed G,
          ∃ k : ℕ, h^[k] (fun _ => false : BoolSeq n) = y) := by
  classical
  -- §0. Setup: bijection `φ : Fin m ≃ F_finset` placing `0ⁿ` at index `m - 1`.
  set m := F_finset.card with hm_def
  have hm : 3 ≤ m := h_card
  set φ_orig : Fin m ≃ F_finset := F_finset.equivFin.symm with hφorig_def
  set j₀ : Fin m := φ_orig.symm ⟨(fun _ => false), h_zero_in⟩ with hj0_def
  set swap_perm : Equiv.Perm (Fin m) := Equiv.swap j₀ ⟨m - 1, by omega⟩ with hswap_def
  set φ : Fin m ≃ F_finset := swap_perm.trans φ_orig with hφ_def
  set hh : BoolSeq n → BoolSeq n := buildTailH hm F_finset φ with hh_def
  -- `φ` sends the top index `m-1` to `0ⁿ`.
  have hphi_top : φ ⟨m - 1, by omega⟩ = ⟨(fun _ => false), h_zero_in⟩ := by
    rw [hφ_def, Equiv.trans_apply, hswap_def, Equiv.swap_apply_right, hj0_def,
      Equiv.apply_symm_apply]
  -- The transport identity: `hh ((φ i).val) = (φ (h_Fin i)).val`.
  have h_phi : ∀ i : Fin m, hh ((φ i).val) = (φ (h_Fin hm i)).val := by
    intro i
    have hi : (φ i).val ∈ F_finset := (φ i).property
    have key : φ.symm (⟨(φ i).val, hi⟩ : F_finset) = i := by
      have : (⟨(φ i).val, hi⟩ : F_finset) = φ i := Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    rw [hh_def, buildTailH_mem hm F_finset φ ((φ i).val) hi, key]
  -- §1. `hh` maps `fullyFixed G` into itself.
  refine ⟨hh, ?_, ?_, ?_, ?_⟩
  · intro x hx_ff
    have hx : x ∈ F_finset := (hF_def x).mpr hx_ff
    rw [hh_def, buildTailH_mem hm F_finset φ x hx]
    exact (hF_def _).mp (φ (h_Fin hm (φ.symm ⟨x, hx⟩))).property
  -- §2. `hh` is fixed-point-free on `fullyFixed G`.
  · intro x hx_ff
    have hx : x ∈ F_finset := (hF_def x).mpr hx_ff
    rw [hh_def, buildTailH_mem hm F_finset φ x hx]
    intro h_eq
    have hval : φ (h_Fin hm (φ.symm ⟨x, hx⟩)) = ⟨x, hx⟩ := Subtype.ext h_eq
    have hfix : h_Fin hm (φ.symm ⟨x, hx⟩) = φ.symm ⟨x, hx⟩ := by
      have := congrArg φ.symm hval
      rwa [Equiv.symm_apply_apply] at this
    exact h_Fin_fixedPointFree hm _ hfix
  -- §3. Rigidity: any `τ` preserving and commuting on `F` fixes `F` pointwise.
  · intro τ hτ_pres hτ_comm
    -- The τ-pushforward as a self-map of `F_finset`.
    have hmem : ∀ a : F_finset, (a.val.rightAct τ) ∈ F_finset := by
      intro a
      have h1 : a.val ∈ fullyFixed G := (hF_def a.val).mp a.property
      exact (hF_def _).mpr (hτ_pres a.val h1)
    set g : F_finset → F_finset := fun a => ⟨a.val.rightAct τ, hmem a⟩ with hg_def
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hv : a.val.rightAct τ = b.val.rightAct τ := congrArg Subtype.val hab
      exact Subtype.ext (rightAct_left_injective τ hv)
    have hg_bij : Function.Bijective g := (Finite.injective_iff_bijective).mp hg_inj
    set Ψ : F_finset ≃ F_finset := Equiv.ofBijective g hg_bij with hΨ_def
    set τ_Fin : Fin m ≃ Fin m := φ.trans (Ψ.trans φ.symm) with hτFin_def
    -- `(φ (τ_Fin i)).val = (φ i).val.rightAct τ`.
    have hτFin_val : ∀ i, (φ (τ_Fin i)).val = (φ i).val.rightAct τ := by
      intro i
      have e1 : φ (φ.symm (Ψ (φ i))) = Ψ (φ i) := Equiv.apply_symm_apply φ (Ψ (φ i))
      have hφτ : φ (τ_Fin i) = Ψ (φ i) := by rw [hτFin_def]; exact e1
      rw [hφτ, hΨ_def]
      rfl
    -- `τ_Fin` commutes with `h_Fin`.
    have hcomm : ∀ i, τ_Fin (h_Fin hm i) = h_Fin hm (τ_Fin i) := by
      intro i
      apply φ.injective
      apply Subtype.ext
      rw [hτFin_val (h_Fin hm i), ← h_phi (τ_Fin i), hτFin_val i]
      have hxff : (φ i).val ∈ fullyFixed G := (hF_def _).mp (φ i).property
      rw [hτ_comm ((φ i).val) hxff, h_phi i]
    have hrigid : ∀ i, τ_Fin i = i := h_Fin_rigid hm τ_Fin hcomm
    -- Transport rigidity back to `fullyFixed G`.
    intro x hx_ff
    have hx : x ∈ F_finset := (hF_def x).mpr hx_ff
    have key : φ (φ.symm ⟨x, hx⟩) = ⟨x, hx⟩ := Equiv.apply_symm_apply φ ⟨x, hx⟩
    have h1 : (φ (τ_Fin (φ.symm ⟨x, hx⟩))).val = (φ (φ.symm ⟨x, hx⟩)).val := by
      rw [hrigid (φ.symm ⟨x, hx⟩)]
    rw [hτFin_val (φ.symm ⟨x, hx⟩), key] at h1
    exact h1
  -- §4. Orbit covering: every `y ∈ fullyFixed G` is hit by some `hh^[k] 0ⁿ`.
  · -- `hh^[k] 0ⁿ = (φ (h_Fin^[k] ⟨m-1,_⟩)).val`.
    have iter_eq : ∀ k : ℕ,
        hh^[k] (fun _ => false : BoolSeq n)
          = (φ ((h_Fin hm)^[k] ⟨m - 1, by omega⟩)).val := by
      intro k
      induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        rw [hphi_top]
      | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply, ih,
          h_phi ((h_Fin hm)^[k] ⟨m - 1, by omega⟩)]
        rw [Function.iterate_succ', Function.comp_apply]
    intro y hy_ff
    have hy : y ∈ F_finset := (hF_def y).mpr hy_ff
    obtain ⟨k, hk⟩ := h_Fin_orbit_covers hm (φ.symm ⟨y, hy⟩)
    refine ⟨k, ?_⟩
    have he := iter_eq k
    rw [hk, Equiv.apply_symm_apply] at he
    exact he

/-! ## §6 — Main theorem (|F| ≥ 3 case)

The unconditional the main implication theorem when `|F| ≥ 3`. -/

/-- **the main theorem (|F| ≥ 3 case).** If `G` is representable and
 `fullyFixed G` (as a finset) has cardinality ≥ 3, then `G` is fixedPointFree- or
 symmetryBreakingFixedPoint-representable. -/
theorem tail_F_surgery_card_ge_3
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))]
    (hRep : Representable G)
    (F_finset : Finset (BoolSeq n))
    (hF_def : ∀ x, x ∈ F_finset ↔ x ∈ fullyFixed G)
    (h_zero_in : (fun _ => false : BoolSeq n) ∈ F_finset)
    (h_card : 3 ≤ F_finset.card) :
    FixedPointFreeRepresentable G ∨ SymmetryBreakingFixedPointRepresentable G := by
  obtain ⟨h, h_maps, h_fixedPointFree, h_rigid, h_orbit⟩ :=
    exists_tail_h_of_card_ge_3 F_finset hF_def h_zero_in h_card
  exact tail_F_surgery_main hRep h_maps h_fixedPointFree h_rigid h_orbit

end TailFSurgery
end BooleanFixedPointSymmetry

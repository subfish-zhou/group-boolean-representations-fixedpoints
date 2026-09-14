import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.IncidenceThreeRelationFPF
import PermGroupBoolean.Q2fpf.NormalOvergroupMarkerDescent

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa [BoolSeq.rightAct] using h

private theorem rightAct_ne_of_ne_of_fixed
    {x y : BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hxy : x ≠ y) (hy : y.rightAct σ = y) :
    x.rightAct σ ≠ y := by
  intro h
  apply hxy
  apply rightAct_injective σ
  simpa [hy] using h

private theorem complement_rightAct_eq_self_of_rightAct_eq_self
    {x : BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hx : x.rightAct σ = x) :
    x.complement.rightAct σ = x.complement := by
  calc
    x.complement.rightAct σ = (x.rightAct σ).complement := by
      symm
      exact complement_rightAct x σ
    _ = x.complement := by rw [hx]

private theorem exists_true_of_ne_zero {x : BoolSeq n} (hx : x ≠ BoolSeq.zero) :
    ∃ i : Fin n, x i = true := by
  classical
  by_contra hNo
  apply hx
  funext i
  cases hxi : x i <;> simp [BoolSeq.zero]
  exact False.elim (hNo ⟨i, hxi⟩)

private theorem exists_false_of_ne_one {x : BoolSeq n} (hx : x ≠ BoolSeq.one) :
    ∃ i : Fin n, x i = false := by
  classical
  by_contra hNo
  apply hx
  funext i
  cases hxi : x i <;> simp [BoolSeq.one]
  exact False.elim (hNo ⟨i, hxi⟩)

private theorem exists_true_of_rank_pos {x : BoolSeq n}
    (hx : 0 < rank x) :
    ∃ i : Fin n, x i = true := by
  have hx0 : x ≠ BoolSeq.zero := by
    intro hZero
    simp [hZero, rank] at hx
  exact exists_true_of_ne_zero hx0

private theorem exists_false_of_rank_lt {x : BoolSeq n}
    (hx : rank x < n) :
    ∃ i : Fin n, x i = false := by
  have hx1 : x ≠ BoolSeq.one := by
    intro hOne
    simp [hOne, rank] at hx
  exact exists_false_of_ne_one hx1

private theorem ne_zero_of_rank_pos {x : BoolSeq n}
    (hx : 0 < rank x) :
    x ≠ BoolSeq.zero := by
  intro hZero
  simp [hZero, rank] at hx

private theorem ne_one_of_rank_lt {x : BoolSeq n}
    (hx : rank x < n) :
    x ≠ BoolSeq.one := by
  intro hOne
  simp [hOne, rank] at hx

private theorem rank_le_dimension (x : BoolSeq n) : rank x ≤ n := by
  have hsubset : x.lambda ⊆ (Finset.univ : Finset (Fin n)) := by
    intro i hi
    simp
  simpa [rank] using Finset.card_le_card hsubset

/-- Honest endpoint-pinned four-colour incidence compiler data.

The middle rank `m` is encoded by four pairwise-disjoint classes `R0`–`R3`.
Endpoints are pinned to proper markers `z,w`; the marker inputs themselves are
handled by earlier exception branches and are sent to their complements.

The symmetry-recovery surface is intentionally honest:

* unconditionally, the compiled map has symmetry group exactly the four-root
  stabilizer together with the point stabilizers of `z` and `w`;
* equality with the bare four-root stabilizer needs an explicit hypothesis
  saying that the four roots already force both markers to be fixed. -/
structure PinnedMarkerFourColourData (n : ℕ) where
  m : ℕ
  R0 : Set (BoolSeq n)
  R1 : Set (BoolSeq n)
  R2 : Set (BoolSeq n)
  R3 : Set (BoolSeq n)
  z : BoolSeq n
  w : BoolSeq n
  n_eq_two_mul : n = 2 * m
  m_ge_two : 2 ≤ m
  middleRank0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m
  middleRank1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m
  middleRank2 : ∀ x : BoolSeq n, x ∈ R2 → rank x = m
  middleRank3 : ∀ x : BoolSeq n, x ∈ R3 → rank x = m
  R0R1_disjoint : Disjoint R0 R1
  R0R2_disjoint : Disjoint R0 R2
  R0R3_disjoint : Disjoint R0 R3
  R1R2_disjoint : Disjoint R1 R2
  R1R3_disjoint : Disjoint R1 R3
  R2R3_disjoint : Disjoint R2 R3
  R0_avoids_markers : ∀ x : BoolSeq n, x ∈ R0 → x ≠ z ∧ x ≠ w
  R1_avoids_markers : ∀ x : BoolSeq n, x ∈ R1 → x ≠ z ∧ x ≠ w
  R2_avoids_markers : ∀ x : BoolSeq n, x ∈ R2 → x ≠ z ∧ x ≠ w
  R3_avoids_markers : ∀ x : BoolSeq n, x ∈ R3 → x ≠ z ∧ x ≠ w
  z_ne_zero : z ≠ BoolSeq.zero
  z_ne_one : z ≠ BoolSeq.one
  w_ne_zero : w ≠ BoolSeq.zero
  w_ne_one : w ≠ BoolSeq.one
  z_ne_w : z ≠ w

namespace PinnedMarkerFourColourData

variable (d : PinnedMarkerFourColourData n)

theorem m_pos (d : PinnedMarkerFourColourData n) : 0 < d.m := by
  have hm : 2 ≤ d.m := d.m_ge_two
  omega

theorem n_pos (d : PinnedMarkerFourColourData n) : 0 < n := by
  have hm : 2 ≤ d.m := d.m_ge_two
  have hn : n = 2 * d.m := d.n_eq_two_mul
  omega

theorem m_lt_n (d : PinnedMarkerFourColourData n) : d.m < n := by
  have hm : 2 ≤ d.m := d.m_ge_two
  have hn : n = 2 * d.m := d.n_eq_two_mul
  omega

theorem m_pred_pos (d : PinnedMarkerFourColourData n) : 0 < d.m - 1 := by
  have hm : 2 ≤ d.m := d.m_ge_two
  omega

theorem m_succ_lt_n (d : PinnedMarkerFourColourData n) : d.m + 1 < n := by
  have hm : 2 ≤ d.m := d.m_ge_two
  have hn : n = 2 * d.m := d.n_eq_two_mul
  omega

theorem w_ne_z : d.w ≠ d.z := d.z_ne_w.symm

theorem z_complement_ne_zero : d.z.complement ≠ BoolSeq.zero := by
  intro hz
  exact d.z_ne_one ((complement_eq_zero_iff d.z).1 hz)

theorem z_complement_ne_one : d.z.complement ≠ BoolSeq.one := by
  intro hz
  exact d.z_ne_zero ((complement_eq_one_iff d.z).1 hz)

theorem w_complement_ne_zero : d.w.complement ≠ BoolSeq.zero := by
  intro hw
  exact d.w_ne_one ((complement_eq_zero_iff d.w).1 hw)

theorem w_complement_ne_one : d.w.complement ≠ BoolSeq.one := by
  intro hw
  exact d.w_ne_zero ((complement_eq_one_iff d.w).1 hw)

theorem R1_not_mem_R0 {x : BoolSeq n} (hx : x ∈ d.R1) : x ∉ d.R0 := by
  exact (Set.disjoint_left.mp d.R0R1_disjoint · hx)

theorem R2_not_mem_R0 {x : BoolSeq n} (hx : x ∈ d.R2) : x ∉ d.R0 := by
  exact (Set.disjoint_left.mp d.R0R2_disjoint · hx)

theorem R2_not_mem_R1 {x : BoolSeq n} (hx : x ∈ d.R2) : x ∉ d.R1 := by
  exact (Set.disjoint_left.mp d.R1R2_disjoint · hx)

theorem R3_not_mem_R0 {x : BoolSeq n} (hx : x ∈ d.R3) : x ∉ d.R0 := by
  exact (Set.disjoint_left.mp d.R0R3_disjoint · hx)

theorem R3_not_mem_R1 {x : BoolSeq n} (hx : x ∈ d.R3) : x ∉ d.R1 := by
  exact (Set.disjoint_left.mp d.R1R3_disjoint · hx)

theorem R3_not_mem_R2 {x : BoolSeq n} (hx : x ∈ d.R3) : x ∉ d.R2 := by
  exact (Set.disjoint_left.mp d.R2R3_disjoint · hx)

def fourRootStabilizer : Subgroup (Equiv.Perm (Fin n)) :=
  (((relationStabilizer d.R0 ⊓ relationStabilizer d.R1) ⊓
      relationStabilizer d.R2) ⊓ relationStabilizer d.R3)

def pinnedFourRootStabilizer : Subgroup (Equiv.Perm (Fin n)) :=
  (d.fourRootStabilizer ⊓ markerPointStabilizer d.z) ⊓
    markerPointStabilizer d.w

theorem fourRootStabilizer_le_relationStabilizer_R0 :
    d.fourRootStabilizer ≤ relationStabilizer d.R0 := by
  intro σ hσ
  exact hσ.1.1.1

theorem fourRootStabilizer_le_relationStabilizer_R1 :
    d.fourRootStabilizer ≤ relationStabilizer d.R1 := by
  intro σ hσ
  exact hσ.1.1.2

theorem fourRootStabilizer_le_relationStabilizer_R2 :
    d.fourRootStabilizer ≤ relationStabilizer d.R2 := by
  intro σ hσ
  exact hσ.1.2

theorem fourRootStabilizer_le_relationStabilizer_R3 :
    d.fourRootStabilizer ≤ relationStabilizer d.R3 := by
  intro σ hσ
  exact hσ.2

noncomputable def compiledMap : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx0 : x = BoolSeq.zero then d.z
    else if hx1 : x = BoolSeq.one then d.w
    else if hxz : x = d.z then x.complement
    else if hxw : x = d.w then x.complement
    else if hLow : rank x = d.m - 1 then
      extensionPointSet d.R0 x
    else if hMid : rank x = d.m then
      if hR0 : x ∈ d.R0 then BoolSeq.zero
      else if hR1 : x ∈ d.R1 then BoolSeq.one
      else if hR2 : x ∈ d.R2 then d.z
      else if hR3 : x ∈ d.R3 then d.w
      else x.complement
    else if hHigh : rank x = d.m + 1 then
      (deletionPointSet d.R3 x).complement
    else
      x.complement

@[simp] theorem compiledMap_zero :
    d.compiledMap (BoolSeq.zero : BoolSeq n) = d.z := by
  simp [compiledMap]

@[simp] theorem compiledMap_one :
    d.compiledMap (BoolSeq.one : BoolSeq n) = d.w := by
  have hnPos : 0 < n := n_pos d
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  simp [compiledMap, one_ne_zero (n := n)]

@[simp] theorem compiledMap_z :
    d.compiledMap d.z = d.z.complement := by
  simp [compiledMap, d.z_ne_zero, d.z_ne_one]

@[simp] theorem compiledMap_w :
    d.compiledMap d.w = d.w.complement := by
  simp [compiledMap, d.w_ne_zero, d.w_ne_one, d.w_ne_z]

theorem compiledMap_of_rank_pred
    {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (hxz : x ≠ d.z) (hxw : x ≠ d.w)
    (hLow : rank x = d.m - 1) :
    d.compiledMap x = extensionPointSet d.R0 x := by
  have hLow' : x.lambda.card = d.m - 1 := by
    simpa [rank] using hLow
  simp [compiledMap, hx0, hx1, hxz, hxw, hLow']

theorem compiledMap_of_mem_R0
    {x : BoolSeq n} (hx : x ∈ d.R0) :
    d.compiledMap x = BoolSeq.zero := by
  have hxRank : rank x = d.m := d.middleRank0 x hx
  have hx0 : x ≠ BoolSeq.zero :=
    ne_zero_of_rank_pos (by rw [hxRank]; exact m_pos d)
  have hx1 : x ≠ BoolSeq.one :=
    ne_one_of_rank_lt (by rw [hxRank]; exact m_lt_n d)
  have hxz : x ≠ d.z := (d.R0_avoids_markers x hx).1
  have hxw : x ≠ d.w := (d.R0_avoids_markers x hx).2
  have hLow : rank x ≠ d.m - 1 := by
    rw [hxRank]
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  have hLow' : x.lambda.card ≠ d.m - 1 := by
    simpa [rank] using hLow
  have hxRank' : x.lambda.card = d.m := by
    simpa [rank] using hxRank
  have hmismatch : d.m ≠ d.m - 1 := by
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  simp [compiledMap, hx0, hx1, hxz, hxw, hLow', hxRank', hx, hmismatch]

theorem compiledMap_of_mem_R1
    {x : BoolSeq n} (hx : x ∈ d.R1) :
    d.compiledMap x = BoolSeq.one := by
  have hxRank : rank x = d.m := d.middleRank1 x hx
  have hx0 : x ≠ BoolSeq.zero :=
    ne_zero_of_rank_pos (by rw [hxRank]; exact m_pos d)
  have hx1 : x ≠ BoolSeq.one :=
    ne_one_of_rank_lt (by rw [hxRank]; exact m_lt_n d)
  have hxz : x ≠ d.z := (d.R1_avoids_markers x hx).1
  have hxw : x ≠ d.w := (d.R1_avoids_markers x hx).2
  have hxR0 : x ∉ d.R0 := d.R1_not_mem_R0 hx
  have hLow : rank x ≠ d.m - 1 := by
    rw [hxRank]
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  have hLow' : x.lambda.card ≠ d.m - 1 := by
    simpa [rank] using hLow
  have hxRank' : x.lambda.card = d.m := by
    simpa [rank] using hxRank
  have hmismatch : d.m ≠ d.m - 1 := by
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  simp [compiledMap, hx0, hx1, hxz, hxw, hLow', hxRank', hxR0, hx, hmismatch]

theorem compiledMap_of_mem_R2
    {x : BoolSeq n} (hx : x ∈ d.R2) :
    d.compiledMap x = d.z := by
  have hxRank : rank x = d.m := d.middleRank2 x hx
  have hx0 : x ≠ BoolSeq.zero :=
    ne_zero_of_rank_pos (by rw [hxRank]; exact m_pos d)
  have hx1 : x ≠ BoolSeq.one :=
    ne_one_of_rank_lt (by rw [hxRank]; exact m_lt_n d)
  have hxz : x ≠ d.z := (d.R2_avoids_markers x hx).1
  have hxw : x ≠ d.w := (d.R2_avoids_markers x hx).2
  have hxR0 : x ∉ d.R0 := d.R2_not_mem_R0 hx
  have hxR1 : x ∉ d.R1 := d.R2_not_mem_R1 hx
  have hLow : rank x ≠ d.m - 1 := by
    rw [hxRank]
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  have hLow' : x.lambda.card ≠ d.m - 1 := by
    simpa [rank] using hLow
  have hxRank' : x.lambda.card = d.m := by
    simpa [rank] using hxRank
  have hmismatch : d.m ≠ d.m - 1 := by
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  simp [compiledMap, hx0, hx1, hxz, hxw, hLow', hxRank', hxR0, hxR1, hx, hmismatch]

theorem compiledMap_of_mem_R3
    {x : BoolSeq n} (hx : x ∈ d.R3) :
    d.compiledMap x = d.w := by
  have hxRank : rank x = d.m := d.middleRank3 x hx
  have hx0 : x ≠ BoolSeq.zero :=
    ne_zero_of_rank_pos (by rw [hxRank]; exact m_pos d)
  have hx1 : x ≠ BoolSeq.one :=
    ne_one_of_rank_lt (by rw [hxRank]; exact m_lt_n d)
  have hxz : x ≠ d.z := (d.R3_avoids_markers x hx).1
  have hxw : x ≠ d.w := (d.R3_avoids_markers x hx).2
  have hxR0 : x ∉ d.R0 := d.R3_not_mem_R0 hx
  have hxR1 : x ∉ d.R1 := d.R3_not_mem_R1 hx
  have hxR2 : x ∉ d.R2 := d.R3_not_mem_R2 hx
  have hLow : rank x ≠ d.m - 1 := by
    rw [hxRank]
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  have hLow' : x.lambda.card ≠ d.m - 1 := by
    simpa [rank] using hLow
  have hxRank' : x.lambda.card = d.m := by
    simpa [rank] using hxRank
  have hmismatch : d.m ≠ d.m - 1 := by
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  simp [compiledMap, hx0, hx1, hxz, hxw, hLow', hxRank', hxR0, hxR1, hxR2, hx, hmismatch]

theorem compiledMap_of_middle_other
    {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (hxz : x ≠ d.z) (hxw : x ≠ d.w)
    (hMid : rank x = d.m)
    (hxR0 : x ∉ d.R0) (hxR1 : x ∉ d.R1)
    (hxR2 : x ∉ d.R2) (hxR3 : x ∉ d.R3) :
    d.compiledMap x = x.complement := by
  have hLow : rank x ≠ d.m - 1 := by
    rw [hMid]
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  have hLow' : x.lambda.card ≠ d.m - 1 := by
    simpa [rank] using hLow
  have hMid' : x.lambda.card = d.m := by
    simpa [rank] using hMid
  have hmismatch : d.m ≠ d.m - 1 := by
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  simp [compiledMap, hx0, hx1, hxz, hxw, hLow', hMid', hxR0, hxR1, hxR2, hxR3, hmismatch]

theorem compiledMap_of_rank_succ
    {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (hxz : x ≠ d.z) (hxw : x ≠ d.w)
    (hLow : rank x ≠ d.m - 1) (hMid : rank x ≠ d.m)
    (hHigh : rank x = d.m + 1) :
    d.compiledMap x = (deletionPointSet d.R3 x).complement := by
  have hLow' : x.lambda.card ≠ d.m - 1 := by
    simpa [rank] using hLow
  have hMid' : x.lambda.card ≠ d.m := by
    simpa [rank] using hMid
  have hHigh' : x.lambda.card = d.m + 1 := by
    simpa [rank] using hHigh
  have hLowMismatch : d.m + 1 ≠ d.m - 1 := by
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  have hMidMismatch : d.m + 1 ≠ d.m := by omega
  simp [compiledMap, hx0, hx1, hxz, hxw, hLow', hMid', hHigh', hLowMismatch, hMidMismatch]

theorem compiledMap_of_other_rank
    {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (hxz : x ≠ d.z) (hxw : x ≠ d.w)
    (hLow : rank x ≠ d.m - 1) (hMid : rank x ≠ d.m)
    (hHigh : rank x ≠ d.m + 1) :
    d.compiledMap x = x.complement := by
  have hLow' : x.lambda.card ≠ d.m - 1 := by
    simpa [rank] using hLow
  have hMid' : x.lambda.card ≠ d.m := by
    simpa [rank] using hMid
  have hHigh' : x.lambda.card ≠ d.m + 1 := by
    simpa [rank] using hHigh
  simp [compiledMap, hx0, hx1, hxz, hxw, hLow', hMid', hHigh']

theorem compiledMap_fixedPointFree :
    FixedPointFree d.compiledMap := by
  classical
  have hnPos : 0 < n := n_pos d
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  intro x
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simpa [d.compiledMap_zero] using d.z_ne_zero
  · by_cases hx1 : x = BoolSeq.one
    · subst hx1
      simpa [d.compiledMap_one] using d.w_ne_one
    · by_cases hxz : x = d.z
      · subst hxz
        simpa [d.compiledMap_z] using complement_ne_self (n := n) d.z
      · by_cases hxw : x = d.w
        · subst hxw
          simpa [d.compiledMap_w] using complement_ne_self (n := n) d.w
        · by_cases hLow : rank x = d.m - 1
          · have hxPos : 0 < rank x := by
              rw [hLow]
              exact m_pred_pos d
            obtain ⟨i, hi⟩ := exists_true_of_rank_pos (x := x) hxPos
            have hEval : d.compiledMap x i = false := by
              rw [d.compiledMap_of_rank_pred hx0 hx1 hxz hxw hLow]
              exact extensionPointSet_apply_true d.R0 x hi
            intro hFix
            have hiFix := congrFun hFix i
            rw [hi, hEval] at hiFix
            cases hiFix
          · by_cases hMid : rank x = d.m
            · by_cases hxR0 : x ∈ d.R0
              · rw [d.compiledMap_of_mem_R0 hxR0]
                have hxPos : 0 < rank x := by rw [hMid]; exact m_pos d
                have hxNeZero : x ≠ BoolSeq.zero := ne_zero_of_rank_pos hxPos
                exact hxNeZero.symm
              · by_cases hxR1 : x ∈ d.R1
                · rw [d.compiledMap_of_mem_R1 hxR1]
                  have hlt : rank x < n := by rw [hMid]; exact m_lt_n d
                  have hxNeOne : x ≠ BoolSeq.one := ne_one_of_rank_lt hlt
                  exact hxNeOne.symm
                · by_cases hxR2 : x ∈ d.R2
                  · rw [d.compiledMap_of_mem_R2 hxR2]
                    exact (d.R2_avoids_markers x hxR2).1.symm
                  · by_cases hxR3 : x ∈ d.R3
                    · rw [d.compiledMap_of_mem_R3 hxR3]
                      exact (d.R3_avoids_markers x hxR3).2.symm
                    · rw [d.compiledMap_of_middle_other hx0 hx1 hxz hxw hMid hxR0 hxR1 hxR2 hxR3]
                      exact complement_ne_self (n := n) x
            · by_cases hHigh : rank x = d.m + 1
              · have hlt : rank x < n := by
                  rw [hHigh]
                  exact m_succ_lt_n d
                obtain ⟨i, hi⟩ := exists_false_of_rank_lt (x := x) hlt
                have hEval : d.compiledMap x i = true := by
                  rw [d.compiledMap_of_rank_succ hx0 hx1 hxz hxw hLow hMid hHigh]
                  simp [BoolSeq.complement, deletionPointSet, hi]
                intro hFix
                have hiFix := congrFun hFix i
                rw [hi, hEval] at hiFix
                cases hiFix
              · rw [d.compiledMap_of_other_rank hx0 hx1 hxz hxw hLow hMid hHigh]
                exact complement_ne_self (n := n) x

theorem compiledMap_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hzFix : d.z ∈ fullyFixed G)
    (hwFix : d.w ∈ fullyFixed G)
    (hG0 : G ≤ relationStabilizer d.R0)
    (hG1 : G ≤ relationStabilizer d.R1)
    (hG2 : G ≤ relationStabilizer d.R2)
    (hG3 : G ≤ relationStabilizer d.R3) :
    IsGMap G d.compiledMap := by
  classical
  intro σ hσ x
  have hzσ : d.z.rightAct σ = d.z := hzFix σ hσ
  have hwσ : d.w.rightAct σ = d.w := hwFix σ hσ
  have hR0 : x ∈ d.R0 ↔ x.rightAct σ ∈ d.R0 := (hG0 hσ x)
  have hR1 : x ∈ d.R1 ↔ x.rightAct σ ∈ d.R1 := (hG1 hσ x)
  have hR2 : x ∈ d.R2 ↔ x.rightAct σ ∈ d.R2 := (hG2 hσ x)
  have hR3 : x ∈ d.R3 ↔ x.rightAct σ ∈ d.R3 := (hG3 hσ x)
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simpa [d.compiledMap_zero, hzσ]
  · by_cases hx1 : x = BoolSeq.one
    · subst hx1
      simpa [d.compiledMap_one, hwσ]
    · by_cases hxz : x = d.z
      · subst hxz
        calc
          d.compiledMap (d.z.rightAct σ) = d.z.complement := by rw [hzσ, d.compiledMap_z]
          _ = d.z.complement.rightAct σ := by
                symm
                exact complement_rightAct_eq_self_of_rightAct_eq_self hzσ
          _ = (d.compiledMap d.z).rightAct σ := by rw [d.compiledMap_z]
      · by_cases hxw : x = d.w
        · subst hxw
          calc
            d.compiledMap (d.w.rightAct σ) = d.w.complement := by rw [hwσ, d.compiledMap_w]
            _ = d.w.complement.rightAct σ := by
                  symm
                  exact complement_rightAct_eq_self_of_rightAct_eq_self hwσ
            _ = (d.compiledMap d.w).rightAct σ := by rw [d.compiledMap_w]
        · have hxσ0 : x.rightAct σ ≠ BoolSeq.zero :=
            rightAct_ne_of_ne_of_fixed hx0 (zero_rightAct σ)
          have hxσ1 : x.rightAct σ ≠ BoolSeq.one :=
            rightAct_ne_of_ne_of_fixed hx1 (one_rightAct σ)
          have hxσz : x.rightAct σ ≠ d.z :=
            rightAct_ne_of_ne_of_fixed hxz hzσ
          have hxσw : x.rightAct σ ≠ d.w :=
            rightAct_ne_of_ne_of_fixed hxw hwσ
          by_cases hLow : rank x = d.m - 1
          · have hLowσ : rank (x.rightAct σ) = d.m - 1 := by
              rw [rank_rightAct, hLow]
            calc
              d.compiledMap (x.rightAct σ)
                  = extensionPointSet d.R0 (x.rightAct σ) :=
                    d.compiledMap_of_rank_pred hxσ0 hxσ1 hxσz hxσw hLowσ
              _ = (extensionPointSet d.R0 x).rightAct σ :=
                    extensionPointSet_rightAct_of_mem_relationStabilizer (hG0 hσ) x
              _ = (d.compiledMap x).rightAct σ := by
                    rw [d.compiledMap_of_rank_pred hx0 hx1 hxz hxw hLow]
          · by_cases hMid : rank x = d.m
            · have hMidσ : rank (x.rightAct σ) = d.m := by
                rw [rank_rightAct, hMid]
              have hLowσ : rank (x.rightAct σ) ≠ d.m - 1 := by
                rw [rank_rightAct]
                exact hLow
              by_cases hxR0 : x ∈ d.R0
              · have hxσR0 : x.rightAct σ ∈ d.R0 := hR0.1 hxR0
                calc
                  d.compiledMap (x.rightAct σ)
                      = BoolSeq.zero := d.compiledMap_of_mem_R0 hxσR0
                  _ = BoolSeq.zero.rightAct σ := by simp
                  _ = (d.compiledMap x).rightAct σ := by
                        rw [d.compiledMap_of_mem_R0 hxR0]
              · by_cases hxR1 : x ∈ d.R1
                · have hxσR1 : x.rightAct σ ∈ d.R1 := hR1.1 hxR1
                  calc
                    d.compiledMap (x.rightAct σ)
                        = BoolSeq.one := d.compiledMap_of_mem_R1 hxσR1
                    _ = BoolSeq.one.rightAct σ := by simp
                    _ = (d.compiledMap x).rightAct σ := by
                          rw [d.compiledMap_of_mem_R1 hxR1]
                · by_cases hxR2 : x ∈ d.R2
                  · have hxσR2 : x.rightAct σ ∈ d.R2 := hR2.1 hxR2
                    calc
                      d.compiledMap (x.rightAct σ)
                          = d.z := d.compiledMap_of_mem_R2 hxσR2
                      _ = d.z.rightAct σ := by simpa [hzσ]
                      _ = (d.compiledMap x).rightAct σ := by
                            rw [d.compiledMap_of_mem_R2 hxR2]
                  · by_cases hxR3 : x ∈ d.R3
                    · have hxσR3 : x.rightAct σ ∈ d.R3 := hR3.1 hxR3
                      calc
                        d.compiledMap (x.rightAct σ)
                            = d.w := d.compiledMap_of_mem_R3 hxσR3
                        _ = d.w.rightAct σ := by simpa [hwσ]
                        _ = (d.compiledMap x).rightAct σ := by
                              rw [d.compiledMap_of_mem_R3 hxR3]
                    · have hxσR0 : x.rightAct σ ∉ d.R0 := by
                          intro h
                          exact hxR0 (hR0.2 h)
                      have hxσR1 : x.rightAct σ ∉ d.R1 := by
                          intro h
                          exact hxR1 (hR1.2 h)
                      have hxσR2 : x.rightAct σ ∉ d.R2 := by
                          intro h
                          exact hxR2 (hR2.2 h)
                      have hxσR3 : x.rightAct σ ∉ d.R3 := by
                          intro h
                          exact hxR3 (hR3.2 h)
                      calc
                        d.compiledMap (x.rightAct σ)
                            = (x.rightAct σ).complement :=
                              d.compiledMap_of_middle_other
                                hxσ0 hxσ1 hxσz hxσw hMidσ
                                hxσR0 hxσR1 hxσR2 hxσR3
                        _ = x.complement.rightAct σ := complement_rightAct x σ
                        _ = (d.compiledMap x).rightAct σ := by
                              rw [d.compiledMap_of_middle_other
                                hx0 hx1 hxz hxw hMid hxR0 hxR1 hxR2 hxR3]
            · by_cases hHigh : rank x = d.m + 1
              · have hHighσ : rank (x.rightAct σ) = d.m + 1 := by
                  rw [rank_rightAct, hHigh]
                have hLowσ : rank (x.rightAct σ) ≠ d.m - 1 := by
                  rw [rank_rightAct]
                  exact hLow
                have hMidσ : rank (x.rightAct σ) ≠ d.m := by
                  rw [rank_rightAct]
                  exact hMid
                calc
                  d.compiledMap (x.rightAct σ)
                      = (deletionPointSet d.R3 (x.rightAct σ)).complement :=
                        d.compiledMap_of_rank_succ
                          hxσ0 hxσ1 hxσz hxσw hLowσ hMidσ hHighσ
                  _ = ((deletionPointSet d.R3 x).rightAct σ).complement := by
                        rw [deletionPointSet_rightAct_of_mem_relationStabilizer (hG3 hσ) x]
                  _ = ((deletionPointSet d.R3 x).complement).rightAct σ := by
                        symm
                        exact complement_rightAct (deletionPointSet d.R3 x) σ
                  _ = (d.compiledMap x).rightAct σ := by
                        rw [d.compiledMap_of_rank_succ hx0 hx1 hxz hxw hLow hMid hHigh]
              · calc
                  d.compiledMap (x.rightAct σ) = (x.rightAct σ).complement := by
                    apply d.compiledMap_of_other_rank
                    · exact hxσ0
                    · exact hxσ1
                    · exact hxσz
                    · exact hxσw
                    · rw [rank_rightAct]
                      exact hLow
                    · rw [rank_rightAct]
                      exact hMid
                    · rw [rank_rightAct]
                      exact hHigh
                  _ = x.complement.rightAct σ := complement_rightAct x σ
                  _ = (d.compiledMap x).rightAct σ := by
                        rw [d.compiledMap_of_other_rank hx0 hx1 hxz hxw hLow hMid hHigh]

theorem symm_le_markerPointStabilizer_z
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ markerPointStabilizer d.z := by
  rw [mem_markerPointStabilizer]
  calc
    d.z.rightAct σ = (d.compiledMap (BoolSeq.zero : BoolSeq n)).rightAct σ := by
      rw [d.compiledMap_zero]
    _ = d.compiledMap ((BoolSeq.zero : BoolSeq n).rightAct σ) := (hσ _).symm
    _ = d.z := by simp [d.compiledMap_zero]

theorem symm_le_markerPointStabilizer_w
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ markerPointStabilizer d.w := by
  rw [mem_markerPointStabilizer]
  calc
    d.w.rightAct σ = (d.compiledMap (BoolSeq.one : BoolSeq n)).rightAct σ := by
      rw [d.compiledMap_one]
    _ = d.compiledMap ((BoolSeq.one : BoolSeq n).rightAct σ) := (hσ _).symm
    _ = d.w := by simp [d.compiledMap_one]

theorem mem_R0_of_rank_middle_compiled_eq_zero
    {x : BoolSeq n}
    (hxRank : rank x = d.m)
    (hMap : d.compiledMap x = BoolSeq.zero) :
    x ∈ d.R0 := by
  have hnPos : 0 < n := n_pos d
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  have hx0 : x ≠ BoolSeq.zero :=
    ne_zero_of_rank_pos (by rw [hxRank]; exact m_pos d)
  have hx1 : x ≠ BoolSeq.one :=
    ne_one_of_rank_lt (by rw [hxRank]; exact m_lt_n d)
  have hxz : x ≠ d.z := by
    intro h
    rw [h, d.compiledMap_z] at hMap
    exact d.z_complement_ne_zero hMap
  have hxw : x ≠ d.w := by
    intro h
    rw [h, d.compiledMap_w] at hMap
    exact d.w_complement_ne_zero hMap
  have hLow : rank x ≠ d.m - 1 := by
    rw [hxRank]
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  by_cases hxR0 : x ∈ d.R0
  · exact hxR0
  · by_cases hxR1 : x ∈ d.R1
    · rw [d.compiledMap_of_mem_R1 hxR1] at hMap
      exact False.elim ((one_ne_zero (n := n)) hMap)
    · by_cases hxR2 : x ∈ d.R2
      · rw [d.compiledMap_of_mem_R2 hxR2] at hMap
        exact False.elim (d.z_ne_zero hMap)
      · by_cases hxR3 : x ∈ d.R3
        · rw [d.compiledMap_of_mem_R3 hxR3] at hMap
          exact False.elim (d.w_ne_zero hMap)
        · rw [d.compiledMap_of_middle_other hx0 hx1 hxz hxw hxRank hxR0 hxR1 hxR2 hxR3] at hMap
          have hxComp : x = BoolSeq.one := (complement_eq_zero_iff x).1 hMap
          exact False.elim (hx1 hxComp)

theorem mem_R1_of_rank_middle_compiled_eq_one
    {x : BoolSeq n}
    (hxRank : rank x = d.m)
    (hMap : d.compiledMap x = BoolSeq.one) :
    x ∈ d.R1 := by
  have hnPos : 0 < n := n_pos d
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  have hx0 : x ≠ BoolSeq.zero :=
    ne_zero_of_rank_pos (by rw [hxRank]; exact m_pos d)
  have hx1 : x ≠ BoolSeq.one :=
    ne_one_of_rank_lt (by rw [hxRank]; exact m_lt_n d)
  have hxz : x ≠ d.z := by
    intro h
    rw [h, d.compiledMap_z] at hMap
    exact d.z_complement_ne_one hMap
  have hxw : x ≠ d.w := by
    intro h
    rw [h, d.compiledMap_w] at hMap
    exact d.w_complement_ne_one hMap
  have hLow : rank x ≠ d.m - 1 := by
    rw [hxRank]
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  by_cases hxR0 : x ∈ d.R0
  · rw [d.compiledMap_of_mem_R0 hxR0] at hMap
    exact False.elim ((one_ne_zero (n := n)) hMap.symm)
  · by_cases hxR1 : x ∈ d.R1
    · exact hxR1
    · by_cases hxR2 : x ∈ d.R2
      · rw [d.compiledMap_of_mem_R2 hxR2] at hMap
        exact False.elim (d.z_ne_one hMap)
      · by_cases hxR3 : x ∈ d.R3
        · rw [d.compiledMap_of_mem_R3 hxR3] at hMap
          exact False.elim (d.w_ne_one hMap)
        · rw [d.compiledMap_of_middle_other hx0 hx1 hxz hxw hxRank hxR0 hxR1 hxR2 hxR3] at hMap
          have hxComp : x = BoolSeq.zero := (complement_eq_one_iff x).1 hMap
          exact False.elim (hx0 hxComp)

theorem mem_R2_or_eq_z_complement_or_eq_w_of_rank_middle_compiled_eq_z
    {x : BoolSeq n}
    (hxRank : rank x = d.m)
    (hMap : d.compiledMap x = d.z) :
    x ∈ d.R2 ∨ x = d.z.complement ∨ x = d.w := by
  have hnPos : 0 < n := n_pos d
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  have hx0 : x ≠ BoolSeq.zero :=
    ne_zero_of_rank_pos (by rw [hxRank]; exact m_pos d)
  have hx1 : x ≠ BoolSeq.one :=
    ne_one_of_rank_lt (by rw [hxRank]; exact m_lt_n d)
  by_cases hxz : x = d.z
  · rw [hxz, d.compiledMap_z] at hMap
    exact False.elim (complement_ne_self (n := n) d.z hMap)
  by_cases hxw : x = d.w
  · exact Or.inr (Or.inr hxw)
  have hLow : rank x ≠ d.m - 1 := by
    rw [hxRank]
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  by_cases hxR0 : x ∈ d.R0
  · rw [d.compiledMap_of_mem_R0 hxR0] at hMap
    exact False.elim (d.z_ne_zero hMap.symm)
  · by_cases hxR1 : x ∈ d.R1
    · rw [d.compiledMap_of_mem_R1 hxR1] at hMap
      exact False.elim (d.z_ne_one hMap.symm)
    · by_cases hxR2 : x ∈ d.R2
      · exact Or.inl hxR2
      · by_cases hxR3 : x ∈ d.R3
        · rw [d.compiledMap_of_mem_R3 hxR3] at hMap
          exact False.elim (d.z_ne_w hMap.symm)
        · rw [d.compiledMap_of_middle_other hx0 hx1 hxz hxw hxRank hxR0 hxR1 hxR2 hxR3] at hMap
          exact Or.inr (Or.inl (by simpa using congrArg BoolSeq.complement hMap))

theorem mem_R3_or_eq_w_complement_or_eq_z_of_rank_middle_compiled_eq_w
    {x : BoolSeq n}
    (hxRank : rank x = d.m)
    (hMap : d.compiledMap x = d.w) :
    x ∈ d.R3 ∨ x = d.w.complement ∨ x = d.z := by
  have hnPos : 0 < n := n_pos d
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  have hx0 : x ≠ BoolSeq.zero :=
    ne_zero_of_rank_pos (by rw [hxRank]; exact m_pos d)
  have hx1 : x ≠ BoolSeq.one :=
    ne_one_of_rank_lt (by rw [hxRank]; exact m_lt_n d)
  by_cases hxz : x = d.z
  · exact Or.inr (Or.inr hxz)
  by_cases hxw : x = d.w
  · rw [hxw, d.compiledMap_w] at hMap
    exact False.elim (complement_ne_self (n := n) d.w hMap)
  have hLow : rank x ≠ d.m - 1 := by
    rw [hxRank]
    have hm : 2 ≤ d.m := d.m_ge_two
    omega
  by_cases hxR0 : x ∈ d.R0
  · rw [d.compiledMap_of_mem_R0 hxR0] at hMap
    exact False.elim (d.w_ne_zero hMap.symm)
  · by_cases hxR1 : x ∈ d.R1
    · rw [d.compiledMap_of_mem_R1 hxR1] at hMap
      exact False.elim (d.w_ne_one hMap.symm)
    · by_cases hxR2 : x ∈ d.R2
      · rw [d.compiledMap_of_mem_R2 hxR2] at hMap
        exact False.elim (d.z_ne_w hMap)
      · by_cases hxR3 : x ∈ d.R3
        · exact Or.inl hxR3
        · rw [d.compiledMap_of_middle_other hx0 hx1 hxz hxw hxRank hxR0 hxR1 hxR2 hxR3] at hMap
          exact Or.inr (Or.inl (by simpa using congrArg BoolSeq.complement hMap))

theorem mem_R0_rightAct_of_mem_Sym_compiledMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap)
    {x : BoolSeq n} (hx : x ∈ d.R0) :
    x.rightAct σ ∈ d.R0 := by
  have hxRank : rank x = d.m := d.middleRank0 x hx
  have hxσRank : rank (x.rightAct σ) = d.m := by
    rw [rank_rightAct, hxRank]
  have hMap : d.compiledMap (x.rightAct σ) = BoolSeq.zero := by
    calc
      d.compiledMap (x.rightAct σ)
          = (d.compiledMap x).rightAct σ := hσ x
      _ = BoolSeq.zero.rightAct σ := by rw [d.compiledMap_of_mem_R0 hx]
      _ = BoolSeq.zero := by simp
  exact d.mem_R0_of_rank_middle_compiled_eq_zero hxσRank hMap

theorem mem_R1_rightAct_of_mem_Sym_compiledMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap)
    {x : BoolSeq n} (hx : x ∈ d.R1) :
    x.rightAct σ ∈ d.R1 := by
  have hxRank : rank x = d.m := d.middleRank1 x hx
  have hxσRank : rank (x.rightAct σ) = d.m := by
    rw [rank_rightAct, hxRank]
  have hMap : d.compiledMap (x.rightAct σ) = BoolSeq.one := by
    calc
      d.compiledMap (x.rightAct σ)
          = (d.compiledMap x).rightAct σ := hσ x
      _ = BoolSeq.one.rightAct σ := by rw [d.compiledMap_of_mem_R1 hx]
      _ = BoolSeq.one := by simp
  exact d.mem_R1_of_rank_middle_compiled_eq_one hxσRank hMap

theorem mem_R2_rightAct_of_mem_Sym_compiledMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap)
    {x : BoolSeq n} (hx : x ∈ d.R2) :
    x.rightAct σ ∈ d.R2 := by
  have hzσ : d.z.rightAct σ = d.z :=
    (mem_markerPointStabilizer).1 (d.symm_le_markerPointStabilizer_z hσ)
  have hwσ : d.w.rightAct σ = d.w :=
    (mem_markerPointStabilizer).1 (d.symm_le_markerPointStabilizer_w hσ)
  have hxRank : rank x = d.m := d.middleRank2 x hx
  have hxσRank : rank (x.rightAct σ) = d.m := by
    rw [rank_rightAct, hxRank]
  have hMap : d.compiledMap (x.rightAct σ) = d.z := by
    calc
      d.compiledMap (x.rightAct σ)
          = (d.compiledMap x).rightAct σ := hσ x
      _ = d.z.rightAct σ := by rw [d.compiledMap_of_mem_R2 hx]
      _ = d.z := hzσ
  rcases d.mem_R2_or_eq_z_complement_or_eq_w_of_rank_middle_compiled_eq_z hxσRank hMap with
    hxσR2 | hxσz | hxσw
  · exact hxσR2
  · have hzCompσ : d.z.complement.rightAct σ = d.z.complement :=
      complement_rightAct_eq_self_of_rightAct_eq_self hzσ
    have hxEq : x = d.z.complement := by
      apply rightAct_injective σ
      simpa [hzCompσ] using hxσz
    exact hxσz ▸ (hxEq ▸ hx)
  · have hxEq : x = d.w := by
      apply rightAct_injective σ
      simpa [hwσ] using hxσw
    exact False.elim ((d.R2_avoids_markers x hx).2 hxEq)

theorem mem_R3_rightAct_of_mem_Sym_compiledMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap)
    {x : BoolSeq n} (hx : x ∈ d.R3) :
    x.rightAct σ ∈ d.R3 := by
  have hzσ : d.z.rightAct σ = d.z :=
    (mem_markerPointStabilizer).1 (d.symm_le_markerPointStabilizer_z hσ)
  have hwσ : d.w.rightAct σ = d.w :=
    (mem_markerPointStabilizer).1 (d.symm_le_markerPointStabilizer_w hσ)
  have hxRank : rank x = d.m := d.middleRank3 x hx
  have hxσRank : rank (x.rightAct σ) = d.m := by
    rw [rank_rightAct, hxRank]
  have hMap : d.compiledMap (x.rightAct σ) = d.w := by
    calc
      d.compiledMap (x.rightAct σ)
          = (d.compiledMap x).rightAct σ := hσ x
      _ = d.w.rightAct σ := by rw [d.compiledMap_of_mem_R3 hx]
      _ = d.w := hwσ
  rcases d.mem_R3_or_eq_w_complement_or_eq_z_of_rank_middle_compiled_eq_w hxσRank hMap with
    hxσR3 | hxσw | hxσz
  · exact hxσR3
  · have hwCompσ : d.w.complement.rightAct σ = d.w.complement :=
      complement_rightAct_eq_self_of_rightAct_eq_self hwσ
    have hxEq : x = d.w.complement := by
      apply rightAct_injective σ
      simpa [hwCompσ] using hxσw
    exact hxσw ▸ (hxEq ▸ hx)
  · have hxEq : x = d.z := by
      apply rightAct_injective σ
      simpa [hzσ] using hxσz
    exact False.elim ((d.R3_avoids_markers x hx).1 hxEq)

theorem mem_relationStabilizer_R0_of_mem_Sym_compiledMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ relationStabilizer d.R0 := by
  intro x
  constructor
  · exact d.mem_R0_rightAct_of_mem_Sym_compiledMap hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ d.R0 :=
      d.mem_R0_rightAct_of_mem_Sym_compiledMap hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_relationStabilizer_R1_of_mem_Sym_compiledMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ relationStabilizer d.R1 := by
  intro x
  constructor
  · exact d.mem_R1_rightAct_of_mem_Sym_compiledMap hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ d.R1 :=
      d.mem_R1_rightAct_of_mem_Sym_compiledMap hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_relationStabilizer_R2_of_mem_Sym_compiledMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ relationStabilizer d.R2 := by
  intro x
  constructor
  · exact d.mem_R2_rightAct_of_mem_Sym_compiledMap hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ d.R2 :=
      d.mem_R2_rightAct_of_mem_Sym_compiledMap hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_relationStabilizer_R3_of_mem_Sym_compiledMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ relationStabilizer d.R3 := by
  intro x
  constructor
  · exact d.mem_R3_rightAct_of_mem_Sym_compiledMap hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ d.R3 :=
      d.mem_R3_rightAct_of_mem_Sym_compiledMap hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem Sym_compiledMap_le_fourRootStabilizer :
    Sym d.compiledMap ≤ d.fourRootStabilizer := by
  intro σ hσ
  exact ⟨
    ⟨⟨d.mem_relationStabilizer_R0_of_mem_Sym_compiledMap hσ,
        d.mem_relationStabilizer_R1_of_mem_Sym_compiledMap hσ⟩,
      d.mem_relationStabilizer_R2_of_mem_Sym_compiledMap hσ⟩,
    d.mem_relationStabilizer_R3_of_mem_Sym_compiledMap hσ⟩

theorem Sym_compiledMap_le_pinnedFourRootStabilizer :
    Sym d.compiledMap ≤ d.pinnedFourRootStabilizer := by
  intro σ hσ
  exact ⟨⟨d.Sym_compiledMap_le_fourRootStabilizer hσ,
      d.symm_le_markerPointStabilizer_z hσ⟩,
    d.symm_le_markerPointStabilizer_w hσ⟩

theorem pinnedFourRootStabilizer_le_Sym_compiledMap :
    d.pinnedFourRootStabilizer ≤ Sym d.compiledMap := by
  have hMap :
      IsGMap d.pinnedFourRootStabilizer d.compiledMap := by
    apply d.compiledMap_isGMap
    · intro σ hσ
      exact (mem_markerPointStabilizer).1 hσ.1.2
    · intro σ hσ
      exact (mem_markerPointStabilizer).1 hσ.2
    · intro σ hσ
      exact d.fourRootStabilizer_le_relationStabilizer_R0 hσ.1.1
    · intro σ hσ
      exact d.fourRootStabilizer_le_relationStabilizer_R1 hσ.1.1
    · intro σ hσ
      exact d.fourRootStabilizer_le_relationStabilizer_R2 hσ.1.1
    · intro σ hσ
      exact d.fourRootStabilizer_le_relationStabilizer_R3 hσ.1.1
  exact IsGMap.le_Sym hMap

theorem Sym_compiledMap_eq_pinnedFourRootStabilizer :
    Sym d.compiledMap = d.pinnedFourRootStabilizer := by
  exact le_antisymm d.Sym_compiledMap_le_pinnedFourRootStabilizer
    d.pinnedFourRootStabilizer_le_Sym_compiledMap

theorem fourRootStabilizer_eq_pinnedFourRootStabilizer
    (hFixMarkers :
      d.fourRootStabilizer ≤ markerPointStabilizer d.z ⊓ markerPointStabilizer d.w) :
    d.fourRootStabilizer = d.pinnedFourRootStabilizer := by
  apply le_antisymm
  · intro σ hσ
    exact ⟨⟨hσ, (hFixMarkers hσ).1⟩, (hFixMarkers hσ).2⟩
  · intro σ hσ
    exact hσ.1.1

theorem fourRootStabilizer_le_Sym_compiledMap
    (hFixMarkers :
      d.fourRootStabilizer ≤ markerPointStabilizer d.z ⊓ markerPointStabilizer d.w) :
    d.fourRootStabilizer ≤ Sym d.compiledMap := by
  rw [d.fourRootStabilizer_eq_pinnedFourRootStabilizer hFixMarkers]
  exact d.pinnedFourRootStabilizer_le_Sym_compiledMap

theorem Sym_compiledMap_eq_fourRootStabilizer
    (hFixMarkers :
      d.fourRootStabilizer ≤ markerPointStabilizer d.z ⊓ markerPointStabilizer d.w) :
    Sym d.compiledMap = d.fourRootStabilizer := by
  rw [d.Sym_compiledMap_eq_pinnedFourRootStabilizer,
    ← d.fourRootStabilizer_eq_pinnedFourRootStabilizer hFixMarkers]

theorem toFPFRepresentable_of_pinnedFourRootStabilizer_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hExact : d.pinnedFourRootStabilizer = G) :
    FPFRepresentable G := by
  exact ⟨d.compiledMap, by rw [d.Sym_compiledMap_eq_pinnedFourRootStabilizer, hExact],
    d.compiledMap_fixedPointFree⟩

theorem toFPFRepresentable
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hExact : d.fourRootStabilizer = G)
    (hzFix : d.z ∈ fullyFixed G)
    (hwFix : d.w ∈ fullyFixed G) :
    FPFRepresentable G := by
  have hFixMarkers :
      d.fourRootStabilizer ≤ markerPointStabilizer d.z ⊓ markerPointStabilizer d.w := by
    intro σ hσ
    have hσG : σ ∈ G := by
      rw [← hExact]
      exact hσ
    refine ⟨?_, ?_⟩
    · exact (mem_markerPointStabilizer).2 (hzFix σ hσG)
    · exact (mem_markerPointStabilizer).2 (hwFix σ hσG)
  exact ⟨d.compiledMap, by rw [d.Sym_compiledMap_eq_fourRootStabilizer hFixMarkers, hExact],
    d.compiledMap_fixedPointFree⟩

end PinnedMarkerFourColourData

end PermGroupBoolean.Q2fpf

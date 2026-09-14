import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.IncidenceTwoRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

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
    simp [hZero] at hx
  exact exists_true_of_ne_zero hx0

private theorem exists_false_of_rank_lt {x : BoolSeq n}
    (hx : rank x < n) :
    ∃ i : Fin n, x i = false := by
  have hx1 : x ≠ BoolSeq.one := by
    intro hOne
    simp [hOne] at hx
  exact exists_false_of_ne_one hx1

private theorem rank_le_dimension (x : BoolSeq n) : rank x ≤ n := by
  have hsubset : x.lambda ⊆ (Finset.univ : Finset (Fin n)) := by
    intro i hi
    simp
  simpa [rank] using Finset.card_le_card hsubset

/-- Middle-incidence compiler for three relations `R0, R1, R2` supported on
rank `m` rows: use extension incidence at rank `m - 1`, a literal zero/one
membership marker at rank `m`, complemented deletion incidence at rank `m + 1`,
and ordinary complement elsewhere. -/
noncomputable def incidenceThreeRelationMap
    (m : ℕ) (R0 R1 R2 : Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hLow : rank x = m - 1 then
      extensionPointSet R0 x
    else if hMid : rank x = m then
      if x ∈ R1 then BoolSeq.zero else BoolSeq.one
    else if hHigh : rank x = m + 1 then
      (deletionPointSet R2 x).complement
    else
      x.complement

theorem incidenceThreeRelationMap_of_rank_pred
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : rank x = m - 1) :
    incidenceThreeRelationMap m R0 R1 R2 x = extensionPointSet R0 x := by
  classical
  unfold incidenceThreeRelationMap
  split_ifs <;> first | rfl | simp_all [rank]

theorem incidenceThreeRelationMap_of_rank_middle_mem
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hxMid : rank x = m) (hxMem : x ∈ R1) :
    incidenceThreeRelationMap m R0 R1 R2 x = BoolSeq.zero := by
  classical
  unfold incidenceThreeRelationMap
  simp [hxMem]
  split_ifs <;> first | rfl | simp_all [rank]

theorem incidenceThreeRelationMap_of_rank_middle_not_mem
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hxMid : rank x = m) (hxMem : x ∉ R1) :
    incidenceThreeRelationMap m R0 R1 R2 x = BoolSeq.one := by
  classical
  unfold incidenceThreeRelationMap
  simp [hxMem]
  split_ifs <;> first | rfl | simp_all [rank]

theorem incidenceThreeRelationMap_of_rank_succ
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hxMid : rank x ≠ m) (hxHigh : rank x = m + 1) :
    incidenceThreeRelationMap m R0 R1 R2 x = (deletionPointSet R2 x).complement := by
  classical
  unfold incidenceThreeRelationMap
  split_ifs <;> first | rfl | simp_all [rank]

theorem incidenceThreeRelationMap_of_other_rank
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hxMid : rank x ≠ m) (hxHigh : rank x ≠ m + 1) :
    incidenceThreeRelationMap m R0 R1 R2 x = x.complement := by
  classical
  unfold incidenceThreeRelationMap
  split_ifs <;> first | rfl | simp_all [rank]

theorem incidenceThreeRelationMap_fixedPointFree
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    (hn : n = 2 * m) (hm : 2 ≤ m) :
    FixedPointFree (incidenceThreeRelationMap (n := n) m R0 R1 R2) := by
  classical
  have hnPos : 0 < n := by
    rw [hn]
    omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  intro x
  by_cases hLow : rank x = m - 1
  · have hmPredPos : 0 < m - 1 := by
      omega
    have hxPos : 0 < rank x := by
      rw [hLow]
      exact hmPredPos
    obtain ⟨i, hi⟩ := exists_true_of_rank_pos (x := x) hxPos
    have hEval : incidenceThreeRelationMap m R0 R1 R2 x i = false := by
      rw [incidenceThreeRelationMap_of_rank_pred hLow]
      exact extensionPointSet_apply_true R0 x hi
    intro hFix
    have hiFix := congrFun hFix i
    rw [hi] at hiFix
    rw [hEval] at hiFix
    cases hiFix
  · by_cases hMid : rank x = m
    · have hmPos : 0 < m := by
        omega
      have hxPos : 0 < rank x := by
        rw [hMid]
        exact hmPos
      have hlt : rank x < n := by
        rw [hMid, hn]
        omega
      have hxNeZero : x ≠ BoolSeq.zero := by
        intro hZero
        simp [hZero] at hxPos
      have hxNeOne : x ≠ BoolSeq.one := by
        intro hOne
        simp [hOne] at hlt
      by_cases hxMem : x ∈ R1
      · intro hFix
        rw [incidenceThreeRelationMap_of_rank_middle_mem hLow hMid hxMem] at hFix
        exact hxNeZero hFix.symm
      · intro hFix
        rw [incidenceThreeRelationMap_of_rank_middle_not_mem hLow hMid hxMem] at hFix
        exact hxNeOne hFix.symm
    · by_cases hHigh : rank x = m + 1
      · have hlt : rank x < n := by
          rw [hHigh, hn]
          omega
        obtain ⟨i, hi⟩ := exists_false_of_rank_lt (x := x) hlt
        have hEval : incidenceThreeRelationMap m R0 R1 R2 x i = true := by
          rw [incidenceThreeRelationMap_of_rank_succ hLow hMid hHigh]
          simp [BoolSeq.complement, deletionPointSet, hi]
        intro hFix
        have hiFix := congrFun hFix i
        rw [hi] at hiFix
        rw [hEval] at hiFix
        cases hiFix
      · intro hFix
        have hComp : x.complement = x := by
          simpa [incidenceThreeRelationMap_of_other_rank hLow hMid hHigh] using hFix
        exact complement_ne_self (n := n) x hComp

theorem incidenceThreeRelationMap_isGMap
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG0 : G ≤ relationStabilizer R0)
    (hG1 : G ≤ relationStabilizer R1)
    (hG2 : G ≤ relationStabilizer R2) :
    IsGMap G (incidenceThreeRelationMap (n := n) m R0 R1 R2) := by
  classical
  intro σ hσ x
  have hRank : rank (x.rightAct σ) = rank x := rank_rightAct x σ
  by_cases hLow : rank x = m - 1
  · have hLowAct : rank (x.rightAct σ) = m - 1 := by
      rw [hRank]
      exact hLow
    calc
      incidenceThreeRelationMap m R0 R1 R2 (x.rightAct σ)
          = extensionPointSet R0 (x.rightAct σ) :=
            incidenceThreeRelationMap_of_rank_pred hLowAct
      _ = (extensionPointSet R0 x).rightAct σ :=
            extensionPointSet_rightAct_of_mem_relationStabilizer (hG0 hσ) x
      _ = (incidenceThreeRelationMap m R0 R1 R2 x).rightAct σ := by
            rw [incidenceThreeRelationMap_of_rank_pred hLow]
  · by_cases hMid : rank x = m
    · have hMidAct : rank (x.rightAct σ) = m := by
        rw [hRank]
        exact hMid
      have hLowAct : rank (x.rightAct σ) ≠ m - 1 := by
        rw [hRank]
        exact hLow
      have hMem :
          x.rightAct σ ∈ R1 ↔ x ∈ R1 := by
        simpa using ((hG1 hσ) x).symm
      by_cases hxMem : x ∈ R1
      · have hxActMem : x.rightAct σ ∈ R1 := (hG1 hσ x).1 hxMem
        calc
          incidenceThreeRelationMap m R0 R1 R2 (x.rightAct σ)
              = BoolSeq.zero := incidenceThreeRelationMap_of_rank_middle_mem hLowAct hMidAct hxActMem
          _ = BoolSeq.zero.rightAct σ := by simp
          _ = (incidenceThreeRelationMap m R0 R1 R2 x).rightAct σ := by
                rw [incidenceThreeRelationMap_of_rank_middle_mem hLow hMid hxMem]
      · have hxActMem : x.rightAct σ ∉ R1 := by
          intro hxActMem
          exact hxMem ((hG1 hσ x).2 hxActMem)
        calc
          incidenceThreeRelationMap m R0 R1 R2 (x.rightAct σ)
              = BoolSeq.one := incidenceThreeRelationMap_of_rank_middle_not_mem hLowAct hMidAct hxActMem
          _ = BoolSeq.one.rightAct σ := by simp
          _ = (incidenceThreeRelationMap m R0 R1 R2 x).rightAct σ := by
                rw [incidenceThreeRelationMap_of_rank_middle_not_mem hLow hMid hxMem]
    · by_cases hHigh : rank x = m + 1
      · have hHighAct : rank (x.rightAct σ) = m + 1 := by
          rw [hRank]
          exact hHigh
        have hLowAct : rank (x.rightAct σ) ≠ m - 1 := by
          rw [hRank]
          exact hLow
        have hMidAct : rank (x.rightAct σ) ≠ m := by
          rw [hRank]
          exact hMid
        calc
          incidenceThreeRelationMap m R0 R1 R2 (x.rightAct σ)
              = (deletionPointSet R2 (x.rightAct σ)).complement :=
                incidenceThreeRelationMap_of_rank_succ hLowAct hMidAct hHighAct
          _ = ((deletionPointSet R2 x).rightAct σ).complement := by
                rw [deletionPointSet_rightAct_of_mem_relationStabilizer (hG2 hσ) x]
          _ = ((deletionPointSet R2 x).complement).rightAct σ := by
                symm
                exact complement_rightAct (deletionPointSet R2 x) σ
          _ = (incidenceThreeRelationMap m R0 R1 R2 x).rightAct σ := by
                rw [incidenceThreeRelationMap_of_rank_succ hLow hMid hHigh]
      · calc
          incidenceThreeRelationMap m R0 R1 R2 (x.rightAct σ)
              = (x.rightAct σ).complement := by
                  apply incidenceThreeRelationMap_of_other_rank
                  · rw [hRank]
                    exact hLow
                  · rw [hRank]
                    exact hMid
                  · rw [hRank]
                    exact hHigh
          _ = x.complement.rightAct σ := complement_rightAct x σ
          _ = (incidenceThreeRelationMap m R0 R1 R2 x).rightAct σ := by
                rw [incidenceThreeRelationMap_of_other_rank hLow hMid hHigh]

theorem mem_R0_rightAct_of_mem_Sym_incidenceThreeRelationMap
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2))
    (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    {x : BoolSeq n} (hx : x ∈ R0) :
    x.rightAct σ ∈ R0 := by
  classical
  have hxRank : rank x = m := hMid0 x hx
  have hmPos : 0 < m := by
    omega
  have hxPos : 0 < rank x := by
    rw [hxRank]
    exact hmPos
  obtain ⟨i, hi⟩ := exists_true_of_rank_pos (x := x) hxPos
  let y := eraseBit x i
  have hyRank : rank y = m - 1 := by
    have h : rank y + 1 = m := by
      have h0 := rank_eraseBit_of_true x i hi
      rw [hxRank] at h0
      simpa [y] using h0
    omega
  have hyFalse : y i = false := by
    dsimp [y]
    simp
  have hProbe : incidenceThreeRelationMap m R0 R1 R2 y i = true := by
    rw [incidenceThreeRelationMap_of_rank_pred hyRank]
    exact (extensionPointSet_apply_false_eq_true R0 y hyFalse).2 (by
      dsimp [y]
      simpa [addBit_eraseBit_of_true hi] using hx)
  have hProbeσ : incidenceThreeRelationMap m R0 R1 R2 (y.rightAct σ) (σ⁻¹ i) = true := by
    have hEq := congrFun (hσ y) (σ⁻¹ i)
    simpa [BoolSeq.rightAct, hProbe] using hEq
  have hyσRank : rank (y.rightAct σ) = m - 1 := by
    rw [rank_rightAct, hyRank]
  have hyσFalse : (y.rightAct σ) (σ⁻¹ i) = false := by
    simp [BoolSeq.rightAct, hyFalse]
  have hMem : addBit (y.rightAct σ) (σ⁻¹ i) ∈ R0 := by
    have : extensionPointSet R0 (y.rightAct σ) (σ⁻¹ i) = true := by
      rw [← incidenceThreeRelationMap_of_rank_pred hyσRank]
      exact hProbeσ
    exact (extensionPointSet_apply_false_eq_true R0 (y.rightAct σ) hyσFalse).1 this
  have hEq :
      addBit (y.rightAct σ) (σ⁻¹ i) = x.rightAct σ := by
    dsimp [y]
    simpa [addBit_eraseBit_of_true hi] using
      (rightAct_addBit (eraseBit x i) σ i).symm
  exact hEq ▸ hMem

theorem mem_R1_rightAct_of_mem_Sym_incidenceThreeRelationMap
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2))
    (hm : 2 ≤ m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    {x : BoolSeq n} (hx : x ∈ R1) :
    x.rightAct σ ∈ R1 := by
  classical
  have hxRank : rank x = m := hMid1 x hx
  have hLow : rank x ≠ m - 1 := by
    omega
  have hEval : incidenceThreeRelationMap m R0 R1 R2 x = BoolSeq.zero := by
    exact incidenceThreeRelationMap_of_rank_middle_mem hLow hxRank hx
  have hEvalσ : incidenceThreeRelationMap m R0 R1 R2 (x.rightAct σ) = BoolSeq.zero := by
    calc
      incidenceThreeRelationMap m R0 R1 R2 (x.rightAct σ)
          = (incidenceThreeRelationMap m R0 R1 R2 x).rightAct σ := hσ x
      _ = BoolSeq.zero.rightAct σ := by rw [hEval]
      _ = BoolSeq.zero := by simp
  have hxσRank : rank (x.rightAct σ) = m := by
    rw [rank_rightAct, hxRank]
  have hLowσ : rank (x.rightAct σ) ≠ m - 1 := by
    omega
  have hmLeN : m ≤ n := by
    have hle := rank_le_dimension x
    rw [hxRank] at hle
    exact hle
  have hnPos : 0 < n := by
    omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  by_cases hxσMem : x.rightAct σ ∈ R1
  · exact hxσMem
  · have hOne : incidenceThreeRelationMap m R0 R1 R2 (x.rightAct σ) = BoolSeq.one := by
      exact incidenceThreeRelationMap_of_rank_middle_not_mem hLowσ hxσRank hxσMem
    have hContra : (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
      rw [hOne] at hEvalσ
      exact hEvalσ
    exact False.elim ((one_ne_zero (n := n)) hContra)

theorem mem_R2_rightAct_of_mem_Sym_incidenceThreeRelationMap
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2))
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid2 : ∀ x : BoolSeq n, x ∈ R2 → rank x = m)
    {x : BoolSeq n} (hx : x ∈ R2) :
    x.rightAct σ ∈ R2 := by
  classical
  have hxRank : rank x = m := hMid2 x hx
  have hlt : rank x < n := by
    rw [hxRank, hn]
    omega
  obtain ⟨i, hi⟩ := exists_false_of_rank_lt (x := x) hlt
  let y := addBit x i
  have hyRank : rank y = m + 1 := by
    dsimp [y]
    have h := rank_addBit_of_false x i hi
    rw [hxRank] at h
    exact h
  have hyLow : rank y ≠ m - 1 := by
    omega
  have hyMid : rank y ≠ m := by
    omega
  have hyTrue : y i = true := by
    dsimp [y]
    simp
  have hProbe : incidenceThreeRelationMap m R0 R1 R2 y i = false := by
    rw [incidenceThreeRelationMap_of_rank_succ hyLow hyMid hyRank]
    have hDel : deletionPointSet R2 y i = true := by
      exact (deletionPointSet_apply_true_eq_true R2 y hyTrue).2 (by
        dsimp [y]
        simpa [eraseBit_addBit_of_false hi] using hx)
    simp [BoolSeq.complement, hDel]
  have hProbeσ : incidenceThreeRelationMap m R0 R1 R2 (y.rightAct σ) (σ⁻¹ i) = false := by
    have hEq := congrFun (hσ y) (σ⁻¹ i)
    simpa [BoolSeq.rightAct, hProbe] using hEq
  have hyσRank : rank (y.rightAct σ) = m + 1 := by
    rw [rank_rightAct, hyRank]
  have hyσLow : rank (y.rightAct σ) ≠ m - 1 := by
    omega
  have hyσMid : rank (y.rightAct σ) ≠ m := by
    omega
  have hyσTrue : (y.rightAct σ) (σ⁻¹ i) = true := by
    simp [BoolSeq.rightAct, hyTrue]
  have hMem : eraseBit (y.rightAct σ) (σ⁻¹ i) ∈ R2 := by
    have hComp : (deletionPointSet R2 (y.rightAct σ)).complement (σ⁻¹ i) = false := by
      rw [incidenceThreeRelationMap_of_rank_succ hyσLow hyσMid hyσRank] at hProbeσ
      exact hProbeσ
    have hDel : deletionPointSet R2 (y.rightAct σ) (σ⁻¹ i) = true := by
      simpa [BoolSeq.complement] using hComp
    exact (deletionPointSet_apply_true_eq_true R2 (y.rightAct σ) hyσTrue).1 hDel
  have hEq :
      eraseBit (y.rightAct σ) (σ⁻¹ i) = x.rightAct σ := by
    dsimp [y]
    simpa [eraseBit_addBit_of_false hi] using
      (rightAct_eraseBit (addBit x i) σ i).symm
  exact hEq ▸ hMem

theorem mem_relationStabilizer_R0_of_mem_Sym_incidenceThreeRelationMap
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2))
    (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m) :
    σ ∈ relationStabilizer R0 := by
  intro x
  constructor
  · exact mem_R0_rightAct_of_mem_Sym_incidenceThreeRelationMap hσ hm hMid0
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ R0 :=
      mem_R0_rightAct_of_mem_Sym_incidenceThreeRelationMap hσinv hm hMid0 hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_relationStabilizer_R1_of_mem_Sym_incidenceThreeRelationMap
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2))
    (hm : 2 ≤ m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m) :
    σ ∈ relationStabilizer R1 := by
  intro x
  constructor
  · exact mem_R1_rightAct_of_mem_Sym_incidenceThreeRelationMap hσ hm hMid1
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ R1 :=
      mem_R1_rightAct_of_mem_Sym_incidenceThreeRelationMap hσinv hm hMid1 hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_relationStabilizer_R2_of_mem_Sym_incidenceThreeRelationMap
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2))
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid2 : ∀ x : BoolSeq n, x ∈ R2 → rank x = m) :
    σ ∈ relationStabilizer R2 := by
  intro x
  constructor
  · exact mem_R2_rightAct_of_mem_Sym_incidenceThreeRelationMap hσ hn hm hMid2
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ R2 :=
      mem_R2_rightAct_of_mem_Sym_incidenceThreeRelationMap hσinv hn hm hMid2 hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem Sym_incidenceThreeRelationMap_le_relationStabilizer_triple_inf
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    (hMid2 : ∀ x : BoolSeq n, x ∈ R2 → rank x = m) :
    Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2) ≤
      (relationStabilizer R0 ⊓ relationStabilizer R1) ⊓ relationStabilizer R2 := by
  intro σ hσ
  exact ⟨
    ⟨mem_relationStabilizer_R0_of_mem_Sym_incidenceThreeRelationMap hσ hm hMid0,
      mem_relationStabilizer_R1_of_mem_Sym_incidenceThreeRelationMap hσ hm hMid1⟩,
    mem_relationStabilizer_R2_of_mem_Sym_incidenceThreeRelationMap hσ hn hm hMid2⟩

theorem relationStabilizer_triple_inf_le_Sym_incidenceThreeRelationMap
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)} :
    ((relationStabilizer R0 ⊓ relationStabilizer R1) ⊓ relationStabilizer R2) ≤
      Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2) := by
  intro σ hσ
  have hMap :
      IsGMap ((relationStabilizer R0 ⊓ relationStabilizer R1) ⊓ relationStabilizer R2)
        (incidenceThreeRelationMap (n := n) m R0 R1 R2) :=
    incidenceThreeRelationMap_isGMap
      (n := n) (m := m) (R0 := R0) (R1 := R1) (R2 := R2)
      (G := (relationStabilizer R0 ⊓ relationStabilizer R1) ⊓ relationStabilizer R2)
      (by intro τ hτ; exact hτ.1.1)
      (by intro τ hτ; exact hτ.1.2)
      (by intro τ hτ; exact hτ.2)
  exact (IsGMap.le_Sym hMap) hσ

/-- Exact symmetry recovery for the three-relation middle-incidence compiler. -/
theorem Sym_incidenceThreeRelationMap_eq_relationStabilizer_triple_inf
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    (hMid2 : ∀ x : BoolSeq n, x ∈ R2 → rank x = m) :
    Sym (incidenceThreeRelationMap (n := n) m R0 R1 R2) =
      (relationStabilizer R0 ⊓ relationStabilizer R1) ⊓ relationStabilizer R2 := by
  exact le_antisymm
    (Sym_incidenceThreeRelationMap_le_relationStabilizer_triple_inf
      (n := n) (m := m) hn hm hMid0 hMid1 hMid2)
    (relationStabilizer_triple_inf_le_Sym_incidenceThreeRelationMap
      (n := n) (m := m) (R0 := R0) (R1 := R1) (R2 := R2))

theorem FPFRepresentable_of_relationStabilizer_triple_inf_eq
    {m : ℕ} {R0 R1 R2 : Set (BoolSeq n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    (hMid2 : ∀ x : BoolSeq n, x ∈ R2 → rank x = m)
    (hExact :
      ((relationStabilizer R0 ⊓ relationStabilizer R1) ⊓ relationStabilizer R2) = G) :
    FPFRepresentable G := by
  refine ⟨incidenceThreeRelationMap m R0 R1 R2, ?_, ?_⟩
  · rw [Sym_incidenceThreeRelationMap_eq_relationStabilizer_triple_inf
      (n := n) (m := m) hn hm hMid0 hMid1 hMid2, hExact]
  · exact incidenceThreeRelationMap_fixedPointFree
      (n := n) (m := m) (R0 := R0) (R1 := R1) (R2 := R2) hn hm

/-- Honest task-facing package for the three-relation middle-incidence
compiler. The middle-rank witnesses are stored directly; the FPF and exact-sym
endpoints are derived without extra assumptions. -/
structure IncidenceThreeRelationFPFData (n : ℕ) where
  m : ℕ
  R0 : Set (BoolSeq n)
  R1 : Set (BoolSeq n)
  R2 : Set (BoolSeq n)
  n_eq_two_mul : n = 2 * m
  m_ge_two : 2 ≤ m
  middleRank0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m
  middleRank1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m
  middleRank2 : ∀ x : BoolSeq n, x ∈ R2 → rank x = m

namespace IncidenceThreeRelationFPFData

noncomputable def compiledMap (d : IncidenceThreeRelationFPFData n) :
    BoolSeq n → BoolSeq n :=
  incidenceThreeRelationMap d.m d.R0 d.R1 d.R2

theorem compiledMap_fixedPointFree (d : IncidenceThreeRelationFPFData n) :
    FixedPointFree d.compiledMap := by
  simpa [compiledMap] using
    (incidenceThreeRelationMap_fixedPointFree
      (n := n) (m := d.m) (R0 := d.R0) (R1 := d.R1) (R2 := d.R2)
      d.n_eq_two_mul d.m_ge_two)

theorem compiledMap_isGMap
    (d : IncidenceThreeRelationFPFData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG0 : G ≤ relationStabilizer d.R0)
    (hG1 : G ≤ relationStabilizer d.R1)
    (hG2 : G ≤ relationStabilizer d.R2) :
    IsGMap G d.compiledMap := by
  simpa [compiledMap] using
    (incidenceThreeRelationMap_isGMap
      (n := n) (m := d.m) (R0 := d.R0) (R1 := d.R1) (R2 := d.R2)
      hG0 hG1 hG2)

theorem Sym_compiledMap_eq
    (d : IncidenceThreeRelationFPFData n) :
    Sym d.compiledMap =
      (relationStabilizer d.R0 ⊓ relationStabilizer d.R1) ⊓ relationStabilizer d.R2 := by
  simpa [compiledMap] using
    (Sym_incidenceThreeRelationMap_eq_relationStabilizer_triple_inf
      (n := n) (m := d.m) (R0 := d.R0) (R1 := d.R1) (R2 := d.R2)
      d.n_eq_two_mul d.m_ge_two d.middleRank0 d.middleRank1 d.middleRank2)

theorem toFPFRepresentable
    (d : IncidenceThreeRelationFPFData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hExact :
      ((relationStabilizer d.R0 ⊓ relationStabilizer d.R1) ⊓ relationStabilizer d.R2) = G) :
    FPFRepresentable G := by
  exact
    FPFRepresentable_of_relationStabilizer_triple_inf_eq
      (n := n) (m := d.m) (R0 := d.R0) (R1 := d.R1) (R2 := d.R2)
      d.n_eq_two_mul d.m_ge_two d.middleRank0 d.middleRank1 d.middleRank2 hExact

end IncidenceThreeRelationFPFData

end PermGroupBoolean.Q2fpf

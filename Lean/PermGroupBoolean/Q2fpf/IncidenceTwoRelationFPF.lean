import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.LowerShadowStorage
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Set the bit at coordinate `i` to `true`. If `x i = false`, this adds one
point to the support `λ(x)`. -/
def addBit (x : BoolSeq n) (i : Fin n) : BoolSeq n :=
  fun j => if j = i then true else x j

@[simp] theorem addBit_apply_same (x : BoolSeq n) (i : Fin n) :
    addBit x i i = true := by
  simp [addBit]

@[simp] theorem addBit_apply_ne (x : BoolSeq n) {i j : Fin n} (h : j ≠ i) :
    addBit x i j = x j := by
  simp [addBit, h]

@[simp] theorem addBit_eq_self_of_true {x : BoolSeq n} {i : Fin n}
    (hi : x i = true) :
    addBit x i = x := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [addBit, hi]
  · simp [addBit, hji]

@[simp] theorem lambda_addBit_of_false {x : BoolSeq n} {i : Fin n}
    (hi : x i = false) :
    (addBit x i).lambda = insert i x.lambda := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [addBit, hi]
  · simp [addBit, hji]

theorem rank_addBit_of_false (x : BoolSeq n) (i : Fin n) (hi : x i = false) :
    rank (addBit x i) = rank x + 1 := by
  rw [rank, lambda_addBit_of_false hi]
  have hnot : i ∉ x.lambda := by
    simpa [BoolSeq.mem_lambda] using hi
  simpa [rank] using Finset.card_insert_of_notMem hnot

@[simp] theorem eraseBit_addBit_of_false {x : BoolSeq n} {i : Fin n}
    (hi : x i = false) :
    eraseBit (addBit x i) i = x := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [eraseBit, hi]
  · simp [eraseBit, addBit, hji]

@[simp] theorem addBit_eraseBit_of_true {x : BoolSeq n} {i : Fin n}
    (hi : x i = true) :
    addBit (eraseBit x i) i = x := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [addBit, hi]
  · simp [eraseBit, addBit, hji]

theorem addBit_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    addBit (x.rightAct σ) i = (addBit x (σ i)).rightAct σ := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [addBit, BoolSeq.rightAct]
  · have hσ : σ j ≠ σ i := by
      intro hEq
      exact hji (σ.injective hEq)
    simp [addBit, BoolSeq.rightAct, hji, hσ]

theorem rightAct_addBit (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (addBit x i).rightAct σ = addBit (x.rightAct σ) (σ⁻¹ i) := by
  simpa using (addBit_rightAct x σ (σ⁻¹ i)).symm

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

/-- Extension-incidence set for a middle-rank relation: only originally false
coordinates are considered as valid extension points. -/
noncomputable def extensionPointSet
    (R : Set (BoolSeq n)) (x : BoolSeq n) : BoolSeq n := by
  classical
  intro i
  exact if x i = true then false else decide (addBit x i ∈ R)

@[simp] theorem extensionPointSet_apply_true
    (R : Set (BoolSeq n)) (x : BoolSeq n) {i : Fin n} (hi : x i = true) :
    extensionPointSet R x i = false := by
  classical
  simp [extensionPointSet, hi]

@[simp] theorem extensionPointSet_apply_false_eq_true
    (R : Set (BoolSeq n)) (x : BoolSeq n) {i : Fin n} (hi : x i = false) :
    extensionPointSet R x i = true ↔ addBit x i ∈ R := by
  classical
  simp [extensionPointSet, hi]

/-- Deletion-incidence set for a middle-rank relation: only originally true
coordinates are considered as valid deletion points. -/
noncomputable def deletionPointSet
    (R : Set (BoolSeq n)) (x : BoolSeq n) : BoolSeq n := by
  classical
  intro i
  exact if x i = true then decide (eraseBit x i ∈ R) else false

@[simp] theorem deletionPointSet_apply_false
    (R : Set (BoolSeq n)) (x : BoolSeq n) {i : Fin n} (hi : x i = false) :
    deletionPointSet R x i = false := by
  classical
  simp [deletionPointSet, hi]

@[simp] theorem deletionPointSet_apply_true_eq_true
    (R : Set (BoolSeq n)) (x : BoolSeq n) {i : Fin n} (hi : x i = true) :
    deletionPointSet R x i = true ↔ eraseBit x i ∈ R := by
  classical
  simp [deletionPointSet, hi]

theorem extensionPointSet_rightAct_of_mem_relationStabilizer
    {R : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer R) (x : BoolSeq n) :
    extensionPointSet R (x.rightAct σ) = (extensionPointSet R x).rightAct σ := by
  classical
  funext i
  by_cases hxi : x (σ i) = true
  · simp [extensionPointSet, BoolSeq.rightAct, hxi]
  · have hmem :
        addBit (x.rightAct σ) i ∈ R ↔ addBit x (σ i) ∈ R := by
      simpa [addBit_rightAct] using (hσ (addBit x (σ i))).symm
    simp [extensionPointSet, BoolSeq.rightAct, hxi, hmem]

theorem deletionPointSet_rightAct_of_mem_relationStabilizer
    {R : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer R) (x : BoolSeq n) :
    deletionPointSet R (x.rightAct σ) = (deletionPointSet R x).rightAct σ := by
  classical
  funext i
  by_cases hxi : x (σ i) = true
  · have hmem :
        eraseBit (x.rightAct σ) i ∈ R ↔ eraseBit x (σ i) ∈ R := by
      simpa [eraseBit_rightAct] using (hσ (eraseBit x (σ i))).symm
    simp [deletionPointSet, BoolSeq.rightAct, hxi, hmem]
  · simp [deletionPointSet, BoolSeq.rightAct, hxi]

/-- Middle-incidence compiler for two relations `R0, R1` supported on rank `m`
rows: use extension incidence at rank `m - 1`, complemented deletion incidence
at rank `m + 1`, and ordinary complement elsewhere. -/
noncomputable def incidenceTwoRelationMap
    (m : ℕ) (R0 R1 : Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hLow : rank x = m - 1 then
      extensionPointSet R0 x
    else if hHigh : rank x = m + 1 then
      (deletionPointSet R1 x).complement
    else
      x.complement

theorem incidenceTwoRelationMap_of_rank_pred
    {m : ℕ} {R0 R1 : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : rank x = m - 1) :
    incidenceTwoRelationMap m R0 R1 x = extensionPointSet R0 x := by
  classical
  unfold incidenceTwoRelationMap
  have hx' : x.lambda.card = m - 1 := by
    simpa [rank] using hx
  simp [hx']

theorem incidenceTwoRelationMap_of_rank_succ
    {m : ℕ} {R0 R1 : Set (BoolSeq n)} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hxHigh : rank x = m + 1) :
    incidenceTwoRelationMap m R0 R1 x = (deletionPointSet R1 x).complement := by
  classical
  unfold incidenceTwoRelationMap
  have hxLow' : x.lambda.card ≠ m - 1 := by
    simpa [rank] using hxLow
  have hxHigh' : x.lambda.card = m + 1 := by
    simpa [rank] using hxHigh
  have hmismatch : m + 1 ≠ m - 1 := by
    omega
  simp [hxHigh', hmismatch]

theorem incidenceTwoRelationMap_of_other_rank
    {m : ℕ} {R0 R1 : Set (BoolSeq n)} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hxHigh : rank x ≠ m + 1) :
    incidenceTwoRelationMap m R0 R1 x = x.complement := by
  classical
  unfold incidenceTwoRelationMap
  have hxLow' : x.lambda.card ≠ m - 1 := by
    simpa [rank] using hxLow
  have hxHigh' : x.lambda.card ≠ m + 1 := by
    simpa [rank] using hxHigh
  simp [hxLow', hxHigh']

theorem incidenceTwoRelationMap_fixedPointFree
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    (hn : n = 2 * m) (hm : 2 ≤ m) :
    FixedPointFree (incidenceTwoRelationMap (n := n) m R0 R1) := by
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
    have hEval : incidenceTwoRelationMap m R0 R1 x i = false := by
      rw [incidenceTwoRelationMap_of_rank_pred hLow]
      exact extensionPointSet_apply_true R0 x hi
    intro hFix
    have hiFix := congrFun hFix i
    rw [hi] at hiFix
    rw [hEval] at hiFix
    cases hiFix
  · by_cases hHigh : rank x = m + 1
    · have hlt : rank x < n := by
        rw [hHigh, hn]
        omega
      obtain ⟨i, hi⟩ := exists_false_of_rank_lt (x := x) hlt
      have hEval : incidenceTwoRelationMap m R0 R1 x i = true := by
        rw [incidenceTwoRelationMap_of_rank_succ hLow hHigh]
        simp [BoolSeq.complement, deletionPointSet, hi]
      intro hFix
      have hiFix := congrFun hFix i
      rw [hi] at hiFix
      rw [hEval] at hiFix
      cases hiFix
    · intro hFix
      have hComp : x.complement = x := by
        simpa [incidenceTwoRelationMap_of_other_rank hLow hHigh] using hFix
      exact complement_ne_self (n := n) x hComp

theorem incidenceTwoRelationMap_isGMap
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG0 : G ≤ relationStabilizer R0)
    (hG1 : G ≤ relationStabilizer R1) :
    IsGMap G (incidenceTwoRelationMap (n := n) m R0 R1) := by
  classical
  intro σ hσ x
  have hRank : rank (x.rightAct σ) = rank x := rank_rightAct x σ
  by_cases hLow : rank x = m - 1
  · have hLowAct : rank (x.rightAct σ) = m - 1 := by
      rw [hRank]
      exact hLow
    calc
      incidenceTwoRelationMap m R0 R1 (x.rightAct σ)
          = extensionPointSet R0 (x.rightAct σ) :=
            incidenceTwoRelationMap_of_rank_pred hLowAct
      _ = (extensionPointSet R0 x).rightAct σ :=
            extensionPointSet_rightAct_of_mem_relationStabilizer (hG0 hσ) x
      _ = (incidenceTwoRelationMap m R0 R1 x).rightAct σ := by
            rw [incidenceTwoRelationMap_of_rank_pred hLow]
  · by_cases hHigh : rank x = m + 1
    · have hHighAct : rank (x.rightAct σ) = m + 1 := by
        rw [hRank]
        exact hHigh
      have hLowAct : rank (x.rightAct σ) ≠ m - 1 := by
        rw [hRank]
        exact hLow
      calc
        incidenceTwoRelationMap m R0 R1 (x.rightAct σ)
            = (deletionPointSet R1 (x.rightAct σ)).complement :=
              incidenceTwoRelationMap_of_rank_succ hLowAct hHighAct
        _ = ((deletionPointSet R1 x).rightAct σ).complement := by
              rw [deletionPointSet_rightAct_of_mem_relationStabilizer (hG1 hσ) x]
        _ = ((deletionPointSet R1 x).complement).rightAct σ := by
              symm
              exact complement_rightAct (deletionPointSet R1 x) σ
        _ = (incidenceTwoRelationMap m R0 R1 x).rightAct σ := by
              rw [incidenceTwoRelationMap_of_rank_succ hLow hHigh]
    · calc
        incidenceTwoRelationMap m R0 R1 (x.rightAct σ)
            = (x.rightAct σ).complement := by
                apply incidenceTwoRelationMap_of_other_rank
                · rw [hRank]
                  exact hLow
                · rw [hRank]
                  exact hHigh
        _ = x.complement.rightAct σ := complement_rightAct x σ
        _ = (incidenceTwoRelationMap m R0 R1 x).rightAct σ := by
              rw [incidenceTwoRelationMap_of_other_rank hLow hHigh]

theorem mem_R0_rightAct_of_mem_Sym_incidenceTwoRelationMap
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceTwoRelationMap (n := n) m R0 R1))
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
  have hProbe : incidenceTwoRelationMap m R0 R1 y i = true := by
    rw [incidenceTwoRelationMap_of_rank_pred hyRank]
    exact (extensionPointSet_apply_false_eq_true R0 y hyFalse).2 (by
      dsimp [y]
      simpa [addBit_eraseBit_of_true hi] using hx)
  have hProbeσ : incidenceTwoRelationMap m R0 R1 (y.rightAct σ) (σ⁻¹ i) = true := by
    have hEq := congrFun (hσ y) (σ⁻¹ i)
    simpa [BoolSeq.rightAct, hProbe] using hEq
  have hyσRank : rank (y.rightAct σ) = m - 1 := by
    rw [rank_rightAct, hyRank]
  have hyσFalse : (y.rightAct σ) (σ⁻¹ i) = false := by
    simp [BoolSeq.rightAct, hyFalse]
  have hMem : addBit (y.rightAct σ) (σ⁻¹ i) ∈ R0 := by
    have : extensionPointSet R0 (y.rightAct σ) (σ⁻¹ i) = true := by
      rw [← incidenceTwoRelationMap_of_rank_pred hyσRank]
      exact hProbeσ
    exact (extensionPointSet_apply_false_eq_true R0 (y.rightAct σ) hyσFalse).1 this
  have hEq :
      addBit (y.rightAct σ) (σ⁻¹ i) = x.rightAct σ := by
    dsimp [y]
    simpa [addBit_eraseBit_of_true hi] using
      (rightAct_addBit (eraseBit x i) σ i).symm
  exact hEq ▸ hMem

theorem mem_R1_rightAct_of_mem_Sym_incidenceTwoRelationMap
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceTwoRelationMap (n := n) m R0 R1))
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    {x : BoolSeq n} (hx : x ∈ R1) :
    x.rightAct σ ∈ R1 := by
  classical
  have hxRank : rank x = m := hMid1 x hx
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
  have hyTrue : y i = true := by
    dsimp [y]
    simp
  have hProbe : incidenceTwoRelationMap m R0 R1 y i = false := by
    have hyLowNe : rank y ≠ m - 1 := by
      omega
    rw [incidenceTwoRelationMap_of_rank_succ hyLowNe hyRank]
    have hDel : deletionPointSet R1 y i = true := by
      exact (deletionPointSet_apply_true_eq_true R1 y hyTrue).2 (by
        dsimp [y]
        simpa [eraseBit_addBit_of_false hi] using hx)
    simp [BoolSeq.complement, hDel]
  have hProbeσ : incidenceTwoRelationMap m R0 R1 (y.rightAct σ) (σ⁻¹ i) = false := by
    have hEq := congrFun (hσ y) (σ⁻¹ i)
    simpa [BoolSeq.rightAct, hProbe] using hEq
  have hyσRank : rank (y.rightAct σ) = m + 1 := by
    rw [rank_rightAct, hyRank]
  have hyσTrue : (y.rightAct σ) (σ⁻¹ i) = true := by
    simp [BoolSeq.rightAct, hyTrue]
  have hMem : eraseBit (y.rightAct σ) (σ⁻¹ i) ∈ R1 := by
    have hComp : (deletionPointSet R1 (y.rightAct σ)).complement (σ⁻¹ i) = false := by
      have hyσLowNe : rank (y.rightAct σ) ≠ m - 1 := by
        omega
      rw [incidenceTwoRelationMap_of_rank_succ hyσLowNe hyσRank] at hProbeσ
      exact hProbeσ
    have hDel : deletionPointSet R1 (y.rightAct σ) (σ⁻¹ i) = true := by
      simpa [BoolSeq.complement] using hComp
    exact (deletionPointSet_apply_true_eq_true R1 (y.rightAct σ) hyσTrue).1 hDel
  have hEq :
      eraseBit (y.rightAct σ) (σ⁻¹ i) = x.rightAct σ := by
    dsimp [y]
    simpa [eraseBit_addBit_of_false hi] using
      (rightAct_eraseBit (addBit x i) σ i).symm
  exact hEq ▸ hMem

theorem mem_relationStabilizer_left_of_mem_Sym_incidenceTwoRelationMap
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceTwoRelationMap (n := n) m R0 R1))
    (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m) :
    σ ∈ relationStabilizer R0 := by
  intro x
  constructor
  · exact mem_R0_rightAct_of_mem_Sym_incidenceTwoRelationMap hσ hm hMid0
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (incidenceTwoRelationMap (n := n) m R0 R1) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ R0 :=
      mem_R0_rightAct_of_mem_Sym_incidenceTwoRelationMap hσinv hm hMid0 hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_relationStabilizer_right_of_mem_Sym_incidenceTwoRelationMap
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (incidenceTwoRelationMap (n := n) m R0 R1))
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m) :
    σ ∈ relationStabilizer R1 := by
  intro x
  constructor
  · exact mem_R1_rightAct_of_mem_Sym_incidenceTwoRelationMap hσ hn hm hMid1
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (incidenceTwoRelationMap (n := n) m R0 R1) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ R1 :=
      mem_R1_rightAct_of_mem_Sym_incidenceTwoRelationMap hσinv hn hm hMid1 hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem Sym_incidenceTwoRelationMap_le_relationStabilizer_inf_relationStabilizer
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m) :
    Sym (incidenceTwoRelationMap (n := n) m R0 R1) ≤
      relationStabilizer R0 ⊓ relationStabilizer R1 := by
  intro σ hσ
  exact ⟨
    mem_relationStabilizer_left_of_mem_Sym_incidenceTwoRelationMap hσ hm hMid0,
    mem_relationStabilizer_right_of_mem_Sym_incidenceTwoRelationMap hσ hn hm hMid1⟩

theorem relationStabilizer_inf_relationStabilizer_le_Sym_incidenceTwoRelationMap
    {m : ℕ} {R0 R1 : Set (BoolSeq n)} :
    relationStabilizer R0 ⊓ relationStabilizer R1 ≤
      Sym (incidenceTwoRelationMap (n := n) m R0 R1) := by
  intro σ hσ
  have hMap :
      IsGMap (relationStabilizer R0 ⊓ relationStabilizer R1)
        (incidenceTwoRelationMap (n := n) m R0 R1) :=
    incidenceTwoRelationMap_isGMap
      (n := n) (m := m) (R0 := R0) (R1 := R1)
      (G := relationStabilizer R0 ⊓ relationStabilizer R1)
      (by intro τ hτ; exact hτ.1)
      (by intro τ hτ; exact hτ.2)
  exact (IsGMap.le_Sym hMap) hσ

/-- Exact symmetry recovery for the two-relation middle-incidence compiler. -/
theorem Sym_incidenceTwoRelationMap_eq_relationStabilizer_inf_relationStabilizer
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m) :
    Sym (incidenceTwoRelationMap (n := n) m R0 R1) =
      relationStabilizer R0 ⊓ relationStabilizer R1 := by
  exact le_antisymm
    (Sym_incidenceTwoRelationMap_le_relationStabilizer_inf_relationStabilizer
      (n := n) (m := m) hn hm hMid0 hMid1)
    (relationStabilizer_inf_relationStabilizer_le_Sym_incidenceTwoRelationMap
      (n := n) (m := m) (R0 := R0) (R1 := R1))

theorem FPFRepresentable_of_relationStabilizer_inf_relationStabilizer_eq
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    (hExact : relationStabilizer R0 ⊓ relationStabilizer R1 = G) :
    FPFRepresentable G := by
  refine ⟨incidenceTwoRelationMap m R0 R1, ?_, ?_⟩
  · rw [Sym_incidenceTwoRelationMap_eq_relationStabilizer_inf_relationStabilizer
      (n := n) (m := m) hn hm hMid0 hMid1, hExact]
  · exact incidenceTwoRelationMap_fixedPointFree (n := n) (m := m) (R0 := R0) (R1 := R1) hn hm

/-- Honest task-facing package for the two-relation middle-incidence compiler.
The middle-rank witnesses are stored here even when only the decoder/equality
endpoint uses them. -/
structure IncidenceTwoRelationFPFData (n : ℕ) where
  m : ℕ
  R0 : Set (BoolSeq n)
  R1 : Set (BoolSeq n)
  n_eq_two_mul : n = 2 * m
  m_ge_two : 2 ≤ m
  middleRank0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m
  middleRank1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m

namespace IncidenceTwoRelationFPFData

noncomputable def compiledMap (d : IncidenceTwoRelationFPFData n) :
    BoolSeq n → BoolSeq n :=
  incidenceTwoRelationMap d.m d.R0 d.R1

theorem compiledMap_fixedPointFree (d : IncidenceTwoRelationFPFData n) :
    FixedPointFree d.compiledMap := by
  simpa [compiledMap] using
    (incidenceTwoRelationMap_fixedPointFree
      (n := n) (m := d.m) (R0 := d.R0) (R1 := d.R1)
      d.n_eq_two_mul d.m_ge_two)

theorem compiledMap_isGMap
    (d : IncidenceTwoRelationFPFData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG0 : G ≤ relationStabilizer d.R0)
    (hG1 : G ≤ relationStabilizer d.R1) :
    IsGMap G d.compiledMap := by
  simpa [compiledMap] using
    (incidenceTwoRelationMap_isGMap
      (n := n) (m := d.m) (R0 := d.R0) (R1 := d.R1)
      hG0 hG1)

theorem Sym_compiledMap_eq
    (d : IncidenceTwoRelationFPFData n) :
    Sym d.compiledMap = relationStabilizer d.R0 ⊓ relationStabilizer d.R1 := by
  simpa [compiledMap] using
    (Sym_incidenceTwoRelationMap_eq_relationStabilizer_inf_relationStabilizer
      (n := n) (m := d.m) (R0 := d.R0) (R1 := d.R1)
      d.n_eq_two_mul d.m_ge_two d.middleRank0 d.middleRank1)

theorem toFPFRepresentable
    (d : IncidenceTwoRelationFPFData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hExact : relationStabilizer d.R0 ⊓ relationStabilizer d.R1 = G) :
    FPFRepresentable G := by
  exact
    FPFRepresentable_of_relationStabilizer_inf_relationStabilizer_eq
      (n := n) (m := d.m) (R0 := d.R0) (R1 := d.R1)
      d.n_eq_two_mul d.m_ge_two d.middleRank0 d.middleRank1 hExact

end IncidenceTwoRelationFPFData

end PermGroupBoolean.Q2fpf

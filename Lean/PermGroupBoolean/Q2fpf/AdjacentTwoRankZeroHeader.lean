import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.ZeroHeaderPayloadPuncture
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

/-- Canonical adjacent-two-rank zero-header compiler: recover the rank-`a`
zero-set using lower extension probes, recover the rank-`a+1` zero-set using
upper deletion probes, expose retained-payload punctures on the two adjacent
middle ranks, and complement everything else. -/
noncomputable def adjacentTwoRankZeroHeaderMap
    (a : ℕ) (h : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hLower : rank x = a - 1 then
      extensionPointSet (middleZeroSet (n := n) a h) x
    else if hPayload0 : rank x = a then
      BoolSeq.xor x (retainedPayloadPuncture h x)
    else if hPayload1 : rank x = a + 1 then
      BoolSeq.xor x (retainedPayloadPuncture h x)
    else if hUpper : rank x = a + 2 then
      (deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).complement
    else
      x.complement

theorem adjacentTwoRankZeroHeaderMap_of_rank_lower
    {a : ℕ} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = a - 1) :
    adjacentTwoRankZeroHeaderMap (n := n) a h x =
      extensionPointSet (middleZeroSet (n := n) a h) x := by
  have hxCard : x.lambda.card = a - 1 := by
    simpa [rank] using hx
  unfold adjacentTwoRankZeroHeaderMap
  change
    (if x.lambda.card = a - 1 then extensionPointSet (middleZeroSet (n := n) a h) x
      else if x.lambda.card = a then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 1 then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 2 then
        (deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).complement
      else x.complement) =
      extensionPointSet (middleZeroSet (n := n) a h) x
  simp [hxCard]

theorem adjacentTwoRankZeroHeaderMap_of_rank_a
    {a : ℕ} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hxLower : rank x ≠ a - 1) (hx : rank x = a) :
    adjacentTwoRankZeroHeaderMap (n := n) a h x =
      BoolSeq.xor x (retainedPayloadPuncture h x) := by
  have hxCard : x.lambda.card = a := by
    simpa [rank] using hx
  have hneq : a ≠ a - 1 := by
    intro hEq
    exact hxLower (hx.trans hEq)
  unfold adjacentTwoRankZeroHeaderMap
  change
    (if x.lambda.card = a - 1 then extensionPointSet (middleZeroSet (n := n) a h) x
      else if x.lambda.card = a then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 1 then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 2 then
        (deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).complement
      else x.complement) =
      BoolSeq.xor x (retainedPayloadPuncture h x)
  simp [hxCard, hneq]

theorem adjacentTwoRankZeroHeaderMap_of_rank_a_succ
    {a : ℕ} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hxLower : rank x ≠ a - 1) (_hxA : rank x ≠ a) (hx : rank x = a + 1) :
    adjacentTwoRankZeroHeaderMap (n := n) a h x =
      BoolSeq.xor x (retainedPayloadPuncture h x) := by
  have hxCard : x.lambda.card = a + 1 := by
    simpa [rank] using hx
  have hneqLower : a + 1 ≠ a - 1 := by
    intro hEq
    exact hxLower (hx.trans hEq)
  unfold adjacentTwoRankZeroHeaderMap
  change
    (if x.lambda.card = a - 1 then extensionPointSet (middleZeroSet (n := n) a h) x
      else if x.lambda.card = a then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 1 then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 2 then
        (deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).complement
      else x.complement) =
      BoolSeq.xor x (retainedPayloadPuncture h x)
  simp [hxCard, hneqLower]

theorem adjacentTwoRankZeroHeaderMap_of_rank_upper
    {a : ℕ} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hxLower : rank x ≠ a - 1) (_hxA : rank x ≠ a)
    (_hxSucc : rank x ≠ a + 1) (hx : rank x = a + 2) :
    adjacentTwoRankZeroHeaderMap (n := n) a h x =
      (deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).complement := by
  have hxCard : x.lambda.card = a + 2 := by
    simpa [rank] using hx
  have hneqLower : a + 2 ≠ a - 1 := by
    intro hEq
    exact hxLower (hx.trans hEq)
  unfold adjacentTwoRankZeroHeaderMap
  change
    (if x.lambda.card = a - 1 then extensionPointSet (middleZeroSet (n := n) a h) x
      else if x.lambda.card = a then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 1 then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 2 then
        (deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).complement
      else x.complement) =
      (deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).complement
  simp [hxCard, hneqLower]

theorem adjacentTwoRankZeroHeaderMap_of_other_rank
    {a : ℕ} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hxLower : rank x ≠ a - 1) (hxA : rank x ≠ a)
    (hxSucc : rank x ≠ a + 1) (hxUpper : rank x ≠ a + 2) :
    adjacentTwoRankZeroHeaderMap (n := n) a h x = x.complement := by
  have hxLowerCard : x.lambda.card ≠ a - 1 := by
    simpa [rank] using hxLower
  have hxACard : x.lambda.card ≠ a := by
    simpa [rank] using hxA
  have hxSuccCard : x.lambda.card ≠ a + 1 := by
    simpa [rank] using hxSucc
  have hxUpperCard : x.lambda.card ≠ a + 2 := by
    simpa [rank] using hxUpper
  unfold adjacentTwoRankZeroHeaderMap
  change
    (if x.lambda.card = a - 1 then extensionPointSet (middleZeroSet (n := n) a h) x
      else if x.lambda.card = a then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 1 then BoolSeq.xor x (retainedPayloadPuncture h x)
      else if x.lambda.card = a + 2 then
        (deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).complement
      else x.complement) =
      x.complement
  simp [hxLowerCard, hxACard, hxSuccCard, hxUpperCard]

theorem adjacentTwoRankZeroHeaderMap_fixedPointFree
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    (ha : 2 ≤ a) (haTop : a + 2 < n) :
    FixedPointFree (adjacentTwoRankZeroHeaderMap (n := n) a h) := by
  have hnPos : 0 < n := by
    omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  intro x
  by_cases hLower : rank x = a - 1
  · have hxPos : 0 < rank x := by
      rw [hLower]
      omega
    obtain ⟨i, hi⟩ := exists_true_of_rank_pos (x := x) hxPos
    have hEval : adjacentTwoRankZeroHeaderMap a h x i = false := by
      rw [adjacentTwoRankZeroHeaderMap_of_rank_lower (n := n) (a := a) (h := h) hLower]
      exact extensionPointSet_apply_true (middleZeroSet (n := n) a h) x hi
    intro hFix
    have hiFix := congrFun hFix i
    rw [hi, hEval] at hiFix
    cases hiFix
  · by_cases hPayload0 : rank x = a
    · have hEval :
          adjacentTwoRankZeroHeaderMap (n := n) a h x =
            BoolSeq.xor x (retainedPayloadPuncture h x) :=
        adjacentTwoRankZeroHeaderMap_of_rank_a
          (n := n) (a := a) (h := h) hLower hPayload0
      intro hFix
      have hRetZero : retainedPayloadPuncture h x = BoolSeq.zero := by
        apply (BoolSeq.xor_left_eq_iff x (retainedPayloadPuncture h x) BoolSeq.zero).1
        calc
          BoolSeq.xor x (retainedPayloadPuncture h x)
              = adjacentTwoRankZeroHeaderMap a h x := hEval.symm
          _ = x := hFix
          _ = BoolSeq.xor x BoolSeq.zero := (BoolSeq.xor_zero_right x).symm
      exact (retainedPayloadPuncture_ne_zero (n := n) (h := h) x) hRetZero
    · by_cases hPayload1 : rank x = a + 1
      · have hEval :
            adjacentTwoRankZeroHeaderMap (n := n) a h x =
              BoolSeq.xor x (retainedPayloadPuncture h x) :=
          adjacentTwoRankZeroHeaderMap_of_rank_a_succ
            (n := n) (a := a) (h := h) hLower hPayload0 hPayload1
        intro hFix
        have hRetZero : retainedPayloadPuncture h x = BoolSeq.zero := by
          apply (BoolSeq.xor_left_eq_iff x (retainedPayloadPuncture h x) BoolSeq.zero).1
          calc
            BoolSeq.xor x (retainedPayloadPuncture h x)
                = adjacentTwoRankZeroHeaderMap a h x := hEval.symm
            _ = x := hFix
            _ = BoolSeq.xor x BoolSeq.zero := (BoolSeq.xor_zero_right x).symm
        exact (retainedPayloadPuncture_ne_zero (n := n) (h := h) x) hRetZero
      · by_cases hUpper : rank x = a + 2
        · obtain ⟨i, hi⟩ := exists_false_of_rank_lt (x := x) (by
            rw [hUpper]
            exact haTop)
          have hEval : adjacentTwoRankZeroHeaderMap a h x i = true := by
            rw [adjacentTwoRankZeroHeaderMap_of_rank_upper
              (n := n) (a := a) (h := h) hLower hPayload0 hPayload1 hUpper]
            simp [BoolSeq.complement, deletionPointSet, hi]
          intro hFix
          have hiFix := congrFun hFix i
          rw [hi, hEval] at hiFix
          cases hiFix
        · intro hFix
          have hComp : x.complement = x := by
            simpa [adjacentTwoRankZeroHeaderMap_of_other_rank
              (n := n) (a := a) (h := h) hLower hPayload0 hPayload1 hUpper] using hFix
          exact complement_ne_self (n := n) x hComp

theorem adjacentTwoRankZeroHeaderMap_isGMap
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h) :
    IsGMap G (adjacentTwoRankZeroHeaderMap (n := n) a h) := by
  classical
  have hGLower :
      G ≤ relationStabilizer (middleZeroSet (n := n) a h) :=
    le_relationStabilizer_middleZeroSet_of_isGMap
      (n := n) (m := a) (h := h) hGh
  have hGUpper :
      G ≤ relationStabilizer (middleZeroSet (n := n) (a + 1) h) :=
    le_relationStabilizer_middleZeroSet_of_isGMap
      (n := n) (m := a + 1) (h := h) hGh
  intro σ hσ x
  have hRank : rank (x.rightAct σ) = rank x := rank_rightAct x σ
  by_cases hLower : rank x = a - 1
  · have hLowerAct : rank (x.rightAct σ) = a - 1 := by
      rw [hRank]
      exact hLower
    calc
      adjacentTwoRankZeroHeaderMap a h (x.rightAct σ)
          = extensionPointSet (middleZeroSet (n := n) a h) (x.rightAct σ) :=
            adjacentTwoRankZeroHeaderMap_of_rank_lower
              (n := n) (a := a) (h := h) hLowerAct
      _ = (extensionPointSet (middleZeroSet (n := n) a h) x).rightAct σ :=
            extensionPointSet_rightAct_of_mem_relationStabilizer (hGLower hσ) x
      _ = (adjacentTwoRankZeroHeaderMap a h x).rightAct σ := by
            rw [adjacentTwoRankZeroHeaderMap_of_rank_lower
              (n := n) (a := a) (h := h) hLower]
  · by_cases hPayload0 : rank x = a
    · have hPayload0Act : rank (x.rightAct σ) = a := by
        rw [hRank]
        exact hPayload0
      calc
        adjacentTwoRankZeroHeaderMap a h (x.rightAct σ)
            = BoolSeq.xor (x.rightAct σ)
                (retainedPayloadPuncture h (x.rightAct σ)) :=
              adjacentTwoRankZeroHeaderMap_of_rank_a
                (n := n) (a := a) (h := h) (by
                  rw [hRank]
                  exact hLower) hPayload0Act
        _ = BoolSeq.xor (x.rightAct σ)
              ((retainedPayloadPuncture h x).rightAct σ) := by
                rw [retainedPayloadPuncture_rightAct (h := h) (hGh σ hσ x)]
        _ = (BoolSeq.xor x (retainedPayloadPuncture h x)).rightAct σ := by
              symm
              exact BoolSeq.xor_rightAct x (retainedPayloadPuncture h x) σ
        _ = (adjacentTwoRankZeroHeaderMap a h x).rightAct σ := by
              rw [adjacentTwoRankZeroHeaderMap_of_rank_a
                (n := n) (a := a) (h := h) hLower hPayload0]
    · by_cases hPayload1 : rank x = a + 1
      · have hPayload1Act : rank (x.rightAct σ) = a + 1 := by
          rw [hRank]
          exact hPayload1
        calc
          adjacentTwoRankZeroHeaderMap a h (x.rightAct σ)
              = BoolSeq.xor (x.rightAct σ)
                  (retainedPayloadPuncture h (x.rightAct σ)) :=
                adjacentTwoRankZeroHeaderMap_of_rank_a_succ
                  (n := n) (a := a) (h := h) (by
                    rw [hRank]
                    exact hLower) (by
                    rw [hRank]
                    exact hPayload0) hPayload1Act
          _ = BoolSeq.xor (x.rightAct σ)
                ((retainedPayloadPuncture h x).rightAct σ) := by
                  rw [retainedPayloadPuncture_rightAct (h := h) (hGh σ hσ x)]
          _ = (BoolSeq.xor x (retainedPayloadPuncture h x)).rightAct σ := by
                symm
                exact BoolSeq.xor_rightAct x (retainedPayloadPuncture h x) σ
          _ = (adjacentTwoRankZeroHeaderMap a h x).rightAct σ := by
                rw [adjacentTwoRankZeroHeaderMap_of_rank_a_succ
                  (n := n) (a := a) (h := h) hLower hPayload0 hPayload1]
      · by_cases hUpper : rank x = a + 2
        · have hUpperAct : rank (x.rightAct σ) = a + 2 := by
            rw [hRank]
            exact hUpper
          calc
            adjacentTwoRankZeroHeaderMap a h (x.rightAct σ)
                = (deletionPointSet (middleZeroSet (n := n) (a + 1) h)
                    (x.rightAct σ)).complement :=
                  adjacentTwoRankZeroHeaderMap_of_rank_upper
                    (n := n) (a := a) (h := h) (by
                      rw [hRank]
                      exact hLower) (by
                      rw [hRank]
                      exact hPayload0) (by
                      rw [hRank]
                      exact hPayload1) hUpperAct
            _ = ((deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).rightAct σ).complement := by
                  rw [deletionPointSet_rightAct_of_mem_relationStabilizer (hGUpper hσ) x]
            _ = ((deletionPointSet (middleZeroSet (n := n) (a + 1) h) x).complement).rightAct σ := by
                  symm
                  exact complement_rightAct
                    (deletionPointSet (middleZeroSet (n := n) (a + 1) h) x) σ
            _ = (adjacentTwoRankZeroHeaderMap a h x).rightAct σ := by
                  rw [adjacentTwoRankZeroHeaderMap_of_rank_upper
                    (n := n) (a := a) (h := h) hLower hPayload0 hPayload1 hUpper]
        · calc
            adjacentTwoRankZeroHeaderMap a h (x.rightAct σ)
                = (x.rightAct σ).complement := by
                    exact adjacentTwoRankZeroHeaderMap_of_other_rank
                      (n := n) (a := a) (h := h) (by
                        rw [hRank]
                        exact hLower) (by
                        rw [hRank]
                        exact hPayload0) (by
                        rw [hRank]
                        exact hPayload1) (by
                        rw [hRank]
                        exact hUpper)
            _ = x.complement.rightAct σ := complement_rightAct x σ
            _ = (adjacentTwoRankZeroHeaderMap a h x).rightAct σ := by
                  rw [adjacentTwoRankZeroHeaderMap_of_other_rank
                    (n := n) (a := a) (h := h) hLower hPayload0 hPayload1 hUpper]

theorem mem_middleZeroSet_rank_a_rightAct_of_mem_Sym_adjacentTwoRankZeroHeaderMap
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (adjacentTwoRankZeroHeaderMap (n := n) a h))
    (ha : 2 ≤ a)
    {x : BoolSeq n} (hx : x ∈ middleZeroSet (n := n) a h) :
    x.rightAct σ ∈ middleZeroSet (n := n) a h := by
  classical
  have hxRank : rank x = a := hx.1
  have hxPos : 0 < rank x := by
    rw [hxRank]
    omega
  obtain ⟨i, hi⟩ := exists_true_of_rank_pos (x := x) hxPos
  let y := eraseBit x i
  have hyRank : rank y = a - 1 := by
    have hRankErase : rank y + 1 = a := by
      have h0 := rank_eraseBit_of_true x i hi
      rw [hxRank] at h0
      simpa [y] using h0
    omega
  have hyFalse : y i = false := by
    dsimp [y]
    simp
  have hProbe :
      adjacentTwoRankZeroHeaderMap a h y i = true := by
    rw [adjacentTwoRankZeroHeaderMap_of_rank_lower
      (n := n) (a := a) (h := h) hyRank]
    exact (extensionPointSet_apply_false_eq_true
      (middleZeroSet (n := n) a h) y hyFalse).2 (by
        dsimp [y]
        simpa [addBit_eraseBit_of_true hi] using hx)
  have hProbeσ :
      adjacentTwoRankZeroHeaderMap a h (y.rightAct σ) (σ⁻¹ i) = true := by
    have hEq := congrFun (hσ y) (σ⁻¹ i)
    simpa [BoolSeq.rightAct, hProbe] using hEq
  have hyσRank : rank (y.rightAct σ) = a - 1 := by
    rw [rank_rightAct, hyRank]
  have hyσFalse : (y.rightAct σ) (σ⁻¹ i) = false := by
    simp [BoolSeq.rightAct, hyFalse]
  have hMem : addBit (y.rightAct σ) (σ⁻¹ i) ∈ middleZeroSet (n := n) a h := by
    have hHeader :
        extensionPointSet (middleZeroSet (n := n) a h) (y.rightAct σ) (σ⁻¹ i) = true := by
      rw [← adjacentTwoRankZeroHeaderMap_of_rank_lower
        (n := n) (a := a) (h := h) hyσRank]
      exact hProbeσ
    exact (extensionPointSet_apply_false_eq_true
      (middleZeroSet (n := n) a h) (y.rightAct σ) hyσFalse).1 hHeader
  have hEq : addBit (y.rightAct σ) (σ⁻¹ i) = x.rightAct σ := by
    dsimp [y]
    simpa [addBit_eraseBit_of_true hi] using
      (rightAct_addBit (eraseBit x i) σ i).symm
  exact hEq ▸ hMem

theorem mem_middleZeroSet_rank_a_succ_rightAct_of_mem_Sym_adjacentTwoRankZeroHeaderMap
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (adjacentTwoRankZeroHeaderMap (n := n) a h))
    (haTop : a + 2 < n)
    {x : BoolSeq n} (hx : x ∈ middleZeroSet (n := n) (a + 1) h) :
    x.rightAct σ ∈ middleZeroSet (n := n) (a + 1) h := by
  classical
  have hxRank : rank x = a + 1 := hx.1
  obtain ⟨i, hi⟩ := exists_false_of_rank_lt (x := x) (by
    rw [hxRank]
    omega)
  let y := addBit x i
  have hyRank : rank y = a + 2 := by
    dsimp [y]
    have h := rank_addBit_of_false x i hi
    rw [hxRank] at h
    exact h
  have hyTrue : y i = true := by
    dsimp [y]
    simp
  have hyLower : rank y ≠ a - 1 := by
    omega
  have hyA : rank y ≠ a := by
    omega
  have hySucc : rank y ≠ a + 1 := by
    omega
  have hProbe :
      adjacentTwoRankZeroHeaderMap a h y i = false := by
    rw [adjacentTwoRankZeroHeaderMap_of_rank_upper
      (n := n) (a := a) (h := h) hyLower hyA hySucc hyRank]
    have hDel :
        deletionPointSet (middleZeroSet (n := n) (a + 1) h) y i = true := by
      exact (deletionPointSet_apply_true_eq_true
        (middleZeroSet (n := n) (a + 1) h) y hyTrue).2 (by
          dsimp [y]
          simpa [eraseBit_addBit_of_false hi] using hx)
    simp [BoolSeq.complement, hDel]
  have hProbeσ :
      adjacentTwoRankZeroHeaderMap a h (y.rightAct σ) (σ⁻¹ i) = false := by
    have hEq := congrFun (hσ y) (σ⁻¹ i)
    simpa [BoolSeq.rightAct, hProbe] using hEq
  have hyσRank : rank (y.rightAct σ) = a + 2 := by
    rw [rank_rightAct, hyRank]
  have hyσLower : rank (y.rightAct σ) ≠ a - 1 := by
    omega
  have hyσA : rank (y.rightAct σ) ≠ a := by
    omega
  have hyσSucc : rank (y.rightAct σ) ≠ a + 1 := by
    omega
  have hyσTrue : (y.rightAct σ) (σ⁻¹ i) = true := by
    simp [BoolSeq.rightAct, hyTrue]
  have hMem :
      eraseBit (y.rightAct σ) (σ⁻¹ i) ∈ middleZeroSet (n := n) (a + 1) h := by
    have hComp :
        (deletionPointSet (middleZeroSet (n := n) (a + 1) h) (y.rightAct σ)).complement
          (σ⁻¹ i) = false := by
      rw [← adjacentTwoRankZeroHeaderMap_of_rank_upper
        (n := n) (a := a) (h := h) hyσLower hyσA hyσSucc hyσRank]
      exact hProbeσ
    have hDel :
        deletionPointSet (middleZeroSet (n := n) (a + 1) h) (y.rightAct σ) (σ⁻¹ i) = true := by
      simpa [BoolSeq.complement] using hComp
    exact (deletionPointSet_apply_true_eq_true
      (middleZeroSet (n := n) (a + 1) h) (y.rightAct σ) hyσTrue).1 hDel
  have hEq : eraseBit (y.rightAct σ) (σ⁻¹ i) = x.rightAct σ := by
    dsimp [y]
    simpa [eraseBit_addBit_of_false hi] using
      (rightAct_eraseBit (addBit x i) σ i).symm
  exact hEq ▸ hMem

theorem mem_relationStabilizer_middleZeroSet_a_of_mem_Sym_adjacentTwoRankZeroHeaderMap
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (adjacentTwoRankZeroHeaderMap (n := n) a h))
    (ha : 2 ≤ a) :
    σ ∈ relationStabilizer (middleZeroSet (n := n) a h) := by
  intro x
  constructor
  · exact mem_middleZeroSet_rank_a_rightAct_of_mem_Sym_adjacentTwoRankZeroHeaderMap
      (n := n) (a := a) (h := h) hσ ha
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (adjacentTwoRankZeroHeaderMap (n := n) a h) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ middleZeroSet (n := n) a h :=
      mem_middleZeroSet_rank_a_rightAct_of_mem_Sym_adjacentTwoRankZeroHeaderMap
        (n := n) (a := a) (h := h) hσinv ha hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_relationStabilizer_middleZeroSet_a_succ_of_mem_Sym_adjacentTwoRankZeroHeaderMap
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (adjacentTwoRankZeroHeaderMap (n := n) a h))
    (haTop : a + 2 < n) :
    σ ∈ relationStabilizer (middleZeroSet (n := n) (a + 1) h) := by
  intro x
  constructor
  · exact mem_middleZeroSet_rank_a_succ_rightAct_of_mem_Sym_adjacentTwoRankZeroHeaderMap
      (n := n) (a := a) (h := h) hσ haTop
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (adjacentTwoRankZeroHeaderMap (n := n) a h) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ middleZeroSet (n := n) (a + 1) h :=
      mem_middleZeroSet_rank_a_succ_rightAct_of_mem_Sym_adjacentTwoRankZeroHeaderMap
        (n := n) (a := a) (h := h) hσinv haTop hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_relationStabilizer_middleZeroSet_pair_of_mem_Sym_adjacentTwoRankZeroHeaderMap
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (adjacentTwoRankZeroHeaderMap (n := n) a h))
    (ha : 2 ≤ a) (haTop : a + 2 < n) :
    σ ∈ relationStabilizer (middleZeroSet (n := n) a h) ∧
      σ ∈ relationStabilizer (middleZeroSet (n := n) (a + 1) h) := by
  exact ⟨
    mem_relationStabilizer_middleZeroSet_a_of_mem_Sym_adjacentTwoRankZeroHeaderMap
      (n := n) (a := a) (h := h) hσ ha,
    mem_relationStabilizer_middleZeroSet_a_succ_of_mem_Sym_adjacentTwoRankZeroHeaderMap
      (n := n) (a := a) (h := h) hσ haTop⟩

theorem rawPayload_eq_of_retainedPayload_eq_of_mem_relationStabilizer_middleZeroSet
    {m : ℕ} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)} {x : BoolSeq n}
    (hσZero : σ ∈ relationStabilizer (middleZeroSet (n := n) m h))
    (hx : rank x = m)
    (hRet :
      retainedPayloadPuncture h (x.rightAct σ) =
        (retainedPayloadPuncture h x).rightAct σ) :
    h (x.rightAct σ) = (h x).rightAct σ := by
  have hxσ : rank (x.rightAct σ) = m := by
    rw [rank_rightAct]
    exact hx
  have hZeroIff : h (x.rightAct σ) = BoolSeq.zero ↔ h x = BoolSeq.zero := by
    constructor
    · intro hxσZero
      have hxσMem : x.rightAct σ ∈ middleZeroSet (n := n) m h := ⟨hxσ, hxσZero⟩
      exact (hσZero x).2 hxσMem |>.2
    · intro hxZero
      have hxMem : x ∈ middleZeroSet (n := n) m h := ⟨hx, hxZero⟩
      exact (hσZero x).1 hxMem |>.2
  by_cases hxZero : h x = BoolSeq.zero
  · have hxσZero : h (x.rightAct σ) = BoolSeq.zero := (hZeroIff).2 hxZero
    rw [hxσZero, hxZero]
    simp
  · have hxσZero : h (x.rightAct σ) ≠ BoolSeq.zero := by
      intro hZero
      exact hxZero ((hZeroIff).1 hZero)
    simpa [retainedPayloadPuncture, hxσZero, hxZero] using hRet

theorem rank_a_raw_covariant_of_mem_Sym_adjacentTwoRankZeroHeaderMap
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (adjacentTwoRankZeroHeaderMap (n := n) a h))
    (ha : 2 ≤ a)
    {x : BoolSeq n} (hx : rank x = a) :
    h (x.rightAct σ) = (h x).rightAct σ := by
  have hxAct : rank (x.rightAct σ) = a := by
    rw [rank_rightAct]
    exact hx
  have hxLower : rank x ≠ a - 1 := by
    omega
  have hxLowerAct : rank (x.rightAct σ) ≠ a - 1 := by
    omega
  have hPayloadEq :
      BoolSeq.xor (x.rightAct σ) (retainedPayloadPuncture h (x.rightAct σ)) =
        BoolSeq.xor (x.rightAct σ) ((retainedPayloadPuncture h x).rightAct σ) := by
    have hEq := hσ x
    simpa [adjacentTwoRankZeroHeaderMap_of_rank_a
      (n := n) (a := a) (h := h) hxLowerAct hxAct,
      adjacentTwoRankZeroHeaderMap_of_rank_a
      (n := n) (a := a) (h := h) hxLower hx,
      BoolSeq.xor_rightAct] using hEq
  have hRet :
      retainedPayloadPuncture h (x.rightAct σ) =
        (retainedPayloadPuncture h x).rightAct σ :=
    (BoolSeq.xor_left_eq_iff (x.rightAct σ)
      (retainedPayloadPuncture h (x.rightAct σ))
      ((retainedPayloadPuncture h x).rightAct σ)).1 hPayloadEq
  exact rawPayload_eq_of_retainedPayload_eq_of_mem_relationStabilizer_middleZeroSet
    (n := n) (m := a) (h := h)
    (mem_relationStabilizer_middleZeroSet_a_of_mem_Sym_adjacentTwoRankZeroHeaderMap
      (n := n) (a := a) (h := h) hσ ha)
    hx hRet

theorem rank_a_succ_raw_covariant_of_mem_Sym_adjacentTwoRankZeroHeaderMap
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (adjacentTwoRankZeroHeaderMap (n := n) a h))
    (haTop : a + 2 < n)
    {x : BoolSeq n} (hx : rank x = a + 1) :
    h (x.rightAct σ) = (h x).rightAct σ := by
  have hxAct : rank (x.rightAct σ) = a + 1 := by
    rw [rank_rightAct]
    exact hx
  have hxLower : rank x ≠ a - 1 := by
    omega
  have hxA : rank x ≠ a := by
    omega
  have hxLowerAct : rank (x.rightAct σ) ≠ a - 1 := by
    omega
  have hxAAct : rank (x.rightAct σ) ≠ a := by
    omega
  have hPayloadEq :
      BoolSeq.xor (x.rightAct σ) (retainedPayloadPuncture h (x.rightAct σ)) =
        BoolSeq.xor (x.rightAct σ) ((retainedPayloadPuncture h x).rightAct σ) := by
    have hEq := hσ x
    simpa [adjacentTwoRankZeroHeaderMap_of_rank_a_succ
      (n := n) (a := a) (h := h) hxLowerAct hxAAct hxAct,
      adjacentTwoRankZeroHeaderMap_of_rank_a_succ
      (n := n) (a := a) (h := h) hxLower hxA hx,
      BoolSeq.xor_rightAct] using hEq
  have hRet :
      retainedPayloadPuncture h (x.rightAct σ) =
        (retainedPayloadPuncture h x).rightAct σ :=
    (BoolSeq.xor_left_eq_iff (x.rightAct σ)
      (retainedPayloadPuncture h (x.rightAct σ))
      ((retainedPayloadPuncture h x).rightAct σ)).1 hPayloadEq
  exact rawPayload_eq_of_retainedPayload_eq_of_mem_relationStabilizer_middleZeroSet
    (n := n) (m := a + 1) (h := h)
    (mem_relationStabilizer_middleZeroSet_a_succ_of_mem_Sym_adjacentTwoRankZeroHeaderMap
      (n := n) (a := a) (h := h) hσ haTop)
    hx hRet

/-- Two adjacent middle ranks determine the target symmetry group if raw
covariance on both ranks forces membership in `G`. -/
def AdjacentTwoRanksDetermineSymmetry
    (a : ℕ) (h : BoolSeq n → BoolSeq n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    (∀ x : BoolSeq n, rank x = a → h (x.rightAct σ) = (h x).rightAct σ) →
    (∀ x : BoolSeq n, rank x = a + 1 → h (x.rightAct σ) = (h x).rightAct σ) →
    σ ∈ G

theorem Sym_adjacentTwoRankZeroHeaderMap_eq
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h)
    (ha : 2 ≤ a) (haTop : a + 2 < n)
    (hDetermine : AdjacentTwoRanksDetermineSymmetry (n := n) a h G) :
    Sym (adjacentTwoRankZeroHeaderMap (n := n) a h) = G := by
  apply le_antisymm
  · intro σ hσ
    exact hDetermine σ
      (fun x hx =>
        rank_a_raw_covariant_of_mem_Sym_adjacentTwoRankZeroHeaderMap
          (n := n) (a := a) (h := h) hσ ha hx)
      (fun x hx =>
        rank_a_succ_raw_covariant_of_mem_Sym_adjacentTwoRankZeroHeaderMap
          (n := n) (a := a) (h := h) hσ haTop hx)
  · exact IsGMap.le_Sym <|
      adjacentTwoRankZeroHeaderMap_isGMap (n := n) (a := a) (h := h) hGh

theorem FPFRepresentable_of_adjacentTwoRankZeroHeader
    {a : ℕ} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h)
    (ha : 2 ≤ a) (haTop : a + 2 < n)
    (hDetermine : AdjacentTwoRanksDetermineSymmetry (n := n) a h G) :
    FPFRepresentable G := by
  refine ⟨adjacentTwoRankZeroHeaderMap a h, ?_, ?_⟩
  · exact Sym_adjacentTwoRankZeroHeaderMap_eq
      (n := n) (a := a) (h := h) (G := G)
      hGh ha haTop hDetermine
  · exact adjacentTwoRankZeroHeaderMap_fixedPointFree
      (n := n) (a := a) (h := h) ha haTop

end PermGroupBoolean.Q2fpf

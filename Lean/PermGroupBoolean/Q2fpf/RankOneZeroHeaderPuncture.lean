import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.ZeroHeaderPayloadPuncture
import PermGroupBoolean.Q2fpf.PartialBlockRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Rank-1 singleton row API (thin alias of the existing singleton header). -/
def singletonSeq (i : Fin n) : BoolSeq n :=
  singletonHeader i

@[simp] theorem singletonSeq_apply (i j : Fin n) :
    singletonSeq i j = decide (j = i) := rfl

@[simp] theorem singletonSeq_rightAct
    (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (singletonSeq i).rightAct σ = singletonSeq (σ⁻¹ i) := by
  simpa [singletonSeq] using singletonHeader_rightAct (n := n) i σ

@[simp] theorem singletonSeq_lambda (i : Fin n) :
    (singletonSeq i).lambda = {i} := by
  ext j
  simp [singletonSeq, singletonHeader, BoolSeq.lambda]

@[simp] theorem rank_singletonSeq (i : Fin n) :
    rank (singletonSeq i) = 1 := by
  simp [rank, singletonSeq_lambda]

theorem eq_zero_of_rank_zero {x : BoolSeq n} (hx : rank x = 0) :
    x = BoolSeq.zero := by
  have hCard : x.lambda.card = 0 := by simpa [rank] using hx
  have hEmpty : x.lambda = ∅ := Finset.card_eq_zero.mp hCard
  apply BoolSeq.ext_lambda
  simpa [hEmpty] using (BoolSeq.lambda_zero : (BoolSeq.zero : BoolSeq n).lambda = ∅).symm

theorem exists_singletonSeq_of_rank_one {x : BoolSeq n} (hx : rank x = 1) :
    ∃ i : Fin n, x = singletonSeq i := by
  have hCard : x.lambda.card = 1 := by simpa [rank] using hx
  rcases Finset.card_eq_one.mp hCard with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  apply BoolSeq.ext_lambda
  simpa [singletonSeq_lambda] using hi

theorem ne_zero_of_rank_one {x : BoolSeq n} (hx : rank x = 1) :
    x ≠ BoolSeq.zero := by
  intro hx0
  simpa [hx0, rank] using hx

/-- Points whose rank-1 singleton row is a raw zero-header row for `h`. -/
def pointZeroSet (h : BoolSeq n → BoolSeq n) : Set (Fin n) :=
  {i | h (singletonSeq i) = BoolSeq.zero}

/-- Encode a point-set in `Fin n` as a `BoolSeq n` indicator row. -/
noncomputable def pointIndicator (P : Set (Fin n)) : BoolSeq n := by
  classical
  intro i
  exact decide (i ∈ P)

@[simp] theorem pointIndicator_mem_true_iff (P : Set (Fin n)) (i : Fin n) :
    pointIndicator P i = true ↔ i ∈ P := by
  classical
  simp [pointIndicator]

@[simp] theorem pointIndicator_mem_false_iff (P : Set (Fin n)) (i : Fin n) :
    pointIndicator P i = false ↔ i ∉ P := by
  classical
  simp [pointIndicator]

/-- Nonempty and proper point zero-set (properness via nonempty complement). -/
def pointZeroSetProper (h : BoolSeq n → BoolSeq n) : Prop :=
  Set.Nonempty (pointZeroSet h) ∧ Set.Nonempty ((pointZeroSet h)ᶜ)

/-- Rank-0 pin emitted by the canonical compiler. -/
noncomputable def rankZeroPin (h : BoolSeq n → BoolSeq n) : BoolSeq n := by
  classical
  exact if pointZeroSetProper h then pointIndicator (pointZeroSet h) else BoolSeq.one

theorem pointIndicator_rightAct_eq
    {P : Set (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hP : ∀ i : Fin n, i ∈ P ↔ σ i ∈ P) :
    (pointIndicator P).rightAct σ = pointIndicator P := by
  funext i
  by_cases hi : i ∈ P
  · have hσi : σ i ∈ P := (hP i).1 hi
    simp [pointIndicator, BoolSeq.rightAct, hi, hσi]
  · have hσi : σ i ∉ P := by
      intro hσi
      exact hi ((hP i).2 hσi)
    simp [pointIndicator, BoolSeq.rightAct, hi, hσi]

theorem mem_iff_of_pointIndicator_rightAct_eq
    {P : Set (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hEq : (pointIndicator P).rightAct σ = pointIndicator P) :
    ∀ i : Fin n, i ∈ P ↔ σ i ∈ P := by
  intro i
  constructor
  · intro hi
    have hiBool : pointIndicator P i = true := (pointIndicator_mem_true_iff P i).2 hi
    have hEqi : (pointIndicator P).rightAct σ i = pointIndicator P i := congrFun hEq i
    have hσBool : pointIndicator P (σ i) = true := by
      calc
        pointIndicator P (σ i) = (pointIndicator P).rightAct σ i := by rfl
        _ = pointIndicator P i := hEqi
        _ = true := hiBool
    exact (pointIndicator_mem_true_iff P (σ i)).1 hσBool
  · intro hσi
    have hσBool : pointIndicator P (σ i) = true := (pointIndicator_mem_true_iff P (σ i)).2 hσi
    have hEqi : (pointIndicator P).rightAct σ i = pointIndicator P i := congrFun hEq i
    have hiBool : pointIndicator P i = true := by
      calc
        pointIndicator P i = (pointIndicator P).rightAct σ i := hEqi.symm
        _ = pointIndicator P (σ i) := by rfl
        _ = true := hσBool
    exact (pointIndicator_mem_true_iff P i).1 hiBool

theorem pointIndicator_ne_zero_of_nonempty
    {P : Set (Fin n)} (hP : Set.Nonempty P) :
    pointIndicator P ≠ BoolSeq.zero := by
  rcases hP with ⟨i, hi⟩
  intro hZero
  have hiBool : pointIndicator P i = true := (pointIndicator_mem_true_iff P i).2 hi
  have h0Bool : pointIndicator P i = false := by
    simpa [BoolSeq.zero] using congrFun hZero i
  rw [hiBool] at h0Bool
  cases h0Bool

theorem mem_pointZeroSet_iff_mem_image_of_isGMap
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    ∀ i : Fin n, i ∈ pointZeroSet h ↔ σ i ∈ pointZeroSet h := by
  intro i
  constructor
  · intro hi
    have hCov := hGh σ hσ (singletonSeq (σ i))
    have hRight : (h (singletonSeq (σ i))).rightAct σ = BoolSeq.zero := by
      calc
        (h (singletonSeq (σ i))).rightAct σ
            = h ((singletonSeq (σ i)).rightAct σ) := by symm; exact hCov
        _ = BoolSeq.zero := by
            simpa [pointZeroSet, singletonSeq_rightAct] using hi
    exact (rightAct_eq_zero_iff (h (singletonSeq (σ i))) σ).1 hRight
  · intro hiσ
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    have hCov := hGh σ⁻¹ hσinv (singletonSeq i)
    have hRight : (h (singletonSeq i)).rightAct σ⁻¹ = BoolSeq.zero := by
      calc
        (h (singletonSeq i)).rightAct σ⁻¹
            = h ((singletonSeq i).rightAct σ⁻¹) := by symm; exact hCov
        _ = BoolSeq.zero := by
            simpa [pointZeroSet, singletonSeq_rightAct] using hiσ
    exact (rightAct_eq_zero_iff (h (singletonSeq i)) σ⁻¹).1 hRight

theorem rankZeroPin_rightAct_of_isGMap
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    (rankZeroPin h).rightAct σ = rankZeroPin h := by
  classical
  by_cases hProper : pointZeroSetProper h
  · have hP :
      ∀ i : Fin n, i ∈ pointZeroSet h ↔ σ i ∈ pointZeroSet h :=
      mem_pointZeroSet_iff_mem_image_of_isGMap (h := h) hGh hσ
    simp [rankZeroPin, hProper, pointIndicator_rightAct_eq hP]
  · simp [rankZeroPin, hProper, one_rightAct]

theorem pointZeroSet_all_or_none_of_not_proper
    {h : BoolSeq n → BoolSeq n}
    (hProper : ¬ pointZeroSetProper h) :
    (∀ i : Fin n, i ∈ pointZeroSet h) ∨ (∀ i : Fin n, i ∉ pointZeroSet h) := by
  classical
  by_cases hNonempty : Set.Nonempty (pointZeroSet h)
  · have hCompEmpty : ¬ Set.Nonempty ((pointZeroSet h)ᶜ) := by
      intro hComp
      exact hProper ⟨hNonempty, hComp⟩
    left
    intro i
    by_contra hi
    exact hCompEmpty ⟨i, hi⟩
  · right
    intro i hi
    exact hNonempty ⟨i, hi⟩

/-- Rank-1 canonical zero-header puncture compiler. -/
noncomputable def rankOneZeroHeaderPunctureMap
    (h : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if rank x = 0 then
      rankZeroPin h
    else if rank x = 1 then
      if h x = BoolSeq.zero then BoolSeq.zero
      else BoolSeq.xor x (retainedPayloadPuncture h x)
    else
      x.complement

theorem rankOneZeroHeaderPunctureMap_of_rank_zero
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = 0) :
    rankOneZeroHeaderPunctureMap (n := n) h x = rankZeroPin h := by
  unfold rankOneZeroHeaderPunctureMap
  rw [if_pos hx]

theorem rankOneZeroHeaderPunctureMap_of_rank_zero_proper
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = 0) (hProper : pointZeroSetProper h) :
    rankOneZeroHeaderPunctureMap (n := n) h x =
      pointIndicator (pointZeroSet h) := by
  rw [rankOneZeroHeaderPunctureMap_of_rank_zero (n := n) (h := h) hx]
  simp [rankZeroPin, hProper]

theorem rankOneZeroHeaderPunctureMap_of_rank_zero_not_proper
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = 0) (hProper : ¬ pointZeroSetProper h) :
    rankOneZeroHeaderPunctureMap (n := n) h x = BoolSeq.one := by
  rw [rankOneZeroHeaderPunctureMap_of_rank_zero (n := n) (h := h) hx]
  simp [rankZeroPin, hProper]

theorem rankOneZeroHeaderPunctureMap_of_rank_one_zero
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : rank x ≠ 0) (hx1 : rank x = 1)
    (hRaw0 : h x = BoolSeq.zero) :
    rankOneZeroHeaderPunctureMap (n := n) h x = BoolSeq.zero := by
  unfold rankOneZeroHeaderPunctureMap
  rw [if_neg hx0, if_pos hx1, if_pos hRaw0]

theorem rankOneZeroHeaderPunctureMap_of_rank_one_nonzero
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : rank x ≠ 0) (hx1 : rank x = 1)
    (hRaw0 : h x ≠ BoolSeq.zero) :
    rankOneZeroHeaderPunctureMap (n := n) h x =
      BoolSeq.xor x (retainedPayloadPuncture h x) := by
  unfold rankOneZeroHeaderPunctureMap
  rw [if_neg hx0, if_pos hx1, if_neg hRaw0]

theorem rankOneZeroHeaderPunctureMap_of_other_rank
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : rank x ≠ 0) (hx1 : rank x ≠ 1) :
    rankOneZeroHeaderPunctureMap (n := n) h x = x.complement := by
  unfold rankOneZeroHeaderPunctureMap
  rw [if_neg hx0, if_neg hx1]

theorem rankZeroPin_ne_zero_of_ge_two
    {h : BoolSeq n → BoolSeq n}
    (hn : 2 ≤ n) :
    rankZeroPin (n := n) h ≠ BoolSeq.zero := by
  classical
  have hnPos : 0 < n := by omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  by_cases hProper : pointZeroSetProper h
  · have hNe : pointIndicator (pointZeroSet h) ≠ BoolSeq.zero :=
      pointIndicator_ne_zero_of_nonempty hProper.1
    simpa [rankZeroPin, hProper] using hNe
  · simp [rankZeroPin, hProper, one_ne_zero (n := n)]

theorem rankOneZeroHeaderPunctureMap_fixedPointFree
    {h : BoolSeq n → BoolSeq n}
    (hn : 2 ≤ n) :
    FixedPointFree (rankOneZeroHeaderPunctureMap (n := n) h) := by
  have hnPos : 0 < n := by omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  intro x hFix
  by_cases hx0 : rank x = 0
  · have hxZero : x = BoolSeq.zero := eq_zero_of_rank_zero hx0
    have hEval :
        rankOneZeroHeaderPunctureMap (n := n) h x = rankZeroPin h :=
      rankOneZeroHeaderPunctureMap_of_rank_zero (n := n) (h := h) hx0
    have hPin0 : rankZeroPin (n := n) h = BoolSeq.zero := by
      calc
        rankZeroPin h = rankOneZeroHeaderPunctureMap h x := hEval.symm
        _ = x := hFix
        _ = BoolSeq.zero := hxZero
    exact (rankZeroPin_ne_zero_of_ge_two (n := n) (h := h) hn) hPin0
  · by_cases hx1 : rank x = 1
    · by_cases hRaw0 : h x = BoolSeq.zero
      · have hMap0 :
          rankOneZeroHeaderPunctureMap (n := n) h x = BoolSeq.zero :=
          rankOneZeroHeaderPunctureMap_of_rank_one_zero
            (n := n) (h := h) hx0 hx1 hRaw0
        have hxEq0 : x = BoolSeq.zero := by
          calc
            x = rankOneZeroHeaderPunctureMap h x := hFix.symm
            _ = BoolSeq.zero := hMap0
        exact (ne_zero_of_rank_one hx1) hxEq0
      · have hMap :
          rankOneZeroHeaderPunctureMap (n := n) h x =
            BoolSeq.xor x (retainedPayloadPuncture h x) :=
          rankOneZeroHeaderPunctureMap_of_rank_one_nonzero
            (n := n) (h := h) hx0 hx1 hRaw0
        have hXor :
            BoolSeq.xor x (retainedPayloadPuncture h x) =
              BoolSeq.xor x BoolSeq.zero := by
          calc
            BoolSeq.xor x (retainedPayloadPuncture h x)
                = rankOneZeroHeaderPunctureMap h x := hMap.symm
            _ = x := hFix
            _ = BoolSeq.xor x BoolSeq.zero := (BoolSeq.xor_zero_right x).symm
        have hRetZero : retainedPayloadPuncture h x = BoolSeq.zero :=
          (BoolSeq.xor_left_eq_iff x (retainedPayloadPuncture h x) BoolSeq.zero).1 hXor
        have : h x = BoolSeq.zero := by
          simpa [retainedPayloadPuncture, hRaw0] using hRetZero
        exact hRaw0 this
    · have hMap :
        rankOneZeroHeaderPunctureMap (n := n) h x = x.complement :=
        rankOneZeroHeaderPunctureMap_of_other_rank (n := n) (h := h) hx0 hx1
      have hComp : x.complement = x := by
        calc
          x.complement = rankOneZeroHeaderPunctureMap h x := hMap.symm
          _ = x := hFix
      exact complement_ne_self (n := n) x hComp

theorem rankOneZeroHeaderPunctureMap_isGMap
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h) :
    IsGMap G (rankOneZeroHeaderPunctureMap (n := n) h) := by
  classical
  intro σ hσ x
  have hRank : rank (x.rightAct σ) = rank x := rank_rightAct x σ
  by_cases hx0 : rank x = 0
  · have hx0σ : rank (x.rightAct σ) = 0 := by rwa [hRank]
    calc
      rankOneZeroHeaderPunctureMap h (x.rightAct σ)
          = rankZeroPin h :=
            rankOneZeroHeaderPunctureMap_of_rank_zero (n := n) (h := h) hx0σ
      _ = (rankZeroPin h).rightAct σ := by
            symm
            exact rankZeroPin_rightAct_of_isGMap (h := h) hGh hσ
      _ = (rankOneZeroHeaderPunctureMap h x).rightAct σ := by
            rw [rankOneZeroHeaderPunctureMap_of_rank_zero (n := n) (h := h) hx0]
  · by_cases hx1 : rank x = 1
    · have hx0σ : rank (x.rightAct σ) ≠ 0 := by rwa [hRank]
      have hx1σ : rank (x.rightAct σ) = 1 := by rwa [hRank]
      have hCov : h (x.rightAct σ) = (h x).rightAct σ := hGh σ hσ x
      by_cases hRaw0 : h x = BoolSeq.zero
      · have hRaw0σ : h (x.rightAct σ) = BoolSeq.zero := by
          rw [hCov, hRaw0, zero_rightAct]
        calc
          rankOneZeroHeaderPunctureMap h (x.rightAct σ)
              = BoolSeq.zero :=
                rankOneZeroHeaderPunctureMap_of_rank_one_zero
                  (n := n) (h := h) hx0σ hx1σ hRaw0σ
          _ = BoolSeq.zero.rightAct σ := by simp
          _ = (rankOneZeroHeaderPunctureMap h x).rightAct σ := by
                rw [rankOneZeroHeaderPunctureMap_of_rank_one_zero
                  (n := n) (h := h) hx0 hx1 hRaw0]
      · have hRaw0σ : h (x.rightAct σ) ≠ BoolSeq.zero := by
          intro hZero
          have hZero' : (h x).rightAct σ = BoolSeq.zero := by
            simpa [hCov] using hZero
          exact hRaw0 ((rightAct_eq_zero_iff (h x) σ).1 hZero')
        calc
          rankOneZeroHeaderPunctureMap h (x.rightAct σ)
              = BoolSeq.xor (x.rightAct σ) (retainedPayloadPuncture h (x.rightAct σ)) :=
                rankOneZeroHeaderPunctureMap_of_rank_one_nonzero
                  (n := n) (h := h) hx0σ hx1σ hRaw0σ
          _ = BoolSeq.xor (x.rightAct σ) ((retainedPayloadPuncture h x).rightAct σ) := by
                rw [retainedPayloadPuncture_rightAct (h := h) hCov]
          _ = (BoolSeq.xor x (retainedPayloadPuncture h x)).rightAct σ := by
                symm
                exact BoolSeq.xor_rightAct x (retainedPayloadPuncture h x) σ
          _ = (rankOneZeroHeaderPunctureMap h x).rightAct σ := by
                rw [rankOneZeroHeaderPunctureMap_of_rank_one_nonzero
                  (n := n) (h := h) hx0 hx1 hRaw0]
    · have hx0σ : rank (x.rightAct σ) ≠ 0 := by rwa [hRank]
      have hx1σ : rank (x.rightAct σ) ≠ 1 := by rwa [hRank]
      calc
        rankOneZeroHeaderPunctureMap h (x.rightAct σ)
            = (x.rightAct σ).complement := by
                exact rankOneZeroHeaderPunctureMap_of_other_rank
                  (n := n) (h := h) hx0σ hx1σ
        _ = (x.complement).rightAct σ := complement_rightAct x σ
        _ = (rankOneZeroHeaderPunctureMap h x).rightAct σ := by
              rw [rankOneZeroHeaderPunctureMap_of_other_rank
                (n := n) (h := h) hx0 hx1]

theorem mem_pointZeroSet_iff_mem_image_of_mem_Sym
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (rankOneZeroHeaderPunctureMap (n := n) h)) :
    ∀ i : Fin n, i ∈ pointZeroSet h ↔ σ i ∈ pointZeroSet h := by
  classical
  by_cases hProper : pointZeroSetProper h
  · have hRank0 : rank (BoolSeq.zero : BoolSeq n) = 0 := by simp [rank]
    have hMap0 :
        rankOneZeroHeaderPunctureMap (n := n) h (BoolSeq.zero : BoolSeq n) =
          pointIndicator (pointZeroSet h) :=
      rankOneZeroHeaderPunctureMap_of_rank_zero_proper
        (n := n) (h := h) hRank0 hProper
    have hEq0 := hσ (BoolSeq.zero : BoolSeq n)
    have hPinEq :
        (pointIndicator (pointZeroSet h)).rightAct σ =
          pointIndicator (pointZeroSet h) := by
      calc
        (pointIndicator (pointZeroSet h)).rightAct σ
            = (rankOneZeroHeaderPunctureMap h (BoolSeq.zero : BoolSeq n)).rightAct σ := by
                rw [hMap0]
        _ = rankOneZeroHeaderPunctureMap h ((BoolSeq.zero : BoolSeq n).rightAct σ) := by
                simpa using hEq0.symm
        _ = pointIndicator (pointZeroSet h) := by
                simpa [hMap0, zero_rightAct]
    exact mem_iff_of_pointIndicator_rightAct_eq hPinEq
  · rcases pointZeroSet_all_or_none_of_not_proper (h := h) hProper with hAll | hNone
    · intro i
      constructor <;> intro _ <;> simp [hAll]
    · intro i
      constructor
      · intro hi
        exact False.elim (hNone i hi)
      · intro hi
        exact False.elim (hNone (σ i) hi)

/-- Every symmetry of the compiled map recovers raw rank-1 covariance for `h`
without any extra noncollision premise. -/
theorem rankOne_raw_covariant_of_mem_Sym
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (rankOneZeroHeaderPunctureMap (n := n) h)) :
    ∀ x : BoolSeq n, rank x = 1 →
      h (x.rightAct σ) = (h x).rightAct σ := by
  intro x hx
  rcases exists_singletonSeq_of_rank_one (n := n) hx with ⟨i, rfl⟩
  have hSet :
      ∀ j : Fin n, j ∈ pointZeroSet h ↔ σ j ∈ pointZeroSet h :=
    mem_pointZeroSet_iff_mem_image_of_mem_Sym (n := n) (h := h) hσ
  by_cases hi : i ∈ pointZeroSet h
  · have hiInv : σ⁻¹ i ∈ pointZeroSet h := by
      exact (hSet (σ⁻¹ i)).2 (by simpa using hi)
    have hRaw0 : h (singletonSeq i) = BoolSeq.zero := hi
    have hRaw0Act : h ((singletonSeq i).rightAct σ) = BoolSeq.zero := by
      simpa [pointZeroSet, singletonSeq_rightAct] using hiInv
    rw [hRaw0Act, hRaw0]
    simp
  · have hRaw0 : h (singletonSeq i) ≠ BoolSeq.zero := hi
    have hiInv : σ⁻¹ i ∉ pointZeroSet h := by
      intro hiInv
      exact hi (by simpa using (hSet (σ⁻¹ i)).1 hiInv)
    have hRaw0Act : h ((singletonSeq i).rightAct σ) ≠ BoolSeq.zero := by
      simpa [pointZeroSet, singletonSeq_rightAct] using hiInv
    have hRank1 : rank (singletonSeq i) = 1 := rank_singletonSeq (n := n) i
    have hRank0 : rank (singletonSeq i) ≠ 0 := by omega
    have hRank1Act : rank ((singletonSeq i).rightAct σ) = 1 := by
      rw [rank_rightAct, hRank1]
    have hRank0Act : rank ((singletonSeq i).rightAct σ) ≠ 0 := by
      rw [rank_rightAct, hRank1]
      omega
    have hEq := hσ (singletonSeq i)
    have hLeftEval :
        rankOneZeroHeaderPunctureMap h ((singletonSeq i).rightAct σ) =
          BoolSeq.xor ((singletonSeq i).rightAct σ)
            (retainedPayloadPuncture h ((singletonSeq i).rightAct σ)) :=
      rankOneZeroHeaderPunctureMap_of_rank_one_nonzero
        (n := n) (h := h) hRank0Act hRank1Act hRaw0Act
    have hRightEval :
        (rankOneZeroHeaderPunctureMap h (singletonSeq i)).rightAct σ =
          BoolSeq.xor ((singletonSeq i).rightAct σ)
            ((retainedPayloadPuncture h (singletonSeq i)).rightAct σ) := by
      calc
        (rankOneZeroHeaderPunctureMap h (singletonSeq i)).rightAct σ
            = (BoolSeq.xor (singletonSeq i) (retainedPayloadPuncture h (singletonSeq i))).rightAct σ := by
                rw [rankOneZeroHeaderPunctureMap_of_rank_one_nonzero
                  (n := n) (h := h) hRank0 hRank1 hRaw0]
        _ = BoolSeq.xor ((singletonSeq i).rightAct σ)
              ((retainedPayloadPuncture h (singletonSeq i)).rightAct σ) := by
              exact BoolSeq.xor_rightAct (singletonSeq i) (retainedPayloadPuncture h (singletonSeq i)) σ
    have hMiddleEq :
        BoolSeq.xor ((singletonSeq i).rightAct σ)
          (retainedPayloadPuncture h ((singletonSeq i).rightAct σ)) =
          BoolSeq.xor ((singletonSeq i).rightAct σ)
            ((retainedPayloadPuncture h (singletonSeq i)).rightAct σ) := by
      calc
        BoolSeq.xor ((singletonSeq i).rightAct σ)
            (retainedPayloadPuncture h ((singletonSeq i).rightAct σ))
            = rankOneZeroHeaderPunctureMap h ((singletonSeq i).rightAct σ) := hLeftEval.symm
        _ = (rankOneZeroHeaderPunctureMap h (singletonSeq i)).rightAct σ := hEq
        _ = BoolSeq.xor ((singletonSeq i).rightAct σ)
            ((retainedPayloadPuncture h (singletonSeq i)).rightAct σ) := hRightEval
    have hRet :
        retainedPayloadPuncture h ((singletonSeq i).rightAct σ) =
          (retainedPayloadPuncture h (singletonSeq i)).rightAct σ :=
      (BoolSeq.xor_left_eq_iff ((singletonSeq i).rightAct σ)
        (retainedPayloadPuncture h ((singletonSeq i).rightAct σ))
        ((retainedPayloadPuncture h (singletonSeq i)).rightAct σ)).1 hMiddleEq
    calc
      h ((singletonSeq i).rightAct σ)
          = retainedPayloadPuncture h ((singletonSeq i).rightAct σ) := by
              symm
              exact retainedPayloadPuncture_of_ne_zero hRaw0Act
      _ = (retainedPayloadPuncture h (singletonSeq i)).rightAct σ := hRet
      _ = (h (singletonSeq i)).rightAct σ := by
            rw [retainedPayloadPuncture_of_ne_zero hRaw0]

/-- Exactness premise: rank-1 raw covariance determines membership in `G`. -/
def RankOneDeterminesSymmetry
    (h : BoolSeq n → BoolSeq n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    (∀ x : BoolSeq n, rank x = 1 →
      h (x.rightAct σ) = (h x).rightAct σ) →
    σ ∈ G

theorem Sym_rankOneZeroHeaderPunctureMap_eq
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h)
    (hDetermine : RankOneDeterminesSymmetry (n := n) h G) :
    Sym (rankOneZeroHeaderPunctureMap (n := n) h) = G := by
  apply le_antisymm
  · intro σ hσ
    exact hDetermine σ
      (rankOne_raw_covariant_of_mem_Sym (n := n) (h := h) hσ)
  · exact IsGMap.le_Sym <|
      rankOneZeroHeaderPunctureMap_isGMap (n := n) (h := h) hGh

theorem FPFRepresentable_of_rankOneZeroHeaderPuncture
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 2 ≤ n)
    (hGh : IsGMap G h)
    (hDetermine : RankOneDeterminesSymmetry (n := n) h G) :
    FPFRepresentable G := by
  refine ⟨rankOneZeroHeaderPunctureMap h, ?_, ?_⟩
  · exact Sym_rankOneZeroHeaderPunctureMap_eq
      (n := n) (h := h) (G := G) hGh hDetermine
  · exact rankOneZeroHeaderPunctureMap_fixedPointFree
      (n := n) (h := h) hn

end PermGroupBoolean.Q2fpf

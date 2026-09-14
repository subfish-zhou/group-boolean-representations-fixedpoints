import PermGroupBoolean.Q2fpf.RankCooneZeroHeaderPuncture

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

private theorem xor_complement_left (x y : BoolSeq n) :
    (BoolSeq.xor x y).complement = BoolSeq.xor x.complement y := by
  funext i
  cases hxi : x i <;> cases hyi : y i <;>
    simp [BoolSeq.xor, BoolSeq.complement, hxi, hyi]

/-- The co-one zero-set, encoded by the singleton complement chart. -/
def coonePointZeroSet (h : BoolSeq n → BoolSeq n) : Set (Fin n) :=
  pointZeroSet (rankCooneConjugatedDisplacement (n := n) h)

@[simp] theorem mem_coonePointZeroSet
    {h : BoolSeq n → BoolSeq n} {i : Fin n} :
    i ∈ coonePointZeroSet (n := n) h ↔
      h ((singletonSeq i).complement) = BoolSeq.zero := by
  rfl

/-- The visible rank-`n` header extracted from the verified co-one compiler. -/
noncomputable def rankTopPin (h : BoolSeq n → BoolSeq n) : BoolSeq n :=
  (rankZeroPin (n := n) (rankCooneConjugatedDisplacement (n := n) h)).complement

@[simp] theorem singletonSeq_complement_rightAct
    (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    ((singletonSeq i).complement).rightAct σ =
      (singletonSeq (σ⁻¹ i)).complement := by
  calc
    ((singletonSeq i).complement).rightAct σ
        = ((singletonSeq i).rightAct σ).complement := by
            symm
            exact complement_rightAct (singletonSeq i) σ
    _ = (singletonSeq (σ⁻¹ i)).complement := by
          rw [singletonSeq_rightAct]

theorem exists_complement_singletonSeq_of_rank_coone
    (hn : 2 ≤ n) {x : BoolSeq n} (hx : rank x = n - 1) :
    ∃ i : Fin n, x = (singletonSeq i).complement := by
  have hxComp : rank x.complement = 1 := by
    calc
      rank x.complement = n - rank x := rank_complement (n := n) x
      _ = n - (n - 1) := by rw [hx]
      _ = 1 := by omega
  rcases exists_singletonSeq_of_rank_one (n := n) hxComp with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  simpa using congrArg BoolSeq.complement hi

/-- Transparent two-tail compiler:
rank `0/1` uses the verified rank-one compiler,
rank `n-1/n` uses the verified co-one compiler,
everything else complements. -/
noncomputable def twoTailZeroHeaderMap
    (h : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  intro x
  exact
    if hx0 : rank x = 0 then
      rankOneZeroHeaderPunctureMap (n := n) h x
    else if hx1 : rank x = 1 then
      rankOneZeroHeaderPunctureMap (n := n) h x
    else if hxCoone : rank x = n - 1 then
      rankCooneZeroHeaderPunctureMap (n := n) h x
    else if hxTop : rank x = n then
      rankCooneZeroHeaderPunctureMap (n := n) h x
    else
      x.complement

theorem twoTailZeroHeaderMap_of_rank_zero_branch
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = 0) :
    twoTailZeroHeaderMap (n := n) h x =
      rankOneZeroHeaderPunctureMap (n := n) h x := by
  have hxCard : x.lambda.card = 0 := by
    simpa [rank] using hx
  unfold twoTailZeroHeaderMap
  change
    (if x.lambda.card = 0 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = 1 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = n - 1 then rankCooneZeroHeaderPunctureMap h x
      else if x.lambda.card = n then rankCooneZeroHeaderPunctureMap h x
      else x.complement) =
      rankOneZeroHeaderPunctureMap h x
  simp [hxCard]

theorem twoTailZeroHeaderMap_of_rank_one_branch
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : rank x ≠ 0) (hx1 : rank x = 1) :
    twoTailZeroHeaderMap (n := n) h x =
      rankOneZeroHeaderPunctureMap (n := n) h x := by
  have hxCard : x.lambda.card = 1 := by
    simpa [rank] using hx1
  have hx0Card : x.lambda.card ≠ 0 := by
    simpa [rank] using hx0
  unfold twoTailZeroHeaderMap
  change
    (if x.lambda.card = 0 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = 1 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = n - 1 then rankCooneZeroHeaderPunctureMap h x
      else if x.lambda.card = n then rankCooneZeroHeaderPunctureMap h x
      else x.complement) =
      rankOneZeroHeaderPunctureMap h x
  simp [hxCard]

theorem twoTailZeroHeaderMap_of_rank_coone_branch
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : rank x ≠ 0) (hx1 : rank x ≠ 1) (hxCoone : rank x = n - 1) :
    twoTailZeroHeaderMap (n := n) h x =
      rankCooneZeroHeaderPunctureMap (n := n) h x := by
  have hxCooneCard : x.lambda.card = n - 1 := by
    simpa [rank] using hxCoone
  have hx0Card : x.lambda.card ≠ 0 := by
    simpa [rank] using hx0
  have hx1Card : x.lambda.card ≠ 1 := by
    simpa [rank] using hx1
  have hCooneNeZero : n - 1 ≠ 0 := by
    intro hEq
    exact hx0 (hxCoone.trans hEq)
  have hNeTwo : n ≠ 2 := by
    intro hEq
    exact hx1 (by
      calc
        rank x = n - 1 := hxCoone
        _ = 1 := by omega)
  unfold twoTailZeroHeaderMap
  change
    (if x.lambda.card = 0 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = 1 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = n - 1 then rankCooneZeroHeaderPunctureMap h x
      else if x.lambda.card = n then rankCooneZeroHeaderPunctureMap h x
      else x.complement) =
      rankCooneZeroHeaderPunctureMap h x
  simp [hxCooneCard, hCooneNeZero, hNeTwo]

theorem twoTailZeroHeaderMap_of_rank_top_branch
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : rank x ≠ 0) (hx1 : rank x ≠ 1)
    (hxCoone : rank x ≠ n - 1) (hxTop : rank x = n) :
    twoTailZeroHeaderMap (n := n) h x =
      rankCooneZeroHeaderPunctureMap (n := n) h x := by
  have hxTopCard : x.lambda.card = n := by
    simpa [rank] using hxTop
  have hx0Card : x.lambda.card ≠ 0 := by
    simpa [rank] using hx0
  have hx1Card : x.lambda.card ≠ 1 := by
    simpa [rank] using hx1
  have hxCooneCard : x.lambda.card ≠ n - 1 := by
    simpa [rank] using hxCoone
  have hNeZero : n ≠ 0 := by
    intro hEq
    exact hx0 (hxTop.trans hEq)
  have hNeOne : n ≠ 1 := by
    intro hEq
    exact hx1 (hxTop.trans hEq)
  unfold twoTailZeroHeaderMap
  change
    (if x.lambda.card = 0 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = 1 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = n - 1 then rankCooneZeroHeaderPunctureMap h x
      else if x.lambda.card = n then rankCooneZeroHeaderPunctureMap h x
      else x.complement) =
      rankCooneZeroHeaderPunctureMap h x
  simp [hxTopCard, hNeZero, hNeOne]

theorem twoTailZeroHeaderMap_of_other_rank
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : rank x ≠ 0) (hx1 : rank x ≠ 1)
    (hxCoone : rank x ≠ n - 1) (hxTop : rank x ≠ n) :
    twoTailZeroHeaderMap (n := n) h x = x.complement := by
  have hx0Card : x.lambda.card ≠ 0 := by
    simpa [rank] using hx0
  have hx1Card : x.lambda.card ≠ 1 := by
    simpa [rank] using hx1
  have hxCooneCard : x.lambda.card ≠ n - 1 := by
    simpa [rank] using hxCoone
  have hxTopCard : x.lambda.card ≠ n := by
    simpa [rank] using hxTop
  unfold twoTailZeroHeaderMap
  change
    (if x.lambda.card = 0 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = 1 then rankOneZeroHeaderPunctureMap h x
      else if x.lambda.card = n - 1 then rankCooneZeroHeaderPunctureMap h x
      else if x.lambda.card = n then rankCooneZeroHeaderPunctureMap h x
      else x.complement) =
      x.complement
  simp [hx0Card, hx1Card, hxCooneCard, hxTopCard]

theorem twoTailZeroHeaderMap_of_rank_zero
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = 0) :
    twoTailZeroHeaderMap (n := n) h x = rankZeroPin (n := n) h := by
  rw [twoTailZeroHeaderMap_of_rank_zero_branch (n := n) (h := h) hx]
  exact rankOneZeroHeaderPunctureMap_of_rank_zero (n := n) (h := h) hx

theorem twoTailZeroHeaderMap_of_rank_one_zero
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = 1) (hRaw0 : h x = BoolSeq.zero) :
    twoTailZeroHeaderMap (n := n) h x = BoolSeq.zero := by
  have hx0 : rank x ≠ 0 := by omega
  rw [twoTailZeroHeaderMap_of_rank_one_branch (n := n) (h := h) hx0 hx]
  exact rankOneZeroHeaderPunctureMap_of_rank_one_zero
    (n := n) (h := h) hx0 hx hRaw0

theorem twoTailZeroHeaderMap_of_rank_one_nonzero
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = 1) (hRaw0 : h x ≠ BoolSeq.zero) :
    twoTailZeroHeaderMap (n := n) h x = BoolSeq.xor x (h x) := by
  have hx0 : rank x ≠ 0 := by omega
  rw [twoTailZeroHeaderMap_of_rank_one_branch (n := n) (h := h) hx0 hx]
  rw [rankOneZeroHeaderPunctureMap_of_rank_one_nonzero
    (n := n) (h := h) hx0 hx hRaw0]
  rw [retainedPayloadPuncture_of_ne_zero hRaw0]

theorem rankCooneZeroHeaderPunctureMap_of_rank_coone_zero
    (hn : 4 ≤ n)
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = n - 1) (hRaw0 : h x = BoolSeq.zero) :
    rankCooneZeroHeaderPunctureMap (n := n) h x = BoolSeq.one := by
  have hxComp1 : rank x.complement = 1 := by
    calc
      rank x.complement = n - rank x := rank_complement (n := n) x
      _ = n - (n - 1) := by rw [hx]
      _ = 1 := by omega
  have hxComp0 : rank x.complement ≠ 0 := by omega
  have hConj0 :
      rankCooneConjugatedDisplacement (n := n) h x.complement = BoolSeq.zero := by
    simpa [rankCooneConjugatedDisplacement] using hRaw0
  unfold rankCooneZeroHeaderPunctureMap
  rw [rankOneZeroHeaderPunctureMap_of_rank_one_zero
    (n := n)
    (h := rankCooneConjugatedDisplacement (n := n) h)
    hxComp0 hxComp1 hConj0]
  simp

theorem rankCooneZeroHeaderPunctureMap_of_rank_coone_nonzero
    (hn : 4 ≤ n)
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = n - 1) (hRaw0 : h x ≠ BoolSeq.zero) :
    rankCooneZeroHeaderPunctureMap (n := n) h x = BoolSeq.xor x (h x) := by
  have hxComp1 : rank x.complement = 1 := by
    calc
      rank x.complement = n - rank x := rank_complement (n := n) x
      _ = n - (n - 1) := by rw [hx]
      _ = 1 := by omega
  have hxComp0 : rank x.complement ≠ 0 := by omega
  have hConj0 :
      rankCooneConjugatedDisplacement (n := n) h x.complement ≠ BoolSeq.zero := by
    simpa [rankCooneConjugatedDisplacement] using hRaw0
  unfold rankCooneZeroHeaderPunctureMap
  rw [rankOneZeroHeaderPunctureMap_of_rank_one_nonzero
    (n := n)
    (h := rankCooneConjugatedDisplacement (n := n) h)
    hxComp0 hxComp1 hConj0]
  rw [retainedPayloadPuncture_of_ne_zero hConj0]
  simp [rankCooneConjugatedDisplacement, xor_complement_left]

theorem rankCooneZeroHeaderPunctureMap_of_rank_top
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = n) :
    rankCooneZeroHeaderPunctureMap (n := n) h x = rankTopPin (n := n) h := by
  have hxComp0 : rank x.complement = 0 := by
    calc
      rank x.complement = n - rank x := rank_complement (n := n) x
      _ = n - n := by rw [hx]
      _ = 0 := by simp
  unfold rankCooneZeroHeaderPunctureMap rankTopPin
  rw [rankOneZeroHeaderPunctureMap_of_rank_zero
    (n := n) (h := rankCooneConjugatedDisplacement (n := n) h) hxComp0]

theorem twoTailZeroHeaderMap_of_rank_coone_zero
    (hn : 4 ≤ n)
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = n - 1) (hRaw0 : h x = BoolSeq.zero) :
    twoTailZeroHeaderMap (n := n) h x = BoolSeq.one := by
  have hx0 : rank x ≠ 0 := by omega
  have hx1 : rank x ≠ 1 := by omega
  rw [twoTailZeroHeaderMap_of_rank_coone_branch
    (n := n) (h := h) hx0 hx1 hx]
  exact rankCooneZeroHeaderPunctureMap_of_rank_coone_zero
    (n := n) hn hx hRaw0

theorem twoTailZeroHeaderMap_of_rank_coone_nonzero
    (hn : 4 ≤ n)
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = n - 1) (hRaw0 : h x ≠ BoolSeq.zero) :
    twoTailZeroHeaderMap (n := n) h x = BoolSeq.xor x (h x) := by
  have hx0 : rank x ≠ 0 := by omega
  have hx1 : rank x ≠ 1 := by omega
  rw [twoTailZeroHeaderMap_of_rank_coone_branch
    (n := n) (h := h) hx0 hx1 hx]
  exact rankCooneZeroHeaderPunctureMap_of_rank_coone_nonzero
    (n := n) hn hx hRaw0

theorem twoTailZeroHeaderMap_of_rank_top
    (hn : 4 ≤ n)
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = n) :
    twoTailZeroHeaderMap (n := n) h x = rankTopPin (n := n) h := by
  have hx0 : rank x ≠ 0 := by omega
  have hx1 : rank x ≠ 1 := by omega
  have hxCoone : rank x ≠ n - 1 := by omega
  rw [twoTailZeroHeaderMap_of_rank_top_branch
    (n := n) (h := h) hx0 hx1 hxCoone hx]
  exact rankCooneZeroHeaderPunctureMap_of_rank_top (n := n) (h := h) hx

theorem twoTailZeroHeaderMap_fixedPointFree
    {h : BoolSeq n → BoolSeq n}
    (hn : 2 ≤ n) :
    FixedPointFree (twoTailZeroHeaderMap (n := n) h) := by
  have hnPos : 0 < n := by omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  have hRankOneFpf :
      FixedPointFree (rankOneZeroHeaderPunctureMap (n := n) h) :=
    rankOneZeroHeaderPunctureMap_fixedPointFree (n := n) (h := h) hn
  have hRankCooneFpf :
      FixedPointFree (rankCooneZeroHeaderPunctureMap (n := n) h) :=
    rankCooneZeroHeaderPunctureMap_fixedPointFree (n := n) (h := h) hn
  intro x hFix
  by_cases hx0 : rank x = 0
  · have hMap :
        twoTailZeroHeaderMap (n := n) h x =
          rankOneZeroHeaderPunctureMap (n := n) h x :=
      twoTailZeroHeaderMap_of_rank_zero_branch (n := n) (h := h) hx0
    exact hRankOneFpf x (by simpa [hMap] using hFix)
  · by_cases hx1 : rank x = 1
    · have hMap :
          twoTailZeroHeaderMap (n := n) h x =
            rankOneZeroHeaderPunctureMap (n := n) h x :=
        twoTailZeroHeaderMap_of_rank_one_branch (n := n) (h := h) hx0 hx1
      exact hRankOneFpf x (by simpa [hMap] using hFix)
    · by_cases hxCoone : rank x = n - 1
      · have hMap :
            twoTailZeroHeaderMap (n := n) h x =
              rankCooneZeroHeaderPunctureMap (n := n) h x :=
          twoTailZeroHeaderMap_of_rank_coone_branch
            (n := n) (h := h) hx0 hx1 hxCoone
        exact hRankCooneFpf x (by simpa [hMap] using hFix)
      · by_cases hxTop : rank x = n
        · have hMap :
              twoTailZeroHeaderMap (n := n) h x =
                rankCooneZeroHeaderPunctureMap (n := n) h x :=
            twoTailZeroHeaderMap_of_rank_top_branch
              (n := n) (h := h) hx0 hx1 hxCoone hxTop
          exact hRankCooneFpf x (by simpa [hMap] using hFix)
        · have hMap :
              twoTailZeroHeaderMap (n := n) h x = x.complement :=
            twoTailZeroHeaderMap_of_other_rank
              (n := n) (h := h) hx0 hx1 hxCoone hxTop
          exact complement_ne_self (n := n) x (by simpa [hMap] using hFix)

theorem twoTailZeroHeaderMap_isGMap
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h) :
    IsGMap G (twoTailZeroHeaderMap (n := n) h) := by
  have hRankOneG :
      IsGMap G (rankOneZeroHeaderPunctureMap (n := n) h) :=
    rankOneZeroHeaderPunctureMap_isGMap (n := n) (h := h) hGh
  have hRankCooneG :
      IsGMap G (rankCooneZeroHeaderPunctureMap (n := n) h) :=
    rankCooneZeroHeaderPunctureMap_isGMap (n := n) (h := h) hGh
  intro σ hσ x
  have hRank : rank (x.rightAct σ) = rank x := rank_rightAct x σ
  by_cases hx0 : rank x = 0
  · have hx0Act : rank (x.rightAct σ) = 0 := by rwa [hRank]
    calc
      twoTailZeroHeaderMap h (x.rightAct σ)
          = rankOneZeroHeaderPunctureMap h (x.rightAct σ) :=
            twoTailZeroHeaderMap_of_rank_zero_branch
              (n := n) (h := h) hx0Act
      _ = (rankOneZeroHeaderPunctureMap h x).rightAct σ := hRankOneG σ hσ x
      _ = (twoTailZeroHeaderMap h x).rightAct σ := by
            rw [twoTailZeroHeaderMap_of_rank_zero_branch
              (n := n) (h := h) hx0]
  · by_cases hx1 : rank x = 1
    · have hx0Act : rank (x.rightAct σ) ≠ 0 := by rwa [hRank]
      have hx1Act : rank (x.rightAct σ) = 1 := by rwa [hRank]
      calc
        twoTailZeroHeaderMap h (x.rightAct σ)
            = rankOneZeroHeaderPunctureMap h (x.rightAct σ) :=
              twoTailZeroHeaderMap_of_rank_one_branch
                (n := n) (h := h) hx0Act hx1Act
        _ = (rankOneZeroHeaderPunctureMap h x).rightAct σ := hRankOneG σ hσ x
        _ = (twoTailZeroHeaderMap h x).rightAct σ := by
              rw [twoTailZeroHeaderMap_of_rank_one_branch
                (n := n) (h := h) hx0 hx1]
    · by_cases hxCoone : rank x = n - 1
      · have hx0Act : rank (x.rightAct σ) ≠ 0 := by rwa [hRank]
        have hx1Act : rank (x.rightAct σ) ≠ 1 := by rwa [hRank]
        have hxCooneAct : rank (x.rightAct σ) = n - 1 := by rwa [hRank]
        calc
          twoTailZeroHeaderMap h (x.rightAct σ)
              = rankCooneZeroHeaderPunctureMap h (x.rightAct σ) :=
                twoTailZeroHeaderMap_of_rank_coone_branch
                  (n := n) (h := h) hx0Act hx1Act hxCooneAct
          _ = (rankCooneZeroHeaderPunctureMap h x).rightAct σ := hRankCooneG σ hσ x
          _ = (twoTailZeroHeaderMap h x).rightAct σ := by
                rw [twoTailZeroHeaderMap_of_rank_coone_branch
                  (n := n) (h := h) hx0 hx1 hxCoone]
      · by_cases hxTop : rank x = n
        · have hx0Act : rank (x.rightAct σ) ≠ 0 := by rwa [hRank]
          have hx1Act : rank (x.rightAct σ) ≠ 1 := by rwa [hRank]
          have hxCooneAct : rank (x.rightAct σ) ≠ n - 1 := by rwa [hRank]
          have hxTopAct : rank (x.rightAct σ) = n := by rwa [hRank]
          calc
            twoTailZeroHeaderMap h (x.rightAct σ)
                = rankCooneZeroHeaderPunctureMap h (x.rightAct σ) :=
                  twoTailZeroHeaderMap_of_rank_top_branch
                    (n := n) (h := h) hx0Act hx1Act hxCooneAct hxTopAct
            _ = (rankCooneZeroHeaderPunctureMap h x).rightAct σ := hRankCooneG σ hσ x
            _ = (twoTailZeroHeaderMap h x).rightAct σ := by
                  rw [twoTailZeroHeaderMap_of_rank_top_branch
                    (n := n) (h := h) hx0 hx1 hxCoone hxTop]
        · calc
            twoTailZeroHeaderMap h (x.rightAct σ)
                = (x.rightAct σ).complement := by
                    exact twoTailZeroHeaderMap_of_other_rank
                      (n := n) (h := h) (by rwa [hRank]) (by rwa [hRank])
                      (by rwa [hRank]) (by rwa [hRank])
            _ = (x.complement).rightAct σ := complement_rightAct x σ
            _ = (twoTailZeroHeaderMap h x).rightAct σ := by
                  rw [twoTailZeroHeaderMap_of_other_rank
                    (n := n) (h := h) hx0 hx1 hxCoone hxTop]

theorem mem_pointZeroSet_iff_mem_image_of_mem_Sym_twoTailZeroHeaderMap
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (twoTailZeroHeaderMap (n := n) h)) :
    ∀ i : Fin n, i ∈ pointZeroSet h ↔ σ i ∈ pointZeroSet h := by
  classical
  by_cases hProper : pointZeroSetProper h
  · have hRank0 : rank (BoolSeq.zero : BoolSeq n) = 0 := by simp [rank]
    have hMap0 :
        twoTailZeroHeaderMap (n := n) h (BoolSeq.zero : BoolSeq n) =
          pointIndicator (pointZeroSet h) := by
      rw [twoTailZeroHeaderMap_of_rank_zero (n := n) (h := h) hRank0]
      simp [rankZeroPin, hProper]
    have hPinEq :
        (pointIndicator (pointZeroSet h)).rightAct σ =
          pointIndicator (pointZeroSet h) := by
      calc
        (pointIndicator (pointZeroSet h)).rightAct σ
            = (twoTailZeroHeaderMap h (BoolSeq.zero : BoolSeq n)).rightAct σ := by
                rw [hMap0]
        _ = twoTailZeroHeaderMap h ((BoolSeq.zero : BoolSeq n).rightAct σ) := by
                simpa using (hσ (BoolSeq.zero : BoolSeq n)).symm
        _ = pointIndicator (pointZeroSet h) := by
                simpa [zero_rightAct] using hMap0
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

theorem mem_coonePointZeroSet_iff_mem_image_of_mem_Sym_twoTailZeroHeaderMap
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hn : 4 ≤ n)
    (hσ : σ ∈ Sym (twoTailZeroHeaderMap (n := n) h)) :
    ∀ i : Fin n, i ∈ coonePointZeroSet (n := n) h ↔ σ i ∈ coonePointZeroSet (n := n) h := by
  classical
  let g : BoolSeq n → BoolSeq n := rankCooneConjugatedDisplacement (n := n) h
  by_cases hProper : pointZeroSetProper g
  · have hRankTop : rank (BoolSeq.one : BoolSeq n) = n := by simp [rank]
    have hMapTop :
        twoTailZeroHeaderMap (n := n) h (BoolSeq.one : BoolSeq n) =
          (pointIndicator (pointZeroSet g)).complement := by
      rw [twoTailZeroHeaderMap_of_rank_top (n := n) (h := h) hn hRankTop]
      simp [rankTopPin, g, rankZeroPin, hProper]
    have hTopEq :
        ((pointIndicator (pointZeroSet g)).complement).rightAct σ =
          (pointIndicator (pointZeroSet g)).complement := by
      calc
        ((pointIndicator (pointZeroSet g)).complement).rightAct σ
            = (twoTailZeroHeaderMap h (BoolSeq.one : BoolSeq n)).rightAct σ := by
                rw [hMapTop]
        _ = twoTailZeroHeaderMap h (BoolSeq.one : BoolSeq n) := by
              simpa [one_rightAct] using (hσ (BoolSeq.one : BoolSeq n)).symm
        _ = (pointIndicator (pointZeroSet g)).complement := hMapTop
    have hPinEq' :
        pointIndicator (pointZeroSet g) =
          (pointIndicator (pointZeroSet g)).rightAct σ := by
      have hComp := congrArg BoolSeq.complement hTopEq
      simpa [complement_rightAct] using hComp.symm
    exact mem_iff_of_pointIndicator_rightAct_eq hPinEq'.symm
  · rcases pointZeroSet_all_or_none_of_not_proper (h := g) hProper with hAll | hNone
    · intro i
      constructor <;> intro _ <;> simp [coonePointZeroSet, g, hAll]
    · intro i
      constructor
      · intro hi
        exact False.elim (hNone i (by simpa [coonePointZeroSet, g] using hi))
      · intro hi
        exact False.elim (hNone (σ i) (by simpa [coonePointZeroSet, g] using hi))

theorem rankOne_raw_covariant_of_mem_Sym_twoTailZeroHeaderMap
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (twoTailZeroHeaderMap (n := n) h)) :
    ∀ x : BoolSeq n, rank x = 1 →
      h (x.rightAct σ) = (h x).rightAct σ := by
  intro x hx
  rcases exists_singletonSeq_of_rank_one (n := n) hx with ⟨i, rfl⟩
  have hSet :
      ∀ j : Fin n, j ∈ pointZeroSet h ↔ σ j ∈ pointZeroSet h :=
    mem_pointZeroSet_iff_mem_image_of_mem_Sym_twoTailZeroHeaderMap
      (n := n) (h := h) hσ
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
    have hRank1Act : rank ((singletonSeq i).rightAct σ) = 1 := by
      rw [rank_rightAct, hRank1]
    have hEq := hσ (singletonSeq i)
    have hLeftEval :
        twoTailZeroHeaderMap h ((singletonSeq i).rightAct σ) =
          BoolSeq.xor ((singletonSeq i).rightAct σ)
            (h ((singletonSeq i).rightAct σ)) :=
      twoTailZeroHeaderMap_of_rank_one_nonzero
        (n := n) (h := h) hRank1Act hRaw0Act
    have hRightEval :
        (twoTailZeroHeaderMap h (singletonSeq i)).rightAct σ =
          BoolSeq.xor ((singletonSeq i).rightAct σ)
            ((h (singletonSeq i)).rightAct σ) := by
      calc
        (twoTailZeroHeaderMap h (singletonSeq i)).rightAct σ
            = (BoolSeq.xor (singletonSeq i) (h (singletonSeq i))).rightAct σ := by
                rw [twoTailZeroHeaderMap_of_rank_one_nonzero
                  (n := n) (h := h) hRank1 hRaw0]
        _ = BoolSeq.xor ((singletonSeq i).rightAct σ)
              ((h (singletonSeq i)).rightAct σ) := by
              exact BoolSeq.xor_rightAct (singletonSeq i) (h (singletonSeq i)) σ
    have hPayloadEq :
        BoolSeq.xor ((singletonSeq i).rightAct σ)
          (h ((singletonSeq i).rightAct σ)) =
          BoolSeq.xor ((singletonSeq i).rightAct σ)
            ((h (singletonSeq i)).rightAct σ) := by
      calc
        BoolSeq.xor ((singletonSeq i).rightAct σ)
            (h ((singletonSeq i).rightAct σ))
            = twoTailZeroHeaderMap h ((singletonSeq i).rightAct σ) := hLeftEval.symm
        _ = (twoTailZeroHeaderMap h (singletonSeq i)).rightAct σ := hEq
        _ = BoolSeq.xor ((singletonSeq i).rightAct σ)
            ((h (singletonSeq i)).rightAct σ) := hRightEval
    exact (BoolSeq.xor_left_eq_iff ((singletonSeq i).rightAct σ)
      (h ((singletonSeq i).rightAct σ))
      ((h (singletonSeq i)).rightAct σ)).1 hPayloadEq

theorem rankCoone_raw_covariant_of_mem_Sym_twoTailZeroHeaderMap
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hn : 4 ≤ n)
    (hσ : σ ∈ Sym (twoTailZeroHeaderMap (n := n) h)) :
    ∀ x : BoolSeq n, rank x = n - 1 →
      h (x.rightAct σ) = (h x).rightAct σ := by
  intro x hx
  have hn2 : 2 ≤ n := by omega
  rcases exists_complement_singletonSeq_of_rank_coone
      (n := n) hn2 hx with ⟨i, rfl⟩
  have hSet :
      ∀ j : Fin n, j ∈ coonePointZeroSet (n := n) h ↔
        σ j ∈ coonePointZeroSet (n := n) h :=
    mem_coonePointZeroSet_iff_mem_image_of_mem_Sym_twoTailZeroHeaderMap
      (n := n) (h := h) hn hσ
  by_cases hi : i ∈ coonePointZeroSet (n := n) h
  · have hiInv : σ⁻¹ i ∈ coonePointZeroSet (n := n) h := by
      exact (hSet (σ⁻¹ i)).2 (by simpa using hi)
    have hRaw0 : h ((singletonSeq i).complement) = BoolSeq.zero := by
      simpa using hi
    have hRaw0Act :
        h (((singletonSeq i).complement).rightAct σ) = BoolSeq.zero := by
      simpa [singletonSeq_complement_rightAct] using hiInv
    rw [hRaw0Act, hRaw0]
    simp
  · have hRaw0 : h ((singletonSeq i).complement) ≠ BoolSeq.zero := by
      simpa using hi
    have hiInv : σ⁻¹ i ∉ coonePointZeroSet (n := n) h := by
      intro hiInv
      exact hi (by simpa using (hSet (σ⁻¹ i)).1 hiInv)
    have hRaw0Act :
        h (((singletonSeq i).complement).rightAct σ) ≠ BoolSeq.zero := by
      simpa [singletonSeq_complement_rightAct] using hiInv
    have hRankCoone : rank ((singletonSeq i).complement) = n - 1 := by
      simpa using hx
    have hRankCooneAct :
        rank (((singletonSeq i).complement).rightAct σ) = n - 1 := by
      rw [rank_rightAct, hRankCoone]
    have hEq := hσ ((singletonSeq i).complement)
    have hLeftEval :
        twoTailZeroHeaderMap h (((singletonSeq i).complement).rightAct σ) =
          BoolSeq.xor (((singletonSeq i).complement).rightAct σ)
            (h (((singletonSeq i).complement).rightAct σ)) :=
      twoTailZeroHeaderMap_of_rank_coone_nonzero
        (n := n) (h := h) hn hRankCooneAct hRaw0Act
    have hRightEval :
        (twoTailZeroHeaderMap h ((singletonSeq i).complement)).rightAct σ =
          BoolSeq.xor (((singletonSeq i).complement).rightAct σ)
            ((h ((singletonSeq i).complement)).rightAct σ) := by
      calc
        (twoTailZeroHeaderMap h ((singletonSeq i).complement)).rightAct σ
            = (BoolSeq.xor ((singletonSeq i).complement)
                (h ((singletonSeq i).complement))).rightAct σ := by
                rw [twoTailZeroHeaderMap_of_rank_coone_nonzero
                  (n := n) (h := h) hn hRankCoone hRaw0]
        _ = BoolSeq.xor (((singletonSeq i).complement).rightAct σ)
              ((h ((singletonSeq i).complement)).rightAct σ) := by
              exact BoolSeq.xor_rightAct
                ((singletonSeq i).complement) (h ((singletonSeq i).complement)) σ
    have hPayloadEq :
        BoolSeq.xor (((singletonSeq i).complement).rightAct σ)
          (h (((singletonSeq i).complement).rightAct σ)) =
          BoolSeq.xor (((singletonSeq i).complement).rightAct σ)
            ((h ((singletonSeq i).complement)).rightAct σ) := by
      calc
        BoolSeq.xor (((singletonSeq i).complement).rightAct σ)
            (h (((singletonSeq i).complement).rightAct σ))
            = twoTailZeroHeaderMap h (((singletonSeq i).complement).rightAct σ) := hLeftEval.symm
        _ = (twoTailZeroHeaderMap h ((singletonSeq i).complement)).rightAct σ := hEq
        _ = BoolSeq.xor (((singletonSeq i).complement).rightAct σ)
            ((h ((singletonSeq i).complement)).rightAct σ) := hRightEval
    exact (BoolSeq.xor_left_eq_iff (((singletonSeq i).complement).rightAct σ)
      (h (((singletonSeq i).complement).rightAct σ))
      ((h ((singletonSeq i).complement)).rightAct σ)).1 hPayloadEq

/-- Honest exactness interface for the two-tail compiler:
rank-1 and rank-`n-1` raw covariance together force membership in `G`. -/
def TwoTailDeterminesSymmetry
    (h : BoolSeq n → BoolSeq n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    (∀ x : BoolSeq n, rank x = 1 →
      h (x.rightAct σ) = (h x).rightAct σ) →
    (∀ x : BoolSeq n, rank x = n - 1 →
      h (x.rightAct σ) = (h x).rightAct σ) →
    σ ∈ G

theorem Sym_twoTailZeroHeaderMap_eq
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 4 ≤ n)
    (hGh : IsGMap G h)
    (hDetermine : TwoTailDeterminesSymmetry (n := n) h G) :
    Sym (twoTailZeroHeaderMap (n := n) h) = G := by
  apply le_antisymm
  · intro σ hσ
    exact hDetermine σ
      (rankOne_raw_covariant_of_mem_Sym_twoTailZeroHeaderMap
        (n := n) (h := h) (σ := σ) hσ)
      (rankCoone_raw_covariant_of_mem_Sym_twoTailZeroHeaderMap
        (n := n) (h := h) (σ := σ) hn hσ)
  · exact IsGMap.le_Sym <|
      twoTailZeroHeaderMap_isGMap (n := n) (h := h) hGh

theorem FPFRepresentable_of_twoTailZeroHeader
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 4 ≤ n)
    (hGh : IsGMap G h)
    (hDetermine : TwoTailDeterminesSymmetry (n := n) h G) :
    FPFRepresentable G := by
  refine ⟨twoTailZeroHeaderMap h, ?_, ?_⟩
  · exact Sym_twoTailZeroHeaderMap_eq
      (n := n) (h := h) (G := G) hn hGh hDetermine
  · exact twoTailZeroHeaderMap_fixedPointFree
      (n := n) (h := h) (by omega)

end PermGroupBoolean.Q2fpf

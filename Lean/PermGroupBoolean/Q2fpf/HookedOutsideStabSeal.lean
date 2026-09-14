import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.GroundOrbitPreservation
import PermGroupBoolean.Q2fpf.RankOneZeroHeaderPuncture
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Lean/minimal block data for the hooked outside-stabilizer seal. -/
structure HookedOutsideStabSealData (G : Subgroup (Equiv.Perm (Fin n))) where
  m : ℕ
  blockIndex : Fin n → Fin m
  block_nonempty : ∀ b : Fin m, ∃ i : Fin n, blockIndex i = b
  block_stable : ∀ σ ∈ G, ∀ i, blockIndex (σ i) = blockIndex i
  blockPreserving_mem_outsideStab :
    ∀ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, blockIndex (σ i) = blockIndex i) →
      σ ∈ outsideStab G

namespace HookedOutsideStabSealData

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- Bundled endpoint for an exact outside-stabilizer representative. -/
structure HookedOutsideStabSealEndpoint
    (G : Subgroup (Equiv.Perm (Fin n))) where
  map : BoolSeq n → BoolSeq n
  fixedPointFree : FixedPointFree map
  isGMap : IsGMap G map
  symm_le_outsideStab : Sym map ≤ outsideStab G
  symm_eq_outsideStab : Sym map = outsideStab G

theorem complement_isGMap
    (G : Subgroup (Equiv.Perm (Fin n))) :
    IsGMap G (fun x : BoolSeq n => x.complement) := by
  intro σ hσ x
  exact complement_rightAct x σ

noncomputable def rep
    (d : HookedOutsideStabSealData (n := n) G) (b : Fin d.m) : Fin n :=
  Classical.choose (d.block_nonempty b)

theorem blockIndex_rep
    (d : HookedOutsideStabSealData (n := n) G) (b : Fin d.m) :
    d.blockIndex (d.rep b) = b :=
  Classical.choose_spec (d.block_nonempty b)

section TwoOrMoreBlocks

variable (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m)

noncomputable def zeroBlock : Fin d.m := ⟨0, by omega⟩
noncomputable def oneBlock : Fin d.m := ⟨1, by omega⟩

@[simp] theorem zeroBlock_val : (d.zeroBlock hm).val = 0 := rfl
@[simp] theorem oneBlock_val : (d.oneBlock hm).val = 1 := rfl

theorem oneBlock_ne_zeroBlock : d.oneBlock hm ≠ d.zeroBlock hm := by
  intro h
  have hVal : (1 : ℕ) = 0 := by
    simpa [oneBlock, zeroBlock] using congrArg Fin.val h
  omega

@[simp] theorem eq_zeroBlock_iff_val_eq_zero (b : Fin d.m) :
    b = d.zeroBlock hm ↔ b.val = 0 := by
  constructor
  · intro h
    simpa [h]
  · intro h
    apply Fin.ext
    simpa [zeroBlock] using h

@[simp] theorem eq_oneBlock_iff_val_eq_one (b : Fin d.m) :
    b = d.oneBlock hm ↔ b.val = 1 := by
  constructor
  · intro h
    simpa [h]
  · intro h
    apply Fin.ext
    simpa [oneBlock] using h

theorem neZero_of_two_blocks
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m) :
    NeZero n := by
  rcases d.block_nonempty (d.zeroBlock hm) with ⟨i, _⟩
  exact ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

/-- The hooked block code family:
`0 ↦ 1_{block 1}` and `b>0 ↦ 1_{blockIndex ≤ b}`. -/
noncomputable def hookedCode (b : Fin d.m) : BoolSeq n := by
  classical
  intro j
  exact
    if hb : b = d.zeroBlock hm then
      decide (d.blockIndex j = d.oneBlock hm)
    else
      decide (d.blockIndex j ≤ b)

@[simp] theorem hookedCode_zero_apply (j : Fin n) :
    d.hookedCode hm (d.zeroBlock hm) j =
      decide (d.blockIndex j = d.oneBlock hm) := by
  unfold hookedCode
  simp

theorem hookedCode_apply_of_ne_zero
    {b : Fin d.m} (hb : b ≠ d.zeroBlock hm) (j : Fin n) :
    d.hookedCode hm b j = decide (d.blockIndex j ≤ b) := by
  unfold hookedCode
  simp [hb]

theorem hookedCode_lambda_subset_of_le
    {a b : Fin d.m} (hab : a ≤ b) :
    (d.hookedCode hm a).lambda ⊆ (d.hookedCode hm b).lambda := by
  intro j hj
  have hEvalA : d.hookedCode hm a j = true := (BoolSeq.mem_lambda _ _).1 hj
  by_cases ha0 : a = d.zeroBlock hm
  · by_cases hb0 : b = d.zeroBlock hm
    · simpa [ha0, hb0] using hj
    · have hbPos : 0 < b.val := by
        have hbNe : b.val ≠ 0 := by
          intro h0
          exact hb0 ((d.eq_zeroBlock_iff_val_eq_zero hm b).2 h0)
        omega
      have hBlockOne : d.blockIndex j = d.oneBlock hm := by
        simpa [ha0, d.hookedCode_zero_apply hm j] using hEvalA
      have hLe : d.oneBlock hm ≤ b := by
        have hLeVal : 1 ≤ b.val := by omega
        simpa [oneBlock] using hLeVal
      exact (BoolSeq.mem_lambda _ _).2 <| by
        simpa [d.hookedCode_apply_of_ne_zero hm hb0 j, hBlockOne] using
          (decide_eq_true hLe)
  · have hLeA : d.blockIndex j ≤ a := by
      simpa [d.hookedCode_apply_of_ne_zero hm ha0 j] using hEvalA
    by_cases hb0 : b = d.zeroBlock hm
    · exfalso
      have hAB : a ≤ d.zeroBlock hm := by simpa [hb0] using hab
      have haValLe0 : a.val ≤ 0 := by
        change a.val ≤ (d.zeroBlock hm).val
        exact hAB
      have haEq : a = d.zeroBlock hm := by
        have haVal : a.val = 0 := by omega
        exact (d.eq_zeroBlock_iff_val_eq_zero hm a).2 haVal
      exact ha0 haEq
    · exact (BoolSeq.mem_lambda _ _).2 <| by
        simpa [d.hookedCode_apply_of_ne_zero hm hb0 j] using
          (decide_eq_true (le_trans hLeA hab))

theorem hookedCode_card_lt_of_lt
    {a b : Fin d.m} (hab : a < b) :
    rank (d.hookedCode hm a) < rank (d.hookedCode hm b) := by
  classical
  have hsubset :
      (d.hookedCode hm a).lambda ⊆ (d.hookedCode hm b).lambda :=
    d.hookedCode_lambda_subset_of_le hm (Nat.le_of_lt hab)
  by_cases ha0 : a = d.zeroBlock hm
  · let w : Fin n := d.rep (d.zeroBlock hm)
    have hzero_lt : d.zeroBlock hm < b := by
      simpa [ha0] using hab
    have hb0 : b ≠ d.zeroBlock hm := by
      intro hb0
      rw [hb0] at hzero_lt
      exact Nat.lt_irrefl _ hzero_lt
    have hwMem : w ∈ (d.hookedCode hm b).lambda := by
      apply (BoolSeq.mem_lambda _ _).2
      have hLe : d.blockIndex w ≤ b := by
        have hZeroLe : d.zeroBlock hm ≤ b := le_of_lt hzero_lt
        simpa [w, d.blockIndex_rep (d.zeroBlock hm)] using hZeroLe
      simpa [w, d.hookedCode_apply_of_ne_zero hm hb0 w] using (decide_eq_true hLe)
    have hwNotMem : w ∉ (d.hookedCode hm a).lambda := by
      intro hw
      have hTrue : d.hookedCode hm a w = true := (BoolSeq.mem_lambda _ _).1 hw
      have hFalse : d.hookedCode hm a w = false := by
        have hNe : d.blockIndex w ≠ d.oneBlock hm := by
          intro hEq
          exact d.oneBlock_ne_zeroBlock hm (by
            simpa [w, d.blockIndex_rep (d.zeroBlock hm)] using hEq.symm)
        simpa [ha0, w, d.hookedCode_zero_apply hm w, hNe]
      rw [hFalse] at hTrue
      cases hTrue
    have hssub :
        (d.hookedCode hm a).lambda ⊂ (d.hookedCode hm b).lambda :=
      (Finset.ssubset_iff_of_subset hsubset).2 ⟨w, hwMem, hwNotMem⟩
    simpa [rank] using Finset.card_lt_card hssub
  · let w : Fin n := d.rep b
    have hb0 : b ≠ d.zeroBlock hm := by
      intro hb0
      have hlt0 : a < d.zeroBlock hm := by simpa [hb0] using hab
      have hlt0Val : a.val < 0 := by
        change a.val < (d.zeroBlock hm).val at hlt0
        simpa [zeroBlock] using hlt0
      omega
    have hwMem : w ∈ (d.hookedCode hm b).lambda := by
      apply (BoolSeq.mem_lambda _ _).2
      have hEval : d.hookedCode hm b w = decide (d.blockIndex w ≤ b) := by
        simpa using d.hookedCode_apply_of_ne_zero hm hb0 w
      have hLe : d.blockIndex w ≤ b := by simpa [w, d.blockIndex_rep b]
      simpa [hEval] using (decide_eq_true hLe)
    have hwNotMem : w ∉ (d.hookedCode hm a).lambda := by
      intro hw
      have hTrue : d.hookedCode hm a w = true := (BoolSeq.mem_lambda _ _).1 hw
      have hFalse : d.hookedCode hm a w = false := by
        have hNotLe : ¬ d.blockIndex w ≤ a := by
          simpa [w, d.blockIndex_rep b] using (not_le_of_gt hab)
        simpa [d.hookedCode_apply_of_ne_zero hm ha0 w, hNotLe]
      rw [hFalse] at hTrue
      cases hTrue
    have hssub :
        (d.hookedCode hm a).lambda ⊂ (d.hookedCode hm b).lambda :=
      (Finset.ssubset_iff_of_subset hsubset).2 ⟨w, hwMem, hwNotMem⟩
    simpa [rank] using Finset.card_lt_card hssub

theorem hookedCode_index_eq_of_rank_eq
    {a b : Fin d.m}
    (hRank : rank (d.hookedCode hm a) = rank (d.hookedCode hm b)) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hlt := d.hookedCode_card_lt_of_lt hm hab
    rw [hRank] at hlt
    exact Nat.lt_irrefl _ hlt
  · have hlt := d.hookedCode_card_lt_of_lt hm hba
    rw [hRank] at hlt
    exact Nat.lt_irrefl _ hlt

theorem hookedCode_injective :
    Function.Injective (d.hookedCode hm) := by
  intro a b hEq
  exact d.hookedCode_index_eq_of_rank_eq hm (by simpa [hEq])

/-- The rank-1 displacement assigned to the block containing `i`. -/
noncomputable def rankOneDisplacement (i : Fin n) : BoolSeq n :=
  d.hookedCode hm (d.blockIndex i)

theorem hookedCode_rightAct_of_mem
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (b : Fin d.m) :
    (d.hookedCode hm b).rightAct σ = d.hookedCode hm b := by
  funext j
  by_cases hb : b = d.zeroBlock hm
  · have hBlock : d.blockIndex (σ j) = d.blockIndex j := d.block_stable σ hσ j
    simp [d.hookedCode_zero_apply hm, hb, BoolSeq.rightAct_apply, hBlock]
  · have hBlock : d.blockIndex (σ j) = d.blockIndex j := d.block_stable σ hσ j
    simp [d.hookedCode_apply_of_ne_zero hm hb, BoolSeq.rightAct_apply, hBlock]

theorem hookedCode_mem_fullyFixed (b : Fin d.m) :
    d.hookedCode hm b ∈ fullyFixed G := by
  intro σ hσ
  exact d.hookedCode_rightAct_of_mem hm hσ b

theorem hookedCode_rightAct_of_mem_outsideStab
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) (b : Fin d.m) :
    (d.hookedCode hm b).rightAct σ = d.hookedCode hm b :=
  hσ _ (d.hookedCode_mem_fullyFixed hm b)

theorem rankOneDisplacement_ne_singleton (i : Fin n) :
    d.rankOneDisplacement hm i ≠ singletonSeq i := by
  by_cases hi0 : d.blockIndex i = d.zeroBlock hm
  · intro hEq
    have hAtI := congrFun hEq i
    have hFalse : d.rankOneDisplacement hm i i = false := by
      have hNe : d.blockIndex i ≠ d.oneBlock hm := by
        intro hEq'
        rw [hi0] at hEq'
        exact d.oneBlock_ne_zeroBlock hm hEq'.symm
      simpa [rankOneDisplacement, hi0, d.hookedCode_zero_apply hm i, hNe]
    have hTrue : singletonSeq i i = true := by simp [singletonSeq]
    rw [hFalse, hTrue] at hAtI
    cases hAtI
  · let j : Fin n := d.rep (d.zeroBlock hm)
    intro hEq
    have hAtJ := congrFun hEq j
    have hjNe : j ≠ i := by
      intro hji
      apply hi0
      calc
        d.blockIndex i = d.blockIndex j := by simpa [j, hji]
        _ = d.zeroBlock hm := d.blockIndex_rep (d.zeroBlock hm)
    have hTrue : d.rankOneDisplacement hm i j = true := by
      have hLe : d.blockIndex j ≤ d.blockIndex i := by
        have hLe0 : d.zeroBlock hm ≤ d.blockIndex i := by
          change (d.zeroBlock hm).val ≤ (d.blockIndex i).val
          simpa [zeroBlock] using (Nat.zero_le (d.blockIndex i).val)
        simpa [j, d.blockIndex_rep (d.zeroBlock hm)] using hLe0
      simpa [rankOneDisplacement, d.hookedCode_apply_of_ne_zero hm hi0 j] using
        (decide_eq_true hLe)
    have hFalse : singletonSeq i j = false := by
      simp [singletonSeq, hjNe]
    rw [hTrue, hFalse] at hAtJ
    cases hAtJ

theorem rankOneDisplacement_rightAct_of_mem
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (i : Fin n) :
    (d.rankOneDisplacement hm i).rightAct σ = d.rankOneDisplacement hm i :=
  d.hookedCode_rightAct_of_mem hm hσ (d.blockIndex i)

theorem rankOneDisplacement_mem_fullyFixed (i : Fin n) :
    d.rankOneDisplacement hm i ∈ fullyFixed G :=
  d.hookedCode_mem_fullyFixed hm (d.blockIndex i)

theorem rankOneDisplacement_rightAct_of_mem_outsideStab
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) (i : Fin n) :
    (d.rankOneDisplacement hm i).rightAct σ = d.rankOneDisplacement hm i :=
  d.hookedCode_rightAct_of_mem_outsideStab hm hσ (d.blockIndex i)

/-- Covariance of the hooked block-code family under a permutation. -/
def HookedCodeCovariant (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ b : Fin d.m, ∃ c : Fin d.m,
    d.hookedCode hm c = (d.hookedCode hm b).rightAct σ

theorem hookedCode_fixed_of_covariant
    {σ : Equiv.Perm (Fin n)} (hCov : d.HookedCodeCovariant hm σ) :
    ∀ b : Fin d.m, (d.hookedCode hm b).rightAct σ = d.hookedCode hm b := by
  intro b
  rcases hCov b with ⟨c, hc⟩
  have hRank :
      rank (d.hookedCode hm c) = rank (d.hookedCode hm b) := by
    calc
      rank (d.hookedCode hm c)
          = rank ((d.hookedCode hm b).rightAct σ) := by rw [hc]
      _ = rank (d.hookedCode hm b) := rank_rightAct _ _
  have hcb : c = b := d.hookedCode_index_eq_of_rank_eq hm hRank
  simpa [hcb] using hc.symm

theorem blockPreserving_of_hookedCode_fixed
    {σ : Equiv.Perm (Fin n)}
    (hFix : ∀ b : Fin d.m, (d.hookedCode hm b).rightAct σ = d.hookedCode hm b) :
    ∀ i : Fin n, d.blockIndex (σ i) = d.blockIndex i := by
  intro i
  let b : Fin d.m := d.blockIndex i
  by_cases hb0 : b = d.zeroBlock hm
  · have hOneEval := congrFun (hFix (d.oneBlock hm)) i
    have hZeroEval := congrFun (hFix (d.zeroBlock hm)) i
    have hZeroFalse : d.hookedCode hm (d.zeroBlock hm) (σ i) = false := by
      calc
        d.hookedCode hm (d.zeroBlock hm) (σ i)
            = ((d.hookedCode hm (d.zeroBlock hm)).rightAct σ) i := by rfl
        _ = d.hookedCode hm (d.zeroBlock hm) i := hZeroEval
        _ = false := by
            have hNe : d.blockIndex i ≠ d.oneBlock hm := by
              intro hEq
              exact d.oneBlock_ne_zeroBlock hm (by simpa [b, hb0] using hEq.symm)
            simpa [d.hookedCode_zero_apply hm i, hNe]
    have hLeOne : d.blockIndex (σ i) ≤ d.oneBlock hm := by
      have hTrue :
          d.hookedCode hm (d.oneBlock hm) (σ i) = true := by
        calc
          d.hookedCode hm (d.oneBlock hm) (σ i)
              = ((d.hookedCode hm (d.oneBlock hm)).rightAct σ) i := by rfl
          _ = d.hookedCode hm (d.oneBlock hm) i := hOneEval
          _ = true := by
              have hbi : d.blockIndex i ≤ d.oneBlock hm := by
                simpa [b, hb0, zeroBlock, oneBlock]
              simpa [d.hookedCode_apply_of_ne_zero hm (d.oneBlock_ne_zeroBlock hm) i] using
                (decide_eq_true hbi)
      simpa [d.hookedCode_apply_of_ne_zero hm (d.oneBlock_ne_zeroBlock hm) (σ i)] using hTrue
    have hNeOne : d.blockIndex (σ i) ≠ d.oneBlock hm := by
      intro hEq
      have hTrue :
          d.hookedCode hm (d.zeroBlock hm) (σ i) = true := by
        simpa [d.hookedCode_zero_apply hm (σ i), hEq]
      rw [hZeroFalse] at hTrue
      cases hTrue
    apply Fin.ext
    have hLeOneVal : (d.blockIndex (σ i)).val ≤ 1 := by
      simpa [oneBlock] using hLeOne
    have hNeOneVal : (d.blockIndex (σ i)).val ≠ 1 := by
      intro hVal
      exact hNeOne ((d.eq_oneBlock_iff_val_eq_one hm _).2 hVal)
    have hVal : (d.blockIndex (σ i)).val = 0 := by omega
    simpa [b, hb0, zeroBlock] using hVal
  · by_cases hb1 : b = d.oneBlock hm
    · have hZeroEval := congrFun (hFix (d.zeroBlock hm)) i
      have hCodeTrue :
          d.hookedCode hm (d.zeroBlock hm) (σ i) = true := by
        calc
          d.hookedCode hm (d.zeroBlock hm) (σ i)
              = ((d.hookedCode hm (d.zeroBlock hm)).rightAct σ) i := by rfl
          _ = d.hookedCode hm (d.zeroBlock hm) i := hZeroEval
          _ = true := by simpa [b, hb1, d.hookedCode_zero_apply hm i]
      have hEqOne : d.blockIndex (σ i) = d.oneBlock hm := by
        simpa [d.hookedCode_zero_apply hm (σ i)] using hCodeTrue
      simpa [b, hb1] using hEqOne
    · have hbValGeTwo : 2 ≤ b.val := by
        have hbNe0 : b.val ≠ 0 := by
          intro hVal
          exact hb0 ((d.eq_zeroBlock_iff_val_eq_zero hm b).2 hVal)
        have hbNe1 : b.val ≠ 1 := by
          intro hVal
          exact hb1 ((d.eq_oneBlock_iff_val_eq_one hm b).2 hVal)
        omega
      let p : Fin d.m := ⟨b.val - 1, by omega⟩
      have hpNe0 : p ≠ d.zeroBlock hm := by
        intro hp0
        have hpVal : p.val = 0 := (d.eq_zeroBlock_iff_val_eq_zero hm p).1 hp0
        have hbVal : b.val = 1 := by
          have hpCalc : p.val = b.val - 1 := by simp [p]
          omega
        exact hb1 ((d.eq_oneBlock_iff_val_eq_one hm b).2 hbVal)
      have hBigEval := congrFun (hFix b) i
      have hPrevEval := congrFun (hFix p) i
      have hLeB : d.blockIndex (σ i) ≤ b := by
        have hTrue :
            d.hookedCode hm b (σ i) = true := by
          calc
            d.hookedCode hm b (σ i)
                = ((d.hookedCode hm b).rightAct σ) i := by rfl
            _ = d.hookedCode hm b i := hBigEval
            _ = true := by
                have hbi : d.blockIndex i ≤ b := by simpa [b]
                simpa [d.hookedCode_apply_of_ne_zero hm hb0 i] using
                  (decide_eq_true hbi)
        simpa [d.hookedCode_apply_of_ne_zero hm hb0 (σ i)] using hTrue
      have hPrevFalse : d.hookedCode hm p (σ i) = false := by
        calc
          d.hookedCode hm p (σ i)
              = ((d.hookedCode hm p).rightAct σ) i := by rfl
          _ = d.hookedCode hm p i := hPrevEval
          _ = false := by
              have hNotLe : ¬ d.blockIndex i ≤ p := by
                simpa [b, p] using (not_le_of_gt (show p < b by
                  have hpVal : p.val = b.val - 1 := by simp [p]
                  omega))
              simpa [d.hookedCode_apply_of_ne_zero hm hpNe0 i, hNotLe]
      have hNotLePrev : ¬ d.blockIndex (σ i) ≤ p := by
        intro hLeP
        have hTrue :
            d.hookedCode hm p (σ i) = true := by
          simpa [d.hookedCode_apply_of_ne_zero hm hpNe0 (σ i)] using
            (decide_eq_true hLeP)
        rw [hPrevFalse] at hTrue
        cases hTrue
      apply Fin.ext
      have hLeBVal : (d.blockIndex (σ i)).val ≤ b.val := by simpa [b] using hLeB
      have hNotLePrevVal : ¬ (d.blockIndex (σ i)).val ≤ p.val := by
        simpa [p] using hNotLePrev
      have hVal : (d.blockIndex (σ i)).val = b.val := by
        have hpVal : p.val = b.val - 1 := by simp [p]
        omega
      simpa [b] using hVal

theorem hookedChainRigidity
    {σ : Equiv.Perm (Fin n)}
    (hCov : d.HookedCodeCovariant hm σ) :
    ∀ i : Fin n, d.blockIndex (σ i) = d.blockIndex i :=
  d.blockPreserving_of_hookedCode_fixed hm (d.hookedCode_fixed_of_covariant hm hCov)

noncomputable def totalMap : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx1 : rank x = 1 then
      d.rankOneDisplacement hm
        (Classical.choose (exists_singletonSeq_of_rank_one (n := n) hx1))
    else
      x.complement

theorem totalMap_of_not_rank_one
    {x : BoolSeq n} (hx1 : rank x ≠ 1) :
    d.totalMap hm x = x.complement := by
  unfold totalMap
  by_cases hCard : x.lambda.card = 1
  · exact (hx1 (by simpa [rank] using hCard)).elim
  · simp [rank, hCard]

theorem totalMap_of_rank_one
    {x : BoolSeq n} (hx1 : rank x = 1) :
    ∃ i : Fin n, x = singletonSeq i ∧ d.totalMap hm x = d.rankOneDisplacement hm i := by
  classical
  refine ⟨Classical.choose (exists_singletonSeq_of_rank_one (n := n) hx1), ?_, ?_⟩
  · exact Classical.choose_spec (exists_singletonSeq_of_rank_one (n := n) hx1)
  · unfold totalMap
    have hCard : x.lambda.card = 1 := by simpa [rank] using hx1
    simp [rank, hCard]

theorem totalMap_singleton (i : Fin n) :
    d.totalMap hm (singletonSeq i) = d.rankOneDisplacement hm i := by
  have hRank : rank (singletonSeq i) = 1 := rank_singletonSeq (n := n) i
  rcases d.totalMap_of_rank_one hm (x := singletonSeq i) hRank with ⟨j, hj, hMap⟩
  have hij : i = j := by
    have := congrArg BoolSeq.lambda hj
    simpa [singletonSeq_lambda] using this
  simpa [hij] using hMap

theorem totalMap_fixedPointFree :
    FixedPointFree (d.totalMap hm) := by
  letI : NeZero n := d.neZero_of_two_blocks hm
  intro x hFix
  by_cases hx1 : rank x = 1
  · rcases exists_singletonSeq_of_rank_one (n := n) hx1 with ⟨i, rfl⟩
    exact d.rankOneDisplacement_ne_singleton hm i (by simpa [d.totalMap_singleton hm i] using hFix)
  · have hMap : d.totalMap hm x = x.complement := d.totalMap_of_not_rank_one hm hx1
    have hComp : x.complement = x := by simpa [hMap] using hFix
    exact complement_ne_self (n := n) x hComp

theorem totalMap_isGMap :
    IsGMap G (d.totalMap hm) := by
  intro σ hσ x
  by_cases hx1 : rank x = 1
  · rcases exists_singletonSeq_of_rank_one (n := n) hx1 with ⟨i, rfl⟩
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    have hBlock : d.blockIndex (σ⁻¹ i) = d.blockIndex i :=
      d.block_stable σ⁻¹ hσinv i
    calc
      d.totalMap hm ((singletonSeq i).rightAct σ)
          = d.totalMap hm (singletonSeq (σ⁻¹ i)) := by
              simp [singletonSeq_rightAct]
      _ = d.rankOneDisplacement hm (σ⁻¹ i) := d.totalMap_singleton hm (σ⁻¹ i)
      _ = d.hookedCode hm (d.blockIndex i) := by
            rw [rankOneDisplacement, hBlock]
      _ = (d.hookedCode hm (d.blockIndex i)).rightAct σ := by
            symm
            exact d.hookedCode_rightAct_of_mem hm hσ (d.blockIndex i)
      _ = (d.totalMap hm (singletonSeq i)).rightAct σ := by
            rw [d.totalMap_singleton hm i, rankOneDisplacement]
  · have hx1σ : rank (x.rightAct σ) ≠ 1 := by
      rw [rank_rightAct]
      exact hx1
    rw [d.totalMap_of_not_rank_one hm hx1σ, d.totalMap_of_not_rank_one hm hx1]
    exact complement_rightAct x σ

theorem hookedCodeCovariant_of_mem_Sym
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (d.totalMap hm)) :
    d.HookedCodeCovariant hm σ := by
  intro b
  refine ⟨d.blockIndex (σ⁻¹ (d.rep b)), ?_⟩
  have hCov := hσ (singletonSeq (d.rep b))
  calc
    d.hookedCode hm (d.blockIndex (σ⁻¹ (d.rep b)))
        = d.totalMap hm (singletonSeq (σ⁻¹ (d.rep b))) := by
            rw [d.totalMap_singleton hm (σ⁻¹ (d.rep b))]
            rfl
    _ = d.totalMap hm ((singletonSeq (d.rep b)).rightAct σ) := by
          simp [singletonSeq_rightAct]
    _ = (d.totalMap hm (singletonSeq (d.rep b))).rightAct σ := hCov
    _ = (d.hookedCode hm b).rightAct σ := by
          rw [d.totalMap_singleton hm (d.rep b), rankOneDisplacement, d.blockIndex_rep]

theorem blockPreserving_of_mem_Sym
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (d.totalMap hm)) :
    ∀ i : Fin n, d.blockIndex (σ i) = d.blockIndex i :=
  d.hookedChainRigidity hm (d.hookedCodeCovariant_of_mem_Sym hm hσ)

theorem blockPreserving_of_mem_outsideStab
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) :
    ∀ i : Fin n, d.blockIndex (σ i) = d.blockIndex i := by
  exact d.blockPreserving_of_hookedCode_fixed hm
    (fun b => d.hookedCode_rightAct_of_mem_outsideStab hm hσ b)

theorem Sym_totalMap_le_outsideStab :
    Sym (d.totalMap hm) ≤ outsideStab G := by
  intro σ hσ
  exact d.blockPreserving_mem_outsideStab σ (d.blockPreserving_of_mem_Sym hm hσ)

theorem totalMap_isOutsideStabMap :
    IsGMap (outsideStab G) (d.totalMap hm) := by
  intro σ hσ x
  by_cases hx1 : rank x = 1
  · rcases exists_singletonSeq_of_rank_one (n := n) hx1 with ⟨i, rfl⟩
    have hσinv : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσ
    have hBlock : d.blockIndex (σ⁻¹ i) = d.blockIndex i :=
      blockPreserving_of_mem_outsideStab d hm hσinv i
    calc
      d.totalMap hm ((singletonSeq i).rightAct σ)
          = d.totalMap hm (singletonSeq (σ⁻¹ i)) := by
              simp [singletonSeq_rightAct]
      _ = d.rankOneDisplacement hm (σ⁻¹ i) := d.totalMap_singleton hm (σ⁻¹ i)
      _ = d.hookedCode hm (d.blockIndex i) := by
            rw [rankOneDisplacement, hBlock]
      _ = (d.hookedCode hm (d.blockIndex i)).rightAct σ := by
            symm
            exact d.hookedCode_rightAct_of_mem_outsideStab hm hσ (d.blockIndex i)
      _ = (d.totalMap hm (singletonSeq i)).rightAct σ := by
            rw [d.totalMap_singleton hm i, rankOneDisplacement]
  · have hx1σ : rank (x.rightAct σ) ≠ 1 := by
      rw [rank_rightAct]
      exact hx1
    rw [d.totalMap_of_not_rank_one hm hx1σ, d.totalMap_of_not_rank_one hm hx1]
    exact complement_rightAct x σ

theorem outsideStab_le_Sym_totalMap :
    outsideStab G ≤ Sym (d.totalMap hm) :=
  IsGMap.le_Sym (d.totalMap_isOutsideStabMap hm)

theorem Sym_totalMap_eq_outsideStab :
    Sym (d.totalMap hm) = outsideStab G := by
  apply le_antisymm
  · exact d.Sym_totalMap_le_outsideStab hm
  · exact d.outsideStab_le_Sym_totalMap hm

noncomputable def buildEndpoint
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m) :
    HookedOutsideStabSealEndpoint (n := n) G where
  map := d.totalMap hm
  fixedPointFree := d.totalMap_fixedPointFree hm
  isGMap := d.totalMap_isGMap hm
  symm_le_outsideStab := d.Sym_totalMap_le_outsideStab hm
  symm_eq_outsideStab := d.Sym_totalMap_eq_outsideStab hm

end TwoOrMoreBlocks

section SingleBlock

variable (d : HookedOutsideStabSealData (n := n) G) (hOne : d.m = 1) (hn : 2 ≤ n)

theorem allPerm_mem_outsideStab_of_one_block
    (d : HookedOutsideStabSealData (n := n) G) (hOne : d.m = 1)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ outsideStab G := by
  apply d.blockPreserving_mem_outsideStab
  intro i
  have hSub : Subsingleton (Fin d.m) := by
    rw [hOne]
    infer_instance
  exact hSub.elim _ _

noncomputable def singleBlockTotalMap
    (d : HookedOutsideStabSealData (n := n) G) (hOne : d.m = 1) (hn : 2 ≤ n) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact if rank x = 1 then BoolSeq.one else x.complement

theorem one_ne_singletonSeq_of_two_le (hn : 2 ≤ n) (i : Fin n) :
    (BoolSeq.one : BoolSeq n) ≠ singletonSeq i := by
  intro h
  have hCard := congrArg rank h
  simp [rank, singletonSeq_lambda] at hCard
  omega

theorem singleBlockTotalMap_of_rank_one
    (d : HookedOutsideStabSealData (n := n) G) (hOne : d.m = 1) (hn : 2 ≤ n)
    {x : BoolSeq n} (hx1 : rank x = 1) :
    singleBlockTotalMap d hOne hn x = BoolSeq.one := by
  unfold singleBlockTotalMap
  rw [if_pos hx1]

theorem singleBlockTotalMap_of_not_rank_one
    (d : HookedOutsideStabSealData (n := n) G) (hOne : d.m = 1) (hn : 2 ≤ n)
    {x : BoolSeq n} (hx1 : rank x ≠ 1) :
    singleBlockTotalMap d hOne hn x = x.complement := by
  unfold singleBlockTotalMap
  rw [if_neg hx1]

theorem singleBlockTotalMap_fixedPointFree :
    FixedPointFree (singleBlockTotalMap d hOne hn) := by
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn)⟩
  intro x hFix
  by_cases hx1 : rank x = 1
  · rcases exists_singletonSeq_of_rank_one (n := n) hx1 with ⟨i, rfl⟩
    exact one_ne_singletonSeq_of_two_le hn i
      (by simpa [singleBlockTotalMap_of_rank_one d hOne hn hx1] using hFix)
  · have hMap : singleBlockTotalMap d hOne hn x = x.complement :=
      singleBlockTotalMap_of_not_rank_one d hOne hn hx1
    have hComp : x.complement = x := by simpa [hMap] using hFix
    exact complement_ne_self (n := n) x hComp

theorem singleBlockTotalMap_isTopMap :
    IsGMap ⊤ (singleBlockTotalMap d hOne hn) := by
  intro σ hσ x
  by_cases hx1 : rank x = 1
  · rw [singleBlockTotalMap_of_rank_one d hOne hn hx1]
    have hx1σ : rank (x.rightAct σ) = 1 := by
      rw [rank_rightAct]
      exact hx1
    rw [singleBlockTotalMap_of_rank_one d hOne hn hx1σ]
    simp
  · have hx1σ : rank (x.rightAct σ) ≠ 1 := by
      rw [rank_rightAct]
      exact hx1
    rw [singleBlockTotalMap_of_not_rank_one d hOne hn hx1σ,
      singleBlockTotalMap_of_not_rank_one d hOne hn hx1]
    exact complement_rightAct x σ

theorem singleBlockTotalMap_isGMap :
    IsGMap G (singleBlockTotalMap d hOne hn) :=
by
  intro σ hσ x
  exact singleBlockTotalMap_isTopMap d hOne hn σ (by simp) x

theorem outsideStab_eq_top_of_one_block
    (d : HookedOutsideStabSealData (n := n) G) (hOne : d.m = 1) (hn : 2 ≤ n) :
    outsideStab G = ⊤ := by
  ext σ
  constructor
  · intro _
    simp
  · intro _
    exact allPerm_mem_outsideStab_of_one_block d hOne σ

theorem singleBlockTotalMap_isOutsideStabMap :
    IsGMap (outsideStab G) (singleBlockTotalMap d hOne hn) := by
  rw [outsideStab_eq_top_of_one_block d hOne hn]
  exact singleBlockTotalMap_isTopMap d hOne hn

theorem singleBlock_Sym_totalMap_eq_outsideStab :
    Sym (singleBlockTotalMap d hOne hn) = outsideStab G := by
  have hTopLe : ⊤ ≤ Sym (singleBlockTotalMap d hOne hn) :=
    IsGMap.le_Sym (singleBlockTotalMap_isTopMap d hOne hn)
  rw [outsideStab_eq_top_of_one_block d hOne hn]
  exact le_antisymm (by intro σ _; simp) hTopLe

noncomputable def buildSingleBlockEndpoint
    (d : HookedOutsideStabSealData (n := n) G) (hOne : d.m = 1) (hn : 2 ≤ n) :
    HookedOutsideStabSealEndpoint (n := n) G where
  map := singleBlockTotalMap d hOne hn
  fixedPointFree := singleBlockTotalMap_fixedPointFree d hOne hn
  isGMap := singleBlockTotalMap_isGMap d hOne hn
  symm_le_outsideStab := by
    simpa [singleBlock_Sym_totalMap_eq_outsideStab d hOne hn]
  symm_eq_outsideStab := singleBlock_Sym_totalMap_eq_outsideStab d hOne hn

end SingleBlock

section SingletonCoordinate

variable (G : Subgroup (Equiv.Perm (Fin 1)))

theorem outsideStab_eq_top_fin_one :
    outsideStab G = ⊤ := by
  ext σ
  constructor
  · intro _
    simp
  · intro _
    have : σ = 1 := Subsingleton.elim σ 1
    simpa [this] using (outsideStab G).one_mem

theorem complement_fin_one_fixedPointFree :
    FixedPointFree (fun x : BoolSeq 1 => x.complement) := by
  letI : NeZero 1 := ⟨by decide⟩
  intro x hFix
  exact complement_ne_self (n := 1) x hFix

theorem complement_fin_one_Sym_eq_outsideStab :
    Sym (fun x : BoolSeq 1 => x.complement) = outsideStab G := by
  have hTopLe : ⊤ ≤ Sym (fun x : BoolSeq 1 => x.complement) :=
    IsGMap.le_Sym (complement_isGMap (n := 1) ⊤)
  rw [outsideStab_eq_top_fin_one G]
  exact le_antisymm (by intro σ _; simp) hTopLe

noncomputable def buildSingletonCoordinateEndpoint :
    HookedOutsideStabSealEndpoint (n := 1) G where
  map := fun x => x.complement
  fixedPointFree := complement_fin_one_fixedPointFree
  isGMap := complement_isGMap (n := 1) G
  symm_le_outsideStab := by
    simpa [complement_fin_one_Sym_eq_outsideStab G]
  symm_eq_outsideStab := complement_fin_one_Sym_eq_outsideStab G

end SingletonCoordinate

end HookedOutsideStabSealData

end PermGroupBoolean.Q2fpf

import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.CommonPunctureTransform
import PermGroupBoolean.Q2fpf.IncidenceTwoRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

namespace BoolSeq

@[simp] theorem xor_one_right (x : BoolSeq n) :
    xor x BoolSeq.one = x.complement := by
  funext i
  cases h : x i <;> simp [xor, BoolSeq.one, BoolSeq.complement, h]

@[simp] theorem xor_one_left (x : BoolSeq n) :
    xor BoolSeq.one x = x.complement := by
  simp [xor_comm]

end BoolSeq

/-- The retained raw payload with only the zero value punctured to the visible
header marker `1^n`. -/
def retainedPayloadPuncture
    (h : BoolSeq n → BoolSeq n) (x : BoolSeq n) : BoolSeq n :=
  if h x = BoolSeq.zero then BoolSeq.one else h x

@[simp] theorem retainedPayloadPuncture_of_eq_zero
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : h x = BoolSeq.zero) :
    retainedPayloadPuncture h x = BoolSeq.one := by
  simp [retainedPayloadPuncture, hx]

@[simp] theorem retainedPayloadPuncture_of_ne_zero
    {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : h x ≠ BoolSeq.zero) :
    retainedPayloadPuncture h x = h x := by
  simp [retainedPayloadPuncture, hx]

theorem retainedPayloadPuncture_rightAct
    {h : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)} {x : BoolSeq n}
    (hCov : h (x.rightAct σ) = (h x).rightAct σ) :
    retainedPayloadPuncture h (x.rightAct σ) =
      (retainedPayloadPuncture h x).rightAct σ := by
  by_cases hZero : h x = BoolSeq.zero
  · have hZeroAct : h (x.rightAct σ) = BoolSeq.zero := by
      rw [hCov, hZero, zero_rightAct]
    simp [retainedPayloadPuncture, hZero, hZeroAct, one_rightAct]
  · have hRawZero : (h x).rightAct σ ≠ BoolSeq.zero := by
      intro hActZero
      exact hZero ((rightAct_eq_zero_iff (h x) σ).1 hActZero)
    simp [retainedPayloadPuncture, hZero, hRawZero, hCov]

theorem retainedPayloadPuncture_ne_zero
    [NeZero n] {h : BoolSeq n → BoolSeq n} (x : BoolSeq n) :
    retainedPayloadPuncture h x ≠ BoolSeq.zero := by
  by_cases hx : h x = BoolSeq.zero
  · simp [retainedPayloadPuncture, hx, one_ne_zero (n := n)]
  · simp [retainedPayloadPuncture, hx]

private theorem le_relationStabilizer_empty
    (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≤ relationStabilizer (∅ : Set (BoolSeq n)) := by
  intro σ hσ x
  simp

private theorem exists_true_of_ne_zero {x : BoolSeq n} (hx : x ≠ BoolSeq.zero) :
    ∃ i : Fin n, x i = true := by
  classical
  by_contra hNo
  apply hx
  funext i
  cases hxi : x i with
  | false =>
      simp [BoolSeq.zero]
  | true =>
      exfalso
      exact hNo ⟨i, hxi⟩

private theorem exists_true_of_rank_pos {x : BoolSeq n}
    (hx : 0 < rank x) :
    ∃ i : Fin n, x i = true := by
  have hx0 : x ≠ BoolSeq.zero := by
    intro hZero
    simp [hZero] at hx
  exact exists_true_of_ne_zero hx0

private theorem middle_ne_pred {m : ℕ} (hm : 2 ≤ m) : m ≠ m - 1 := by
  omega

/-- Honest noncollision premise for recovering the raw middle payload from the
punctured visible middle branch. -/
def MiddlePayloadNoncollision
    (m : ℕ) (h : BoolSeq n → BoolSeq n) : Prop :=
  ∀ x : BoolSeq n, rank x = m →
    h x ≠ BoolSeq.zero → h x ≠ BoolSeq.one

/-- Canonical middle zero-set cut out by `(rank = m)` and `(h x = 0^n)`. -/
def middleZeroSet (m : ℕ) (h : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | rank x = m ∧ h x = BoolSeq.zero}

/-- Honest exactness premise: preserving the rank-`m` relation `Z` together
with raw middle-row covariance for `h` forces membership in `G`. -/
def MiddleDeterminesSymmetry
    (m : ℕ) (Z : Set (BoolSeq n)) (h : BoolSeq n → BoolSeq n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    σ ∈ relationStabilizer Z →
    (∀ x : BoolSeq n, rank x = m → h (x.rightAct σ) = (h x).rightAct σ) →
    σ ∈ G

/-- Canonical exactness premise: middle-row raw covariance for `h` alone forces
membership in `G` for every permutation. -/
def CanonicalMiddleDeterminesSymmetry
    (m : ℕ) (h : BoolSeq n → BoolSeq n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    (∀ x : BoolSeq n, rank x = m → h (x.rightAct σ) = (h x).rightAct σ) →
    σ ∈ G

/-- The nowhere-zero payload map whose common puncture transform is the desired
direct compiler. -/
noncomputable def zeroHeaderRetainedPayloadMap
    (m : ℕ) (Z : Set (BoolSeq n)) (h : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  fun x =>
    if rank x = m - 1 then
      BoolSeq.xor x (incidenceTwoRelationMap m Z (∅ : Set (BoolSeq n)) x)
    else if rank x = m then
      retainedPayloadPuncture h x
    else
      BoolSeq.one

/-- The compiled direct FPF map: low-rank incidence header, middle retained
payload puncture, complement background elsewhere. -/
noncomputable def zeroHeaderPayloadPunctureMap
    (m : ℕ) (Z : Set (BoolSeq n)) (h : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  commonPunctureTransform (zeroHeaderRetainedPayloadMap (n := n) m Z h)

/-- Canonical compiler with the middle relation fixed to the raw zero-set of
`h` at rank `m`. -/
noncomputable def canonicalZeroHeaderPayloadPunctureMap
    (m : ℕ) (h : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  zeroHeaderPayloadPunctureMap (n := n) m (middleZeroSet (n := n) m h) h

theorem zeroHeaderRetainedPayloadMap_of_rank_pred
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = m - 1) :
    zeroHeaderRetainedPayloadMap (n := n) m Z h x =
      BoolSeq.xor x (incidenceTwoRelationMap m Z (∅ : Set (BoolSeq n)) x) := by
  have hx' : x.lambda.card = m - 1 := by
    simpa [rank] using hx
  simp [zeroHeaderRetainedPayloadMap, rank, hx']

theorem zeroHeaderRetainedPayloadMap_of_rank_middle
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hx : rank x = m) :
    zeroHeaderRetainedPayloadMap (n := n) m Z h x =
      retainedPayloadPuncture h x := by
  have hx' : x.lambda.card = m := by
    simpa [rank] using hx
  have hmNe : m ≠ m - 1 := by
    intro hEq
    exact hxLow (by
      calc
        rank x = m := hx
        _ = m - 1 := hEq)
  simp [zeroHeaderRetainedPayloadMap, rank, hx', hmNe]

theorem zeroHeaderRetainedPayloadMap_of_other_rank
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hxMid : rank x ≠ m) :
    zeroHeaderRetainedPayloadMap (n := n) m Z h x = BoolSeq.one := by
  have hxLow' : x.lambda.card ≠ m - 1 := by
    simpa [rank] using hxLow
  have hxMid' : x.lambda.card ≠ m := by
    simpa [rank] using hxMid
  simp [zeroHeaderRetainedPayloadMap, rank, hxLow', hxMid']

theorem zeroHeaderPayloadPunctureMap_of_rank_pred
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = m - 1) :
    zeroHeaderPayloadPunctureMap (n := n) m Z h x =
      incidenceTwoRelationMap m Z (∅ : Set (BoolSeq n)) x := by
  rw [zeroHeaderPayloadPunctureMap, commonPunctureTransform_apply,
    zeroHeaderRetainedPayloadMap_of_rank_pred (n := n) (Z := Z) (h := h) hx]
  simp

theorem zeroHeaderPayloadPunctureMap_of_rank_pred_eq_extensionPointSet
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : rank x = m - 1) :
    zeroHeaderPayloadPunctureMap (n := n) m Z h x = extensionPointSet Z x := by
  simpa [incidenceTwoRelationMap_of_rank_pred (R0 := Z) (R1 := (∅ : Set (BoolSeq n))) hx] using
    zeroHeaderPayloadPunctureMap_of_rank_pred (n := n) (Z := Z) (h := h) hx

theorem zeroHeaderPayloadPunctureMap_of_rank_middle'
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hx : rank x = m) :
    zeroHeaderPayloadPunctureMap (n := n) m Z h x =
      BoolSeq.xor x (retainedPayloadPuncture h x) := by
  rw [zeroHeaderPayloadPunctureMap, commonPunctureTransform_apply,
    zeroHeaderRetainedPayloadMap_of_rank_middle (n := n) (Z := Z) (h := h) hxLow hx]

theorem zeroHeaderPayloadPunctureMap_of_rank_middle
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hx : rank x = m) :
    zeroHeaderPayloadPunctureMap (n := n) m Z h x =
      BoolSeq.xor x (if h x = BoolSeq.zero then BoolSeq.one else h x) := by
  simpa [retainedPayloadPuncture] using
    zeroHeaderPayloadPunctureMap_of_rank_middle'
      (n := n) (Z := Z) (h := h) hxLow hx

theorem zeroHeaderPayloadPunctureMap_of_other_rank
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hxLow : rank x ≠ m - 1) (hxMid : rank x ≠ m) :
    zeroHeaderPayloadPunctureMap (n := n) m Z h x = x.complement := by
  rw [zeroHeaderPayloadPunctureMap, commonPunctureTransform_apply,
    zeroHeaderRetainedPayloadMap_of_other_rank (n := n) (Z := Z) (h := h) hxLow hxMid]
  simp

theorem zeroHeaderRetainedPayloadMap_isGMap
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGZ : G ≤ relationStabilizer Z)
    (hGh : IsGMap G h) :
    IsGMap G (zeroHeaderRetainedPayloadMap (n := n) m Z h) := by
  classical
  have hInc :
      IsGMap G (incidenceTwoRelationMap (n := n) m Z (∅ : Set (BoolSeq n))) :=
    incidenceTwoRelationMap_isGMap
      (n := n) (m := m) (R0 := Z) (R1 := (∅ : Set (BoolSeq n)))
      (G := G) hGZ (le_relationStabilizer_empty (n := n) G)
  intro σ hσ x
  have hRank : rank (x.rightAct σ) = rank x := rank_rightAct x σ
  by_cases hLow : rank x = m - 1
  · have hLowAct : rank (x.rightAct σ) = m - 1 := by
      rw [hRank]
      exact hLow
    calc
      zeroHeaderRetainedPayloadMap m Z h (x.rightAct σ)
          = BoolSeq.xor (x.rightAct σ)
              (incidenceTwoRelationMap m Z (∅ : Set (BoolSeq n)) (x.rightAct σ)) :=
            zeroHeaderRetainedPayloadMap_of_rank_pred
              (n := n) (Z := Z) (h := h) hLowAct
      _ = BoolSeq.xor (x.rightAct σ)
            ((incidenceTwoRelationMap m Z (∅ : Set (BoolSeq n)) x).rightAct σ) := by
            rw [hInc σ hσ x]
      _ = (BoolSeq.xor x
            (incidenceTwoRelationMap m Z (∅ : Set (BoolSeq n)) x)).rightAct σ := by
            symm
            exact BoolSeq.xor_rightAct x
              (incidenceTwoRelationMap m Z (∅ : Set (BoolSeq n)) x) σ
      _ = (zeroHeaderRetainedPayloadMap m Z h x).rightAct σ := by
            rw [zeroHeaderRetainedPayloadMap_of_rank_pred
              (n := n) (Z := Z) (h := h) hLow]
  · by_cases hMid : rank x = m
    · have hMidAct : rank (x.rightAct σ) = m := by
        rw [hRank]
        exact hMid
      have hLowAct : rank (x.rightAct σ) ≠ m - 1 := by
        rw [hRank]
        exact hLow
      calc
        zeroHeaderRetainedPayloadMap m Z h (x.rightAct σ)
            = retainedPayloadPuncture h (x.rightAct σ) :=
              zeroHeaderRetainedPayloadMap_of_rank_middle
                (n := n) (Z := Z) (h := h) hLowAct hMidAct
        _ = (retainedPayloadPuncture h x).rightAct σ :=
              retainedPayloadPuncture_rightAct (hGh σ hσ x)
        _ = (zeroHeaderRetainedPayloadMap m Z h x).rightAct σ := by
              rw [zeroHeaderRetainedPayloadMap_of_rank_middle
                (n := n) (Z := Z) (h := h) hLow hMid]
    · calc
        zeroHeaderRetainedPayloadMap m Z h (x.rightAct σ)
            = BoolSeq.one := by
                apply zeroHeaderRetainedPayloadMap_of_other_rank
                  (n := n) (Z := Z) (h := h)
                · rw [hRank]
                  exact hLow
                · rw [hRank]
                  exact hMid
        _ = BoolSeq.one.rightAct σ := by simp
        _ = (zeroHeaderRetainedPayloadMap m Z h x).rightAct σ := by
              rw [zeroHeaderRetainedPayloadMap_of_other_rank
                (n := n) (Z := Z) (h := h) hLow hMid]

theorem zeroHeaderPayloadPunctureMap_isGMap
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGZ : G ≤ relationStabilizer Z)
    (hGh : IsGMap G h) :
    IsGMap G (zeroHeaderPayloadPunctureMap (n := n) m Z h) := by
  simpa [zeroHeaderPayloadPunctureMap] using
    (isGMap_commonPunctureTransform_iff G
      (zeroHeaderRetainedPayloadMap (n := n) m Z h)).2
      (zeroHeaderRetainedPayloadMap_isGMap
        (n := n) (m := m) (Z := Z) (h := h) hGZ hGh)

theorem le_relationStabilizer_middleZeroSet_of_isGMap
    {m : ℕ} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h) :
    G ≤ relationStabilizer (middleZeroSet (n := n) m h) := by
  intro σ hσ x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [rank_rightAct, hx.1]
    · calc
        h (x.rightAct σ) = (h x).rightAct σ := hGh σ hσ x
        _ = BoolSeq.zero.rightAct σ := by simp [hx.2]
        _ = BoolSeq.zero := zero_rightAct σ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ G := Subgroup.inv_mem G hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ middleZeroSet (n := n) m h := by
      refine ⟨?_, ?_⟩
      · rw [rank_rightAct, hxσ.1]
      · calc
          h ((x.rightAct σ).rightAct σ⁻¹)
              = (h (x.rightAct σ)).rightAct σ⁻¹ := hGh σ⁻¹ hσinv (x.rightAct σ)
          _ = BoolSeq.zero.rightAct σ⁻¹ := by simp [hxσ.2]
          _ = BoolSeq.zero := zero_rightAct σ⁻¹
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem canonicalZeroHeaderPayloadPunctureMap_isGMap
    {m : ℕ} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h) :
    IsGMap G (canonicalZeroHeaderPayloadPunctureMap (n := n) m h) := by
  simpa [canonicalZeroHeaderPayloadPunctureMap] using
    (zeroHeaderPayloadPunctureMap_isGMap
      (n := n) (m := m) (Z := middleZeroSet (n := n) m h) (h := h)
      (le_relationStabilizer_middleZeroSet_of_isGMap (n := n) (m := m) hGh)
      hGh)

theorem zeroHeaderRetainedPayloadMap_ne_zero_of_neZero
    [NeZero n]
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    (hm : 2 ≤ m) (x : BoolSeq n) :
    zeroHeaderRetainedPayloadMap (n := n) m Z h x ≠ BoolSeq.zero := by
  by_cases hLow : rank x = m - 1
  · have hmPredPos : 0 < m - 1 := by
      omega
    have hxPos : 0 < rank x := by
      rw [hLow]
      exact hmPredPos
    obtain ⟨i, hi⟩ := exists_true_of_rank_pos (x := x) hxPos
    have hHeaderZero :
        incidenceTwoRelationMap (n := n) m Z (∅ : Set (BoolSeq n)) x i = false := by
      rw [incidenceTwoRelationMap_of_rank_pred (m := m) (R0 := Z)
        (R1 := (∅ : Set (BoolSeq n))) hLow]
      exact extensionPointSet_apply_true Z x hi
    have hEval :
        zeroHeaderRetainedPayloadMap (n := n) m Z h x i = true := by
      rw [zeroHeaderRetainedPayloadMap_of_rank_pred
        (n := n) (m := m) (Z := Z) (h := h) hLow]
      simp [BoolSeq.xor_apply, hi, hHeaderZero]
    intro hZero
    have hiZero : zeroHeaderRetainedPayloadMap (n := n) m Z h x i = false := by
      simpa [BoolSeq.zero] using congrFun hZero i
    have : false = true := hiZero.symm.trans hEval
    cases this
  · by_cases hMid : rank x = m
    · rw [zeroHeaderRetainedPayloadMap_of_rank_middle
        (n := n) (m := m) (Z := Z) (h := h) hLow hMid]
      exact retainedPayloadPuncture_ne_zero (n := n) x
    · rw [zeroHeaderRetainedPayloadMap_of_other_rank
        (n := n) (m := m) (Z := Z) (h := h) hLow hMid]
      exact one_ne_zero (n := n)

theorem zeroHeaderPayloadPunctureMap_fixedPointFree_of_neZero
    [NeZero n]
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    (hm : 2 ≤ m) :
    FixedPointFree (zeroHeaderPayloadPunctureMap (n := n) m Z h) := by
  simpa [zeroHeaderPayloadPunctureMap] using
    (fixedPointFree_commonPunctureTransform_iff
      (zeroHeaderRetainedPayloadMap (n := n) m Z h)).2
      (zeroHeaderRetainedPayloadMap_ne_zero_of_neZero
        (n := n) (m := m) (Z := Z) (h := h) hm)

theorem zeroHeaderRetainedPayloadMap_ne_zero
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    (hn : n = 2 * m) (hm : 2 ≤ m) (x : BoolSeq n) :
    zeroHeaderRetainedPayloadMap (n := n) m Z h x ≠ BoolSeq.zero := by
  have hnPos : 0 < n := by
    rw [hn]
    omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  exact zeroHeaderRetainedPayloadMap_ne_zero_of_neZero
    (n := n) (m := m) (Z := Z) (h := h) hm x

theorem zeroHeaderPayloadPunctureMap_fixedPointFree
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    (hn : n = 2 * m) (hm : 2 ≤ m) :
    FixedPointFree (zeroHeaderPayloadPunctureMap (n := n) m Z h) := by
  have hnPos : 0 < n := by
    rw [hn]
    omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
  exact zeroHeaderPayloadPunctureMap_fixedPointFree_of_neZero
    (n := n) (m := m) (Z := Z) (h := h) hm

theorem mem_Z_rightAct_of_mem_Sym_zeroHeaderPayloadPunctureMap
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (zeroHeaderPayloadPunctureMap (n := n) m Z h))
    (hm : 2 ≤ m)
    (hMidZ : ∀ x : BoolSeq n, x ∈ Z → rank x = m)
    {x : BoolSeq n} (hx : x ∈ Z) :
    x.rightAct σ ∈ Z := by
  classical
  have hxRank : rank x = m := hMidZ x hx
  have hmPos : 0 < m := by
    omega
  have hxPos : 0 < rank x := by
    rw [hxRank]
    exact hmPos
  obtain ⟨i, hi⟩ := exists_true_of_rank_pos (x := x) hxPos
  let y := eraseBit x i
  have hyRank : rank y = m - 1 := by
    have hRankErase : rank y + 1 = m := by
      have h0 := rank_eraseBit_of_true x i hi
      rw [hxRank] at h0
      simpa [y] using h0
    omega
  have hyFalse : y i = false := by
    dsimp [y]
    simp
  have hProbe :
      zeroHeaderPayloadPunctureMap m Z h y i = true := by
    rw [zeroHeaderPayloadPunctureMap_of_rank_pred
      (n := n) (Z := Z) (h := h) hyRank]
    rw [incidenceTwoRelationMap_of_rank_pred
      (R0 := Z) (R1 := (∅ : Set (BoolSeq n))) hyRank]
    exact (extensionPointSet_apply_false_eq_true Z y hyFalse).2 (by
      dsimp [y]
      simpa [addBit_eraseBit_of_true hi] using hx)
  have hProbeσ :
      zeroHeaderPayloadPunctureMap m Z h (y.rightAct σ) (σ⁻¹ i) = true := by
    have hEq := congrFun (hσ y) (σ⁻¹ i)
    simpa [BoolSeq.rightAct, hProbe] using hEq
  have hyσRank : rank (y.rightAct σ) = m - 1 := by
    rw [rank_rightAct, hyRank]
  have hyσFalse : (y.rightAct σ) (σ⁻¹ i) = false := by
    simp [BoolSeq.rightAct, hyFalse]
  have hMem : addBit (y.rightAct σ) (σ⁻¹ i) ∈ Z := by
    have hVisible :
        incidenceTwoRelationMap m Z (∅ : Set (BoolSeq n)) (y.rightAct σ) (σ⁻¹ i) = true := by
      rw [← zeroHeaderPayloadPunctureMap_of_rank_pred
        (n := n) (Z := Z) (h := h) hyσRank]
      exact hProbeσ
    have hHeader :
        extensionPointSet Z (y.rightAct σ) (σ⁻¹ i) = true := by
      rw [← incidenceTwoRelationMap_of_rank_pred
        (R0 := Z) (R1 := (∅ : Set (BoolSeq n))) hyσRank]
      exact hVisible
    exact (extensionPointSet_apply_false_eq_true Z (y.rightAct σ) hyσFalse).1 hHeader
  have hEq : addBit (y.rightAct σ) (σ⁻¹ i) = x.rightAct σ := by
    dsimp [y]
    simpa [addBit_eraseBit_of_true hi] using
      (rightAct_addBit (eraseBit x i) σ i).symm
  exact hEq ▸ hMem

theorem mem_relationStabilizer_of_mem_Sym_zeroHeaderPayloadPunctureMap
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (zeroHeaderPayloadPunctureMap (n := n) m Z h))
    (hm : 2 ≤ m)
    (hMidZ : ∀ x : BoolSeq n, x ∈ Z → rank x = m) :
    σ ∈ relationStabilizer Z := by
  intro x
  constructor
  · exact mem_Z_rightAct_of_mem_Sym_zeroHeaderPayloadPunctureMap
      (n := n) (m := m) (Z := Z) (h := h) hσ hm hMidZ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (zeroHeaderPayloadPunctureMap (n := n) m Z h) :=
      (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ Z :=
      mem_Z_rightAct_of_mem_Sym_zeroHeaderPayloadPunctureMap
        (n := n) (m := m) (Z := Z) (h := h) hσinv hm hMidZ hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem Sym_zeroHeaderPayloadPunctureMap_le_relationStabilizer
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    (hm : 2 ≤ m)
    (hMidZ : ∀ x : BoolSeq n, x ∈ Z → rank x = m) :
    Sym (zeroHeaderPayloadPunctureMap (n := n) m Z h) ≤ relationStabilizer Z := by
  intro σ hσ
  exact mem_relationStabilizer_of_mem_Sym_zeroHeaderPayloadPunctureMap
    (n := n) (m := m) (Z := Z) (h := h) hσ hm hMidZ

theorem rawPayload_eq_of_retainedPayload_eq_of_middle_noncollision
    {m : ℕ} {h : BoolSeq n → BoolSeq n}
    (hNoncollision : MiddlePayloadNoncollision (n := n) m h)
    {σ : Equiv.Perm (Fin n)} {x : BoolSeq n}
    (hx : rank x = m)
    (hRet :
      retainedPayloadPuncture h (x.rightAct σ) =
        (retainedPayloadPuncture h x).rightAct σ) :
    h (x.rightAct σ) = (h x).rightAct σ := by
  have hxσ : rank (x.rightAct σ) = m := by
    rw [rank_rightAct]
    exact hx
  by_cases hLeft0 : h (x.rightAct σ) = BoolSeq.zero
  · by_cases hRight0 : h x = BoolSeq.zero
    · rw [hLeft0, hRight0]
      simp
    · have hRightOne : (h x).rightAct σ = BoolSeq.one := by
        have hTmp : (retainedPayloadPuncture h x).rightAct σ = BoolSeq.one := by
          simpa [retainedPayloadPuncture, hLeft0] using hRet.symm
        simpa [retainedPayloadPuncture, hRight0] using hTmp
      have hRawOne : h x = BoolSeq.one :=
        (rightAct_eq_one_iff (h x) σ).1 hRightOne
      exact False.elim ((hNoncollision x hx hRight0) hRawOne)
  · by_cases hRight0 : h x = BoolSeq.zero
    · have hLeftOne : h (x.rightAct σ) = BoolSeq.one := by
        simpa [retainedPayloadPuncture, hLeft0, hRight0, one_rightAct] using hRet
      exact False.elim ((hNoncollision (x.rightAct σ) hxσ hLeft0) hLeftOne)
    · simpa [retainedPayloadPuncture, hLeft0, hRight0] using hRet

/-- Public raw-payload covariance theorem: middle-row symmetry of the compiled
direct map recovers covariance of the unpunctured payload `h`, provided the
middle image avoids the visible collision value `1^n` away from zero. -/
theorem middle_rawPayload_covariant_of_mem_Sym_zeroHeaderPayloadPunctureMap
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    (hm : 2 ≤ m)
    (hNoncollision : MiddlePayloadNoncollision (n := n) m h)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (zeroHeaderPayloadPunctureMap (n := n) m Z h))
    {x : BoolSeq n} (hx : rank x = m) :
    h (x.rightAct σ) = (h x).rightAct σ := by
  have hxσ : rank (x.rightAct σ) = m := by
    rw [rank_rightAct]
    exact hx
  have hmNe : m ≠ m - 1 := middle_ne_pred hm
  have hxLow : rank x ≠ m - 1 := by
    intro hLow
    exact hmNe (by
      calc
        m = rank x := hx.symm
        _ = m - 1 := hLow)
  have hxσLow : rank (x.rightAct σ) ≠ m - 1 := by
    intro hLow
    exact hmNe (by
      calc
        m = rank (x.rightAct σ) := hxσ.symm
        _ = m - 1 := hLow)
  have hMiddleEq :
      BoolSeq.xor (x.rightAct σ) (retainedPayloadPuncture h (x.rightAct σ)) =
        BoolSeq.xor (x.rightAct σ) ((retainedPayloadPuncture h x).rightAct σ) := by
    have hEq := hσ x
    simpa [zeroHeaderPayloadPunctureMap_of_rank_middle'
      (n := n) (m := m) (Z := Z) (h := h) hxσLow hxσ,
      zeroHeaderPayloadPunctureMap_of_rank_middle'
      (n := n) (m := m) (Z := Z) (h := h) hxLow hx,
      BoolSeq.xor_rightAct] using hEq
  have hRet :
      retainedPayloadPuncture h (x.rightAct σ) =
        (retainedPayloadPuncture h x).rightAct σ :=
    (BoolSeq.xor_left_eq_iff (x.rightAct σ)
      (retainedPayloadPuncture h (x.rightAct σ))
      ((retainedPayloadPuncture h x).rightAct σ)).1 hMiddleEq
  exact rawPayload_eq_of_retainedPayload_eq_of_middle_noncollision
    (n := n) (m := m) (h := h) hNoncollision hx hRet

/-- Canonical middle-row covariance: for the canonical zero-set relation, every
middle-rank symmetry of the compiled map already forces raw payload covariance,
without any additional noncollision premise. -/
theorem middle_rawPayload_covariant_of_mem_Sym_canonicalZeroHeaderPayloadPunctureMap
    {m : ℕ} {h : BoolSeq n → BoolSeq n}
    (hm : 2 ≤ m)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (canonicalZeroHeaderPayloadPunctureMap (n := n) m h))
    {x : BoolSeq n} (hx : rank x = m) :
    h (x.rightAct σ) = (h x).rightAct σ := by
  have hxσ : rank (x.rightAct σ) = m := by
    rw [rank_rightAct]
    exact hx
  have hmNe : m ≠ m - 1 := middle_ne_pred hm
  have hxLow : rank x ≠ m - 1 := by
    intro hLow
    exact hmNe (by
      calc
        m = rank x := hx.symm
        _ = m - 1 := hLow)
  have hxσLow : rank (x.rightAct σ) ≠ m - 1 := by
    intro hLow
    exact hmNe (by
      calc
        m = rank (x.rightAct σ) := hxσ.symm
        _ = m - 1 := hLow)
  have hMiddleEq :
      BoolSeq.xor (x.rightAct σ) (retainedPayloadPuncture h (x.rightAct σ)) =
        BoolSeq.xor (x.rightAct σ) ((retainedPayloadPuncture h x).rightAct σ) := by
    have hEq := hσ x
    simpa [canonicalZeroHeaderPayloadPunctureMap,
      zeroHeaderPayloadPunctureMap_of_rank_middle'
        (n := n) (m := m) (Z := middleZeroSet (n := n) m h) (h := h) hxσLow hxσ,
      zeroHeaderPayloadPunctureMap_of_rank_middle'
        (n := n) (m := m) (Z := middleZeroSet (n := n) m h) (h := h) hxLow hx,
      BoolSeq.xor_rightAct] using hEq
  have hRet :
      retainedPayloadPuncture h (x.rightAct σ) =
        (retainedPayloadPuncture h x).rightAct σ :=
    (BoolSeq.xor_left_eq_iff (x.rightAct σ)
      (retainedPayloadPuncture h (x.rightAct σ))
      ((retainedPayloadPuncture h x).rightAct σ)).1 hMiddleEq
  have hσBase :
      σ ∈ Sym (zeroHeaderPayloadPunctureMap (n := n) m (middleZeroSet (n := n) m h) h) := by
    simpa [canonicalZeroHeaderPayloadPunctureMap] using hσ
  have hσZero :
      σ ∈ relationStabilizer (middleZeroSet (n := n) m h) :=
    mem_relationStabilizer_of_mem_Sym_zeroHeaderPayloadPunctureMap
      (n := n) (m := m) (Z := middleZeroSet (n := n) m h) (h := h)
      hσBase hm (by intro y hy; exact hy.1)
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

theorem Sym_zeroHeaderPayloadPunctureMap_eq
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hm : 2 ≤ m)
    (hMidZ : ∀ x : BoolSeq n, x ∈ Z → rank x = m)
    (hGZ : G ≤ relationStabilizer Z)
    (hGh : IsGMap G h)
    (hNoncollision : MiddlePayloadNoncollision (n := n) m h)
    (hDetermine : MiddleDeterminesSymmetry (n := n) m Z h G) :
    Sym (zeroHeaderPayloadPunctureMap (n := n) m Z h) = G := by
  apply le_antisymm
  · intro σ hσ
    refine hDetermine σ ?_ ?_
    · exact mem_relationStabilizer_of_mem_Sym_zeroHeaderPayloadPunctureMap
        (n := n) (m := m) (Z := Z) (h := h) hσ hm hMidZ
    · intro x hx
      exact middle_rawPayload_covariant_of_mem_Sym_zeroHeaderPayloadPunctureMap
        (n := n) (m := m) (Z := Z) (h := h) hm hNoncollision hσ hx
  · exact IsGMap.le_Sym <|
      zeroHeaderPayloadPunctureMap_isGMap
        (n := n) (m := m) (Z := Z) (h := h) hGZ hGh

theorem FPFRepresentable_of_zeroHeaderPayloadPuncture_eq
    {m : ℕ} {Z : Set (BoolSeq n)} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMidZ : ∀ x : BoolSeq n, x ∈ Z → rank x = m)
    (hGZ : G ≤ relationStabilizer Z)
    (hGh : IsGMap G h)
    (hNoncollision : MiddlePayloadNoncollision (n := n) m h)
    (hDetermine : MiddleDeterminesSymmetry (n := n) m Z h G) :
    FPFRepresentable G := by
  refine ⟨zeroHeaderPayloadPunctureMap m Z h, ?_, ?_⟩
  · exact Sym_zeroHeaderPayloadPunctureMap_eq
      (n := n) (m := m) (Z := Z) (h := h)
      hm hMidZ hGZ hGh hNoncollision hDetermine
  · exact zeroHeaderPayloadPunctureMap_fixedPointFree
      (n := n) (m := m) (Z := Z) (h := h) hn hm

theorem Sym_canonicalZeroHeaderPayloadPunctureMap_eq
    {m : ℕ} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hm : 2 ≤ m)
    (hGh : IsGMap G h)
    (hDetermine : CanonicalMiddleDeterminesSymmetry (n := n) m h G) :
    Sym (canonicalZeroHeaderPayloadPunctureMap (n := n) m h) = G := by
  apply le_antisymm
  · intro σ hσ
    exact hDetermine σ (by
      intro x hx
      exact middle_rawPayload_covariant_of_mem_Sym_canonicalZeroHeaderPayloadPunctureMap
        (n := n) (m := m) (h := h) hm hσ hx)
  · exact IsGMap.le_Sym <|
      canonicalZeroHeaderPayloadPunctureMap_isGMap
        (n := n) (m := m) (h := h) hGh

theorem FPFRepresentable_of_canonicalZeroHeaderPayloadPuncture_eq
    [NeZero n]
    {m : ℕ} {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hm : 2 ≤ m)
    (hGh : IsGMap G h)
    (hDetermine : CanonicalMiddleDeterminesSymmetry (n := n) m h G) :
    FPFRepresentable G := by
  refine ⟨canonicalZeroHeaderPayloadPunctureMap (n := n) m h, ?_, ?_⟩
  · exact Sym_canonicalZeroHeaderPayloadPunctureMap_eq
      (n := n) (m := m) (h := h) hm hGh hDetermine
  · simpa [canonicalZeroHeaderPayloadPunctureMap] using
      (zeroHeaderPayloadPunctureMap_fixedPointFree_of_neZero
        (n := n) (m := m) (Z := middleZeroSet (n := n) m h) (h := h) hm)

/-- Honest task-facing package for the zero-header retained-payload puncture
compiler. Numerical and support hypotheses are stored once, while exact-symmetry
assumptions are supplied only to the final endpoints that need them. -/
structure ZeroHeaderPayloadPunctureData (n : ℕ) where
  m : ℕ
  Z : Set (BoolSeq n)
  h : BoolSeq n → BoolSeq n
  n_eq_two_mul : n = 2 * m
  m_ge_two : 2 ≤ m
  middleRank : ∀ x : BoolSeq n, x ∈ Z → rank x = m

namespace ZeroHeaderPayloadPunctureData

noncomputable def retainedPayloadMap
    (d : ZeroHeaderPayloadPunctureData n) :
    BoolSeq n → BoolSeq n :=
  zeroHeaderRetainedPayloadMap d.m d.Z d.h

noncomputable def compiledMap
    (d : ZeroHeaderPayloadPunctureData n) :
    BoolSeq n → BoolSeq n :=
  zeroHeaderPayloadPunctureMap d.m d.Z d.h

theorem compiledMap_fixedPointFree
    (d : ZeroHeaderPayloadPunctureData n) :
    FixedPointFree d.compiledMap := by
  simpa [compiledMap] using
    (zeroHeaderPayloadPunctureMap_fixedPointFree
      (n := n) (m := d.m) (Z := d.Z) (h := d.h)
      d.n_eq_two_mul d.m_ge_two)

theorem compiledMap_isGMap
    (d : ZeroHeaderPayloadPunctureData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGZ : G ≤ relationStabilizer d.Z)
    (hGh : IsGMap G d.h) :
    IsGMap G d.compiledMap := by
  simpa [compiledMap] using
    (zeroHeaderPayloadPunctureMap_isGMap
      (n := n) (m := d.m) (Z := d.Z) (h := d.h)
      hGZ hGh)

theorem symm_mem_relationStabilizer
    (d : ZeroHeaderPayloadPunctureData n)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ relationStabilizer d.Z := by
  simpa [compiledMap] using
    (mem_relationStabilizer_of_mem_Sym_zeroHeaderPayloadPunctureMap
      (n := n) (m := d.m) (Z := d.Z) (h := d.h)
      hσ d.m_ge_two d.middleRank)

theorem middle_rawPayload_covariant_of_mem_Sym
    (d : ZeroHeaderPayloadPunctureData n)
    (hNoncollision : MiddlePayloadNoncollision (n := n) d.m d.h)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap)
    {x : BoolSeq n} (hx : rank x = d.m) :
    d.h (x.rightAct σ) = (d.h x).rightAct σ := by
  simpa [compiledMap] using
    (middle_rawPayload_covariant_of_mem_Sym_zeroHeaderPayloadPunctureMap
      (n := n) (m := d.m) (Z := d.Z) (h := d.h)
      d.m_ge_two hNoncollision hσ hx)

theorem Sym_compiledMap_eq
    (d : ZeroHeaderPayloadPunctureData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGZ : G ≤ relationStabilizer d.Z)
    (hGh : IsGMap G d.h)
    (hNoncollision : MiddlePayloadNoncollision (n := n) d.m d.h)
    (hDetermine : MiddleDeterminesSymmetry (n := n) d.m d.Z d.h G) :
    Sym d.compiledMap = G := by
  simpa [compiledMap] using
    (Sym_zeroHeaderPayloadPunctureMap_eq
      (n := n) (m := d.m) (Z := d.Z) (h := d.h)
      d.m_ge_two d.middleRank hGZ hGh hNoncollision hDetermine)

theorem toFPFRepresentable
    (d : ZeroHeaderPayloadPunctureData n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGZ : G ≤ relationStabilizer d.Z)
    (hGh : IsGMap G d.h)
    (hNoncollision : MiddlePayloadNoncollision (n := n) d.m d.h)
    (hDetermine : MiddleDeterminesSymmetry (n := n) d.m d.Z d.h G) :
    FPFRepresentable G := by
  exact FPFRepresentable_of_zeroHeaderPayloadPuncture_eq
    (n := n) (m := d.m) (Z := d.Z) (h := d.h)
    d.n_eq_two_mul d.m_ge_two d.middleRank
    hGZ hGh hNoncollision hDetermine

end ZeroHeaderPayloadPunctureData

end PermGroupBoolean.Q2fpf

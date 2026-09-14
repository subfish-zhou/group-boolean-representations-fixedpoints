import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.PartialBlockRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf
namespace LinearParityCoupledKernels

open BooleanQ2

noncomputable section

/-- Flattened coordinate model for `t` literal `2`-blocks. -/
abbrev TwoBlockCoord (t : ℕ) : Type := Fin t × Fin 2

/-- Explicit flattening equivalence `Fin t × Fin 2 ≃ Fin (t*2)`. -/
def twoBlockCoordEquiv (t : ℕ) : TwoBlockCoord t ≃ Fin (t * 2) :=
  finProdFinEquiv (m := t) (n := 2)

/-- Constructor for flattened coordinates `(block, endpoint)`. -/
def mkCoord (t : ℕ) (b : Fin t) (e : Fin 2) : Fin (t * 2) :=
  twoBlockCoordEquiv t (b, e)

/-- Inverse decoder from flattened coordinates. -/
def coordOfFin (t : ℕ) (i : Fin (t * 2)) : TwoBlockCoord t :=
  (twoBlockCoordEquiv t).symm i

/-- Block index of a flattened coordinate. -/
def blockIndex (t : ℕ) (i : Fin (t * 2)) : Fin t :=
  (coordOfFin t i).1

/-- Endpoint index (`0/1`) inside a block. -/
def endpointIndex (t : ℕ) (i : Fin (t * 2)) : Fin 2 :=
  (coordOfFin t i).2

@[simp] theorem blockIndex_mkCoord (t : ℕ) (b : Fin t) (e : Fin 2) :
    blockIndex t (mkCoord t b e) = b := by
  simp [blockIndex, coordOfFin, mkCoord, twoBlockCoordEquiv]

@[simp] theorem endpointIndex_mkCoord (t : ℕ) (b : Fin t) (e : Fin 2) :
    endpointIndex t (mkCoord t b e) = e := by
  simp [endpointIndex, coordOfFin, mkCoord, twoBlockCoordEquiv]

@[simp] theorem mkCoord_block_endpoint (t : ℕ) (i : Fin (t * 2)) :
    mkCoord t (blockIndex t i) (endpointIndex t i) = i := by
  simp [mkCoord, blockIndex, endpointIndex, coordOfFin]

/-- The literal 2-block relation: same block index. -/
def twoBlockRelation (t : ℕ) : Setoid (Fin (t * 2)) where
  r i j := blockIndex t i = blockIndex t j
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rfl
    · intro i j h
      exact h.symm
    · intro i j k hij hjk
      exact hij.trans hjk

@[simp] theorem twoBlockRelation_mkCoord_iff
    (t : ℕ) (b b' : Fin t) (e e' : Fin 2) :
    (twoBlockRelation t).r (mkCoord t b e) (mkCoord t b' e') ↔ b = b' := by
  simp [twoBlockRelation]

@[simp] theorem mkCoord_zero_ne_one (t : ℕ) (b : Fin t) :
    mkCoord t b 0 ≠ mkCoord t b 1 := by
  intro h
  have hE : (0 : Fin 2) = 1 := by
    simpa using congrArg (endpointIndex t) h
  exact (by decide : (0 : Fin 2) ≠ 1) hE

def otherEndpoint (e : Fin 2) : Fin 2 := 1 - e

@[simp] theorem otherEndpoint_zero : otherEndpoint 0 = (1 : Fin 2) := by
  rfl

@[simp] theorem otherEndpoint_one : otherEndpoint 1 = (0 : Fin 2) := by
  rfl

@[simp] theorem otherEndpoint_ne_self (e : Fin 2) : otherEndpoint e ≠ e := by
  fin_cases e <;> decide

@[simp] theorem otherEndpoint_otherEndpoint (e : Fin 2) :
    otherEndpoint (otherEndpoint e) = e := by
  fin_cases e <;> decide

/-- Exactly one endpoint is true in one block. -/
def pairOrientationChoice (t : ℕ) (x : BoolSeq (t * 2)) (b : Fin t) : Prop :=
  (x (mkCoord t b 0) = true ∧ x (mkCoord t b 1) = false) ∨
  (x (mkCoord t b 0) = false ∧ x (mkCoord t b 1) = true)

/-- Global transversal condition: each `2`-block contributes exactly one endpoint. -/
def pairTransversal (t : ℕ) (x : BoolSeq (t * 2)) : Prop :=
  ∀ b : Fin t, pairOrientationChoice t x b

theorem pairOrientationChoice_values_ne
    {t : ℕ} {x : BoolSeq (t * 2)} {b : Fin t}
    (h : pairOrientationChoice t x b) :
    x (mkCoord t b 0) ≠ x (mkCoord t b 1) := by
  rcases h with h | h <;> simp [h.1, h.2]

/-- Boolean-to-`ZMod 2` bit. -/
def zbit (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem zbit_true : zbit true = (1 : ZMod 2) := by simp [zbit]
@[simp] theorem zbit_false : zbit false = (0 : ZMod 2) := by simp [zbit]

/-- Endpoint cast to `ZMod 2`. -/
abbrev endpointBit (e : Fin 2) : ZMod 2 := (e : ZMod 2)

@[simp] theorem endpointBit_zero : endpointBit 0 = (0 : ZMod 2) := rfl
@[simp] theorem endpointBit_one : endpointBit 1 = (1 : ZMod 2) := rfl

theorem endpointBit_eq_add_one_of_ne {e0 e1 : Fin 2} (h : e0 ≠ e1) :
    endpointBit e1 = endpointBit e0 + 1 := by
  fin_cases e0 <;> fin_cases e1
  · exact False.elim (h rfl)
  · simp [endpointBit]
  · change (0 : ZMod 2) = 1 + 1
    decide
  · exact False.elim (h rfl)

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

@[simp] theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  decide

theorem zbit_eq_endpointBit (e : Fin 2) :
    zbit (decide (e = 1)) = endpointBit e := by
  fin_cases e <;> simp [zbit, endpointBit]

/-- Orientation vector of a row: endpoint-`1` bit in each block. -/
def orientationVector (t : ℕ) (x : BoolSeq (t * 2)) : Fin t → ZMod 2 :=
  fun b => zbit (x (mkCoord t b 1))

/-- Canonical code row for vector `v`: endpoint bit + code bit is `0`. -/
def codeRow (t : ℕ) (v : Fin t → ZMod 2) : BoolSeq (t * 2) :=
  fun i => decide (endpointBit (endpointIndex t i) + v (blockIndex t i) = 0)

@[simp] theorem codeRow_mkCoord (t : ℕ) (v : Fin t → ZMod 2) (b : Fin t) (e : Fin 2) :
    codeRow t v (mkCoord t b e) = decide (endpointBit e + v b = 0) := by
  simp [codeRow]

@[simp] theorem codeRow_mkCoord_zero (t : ℕ) (v : Fin t → ZMod 2) (b : Fin t) :
    codeRow t v (mkCoord t b 0) = decide (v b = 0) := by
  simp [codeRow_mkCoord, add_comm]

@[simp] theorem codeRow_mkCoord_one (t : ℕ) (v : Fin t → ZMod 2) (b : Fin t) :
    codeRow t v (mkCoord t b 1) = decide (v b = 1) := by
  rcases zmod2_eq_zero_or_one (v b) with hv0 | hv1
  · simp [codeRow_mkCoord, hv0]
  · simp [codeRow_mkCoord, hv1]

theorem codeRow_pairTransversal (t : ℕ) (v : Fin t → ZMod 2) :
    pairTransversal t (codeRow t v) := by
  intro b
  rcases zmod2_eq_zero_or_one (v b) with hv0 | hv1
  · left
    constructor <;> simp [codeRow_mkCoord, hv0]
  · right
    constructor
    · simp [codeRow_mkCoord, hv1]
    · simp [codeRow_mkCoord, hv1]

@[simp] theorem orientationVector_codeRow (t : ℕ) (v : Fin t → ZMod 2) :
    orientationVector t (codeRow t v) = v := by
  funext b
  rcases zmod2_eq_zero_or_one (v b) with hv0 | hv1
  · simp [orientationVector, codeRow_mkCoord_one, zbit, hv0]
  · simp [orientationVector, codeRow_mkCoord_one, zbit, hv1]

theorem codeRow_injective (t : ℕ) :
    Function.Injective (codeRow t) := by
  intro v w hEq
  have hOrient : orientationVector t (codeRow t v) = orientationVector t (codeRow t w) := by
    simpa [hEq]
  simpa [orientationVector_codeRow] using hOrient

/-- Code channel. -/
def codeMarker (t : ℕ) (C : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    Set (BoolSeq (t * 2)) :=
  {x | ∃ v ∈ C, x = codeRow t v}

/-- Rigidifier row: prefix-full, one partial block, suffix-empty. -/
def rigidifierRow (t : ℕ) (k : Fin t) (e : Fin 2) : BoolSeq (t * 2) :=
  fun i =>
    if hLt : (blockIndex t i).val < k.val then true
    else if hEq : blockIndex t i = k then decide (endpointIndex t i = e)
    else false

@[simp] theorem rigidifierRow_mkCoord
    (t : ℕ) (k b : Fin t) (e ep : Fin 2) :
    rigidifierRow t k e (mkCoord t b ep) =
      (if hLt : b.val < k.val then true
      else if hEq : b = k then decide (ep = e)
      else false) := by
  simp [rigidifierRow]

theorem rigidifierRow_full_of_lt
    {t : ℕ} {k b : Fin t} {e : Fin 2}
    (hbk : b.val < k.val) :
    rigidifierRow t k e (mkCoord t b 0) = true ∧
      rigidifierRow t k e (mkCoord t b 1) = true := by
  constructor <;> simp [rigidifierRow_mkCoord, hbk]

theorem rigidifierRow_empty_of_gt
    {t : ℕ} {k b : Fin t} {e : Fin 2}
    (hkb : k.val < b.val) :
    rigidifierRow t k e (mkCoord t b 0) = false ∧
      rigidifierRow t k e (mkCoord t b 1) = false := by
  have hNotLt : ¬ b.val < k.val := not_lt.mpr hkb.le
  have hNe : b ≠ k := by
    intro hEq
    exact (lt_irrefl k.val) (by simpa [hEq] using hkb)
  constructor <;> simp [rigidifierRow_mkCoord, hNotLt, hNe]

theorem rigidifierRow_partial_at_k
    (t : ℕ) (k : Fin t) (e : Fin 2) :
    rigidifierRow t k e (mkCoord t k e) = true ∧
      rigidifierRow t k e (mkCoord t k (otherEndpoint e)) = false := by
  constructor
  · simp [rigidifierRow_mkCoord]
  · simp [rigidifierRow_mkCoord, otherEndpoint_ne_self]

theorem rigidifierRow_pair_values_ne_at_k
    (t : ℕ) (k : Fin t) (e : Fin 2) :
    rigidifierRow t k e (mkCoord t k 0) ≠
      rigidifierRow t k e (mkCoord t k 1) := by
  fin_cases e <;> simp [rigidifierRow_mkCoord]

theorem rigidifierRow_pair_values_ne_iff
    (t : ℕ) (k b : Fin t) (e : Fin 2) :
    rigidifierRow t k e (mkCoord t b 0) ≠ rigidifierRow t k e (mkCoord t b 1) ↔ b = k := by
  by_cases hbk : b = k
  · subst b
    constructor
    · intro _
      rfl
    · intro _
      exact rigidifierRow_pair_values_ne_at_k t k e
  · constructor
    · intro hNe
      by_cases hlt : b.val < k.val
      · have hfull := rigidifierRow_full_of_lt (k := k) (e := e) hlt
        exact False.elim (hNe (by simpa [hfull.1, hfull.2]))
      · have hge : k.val ≤ b.val := Nat.le_of_not_gt hlt
        have hgt : k.val < b.val := lt_of_le_of_ne hge (by
          intro hEqVal
          apply hbk
          exact Fin.ext hEqVal.symm)
        have hempty := rigidifierRow_empty_of_gt (k := k) (e := e) hgt
        exact False.elim (hNe (by simpa [hempty.1, hempty.2]))
    · intro hbEq
      exact (hbk hbEq).elim

/-- Rigidifier channel (`k ≥ 1` excludes singleton headers). -/
def rigidifierMarker (t : ℕ) : Set (BoolSeq (t * 2)) :=
  {x | ∃ k : Fin t, 1 ≤ k.val ∧ ∃ e : Fin 2, x = rigidifierRow t k e}

/-- Full marker family: code channel + rigidifier channel. -/
def linearParityMarker (t : ℕ) (C : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    Set (BoolSeq (t * 2)) :=
  codeMarker t C ∪ rigidifierMarker t

/-- Block-pointwise condition (`σ` fixes every block index). -/
def blockPointwise (t : ℕ) (σ : Equiv.Perm (Fin (t * 2))) : Prop :=
  ∀ b : Fin t, ∀ e : Fin 2, blockIndex t (σ (mkCoord t b e)) = b

theorem endpointIndex_ne_of_same_block_ne
    {t : ℕ} {i j : Fin (t * 2)}
    (hBlock : blockIndex t i = blockIndex t j) (hNe : i ≠ j) :
    endpointIndex t i ≠ endpointIndex t j := by
  intro hEnd
  apply hNe
  rw [← mkCoord_block_endpoint t i, ← mkCoord_block_endpoint t j]
  simp [hBlock, hEnd]

theorem decide_endpoint_eq_ne
    {a b e : Fin 2} (h : a ≠ b) :
    decide (a = e) ≠ decide (b = e) := by
  fin_cases a <;> fin_cases b <;> fin_cases e <;> simp at h ⊢

theorem rigidifierRow_rightAct_values_ne_at_k_of_blockPointwise
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hPoint : blockPointwise t σ)
    (k : Fin t) (e : Fin 2) :
    ((rigidifierRow t k e).rightAct σ) (mkCoord t k 0) ≠
      ((rigidifierRow t k e).rightAct σ) (mkCoord t k 1) := by
  have hBlk0 : blockIndex t (σ (mkCoord t k 0)) = k := hPoint k 0
  have hBlk1 : blockIndex t (σ (mkCoord t k 1)) = k := hPoint k 1
  have hNeImg : σ (mkCoord t k 0) ≠ σ (mkCoord t k 1) := by
    intro hEq
    exact mkCoord_zero_ne_one t k (σ.injective hEq)
  have hEndNe :
      endpointIndex t (σ (mkCoord t k 0)) ≠ endpointIndex t (σ (mkCoord t k 1)) :=
    endpointIndex_ne_of_same_block_ne (by simpa [hBlk0, hBlk1]) hNeImg
  have hDec :
      decide (endpointIndex t (σ (mkCoord t k 0)) = e) ≠
        decide (endpointIndex t (σ (mkCoord t k 1)) = e) :=
    decide_endpoint_eq_ne hEndNe
  simpa [BoolSeq.rightAct, rigidifierRow, hBlk0, hBlk1] using hDec

theorem rigidifierMarker_rightAct_of_blockPointwise
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hPoint : blockPointwise t σ) :
    ∀ {x : BoolSeq (t * 2)}, x ∈ rigidifierMarker t → x.rightAct σ ∈ rigidifierMarker t := by
  intro x hx
  rcases hx with ⟨k, hk, e, rfl⟩
  let e' : Fin 2 := endpointIndex t (σ⁻¹ (mkCoord t k e))
  refine ⟨k, hk, e', ?_⟩
  funext i
  rw [← mkCoord_block_endpoint t i]
  by_cases hLt : (blockIndex t i).val < k.val
  · have hBlk :
        blockIndex t (σ (mkCoord t (blockIndex t i) (endpointIndex t i))) = blockIndex t i :=
      hPoint (blockIndex t i) (endpointIndex t i)
    have hBlkI : blockIndex t (σ i) = blockIndex t i := by
      simpa [mkCoord_block_endpoint] using hBlk
    have hLtσ : (blockIndex t (σ i)).val < k.val := by
      simpa [hBlkI] using hLt
    have hL : ((rigidifierRow t k e).rightAct σ) (mkCoord t (blockIndex t i) (endpointIndex t i)) = true := by
      simp [BoolSeq.rightAct, rigidifierRow, hLtσ]
    have hR : rigidifierRow t k e' (mkCoord t (blockIndex t i) (endpointIndex t i)) = true := by
      simp [rigidifierRow, hLt]
    rw [hL, hR]
  · by_cases hEq : blockIndex t i = k
    · have hEq' : blockIndex t i = k := hEq
      have hIdxCoord :
          mkCoord t (blockIndex t i) (endpointIndex t i) =
            mkCoord t k (endpointIndex t i) := by
        simp [hEq']
      rw [hIdxCoord]
      have hBlk0 : blockIndex t (σ (mkCoord t k (endpointIndex t i))) = k :=
        hPoint k (endpointIndex t i)
      have hNotLt0 : ¬ (blockIndex t (σ (mkCoord t k (endpointIndex t i)))).val < k.val := by
        simpa [hBlk0]
      have hProp :
          endpointIndex t (σ (mkCoord t k (endpointIndex t i))) = e ↔
            endpointIndex t i = e' := by
        constructor
        · intro hEnd
          have hCoord : σ (mkCoord t k (endpointIndex t i)) = mkCoord t k e := by
            rw [← mkCoord_block_endpoint t (σ (mkCoord t k (endpointIndex t i)))]
            simp [hBlk0, hEnd]
          have hInv : mkCoord t k (endpointIndex t i) = σ⁻¹ (mkCoord t k e) := by
            simpa using congrArg (fun z => σ⁻¹ z) hCoord
          simpa [e'] using congrArg (endpointIndex t) hInv
        · intro hEnd
          have hBlkInv : blockIndex t (σ⁻¹ (mkCoord t k e)) = k := by
            let j : Fin (t * 2) := σ⁻¹ (mkCoord t k e)
            have hBlockJ : blockIndex t (σ j) = blockIndex t j := by
              have hPt := hPoint (blockIndex t j) (endpointIndex t j)
              simpa [mkCoord_block_endpoint] using hPt
            have hTarget : blockIndex t (σ j) = k := by
              simp [j]
            exact hBlockJ.symm.trans hTarget
          have hCoordInv : mkCoord t k (endpointIndex t i) = σ⁻¹ (mkCoord t k e) := by
            have hEndEq :
                endpointIndex t i = endpointIndex t (σ⁻¹ (mkCoord t k e)) := by
              simpa [e'] using hEnd
            have hCoordInv0 :
                mkCoord t k (endpointIndex t (σ⁻¹ (mkCoord t k e))) = σ⁻¹ (mkCoord t k e) := by
              calc
                mkCoord t k (endpointIndex t (σ⁻¹ (mkCoord t k e)))
                    = mkCoord t (blockIndex t (σ⁻¹ (mkCoord t k e)))
                        (endpointIndex t (σ⁻¹ (mkCoord t k e))) := by
                          rw [hBlkInv]
                _ = σ⁻¹ (mkCoord t k e) := mkCoord_block_endpoint t (σ⁻¹ (mkCoord t k e))
            calc
              mkCoord t k (endpointIndex t i)
                  = mkCoord t k (endpointIndex t (σ⁻¹ (mkCoord t k e))) := by
                      simp [hEndEq]
              _ = σ⁻¹ (mkCoord t k e) := hCoordInv0
          have hCoord : σ (mkCoord t k (endpointIndex t i)) = mkCoord t k e := by
            simpa using congrArg σ hCoordInv
          simpa using congrArg (endpointIndex t) hCoord
      have hL :
          ((rigidifierRow t k e).rightAct σ) (mkCoord t k (endpointIndex t i)) =
            decide (endpointIndex t (σ (mkCoord t k (endpointIndex t i))) = e) := by
        simp [BoolSeq.rightAct, rigidifierRow, hBlk0]
      have hR :
          rigidifierRow t k e' (mkCoord t k (endpointIndex t i)) =
            decide (endpointIndex t i = e') := by
        simp [rigidifierRow]
      have hDecEq :
          decide (endpointIndex t (σ (mkCoord t k (endpointIndex t i))) = e) =
            decide (endpointIndex t i = e') := by
        by_cases hp : endpointIndex t (σ (mkCoord t k (endpointIndex t i))) = e
        · have hq : endpointIndex t i = e' := (hProp.mp hp)
          have hp' : endpointIndex t (σ (mkCoord t k e')) = e := by
            simpa [hq] using hp
          simp [hp', hq]
        · have hq : ¬ endpointIndex t i = e' := by
            intro hq
            exact hp (hProp.mpr hq)
          simp [hp, hq]
      calc
        ((rigidifierRow t k e).rightAct σ) (mkCoord t k (endpointIndex t i))
            = decide (endpointIndex t (σ (mkCoord t k (endpointIndex t i))) = e) := hL
        _ = decide (endpointIndex t i = e') := hDecEq
        _ = rigidifierRow t k e' (mkCoord t k (endpointIndex t i)) := hR.symm
    · have hgt : k.val < (blockIndex t i).val := lt_of_le_of_ne (Nat.le_of_not_gt hLt) (by
          intro hEqVal
          apply hEq
          exact (Fin.ext hEqVal).symm)
      have hBlkI : blockIndex t (σ i) = blockIndex t i := by
        have hBlk :
            blockIndex t (σ (mkCoord t (blockIndex t i) (endpointIndex t i))) = blockIndex t i :=
          hPoint (blockIndex t i) (endpointIndex t i)
        simpa [mkCoord_block_endpoint] using hBlk
      have hNotLtI : ¬ (blockIndex t (σ i)).val < k.val := by
        simpa [hBlkI] using not_lt.mpr hgt.le
      have hNeI : blockIndex t (σ i) ≠ k := by
        intro hEq'
        have hkEq : blockIndex t i = k := by
          simpa [hBlkI] using hEq'
        have : k.val < k.val := by
          simpa [hkEq] using hgt
        exact (lt_irrefl k.val) this
      have hL :
          ((rigidifierRow t k e).rightAct σ) (mkCoord t (blockIndex t i) (endpointIndex t i)) = false := by
        simp [BoolSeq.rightAct, rigidifierRow, hNotLtI, hNeI]
      have hR : rigidifierRow t k e' (mkCoord t (blockIndex t i) (endpointIndex t i)) = false := by
        simp [rigidifierRow, hLt, hEq]
      rw [hL, hR]

/-- Induced block image map from endpoint `0`. -/
def blockImage (t : ℕ) (σ : Equiv.Perm (Fin (t * 2))) (b : Fin t) : Fin t :=
  blockIndex t (σ (mkCoord t b 0))

/-- Blockwise sign vector: endpoint image of `(b,0)` viewed in `ZMod 2`. -/
def blockSignVector (t : ℕ) (σ : Equiv.Perm (Fin (t * 2))) : Fin t → ZMod 2 :=
  fun b => endpointBit (endpointIndex t (σ (mkCoord t b 0)))

theorem blockImage_one (t : ℕ) :
    blockImage t (1 : Equiv.Perm (Fin (t * 2))) = id := by
  funext b
  simp [blockImage]

theorem blockSignVector_one (t : ℕ) :
    blockSignVector t (1 : Equiv.Perm (Fin (t * 2))) = 0 := by
  funext b
  simp [blockSignVector, endpointBit]

theorem blockIndex_sigma_mkCoord_one_eq_blockImage
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t))
    (b : Fin t) :
    blockIndex t (σ (mkCoord t b 1)) = blockImage t σ b := by
  have hRel : (twoBlockRelation t).r (mkCoord t b 0) (mkCoord t b 1) := by
    simp [twoBlockRelation]
  have hRelσ : (twoBlockRelation t).r (σ (mkCoord t b 0)) (σ (mkCoord t b 1)) :=
    (hσ (mkCoord t b 0) (mkCoord t b 1)).1 hRel
  simpa [twoBlockRelation, blockImage] using hRelσ.symm

theorem blockImage_injective
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t)) :
    Function.Injective (blockImage t σ) := by
  intro b1 b2 hEq
  have hRelσ : (twoBlockRelation t).r (σ (mkCoord t b1 0)) (σ (mkCoord t b2 0)) := by
    simpa [twoBlockRelation, blockImage, hEq]
  have hRel : (twoBlockRelation t).r (mkCoord t b1 0) (mkCoord t b2 0) :=
    (hσ (mkCoord t b1 0) (mkCoord t b2 0)).2 hRelσ
  simpa [twoBlockRelation] using hRel

theorem blockImage_surjective
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t)) :
    Function.Surjective (blockImage t σ) := by
  intro c
  let i : Fin (t * 2) := σ⁻¹ (mkCoord t c 0)
  let b : Fin t := blockIndex t i
  have hRel : (twoBlockRelation t).r i (mkCoord t b 0) := by
    simp [twoBlockRelation, b]
  have hRelσ : (twoBlockRelation t).r (σ i) (σ (mkCoord t b 0)) :=
    (hσ i (mkCoord t b 0)).1 hRel
  refine ⟨b, ?_⟩
  have hEq : blockIndex t (σ i) = blockIndex t (σ (mkCoord t b 0)) := hRelσ
  have hLeft : blockIndex t (σ i) = c := by
    simp [i]
  have : blockIndex t (σ (mkCoord t b 0)) = c := by
    exact hEq.symm.trans hLeft
  simpa [blockImage] using this

theorem blockImage_bijective
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t)) :
    Function.Bijective (blockImage t σ) :=
  ⟨blockImage_injective hσ, blockImage_surjective hσ⟩

theorem blockPointwise_of_blockImage_eq_id
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t))
    (hImg : blockImage t σ = id) :
    blockPointwise t σ := by
  intro b e
  fin_cases e
  · have h := congrArg (fun f => f b) hImg
    simpa [blockImage] using h
  · simpa [hImg] using blockIndex_sigma_mkCoord_one_eq_blockImage (t := t) hσ b

theorem blockPointwise_mul
    {t : ℕ} {σ τ : Equiv.Perm (Fin (t * 2))}
    (hσ : blockPointwise t σ) (hτ : blockPointwise t τ) :
    blockPointwise t (σ * τ) := by
  intro b e
  let eτ : Fin 2 := endpointIndex t (τ (mkCoord t b e))
  have hτCoord : τ (mkCoord t b e) = mkCoord t b eτ := by
    have hMk := (mkCoord_block_endpoint t (τ (mkCoord t b e))).symm
    simpa [eτ, hτ b e] using hMk
  calc
    blockIndex t ((σ * τ) (mkCoord t b e))
        = blockIndex t (σ (τ (mkCoord t b e))) := rfl
    _ = blockIndex t (σ (mkCoord t b eτ)) := by
          simpa [hτCoord]
    _ = b := hσ b eτ

theorem blockPointwise_inv
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : blockPointwise t σ) :
    blockPointwise t σ⁻¹ := by
  intro b e
  let j : Fin (t * 2) := σ⁻¹ (mkCoord t b e)
  have hBlock : blockIndex t (σ j) = blockIndex t j := by
    have hPoint := hσ (blockIndex t j) (endpointIndex t j)
    simpa [mkCoord_block_endpoint] using hPoint
  have hTarget : blockIndex t (σ j) = b := by
    simp [j]
  have : blockIndex t j = b := hBlock.symm.trans hTarget
  simpa [j] using this

theorem endpointBit_sigma_affine
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hPoint : blockPointwise t σ)
    (b : Fin t) (e : Fin 2) :
    endpointBit (endpointIndex t (σ (mkCoord t b e))) =
      endpointBit e + blockSignVector t σ b := by
  fin_cases e
  · simp [blockSignVector]
  · have hNeImg :
        σ (mkCoord t b 0) ≠ σ (mkCoord t b 1) := by
      intro hEq
      exact mkCoord_zero_ne_one t b (σ.injective hEq)
    have hEndNe :
        endpointIndex t (σ (mkCoord t b 0)) ≠ endpointIndex t (σ (mkCoord t b 1)) := by
      apply endpointIndex_ne_of_same_block_ne
      · simpa [hPoint b 0, hPoint b 1]
      · exact hNeImg
    have hStep :
        endpointBit (endpointIndex t (σ (mkCoord t b 1))) =
          endpointBit (endpointIndex t (σ (mkCoord t b 0))) + 1 :=
      endpointBit_eq_add_one_of_ne hEndNe
    calc
      endpointBit (endpointIndex t (σ (mkCoord t b 1)))
          = endpointBit (endpointIndex t (σ (mkCoord t b 0))) + 1 := hStep
      _ = endpointBit 1 + blockSignVector t σ b := by
            simp [blockSignVector, add_comm, add_left_comm, add_assoc]

theorem blockSignVector_mul
    {t : ℕ} {σ τ : Equiv.Perm (Fin (t * 2))}
    (hσ : blockPointwise t σ) (hτ : blockPointwise t τ) :
    blockSignVector t (σ * τ) = blockSignVector t τ + blockSignVector t σ := by
  funext b
  let eτ : Fin 2 := endpointIndex t (τ (mkCoord t b 0))
  have hτCoord : τ (mkCoord t b 0) = mkCoord t b eτ := by
    have hMk := (mkCoord_block_endpoint t (τ (mkCoord t b 0))).symm
    simpa [eτ, hτ b 0] using hMk
  calc
    blockSignVector t (σ * τ) b
        = endpointBit (endpointIndex t (σ (τ (mkCoord t b 0)))) := rfl
    _ = endpointBit (endpointIndex t (σ (mkCoord t b eτ))) := by
          simpa [hτCoord]
    _ = endpointBit eτ + blockSignVector t σ b :=
          endpointBit_sigma_affine (t := t) hσ b eτ
    _ = blockSignVector t τ b + blockSignVector t σ b := by
          simp [blockSignVector, eτ]

theorem blockSignVector_inv
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : blockPointwise t σ) :
    blockSignVector t σ⁻¹ = - blockSignVector t σ := by
  funext b
  have hMul := congrArg (fun v => v b)
    (blockSignVector_mul (t := t) (σ := σ) (τ := σ⁻¹) hσ (blockPointwise_inv hσ))
  have hOne : blockSignVector t (σ * σ⁻¹) b = 0 := by
    simpa [blockSignVector, endpointBit]
  have hAddZero : blockSignVector t σ⁻¹ b + blockSignVector t σ b = 0 := by
    exact hMul.symm.trans hOne
  exact eq_neg_of_add_eq_zero_left hAddZero

theorem codeRow_rightAct_of_blockPointwise
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : blockPointwise t σ)
    (v : Fin t → ZMod 2) :
    (codeRow t v).rightAct σ = codeRow t (v + blockSignVector t σ) := by
  funext i
  let b : Fin t := blockIndex t i
  let e : Fin 2 := endpointIndex t i
  have hi : mkCoord t b e = i := by
    simpa [b, e] using mkCoord_block_endpoint t i
  have hBlk : blockIndex t (σ i) = b := by
    simpa [hi, b, e] using hσ b e
  have hEnd : endpointBit (endpointIndex t (σ i)) = endpointBit e + blockSignVector t σ b := by
    simpa [hi, b, e] using endpointBit_sigma_affine (t := t) hσ b e
  simp [BoolSeq.rightAct, codeRow, hBlk, hEnd, b, e, Pi.add_apply, add_assoc, add_left_comm, add_comm]

/-- Independent linear parity kernel (definition does not mention `relationStabilizer`). -/
def linearParityKernel (t : ℕ) (C : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    Subgroup (Equiv.Perm (Fin (t * 2))) where
  carrier := {σ |
    σ ∈ blockStabilizer (twoBlockRelation t) ∧
      blockPointwise t σ ∧
      blockSignVector t σ ∈ C}
  one_mem' := by
    refine ⟨(blockStabilizer (twoBlockRelation t)).one_mem, ?_, ?_⟩
    · intro b e
      simp
    · simpa [blockSignVector_one] using C.zero_mem
  mul_mem' := by
    intro σ τ hσ hτ
    refine ⟨(blockStabilizer (twoBlockRelation t)).mul_mem hσ.1 hτ.1, ?_, ?_⟩
    · exact blockPointwise_mul hσ.2.1 hτ.2.1
    · rw [blockSignVector_mul hσ.2.1 hτ.2.1]
      exact C.add_mem hτ.2.2 hσ.2.2
  inv_mem' := by
    intro σ hσ
    refine ⟨(blockStabilizer (twoBlockRelation t)).inv_mem hσ.1, ?_, ?_⟩
    · exact blockPointwise_inv hσ.2.1
    · rw [blockSignVector_inv hσ.2.1]
      exact C.neg_mem hσ.2.2

@[simp] theorem mem_linearParityKernel_iff
    {t : ℕ} {C : Submodule (ZMod 2) (Fin t → ZMod 2)}
    (σ : Equiv.Perm (Fin (t * 2))) :
    σ ∈ linearParityKernel t C ↔
      σ ∈ blockStabilizer (twoBlockRelation t) ∧
      blockPointwise t σ ∧
      blockSignVector t σ ∈ C := Iff.rfl

theorem rigidifierRow_not_pairTransversal
    {t : ℕ} {k : Fin t} {e : Fin 2}
    (hk : 1 ≤ k.val) :
    ¬ pairTransversal t (rigidifierRow t k e) := by
  intro hTrans
  have h0lt : 0 < k.val := lt_of_lt_of_le (Nat.succ_pos 0) hk
  let b0 : Fin t := ⟨0, lt_trans h0lt k.is_lt⟩
  have hLt0 : b0.val < k.val := by
    simpa [b0] using h0lt
  have hFull := rigidifierRow_full_of_lt (k := k) (e := e) hLt0
  have hNe : rigidifierRow t k e (mkCoord t b0 0) ≠
      rigidifierRow t k e (mkCoord t b0 1) :=
    pairOrientationChoice_values_ne (hTrans b0)
  exact hNe (by simpa [hFull.1, hFull.2])

theorem codeRow_block_values_ne
    (t : ℕ) (v : Fin t → ZMod 2) (b : Fin t) :
    codeRow t v (mkCoord t b 0) ≠ codeRow t v (mkCoord t b 1) := by
  exact pairOrientationChoice_values_ne (codeRow_pairTransversal t v b)

theorem rigidifierRow_has_full_block
    {t : ℕ} {k : Fin t} {e : Fin 2}
    (hk : 1 ≤ k.val) :
    ∃ b : Fin t,
      rigidifierRow t k e (mkCoord t b 0) = true ∧
      rigidifierRow t k e (mkCoord t b 1) = true := by
  have h0lt : 0 < k.val := lt_of_lt_of_le (Nat.succ_pos 0) hk
  let b0 : Fin t := ⟨0, lt_trans h0lt k.is_lt⟩
  have hLt0 : b0.val < k.val := by simpa [b0] using h0lt
  refine ⟨b0, ?_⟩
  simpa [b0] using rigidifierRow_full_of_lt (k := k) (e := e) hLt0

theorem codeMarker_not_rigidifier
    {t : ℕ} {C : Submodule (ZMod 2) (Fin t → ZMod 2)} {x : BoolSeq (t * 2)}
    (hx : x ∈ codeMarker t C) :
    x ∉ rigidifierMarker t := by
  intro hRigid
  rcases hx with ⟨v, -, rfl⟩
  rcases hRigid with ⟨k, hk, e, hEq⟩
  rcases rigidifierRow_has_full_block (k := k) (e := e) hk with ⟨b, hb0, hb1⟩
  have h0 : codeRow t v (mkCoord t b 0) = true := by rw [hEq]; exact hb0
  have h1 : codeRow t v (mkCoord t b 1) = true := by rw [hEq]; exact hb1
  exact codeRow_block_values_ne t v b (by simpa [h0, h1])

theorem codeRow_not_mem_rigidifierMarker
    {t : ℕ} (v : Fin t → ZMod 2) :
    codeRow t v ∉ rigidifierMarker t := by
  intro hRigid
  rcases hRigid with ⟨k, hk, e, hEq⟩
  rcases rigidifierRow_has_full_block (k := k) (e := e) hk with ⟨b, hb0, hb1⟩
  have h0 : codeRow t v (mkCoord t b 0) = true := by rw [hEq]; exact hb0
  have h1 : codeRow t v (mkCoord t b 1) = true := by rw [hEq]; exact hb1
  exact codeRow_block_values_ne t v b (by simpa [h0, h1])

theorem linearParityMarker_headerAvoiding
    {t : ℕ} (ht : 2 ≤ t)
    (C : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    HeaderAvoiding (linearParityMarker t C) := by
  intro i hi
  rcases hi with hCode | hRigid
  · rcases hCode with ⟨v, hvC, hEq⟩
    have hTrans : pairTransversal t (singletonHeader i) := by
      simpa [hEq] using codeRow_pairTransversal t v
    haveI : Nontrivial (Fin t) := (Fin.nontrivial_iff_two_le).2 ht
    rcases exists_ne (blockIndex t i) with ⟨b', hb'⟩
    have hChoice := hTrans b'
    have h0ne : mkCoord t b' 0 ≠ i := by
      intro hEq'
      exact hb' (by simpa using congrArg (blockIndex t) hEq')
    have h1ne : mkCoord t b' 1 ≠ i := by
      intro hEq'
      exact hb' (by simpa using congrArg (blockIndex t) hEq')
    rcases hChoice with h | h
    · have h0 : singletonHeader i (mkCoord t b' 0) = true := h.1
      have : mkCoord t b' 0 = i := by simpa [singletonHeader] using h0
      exact h0ne this
    · have h1 : singletonHeader i (mkCoord t b' 1) = true := h.2
      have : mkCoord t b' 1 = i := by simpa [singletonHeader] using h1
      exact h1ne this
  · rcases hRigid with ⟨k, hk, e, hEq⟩
    rcases rigidifierRow_has_full_block (k := k) (e := e) hk with ⟨b, hb0, hb1⟩
    have h0 : singletonHeader i (mkCoord t b 0) = true := by rw [hEq]; exact hb0
    have h1 : singletonHeader i (mkCoord t b 1) = true := by rw [hEq]; exact hb1
    have hi0 : mkCoord t b 0 = i := by simpa [singletonHeader] using h0
    have hi1 : mkCoord t b 1 = i := by simpa [singletonHeader] using h1
    exact mkCoord_zero_ne_one t b (hi0.trans hi1.symm)

theorem linearParityMarker_genuinePartial
    {t : ℕ} (ht : 2 ≤ t)
    (C : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    GenuinePartialBlockFamily (twoBlockRelation t) (linearParityMarker t C) := by
  intro x hx
  rcases hx with hCode | hRigid
  · rcases hCode with ⟨v, -, rfl⟩
    have htPos : 0 < t := lt_of_lt_of_le (by decide : 0 < 2) ht
    let b0 : Fin t := ⟨0, htPos⟩
    have hChoice := codeRow_pairTransversal t v b0
    rcases hChoice with h | h
    · refine ⟨mkCoord t b0 0, mkCoord t b0 1, ?_, h.1, h.2⟩
      simp [twoBlockRelation]
    · refine ⟨mkCoord t b0 1, mkCoord t b0 0, ?_, h.2, h.1⟩
      simp [twoBlockRelation]
  · rcases hRigid with ⟨k, hk, e, rfl⟩
    refine ⟨mkCoord t k e, mkCoord t k (otherEndpoint e), ?_, ?_, ?_⟩
    · simp [twoBlockRelation]
    · simpa using (rigidifierRow_partial_at_k t k e).1
    · simpa using (rigidifierRow_partial_at_k t k e).2

theorem rigidifierRow_full_iff_of_blockStabilizer
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t))
    (k b : Fin t) :
    ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) = true ∧
      ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) = true
      ↔ (blockImage t σ b).val < k.val := by
  constructor
  · intro hFull
    by_cases hlt : (blockImage t σ b).val < k.val
    · exact hlt
    · have hge : k.val ≤ (blockImage t σ b).val := Nat.le_of_not_gt hlt
      by_cases heq : blockImage t σ b = k
      · have h0 : rigidifierRow t k 0 (σ (mkCoord t b 0)) = true := by
          simpa [BoolSeq.rightAct] using hFull.1
        have h1 : rigidifierRow t k 0 (σ (mkCoord t b 1)) = true := by
          simpa [BoolSeq.rightAct] using hFull.2
        have hB0 : blockIndex t (σ (mkCoord t b 0)) = k := by
          simpa [blockImage, heq]
        have hB1 : blockIndex t (σ (mkCoord t b 1)) = k := by
          simpa [heq] using blockIndex_sigma_mkCoord_one_eq_blockImage (t := t) hσ b
        have hNotLt0 : ¬ (blockIndex t (σ (mkCoord t b 0))).val < k.val := by
          simpa [hB0]
        have hNotLt1 : ¬ (blockIndex t (σ (mkCoord t b 1))).val < k.val := by
          simpa [hB1]
        have hE0 : endpointIndex t (σ (mkCoord t b 0)) = 0 := by
          simpa [rigidifierRow, hNotLt0, hB0] using h0
        have hE1 : endpointIndex t (σ (mkCoord t b 1)) = 0 := by
          simpa [rigidifierRow, hNotLt1, hB1] using h1
        have hNe : σ (mkCoord t b 0) ≠ σ (mkCoord t b 1) := by
          intro hEq
          exact mkCoord_zero_ne_one t b (σ.injective hEq)
        have : endpointIndex t (σ (mkCoord t b 0)) ≠ endpointIndex t (σ (mkCoord t b 1)) :=
          endpointIndex_ne_of_same_block_ne
            (by simpa [hB0, hB1]) hNe
        exact False.elim (this (hE0.trans hE1.symm))
      · have hgt : k.val < (blockImage t σ b).val := lt_of_le_of_ne hge (Ne.symm <| by
            intro hEqVal
            apply heq
            exact Fin.ext hEqVal)
        have h0 : ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) = true := hFull.1
        have h0' : rigidifierRow t k 0 (σ (mkCoord t b 0)) = true := by
          simpa [BoolSeq.rightAct] using h0
        have hBlock0 : k.val < (blockIndex t (σ (mkCoord t b 0))).val := by
          simpa [blockImage] using hgt
        have hFalse0 : rigidifierRow t k 0 (σ (mkCoord t b 0)) = false := by
          have hNotLt : ¬ (blockIndex t (σ (mkCoord t b 0))).val < k.val := not_lt.mpr hBlock0.le
          have hNeBlock : blockIndex t (σ (mkCoord t b 0)) ≠ k := by
            intro hEq'
            exact (lt_irrefl k.val) (by simpa [hEq'] using hBlock0)
          simp [rigidifierRow, hNotLt, hNeBlock]
        exact False.elim (Bool.false_ne_true (hFalse0.symm.trans h0'))
  · intro hlt
    constructor
    · have hBlk : (blockIndex t (σ (mkCoord t b 0))).val < k.val := by
        simpa [blockImage] using hlt
      simp [BoolSeq.rightAct, rigidifierRow, hBlk]
    · have hBlk : (blockIndex t (σ (mkCoord t b 1))).val < k.val := by
        simpa [blockIndex_sigma_mkCoord_one_eq_blockImage (t := t) hσ b, blockImage] using hlt
      simp [BoolSeq.rightAct, rigidifierRow, hBlk]

theorem rigidifierRow_partial_iff_of_blockStabilizer
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t))
    (k b : Fin t) :
    ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) ≠
      ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1)
      ↔ blockImage t σ b = k := by
  constructor
  · intro hNe
    by_cases hlt : (blockImage t σ b).val < k.val
    · have hFull := (rigidifierRow_full_iff_of_blockStabilizer (t := t) hσ k b).2 hlt
      have hEqVal :
          ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) =
            ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) := by
        rw [hFull.1, hFull.2]
      exact False.elim (hNe hEqVal)
    · have hge : k.val ≤ (blockImage t σ b).val := Nat.le_of_not_gt hlt
      by_cases heq : blockImage t σ b = k
      · exact heq
      · have hgt : k.val < (blockImage t σ b).val := lt_of_le_of_ne hge (Ne.symm <| by
            intro hEqVal
            apply heq
            exact Fin.ext hEqVal)
        have h0 : ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) = false := by
          have hBlk : k.val < (blockIndex t (σ (mkCoord t b 0))).val := by
            simpa [blockImage] using hgt
          have hNotLt : ¬ (blockIndex t (σ (mkCoord t b 0))).val < k.val := not_lt.mpr hBlk.le
          have hNeBlock : blockIndex t (σ (mkCoord t b 0)) ≠ k := by
            intro hEq'
            exact (lt_irrefl k.val) (by simpa [hEq'] using hBlk)
          simp [BoolSeq.rightAct, rigidifierRow, hNotLt, hNeBlock]
        have h1 : ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) = false := by
          have hBlk : k.val < (blockIndex t (σ (mkCoord t b 1))).val := by
            simpa [blockIndex_sigma_mkCoord_one_eq_blockImage (t := t) hσ b, blockImage] using hgt
          have hNotLt : ¬ (blockIndex t (σ (mkCoord t b 1))).val < k.val := not_lt.mpr hBlk.le
          have hNeBlock : blockIndex t (σ (mkCoord t b 1)) ≠ k := by
            intro hEq'
            exact (lt_irrefl k.val) (by simpa [hEq'] using hBlk)
          simp [BoolSeq.rightAct, rigidifierRow, hNotLt, hNeBlock]
        have hEqVal :
            ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) =
              ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) := by
          rw [h0, h1]
        exact False.elim (hNe hEqVal)
  · intro hEq
    have hB1 : blockIndex t (σ (mkCoord t b 1)) = k := by
      simpa [hEq] using blockIndex_sigma_mkCoord_one_eq_blockImage (t := t) hσ b
    have hB0 : blockIndex t (σ (mkCoord t b 0)) = k := by
      simpa [blockImage, hEq]
    have hNotLt0 : ¬ (blockIndex t (σ (mkCoord t b 0))).val < k.val := by
      simpa [hB0]
    have hNotLt1 : ¬ (blockIndex t (σ (mkCoord t b 1))).val < k.val := by
      simpa [hB1]
    have hNeImg : σ (mkCoord t b 0) ≠ σ (mkCoord t b 1) := by
      intro h'
      exact mkCoord_zero_ne_one t b (σ.injective h')
    have hEndNe :
        endpointIndex t (σ (mkCoord t b 0)) ≠ endpointIndex t (σ (mkCoord t b 1)) :=
      endpointIndex_ne_of_same_block_ne (by simpa [hB0, hB1]) hNeImg
    have hEval0 :
        ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) =
          decide (endpointIndex t (σ (mkCoord t b 0)) = 0) := by
      simp [BoolSeq.rightAct, rigidifierRow, hNotLt0, hB0]
    have hEval1 :
        ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) =
          decide (endpointIndex t (σ (mkCoord t b 1)) = 0) := by
      simp [BoolSeq.rightAct, rigidifierRow, hNotLt1, hB1]
    have hDec :
        decide (endpointIndex t (σ (mkCoord t b 0)) = 0) ≠
          decide (endpointIndex t (σ (mkCoord t b 1)) = 0) :=
      decide_endpoint_eq_ne hEndNe
    intro hValEq
    have hDecEq :
        decide (endpointIndex t (σ (mkCoord t b 0)) = 0) =
          decide (endpointIndex t (σ (mkCoord t b 1)) = 0) := by
      calc
        decide (endpointIndex t (σ (mkCoord t b 0)) = 0)
            = ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) := hEval0.symm
        _ = ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) := hValEq
        _ = decide (endpointIndex t (σ (mkCoord t b 1)) = 0) := hEval1
    exact hDec hDecEq

theorem rigidifierRow_fullCount
    {t : ℕ} (k : Fin t) (e : Fin 2) :
    (Finset.univ.filter
      (fun b : Fin t =>
        rigidifierRow t k e (mkCoord t b 0) = true ∧
          rigidifierRow t k e (mkCoord t b 1) = true)).card = k.val := by
  have hEq :
      (Finset.univ.filter
        (fun b : Fin t =>
          rigidifierRow t k e (mkCoord t b 0) = true ∧
            rigidifierRow t k e (mkCoord t b 1) = true))
        =
      Finset.univ.filter (fun b : Fin t => b.val < k.val) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hPair
      by_cases hlt : b.val < k.val
      · exact hlt
      · have hge : k.val ≤ b.val := Nat.le_of_not_gt hlt
        by_cases hEqbk : b = k
        · have hNe := rigidifierRow_pair_values_ne_at_k t k e
          have : rigidifierRow t k e (mkCoord t b 0) ≠ rigidifierRow t k e (mkCoord t b 1) := by
            simpa [hEqbk] using hNe
          exact False.elim (this (by simpa [hPair.1, hPair.2]))
        · have hgt : k.val < b.val := lt_of_le_of_ne hge (by
            intro hEqVal
            apply hEqbk
            exact Fin.ext hEqVal.symm)
          have hempty := rigidifierRow_empty_of_gt (k := k) (e := e) hgt
          exact False.elim (Bool.false_ne_true (by simpa [hempty.1] using hPair.1.symm))
    · intro hlt
      exact rigidifierRow_full_of_lt (k := k) (e := e) hlt
  rw [hEq]
  simpa [Nat.min_eq_right k.is_lt.le] using
    (Fin.card_filter_val_lt (n := t) (m := k.val))

theorem rigidifierRow_rightAct_fullCount
    {t : ℕ} {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t))
    (k : Fin t) :
    (Finset.univ.filter
      (fun b : Fin t =>
        ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) = true ∧
          ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) = true)).card = k.val := by
  have hBij := blockImage_bijective (t := t) hσ
  have hEq1 :
      (Finset.univ.filter
        (fun b : Fin t =>
          ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) = true ∧
            ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) = true))
      =
      (Finset.univ.filter (fun b : Fin t => (blockImage t σ b).val < k.val)) := by
    ext b
    constructor
    · intro hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
      exact (rigidifierRow_full_iff_of_blockStabilizer (t := t) hσ k b).1
        ((Finset.mem_filter.mp hb).2)
    · intro hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
      exact (rigidifierRow_full_iff_of_blockStabilizer (t := t) hσ k b).2
        ((Finset.mem_filter.mp hb).2)
  rw [hEq1]
  have hPermCard :
      (Finset.univ.filter (fun b : Fin t => (blockImage t σ b).val < k.val)).card
        = (Finset.univ.filter (fun b : Fin t => b.val < k.val)).card := by
    classical
    refine Finset.card_bij (fun b hb => blockImage t σ b) ?_ ?_ ?_
    · intro b hb
      simpa using (Finset.mem_filter.mp hb).2
    · intro b1 hb1 b2 hb2 hEq
      exact blockImage_injective (t := t) hσ hEq
    · intro c hc
      rcases hBij.2 c with ⟨b, rfl⟩
      refine ⟨b, ?_, rfl⟩
      simpa using (Finset.mem_filter.mp hc).2
  rw [hPermCard]
  simpa [Nat.min_eq_right k.is_lt.le] using
    (Fin.card_filter_val_lt (n := t) (m := k.val))

theorem rigidifier_blockImage_fix_positive
    {t : ℕ} (ht : 2 ≤ t)
    {C : Submodule (ZMod 2) (Fin t → ZMod 2)}
    {σ : Equiv.Perm (Fin (t * 2))}
    (hBlock : σ ∈ blockStabilizer (twoBlockRelation t))
    (hRel : σ ∈ relationStabilizer (linearParityMarker t C)) :
    ∀ k : Fin t, 1 ≤ k.val → blockImage t σ k = k := by
  intro k hk
  have hRowMem : rigidifierRow t k 0 ∈ linearParityMarker t C := by
    right
    exact ⟨k, hk, 0, rfl⟩
  have hRowImg : (rigidifierRow t k 0).rightAct σ ∈ linearParityMarker t C :=
    (hRel (rigidifierRow t k 0)).1 hRowMem
  have hFullExists :
      ∃ b : Fin t,
        ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) = true ∧
          ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) = true := by
    let S : Finset (Fin t) :=
      Finset.univ.filter
        (fun b : Fin t =>
          ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) = true ∧
            ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) = true)
    have hCard : S.card = k.val := by
      simpa [S] using rigidifierRow_rightAct_fullCount (t := t) hBlock k
    have hPos : 0 < S.card := by
      rw [hCard]
      exact lt_of_lt_of_le (Nat.succ_pos 0) hk
    rcases Finset.card_pos.mp hPos with ⟨b, hb⟩
    exact ⟨b, (Finset.mem_filter.mp hb).2.1, (Finset.mem_filter.mp hb).2.2⟩
  have hNotCode : (rigidifierRow t k 0).rightAct σ ∉ codeMarker t C := by
    intro hCode
    rcases hCode with ⟨v, -, hEqv⟩
    rcases hFullExists with ⟨b, hb0, hb1⟩
    have hv0 : codeRow t v (mkCoord t b 0) = true := by rw [← hEqv]; exact hb0
    have hv1 : codeRow t v (mkCoord t b 1) = true := by rw [← hEqv]; exact hb1
    exact codeRow_block_values_ne t v b (by simpa [hv0, hv1])
  have hRowImgRigid : (rigidifierRow t k 0).rightAct σ ∈ rigidifierMarker t := by
    rcases hRowImg with hCode | hRigid
    · exact False.elim (hNotCode hCode)
    · exact hRigid
  rcases hRowImgRigid with ⟨k', hk', e', hEq⟩
  have hCardL : (Finset.univ.filter
      (fun b : Fin t =>
        ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) = true ∧
          ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) = true)).card = k.val :=
    rigidifierRow_rightAct_fullCount (t := t) hBlock k
  have hCardR : (Finset.univ.filter
      (fun b : Fin t =>
        rigidifierRow t k' e' (mkCoord t b 0) = true ∧
          rigidifierRow t k' e' (mkCoord t b 1) = true)).card = k'.val :=
    rigidifierRow_fullCount (t := t) k' e'
  have hCardEq : k'.val = k.val := by
    have hCardRows :
      (Finset.univ.filter
      (fun b : Fin t =>
        ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 0) = true ∧
          ((rigidifierRow t k 0).rightAct σ) (mkCoord t b 1) = true)).card
      =
      (Finset.univ.filter
        (fun b : Fin t =>
          rigidifierRow t k' e' (mkCoord t b 0) = true ∧
            rigidifierRow t k' e' (mkCoord t b 1) = true)).card := by
      rw [hEq]
    exact hCardR ▸ (hCardRows.symm.trans hCardL)
  have hkEq : k' = k := Fin.ext hCardEq
  have hPartK' : ((rigidifierRow t k 0).rightAct σ) (mkCoord t k' 0) ≠
      ((rigidifierRow t k 0).rightAct σ) (mkCoord t k' 1) := by
    rw [hEq]
    exact rigidifierRow_pair_values_ne_at_k t k' e'
  have hPart := (rigidifierRow_partial_iff_of_blockStabilizer (t := t) hBlock k k').1 hPartK'
  simpa [hkEq] using hPart

theorem blockImage_eq_id_of_mem_meet
    {t : ℕ} (ht : 2 ≤ t)
    {C : Submodule (ZMod 2) (Fin t → ZMod 2)}
    {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t) ⊓ relationStabilizer (linearParityMarker t C)) :
    blockImage t σ = id := by
  have htPos : 0 < t := lt_of_lt_of_le (by decide : 0 < 2) ht
  let b0 : Fin t := ⟨0, htPos⟩
  have hFixPos : ∀ k : Fin t, 1 ≤ k.val → blockImage t σ k = k :=
    rigidifier_blockImage_fix_positive (t := t) ht hσ.1 hσ.2
  have hInj := blockImage_injective (t := t) hσ.1
  funext b
  by_cases hb : b = b0
  · subst hb
    by_cases h0 : blockImage t σ b0 = b0
    · simpa [h0]
    · have hPos : 1 ≤ (blockImage t σ b0).val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by
          intro hZero
          exact h0 (Fin.ext hZero)))
      have hFix := hFixPos (blockImage t σ b0) hPos
      have : b0 = blockImage t σ b0 := hInj (by simpa [hFix] using hFix.symm)
      exact False.elim (h0 this.symm)
  · have hbPos : 1 ≤ b.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by
      intro hZero
      apply hb
      exact Fin.ext (by simpa [b0] using hZero)))
    exact hFixPos b hbPos

theorem blockPointwise_of_mem_meet
    {t : ℕ} (ht : 2 ≤ t)
    {C : Submodule (ZMod 2) (Fin t → ZMod 2)}
    {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t) ⊓ relationStabilizer (linearParityMarker t C)) :
    blockPointwise t σ :=
  blockPointwise_of_blockImage_eq_id (t := t) hσ.1
    (blockImage_eq_id_of_mem_meet (t := t) ht hσ)

theorem blockSignVector_mem_of_mem_meet
    {t : ℕ} (ht : 2 ≤ t)
    {C : Submodule (ZMod 2) (Fin t → ZMod 2)}
    {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ blockStabilizer (twoBlockRelation t) ⊓ relationStabilizer (linearParityMarker t C)) :
    blockSignVector t σ ∈ C := by
  let x0 : BoolSeq (t * 2) := codeRow t 0
  have hx0Code : x0 ∈ codeMarker t C := by
    refine ⟨0, C.zero_mem, rfl⟩
  have hx0 : x0 ∈ linearParityMarker t C := Or.inl hx0Code
  have hx0σ : x0.rightAct σ ∈ linearParityMarker t C := (hσ.2 x0).1 hx0
  have hPoint : blockPointwise t σ := blockPointwise_of_mem_meet (t := t) ht hσ
  have hAct : x0.rightAct σ = codeRow t (blockSignVector t σ) := by
    simpa [x0] using codeRow_rightAct_of_blockPointwise (t := t) hPoint (0 : Fin t → ZMod 2)
  have hMarkerCode : codeRow t (blockSignVector t σ) ∈ linearParityMarker t C := by
    simpa [hAct] using hx0σ
  have hNotRigid : codeRow t (blockSignVector t σ) ∉ rigidifierMarker t := by
    exact codeRow_not_mem_rigidifierMarker (t := t) (blockSignVector t σ)
  have hCodeMem : codeRow t (blockSignVector t σ) ∈ codeMarker t C := by
    rcases hMarkerCode with hCode | hRigid
    · exact hCode
    · exact False.elim (hNotRigid hRigid)
  rcases hCodeMem with ⟨v, hvC, hEq⟩
  have hvEq : v = blockSignVector t σ := by
    apply codeRow_injective (t := t)
    simpa [hEq]
  simpa [hvEq] using hvC

theorem linearParityMarker_rightAct_of_mem_linearParityKernel
    {t : ℕ} {C : Submodule (ZMod 2) (Fin t → ZMod 2)}
    {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ linearParityKernel t C) :
    ∀ {x : BoolSeq (t * 2)}, x ∈ linearParityMarker t C → x.rightAct σ ∈ linearParityMarker t C := by
  intro x hx
  rcases hx with hCode | hRigid
  · rcases hCode with ⟨v, hvC, rfl⟩
    left
    refine ⟨v + blockSignVector t σ, C.add_mem hvC hσ.2.2, ?_⟩
    simpa using codeRow_rightAct_of_blockPointwise (t := t) hσ.2.1 v
  · right
    exact rigidifierMarker_rightAct_of_blockPointwise (t := t) hσ.2.1 hRigid

theorem linearParityKernel_le_relationStabilizer
    {t : ℕ} {C : Submodule (ZMod 2) (Fin t → ZMod 2)}
    {σ : Equiv.Perm (Fin (t * 2))}
    (hσ : σ ∈ linearParityKernel t C) :
    σ ∈ relationStabilizer (linearParityMarker t C) := by
  intro x
  constructor
  · intro hx
    exact linearParityMarker_rightAct_of_mem_linearParityKernel (t := t) (C := C) hσ hx
  · intro hxσ
    have hInv : σ⁻¹ ∈ linearParityKernel t C := (linearParityKernel t C).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ linearParityMarker t C :=
      linearParityMarker_rightAct_of_mem_linearParityKernel (t := t) (C := C) hInv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

/-- Core exact meet theorem. -/
theorem linearParityKernel_meet_relationStabilizer_eq
    {t : ℕ} (ht : 2 ≤ t)
    (C : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    blockStabilizer (twoBlockRelation t) ⊓ relationStabilizer (linearParityMarker t C) =
      linearParityKernel t C := by
  apply le_antisymm
  · intro σ hσ
    exact ⟨hσ.1, blockPointwise_of_mem_meet (t := t) ht hσ,
      blockSignVector_mem_of_mem_meet (t := t) ht hσ⟩
  · intro σ hσ
    exact ⟨hσ.1, linearParityKernel_le_relationStabilizer (t := t) (C := C) hσ⟩

theorem two_mul_ne_zero_of_two_le {t : ℕ} (ht : 2 ≤ t) : (t * 2) ≠ 0 := by
  intro h
  have htPos : 0 < t := lt_of_lt_of_le (by decide : 0 < 2) ht
  have htNe : t ≠ 0 := Nat.ne_of_gt htPos
  rcases Nat.mul_eq_zero.mp h with ht0 | h2
  · exact htNe ht0
  · norm_num at h2

/-- Endpoint theorem for general linear code `C`. -/
theorem linearParityKernel_fpfRepresentable
    {t : ℕ} (ht : 2 ≤ t)
    (C : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    FPFRepresentable (linearParityKernel t C) := by
  letI : NeZero (t * 2) := ⟨two_mul_ne_zero_of_two_le ht⟩
  exact FPFRepresentable_of_blockStabilizer_inf_relationStabilizer_eq
    (r := twoBlockRelation t)
    (M := linearParityMarker t C)
    (G := linearParityKernel t C)
    (linearParityMarker_headerAvoiding (t := t) ht C)
    (linearParityMarker_genuinePartial (t := t) ht C)
    (linearParityKernel_meet_relationStabilizer_eq (t := t) ht C)

/-- Parity-check wrapper (`C = ker H`). -/
theorem linearParityKernel_fpfRepresentable_of_linearMap_ker
    {t : ℕ} (ht : 2 ≤ t)
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (H : (Fin t → ZMod 2) →ₗ[ZMod 2] W) :
    FPFRepresentable (linearParityKernel t (LinearMap.ker H)) :=
  linearParityKernel_fpfRepresentable (t := t) ht (LinearMap.ker H)

end

end LinearParityCoupledKernels
end PermGroupBoolean.Q2fpf

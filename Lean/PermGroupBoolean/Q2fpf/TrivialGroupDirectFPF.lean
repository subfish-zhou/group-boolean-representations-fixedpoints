import PermGroupBoolean.Q2fpf.ProductDirectFPF
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import Mathlib.Data.Fintype.Fin

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.ProductDirectFPF

variable {n : ℕ}

/-- Initial-prefix Boolean row: `i ↦ (i.val < k.val)`. -/
def initialPrefixRow (k : Fin (n + 1)) : BoolSeq n :=
  fun i => decide (i.val < k.val)

/-- Literal asymmetric relation consisting of all initial-prefix rows. -/
def initialPrefixRelation : Set (BoolSeq n) :=
  Set.range (initialPrefixRow (n := n))

@[simp] theorem initialPrefixRow_lambda_card (k : Fin (n + 1)) :
    (initialPrefixRow (n := n) k).lambda.card = k.val := by
  calc
    (initialPrefixRow (n := n) k).lambda.card
        = (Finset.univ.filter (fun i : Fin n => i.val < k.val)).card := by
            simp [BoolSeq.lambda, initialPrefixRow]
    _ = min n k.val := by
          simpa using (Fin.card_filter_val_lt (n := n) (m := k.val))
    _ = k.val := Nat.min_eq_right (Nat.le_of_lt_succ k.is_lt)

@[simp] theorem initialPrefixRow_rightAct_lambda_card
    (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    ((initialPrefixRow (n := n) k).rightAct σ).lambda.card = k.val := by
  calc
    ((initialPrefixRow (n := n) k).rightAct σ).lambda.card
        = (initialPrefixRow (n := n) k).lambda.card := by
            simpa [BoolSeq.lambda_rightAct]
    _ = k.val := initialPrefixRow_lambda_card (n := n) k

theorem initialPrefixRow_rightAct_eq_of_mem_relationStabilizer
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer (initialPrefixRelation (n := n)))
    (k : Fin (n + 1)) :
    (initialPrefixRow (n := n) k).rightAct σ = initialPrefixRow (n := n) k := by
  have hkMem : initialPrefixRow (n := n) k ∈ initialPrefixRelation (n := n) := ⟨k, rfl⟩
  have hkImg :
      (initialPrefixRow (n := n) k).rightAct σ ∈ initialPrefixRelation (n := n) :=
    (hσ (initialPrefixRow (n := n) k)).1 hkMem
  rcases hkImg with ⟨l, hl⟩
  have hCardImg : ((initialPrefixRow (n := n) k).rightAct σ).lambda.card = l.val := by
    rw [← hl]
    exact initialPrefixRow_lambda_card (n := n) l
  have hCardK : ((initialPrefixRow (n := n) k).rightAct σ).lambda.card = k.val :=
    initialPrefixRow_rightAct_lambda_card (n := n) k σ
  have hVal : l.val = k.val := by rw [← hCardImg, hCardK]
  have hlk : l = k := Fin.ext hVal
  calc
    (initialPrefixRow (n := n) k).rightAct σ = initialPrefixRow (n := n) l := hl.symm
    _ = initialPrefixRow (n := n) k := by simpa [hlk]

theorem eq_one_of_mem_initialPrefixRelation_stabilizer
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer (initialPrefixRelation (n := n))) :
    σ = 1 := by
  ext i
  let k0 : Fin (n + 1) := ⟨i.val, Nat.lt_trans i.is_lt (Nat.lt_succ_self n)⟩
  let k1 : Fin (n + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.is_lt⟩
  have hk0 :
      (initialPrefixRow (n := n) k0).rightAct σ = initialPrefixRow (n := n) k0 :=
    initialPrefixRow_rightAct_eq_of_mem_relationStabilizer (n := n) hσ k0
  have hk1 :
      (initialPrefixRow (n := n) k1).rightAct σ = initialPrefixRow (n := n) k1 :=
    initialPrefixRow_rightAct_eq_of_mem_relationStabilizer (n := n) hσ k1
  have hltDec : decide ((σ i).val < i.val + 1) = true := by
    have hEval := congrFun hk1 i
    simpa [BoolSeq.rightAct, initialPrefixRow, k1] using hEval
  have hNotLtDec : decide ((σ i).val < i.val) = false := by
    have hEval := congrFun hk0 i
    simpa [BoolSeq.rightAct, initialPrefixRow, k0] using hEval
  have hlt : (σ i).val < i.val + 1 := decide_eq_true_iff.mp hltDec
  have hNotLt : ¬ (σ i).val < i.val := decide_eq_false_iff_not.mp hNotLtDec
  have hge : i.val ≤ (σ i).val := Nat.le_of_not_lt hNotLt
  have hle : (σ i).val ≤ i.val := Nat.lt_succ_iff.mp hlt
  change (σ i).val = i.val
  exact Nat.le_antisymm hle hge

theorem relationStabilizer_initialPrefixRelation_eq_bot [NeZero n] :
    relationStabilizer (initialPrefixRelation (n := n)) =
      (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
  ext σ
  constructor
  · intro hσ
    rw [Subgroup.mem_bot]
    exact eq_one_of_mem_initialPrefixRelation_stabilizer (n := n) hσ
  · intro hσ
    rw [Subgroup.mem_bot] at hσ
    subst hσ
    exact (relationStabilizer (initialPrefixRelation (n := n))).one_mem

/-- An endpoint-swapping exact FPF witness for the trivial coordinate group. -/
noncomputable def trivialGroupEndpointSwapDatum (n : ℕ) [NeZero n] :
    IteratedProductDirectFPFDatum where
  arity := n
  map := relationDirectFPF (initialPrefixRelation (n := n))
  endpointSwap := by
    constructor
    · simp [relationDirectFPF, relationInterior]
    · simp [relationDirectFPF, relationInterior,
        PermGroupBoolean.Q2fpf.one_ne_zero (n := n)]
  fixedPointFree := relationDirectFPF_fixedPointFree (initialPrefixRelation (n := n))
  symGroup := ⊥
  sym_eq := by
    rw [Sym_relationDirectFPF_eq_relationStabilizer]
    exact relationStabilizer_initialPrefixRelation_eq_bot (n := n)

theorem trivialGroup_fpfRepresentable [NeZero n] :
    FPFRepresentable (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
  exact (trivialGroupEndpointSwapDatum n).toFPFRepresentable

end PermGroupBoolean.Q2fpf

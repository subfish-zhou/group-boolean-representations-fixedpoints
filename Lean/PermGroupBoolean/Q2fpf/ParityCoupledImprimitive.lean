import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.PartialBlockRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

/-- Explicit coordinate model for `3` macroblocks, each carrying `m` many
`2`-blocks. -/
abbrev ParityCoord (m : ℕ) : Type := ((Fin 3 × Fin 2) × Fin m)

/-- Explicit flattening equivalence into `Fin (6 * m)`. -/
def parityCoordEquiv (m : ℕ) : ParityCoord m ≃ Fin (6 * m) :=
  (Equiv.prodCongr (finProdFinEquiv (m := 3) (n := 2)) (Equiv.refl (Fin m))).trans
    (finProdFinEquiv (m := 6) (n := m))

/-- Constructor for flattened coordinates `(macro, endpoint, pair)`. -/
def mkCoord (m : ℕ) (a : Fin 3) (e : Fin 2) (b : Fin m) : Fin (6 * m) :=
  parityCoordEquiv m ((a, e), b)

/-- Inverse coordinate decoder from `Fin (6*m)`. -/
def coordOfFin (m : ℕ) (i : Fin (6 * m)) : ParityCoord m :=
  (parityCoordEquiv m).symm i

/-- Macroblock index (`0,1,2`) of a flattened coordinate. -/
def macroIndex (m : ℕ) (i : Fin (6 * m)) : Fin 3 :=
  (coordOfFin m i).1.1

/-- Endpoint index (`0/1`) inside a 2-block. -/
def endpointIndex (m : ℕ) (i : Fin (6 * m)) : Fin 2 :=
  (coordOfFin m i).1.2

/-- Pair index (`0..m-1`) inside a macroblock. -/
def pairIndex (m : ℕ) (i : Fin (6 * m)) : Fin m :=
  (coordOfFin m i).2

@[simp] theorem macroIndex_mkCoord (m : ℕ) (a : Fin 3) (e : Fin 2) (b : Fin m) :
    macroIndex m (mkCoord m a e b) = a := by
  simp [macroIndex, coordOfFin, mkCoord, parityCoordEquiv]

@[simp] theorem endpointIndex_mkCoord (m : ℕ) (a : Fin 3) (e : Fin 2) (b : Fin m) :
    endpointIndex m (mkCoord m a e b) = e := by
  simp [endpointIndex, coordOfFin, mkCoord, parityCoordEquiv]

@[simp] theorem pairIndex_mkCoord (m : ℕ) (a : Fin 3) (e : Fin 2) (b : Fin m) :
    pairIndex m (mkCoord m a e b) = b := by
  simp [pairIndex, coordOfFin, mkCoord, parityCoordEquiv]

@[simp] theorem mkCoord_macro_endpoint_pair (m : ℕ) (i : Fin (6 * m)) :
    mkCoord m (macroIndex m i) (endpointIndex m i) (pairIndex m i) = i := by
  simp [mkCoord, macroIndex, endpointIndex, pairIndex, coordOfFin]

/-- The literal 2-block relation: same macroblock and same pair-index. -/
def parityBlockRelation (m : ℕ) : Setoid (Fin (6 * m)) where
  r i j := macroIndex m i = macroIndex m j ∧ pairIndex m i = pairIndex m j
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨rfl, rfl⟩
    · intro i j hij
      exact ⟨hij.1.symm, hij.2.symm⟩
    · intro i j k hij hjk
      exact ⟨hij.1.trans hjk.1, hij.2.trans hjk.2⟩

@[simp] theorem parityBlockRelation_mkCoord_iff
    (m : ℕ) (a a' : Fin 3) (e e' : Fin 2) (b b' : Fin m) :
    (parityBlockRelation m).r (mkCoord m a e b) (mkCoord m a' e' b') ↔
      a = a' ∧ b = b' := by
  simp [parityBlockRelation]

/-- "Exactly one endpoint" condition on a fixed `(macro, pair)` 2-block. -/
def pairOrientationChoice (m : ℕ) (x : BoolSeq (6 * m)) (a : Fin 3) (b : Fin m) : Prop :=
  (x (mkCoord m a 0 b) = true ∧ x (mkCoord m a 1 b) = false) ∨
  (x (mkCoord m a 0 b) = false ∧ x (mkCoord m a 1 b) = true)

/-- Global transversal condition: each 2-block contributes exactly one endpoint. -/
def pairTransversal (m : ℕ) (x : BoolSeq (6 * m)) : Prop :=
  ∀ a : Fin 3, ∀ b : Fin m, pairOrientationChoice m x a b

/-- All transversals as a marker channel. -/
def pairTransversalMarker (m : ℕ) : Set (BoolSeq (6 * m)) :=
  {x | pairTransversal m x}

/-- Local parity bit in one macroblock: parity of selected endpoint-`1`
coordinates across the `m` pairs. -/
def macroParityBit (m : ℕ) (x : BoolSeq (6 * m)) (a : Fin 3) : Bool :=
  decide (Odd ((Finset.univ.filter (fun b : Fin m => x (mkCoord m a 1 b) = true)).card))

/-- Local parity signature across the three macroblocks. -/
def localParitySignature (m : ℕ) (x : BoolSeq (6 * m)) : Fin 3 → Bool :=
  fun a => macroParityBit m x a

/-- Coupling equation between the three local parity bits. -/
def parityCoupling (m : ℕ) (x : BoolSeq (6 * m)) : Prop :=
  localParitySignature m x 0 = localParitySignature m x 1 ∧
    localParitySignature m x 1 = localParitySignature m x 2

/-- Marker family for the parity-coupled partial system. -/
def parityCoupledMarker (m : ℕ) : Set (BoolSeq (6 * m)) :=
  {x | pairTransversal m x ∧ parityCoupling m x}

theorem mkCoord_ne_of_pairIndex_ne
    (m : ℕ) (a : Fin 3) (e e' : Fin 2) {b b' : Fin m}
    (hbb' : b ≠ b') :
    mkCoord m a e b ≠ mkCoord m a e' b' := by
  intro hEq
  have hPair : pairIndex m (mkCoord m a e b) = pairIndex m (mkCoord m a e' b') :=
    congrArg (pairIndex m) hEq
  exact hbb' (by simpa using hPair)

/-- Every singleton header is excluded from `parityCoupledMarker m` once `m ≥ 2`. -/
theorem parityCoupledMarker_headerAvoiding
    {m : ℕ} (hm : 2 ≤ m) :
    HeaderAvoiding (parityCoupledMarker m) := by
  intro i hi
  haveI : Nontrivial (Fin m) := (Fin.nontrivial_iff_two_le).2 hm
  rcases exists_ne (pairIndex m i) with ⟨b', hb'⟩
  have hTrans : pairTransversal m (singletonHeader i) := hi.1
  have hPair := hTrans (macroIndex m i) b'
  have h0ne : mkCoord m (macroIndex m i) 0 b' ≠ i := by
    intro hEq
    apply hb'
    have hPairEq : pairIndex m (mkCoord m (macroIndex m i) 0 b') = pairIndex m i :=
      congrArg (pairIndex m) hEq
    simpa using hPairEq
  have h1ne : mkCoord m (macroIndex m i) 1 b' ≠ i := by
    intro hEq
    apply hb'
    have hPairEq : pairIndex m (mkCoord m (macroIndex m i) 1 b') = pairIndex m i :=
      congrArg (pairIndex m) hEq
    simpa using hPairEq
  rcases hPair with h | h
  · have h0True : singletonHeader i (mkCoord m (macroIndex m i) 0 b') = true := h.1
    have hEq : mkCoord m (macroIndex m i) 0 b' = i := by
      simpa [singletonHeader] using h0True
    exact h0ne hEq
  · have h1True : singletonHeader i (mkCoord m (macroIndex m i) 1 b') = true := h.2
    have hEq : mkCoord m (macroIndex m i) 1 b' = i := by
      simpa [singletonHeader] using h1True
    exact h1ne hEq

/-- Every marker row is genuinely partial on the literal 2-block relation. -/
theorem parityCoupledMarker_genuinePartial
    {m : ℕ} (hm : 2 ≤ m) :
    GenuinePartialBlockFamily (parityBlockRelation m) (parityCoupledMarker m) := by
  intro x hx
  have hTrans : pairTransversal m x := hx.1
  have hmPos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  let b0 : Fin m := ⟨0, hmPos⟩
  have hPair := hTrans 0 b0
  rcases hPair with h | h
  · refine ⟨mkCoord m 0 0 b0, mkCoord m 0 1 b0, ?_, h.1, h.2⟩
    simp [parityBlockRelation]
  · refine ⟨mkCoord m 0 1 b0, mkCoord m 0 0 b0, ?_, h.2, h.1⟩
    simp [parityBlockRelation]

/-- Endpoint values are opposite in every orientation-choice block. -/
theorem pairOrientationChoice_values_ne
    {m : ℕ} {x : BoolSeq (6 * m)} {a : Fin 3} {b : Fin m}
    (hChoice : pairOrientationChoice m x a b) :
    x (mkCoord m a 0 b) ≠ x (mkCoord m a 1 b) := by
  rcases hChoice with h | h
  · simp [h.1, h.2]
  · simp [h.1, h.2]

/-- Two different Boolean values are exactly one `true` and one `false`. -/
theorem pairOrientationChoice_of_values_ne
    {u v : Bool} (h : u ≠ v) :
    (u = true ∧ v = false) ∨ (u = false ∧ v = true) := by
  cases hu : u <;> cases hv : v <;> simp [hu, hv] at h ⊢

theorem coord_eq_of_indices_eq
    {m : ℕ} {i j : Fin (6 * m)}
    (hMacro : macroIndex m i = macroIndex m j)
    (hEndpoint : endpointIndex m i = endpointIndex m j)
    (hPair : pairIndex m i = pairIndex m j) :
    i = j := by
  rw [← mkCoord_macro_endpoint_pair m i, ← mkCoord_macro_endpoint_pair m j]
  simp [hMacro, hEndpoint, hPair]

theorem endpointIndex_ne_of_related_ne
    {m : ℕ} {i j : Fin (6 * m)}
    (hRel : (parityBlockRelation m).r i j) (hNe : i ≠ j) :
    endpointIndex m i ≠ endpointIndex m j := by
  intro hEndpoint
  apply hNe
  exact coord_eq_of_indices_eq (m := m) hRel.1 hEndpoint hRel.2

theorem fin2_eq_zero_or_one (e : Fin 2) : e = 0 ∨ e = 1 := by
  have hVal : e.1 = 0 ∨ e.1 = 1 := by omega
  rcases hVal with h0 | h1
  · left
    apply Fin.ext
    simpa using h0
  · right
    apply Fin.ext
    simpa using h1

/-- On a transversal row, any two distinct coordinates in one relation-block
carry opposite Boolean values. -/
theorem pairTransversal_values_ne_of_related
    {m : ℕ} {x : BoolSeq (6 * m)}
    (hTrans : pairTransversal m x)
    {i j : Fin (6 * m)}
    (hRel : (parityBlockRelation m).r i j) (hNe : i ≠ j) :
    x i ≠ x j := by
  let a : Fin 3 := macroIndex m i
  let b : Fin m := pairIndex m i
  have hi : i = mkCoord m a (endpointIndex m i) b := by
    simp [a, b]
  have hj : j = mkCoord m a (endpointIndex m j) b := by
    calc
      j = mkCoord m (macroIndex m j) (endpointIndex m j) (pairIndex m j) := by
        simp
      _ = mkCoord m a (endpointIndex m j) b := by
        simp [a, b, hRel.1.symm, hRel.2.symm]
  have hChoice : pairOrientationChoice m x a b := hTrans a b
  have hEndpointNe : endpointIndex m i ≠ endpointIndex m j :=
    endpointIndex_ne_of_related_ne (m := m) hRel hNe
  rcases fin2_eq_zero_or_one (endpointIndex m i) with hEi0 | hEi1
  · rcases fin2_eq_zero_or_one (endpointIndex m j) with hEj0 | hEj1
    · exact False.elim (hEndpointNe (hEi0.trans hEj0.symm))
    · rw [hi, hj, hEi0, hEj1]
      exact pairOrientationChoice_values_ne (m := m) (x := x) (a := a) (b := b) hChoice
  · rcases fin2_eq_zero_or_one (endpointIndex m j) with hEj0 | hEj1
    · rw [hi, hj, hEi1, hEj0]
      intro hEq
      exact (pairOrientationChoice_values_ne (m := m) (x := x) (a := a) (b := b) hChoice)
        hEq.symm
    · exact False.elim (hEndpointNe (hEi1.trans hEj1.symm))

/-- Any block-stabilizer element sends transversals to transversals. -/
theorem pairTransversal_rightAct_of_mem_blockStabilizer
    {m : ℕ} {σ : Equiv.Perm (Fin (6 * m))}
    (hσ : σ ∈ blockStabilizer (parityBlockRelation m))
    {x : BoolSeq (6 * m)} (hTrans : pairTransversal m x) :
    pairTransversal m (x.rightAct σ) := by
  intro a b
  let i0 : Fin (6 * m) := mkCoord m a 0 b
  let i1 : Fin (6 * m) := mkCoord m a 1 b
  have hRel01 : (parityBlockRelation m).r i0 i1 := by
    simp [parityBlockRelation, i0, i1]
  have hRelσ : (parityBlockRelation m).r (σ i0) (σ i1) := (hσ i0 i1).1 hRel01
  have hIneq01 : i0 ≠ i1 := by
    intro hEq
    have hEndpoint : (0 : Fin 2) = 1 := by
      simpa [i0, i1] using congrArg (endpointIndex m) hEq
    exact (by decide : (0 : Fin 2) ≠ 1) hEndpoint
  have hIneqσ : σ i0 ≠ σ i1 := by
    intro hEq
    exact hIneq01 (σ.injective hEq)
  have hDiff : x (σ i0) ≠ x (σ i1) :=
    pairTransversal_values_ne_of_related (m := m) hTrans hRelσ hIneqσ
  have hChoice :
      (x (σ i0) = true ∧ x (σ i1) = false) ∨
        (x (σ i0) = false ∧ x (σ i1) = true) :=
    pairOrientationChoice_of_values_ne hDiff
  simpa [pairOrientationChoice, BoolSeq.rightAct, i0, i1] using hChoice

/-- Inside the block stabilizer, transversalhood is equivalent before/after
right action. -/
theorem pairTransversal_rightAct_iff_of_mem_blockStabilizer
    {m : ℕ} {σ : Equiv.Perm (Fin (6 * m))}
    (hσ : σ ∈ blockStabilizer (parityBlockRelation m))
    (x : BoolSeq (6 * m)) :
    pairTransversal m (x.rightAct σ) ↔ pairTransversal m x := by
  constructor
  · intro hTransσ
    have hInv : σ⁻¹ ∈ blockStabilizer (parityBlockRelation m) :=
      (blockStabilizer (parityBlockRelation m)).inv_mem hσ
    have hBack :
        pairTransversal m ((x.rightAct σ).rightAct σ⁻¹) :=
      pairTransversal_rightAct_of_mem_blockStabilizer (m := m) hInv hTransσ
    have hAct : (x.rightAct σ).rightAct σ⁻¹ = x := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    exact hAct ▸ hBack
  · intro hTrans
    exact pairTransversal_rightAct_of_mem_blockStabilizer (m := m) hσ hTrans

/-- Independent parity-code condition:
on every transversal row, right action preserves the parity-coupling truth
value. -/
def ParityCodeCondition (m : ℕ) (σ : Equiv.Perm (Fin (6 * m))) : Prop :=
  ∀ x : BoolSeq (6 * m), pairTransversal m x →
    (parityCoupling m (x.rightAct σ) ↔ parityCoupling m x)

/-- Explicit parity-code subgroup: block preservation + transversal parity-code
condition. The definition is independent of `relationStabilizer`. -/
def parityCodeSubgroup (m : ℕ) : Subgroup (Equiv.Perm (Fin (6 * m))) where
  carrier := {σ |
    σ ∈ blockStabilizer (parityBlockRelation m) ∧ ParityCodeCondition m σ}
  one_mem' := by
    refine ⟨(blockStabilizer (parityBlockRelation m)).one_mem, ?_⟩
    intro x hx
    simp [BoolSeq.rightAct_one_perm]
  mul_mem' := by
    intro σ τ hσ hτ
    refine ⟨(blockStabilizer (parityBlockRelation m)).mul_mem hσ.1 hτ.1, ?_⟩
    intro x hx
    have hxσ : pairTransversal m (x.rightAct σ) :=
      pairTransversal_rightAct_of_mem_blockStabilizer (m := m) hσ.1 hx
    calc
      parityCoupling m (x.rightAct (σ * τ))
          ↔ parityCoupling m ((x.rightAct σ).rightAct τ) := by
              simp [BoolSeq.rightAct_mul]
      _ ↔ parityCoupling m (x.rightAct σ) :=
            hτ.2 (x.rightAct σ) hxσ
      _ ↔ parityCoupling m x := hσ.2 x hx
  inv_mem' := by
    intro σ hσ
    refine ⟨(blockStabilizer (parityBlockRelation m)).inv_mem hσ.1, ?_⟩
    intro x hx
    have hTransInv : pairTransversal m (x.rightAct σ⁻¹) :=
      pairTransversal_rightAct_of_mem_blockStabilizer
        (m := m)
        ((blockStabilizer (parityBlockRelation m)).inv_mem hσ.1)
        hx
    have hCode :
        parityCoupling m ((x.rightAct σ⁻¹).rightAct σ) ↔
          parityCoupling m (x.rightAct σ⁻¹) :=
      hσ.2 (x.rightAct σ⁻¹) hTransInv
    have hAct : (x.rightAct σ⁻¹).rightAct σ = x := by
      rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
    have hEq : parityCoupling m x ↔ parityCoupling m (x.rightAct σ⁻¹) := by
      simpa [hAct] using hCode
    exact hEq.symm

@[simp] theorem mem_parityCodeSubgroup_iff
    {m : ℕ} (σ : Equiv.Perm (Fin (6 * m))) :
    σ ∈ parityCodeSubgroup m ↔
      σ ∈ blockStabilizer (parityBlockRelation m) ∧ ParityCodeCondition m σ :=
  Iff.rfl

/-- Within `blockStabilizer r_m`, stabilizing `parityCoupledMarker m` is
equivalent to the independent transversal parity-code condition. -/
theorem mem_relationStabilizer_parityCoupledMarker_iff
    {m : ℕ} {σ : Equiv.Perm (Fin (6 * m))}
    (hσBlock : σ ∈ blockStabilizer (parityBlockRelation m)) :
    σ ∈ relationStabilizer (parityCoupledMarker m) ↔
      ParityCodeCondition m σ := by
  constructor
  · intro hRel x hTrans
    have hTransσ : pairTransversal m (x.rightAct σ) :=
      pairTransversal_rightAct_of_mem_blockStabilizer (m := m) hσBlock hTrans
    constructor
    · intro hCouplingσ
      have hxσ : x.rightAct σ ∈ parityCoupledMarker m := ⟨hTransσ, hCouplingσ⟩
      exact ((hRel x).2 hxσ).2
    · intro hCoupling
      have hx : x ∈ parityCoupledMarker m := ⟨hTrans, hCoupling⟩
      exact ((hRel x).1 hx).2
  · intro hCode x
    constructor
    · intro hx
      have hTransσ : pairTransversal m (x.rightAct σ) :=
        pairTransversal_rightAct_of_mem_blockStabilizer (m := m) hσBlock hx.1
      exact ⟨hTransσ, (hCode x hx.1).2 hx.2⟩
    · intro hxσ
      have hTrans : pairTransversal m x :=
        (pairTransversal_rightAct_iff_of_mem_blockStabilizer
          (m := m) hσBlock x).1 hxσ.1
      exact ⟨hTrans, (hCode x hTrans).1 hxσ.2⟩

/-- Exact literal meet identity for the independent parity-code subgroup. -/
theorem parityCodeSubgroup_meet_eq
    (m : ℕ) :
    blockStabilizer (parityBlockRelation m) ⊓ relationStabilizer (parityCoupledMarker m) =
      parityCodeSubgroup m := by
  apply le_antisymm
  · intro σ hσ
    exact ⟨hσ.1, (mem_relationStabilizer_parityCoupledMarker_iff
      (m := m) hσ.1).1 hσ.2⟩
  · intro σ hσ
    exact ⟨hσ.1, (mem_relationStabilizer_parityCoupledMarker_iff
      (m := m) hσ.1).2 hσ.2⟩

theorem six_mul_ne_zero_of_two_le {m : ℕ} (hm : 2 ≤ m) : (6 * m) ≠ 0 := by
  intro h
  have hmPos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have hmNe : m ≠ 0 := Nat.ne_of_gt hmPos
  rcases Nat.mul_eq_zero.mp h with h6 | hm0
  · norm_num at h6
  · exact hmNe hm0

/-- Endpoint theorem for the explicit parity-code subgroup family. -/
theorem parityCodeSubgroup_fpfRepresentable
    {m : ℕ} (hm : 2 ≤ m) :
    FPFRepresentable (parityCodeSubgroup m) := by
  letI : NeZero (6 * m) := ⟨six_mul_ne_zero_of_two_le hm⟩
  refine FPFRepresentable_of_blockStabilizer_inf_relationStabilizer_eq
    (r := parityBlockRelation m)
    (M := parityCoupledMarker m)
    (G := parityCodeSubgroup m)
    (parityCoupledMarker_headerAvoiding hm)
    (parityCoupledMarker_genuinePartial hm)
    ?_
  exact parityCodeSubgroup_meet_eq m

end

end PermGroupBoolean.Q2fpf

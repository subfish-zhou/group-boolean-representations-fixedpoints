import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.FullWreathImprimitiveRecovery

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BoolSeq

noncomputable section

/-- The twisted transversal index of a flattened coordinate. A point `(i, twist i j)`
lies in transversal class `j`. -/
def twistedTransversalIndex {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (p : Fin (b * t)) : Fin t :=
  let x := (fullWreathCoordEquiv b t).symm p
  (twist x.1).symm x.2

/-- Two flattened coordinates lie in the same twisted transversal exactly when
their twisted transversal indices agree. -/
def sameTwistedTransversal {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (p q : Fin (b * t)) : Prop :=
  twistedTransversalIndex twist p = twistedTransversalIndex twist q

instance instDecidableSameTwistedTransversal {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (p q : Fin (b * t)) :
    Decidable (sameTwistedTransversal twist p q) := by
  unfold sameTwistedTransversal
  infer_instance

@[simp] theorem twistedTransversalIndex_fullWreathCoordEquiv {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (x : Fin b × Fin t) :
    twistedTransversalIndex twist (fullWreathCoordEquiv b t x) = (twist x.1).symm x.2 := by
  simp [twistedTransversalIndex, fullWreathCoordEquiv]

@[simp] theorem sameTwistedTransversal_fullWreathCoordEquiv_iff {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (x y : Fin b × Fin t) :
    sameTwistedTransversal twist (fullWreathCoordEquiv b t x) (fullWreathCoordEquiv b t y) ↔
      (twist x.1).symm x.2 = (twist y.1).symm y.2 := by
  simp [sameTwistedTransversal]

@[simp] theorem sameTwistedTransversal_refl {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (p : Fin (b * t)) :
    sameTwistedTransversal twist p p := by
  simp [sameTwistedTransversal]

/-- The Boolean row of the whole twisted transversal containing `v`. -/
def twistedTransversalRow (b t : ℕ)
    (twist : Fin b → Equiv.Perm (Fin t)) (v : Fin (b * t)) : BoolSeq (b * t) :=
  fun w => decide (sameTwistedTransversal twist v w)

@[simp] theorem twistedTransversalRow_apply {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (v w : Fin (b * t)) :
    twistedTransversalRow b t twist v w = decide (sameTwistedTransversal twist v w) := rfl

@[simp] theorem twistedTransversalRow_self {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (v : Fin (b * t)) :
    twistedTransversalRow b t twist v v = true := by
  simp [twistedTransversalRow, sameTwistedTransversal]

/-- The literal ambient subgroup preserving the twisted transversal partition. -/
def twistedTransversalSubgroup (b t : ℕ)
    (twist : Fin b → Equiv.Perm (Fin t)) : Subgroup (Equiv.Perm (Fin (b * t))) where
  carrier := {σ | ∀ p q,
    sameTwistedTransversal twist (σ p) (σ q) ↔ sameTwistedTransversal twist p q}
  one_mem' := by
    intro p q
    simp [sameTwistedTransversal]
  mul_mem' := by
    intro σ τ hσ hτ p q
    simpa [Equiv.Perm.mul_apply] using Iff.trans (hσ (τ p) (τ q)) (hτ p q)
  inv_mem' := by
    intro σ hσ p q
    simpa using (hσ (σ⁻¹ p) (σ⁻¹ q)).symm

@[simp] theorem mem_twistedTransversalSubgroup_iff {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (σ : Equiv.Perm (Fin (b * t))) :
    σ ∈ twistedTransversalSubgroup b t twist ↔
      ∀ p q,
        sameTwistedTransversal twist (σ p) (σ q) ↔ sameTwistedTransversal twist p q :=
  Iff.rfl

/-- The target subgroup for the coboundary-twisted Cartesian split family:
the intersection of the horizontal-block stabilizer and the twisted-transversal
stabilizer. -/
def cartesianCoboundarySubgroup (b t : ℕ)
    (twist : Fin b → Equiv.Perm (Fin t)) : Subgroup (Equiv.Perm (Fin (b * t))) :=
  fullWreathSubgroup b t ⊓ twistedTransversalSubgroup b t twist

@[simp] theorem mem_cartesianCoboundarySubgroup_iff {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (σ : Equiv.Perm (Fin (b * t))) :
    σ ∈ cartesianCoboundarySubgroup b t twist ↔
      σ ∈ fullWreathSubgroup b t ∧ σ ∈ twistedTransversalSubgroup b t twist := by
  rfl

@[simp] theorem complement_rightAct {n : ℕ} (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).complement = (x.complement).rightAct σ := by
  funext i
  simp [BoolSeq.rightAct, BoolSeq.complement]

@[simp] theorem boolSeq_complement_injective {n : ℕ} :
    Function.Injective (@BoolSeq.complement n) := by
  intro x y h
  have h' := congrArg BoolSeq.complement h
  simpa using h'

@[simp] theorem singletonRow_complement_rightAct {n : ℕ}
    (v : Fin n) (σ : Equiv.Perm (Fin n)) :
    ((singletonRow v).complement).rightAct σ = (singletonRow (σ⁻¹ v)).complement := by
  rw [← complement_rightAct, singletonRow_rightAct]

theorem exists_not_sameBlock_of_one_lt_b {b t : ℕ} (hb : 1 < b) (v : Fin (b * t)) :
    ∃ w : Fin (b * t), ¬ sameBlock (b := b) (t := t) v w ∧ w ≠ v := by
  haveI : Nontrivial (Fin b) := (Fin.nontrivial_iff_two_le).2 (Nat.succ_le_iff.mpr hb)
  obtain ⟨i, hi⟩ := exists_ne (blockIndex (b := b) (t := t) v)
  let sv := slotIndex (b := b) (t := t) v
  let w : Fin (b * t) := fullWreathCoordEquiv b t (i, sv)
  refine ⟨w, ?_, ?_⟩
  · simpa [w, sv, sameBlock, sameBlockProd] using hi.symm
  · intro hw
    have hblock := congrArg (blockIndex (b := b) (t := t)) hw
    have hEq : blockIndex (b := b) (t := t) v = i := by
      simpa [w, sv] using hblock.symm
    exact hi hEq.symm

theorem singletonRow_complement_ne_singletonRow {b t : ℕ}
    (hb : 1 < b) (ht : 1 < t) (v w : Fin (b * t)) :
    (singletonRow v).complement ≠ singletonRow w := by
  intro h
  have hwv : w ≠ v := by
    intro hw
    have hval := congrFun h v
    simp [singletonRow, BoolSeq.complement, hw] at hval
  rcases exists_sameBlock_ne_of_one_lt_t (b := b) (t := t) ht v with
    ⟨u₁, hu₁block, hu₁v⟩
  rcases exists_not_sameBlock_of_one_lt_b (b := b) (t := t) hb v with
    ⟨u₂, hu₂block, hu₂v⟩
  have hu₁u₂ : u₁ ≠ u₂ := by
    intro hu
    exact hu₂block (by simpa [hu] using hu₁block)
  by_cases hw₁ : w = u₁
  · have hu₂w : u₂ ≠ w := by
      simpa [hw₁] using hu₁u₂.symm
    have hval := congrFun h u₂
    simp [singletonRow, BoolSeq.complement, hu₂v, hu₂w] at hval
  · have hu₁w : u₁ ≠ w := by
      exact fun hEq => hw₁ hEq.symm
    have hval := congrFun h u₁
    simp [singletonRow, BoolSeq.complement, hu₁v, hu₁w] at hval

theorem twistedTransversalRow_rightAct {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t))
    {σ : Equiv.Perm (Fin (b * t))}
    (hσ : σ ∈ twistedTransversalSubgroup b t twist) (v : Fin (b * t)) :
    (twistedTransversalRow b t twist v).rightAct σ =
      twistedTransversalRow b t twist (σ⁻¹ v) := by
  funext w
  change decide (sameTwistedTransversal twist v (σ w)) =
    decide (sameTwistedTransversal twist (σ⁻¹ v) w)
  have hadd :
      sameTwistedTransversal twist v (σ w) ↔ sameTwistedTransversal twist (σ⁻¹ v) w := by
    simpa using (hσ (σ⁻¹ v) w)
  exact Bool.decide_congr hadd

/-- The total Boolean transition map for the coboundary-twisted Cartesian split
family. Singletons map to their horizontal blocks, co-singletons map to their
twisted transversals, and every other row maps to its complement. -/
def cartesianCoboundaryMap (b t : ℕ)
    (twist : Fin b → Equiv.Perm (Fin t)) : BoolSeq (b * t) → BoolSeq (b * t) :=
  fun x =>
    if hs : ∃ v : Fin (b * t), x = singletonRow v then
      blockRow b t (Classical.choose hs)
    else if hc : ∃ v : Fin (b * t), x = (singletonRow v).complement then
      twistedTransversalRow b t twist (Classical.choose hc)
    else
      x.complement

theorem cartesianCoboundaryMap_apply_singleton {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) (v : Fin (b * t)) :
    cartesianCoboundaryMap b t twist (singletonRow v) = blockRow b t v := by
  classical
  let hs : ∃ u : Fin (b * t), singletonRow v = singletonRow u := ⟨v, rfl⟩
  have hchoose : Classical.choose hs = v := by
    simpa using (singletonRow_injective (Classical.choose_spec hs)).symm
  simp [cartesianCoboundaryMap, hs, hchoose]

theorem cartesianCoboundaryMap_apply_cosingleton {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t))
    (hb : 1 < b) (ht : 1 < t) (v : Fin (b * t)) :
    cartesianCoboundaryMap b t twist ((singletonRow v).complement) =
      twistedTransversalRow b t twist v := by
  classical
  have hs :
      ¬ ∃ u : Fin (b * t), (singletonRow v).complement = singletonRow u := by
    intro hs
    rcases hs with ⟨u, hu⟩
    exact singletonRow_complement_ne_singletonRow (b := b) (t := t) hb ht v u hu
  let hc : ∃ u : Fin (b * t), (singletonRow v).complement = (singletonRow u).complement :=
    ⟨v, rfl⟩
  have hchoose : Classical.choose hc = v := by
    have hrows : singletonRow v = singletonRow (Classical.choose hc) := by
      exact boolSeq_complement_injective (Classical.choose_spec hc)
    simpa using (singletonRow_injective hrows).symm
  simp [cartesianCoboundaryMap, hs, hc, hchoose]

theorem cartesianCoboundaryMap_apply_of_not_singleton_not_cosingleton {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t)) {x : BoolSeq (b * t)}
    (hs : ¬ ∃ v : Fin (b * t), x = singletonRow v)
    (hc : ¬ ∃ v : Fin (b * t), x = (singletonRow v).complement) :
    cartesianCoboundaryMap b t twist x = x.complement := by
  simp [cartesianCoboundaryMap, hs, hc]

private theorem eq_singletonRow_of_rightAct_eq_singletonRow {n : ℕ}
    {x : BoolSeq n} {σ : Equiv.Perm (Fin n)} {v : Fin n}
    (h : x.rightAct σ = singletonRow v) :
    x = singletonRow (σ v) := by
  calc
    x = (x.rightAct σ).rightAct σ⁻¹ := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    _ = (singletonRow v).rightAct σ⁻¹ := by rw [h]
    _ = singletonRow (σ v) := by simpa using singletonRow_rightAct v σ⁻¹

private theorem eq_cosingleton_of_rightAct_eq_cosingleton {n : ℕ}
    {x : BoolSeq n} {σ : Equiv.Perm (Fin n)} {v : Fin n}
    (h : x.rightAct σ = (singletonRow v).complement) :
    x = (singletonRow (σ v)).complement := by
  calc
    x = (x.rightAct σ).rightAct σ⁻¹ := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    _ = ((singletonRow v).complement).rightAct σ⁻¹ := by rw [h]
    _ = (singletonRow (σ v)).complement := by
      rw [singletonRow_complement_rightAct]
      simp

theorem isGMap_cartesianCoboundarySubgroup_cartesianCoboundaryMap {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t))
    (hb : 1 < b) (ht : 1 < t) :
    IsGMap (cartesianCoboundarySubgroup b t twist) (cartesianCoboundaryMap b t twist) := by
  intro σ hσ x
  have hσblock : σ ∈ fullWreathSubgroup b t := hσ.1
  have hσtwist : σ ∈ twistedTransversalSubgroup b t twist := hσ.2
  classical
  by_cases hs : ∃ v : Fin (b * t), x = singletonRow v
  · rcases hs with ⟨v, rfl⟩
    rw [singletonRow_rightAct,
      cartesianCoboundaryMap_apply_singleton,
      cartesianCoboundaryMap_apply_singleton,
      blockRow_rightAct hσblock]
  · by_cases hc : ∃ v : Fin (b * t), x = (singletonRow v).complement
    · rcases hc with ⟨v, rfl⟩
      rw [singletonRow_complement_rightAct,
        cartesianCoboundaryMap_apply_cosingleton (twist := twist) (hb := hb) (ht := ht),
        cartesianCoboundaryMap_apply_cosingleton (twist := twist) (hb := hb) (ht := ht),
        twistedTransversalRow_rightAct twist hσtwist]
    · have hsσ : ¬ ∃ v : Fin (b * t), x.rightAct σ = singletonRow v := by
        intro hsσ
        rcases hsσ with ⟨v, hv⟩
        exact hs ⟨σ v, eq_singletonRow_of_rightAct_eq_singletonRow hv⟩
      have hcσ : ¬ ∃ v : Fin (b * t), x.rightAct σ = (singletonRow v).complement := by
        intro hcσ
        rcases hcσ with ⟨v, hv⟩
        exact hc ⟨σ v, eq_cosingleton_of_rightAct_eq_cosingleton hv⟩
      rw [cartesianCoboundaryMap_apply_of_not_singleton_not_cosingleton twist hsσ hcσ,
        cartesianCoboundaryMap_apply_of_not_singleton_not_cosingleton twist hs hc,
        complement_rightAct]

private theorem decide_ne_decide_of_not_iff {P Q : Prop}
    [Decidable P] [Decidable Q] (h : ¬ (P ↔ Q)) :
    decide P ≠ decide Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] at h ⊢

theorem cartesianCoboundaryMap_breaksOutside {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t))
    (hb : 1 < b) (ht : 1 < t) :
    BreaksOutside (cartesianCoboundarySubgroup b t twist) (cartesianCoboundaryMap b t twist) := by
  classical
  intro σ hσ
  have hnotboth :
      ¬ (σ ∈ fullWreathSubgroup b t ∧ σ ∈ twistedTransversalSubgroup b t twist) := by
    simpa [cartesianCoboundarySubgroup] using hσ
  have hσ' : σ ∉ fullWreathSubgroup b t ∨ σ ∉ twistedTransversalSubgroup b t twist :=
    not_and_or.mp hnotboth
  rcases hσ' with hσblock | hσtwist
  · have hσblock' :
        ¬ ∀ p q,
          sameBlock (b := b) (t := t) (σ p) (σ q) ↔ sameBlock (b := b) (t := t) p q := by
      simpa [mem_fullWreathSubgroup_iff] using hσblock
    have hpair :
        ∃ p q,
          ¬ (sameBlock (b := b) (t := t) (σ p) (σ q) ↔ sameBlock (b := b) (t := t) p q) := by
      by_contra hpair
      push_neg at hpair
      exact hσblock' hpair
    rcases hpair with ⟨p, q, hpq⟩
    refine ⟨singletonRow (σ p), ?_⟩
    intro hEq
    have hval := congrFun hEq q
    have hsrc : (singletonRow (σ p)).rightAct σ = singletonRow p := by
      simpa using singletonRow_rightAct (σ p) σ
    have hbool :
        decide (sameBlock (b := b) (t := t) p q) =
          decide (sameBlock (b := b) (t := t) (σ p) (σ q)) := by
      simpa [hsrc, cartesianCoboundaryMap_apply_singleton, blockRow, BoolSeq.rightAct]
        using hval
    exact decide_ne_decide_of_not_iff hpq hbool.symm
  · have hσtwist' :
        ¬ ∀ p q,
          sameTwistedTransversal twist (σ p) (σ q) ↔ sameTwistedTransversal twist p q := by
      simpa [mem_twistedTransversalSubgroup_iff] using hσtwist
    have hpair :
        ∃ p q,
          ¬ (sameTwistedTransversal twist (σ p) (σ q) ↔ sameTwistedTransversal twist p q) := by
      by_contra hpair
      push_neg at hpair
      exact hσtwist' hpair
    rcases hpair with ⟨p, q, hpq⟩
    refine ⟨(singletonRow (σ p)).complement, ?_⟩
    intro hEq
    have hsrc :
        ((singletonRow (σ p)).complement).rightAct σ = (singletonRow p).complement := by
      rw [singletonRow_complement_rightAct]
      simp
    rw [hsrc,
      cartesianCoboundaryMap_apply_cosingleton (twist := twist) (hb := hb) (ht := ht),
      cartesianCoboundaryMap_apply_cosingleton (twist := twist) (hb := hb) (ht := ht)] at hEq
    have hval := congrFun hEq q
    have hbool :
        decide (sameTwistedTransversal twist p q) =
          decide (sameTwistedTransversal twist (σ p) (σ q)) := by
      simpa [twistedTransversalRow, BoolSeq.rightAct] using hval
    exact decide_ne_decide_of_not_iff hpq hbool.symm

/-- The coboundary-twisted Cartesian split map is fixed-point-free. -/
theorem cartesianCoboundaryMap_fixedPointFree {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t))
    (hb : 1 < b) (ht : 1 < t) :
    BooleanQ2.FixedPointFree (cartesianCoboundaryMap b t twist) := by
  intro x hfix
  classical
  by_cases hs : ∃ v : Fin (b * t), x = singletonRow v
  · rcases hs with ⟨v, rfl⟩
    rw [cartesianCoboundaryMap_apply_singleton] at hfix
    exact blockRow_ne_singletonRow (b := b) (t := t) ht v hfix
  · by_cases hc : ∃ v : Fin (b * t), x = (singletonRow v).complement
    · rcases hc with ⟨v, rfl⟩
      rw [cartesianCoboundaryMap_apply_cosingleton twist hb ht] at hfix
      have hval := congrFun hfix v
      simp [twistedTransversalRow, sameTwistedTransversal, singletonRow, BoolSeq.complement] at hval
    · rw [cartesianCoboundaryMap_apply_of_not_singleton_not_cosingleton twist hs hc] at hfix
      let b0 : Fin b := ⟨0, lt_trans Nat.zero_lt_one hb⟩
      let t0 : Fin t := ⟨0, lt_trans Nat.zero_lt_one ht⟩
      let p0 : Fin (b * t) := fullWreathCoordEquiv b t (b0, t0)
      have hval := congrFun hfix p0
      cases hx0 : x p0 <;> simp [BoolSeq.complement, hx0] at hval

/-- The exact symmetry group of the coboundary-twisted Cartesian split map is
exactly the literal intersection target subgroup. -/
theorem Sym_cartesianCoboundaryMap_eq_cartesianCoboundarySubgroup {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t))
    (hb : 1 < b) (ht : 1 < t) :
    Sym (cartesianCoboundaryMap b t twist) = cartesianCoboundarySubgroup b t twist := by
  apply BreaksOutside.Sym_eq_of_isGMap
  · exact isGMap_cartesianCoboundarySubgroup_cartesianCoboundaryMap twist hb ht
  · exact cartesianCoboundaryMap_breaksOutside twist hb ht

/-- The coboundary-twisted Cartesian split intersection subgroup is
fixed-point-free representable. -/
theorem cartesianCoboundarySubgroup_fpfRepresentable {b t : ℕ}
    (twist : Fin b → Equiv.Perm (Fin t))
    (hb : 1 < b) (ht : 1 < t) :
    _root_.BooleanQ2.FPFRepresentable (cartesianCoboundarySubgroup b t twist) := by
  refine ⟨cartesianCoboundaryMap b t twist, ?_, ?_⟩
  · exact Sym_cartesianCoboundaryMap_eq_cartesianCoboundarySubgroup twist hb ht
  · exact cartesianCoboundaryMap_fixedPointFree twist hb ht

end

end PermGroupBoolean.Q2fpf

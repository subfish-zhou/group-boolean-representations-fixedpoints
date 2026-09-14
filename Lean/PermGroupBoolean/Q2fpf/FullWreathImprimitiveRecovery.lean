import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.VertexTransitiveGraphRecovery

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

noncomputable section

/-- The explicit coordinate equivalence between `Fin b × Fin t` and the flattened
ambient coordinate set `Fin (b * t)`. -/
def fullWreathCoordEquiv (b t : ℕ) : Fin b × Fin t ≃ Fin (b * t) :=
  finProdFinEquiv (m := b) (n := t)

/-- Two product coordinates lie in the same canonical block exactly when their
first coordinates agree. -/
def sameBlockProd {b t : ℕ} (x y : Fin b × Fin t) : Prop :=
  x.1 = y.1

/-- The canonical block relation on the flattened ambient coordinate set. -/
def sameBlock {b t : ℕ} (p q : Fin (b * t)) : Prop :=
  sameBlockProd ((fullWreathCoordEquiv b t).symm p) ((fullWreathCoordEquiv b t).symm q)

instance instDecidableSameBlock {b t : ℕ} (p q : Fin (b * t)) :
    Decidable (sameBlock (b := b) (t := t) p q) := by
  unfold sameBlock sameBlockProd
  infer_instance

/-- The block index of a flattened coordinate. -/
def blockIndex {b t : ℕ} (p : Fin (b * t)) : Fin b :=
  ((fullWreathCoordEquiv b t).symm p).1

/-- The slot index inside a block of a flattened coordinate. -/
def slotIndex {b t : ℕ} (p : Fin (b * t)) : Fin t :=
  ((fullWreathCoordEquiv b t).symm p).2

@[simp] theorem sameBlockProd_iff {b t : ℕ} (x y : Fin b × Fin t) :
    sameBlockProd x y ↔ x.1 = y.1 :=
  Iff.rfl

@[simp] theorem blockIndex_fullWreathCoordEquiv {b t : ℕ} (x : Fin b × Fin t) :
    blockIndex (b := b) (t := t) (fullWreathCoordEquiv b t x) = x.1 := by
  simp [blockIndex, fullWreathCoordEquiv]

@[simp] theorem slotIndex_fullWreathCoordEquiv {b t : ℕ} (x : Fin b × Fin t) :
    slotIndex (b := b) (t := t) (fullWreathCoordEquiv b t x) = x.2 := by
  simp [slotIndex, fullWreathCoordEquiv]

@[simp] theorem fullWreathCoordEquiv_blockIndex_slotIndex {b t : ℕ} (p : Fin (b * t)) :
    fullWreathCoordEquiv b t (blockIndex (b := b) (t := t) p, slotIndex (b := b) (t := t) p) = p := by
  exact (fullWreathCoordEquiv b t).right_inv p

@[simp] theorem sameBlock_fullWreathCoordEquiv_iff {b t : ℕ} (x y : Fin b × Fin t) :
    sameBlock (b := b) (t := t) (fullWreathCoordEquiv b t x) (fullWreathCoordEquiv b t y) ↔
      sameBlockProd x y := by
  simp [sameBlock, sameBlockProd]

@[simp] theorem sameBlock_refl {b t : ℕ} (p : Fin (b * t)) :
    sameBlock (b := b) (t := t) p p := by
  simp [sameBlock, sameBlockProd]

theorem sameBlock_symm {b t : ℕ} {p q : Fin (b * t)} :
    sameBlock (b := b) (t := t) p q ↔ sameBlock (b := b) (t := t) q p := by
  simp [sameBlock, sameBlockProd, eq_comm]

/-- The literal full imprimitive wreath subgroup on `Fin b × Fin t`: the full
ambient subgroup of permutations preserving the canonical block relation. -/
def fullWreathSubgroupProd (b t : ℕ) : Subgroup (Equiv.Perm (Fin b × Fin t)) where
  carrier := {σ | ∀ x y, sameBlockProd (σ x) (σ y) ↔ sameBlockProd x y}
  one_mem' := by
    intro x y
    simp [sameBlockProd]
  mul_mem' := by
    intro σ τ hσ hτ x y
    simpa [Equiv.Perm.mul_apply] using Iff.trans (hσ (τ x) (τ y)) (hτ x y)
  inv_mem' := by
    intro σ hσ x y
    simpa using (hσ (σ⁻¹ x) (σ⁻¹ y)).symm

/-- The literal full imprimitive wreath subgroup on the flattened ambient
coordinate set `Fin (b * t)`: all permutations preserving `sameBlock`. -/
def fullWreathSubgroup (b t : ℕ) : Subgroup (Equiv.Perm (Fin (b * t))) where
  carrier := {σ | ∀ p q, sameBlock (b := b) (t := t) (σ p) (σ q) ↔ sameBlock (b := b) (t := t) p q}
  one_mem' := by
    intro p q
    simp [sameBlock]
  mul_mem' := by
    intro σ τ hσ hτ p q
    simpa [Equiv.Perm.mul_apply] using Iff.trans (hσ (τ p) (τ q)) (hτ p q)
  inv_mem' := by
    intro σ hσ p q
    simpa using (hσ (σ⁻¹ p) (σ⁻¹ q)).symm

@[simp] theorem mem_fullWreathSubgroupProd_iff {b t : ℕ} (σ : Equiv.Perm (Fin b × Fin t)) :
    σ ∈ fullWreathSubgroupProd b t ↔
      ∀ x y, sameBlockProd (σ x) (σ y) ↔ sameBlockProd x y :=
  Iff.rfl

@[simp] theorem mem_fullWreathSubgroup_iff {b t : ℕ} (σ : Equiv.Perm (Fin (b * t))) :
    σ ∈ fullWreathSubgroup b t ↔
      ∀ p q, sameBlock (b := b) (t := t) (σ p) (σ q) ↔ sameBlock (b := b) (t := t) p q :=
  Iff.rfl

/-- Transporting a product permutation across `Fin b × Fin t ≃ Fin (b * t)`
preserves literal full-wreath membership. -/
theorem permCongr_mem_fullWreathSubgroup_iff {b t : ℕ}
    (σ : Equiv.Perm (Fin b × Fin t)) :
    (fullWreathCoordEquiv b t).permCongr σ ∈ fullWreathSubgroup b t ↔
      σ ∈ fullWreathSubgroupProd b t := by
  constructor
  · intro hσ x y
    have h := hσ (fullWreathCoordEquiv b t x) (fullWreathCoordEquiv b t y)
    simpa [sameBlock, sameBlockProd, Equiv.permCongr_apply] using h
  · intro hσ p q
    let x := (fullWreathCoordEquiv b t).symm p
    let y := (fullWreathCoordEquiv b t).symm q
    have h := hσ x y
    simpa [x, y, sameBlock, sameBlockProd, Equiv.permCongr_apply]
      using h

/-- The transported product permutation `(τ, π)` on the flattened ambient set. -/
def flatProdCongrPerm {b t : ℕ}
    (τ : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t)) :
    Equiv.Perm (Fin (b * t)) :=
  (fullWreathCoordEquiv b t).permCongr (Equiv.prodCongr τ π)

@[simp] theorem flatProdCongrPerm_apply_fullWreathCoordEquiv {b t : ℕ}
    (τ : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t)) (x : Fin b × Fin t) :
    flatProdCongrPerm τ π (fullWreathCoordEquiv b t x) =
      fullWreathCoordEquiv b t (τ x.1, π x.2) := by
  cases x
  simp [flatProdCongrPerm, fullWreathCoordEquiv]

theorem prodCongr_mem_fullWreathSubgroupProd {b t : ℕ}
    (τ : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t)) :
    Equiv.prodCongr τ π ∈ fullWreathSubgroupProd b t := by
  intro x y
  change τ x.1 = τ y.1 ↔ x.1 = y.1
  constructor
  · intro h
    exact τ.injective h
  · intro h
    simp [h]

theorem flatProdCongrPerm_mem_fullWreathSubgroup {b t : ℕ}
    (τ : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t)) :
    flatProdCongrPerm (b := b) (t := t) τ π ∈ fullWreathSubgroup b t :=
  (permCongr_mem_fullWreathSubgroup_iff (b := b) (t := t) (Equiv.prodCongr τ π)).2
    (prodCongr_mem_fullWreathSubgroupProd (b := b) (t := t) τ π)

/-- The complete `b`-partite graph with parts of size `t`, on the flattened
ambient vertex set. Two vertices are adjacent iff they lie in different blocks. -/
def fullWreathGraph (b t : ℕ) : SimpleGraph (Fin (b * t)) where
  Adj p q := ¬ sameBlock (b := b) (t := t) p q
  symm := by
    intro p q hpq
    simpa [sameBlock, sameBlockProd, eq_comm] using hpq
  loopless := by
    refine ⟨?_⟩
    intro p hp
    exact hp rfl

@[simp] theorem fullWreathGraph_adj_iff {b t : ℕ} (p q : Fin (b * t)) :
    (fullWreathGraph b t).Adj p q ↔ ¬ sameBlock (b := b) (t := t) p q :=
  Iff.rfl

@[simp] theorem fullWreathGraph_adj_fullWreathCoordEquiv_iff {b t : ℕ}
    (x y : Fin b × Fin t) :
    (fullWreathGraph b t).Adj (fullWreathCoordEquiv b t x) (fullWreathCoordEquiv b t y) ↔
      x.1 ≠ y.1 := by
  simp [fullWreathGraph, sameBlock, sameBlockProd]

theorem fullWreathSubgroup_le_graphAutSubgroup {b t : ℕ} :
    fullWreathSubgroup b t ≤ graphAutSubgroup (fullWreathGraph b t) := by
  intro σ hσ p q
  have hblock := hσ p q
  constructor
  · intro hpq
    exact fun hs => hpq ((hblock.mpr hs))
  · intro hpq
    exact fun hs => hpq ((hblock.mp hs))

theorem graphAutSubgroup_le_fullWreathSubgroup {b t : ℕ} :
    graphAutSubgroup (fullWreathGraph b t) ≤ fullWreathSubgroup b t := by
  intro σ hσ p q
  constructor
  · intro hpq
    by_contra hneq
    have hadj : (fullWreathGraph b t).Adj p q := by
      simp [fullWreathGraph, hneq]
    have himage : (fullWreathGraph b t).Adj (σ p) (σ q) := (hσ p q).2 hadj
    exact himage hpq
  · intro hpq
    by_contra hneq
    have hadj : (fullWreathGraph b t).Adj (σ p) (σ q) := by
      simp [fullWreathGraph, hneq]
    have hpre : (fullWreathGraph b t).Adj p q := (hσ p q).1 hadj
    exact hpre hpq

/-- The complete multipartite graph automorphism subgroup is exactly the
literal full wreath subgroup. -/
theorem fullWreathGraphAutSubgroup_eq_fullWreathSubgroup {b t : ℕ} :
    graphAutSubgroup (fullWreathGraph b t) = fullWreathSubgroup b t := by
  apply le_antisymm
  · exact graphAutSubgroup_le_fullWreathSubgroup (b := b) (t := t)
  · exact fullWreathSubgroup_le_graphAutSubgroup (b := b) (t := t)

theorem fullWreathSubgroup_transitive {b t : ℕ} (p q : Fin (b * t)) :
    ∃ σ : fullWreathSubgroup b t, (σ : Equiv.Perm (Fin (b * t))) p = q := by
  let bp := blockIndex (b := b) (t := t) p
  let bq := blockIndex (b := b) (t := t) q
  let sp := slotIndex (b := b) (t := t) p
  let sq := slotIndex (b := b) (t := t) q
  let σ : Equiv.Perm (Fin (b * t)) :=
    flatProdCongrPerm (b := b) (t := t) (Equiv.swap bp bq) (Equiv.swap sp sq)
  have hσ : σ ∈ fullWreathSubgroup b t :=
    flatProdCongrPerm_mem_fullWreathSubgroup (b := b) (t := t)
      (Equiv.swap bp bq) (Equiv.swap sp sq)
  refine ⟨⟨σ, hσ⟩, ?_⟩
  rw [show p = fullWreathCoordEquiv b t (bp, sp) by
        simp [bp, sp, fullWreathCoordEquiv_blockIndex_slotIndex],
      flatProdCongrPerm_apply_fullWreathCoordEquiv]
  simp [bp, bq, sp, sq, fullWreathCoordEquiv_blockIndex_slotIndex]

theorem fullWreathGraph_vertexTransitive {b t : ℕ} :
    ∀ p q : Fin (b * t),
      ∃ σ : graphAutSubgroup (fullWreathGraph b t), (σ : Equiv.Perm (Fin (b * t))) p = q := by
  intro p q
  rcases fullWreathSubgroup_transitive (b := b) (t := t) p q with ⟨σ, hσ⟩
  refine ⟨⟨σ, ?_⟩, hσ⟩
  rw [fullWreathGraphAutSubgroup_eq_fullWreathSubgroup (b := b) (t := t)]
  exact σ.property

theorem fullWreathGraph_hasEdge {b t : ℕ} (hb : 1 < b) (_ht : 1 < t) :
    ∃ p q : Fin (b * t), (fullWreathGraph b t).Adj p q := by
  let b0 : Fin b := ⟨0, lt_trans Nat.zero_lt_one hb⟩
  let b1 : Fin b := ⟨1, hb⟩
  let t0 : Fin t := ⟨0, lt_trans Nat.zero_lt_one _ht⟩
  refine ⟨fullWreathCoordEquiv b t (b0, t0), fullWreathCoordEquiv b t (b1, t0), ?_⟩
  simp [fullWreathGraph, sameBlock, sameBlockProd, b0, b1, t0]

/-- The Boolean row of the whole canonical block containing `v`. -/
def blockRow (b t : ℕ) (v : Fin (b * t)) : BoolSeq (b * t) :=
  fun w => decide (sameBlock (b := b) (t := t) v w)

@[simp] theorem blockRow_apply {b t : ℕ} (v w : Fin (b * t)) :
    blockRow b t v w = decide (sameBlock (b := b) (t := t) v w) := rfl

@[simp] theorem blockRow_self {b t : ℕ} (v : Fin (b * t)) :
    blockRow b t v v = true := by
  simp [blockRow, sameBlock]

theorem blockRow_eq_neighborRow_complement {b t : ℕ} (v : Fin (b * t)) :
    blockRow b t v = (neighborRow (fullWreathGraph b t) v).complement := by
  funext w
  by_cases h : sameBlock (b := b) (t := t) v w
  · simp [blockRow, neighborRow, fullWreathGraph, BoolSeq.complement, h]
  · simp [blockRow, neighborRow, fullWreathGraph, BoolSeq.complement, h]

theorem blockRow_ne_zero {b t : ℕ} (v : Fin (b * t)) :
    blockRow b t v ≠ (BoolSeq.zero : BoolSeq (b * t)) := by
  intro h
  have hval := congrFun h v
  simp [blockRow, BoolSeq.zero] at hval

theorem blockRow_ne_one_of_adj {b t : ℕ} {v w : Fin (b * t)}
    (hvw : (fullWreathGraph b t).Adj v w) :
    blockRow b t v ≠ (BoolSeq.one : BoolSeq (b * t)) := by
  intro h
  have hval := congrFun h w
  simp [blockRow, BoolSeq.one] at hval
  exact hvw hval

theorem exists_sameBlock_ne_of_one_lt_t {b t : ℕ} (ht : 1 < t) (v : Fin (b * t)) :
    ∃ w : Fin (b * t), sameBlock (b := b) (t := t) v w ∧ w ≠ v := by
  haveI : Nontrivial (Fin t) := (Fin.nontrivial_iff_two_le).2 (Nat.succ_le_iff.mpr ht)
  obtain ⟨j, hj⟩ := exists_ne (slotIndex (b := b) (t := t) v)
  let bp := blockIndex (b := b) (t := t) v
  let w : Fin (b * t) := fullWreathCoordEquiv b t (bp, j)
  refine ⟨w, ?_, ?_⟩
  · simp [w, bp, sameBlock, sameBlockProd, blockIndex]
  · intro hw
    have hslot := congrArg (slotIndex (b := b) (t := t)) hw
    exact hj (by simpa [w, bp] using hslot)

theorem blockRow_ne_singletonRow {b t : ℕ} (ht : 1 < t) (v : Fin (b * t)) :
    blockRow b t v ≠ singletonRow v := by
  intro h
  rcases exists_sameBlock_ne_of_one_lt_t (b := b) (t := t) ht v with ⟨w, hblock, hwv⟩
  have hval := congrFun h w
  simp [blockRow, singletonRow, hblock, hwv] at hval

/-- The explicit total singleton-to-block label:
it maps a singleton row to the Boolean row of its whole canonical block. -/
def singletonToBlockLabel (b t : ℕ) : BoolSeq (b * t) → BoolSeq (b * t) :=
  fun x w => by
    classical
    exact decide (∃ v : Fin (b * t), x = singletonRow v ∧ sameBlock (b := b) (t := t) v w)

theorem singletonToBlockLabel_apply_singleton {b t : ℕ} (v : Fin (b * t)) :
    singletonToBlockLabel b t (singletonRow v) = blockRow b t v := by
  funext w
  classical
  have hiff :
      (∃ u : Fin (b * t), singletonRow v = singletonRow u ∧ sameBlock (b := b) (t := t) u w) ↔
        sameBlock (b := b) (t := t) v w := by
    constructor
    · rintro ⟨u, hu, huw⟩
      simpa [singletonRow_injective hu] using huw
    · intro hvw
      exact ⟨v, rfl, hvw⟩
  by_cases h : sameBlock (b := b) (t := t) v w
  · have h' :
        ∃ u : Fin (b * t), singletonRow v = singletonRow u ∧ sameBlock (b := b) (t := t) u w :=
      hiff.mpr h
    simp [singletonToBlockLabel, blockRow, h, h']
  · have h' :
        ¬ ∃ u : Fin (b * t), singletonRow v = singletonRow u ∧ sameBlock (b := b) (t := t) u w :=
      fun hx => h (hiff.mp hx)
    simp [singletonToBlockLabel, blockRow, h, h']

theorem blockRow_rightAct {b t : ℕ} {σ : Equiv.Perm (Fin (b * t))}
    (hσ : σ ∈ fullWreathSubgroup b t) (v : Fin (b * t)) :
    (blockRow b t v).rightAct σ = blockRow b t (σ⁻¹ v) := by
  funext w
  change decide (sameBlock (b := b) (t := t) v (σ w)) =
    decide (sameBlock (b := b) (t := t) (σ⁻¹ v) w)
  have hadd :
      sameBlock (b := b) (t := t) v (σ w) ↔ sameBlock (b := b) (t := t) (σ⁻¹ v) w := by
    simpa using (hσ (σ⁻¹ v) w)
  exact Bool.decide_congr hadd

/-- The named singleton-to-block active label for the full wreath subgroup. -/
def fullWreathActiveFPFLabel {b t : ℕ} (hb : 1 < b) (ht : 1 < t) :
    ActiveFPFLabel (fullWreathSubgroup b t) where
  source := singletonSource
  label := singletonToBlockLabel b t
  source_outside := by
    intro x hx hxFixed
    rcases hx with ⟨v, rfl⟩
    rcases (mem_fullyFixed_iff_eq_zero_or_eq_one_of_transitive
      (fullWreathSubgroup b t) (fullWreathSubgroup_transitive (b := b) (t := t))).mp hxFixed with
      hzero | hone
    · exact singletonRow_ne_zero v hzero
    · rcases exists_neighbor_of_transitive_edge (fullWreathGraph b t)
        (fullWreathGraph_vertexTransitive (b := b) (t := t))
        (fullWreathGraph_hasEdge (b := b) (t := t) hb ht) v with ⟨w, hvw⟩
      exact singletonRow_ne_one_of_adj (fullWreathGraph b t) hvw hone
  source_invariant := by
    intro x hx σ hσ
    rcases hx with ⟨v, rfl⟩
    exact ⟨σ⁻¹ v, singletonRow_rightAct v σ⟩
  source_transitive := by
    intro x hx y hy
    rcases hx with ⟨v, rfl⟩
    rcases hy with ⟨w, rfl⟩
    rcases fullWreathSubgroup_transitive (b := b) (t := t) w v with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have hginv : ((g : Equiv.Perm (Fin (b * t)))⁻¹) v = w := by
      simpa using ((g : Equiv.Perm (Fin (b * t))).symm_apply_eq.mpr hg.symm)
    simp [singletonRow_rightAct, hginv]
  equivariant := by
    intro σ hσ x hx
    rcases hx with ⟨v, rfl⟩
    rw [singletonRow_rightAct,
      singletonToBlockLabel_apply_singleton,
      singletonToBlockLabel_apply_singleton,
      blockRow_rightAct hσ]
  fpf := by
    intro x hx hEq
    rcases hx with ⟨v, rfl⟩
    rw [singletonToBlockLabel_apply_singleton] at hEq
    exact blockRow_ne_singletonRow (b := b) (t := t) ht v hEq
  active := by
    rcases fullWreathGraph_hasEdge (b := b) (t := t) hb ht with ⟨v, w, hvw⟩
    refine ⟨singletonRow v, singletonRow_mem_singletonSource v, ?_⟩
    rw [singletonToBlockLabel_apply_singleton]
    intro hFixed
    rcases (mem_fullyFixed_iff_eq_zero_or_eq_one_of_transitive
      (fullWreathSubgroup b t) (fullWreathSubgroup_transitive (b := b) (t := t))).mp hFixed with
      hzero | hone
    · exact blockRow_ne_zero (b := b) (t := t) v hzero
    · exact blockRow_ne_one_of_adj (b := b) (t := t) hvw hone

/-- The explicit graph of singleton rows paired with their full block rows. -/
def fullWreathLabelGraph (b t : ℕ) : Set (BoolSeq (b * t) × BoolSeq (b * t)) :=
  {p | ∃ v : Fin (b * t), p.1 = singletonRow v ∧ p.2 = blockRow b t v}

theorem mem_fullWreathLabelGraph_iff {b t : ℕ} (p : BoolSeq (b * t) × BoolSeq (b * t)) :
    p ∈ fullWreathLabelGraph b t ↔
      ∃ v : Fin (b * t), p.1 = singletonRow v ∧ p.2 = blockRow b t v :=
  Iff.rfl

@[simp] theorem fullWreathLabelGraph_mk_mem {b t : ℕ} (v : Fin (b * t)) :
    (singletonRow v, blockRow b t v) ∈ fullWreathLabelGraph b t := by
  exact ⟨v, rfl, rfl⟩

theorem labelGraph_fullWreathActiveFPFLabel_eq_fullWreathLabelGraph {b t : ℕ}
    (hb : 1 < b) (ht : 1 < t) :
    labelGraph (fullWreathActiveFPFLabel (b := b) (t := t) hb ht) =
      fullWreathLabelGraph b t := by
  ext p
  cases p with
  | mk x y =>
      constructor
      · rintro ⟨hpSrc, hpLbl⟩
        rcases hpSrc with ⟨v, rfl⟩
        exact ⟨v, rfl, by
          simpa [fullWreathActiveFPFLabel, singletonToBlockLabel_apply_singleton] using hpLbl⟩
      · rintro ⟨v, hv₁, hv₂⟩
        refine ⟨⟨v, hv₁⟩, ?_⟩
        rw [hv₁]
        change y = singletonToBlockLabel b t (singletonRow v)
        rw [singletonToBlockLabel_apply_singleton]
        exact hv₂

theorem fullWreathSubgroup_le_graphStabIn_top_fullWreathLabelGraph {b t : ℕ} :
    fullWreathSubgroup b t ≤ graphStabIn ⊤ (fullWreathLabelGraph b t) := by
  intro σ hσ
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨v, hv₁, hv₂⟩
    refine ⟨σ⁻¹ v, ?_, ?_⟩
    · rw [hv₁, singletonRow_rightAct]
    · rw [hv₂, blockRow_rightAct hσ]
  · have hσinv : σ⁻¹ ∈ fullWreathSubgroup b t := (fullWreathSubgroup b t).inv_mem hσ
    intro p hp
    rcases hp with ⟨v, hv₁, hv₂⟩
    refine ⟨σ v, ?_, ?_⟩
    · rw [hv₁, singletonRow_rightAct]
      simp
    · rw [hv₂, blockRow_rightAct hσinv]
      simp

theorem graphStabIn_top_fullWreathLabelGraph_le_fullWreathSubgroup {b t : ℕ} :
    graphStabIn ⊤ (fullWreathLabelGraph b t) ≤ fullWreathSubgroup b t := by
  intro σ hσ p q
  have hbase :
      (singletonRow (σ p), blockRow b t (σ p)) ∈ fullWreathLabelGraph b t :=
    fullWreathLabelGraph_mk_mem (b := b) (t := t) (σ p)
  have himage := hσ.2.1 _ hbase
  rcases himage with ⟨u, hu₁, hu₂⟩
  have hu : u = p := by
    apply singletonRow_injective
    simpa [singletonRow_rightAct] using hu₁.symm
  subst u
  have hrows : (blockRow b t (σ p)).rightAct σ = blockRow b t p := by
    simpa [singletonRow_rightAct] using hu₂
  have hdecEq :
      decide (sameBlock (b := b) (t := t) (σ p) (σ q)) =
        decide (sameBlock (b := b) (t := t) p q) := by
    simpa [blockRow, BoolSeq.rightAct] using congrFun hrows q
  constructor
  · intro hpq
    have hdec : decide (sameBlock (b := b) (t := t) (σ p) (σ q)) = true := by
      simpa using hpq
    rw [hdecEq] at hdec
    exact (decide_eq_true_iff).mp hdec
  · intro hpq
    have hdec : decide (sameBlock (b := b) (t := t) p q) = true := by
      simpa using hpq
    rw [← hdecEq] at hdec
    exact (decide_eq_true_iff).mp hdec

theorem graphStabIn_top_fullWreathLabelGraph_eq_fullWreathSubgroup {b t : ℕ} :
    graphStabIn ⊤ (fullWreathLabelGraph b t) = fullWreathSubgroup b t := by
  apply le_antisymm
  · exact graphStabIn_top_fullWreathLabelGraph_le_fullWreathSubgroup (b := b) (t := t)
  · exact fullWreathSubgroup_le_graphStabIn_top_fullWreathLabelGraph (b := b) (t := t)

/-- Exact label-graph recovery theorem for the unbounded full imprimitive wreath
family. -/
theorem fullWreath_labelGraph_exact {b t : ℕ} (hb : 1 < b) (ht : 1 < t) :
    graphStabIn ⊤
        (labelGraph (fullWreathActiveFPFLabel (b := b) (t := t) hb ht)) =
      fullWreathSubgroup b t := by
  rw [labelGraph_fullWreathActiveFPFLabel_eq_fullWreathLabelGraph (b := b) (t := t) hb ht]
  exact graphStabIn_top_fullWreathLabelGraph_eq_fullWreathSubgroup (b := b) (t := t)

/-- Exact residual-graph recovery theorem for the unbounded full imprimitive
wreath family, keeping the real `residualGraphOf` semantics. -/
theorem fullWreath_residualGraph_exact {b t : ℕ} (hb : 1 < b) (ht : 1 < t) :
    graphStabIn (outsideStab (fullWreathSubgroup b t))
        (residualGraphOf
          [fullWreathActiveFPFLabel (b := b) (t := t) hb ht]) =
      fullWreathSubgroup b t := by
  let α := fullWreathActiveFPFLabel (b := b) (t := t) hb ht
  have hOutside :
      outsideStab (fullWreathSubgroup b t) = ⊤ :=
    outsideStab_eq_top_of_transitive (fullWreathSubgroup b t)
      (fullWreathSubgroup_transitive (b := b) (t := t))
  have hSel :
      graphStabIn (outsideStab (fullWreathSubgroup b t)) (selectedGraph [α]) =
        fullWreathSubgroup b t := by
    rw [hOutside, selectedGraph_singleton_eq_labelGraph α]
    simpa [α] using fullWreath_labelGraph_exact (b := b) (t := t) hb ht
  exact graphStab_residual_eq_G_of_selected_le [α] (le_of_eq hSel)

/-- `RecoverableActiveBaseSelection` for the literal full imprimitive wreath
subgroup on the flattened ambient symmetric group. -/
theorem fullWreath_recoverable {b t : ℕ} (hb : 1 < b) (ht : 1 < t) :
    RecoverableActiveBaseSelection (fullWreathSubgroup b t) := by
  let α := fullWreathActiveFPFLabel (b := b) (t := t) hb ht
  refine ⟨[α], by simp [α], singleton_sourcePairwiseDisjoint α, ?_⟩
  simpa [α] using fullWreath_residualGraph_exact (b := b) (t := t) hb ht

end

end PermGroupBoolean.Q2fpf

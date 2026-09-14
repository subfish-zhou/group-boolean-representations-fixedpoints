import PermGroupBoolean.Q2fpf.FixedOrbitReplacement
import Mathlib.Data.Finset.Card

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Permutations preserving a block equivalence relation on coordinates. -/
def blockStabilizer (r : Setoid (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i j, r.r i j ↔ r.r (σ i) (σ j)}
  one_mem' := by
    intro i j
    simp
  mul_mem' := by
    intro σ τ hσ hτ i j
    constructor
    · intro hij
      exact (hσ (τ i) (τ j)).1 ((hτ i j).1 hij)
    · intro hij
      exact (hτ i j).2 ((hσ (τ i) (τ j)).2 hij)
  inv_mem' := by
    intro σ hσ i j
    simpa using (hσ (σ⁻¹ i) (σ⁻¹ j)).symm

@[simp] theorem mem_blockStabilizer_iff
    (r : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ blockStabilizer r ↔ ∀ i j, r.r i j ↔ r.r (σ i) (σ j) :=
  Iff.rfl

/-- Block closure: turn on coordinate `i` iff `x` is true somewhere on the
`r`-block of `i`. -/
noncomputable def blockClosure (r : Setoid (Fin n)) (x : BoolSeq n) : BoolSeq n := by
  classical
  exact fun i => decide (∃ j : Fin n, r.r i j ∧ x j = true)

/-- Block interior: turn on coordinate `i` iff `x` is true everywhere on the
`r`-block of `i`. -/
noncomputable def blockInterior (r : Setoid (Fin n)) (x : BoolSeq n) : BoolSeq n := by
  classical
  exact fun i => decide (∀ j : Fin n, r.r i j → x j = true)

/-- Complement-after-closure: `(blockClosure r x)ᶜ`. -/
noncomputable def blockClosureThenComplement
    (r : Setoid (Fin n)) (x : BoolSeq n) : BoolSeq n :=
  (blockClosure r x).complement

/-- Closure-of-complement: `blockClosure r (xᶜ)`. -/
noncomputable def blockClosureOfComplement
    (r : Setoid (Fin n)) (x : BoolSeq n) : BoolSeq n :=
  blockClosure r x.complement

/-- Complement-after-interior: `(blockInterior r x)ᶜ`. -/
noncomputable def blockInteriorThenComplement
    (r : Setoid (Fin n)) (x : BoolSeq n) : BoolSeq n :=
  (blockInterior r x).complement

/-- Interior-of-complement: `blockInterior r (xᶜ)`. -/
noncomputable def blockInteriorOfComplement
    (r : Setoid (Fin n)) (x : BoolSeq n) : BoolSeq n :=
  blockInterior r x.complement

@[simp] theorem blockClosure_apply_true_iff
    (r : Setoid (Fin n)) (x : BoolSeq n) (i : Fin n) :
    blockClosure r x i = true ↔ ∃ j : Fin n, r.r i j ∧ x j = true := by
  classical
  simp [blockClosure]

@[simp] theorem blockInterior_apply_true_iff
    (r : Setoid (Fin n)) (x : BoolSeq n) (i : Fin n) :
    blockInterior r x i = true ↔ ∀ j : Fin n, r.r i j → x j = true := by
  classical
  simp [blockInterior]

theorem blockClosure_true_of_true
    (r : Setoid (Fin n)) {x : BoolSeq n} {i : Fin n} (hxi : x i = true) :
    blockClosure r x i = true := by
  exact (blockClosure_apply_true_iff r x i).2 ⟨i, r.refl i, hxi⟩

theorem blockInterior_true_implies_true
    (r : Setoid (Fin n)) {x : BoolSeq n} {i : Fin n}
    (hi : blockInterior r x i = true) :
    x i = true := by
  exact (blockInterior_apply_true_iff r x i).1 hi i (r.refl i)

theorem boolSeq_ne_iff_exists
    (x y : BoolSeq n) :
    x ≠ y ↔ ∃ i : Fin n, x i ≠ y i := by
  constructor
  · intro hxy
    classical
    by_cases hEx : ∃ i : Fin n, x i ≠ y i
    · exact hEx
    · exact False.elim (hxy (funext (by
        intro i
        by_cases hi : x i = y i
        · exact hi
        · exact False.elim (hEx ⟨i, hi⟩))))
  · rintro ⟨i, hi⟩ hEq
    exact hi (congrFun hEq i)

@[simp] theorem blockInterior_apply_false_iff
    (r : Setoid (Fin n)) (x : BoolSeq n) (i : Fin n) :
    blockInterior r x i = false ↔ ∃ j : Fin n, r.r i j ∧ x j = false := by
  classical
  constructor
  · intro hiFalse
    have hNotAll : ¬ ∀ j : Fin n, r.r i j → x j = true := by
      intro hAll
      have hiTrue : blockInterior r x i = true :=
        (blockInterior_apply_true_iff r x i).2 hAll
      have : False := by simpa [hiTrue] using hiFalse
      exact this
    rcases not_forall.mp hNotAll with ⟨j, hj⟩
    by_cases hij : r.r i j
    · have hxjNotTrue : ¬ x j = true := by
        intro hxjTrue
        exact hj (by intro _; exact hxjTrue)
      have hxjFalse : x j = false := by
        cases hxj : x j <;> simp [hxj] at hxjNotTrue ⊢
      exact ⟨j, hij, hxjFalse⟩
    · exact False.elim (hj (by intro h; exact (hij h).elim))
  · rintro ⟨j, hij, hxjFalse⟩
    have hNotAll : ¬ ∀ k : Fin n, r.r i k → x k = true := by
      intro hAll
      have hxjTrue : x j = true := hAll j hij
      simp [hxjFalse] at hxjTrue
    have hDec : decide (∀ k : Fin n, r.r i k → x k = true) = false :=
      decide_eq_false_iff_not.mpr hNotAll
    simpa [blockInterior] using hDec

theorem blockClosure_ne_self_iff
    (r : Setoid (Fin n)) (x : BoolSeq n) :
    blockClosure r x ≠ x ↔
      ∃ i : Fin n, x i = false ∧ ∃ j : Fin n, r.r i j ∧ x j = true := by
  constructor
  · intro hne
    rcases (boolSeq_ne_iff_exists (blockClosure r x) x).1 hne with ⟨i, hi⟩
    by_cases hxi : x i = true
    · have hci : blockClosure r x i = true := blockClosure_true_of_true r hxi
      exact False.elim (hi (by simpa [hxi] using hci))
    · have hxiFalse : x i = false := by
        cases h : x i <;> simp [h] at hxi ⊢
      have hciTrue : blockClosure r x i = true := by
        by_cases hci : blockClosure r x i = true
        · exact hci
        · have hciFalse : blockClosure r x i = false := by
            cases h : blockClosure r x i <;> simp [h] at hci ⊢
          exact False.elim (hi (by simpa [hciFalse, hxiFalse]))
      exact ⟨i, hxiFalse, (blockClosure_apply_true_iff r x i).1 hciTrue⟩
  · rintro ⟨i, hxiFalse, j, hij, hxjTrue⟩
    intro hEq
    have hciTrue : blockClosure r x i = true :=
      (blockClosure_apply_true_iff r x i).2 ⟨j, hij, hxjTrue⟩
    have hPoint : blockClosure r x i = x i := congrFun hEq i
    have : true = false := by simpa [hciTrue, hxiFalse] using hPoint
    cases this

theorem blockInterior_ne_self_iff
    (r : Setoid (Fin n)) (x : BoolSeq n) :
    blockInterior r x ≠ x ↔
      ∃ i : Fin n, x i = true ∧ ∃ j : Fin n, r.r i j ∧ x j = false := by
  constructor
  · intro hne
    rcases (boolSeq_ne_iff_exists (blockInterior r x) x).1 hne with ⟨i, hi⟩
    have hxiTrue : x i = true := by
      by_cases hxi : x i = true
      · exact hxi
      · have hxiFalse : x i = false := by
          cases h : x i <;> simp [h] at hxi ⊢
        have hiFalse : blockInterior r x i = false := by
          by_cases hiVal : blockInterior r x i = false
          · exact hiVal
          · have hiTrue : blockInterior r x i = true := by
              cases h : blockInterior r x i <;> simp [h] at hiVal ⊢
            have hxi' : x i = true := blockInterior_true_implies_true r hiTrue
            have : False := by simpa [hxiFalse] using hxi'
            exact False.elim this
        exact False.elim (hi (by simpa [hiFalse, hxiFalse]))
    have hiFalse : blockInterior r x i = false := by
      by_cases hiVal : blockInterior r x i = false
      · exact hiVal
      · have hiTrue : blockInterior r x i = true := by
          cases h : blockInterior r x i <;> simp [h] at hiVal ⊢
        exact False.elim (hi (by simpa [hiTrue, hxiTrue]))
    rcases (blockInterior_apply_false_iff r x i).1 hiFalse with ⟨j, hij, hxjFalse⟩
    exact ⟨i, hxiTrue, j, hij, hxjFalse⟩
  · rintro ⟨i, hxiTrue, j, hij, hxjFalse⟩
    intro hEq
    have hiFalse : blockInterior r x i = false :=
      (blockInterior_apply_false_iff r x i).2 ⟨j, hij, hxjFalse⟩
    have hPoint : blockInterior r x i = x i := congrFun hEq i
    have : false = true := by simpa [hiFalse, hxiTrue] using hPoint
    cases this

theorem blockClosure_rightAct_of_mem_blockStabilizer
    (r : Setoid (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ blockStabilizer r) (x : BoolSeq n) :
    blockClosure r (x.rightAct σ) = (blockClosure r x).rightAct σ := by
  classical
  funext i
  change decide (∃ j : Fin n, r.r i j ∧ x (σ j) = true) =
    decide (∃ j : Fin n, r.r (σ i) j ∧ x j = true)
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, hij, hxj⟩
    exact ⟨σ j, (hσ i j).1 hij, hxj⟩
  · rintro ⟨k, hik, hxk⟩
    refine ⟨σ⁻¹ k, ?_, ?_⟩
    · have hiff : r.r i (σ⁻¹ k) ↔ r.r (σ i) k := by
        simpa using (hσ i (σ⁻¹ k))
      exact hiff.mpr hik
    · simpa using hxk

theorem blockInterior_rightAct_of_mem_blockStabilizer
    (r : Setoid (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ blockStabilizer r) (x : BoolSeq n) :
    blockInterior r (x.rightAct σ) = (blockInterior r x).rightAct σ := by
  classical
  funext i
  change decide (∀ j : Fin n, r.r i j → x (σ j) = true) =
    decide (∀ j : Fin n, r.r (σ i) j → x j = true)
  apply decide_eq_decide.mpr
  constructor
  · intro hAll k hik
    have hiff : r.r i (σ⁻¹ k) ↔ r.r (σ i) k := by
      simpa using (hσ i (σ⁻¹ k))
    have hx : x (σ (σ⁻¹ k)) = true := hAll (σ⁻¹ k) (hiff.mpr hik)
    simpa using hx
  · intro hAll j hij
    have hRel : r.r (σ i) (σ j) := (hσ i j).1 hij
    exact hAll (σ j) hRel

theorem blockClosureOfComplement_rightAct_of_mem_blockStabilizer
    (r : Setoid (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ blockStabilizer r) (x : BoolSeq n) :
    blockClosureOfComplement r (x.rightAct σ) =
      (blockClosureOfComplement r x).rightAct σ := by
  calc
    blockClosureOfComplement r (x.rightAct σ)
        = blockClosure r ((x.rightAct σ).complement) := rfl
    _ = blockClosure r (x.complement.rightAct σ) := by
          simp [complement_rightAct]
    _ = (blockClosure r x.complement).rightAct σ :=
          blockClosure_rightAct_of_mem_blockStabilizer r hσ x.complement
    _ = (blockClosureOfComplement r x).rightAct σ := rfl

theorem blockInteriorOfComplement_rightAct_of_mem_blockStabilizer
    (r : Setoid (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ blockStabilizer r) (x : BoolSeq n) :
    blockInteriorOfComplement r (x.rightAct σ) =
      (blockInteriorOfComplement r x).rightAct σ := by
  calc
    blockInteriorOfComplement r (x.rightAct σ)
        = blockInterior r ((x.rightAct σ).complement) := rfl
    _ = blockInterior r (x.complement.rightAct σ) := by
          simp [complement_rightAct]
    _ = (blockInterior r x.complement).rightAct σ :=
          blockInterior_rightAct_of_mem_blockStabilizer r hσ x.complement
    _ = (blockInteriorOfComplement r x).rightAct σ := rfl

theorem blockClosureThenComplement_rightAct_of_mem_blockStabilizer
    (r : Setoid (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ blockStabilizer r) (x : BoolSeq n) :
    blockClosureThenComplement r (x.rightAct σ) =
      (blockClosureThenComplement r x).rightAct σ := by
  calc
    blockClosureThenComplement r (x.rightAct σ)
        = (blockClosure r (x.rightAct σ)).complement := rfl
    _ = ((blockClosure r x).rightAct σ).complement := by
          rw [blockClosure_rightAct_of_mem_blockStabilizer r hσ x]
    _ = (blockClosure r x).complement.rightAct σ := complement_rightAct _ _
    _ = (blockClosureThenComplement r x).rightAct σ := rfl

theorem blockInteriorThenComplement_rightAct_of_mem_blockStabilizer
    (r : Setoid (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ blockStabilizer r) (x : BoolSeq n) :
    blockInteriorThenComplement r (x.rightAct σ) =
      (blockInteriorThenComplement r x).rightAct σ := by
  calc
    blockInteriorThenComplement r (x.rightAct σ)
        = (blockInterior r (x.rightAct σ)).complement := rfl
    _ = ((blockInterior r x).rightAct σ).complement := by
          rw [blockInterior_rightAct_of_mem_blockStabilizer r hσ x]
    _ = (blockInterior r x).complement.rightAct σ := complement_rightAct _ _
    _ = (blockInteriorThenComplement r x).rightAct σ := rfl

/-- De Morgan pair: complement-after-closure equals interior-of-complement. -/
theorem blockClosureThenComplement_eq_blockInteriorOfComplement
    (r : Setoid (Fin n)) (x : BoolSeq n) :
    blockClosureThenComplement r x = blockInteriorOfComplement r x := by
  classical
  funext i
  apply (Bool.eq_iff_iff).2
  simp [blockClosureThenComplement, blockInteriorOfComplement,
    BoolSeq.complement, blockClosure, blockInterior]

/-- De Morgan pair: complement-after-interior equals closure-of-complement. -/
theorem blockInteriorThenComplement_eq_blockClosureOfComplement
    (r : Setoid (Fin n)) (x : BoolSeq n) :
    blockInteriorThenComplement r x = blockClosureOfComplement r x := by
  classical
  funext i
  apply (Bool.eq_iff_iff).2
  simp [blockInteriorThenComplement, blockClosureOfComplement,
    BoolSeq.complement, blockClosure, blockInterior]

/-- Naturality relative to a subgroup action (ground right action). -/
def SubgroupNaturalTarget
    (H : Subgroup (Equiv.Perm (Fin n))) (t : BoolSeq n → BoolSeq n) : Prop :=
  ∀ σ ∈ H, ∀ x : BoolSeq n, t (x.rightAct σ) = (t x).rightAct σ

/-- Naturality relative to the block-stabilizer subgroup of `r`. -/
def BlockNaturalTarget
    (r : Setoid (Fin n)) (t : BoolSeq n → BoolSeq n) : Prop :=
  SubgroupNaturalTarget (blockStabilizer r) t

theorem isGMap_of_subgroupNaturalTarget
    {H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hNat : SubgroupNaturalTarget H t) :
    IsGMap H t := by
  intro σ hσ x
  exact hNat σ hσ x

theorem subgroupNaturalTarget_of_isGMap
    {H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hGMap : IsGMap H t) :
    SubgroupNaturalTarget H t := by
  intro σ hσ x
  exact hGMap σ hσ x

theorem isGMap_of_blockNaturalTarget_of_le
    {r : Setoid (Fin n)} {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hNat : BlockNaturalTarget r t)
    (hGle : G ≤ blockStabilizer r) :
    IsGMap G t := by
  intro σ hσ x
  exact hNat σ (hGle hσ) x

theorem blockClosure_blockNaturalTarget (r : Setoid (Fin n)) :
    BlockNaturalTarget r (blockClosure r) := by
  intro σ hσ x
  exact blockClosure_rightAct_of_mem_blockStabilizer r hσ x

theorem blockInterior_blockNaturalTarget (r : Setoid (Fin n)) :
    BlockNaturalTarget r (blockInterior r) := by
  intro σ hσ x
  exact blockInterior_rightAct_of_mem_blockStabilizer r hσ x

theorem blockClosureOfComplement_blockNaturalTarget (r : Setoid (Fin n)) :
    BlockNaturalTarget r (blockClosureOfComplement r) := by
  intro σ hσ x
  exact blockClosureOfComplement_rightAct_of_mem_blockStabilizer r hσ x

theorem blockInteriorOfComplement_blockNaturalTarget (r : Setoid (Fin n)) :
    BlockNaturalTarget r (blockInteriorOfComplement r) := by
  intro σ hσ x
  exact blockInteriorOfComplement_rightAct_of_mem_blockStabilizer r hσ x

theorem blockClosureThenComplement_blockNaturalTarget (r : Setoid (Fin n)) :
    BlockNaturalTarget r (blockClosureThenComplement r) := by
  intro σ hσ x
  exact blockClosureThenComplement_rightAct_of_mem_blockStabilizer r hσ x

theorem blockInteriorThenComplement_blockNaturalTarget (r : Setoid (Fin n)) :
    BlockNaturalTarget r (blockInteriorThenComplement r) := by
  intro σ hσ x
  exact blockInteriorThenComplement_rightAct_of_mem_blockStabilizer r hσ x

theorem replaceFixedOrbitWithTarget_G_equivariant_of_blockNaturalTarget
    {r : Setoid (Fin n)}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hNat : BlockNaturalTarget r t)
    (hGle : G ≤ blockStabilizer r) :
    IsGMap G (replaceFixedOrbitWithTarget f O t) := by
  exact replaceFixedOrbitWithTarget_G_equivariant hGmap
    (isGMap_of_blockNaturalTarget_of_le hNat hGle) hOinv

/-- Replace `O` by block closure. -/
noncomputable def replaceFixedOrbitWithBlockClosure
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (r : Setoid (Fin n)) : BoolSeq n → BoolSeq n :=
  replaceFixedOrbitWithTarget f O (blockClosure r)

/-- Replace `O` by block interior. -/
noncomputable def replaceFixedOrbitWithBlockInterior
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (r : Setoid (Fin n)) : BoolSeq n → BoolSeq n :=
  replaceFixedOrbitWithTarget f O (blockInterior r)

/-- Replace `O` by complement-after-closure target. -/
noncomputable def replaceFixedOrbitWithBlockClosureThenComplement
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (r : Setoid (Fin n)) : BoolSeq n → BoolSeq n :=
  replaceFixedOrbitWithTarget f O (blockClosureThenComplement r)

/-- Replace `O` by complement-after-interior target. -/
noncomputable def replaceFixedOrbitWithBlockInteriorThenComplement
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (r : Setoid (Fin n)) : BoolSeq n → BoolSeq n :=
  replaceFixedOrbitWithTarget f O (blockInteriorThenComplement r)

theorem replaceFixedOrbitWithBlockClosure_G_equivariant
    {r : Setoid (Fin n)} {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hGle : G ≤ blockStabilizer r) :
    IsGMap G (replaceFixedOrbitWithBlockClosure f O r) := by
  simpa [replaceFixedOrbitWithBlockClosure] using
    (replaceFixedOrbitWithTarget_G_equivariant_of_blockNaturalTarget
      (r := r) (G := G) (f := f) (O := O) (t := blockClosure r)
      hGmap hOinv (blockClosure_blockNaturalTarget r) hGle)

theorem replaceFixedOrbitWithBlockInterior_G_equivariant
    {r : Setoid (Fin n)} {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hGle : G ≤ blockStabilizer r) :
    IsGMap G (replaceFixedOrbitWithBlockInterior f O r) := by
  simpa [replaceFixedOrbitWithBlockInterior] using
    (replaceFixedOrbitWithTarget_G_equivariant_of_blockNaturalTarget
      (r := r) (G := G) (f := f) (O := O) (t := blockInterior r)
      hGmap hOinv (blockInterior_blockNaturalTarget r) hGle)

theorem replaceFixedOrbitWithBlockClosureThenComplement_G_equivariant
    {r : Setoid (Fin n)} {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hGle : G ≤ blockStabilizer r) :
    IsGMap G (replaceFixedOrbitWithBlockClosureThenComplement f O r) := by
  simpa [replaceFixedOrbitWithBlockClosureThenComplement] using
    (replaceFixedOrbitWithTarget_G_equivariant_of_blockNaturalTarget
      (r := r) (G := G) (f := f) (O := O) (t := blockClosureThenComplement r)
      hGmap hOinv (blockClosureThenComplement_blockNaturalTarget r) hGle)

theorem replaceFixedOrbitWithBlockInteriorThenComplement_G_equivariant
    {r : Setoid (Fin n)} {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hGle : G ≤ blockStabilizer r) :
    IsGMap G (replaceFixedOrbitWithBlockInteriorThenComplement f O r) := by
  simpa [replaceFixedOrbitWithBlockInteriorThenComplement] using
    (replaceFixedOrbitWithTarget_G_equivariant_of_blockNaturalTarget
      (r := r) (G := G) (f := f) (O := O) (t := blockInteriorThenComplement r)
      hGmap hOinv (blockInteriorThenComplement_blockNaturalTarget r) hGle)

theorem replaceFixedOrbitWithBlockClosure_fixedPointFree
    {r : Setoid (Fin n)}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hTargetNe : ∀ x ∈ O, blockClosure r x ≠ x)
    (hOutside : ∀ x, x ∉ O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbitWithBlockClosure f O r) := by
  simpa [replaceFixedOrbitWithBlockClosure] using
    (replaceFixedOrbitWithTarget_fixedPointFree
      (f := f) (O := O) (t := blockClosure r) hTargetNe hOutside)

theorem replaceFixedOrbitWithBlockInterior_fixedPointFree
    {r : Setoid (Fin n)}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hTargetNe : ∀ x ∈ O, blockInterior r x ≠ x)
    (hOutside : ∀ x, x ∉ O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbitWithBlockInterior f O r) := by
  simpa [replaceFixedOrbitWithBlockInterior] using
    (replaceFixedOrbitWithTarget_fixedPointFree
      (f := f) (O := O) (t := blockInterior r) hTargetNe hOutside)

theorem replaceFixedOrbitWithBlockClosureThenComplement_fixedPointFree
    {r : Setoid (Fin n)}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hTargetNe : ∀ x ∈ O, blockClosureThenComplement r x ≠ x)
    (hOutside : ∀ x, x ∉ O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbitWithBlockClosureThenComplement f O r) := by
  simpa [replaceFixedOrbitWithBlockClosureThenComplement] using
    (replaceFixedOrbitWithTarget_fixedPointFree
      (f := f) (O := O) (t := blockClosureThenComplement r) hTargetNe hOutside)

theorem replaceFixedOrbitWithBlockInteriorThenComplement_fixedPointFree
    {r : Setoid (Fin n)}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hTargetNe : ∀ x ∈ O, blockInteriorThenComplement r x ≠ x)
    (hOutside : ∀ x, x ∉ O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbitWithBlockInteriorThenComplement f O r) := by
  simpa [replaceFixedOrbitWithBlockInteriorThenComplement] using
    (replaceFixedOrbitWithTarget_fixedPointFree
      (f := f) (O := O) (t := blockInteriorThenComplement r) hTargetNe hOutside)

/-- Finite set of indices in the block of `i`. -/
noncomputable def blockFinset (r : Setoid (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => r.r i j)

@[simp] theorem mem_blockFinset
    (r : Setoid (Fin n)) (i j : Fin n) :
    j ∈ blockFinset r i ↔ r.r i j := by
  classical
  simp [blockFinset]

/-- Cardinality of the `r`-block of `i`. -/
noncomputable def blockClassCard (r : Setoid (Fin n)) (i : Fin n) : ℕ :=
  (blockFinset r i).card

/-- Number of true coordinates of `x` inside the `r`-block of `i`. -/
noncomputable def blockTrueCount (r : Setoid (Fin n)) (x : BoolSeq n) (i : Fin n) : ℕ :=
  ((blockFinset r i).filter (fun j => x j = true)).card

/-- Profile: for each coordinate, the number of true bits in its block. -/
noncomputable def blockProfile (r : Setoid (Fin n)) (x : BoolSeq n) : Fin n → ℕ :=
  fun i => blockTrueCount r x i

theorem blockTrueCount_eq_of_rel
    (r : Setoid (Fin n)) {i j : Fin n}
    (hij : r.r i j) (x : BoolSeq n) :
    blockTrueCount r x i = blockTrueCount r x j := by
  have hBlockEq : blockFinset r i = blockFinset r j := by
    ext k
    constructor
    · intro hik
      have hik' : r.r i k := (mem_blockFinset r i k).1 hik
      exact (mem_blockFinset r j k).2 (r.trans (r.symm hij) hik')
    · intro hjk
      have hjk' : r.r j k := (mem_blockFinset r j k).1 hjk
      exact (mem_blockFinset r i k).2 (r.trans hij hjk')
  simp [blockTrueCount, hBlockEq]

theorem blockProfile_eq_of_rel
    (r : Setoid (Fin n)) {i j : Fin n}
    (hij : r.r i j) (x : BoolSeq n) :
    blockProfile r x i = blockProfile r x j :=
  blockTrueCount_eq_of_rel r hij x

theorem blockTrueCount_rightAct_of_mem_blockStabilizer
    (r : Setoid (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ blockStabilizer r) (x : BoolSeq n) (i : Fin n) :
    blockTrueCount r (x.rightAct σ) i = blockTrueCount r x (σ i) := by
  classical
  have hMap :
      ((blockFinset r i).filter (fun j => x (σ j) = true)).map σ.toEmbedding =
        (blockFinset r (σ i)).filter (fun j => x j = true) := by
    ext k
    constructor
    · intro hk
      rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
      have hjBlock : j ∈ blockFinset r i := (Finset.mem_filter.mp hj).1
      have hjTrue : x (σ j) = true := (Finset.mem_filter.mp hj).2
      have hRel : r.r (σ i) (σ j) :=
        (hσ i j).1 ((mem_blockFinset r i j).1 hjBlock)
      exact Finset.mem_filter.mpr ⟨(mem_blockFinset r (σ i) (σ j)).2 hRel, hjTrue⟩
    · intro hk
      have hkBlock : k ∈ blockFinset r (σ i) := (Finset.mem_filter.mp hk).1
      have hkTrue : x k = true := (Finset.mem_filter.mp hk).2
      have hiff : r.r i (σ⁻¹ k) ↔ r.r (σ i) k := by
        simpa using (hσ i (σ⁻¹ k))
      have hBack : r.r i (σ⁻¹ k) := hiff.mpr ((mem_blockFinset r (σ i) k).1 hkBlock)
      refine Finset.mem_map.mpr ?_
      refine ⟨σ⁻¹ k, Finset.mem_filter.mpr ⟨(mem_blockFinset r i (σ⁻¹ k)).2 hBack, ?_⟩, ?_⟩
      · simpa using hkTrue
      · simp
  calc
    blockTrueCount r (x.rightAct σ) i
        = ((blockFinset r i).filter (fun j => x (σ j) = true)).card := by
            simp [blockTrueCount, BoolSeq.rightAct]
    _ = (((blockFinset r i).filter (fun j => x (σ j) = true)).map σ.toEmbedding).card := by
          rw [Finset.card_map]
    _ = ((blockFinset r (σ i)).filter (fun j => x j = true)).card := by
          rw [hMap]
    _ = blockTrueCount r x (σ i) := by
          simp [blockTrueCount]

theorem blockProfile_rightAct_of_mem_blockStabilizer
    (r : Setoid (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ blockStabilizer r) (x : BoolSeq n) :
    blockProfile r (x.rightAct σ) = fun i => blockProfile r x (σ i) := by
  funext i
  exact blockTrueCount_rightAct_of_mem_blockStabilizer r hσ x i

theorem blockProfile_transport
    (r : Setoid (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ blockStabilizer r) (x : BoolSeq n) (i : Fin n) :
    blockProfile r (x.rightAct σ) i = blockProfile r x (σ i) :=
  congrFun (blockProfile_rightAct_of_mem_blockStabilizer r hσ x) i

/-- All blocks have the same cardinality `m`. -/
def UniformBlockSize (r : Setoid (Fin n)) (m : ℕ) : Prop :=
  ∀ i : Fin n, blockClassCard r i = m

/-- Existential form of equal block size. -/
def HasUniformBlockSize (r : Setoid (Fin n)) : Prop :=
  ∃ m : ℕ, UniformBlockSize r m

theorem blockTrueCount_add_blockTrueCount_complement
    (r : Setoid (Fin n)) (x : BoolSeq n) (i : Fin n) :
    blockTrueCount r x i + blockTrueCount r x.complement i = blockClassCard r i := by
  classical
  unfold blockTrueCount blockClassCard
  simpa [BoolSeq.complement] using
    (Finset.card_filter_add_card_filter_not
      (s := blockFinset r i) (p := fun j : Fin n => x j = true))

theorem blockTrueCount_complement_eq_blockClassCard_sub
    (r : Setoid (Fin n)) (x : BoolSeq n) (i : Fin n) :
    blockTrueCount r x.complement i = blockClassCard r i - blockTrueCount r x i := by
  have hAdd :
      blockTrueCount r x.complement i + blockTrueCount r x i = blockClassCard r i := by
    simpa [Nat.add_comm] using blockTrueCount_add_blockTrueCount_complement r x i
  exact eq_tsub_of_add_eq hAdd

theorem blockProfile_complement_eq_blockClassCard_sub
    (r : Setoid (Fin n)) (x : BoolSeq n) (i : Fin n) :
    blockProfile r x.complement i = blockClassCard r i - blockProfile r x i := by
  exact blockTrueCount_complement_eq_blockClassCard_sub r x i

theorem blockProfile_complement_eq_uniform_sub
    (r : Setoid (Fin n)) (x : BoolSeq n) {m : ℕ}
    (hUniform : UniformBlockSize r m) (i : Fin n) :
    blockProfile r x.complement i = m - blockProfile r x i := by
  simpa [hUniform i] using blockProfile_complement_eq_blockClassCard_sub r x i

theorem mem_originalCollisionLocus_of_mem_Sym_replaceFixedOrbitWithTarget_of_mem_blockStabilizer
    {r : Setoid (Fin n)} {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hNat : BlockNaturalTarget r t)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbitWithTarget f O t))
    (hσBlock : σ ∈ blockStabilizer r)
    {o : BoolSeq n} (ho : o ∈ O) (hmove : o.rightAct σ ∉ O) :
    o.rightAct σ ∈ originalCollisionLocus f O t := by
  refine ⟨hmove, ?_⟩
  calc
    f (o.rightAct σ) = (t o).rightAct σ :=
      original_value_eq_migrated_target_of_mem_Sym_replaceFixedOrbitWithTarget hσ ho hmove
    _ = t (o.rightAct σ) := (hNat σ hσBlock o).symm

theorem collision_rank_profile_of_mem_Sym_replaceFixedOrbitWithTarget_of_mem_blockStabilizer
    {r : Setoid (Fin n)} {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hNat : BlockNaturalTarget r t)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbitWithTarget f O t))
    (hσBlock : σ ∈ blockStabilizer r)
    {o : BoolSeq n} (ho : o ∈ O) (hmove : o.rightAct σ ∉ O) :
    o.rightAct σ ∈ originalCollisionLocus f O t ∧
      (o.rightAct σ).lambda.card = o.lambda.card ∧
      (∀ i : Fin n, blockProfile r (o.rightAct σ) i = blockProfile r o (σ i)) := by
  refine ⟨?_, lambda_card_rightAct o σ, ?_⟩
  · exact
      mem_originalCollisionLocus_of_mem_Sym_replaceFixedOrbitWithTarget_of_mem_blockStabilizer
        hNat hσ hσBlock ho hmove
  · intro i
    exact blockProfile_transport r hσBlock o i

theorem collision_rank_profile_of_mem_Sym_replaceFixedOrbitWithBlockClosure
    {r : Setoid (Fin n)} {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceFixedOrbitWithBlockClosure f O r))
    (hσBlock : σ ∈ blockStabilizer r)
    {o : BoolSeq n} (ho : o ∈ O) (hmove : o.rightAct σ ∉ O) :
    o.rightAct σ ∈ originalCollisionLocus f O (blockClosure r) ∧
      (o.rightAct σ).lambda.card = o.lambda.card ∧
      (∀ i : Fin n, blockProfile r (o.rightAct σ) i = blockProfile r o (σ i)) := by
  simpa [replaceFixedOrbitWithBlockClosure] using
    (collision_rank_profile_of_mem_Sym_replaceFixedOrbitWithTarget_of_mem_blockStabilizer
      (r := r) (f := f) (t := blockClosure r) (O := O)
      (blockClosure_blockNaturalTarget r) hσ hσBlock ho hmove)

theorem collision_rank_profile_of_mem_Sym_replaceFixedOrbitWithBlockInterior
    {r : Setoid (Fin n)} {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceFixedOrbitWithBlockInterior f O r))
    (hσBlock : σ ∈ blockStabilizer r)
    {o : BoolSeq n} (ho : o ∈ O) (hmove : o.rightAct σ ∉ O) :
    o.rightAct σ ∈ originalCollisionLocus f O (blockInterior r) ∧
      (o.rightAct σ).lambda.card = o.lambda.card ∧
      (∀ i : Fin n, blockProfile r (o.rightAct σ) i = blockProfile r o (σ i)) := by
  simpa [replaceFixedOrbitWithBlockInterior] using
    (collision_rank_profile_of_mem_Sym_replaceFixedOrbitWithTarget_of_mem_blockStabilizer
      (r := r) (f := f) (t := blockInterior r) (O := O)
      (blockInterior_blockNaturalTarget r) hσ hσBlock ho hmove)

end PermGroupBoolean.Q2fpf

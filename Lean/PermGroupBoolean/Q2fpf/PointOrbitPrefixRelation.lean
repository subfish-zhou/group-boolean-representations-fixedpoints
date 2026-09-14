import PermGroupBoolean.Q2fpf.GroundOrbitBlocks
import PermGroupBoolean.Q2fpf.GroundOrbitFinPartitionData
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun z : BoolSeq n => z.rightAct σ) := by
  intro z w h
  funext j
  have := congrFun h (σ.symm j)
  simpa using this

/-- Caller-supplied ordered ground blocks that are nonempty, pairwise disjoint,
cover `Fin n`, are setwise `G`-invariant, and are point orbits for `G`. -/
structure OrderedPointOrbitBlocks (G : Subgroup (Equiv.Perm (Fin n))) where
  blockCount : ℕ
  blockCount_pos : 0 < blockCount
  block : Fin blockCount → Finset (Fin n)
  block_nonempty : ∀ i : Fin blockCount, (block i).Nonempty
  block_disjoint : ∀ {i j : Fin blockCount}, i ≠ j → Disjoint (block i) (block j)
  block_cover : ∀ j : Fin n, ∃ i : Fin blockCount, j ∈ block i
  block_invariant :
    ∀ (i : Fin blockCount) (g : G) (j : Fin n),
      j ∈ block i ↔ (g : Equiv.Perm (Fin n)) j ∈ block i
  block_transitive :
    ∀ (i : Fin blockCount) {j k : Fin n},
      j ∈ block i → k ∈ block i →
      ∃ g : G, (g : Equiv.Perm (Fin n)) j = k

namespace OrderedPointOrbitBlocks

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- The union of the first `k` ordered point-orbit blocks. -/
def prefixSupport (B : OrderedPointOrbitBlocks G) (k : ℕ) : Set (Fin n) :=
  {j | ∃ i : Fin B.blockCount, i.val < k ∧ j ∈ B.block i}

/-- The Boolean characteristic row of the first `k` ordered point-orbit blocks. -/
noncomputable def prefixRow (B : OrderedPointOrbitBlocks G) (k : ℕ) : BoolSeq n := by
  classical
  exact fun j => decide (j ∈ B.prefixSupport k)

/-- The proper nontrivial ordered prefixes `P₁, …, P_{m-1}`. -/
def strictPrefixRelation (B : OrderedPointOrbitBlocks G) : Set (BoolSeq n) :=
  {z | ∃ k, 1 ≤ k ∧ k < B.blockCount ∧ z = B.prefixRow k}

/-- Permutations preserving every caller-supplied block setwise. -/
def blockSetwiseStabilizer (B : OrderedPointOrbitBlocks G) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i : Fin B.blockCount, ∀ j : Fin n, j ∈ B.block i ↔ σ j ∈ B.block i}
  one_mem' := by
    intro i j
    simp
  mul_mem' := by
    intro σ τ hσ hτ i j
    constructor
    · intro hj
      simpa using (hσ i (τ j)).1 ((hτ i j).1 hj)
    · intro hj
      exact (hτ i j).2 ((hσ i (τ j)).2 (by simpa using hj))
  inv_mem' := by
    intro σ hσ i j
    have h := hσ i (σ⁻¹ j)
    simpa using h.symm

theorem mem_block_of_groundOrbitRel
    (B : OrderedPointOrbitBlocks G) (i : Fin B.blockCount)
    {j k : Fin n}
    (hj : j ∈ B.block i) (hjk : groundOrbitRel G j k) :
    k ∈ B.block i := by
  rcases hjk with ⟨g, hg⟩
  have hgj : (g : Equiv.Perm (Fin n)) j ∈ B.block i :=
    (B.block_invariant i g j).1 hj
  simpa [hg] using hgj

theorem groundOrbitRel_of_mem_block
    (B : OrderedPointOrbitBlocks G) (i : Fin B.blockCount)
    {j k : Fin n}
    (hj : j ∈ B.block i) (hk : k ∈ B.block i) :
    groundOrbitRel G j k := by
  rcases B.block_transitive i hj hk with ⟨g, hg⟩
  exact ⟨g, hg⟩

@[simp] theorem prefixRow_apply_eq_true_iff
    (B : OrderedPointOrbitBlocks G) {k : ℕ} {j : Fin n} :
    B.prefixRow k j = true ↔ j ∈ B.prefixSupport k := by
  classical
  simp [prefixRow]

@[simp] theorem prefixRow_apply_eq_false_iff
    (B : OrderedPointOrbitBlocks G) {k : ℕ} {j : Fin n} :
    B.prefixRow k j = false ↔ j ∉ B.prefixSupport k := by
  classical
  simp [prefixRow]

@[simp] theorem prefixRow_zero_eq_zero (B : OrderedPointOrbitBlocks G) :
    B.prefixRow 0 = BoolSeq.zero := by
  classical
  funext j
  simp [prefixRow, prefixSupport, BoolSeq.zero]

theorem prefixSupport_mono (B : OrderedPointOrbitBlocks G) {k l : ℕ}
    (hkl : k ≤ l) :
    B.prefixSupport k ⊆ B.prefixSupport l := by
  rintro j ⟨i, hi, hij⟩
  exact ⟨i, lt_of_lt_of_le hi hkl, hij⟩

theorem prefixRow_lambda_subset (B : OrderedPointOrbitBlocks G) {k l : ℕ}
    (hkl : k ≤ l) :
    (B.prefixRow k).lambda ⊆ (B.prefixRow l).lambda := by
  intro j hj
  have hjk : j ∈ B.prefixSupport k := by
    exact (B.prefixRow_apply_eq_true_iff).1 ((BoolSeq.mem_lambda _ _).1 hj)
  have hjl : j ∈ B.prefixSupport l := B.prefixSupport_mono hkl hjk
  exact (BoolSeq.mem_lambda _ _).2 ((B.prefixRow_apply_eq_true_iff).2 hjl)

theorem prefixRow_card_lt_card (B : OrderedPointOrbitBlocks G) {k l : ℕ}
    (hlM : l ≤ B.blockCount) (hkl : k < l) :
    (B.prefixRow k).lambda.card < (B.prefixRow l).lambda.card := by
  classical
  let iLast : Fin B.blockCount := ⟨l - 1, by omega⟩
  obtain ⟨jLast, hjLast⟩ := B.block_nonempty iLast
  have hsubset : (B.prefixRow k).lambda ⊆ (B.prefixRow l).lambda :=
    B.prefixRow_lambda_subset (Nat.le_of_lt hkl)
  have hLastMem : jLast ∈ (B.prefixRow l).lambda := by
    apply (BoolSeq.mem_lambda _ _).2
    refine (B.prefixRow_apply_eq_true_iff).2 ?_
    refine ⟨iLast, ?_, hjLast⟩
    change l - 1 < l
    omega
  have hLastNotMem : jLast ∉ (B.prefixRow k).lambda := by
    intro hMem
    have hPrefix : jLast ∈ B.prefixSupport k := by
      exact (B.prefixRow_apply_eq_true_iff).1 ((BoolSeq.mem_lambda _ _).1 hMem)
    rcases hPrefix with ⟨i, hiLt, hiMem⟩
    have hiNe : i ≠ iLast := by
      intro hiEq
      subst hiEq
      change l - 1 < k at hiLt
      omega
    exact (Finset.disjoint_left.mp (B.block_disjoint hiNe)) hiMem hjLast
  have hssub : (B.prefixRow k).lambda ⊂ (B.prefixRow l).lambda := by
    exact (Finset.ssubset_iff_of_subset hsubset).2 ⟨jLast, hLastMem, hLastNotMem⟩
  exact Finset.card_lt_card hssub

theorem prefixRow_blockCount_eq_one (B : OrderedPointOrbitBlocks G) :
    B.prefixRow B.blockCount = BoolSeq.one := by
  funext j
  have hj : j ∈ B.prefixSupport B.blockCount := by
    obtain ⟨i, hij⟩ := B.block_cover j
    exact ⟨i, i.isLt, hij⟩
  simpa [BoolSeq.one] using (B.prefixRow_apply_eq_true_iff).2 hj

theorem prefixRow_rightAct_eq_of_mem_blockSetwiseStabilizer
    (B : OrderedPointOrbitBlocks G) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ B.blockSetwiseStabilizer) (k : ℕ) :
    (B.prefixRow k).rightAct σ = B.prefixRow k := by
  classical
  funext j
  change decide (σ j ∈ B.prefixSupport k) = decide (j ∈ B.prefixSupport k)
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, hiLt, hiMem⟩
    exact ⟨i, hiLt, (hσ i j).2 hiMem⟩
  · rintro ⟨i, hiLt, hiMem⟩
    exact ⟨i, hiLt, (hσ i j).1 hiMem⟩

theorem mem_strictPrefixRelation_iff_rightAct_of_mem_blockSetwiseStabilizer
    (B : OrderedPointOrbitBlocks G) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ B.blockSetwiseStabilizer) (z : BoolSeq n) :
    z ∈ B.strictPrefixRelation ↔ z.rightAct σ ∈ B.strictPrefixRelation := by
  constructor
  · rintro ⟨k, hk1, hkLt, rfl⟩
    exact ⟨k, hk1, hkLt, B.prefixRow_rightAct_eq_of_mem_blockSetwiseStabilizer hσ k⟩
  · intro hzσ
    rcases hzσ with ⟨k, hk1, hkLt, hkEq⟩
    refine ⟨k, hk1, hkLt, ?_⟩
    apply rightAct_injective σ
    exact hkEq.trans (B.prefixRow_rightAct_eq_of_mem_blockSetwiseStabilizer hσ k).symm

theorem prefixRow_rightAct_eq_self_of_mem_relationStabilizer
    (B : OrderedPointOrbitBlocks G) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer B.strictPrefixRelation)
    {k : ℕ} (hk1 : 1 ≤ k) (hkLt : k < B.blockCount) :
    (B.prefixRow k).rightAct σ = B.prefixRow k := by
  have hkMem : B.prefixRow k ∈ B.strictPrefixRelation := ⟨k, hk1, hkLt, rfl⟩
  rcases (hσ (B.prefixRow k)).1 hkMem with ⟨l, hl1, hlLt, hEq⟩
  have hCard :
      (B.prefixRow k).lambda.card = (B.prefixRow l).lambda.card := by
    calc
      (B.prefixRow k).lambda.card
          = ((B.prefixRow k).rightAct σ).lambda.card := by
              rw [BoolSeq.lambda_rightAct, Finset.card_map]
      _ = (B.prefixRow l).lambda.card := by rw [hEq]
  have hklEq : k = l := by
    have hNotKL : ¬ k < l := by
      intro hlt
      have hltCard := B.prefixRow_card_lt_card (Nat.le_of_lt hlLt) hlt
      rw [hCard] at hltCard
      exact Nat.lt_irrefl _ hltCard
    have hNotLK : ¬ l < k := by
      intro hlt
      have hltCard := B.prefixRow_card_lt_card (Nat.le_of_lt hkLt) hlt
      rw [hCard] at hltCard
      exact Nat.lt_irrefl _ hltCard
    exact Nat.le_antisymm (Nat.le_of_not_gt hNotLK) (Nat.le_of_not_gt hNotKL)
  simpa [hklEq] using hEq

theorem mem_prefixSupport_iff_of_prefixRow_fixed
    (B : OrderedPointOrbitBlocks G) {σ : Equiv.Perm (Fin n)} {k : ℕ}
    (hFix : (B.prefixRow k).rightAct σ = B.prefixRow k) (j : Fin n) :
    σ j ∈ B.prefixSupport k ↔ j ∈ B.prefixSupport k := by
  have h := congrFun hFix j
  change B.prefixRow k (σ j) = B.prefixRow k j at h
  constructor
  · intro hj
    have hTrue : B.prefixRow k (σ j) = true :=
      (B.prefixRow_apply_eq_true_iff).2 hj
    rw [h] at hTrue
    exact (B.prefixRow_apply_eq_true_iff).1 hTrue
  · intro hj
    have hTrue : B.prefixRow k j = true :=
      (B.prefixRow_apply_eq_true_iff).2 hj
    rw [← h] at hTrue
    exact (B.prefixRow_apply_eq_true_iff).1 hTrue

theorem mem_block_iff_prefix
    (B : OrderedPointOrbitBlocks G) (i : Fin B.blockCount) (j : Fin n) :
    j ∈ B.block i ↔
      j ∈ B.prefixSupport (i.val + 1) ∧ j ∉ B.prefixSupport i.val := by
  constructor
  · intro hij
    refine ⟨⟨i, by omega, hij⟩, ?_⟩
    rintro ⟨h, hhLt, hhMem⟩
    have hhNe : h ≠ i := by
      intro hhEq
      have hVal : h.val = i.val := congrArg Fin.val hhEq
      have : i.val < i.val := by
        rwa [hVal] at hhLt
      exact (Nat.lt_irrefl _ this).elim
    exact (Finset.disjoint_left.mp (B.block_disjoint hhNe)) hhMem hij
  · rintro ⟨hNext, hPrev⟩
    rcases hNext with ⟨h, hhLt, hhMem⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hhLt with hhLt' | hhEq
    · exact False.elim (hPrev ⟨h, hhLt', hhMem⟩)
    · have hiEq : h = i := Fin.ext hhEq
      simpa [hiEq] using hhMem

theorem mem_block_image_of_mem_relationStabilizer
    (B : OrderedPointOrbitBlocks G) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer B.strictPrefixRelation)
    {i : Fin B.blockCount} {j : Fin n}
    (hj : j ∈ B.block i) :
    σ j ∈ B.block i := by
  have hjPrefix :
      j ∈ B.prefixSupport (i.val + 1) ∧ j ∉ B.prefixSupport i.val :=
    (B.mem_block_iff_prefix i j).1 hj
  have hFixNext :
      (B.prefixRow (i.val + 1)).rightAct σ = B.prefixRow (i.val + 1) := by
    by_cases hLast : i.val + 1 < B.blockCount
    · exact B.prefixRow_rightAct_eq_self_of_mem_relationStabilizer hσ
        (Nat.succ_le_succ (Nat.zero_le _)) hLast
    · have hEq : i.val + 1 = B.blockCount := by omega
      rw [hEq, B.prefixRow_blockCount_eq_one]
      simp
  have hFixPrev :
      (B.prefixRow i.val).rightAct σ = B.prefixRow i.val := by
    by_cases hi0 : i.val = 0
    · rw [hi0, B.prefixRow_zero_eq_zero]
      simp
    · exact B.prefixRow_rightAct_eq_self_of_mem_relationStabilizer hσ
        (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi0))
        i.isLt
  have hNextσ : σ j ∈ B.prefixSupport (i.val + 1) :=
    (B.mem_prefixSupport_iff_of_prefixRow_fixed hFixNext j).2 hjPrefix.1
  have hPrevσ : σ j ∉ B.prefixSupport i.val := by
    intro hMem
    exact hjPrefix.2 ((B.mem_prefixSupport_iff_of_prefixRow_fixed hFixPrev j).1 hMem)
  exact (B.mem_block_iff_prefix i (σ j)).2 ⟨hNextσ, hPrevσ⟩

theorem mem_block_iff_image_of_mem_relationStabilizer
    (B : OrderedPointOrbitBlocks G) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer B.strictPrefixRelation)
    (i : Fin B.blockCount) (j : Fin n) :
    j ∈ B.block i ↔ σ j ∈ B.block i := by
  constructor
  · intro hj
    exact B.mem_block_image_of_mem_relationStabilizer hσ hj
  · intro hσj
    have hσinv : σ⁻¹ ∈ relationStabilizer B.strictPrefixRelation :=
      (relationStabilizer B.strictPrefixRelation).inv_mem hσ
    simpa using
      (B.mem_block_image_of_mem_relationStabilizer
        (σ := σ⁻¹) hσinv (i := i) (j := σ j) hσj)

theorem relationStabilizer_strictPrefixRelation_eq_blockSetwiseStabilizer
    (B : OrderedPointOrbitBlocks G) :
    relationStabilizer B.strictPrefixRelation = B.blockSetwiseStabilizer := by
  ext σ
  constructor
  · intro hσ i j
    exact B.mem_block_iff_image_of_mem_relationStabilizer hσ i j
  · intro hσ z
    exact B.mem_strictPrefixRelation_iff_rightAct_of_mem_blockSetwiseStabilizer hσ z

theorem blockSetwiseStabilizer_eq_outsideStab
    (B : OrderedPointOrbitBlocks G) :
    B.blockSetwiseStabilizer = outsideStab G := by
  ext σ
  constructor
  · intro hσ
    rw [mem_outsideStab_iff_preservesGroundOrbitBlocks]
    intro j
    obtain ⟨i, hj⟩ := B.block_cover j
    have hσj : σ j ∈ B.block i := (hσ i j).1 hj
    exact B.groundOrbitRel_of_mem_block i hj hσj
  · intro hσU
    have hσBlocks := (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ).1 hσU
    have hσinvBlocks :=
      (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ⁻¹).1
        ((outsideStab G).inv_mem hσU)
    intro i j
    constructor
    · intro hj
      exact B.mem_block_of_groundOrbitRel i hj (hσBlocks j)
    · intro hσj
      have hj : σ⁻¹ (σ j) ∈ B.block i :=
        B.mem_block_of_groundOrbitRel i hσj (hσinvBlocks (σ j))
      simpa using hj

theorem relationStabilizer_strictPrefixRelation_eq_outsideStab
    (B : OrderedPointOrbitBlocks G)
    (hBlock : B.blockSetwiseStabilizer = outsideStab G) :
    relationStabilizer B.strictPrefixRelation = outsideStab G := by
  rw [B.relationStabilizer_strictPrefixRelation_eq_blockSetwiseStabilizer, hBlock]

theorem toFPFRepresentable_of_blockSetwiseStabilizer_eq_outsideStab
    (B : OrderedPointOrbitBlocks G) [NeZero n]
    (hBlock : B.blockSetwiseStabilizer = outsideStab G) :
    FPFRepresentable (outsideStab G) := by
  exact FPFRepresentable_of_relationStabilizer_eq
    (G := outsideStab G) (R := B.strictPrefixRelation)
    (B.relationStabilizer_strictPrefixRelation_eq_outsideStab hBlock)

end OrderedPointOrbitBlocks

section Canonical

variable (G : Subgroup (Equiv.Perm (Fin n)))

/-- The canonical finite orbit block attached to a quotient index of
`Fin n / groundOrbitRel G`. -/
noncomputable def canonicalPointOrbitBlock
    (i : Fin (Fintype.card (GroundOrbitQuotient G))) : Finset (Fin n) :=
  Finset.univ.filter fun j => groundOrbitBlockIndex G j = i

@[simp] theorem mem_canonicalPointOrbitBlock_iff
    {i : Fin (Fintype.card (GroundOrbitQuotient G))} {j : Fin n} :
    j ∈ canonicalPointOrbitBlock G i ↔ groundOrbitBlockIndex G j = i := by
  simp [canonicalPointOrbitBlock]

theorem groundOrbitBlockIndex_apply_eq
    (g : G) (j : Fin n) :
    groundOrbitBlockIndex G ((g : Equiv.Perm (Fin n)) j) =
      groundOrbitBlockIndex G j := by
  exact (groundOrbitBlockIndex_eq_iff_groundOrbitRel G).2 <|
    groundOrbitRel_symm ⟨g, rfl⟩

theorem canonicalPointOrbitBlock_nonempty
    (i : Fin (Fintype.card (GroundOrbitQuotient G))) :
    (canonicalPointOrbitBlock G i).Nonempty := by
  classical
  let e := groundOrbitQuotientEquivFin G
  let q : GroundOrbitQuotient G := e.symm i
  refine ⟨q.out, ?_⟩
  rw [mem_canonicalPointOrbitBlock_iff]
  change e ⟦q.out⟧ = i
  rw [Quotient.out_eq, e.apply_symm_apply]

/-- Canonical ordered point-orbit blocks obtained by numbering the actual
quotient classes of `groundOrbitRel G`. -/
noncomputable def canonicalOrderedPointOrbitBlocks [NeZero n] :
    OrderedPointOrbitBlocks G := by
  classical
  refine
    { blockCount := Fintype.card (GroundOrbitQuotient G)
      blockCount_pos := ?_
      block := canonicalPointOrbitBlock G
      block_nonempty := ?_
      block_disjoint := ?_
      block_cover := ?_
      block_invariant := ?_
      block_transitive := ?_ }
  · let j0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    exact Fintype.card_pos_iff.mpr ⟨(⟦j0⟧ : GroundOrbitQuotient G)⟩
  · intro i
    exact canonicalPointOrbitBlock_nonempty G i
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hxi : groundOrbitBlockIndex G x = i :=
      (mem_canonicalPointOrbitBlock_iff (G := G)).1 hx
    have hxj : groundOrbitBlockIndex G x = j :=
      (mem_canonicalPointOrbitBlock_iff (G := G)).1 hx'
    exact hij (hxi.symm.trans hxj)
  · intro j
    refine ⟨groundOrbitBlockIndex G j, ?_⟩
    exact (mem_canonicalPointOrbitBlock_iff (G := G)).2 rfl
  · intro i g j
    constructor
    · intro hj
      have hj' : groundOrbitBlockIndex G j = i :=
        (mem_canonicalPointOrbitBlock_iff (G := G)).1 hj
      exact (mem_canonicalPointOrbitBlock_iff (G := G)).2 <|
        (groundOrbitBlockIndex_apply_eq (G := G) g j).trans hj'
    · intro hj
      have hj' :
          groundOrbitBlockIndex G ((g : Equiv.Perm (Fin n)) j) = i :=
        (mem_canonicalPointOrbitBlock_iff (G := G)).1 hj
      exact (mem_canonicalPointOrbitBlock_iff (G := G)).2 <|
        (groundOrbitBlockIndex_apply_eq (G := G) g j).symm.trans hj'
  · intro i j k hj hk
    exact
      (groundOrbitBlockIndex_eq_iff_groundOrbitRel G).1 <|
        ((mem_canonicalPointOrbitBlock_iff (G := G)).1 hj).trans
          ((mem_canonicalPointOrbitBlock_iff (G := G)).1 hk).symm

/-- The strict proper-prefix relation built from the canonical orbit blocks of
`G`. -/
noncomputable def canonicalStrictPrefixRelation [NeZero n] : Set (BoolSeq n) :=
  (canonicalOrderedPointOrbitBlocks G).strictPrefixRelation

theorem relationStabilizer_canonicalStrictPrefixRelation [NeZero n] :
    relationStabilizer (canonicalStrictPrefixRelation G) = outsideStab G := by
  simpa [canonicalStrictPrefixRelation] using
    (canonicalOrderedPointOrbitBlocks (G := G)).relationStabilizer_strictPrefixRelation_eq_outsideStab
      ((canonicalOrderedPointOrbitBlocks (G := G)).blockSetwiseStabilizer_eq_outsideStab)

theorem outsideStab_fpfRepresentable_of_canonicalStrictPrefixRelation [NeZero n] :
    FPFRepresentable (outsideStab G) := by
  exact FPFRepresentable_of_relationStabilizer_eq
    (relationStabilizer_canonicalStrictPrefixRelation (G := G))

end Canonical

end PermGroupBoolean.Q2fpf

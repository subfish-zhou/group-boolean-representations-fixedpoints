import PermGroupBoolean.Q2fpf.NormalOrbitPairCore
import PermGroupBoolean.Q2fpf.ProductDirectFPF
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

/-- Ordered representatives for the distinct ground `G`-orbit blocks.  The
family is complete on coordinates and has no duplicate ground orbit. -/
structure OrderedGroundOrbitReps (G : Subgroup (Equiv.Perm (Fin n))) where
  blockCount : ℕ
  repr : Fin blockCount → Fin n
  complete : ∀ j : Fin n, ∃ i : Fin blockCount, groundOrbitRel G (repr i) j
  unique : ∀ {i j : Fin blockCount}, groundOrbitRel G (repr i) (repr j) → i = j

namespace OrderedGroundOrbitReps

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- The `i`-th ordered ground orbit block. -/
def block (B : OrderedGroundOrbitReps G) (i : Fin B.blockCount) : Set (Fin n) :=
  groundOrbitBlock G (B.repr i)

/-- The union of the first `k` ordered ground orbit blocks. -/
def prefixSupport (B : OrderedGroundOrbitReps G) (k : ℕ) : Set (Fin n) :=
  {j | ∃ i : Fin B.blockCount, i.val < k ∧ j ∈ B.block i}

/-- The Boolean characteristic row of the first `k` ordered ground blocks. -/
noncomputable def prefixRow (B : OrderedGroundOrbitReps G) (k : ℕ) : BoolSeq n := by
  classical
  exact fun j => decide (j ∈ B.prefixSupport k)

/-- The positive prefix chain `P₁, …, P_m`; this is the intended zero fibre. -/
def prefixChainSet (B : OrderedGroundOrbitReps G) : Set (BoolSeq n) :=
  {z | ∃ k, 1 ≤ k ∧ k ≤ B.blockCount ∧ z = B.prefixRow k}

/-- The full prefix-zero namespace `0, P₁, …, P_m`. -/
def prefixZeroChainSet (B : OrderedGroundOrbitReps G) : Set (BoolSeq n) :=
  {z | ∃ k, k ≤ B.blockCount ∧ z = B.prefixRow k}

theorem repr_mem_block (B : OrderedGroundOrbitReps G) (i : Fin B.blockCount) :
    B.repr i ∈ B.block i :=
  groundOrbitRel_refl G (B.repr i)

@[simp] theorem prefixRow_apply_eq_true_iff
    (B : OrderedGroundOrbitReps G) {k : ℕ} {j : Fin n} :
    B.prefixRow k j = true ↔ j ∈ B.prefixSupport k := by
  classical
  simp [prefixRow]

@[simp] theorem prefixRow_apply_eq_false_iff
    (B : OrderedGroundOrbitReps G) {k : ℕ} {j : Fin n} :
    B.prefixRow k j = false ↔ j ∉ B.prefixSupport k := by
  classical
  simp [prefixRow]

@[simp] theorem prefixRow_zero_eq_zero (B : OrderedGroundOrbitReps G) :
    B.prefixRow 0 = BoolSeq.zero := by
  classical
  funext j
  simp [prefixRow, prefixSupport, BoolSeq.zero]

theorem prefixSupport_mono (B : OrderedGroundOrbitReps G) {k l : ℕ}
    (hkl : k ≤ l) :
    B.prefixSupport k ⊆ B.prefixSupport l := by
  rintro j ⟨i, hi, hij⟩
  exact ⟨i, lt_of_lt_of_le hi hkl, hij⟩

theorem prefixRow_lambda_subset (B : OrderedGroundOrbitReps G) {k l : ℕ}
    (hkl : k ≤ l) :
    (B.prefixRow k).lambda ⊆ (B.prefixRow l).lambda := by
  intro j hj
  have hjk : j ∈ B.prefixSupport k := by
    exact (B.prefixRow_apply_eq_true_iff).1 ((BoolSeq.mem_lambda _ _).1 hj)
  have hjl : j ∈ B.prefixSupport l := B.prefixSupport_mono hkl hjk
  exact (BoolSeq.mem_lambda _ _).2 ((B.prefixRow_apply_eq_true_iff).2 hjl)

theorem prefixRow_card_lt_card (B : OrderedGroundOrbitReps G) {k l : ℕ}
    (hlM : l ≤ B.blockCount) (hkl : k < l) :
    (B.prefixRow k).lambda.card < (B.prefixRow l).lambda.card := by
  classical
  let iLast : Fin B.blockCount := ⟨l - 1, by omega⟩
  have hsubset : (B.prefixRow k).lambda ⊆ (B.prefixRow l).lambda :=
    B.prefixRow_lambda_subset (Nat.le_of_lt hkl)
  have hLastMem : B.repr iLast ∈ (B.prefixRow l).lambda := by
    apply (BoolSeq.mem_lambda _ _).2
    refine (B.prefixRow_apply_eq_true_iff).2 ?_
    refine ⟨iLast, ?_, B.repr_mem_block iLast⟩
    change l - 1 < l
    omega
  have hLastNotMem : B.repr iLast ∉ (B.prefixRow k).lambda := by
    intro hMem
    have hPrefix : B.repr iLast ∈ B.prefixSupport k := by
      exact (B.prefixRow_apply_eq_true_iff).1 ((BoolSeq.mem_lambda _ _).1 hMem)
    rcases hPrefix with ⟨i, hiLt, hiMem⟩
    have hiEq : i = iLast := B.unique hiMem
    have hiVal : i.val = l - 1 := by
      simpa [iLast] using congrArg Fin.val hiEq
    omega
  have hssub : (B.prefixRow k).lambda ⊂ (B.prefixRow l).lambda := by
    exact (Finset.ssubset_iff_of_subset hsubset).2 ⟨B.repr iLast, hLastMem, hLastNotMem⟩
  exact Finset.card_lt_card hssub

theorem prefixRow_blockCount_eq_one (B : OrderedGroundOrbitReps G) :
    B.prefixRow B.blockCount = BoolSeq.one := by
  funext j
  have hj : j ∈ B.prefixSupport B.blockCount := by
    obtain ⟨i, hij⟩ := B.complete j
    exact ⟨i, i.isLt, hij⟩
  simpa [BoolSeq.one] using (B.prefixRow_apply_eq_true_iff).2 hj

theorem prefixChainSet_subset_prefixZeroChainSet
    (B : OrderedGroundOrbitReps G) :
    B.prefixChainSet ⊆ B.prefixZeroChainSet := by
  rintro z ⟨k, hk1, hkM, rfl⟩
  exact ⟨k, hkM, rfl⟩

theorem zero_mem_prefixZeroChainSet (B : OrderedGroundOrbitReps G) :
    (BoolSeq.zero : BoolSeq n) ∈ B.prefixZeroChainSet := by
  exact ⟨0, Nat.zero_le _, B.prefixRow_zero_eq_zero.symm⟩

theorem prefixRow_ne_zero [NeZero n] (B : OrderedGroundOrbitReps G)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ B.blockCount) :
    B.prefixRow k ≠ BoolSeq.zero := by
  classical
  intro hZero
  let i0 : Fin B.blockCount := ⟨0, by omega⟩
  have hi0 : B.repr i0 ∈ B.prefixSupport k := by
    refine ⟨i0, ?_, B.repr_mem_block i0⟩
    change 0 < k
    omega
  have hTrue : B.prefixRow k (B.repr i0) = true :=
    (B.prefixRow_apply_eq_true_iff).2 hi0
  have hFalse : B.prefixRow k (B.repr i0) = false := by
    simpa [BoolSeq.zero] using congrFun hZero (B.repr i0)
  rw [hFalse] at hTrue
  cases hTrue

theorem zero_not_mem_prefixChainSet [NeZero n]
    (B : OrderedGroundOrbitReps G) :
    (BoolSeq.zero : BoolSeq n) ∉ B.prefixChainSet := by
  rintro ⟨k, hk1, hkM, hk⟩
  exact B.prefixRow_ne_zero hk1 hkM hk.symm

theorem blockCount_pos [NeZero n] (B : OrderedGroundOrbitReps G) :
    0 < B.blockCount := by
  let j0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  obtain ⟨i, _⟩ := B.complete j0
  exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt

theorem one_mem_prefixChainSet [NeZero n]
    (B : OrderedGroundOrbitReps G) :
    (BoolSeq.one : BoolSeq n) ∈ B.prefixChainSet := by
  exact ⟨B.blockCount, by simpa using B.blockCount_pos, le_rfl,
    B.prefixRow_blockCount_eq_one.symm⟩

theorem prefixRow_rightAct_eq_of_mem_outsideStab
    (B : OrderedGroundOrbitReps G) {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G) (k : ℕ) :
    (B.prefixRow k).rightAct σ = B.prefixRow k := by
  classical
  funext j
  change decide (σ j ∈ B.prefixSupport k) = decide (j ∈ B.prefixSupport k)
  apply decide_eq_decide.mpr
  have hσBlocks := (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ).1 hσU
  constructor
  · rintro ⟨i, hiLt, hiMem⟩
    exact ⟨i, hiLt,
      groundOrbitRel_trans hiMem (groundOrbitRel_symm (hσBlocks j))⟩
  · rintro ⟨i, hiLt, hiMem⟩
    exact ⟨i, hiLt,
      groundOrbitRel_trans hiMem (hσBlocks j)⟩

theorem mem_prefixChainSet_iff_rightAct_of_mem_outsideStab
    (B : OrderedGroundOrbitReps G) {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G) (z : BoolSeq n) :
    z ∈ B.prefixChainSet ↔ z.rightAct σ ∈ B.prefixChainSet := by
  constructor
  · rintro ⟨k, hk1, hkM, rfl⟩
    exact ⟨k, hk1, hkM, B.prefixRow_rightAct_eq_of_mem_outsideStab hσU k⟩
  · intro hzσ
    rcases hzσ with ⟨k, hk1, hkM, hkEq⟩
    refine ⟨k, hk1, hkM, ?_⟩
    apply rightAct_injective σ
    exact hkEq.trans (B.prefixRow_rightAct_eq_of_mem_outsideStab hσU k).symm

theorem prefixRow_rightAct_eq_self_of_mem_relationStabilizer
    (B : OrderedGroundOrbitReps G) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer B.prefixChainSet)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ B.blockCount) :
    (B.prefixRow k).rightAct σ = B.prefixRow k := by
  classical
  have hkMem : B.prefixRow k ∈ B.prefixChainSet := ⟨k, hk1, hkM, rfl⟩
  rcases (hσ (B.prefixRow k)).1 hkMem with ⟨l, hl1, hlM, hEq⟩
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
      have hltCard := B.prefixRow_card_lt_card hlM hlt
      rw [hCard] at hltCard
      exact Nat.lt_irrefl _ hltCard
    have hNotLK : ¬ l < k := by
      intro hlt
      have hltCard := B.prefixRow_card_lt_card hkM hlt
      rw [hCard] at hltCard
      exact Nat.lt_irrefl _ hltCard
    exact Nat.le_antisymm (Nat.le_of_not_gt hNotLK) (Nat.le_of_not_gt hNotKL)
  simpa [hklEq] using hEq

theorem mem_prefixSupport_iff_of_prefixRow_fixed
    (B : OrderedGroundOrbitReps G) {σ : Equiv.Perm (Fin n)} {k : ℕ}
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

theorem mem_block_iff_prefix (B : OrderedGroundOrbitReps G)
    (i : Fin B.blockCount) (j : Fin n) :
    j ∈ B.block i ↔
      j ∈ B.prefixSupport (i.val + 1) ∧ j ∉ B.prefixSupport i.val := by
  constructor
  · intro hij
    refine ⟨⟨i, by omega, hij⟩, ?_⟩
    rintro ⟨h, hhLt, hhMem⟩
    have hOrbit : groundOrbitRel G (B.repr h) (B.repr i) :=
      groundOrbitRel_trans hhMem (groundOrbitRel_symm hij)
    have hiEq : h = i := B.unique hOrbit
    have hiVal : h.val = i.val := by
      simpa using congrArg Fin.val hiEq
    omega
  · rintro ⟨hNext, hPrev⟩
    rcases hNext with ⟨h, hhLt, hhMem⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hhLt with hhLt' | hhEq
    · exact False.elim (hPrev ⟨h, hhLt', hhMem⟩)
    · have hiEq : h = i := Fin.ext hhEq
      simpa [block, hiEq] using hhMem

/-- The ordered prefix chain stabilizer is exactly the full product ambient
`outsideStab G`. -/
theorem relationStabilizer_prefixChainSet_eq_outsideStab
    (B : OrderedGroundOrbitReps G) :
    relationStabilizer B.prefixChainSet = outsideStab G := by
  ext σ
  constructor
  · intro hσ
    rw [mem_outsideStab_iff_preservesGroundOrbitBlocks]
    intro j
    obtain ⟨i, hij⟩ := B.complete j
    have hjPrefix :
        j ∈ B.prefixSupport (i.val + 1) ∧ j ∉ B.prefixSupport i.val :=
      (B.mem_block_iff_prefix i j).1 hij
    have hFixNext :
        (B.prefixRow (i.val + 1)).rightAct σ = B.prefixRow (i.val + 1) :=
      B.prefixRow_rightAct_eq_self_of_mem_relationStabilizer hσ
        (Nat.succ_le_succ (Nat.zero_le _))
        (Nat.succ_le_of_lt i.isLt)
    have hFixPrev :
        (B.prefixRow i.val).rightAct σ = B.prefixRow i.val := by
      by_cases hi0 : i.val = 0
      · have hRow : B.prefixRow i.val = BoolSeq.zero := by
          simpa [hi0] using B.prefixRow_zero_eq_zero
        rw [hRow]
        simp
      · exact B.prefixRow_rightAct_eq_self_of_mem_relationStabilizer hσ
          (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi0))
          (Nat.le_of_lt i.isLt)
    have hNextσ : σ j ∈ B.prefixSupport (i.val + 1) :=
      (B.mem_prefixSupport_iff_of_prefixRow_fixed hFixNext j).2 hjPrefix.1
    have hPrevσ : σ j ∉ B.prefixSupport i.val := by
      intro hMem
      exact hjPrefix.2 ((B.mem_prefixSupport_iff_of_prefixRow_fixed hFixPrev j).1 hMem)
    have hσjBlock : σ j ∈ B.block i :=
      (B.mem_block_iff_prefix i (σ j)).2 ⟨hNextσ, hPrevσ⟩
    exact groundOrbitRel_trans (groundOrbitRel_symm hij) hσjBlock
  · intro hσ z
    exact B.mem_prefixChainSet_iff_rightAct_of_mem_outsideStab hσ z

end OrderedGroundOrbitReps

/-- Geometric input for the explicit normal orbit-pair compiler: ordered ground
blocks, an actual ordered Boolean pair, well-definedness on its source orbit,
and a sign-kernel witness forcing exact orbit-pair stabilizer recovery. -/
structure NormalOrbitPairTotalFPFData (G : Subgroup (Equiv.Perm (Fin n))) where
  ground : OrderedGroundOrbitReps G
  x : BoolSeq n
  y : BoolSeq n
  pairWellDefined :
    ∀ g h : G,
      x.rightAct (g : Equiv.Perm (Fin n))
        = x.rightAct (h : Equiv.Perm (Fin n)) →
      y.rightAct (g : Equiv.Perm (Fin n))
        = y.rightAct (h : Equiv.Perm (Fin n))
  χ : SignMap G
  χker : χ.ker = G.subgroupOf (outsideStab G)
  pairStab_le_ker : pairStab G x y ≤ χ.ker
  source_avoids_prefixZeroChain :
    ∀ g : G, x.rightAct (g : Equiv.Perm (Fin n)) ∉ ground.prefixZeroChainSet
  y_ne_x : y ≠ x
  y_ne_zero : y ≠ BoolSeq.zero
  y_ne_complement : y ≠ x.complement

namespace NormalOrbitPairTotalFPFData

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- The actual source orbit being patched. -/
def sourceOrbit (d : NormalOrbitPairTotalFPFData G) : Set (BoolSeq n) :=
  BoolSeq.RightOrbit G d.x

/-- The actual orbit target attached to a source-orbit row. -/
noncomputable def pairOrbitLabel (d : NormalOrbitPairTotalFPFData G) :
    BoolSeq n → BoolSeq n :=
  fun z =>
    open Classical in
    if h : ∃ g : G, z = d.x.rightAct (g : Equiv.Perm (Fin n)) then
      d.y.rightAct ((Classical.choose h : G) : Equiv.Perm (Fin n))
    else
      BoolSeq.zero

/-- Prefix-chain/complement background: `0 ↦ 1`, positive prefix rows `↦ 0`,
and all remaining rows `↦ complement`. -/
noncomputable def prefixComplementBackground (d : NormalOrbitPairTotalFPFData G) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun z =>
    if z = BoolSeq.zero then BoolSeq.one
    else if z ∈ d.ground.prefixChainSet then BoolSeq.zero
    else z.complement

/-- The final explicit total map: patch the actual source orbit into the
prefix/complement background. -/
noncomputable def totalMap (d : NormalOrbitPairTotalFPFData G) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun z =>
    if hz : z ∈ d.sourceOrbit then
      d.pairOrbitLabel z
    else
      d.prefixComplementBackground z

/-- Zero fibre of a total Boolean map. -/
def zeroFibre (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {z | f z = BoolSeq.zero}

/-- Discrepancy graph of a total Boolean map after removing zero, loop, and
complement-background edges. -/
def discrepancyGraph (f : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | f p.1 = p.2 ∧ p.2 ≠ BoolSeq.zero ∧ p.2 ≠ p.1 ∧ p.2 ≠ p.1.complement}

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun z : BoolSeq n => z.rightAct σ) := by
  intro z w h
  funext j
  have := congrFun h (σ.symm j)
  simpa using this

theorem subgroupOf_ambient_normal (d : NormalOrbitPairTotalFPFData G) :
    (G.subgroupOf (outsideStab G)).Normal := by
  rw [← d.χker]
  infer_instance

theorem orbitPairGraph_exact (d : NormalOrbitPairTotalFPFData G) :
    graphStabIn (outsideStab G) (orbitPairGraph G d.x d.y) = G :=
  graphStabIn_orbitPairGraph_eq_of_pairStab_le_ker
    (G := G) d.x d.y d.χ d.χker d.pairStab_le_ker

theorem sourceOrbit_rightAct_mem (d : NormalOrbitPairTotalFPFData G)
    {z : BoolSeq n} (hz : z ∈ d.sourceOrbit) {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    z.rightAct g ∈ d.sourceOrbit := by
  rcases hz with ⟨γ, rfl⟩
  exact ⟨⟨(γ : Equiv.Perm (Fin n)) * g, G.mul_mem γ.property hg⟩, by
    rw [← BoolSeq.rightAct_mul]⟩

theorem sourceOrbit_rightAct_iff (d : NormalOrbitPairTotalFPFData G)
    (z : BoolSeq n) {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    z.rightAct g ∈ d.sourceOrbit ↔ z ∈ d.sourceOrbit := by
  constructor
  · intro hz
    have hginv : g⁻¹ ∈ G := G.inv_mem hg
    have hBack : (z.rightAct g).rightAct g⁻¹ ∈ d.sourceOrbit :=
      d.sourceOrbit_rightAct_mem hz hginv
    simpa [sourceOrbit, ← BoolSeq.rightAct_mul] using hBack
  · intro hz
    exact d.sourceOrbit_rightAct_mem hz hg

theorem sourceOrbit_not_prefixZeroChain (d : NormalOrbitPairTotalFPFData G)
    {z : BoolSeq n} (hz : z ∈ d.sourceOrbit) :
    z ∉ d.ground.prefixZeroChainSet := by
  rcases hz with ⟨g, rfl⟩
  exact d.source_avoids_prefixZeroChain g

theorem sourceOrbit_not_prefixChain (d : NormalOrbitPairTotalFPFData G)
    {z : BoolSeq n} (hz : z ∈ d.sourceOrbit) :
    z ∉ d.ground.prefixChainSet := by
  intro hzChain
  exact d.sourceOrbit_not_prefixZeroChain hz
    (d.ground.prefixChainSet_subset_prefixZeroChainSet hzChain)

theorem sourceOrbit_ne_zero (d : NormalOrbitPairTotalFPFData G)
    {z : BoolSeq n} (hz : z ∈ d.sourceOrbit) :
    z ≠ BoolSeq.zero := by
  intro hz0
  exact d.sourceOrbit_not_prefixZeroChain hz (hz0 ▸ d.ground.zero_mem_prefixZeroChainSet)

theorem pairOrbitLabel_apply_of_witness (d : NormalOrbitPairTotalFPFData G) (g : G) :
    d.pairOrbitLabel (d.x.rightAct (g : Equiv.Perm (Fin n)))
      = d.y.rightAct (g : Equiv.Perm (Fin n)) := by
  unfold pairOrbitLabel
  have hEx : ∃ g' : G,
      d.x.rightAct (g : Equiv.Perm (Fin n))
        = d.x.rightAct (g' : Equiv.Perm (Fin n)) := ⟨g, rfl⟩
  open Classical in rw [dif_pos hEx]
  let gChosen : G := Classical.choose hEx
  have hSpec :
      d.x.rightAct (g : Equiv.Perm (Fin n))
        = d.x.rightAct (gChosen : Equiv.Perm (Fin n)) :=
    Classical.choose_spec hEx
  exact d.pairWellDefined gChosen g hSpec.symm

theorem pairOrbitLabel_G_equivariant (d : NormalOrbitPairTotalFPFData G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    {z : BoolSeq n} (hz : z ∈ d.sourceOrbit) :
    d.pairOrbitLabel (z.rightAct g) = (d.pairOrbitLabel z).rightAct g := by
  rcases hz with ⟨γ, rfl⟩
  let γg : G := ⟨(γ : Equiv.Perm (Fin n)) * g, G.mul_mem γ.property hg⟩
  have hSource :
      d.x.rightAct (γg : Equiv.Perm (Fin n))
        = (d.x.rightAct (γ : Equiv.Perm (Fin n))).rightAct g := by
    rw [BoolSeq.rightAct_mul]
  rw [← hSource]
  rw [d.pairOrbitLabel_apply_of_witness γg, d.pairOrbitLabel_apply_of_witness γ]
  rw [BoolSeq.rightAct_mul]

theorem targetOrbit_ne_zero (d : NormalOrbitPairTotalFPFData G) (g : G) :
    d.y.rightAct (g : Equiv.Perm (Fin n)) ≠ BoolSeq.zero := by
  intro hZero
  exact d.y_ne_zero ((rightAct_eq_zero_iff d.y (g : Equiv.Perm (Fin n))).1 hZero)

theorem targetOrbit_ne_sourceOrbit (d : NormalOrbitPairTotalFPFData G) (g : G) :
    d.y.rightAct (g : Equiv.Perm (Fin n)) ≠ d.x.rightAct (g : Equiv.Perm (Fin n)) := by
  intro hEq
  exact d.y_ne_x (rightAct_injective (g : Equiv.Perm (Fin n)) hEq)

theorem targetOrbit_ne_complementSource (d : NormalOrbitPairTotalFPFData G) (g : G) :
    d.y.rightAct (g : Equiv.Perm (Fin n))
      ≠ (d.x.rightAct (g : Equiv.Perm (Fin n))).complement := by
  intro hEq
  apply d.y_ne_complement
  apply rightAct_injective (g : Equiv.Perm (Fin n))
  simpa [complement_rightAct] using hEq

@[simp] theorem prefixComplementBackground_zero (d : NormalOrbitPairTotalFPFData G) :
    d.prefixComplementBackground BoolSeq.zero = BoolSeq.one := by
  classical
  unfold prefixComplementBackground
  simp

theorem prefixComplementBackground_of_mem_prefixChain
    (d : NormalOrbitPairTotalFPFData G) {z : BoolSeq n}
    (hz0 : z ≠ BoolSeq.zero) (hzChain : z ∈ d.ground.prefixChainSet) :
    d.prefixComplementBackground z = BoolSeq.zero := by
  classical
  unfold prefixComplementBackground
  simp [hz0, hzChain]

theorem prefixComplementBackground_of_not_zero_not_prefixChain
    (d : NormalOrbitPairTotalFPFData G) {z : BoolSeq n}
    (hz0 : z ≠ BoolSeq.zero) (hzChain : z ∉ d.ground.prefixChainSet) :
    d.prefixComplementBackground z = z.complement := by
  classical
  unfold prefixComplementBackground
  simp [hz0, hzChain]

theorem totalMap_of_mem_sourceOrbit (d : NormalOrbitPairTotalFPFData G)
    {z : BoolSeq n} (hz : z ∈ d.sourceOrbit) :
    d.totalMap z = d.pairOrbitLabel z := by
  classical
  unfold totalMap
  simp [hz]

theorem totalMap_of_not_mem_sourceOrbit (d : NormalOrbitPairTotalFPFData G)
    {z : BoolSeq n} (hz : z ∉ d.sourceOrbit) :
    d.totalMap z = d.prefixComplementBackground z := by
  classical
  unfold totalMap
  simp [hz]

@[simp] theorem totalMap_zero (d : NormalOrbitPairTotalFPFData G) :
    d.totalMap BoolSeq.zero = BoolSeq.one := by
  classical
  have hz : (BoolSeq.zero : BoolSeq n) ∉ d.sourceOrbit := by
    intro hz
    exact d.sourceOrbit_ne_zero hz rfl
  rw [d.totalMap_of_not_mem_sourceOrbit hz, d.prefixComplementBackground_zero]

@[simp] theorem totalMap_one [NeZero n] (d : NormalOrbitPairTotalFPFData G) :
    d.totalMap BoolSeq.one = BoolSeq.zero := by
  classical
  have hz : (BoolSeq.one : BoolSeq n) ∉ d.sourceOrbit := by
    intro hz
    exact d.sourceOrbit_not_prefixChain hz d.ground.one_mem_prefixChainSet
  rw [d.totalMap_of_not_mem_sourceOrbit hz]
  exact d.prefixComplementBackground_of_mem_prefixChain
    (ProductDirectFPF.one_ne_zero (m := n))
    d.ground.one_mem_prefixChainSet

theorem endpointSwap_totalMap [NeZero n] (d : NormalOrbitPairTotalFPFData G) :
    BooleanQ2.ProductDirectFPF.EndpointSwap d.totalMap := by
  exact ⟨d.totalMap_zero, d.totalMap_one⟩

theorem prefixComplementBackground_G_equivariant (d : NormalOrbitPairTotalFPFData G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) (z : BoolSeq n) :
    d.prefixComplementBackground (z.rightAct g)
      = (d.prefixComplementBackground z).rightAct g := by
  classical
  by_cases hz0 : z = BoolSeq.zero
  · subst hz0
    rw [zero_rightAct, d.prefixComplementBackground_zero]
    exact (one_rightAct g).symm
  · by_cases hzChain : z ∈ d.ground.prefixChainSet
    · have hzFix : z.rightAct g = z := by
        rcases hzChain with ⟨k, hk1, hkM, rfl⟩
        exact d.ground.prefixRow_rightAct_eq_of_mem_outsideStab (le_outsideStab G hg) k
      have hz0' : z.rightAct g ≠ BoolSeq.zero := by
        rwa [hzFix]
      have hzChain' : z.rightAct g ∈ d.ground.prefixChainSet := by
        rwa [hzFix]
      rw [d.prefixComplementBackground_of_mem_prefixChain hz0' hzChain',
        d.prefixComplementBackground_of_mem_prefixChain hz0 hzChain]
      simp
    · have hz0' : z.rightAct g ≠ BoolSeq.zero := by
        intro hZero
        exact hz0 ((rightAct_eq_zero_iff z g).1 hZero)
      have hzChain' : z.rightAct g ∉ d.ground.prefixChainSet := by
        intro hzChain'
        have hBack :
            (z.rightAct g).rightAct g⁻¹ ∈ d.ground.prefixChainSet :=
          (d.ground.mem_prefixChainSet_iff_rightAct_of_mem_outsideStab
            (le_outsideStab G (G.inv_mem hg)) (z.rightAct g)).1 hzChain'
        exact hzChain (by simpa [← BoolSeq.rightAct_mul] using hBack)
      rw [d.prefixComplementBackground_of_not_zero_not_prefixChain hz0' hzChain',
        d.prefixComplementBackground_of_not_zero_not_prefixChain hz0 hzChain]
      exact complement_rightAct z g

theorem prefixComplementBackground_fpf [NeZero n]
    (d : NormalOrbitPairTotalFPFData G) :
    FixedPointFree d.prefixComplementBackground := by
  classical
  intro z
  by_cases hz0 : z = BoolSeq.zero
  · subst hz0
    rw [d.prefixComplementBackground_zero]
    simpa using (one_ne_zero (n := n))
  · by_cases hzChain : z ∈ d.ground.prefixChainSet
    · rw [d.prefixComplementBackground_of_mem_prefixChain hz0 hzChain]
      simpa [eq_comm] using hz0
    · rw [d.prefixComplementBackground_of_not_zero_not_prefixChain hz0 hzChain]
      exact complement_ne_self (n := n) z

theorem prefixComplementBackground_eq_zero_iff [NeZero n]
    (d : NormalOrbitPairTotalFPFData G) (z : BoolSeq n) :
    d.prefixComplementBackground z = BoolSeq.zero ↔ z ∈ d.ground.prefixChainSet := by
  classical
  constructor
  · intro hZero
    by_cases hz0 : z = BoolSeq.zero
    · subst hz0
      have : (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by simpa using hZero
      exact False.elim ((one_ne_zero (n := n)) this)
    · by_cases hzChain : z ∈ d.ground.prefixChainSet
      · exact hzChain
      · have hComp : z.complement = BoolSeq.zero := by
          rw [d.prefixComplementBackground_of_not_zero_not_prefixChain hz0 hzChain] at hZero
          exact hZero
        have hOne : z = BoolSeq.one := (complement_eq_zero_iff z).1 hComp
        exact False.elim (hzChain (hOne ▸ d.ground.one_mem_prefixChainSet))
  · intro hzChain
    have hz0 : z ≠ BoolSeq.zero := by
      intro hz0
      exact d.ground.zero_not_mem_prefixChainSet (hz0 ▸ hzChain)
    rw [d.prefixComplementBackground_of_mem_prefixChain hz0 hzChain]

theorem totalMap_G_equivariant (d : NormalOrbitPairTotalFPFData G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) (z : BoolSeq n) :
    d.totalMap (z.rightAct g) = (d.totalMap z).rightAct g := by
  classical
  by_cases hz : z ∈ d.sourceOrbit
  · have hz' : z.rightAct g ∈ d.sourceOrbit := d.sourceOrbit_rightAct_mem hz hg
    rw [d.totalMap_of_mem_sourceOrbit hz', d.totalMap_of_mem_sourceOrbit hz]
    exact d.pairOrbitLabel_G_equivariant hg hz
  · have hz' : z.rightAct g ∉ d.sourceOrbit := by
      intro hz'
      exact hz ((d.sourceOrbit_rightAct_iff z hg).1 hz')
    rw [d.totalMap_of_not_mem_sourceOrbit hz', d.totalMap_of_not_mem_sourceOrbit hz]
    exact d.prefixComplementBackground_G_equivariant hg z

theorem subgroup_le_Sym_totalMap (d : NormalOrbitPairTotalFPFData G) :
    G ≤ Sym d.totalMap := by
  intro g hg
  exact d.totalMap_G_equivariant hg

theorem totalMap_fpf [NeZero n] (d : NormalOrbitPairTotalFPFData G) :
    FixedPointFree d.totalMap := by
  classical
  intro z
  by_cases hz : z ∈ d.sourceOrbit
  · rcases hz with ⟨g, rfl⟩
    have hSource : d.x.rightAct (g : Equiv.Perm (Fin n)) ∈ d.sourceOrbit := ⟨g, rfl⟩
    rw [d.totalMap_of_mem_sourceOrbit hSource, d.pairOrbitLabel_apply_of_witness g]
    exact d.targetOrbit_ne_sourceOrbit g
  · rw [d.totalMap_of_not_mem_sourceOrbit hz]
    exact d.prefixComplementBackground_fpf z

theorem zeroFibre_totalMap_eq_prefixChainSet [NeZero n]
    (d : NormalOrbitPairTotalFPFData G) :
    zeroFibre d.totalMap = d.ground.prefixChainSet := by
  classical
  ext z
  constructor
  · intro hzZero
    by_cases hz : z ∈ d.sourceOrbit
    · rcases hz with ⟨g, rfl⟩
      change d.totalMap (d.x.rightAct (g : Equiv.Perm (Fin n))) = BoolSeq.zero at hzZero
      have hSource : d.x.rightAct (g : Equiv.Perm (Fin n)) ∈ d.sourceOrbit := ⟨g, rfl⟩
      rw [d.totalMap_of_mem_sourceOrbit hSource, d.pairOrbitLabel_apply_of_witness g] at hzZero
      exact False.elim (d.targetOrbit_ne_zero g hzZero)
    · have hBg : d.prefixComplementBackground z = BoolSeq.zero := by
        change d.totalMap z = BoolSeq.zero at hzZero
        rw [d.totalMap_of_not_mem_sourceOrbit hz] at hzZero
        exact hzZero
      exact (d.prefixComplementBackground_eq_zero_iff z).1 hBg
  · intro hzChain
    have hz : z ∉ d.sourceOrbit := by
      intro hz
      exact d.sourceOrbit_not_prefixChain hz hzChain
    have hBg : d.prefixComplementBackground z = BoolSeq.zero :=
      (d.prefixComplementBackground_eq_zero_iff z).2 hzChain
    change d.totalMap z = BoolSeq.zero
    rw [d.totalMap_of_not_mem_sourceOrbit hz]
    exact hBg

theorem relationStabilizer_zeroFibre_eq_outsideStab [NeZero n]
    (d : NormalOrbitPairTotalFPFData G) :
    relationStabilizer (zeroFibre d.totalMap) = outsideStab G := by
  rw [d.zeroFibre_totalMap_eq_prefixChainSet]
  exact d.ground.relationStabilizer_prefixChainSet_eq_outsideStab

theorem discrepancyGraph_totalMap_eq_orbitPairGraph
    (d : NormalOrbitPairTotalFPFData G) :
    discrepancyGraph d.totalMap = orbitPairGraph G d.x d.y := by
  classical
  ext p
  constructor
  · rintro ⟨hEval, hNonzero, hNonloop, hNoncomp⟩
    by_cases hSource : p.1 ∈ d.sourceOrbit
    · rcases hSource with ⟨g, hg⟩
      have hgMem : d.x.rightAct (g : Equiv.Perm (Fin n)) ∈ d.sourceOrbit := ⟨g, rfl⟩
      have hTarget :
          d.totalMap p.1 = d.y.rightAct (g : Equiv.Perm (Fin n)) := by
        rw [hg, d.totalMap_of_mem_sourceOrbit hgMem, d.pairOrbitLabel_apply_of_witness g]
      have hp2 : p.2 = d.y.rightAct (g : Equiv.Perm (Fin n)) :=
        hEval.symm.trans hTarget
      exact ⟨g, Prod.ext hg hp2⟩
    · have hBg : d.prefixComplementBackground p.1 = p.2 := by
        rw [d.totalMap_of_not_mem_sourceOrbit hSource] at hEval
        exact hEval
      by_cases hp0 : p.1 = BoolSeq.zero
      ·
        have hp2 : p.2 = BoolSeq.one := by
          rw [hp0, d.prefixComplementBackground_zero] at hBg
          exact hBg.symm
        exact False.elim <| hNoncomp <| by
          calc
            p.2 = BoolSeq.one := hp2
            _ = p.1.complement := by
                  simp [hp0, BoolSeq.complement_zero]
      · by_cases hpChain : p.1 ∈ d.ground.prefixChainSet
        · have hp2 : p.2 = BoolSeq.zero := by
            rw [d.prefixComplementBackground_of_mem_prefixChain hp0 hpChain] at hBg
            exact hBg.symm
          exact False.elim (hNonzero hp2)
        · have hp2 : p.2 = p.1.complement := by
            rw [d.prefixComplementBackground_of_not_zero_not_prefixChain hp0 hpChain] at hBg
            exact hBg.symm
          exact False.elim (hNoncomp hp2)
  · rintro ⟨g, rfl⟩
    have hSource : d.x.rightAct (g : Equiv.Perm (Fin n)) ∈ d.sourceOrbit := ⟨g, rfl⟩
    refine ⟨?_, d.targetOrbit_ne_zero g, d.targetOrbit_ne_sourceOrbit g,
      d.targetOrbit_ne_complementSource g⟩
    rw [d.totalMap_of_mem_sourceOrbit hSource, d.pairOrbitLabel_apply_of_witness g]

theorem graphStabIn_discrepancyGraph_eq_G
    (d : NormalOrbitPairTotalFPFData G) :
    graphStabIn (outsideStab G) (discrepancyGraph d.totalMap) = G := by
  rw [d.discrepancyGraph_totalMap_eq_orbitPairGraph]
  exact d.orbitPairGraph_exact

theorem mem_zeroFibre_iff_rightAct_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) (z : BoolSeq n) :
    z ∈ zeroFibre f ↔ z.rightAct σ ∈ zeroFibre f := by
  constructor
  · intro hz
    rw [zeroFibre] at hz ⊢
    have h := hσ z
    rw [hz] at h
    simpa using h
  · intro hz
    have hσinv : σ⁻¹ ∈ Sym f := (Sym f).inv_mem hσ
    have hBack := hσinv (z.rightAct σ)
    rw [zeroFibre] at hz ⊢
    rw [show (z.rightAct σ).rightAct σ⁻¹ = z by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]] at hBack
    rw [hz] at hBack
    simpa using hBack

theorem Sym_le_relationStabilizer_zeroFibre
    (f : BoolSeq n → BoolSeq n) :
    Sym f ≤ relationStabilizer (zeroFibre f) := by
  intro σ hσ z
  exact mem_zeroFibre_iff_rightAct_of_mem_Sym hσ z

theorem preservesPairwise_discrepancyGraph_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) :
    preservesPairwise (discrepancyGraph f) σ := by
  intro p hp
  rcases hp with ⟨hEval, hNonzero, hNonloop, hNoncomp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hEval] using hσ p.1
  · intro hZero
    exact hNonzero ((rightAct_eq_zero_iff p.2 σ).1 hZero)
  · intro hLoop
    exact hNonloop (rightAct_injective σ hLoop)
  · intro hComp
    apply hNoncomp
    apply rightAct_injective σ
    simpa [complement_rightAct] using hComp

theorem Sym_totalMap_eq [NeZero n] (d : NormalOrbitPairTotalFPFData G) :
    Sym d.totalMap = G := by
  apply le_antisymm
  · intro σ hσ
    have hZero :
        σ ∈ relationStabilizer (zeroFibre d.totalMap) :=
      (Sym_le_relationStabilizer_zeroFibre d.totalMap) hσ
    have hσU : σ ∈ outsideStab G := by
      rw [d.relationStabilizer_zeroFibre_eq_outsideStab] at hZero
      exact hZero
    have hDisc : preservesPairwise (discrepancyGraph d.totalMap) σ :=
      preservesPairwise_discrepancyGraph_of_mem_Sym hσ
    have hDiscInv : preservesPairwise (discrepancyGraph d.totalMap) σ⁻¹ :=
      preservesPairwise_discrepancyGraph_of_mem_Sym ((Sym d.totalMap).inv_mem hσ)
    have hStab :
        σ ∈ graphStabIn (outsideStab G) (discrepancyGraph d.totalMap) :=
      ⟨hσU, hDisc, hDiscInv⟩
    rw [d.graphStabIn_discrepancyGraph_eq_G] at hStab
    exact hStab
  · exact d.subgroup_le_Sym_totalMap

noncomputable def toIteratedProductDirectFPFDatum [NeZero n]
    (d : NormalOrbitPairTotalFPFData G) :
    BooleanQ2.ProductDirectFPF.IteratedProductDirectFPFDatum where
  arity := n
  map := d.totalMap
  endpointSwap := d.endpointSwap_totalMap
  fixedPointFree := d.totalMap_fpf
  symGroup := G
  sym_eq := d.Sym_totalMap_eq

theorem toIteratedProductDirectFPFDatum_exact [NeZero n]
    (d : NormalOrbitPairTotalFPFData G) :
    Sym (d.toIteratedProductDirectFPFDatum.map) = G :=
  d.toIteratedProductDirectFPFDatum.sym_eq

/-- Final endpoint: the explicit normal orbit-pair total patch produces an
actual fixed-point-free representative of `G`. -/
theorem toFPFRepresentable [NeZero n]
    (d : NormalOrbitPairTotalFPFData G) :
    FPFRepresentable G := by
  exact ⟨d.totalMap, d.Sym_totalMap_eq, d.totalMap_fpf⟩

end NormalOrbitPairTotalFPFData

end PermGroupBoolean.Q2fpf

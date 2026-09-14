import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.GroundOrbitPreservation
import PermGroupBoolean.Q2fpf.RankOneZeroHeaderPuncture
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Explicit data for a ground-orbit asymmetric chain seal over `Fin n`.

`blockIndex` names the block of each coordinate, `block` is the corresponding
set-level partition view, and `rankOne_displacement_ne_singleton` enforces the
rank-1 displacement is genuinely moving on singleton inputs. The ordered
initial-segment rows used by the rank-1 branch are already derivably
`fullyFixed` from `block_stable`.

The only endpoint assumption is `blockPreserving_mem_outsideStab`: any
permutation that preserves block indices belongs to `outsideStab G`. -/
structure GroundOrbitChainSealData (G : Subgroup (Equiv.Perm (Fin n))) where
  m : ℕ
  block : Fin m → Set (Fin n)
  blockIndex : Fin n → Fin m
  mem_block_iff : ∀ b i, i ∈ block b ↔ blockIndex i = b
  block_nonempty : ∀ b, Set.Nonempty (block b)
  block_stable : ∀ σ ∈ G, ∀ i, blockIndex (σ i) = blockIndex i
  blockPreserving_mem_outsideStab :
    ∀ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, blockIndex (σ i) = blockIndex i) →
      σ ∈ outsideStab G
  rankOne_displacement_ne_singleton :
    ∀ i : Fin n,
      (fun j : Fin n => decide (blockIndex j ≤ blockIndex i)) ≠ singletonSeq i

namespace GroundOrbitChainSealData

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- The rank-1 displacement row attached to the block index of `i`. -/
def rankOneDisplacement (d : GroundOrbitChainSealData (n := n) G) (i : Fin n) :
    BoolSeq n :=
  fun j => decide (d.blockIndex j ≤ d.blockIndex i)

theorem rankOneDisplacement_eq_of_blockIndex_eq
    (d : GroundOrbitChainSealData (n := n) G)
    {i j : Fin n} (hij : d.blockIndex i = d.blockIndex j) :
    d.rankOneDisplacement i = d.rankOneDisplacement j := by
  funext k
  simp [rankOneDisplacement, hij]

theorem rankOneDisplacement_eq_iff_blockIndex_eq
    (d : GroundOrbitChainSealData (n := n) G)
    {i j : Fin n} :
    d.rankOneDisplacement i = d.rankOneDisplacement j ↔
      d.blockIndex i = d.blockIndex j := by
  constructor
  · intro hEq
    have hiNonempty : Set.Nonempty (d.block (d.blockIndex i)) :=
      d.block_nonempty (d.blockIndex i)
    rcases hiNonempty with ⟨k, hk⟩
    have hkIdx : d.blockIndex k = d.blockIndex i :=
      (d.mem_block_iff (d.blockIndex i) k).1 hk
    have hkEval := congrFun hEq k
    have hiLe : d.blockIndex i ≤ d.blockIndex j := by
      have hkEval' :
          decide (d.blockIndex k ≤ d.blockIndex i) =
            decide (d.blockIndex k ≤ d.blockIndex j) := by
        simpa [rankOneDisplacement] using hkEval
      have hTrue :
          decide (d.blockIndex i ≤ d.blockIndex j) = true := by
        simpa [hkIdx] using hkEval'
      exact of_decide_eq_true hTrue
    have hjBlockNonempty : Set.Nonempty (d.block (d.blockIndex j)) :=
      d.block_nonempty (d.blockIndex j)
    rcases hjBlockNonempty with ⟨ℓ, hℓ⟩
    have hℓIdx : d.blockIndex ℓ = d.blockIndex j :=
      (d.mem_block_iff (d.blockIndex j) ℓ).1 hℓ
    have hℓEval := congrFun hEq ℓ
    have hjLe : d.blockIndex j ≤ d.blockIndex i := by
      have hℓEval' :
          decide (d.blockIndex ℓ ≤ d.blockIndex i) =
            decide (d.blockIndex ℓ ≤ d.blockIndex j) := by
        simpa [rankOneDisplacement] using hℓEval
      have hTrue :
          decide (d.blockIndex j ≤ d.blockIndex i) = true := by
        have hTrueL :
            decide (d.blockIndex ℓ ≤ d.blockIndex i) = true := by
          simpa [hℓIdx] using hℓEval'
        simpa [hℓIdx] using hTrueL
      exact of_decide_eq_true hTrue
    exact le_antisymm hiLe hjLe
  · exact d.rankOneDisplacement_eq_of_blockIndex_eq

theorem rankOneDisplacement_rightAct_of_mem
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (i : Fin n) :
    (d.rankOneDisplacement i).rightAct σ = d.rankOneDisplacement i := by
  funext j
  have hBlock : d.blockIndex (σ j) = d.blockIndex j := d.block_stable σ hσ j
  simp [rankOneDisplacement, BoolSeq.rightAct_apply, hBlock]

theorem rankOneDisplacement_mem_fullyFixed
    (d : GroundOrbitChainSealData (n := n) G) (i : Fin n) :
    d.rankOneDisplacement i ∈ fullyFixed G := by
  intro σ hσ
  exact d.rankOneDisplacement_rightAct_of_mem hσ i

theorem rankOneDisplacement_rightAct_of_mem_outsideStab
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) (i : Fin n) :
    (d.rankOneDisplacement i).rightAct σ = d.rankOneDisplacement i :=
  hσ _ (d.rankOneDisplacement_mem_fullyFixed i)

theorem singletonSeq_injective :
    Function.Injective (@singletonSeq n) := by
  intro i j hij
  simpa [singletonSeq_lambda] using congrArg BoolSeq.lambda hij

/-- Rank-1 chain covariance equation encoded from the initial-segment
displacement rows. -/
def ChainCovariance (d : GroundOrbitChainSealData (n := n) G)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n,
    decide (d.blockIndex j ≤ d.blockIndex (σ⁻¹ i)) =
      decide (d.blockIndex (σ j) ≤ d.blockIndex i)

noncomputable def rep
    (d : GroundOrbitChainSealData (n := n) G) (b : Fin d.m) : Fin n :=
  Classical.choose (d.block_nonempty b)

theorem rep_mem
    (d : GroundOrbitChainSealData (n := n) G) (b : Fin d.m) :
    d.rep b ∈ d.block b :=
  Classical.choose_spec (d.block_nonempty b)

theorem blockIndex_rep
    (d : GroundOrbitChainSealData (n := n) G) (b : Fin d.m) :
    d.blockIndex (d.rep b) = b :=
  (d.mem_block_iff b (d.rep b)).1 (d.rep_mem b)

theorem blockIndex_le_iff_image_le_of_chainCovariance
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ)
    (i j : Fin n) :
    d.blockIndex i ≤ d.blockIndex j ↔
      d.blockIndex (σ i) ≤ d.blockIndex (σ j) := by
  have hDec :
      decide (d.blockIndex i ≤ d.blockIndex j) =
        decide (d.blockIndex (σ i) ≤ d.blockIndex (σ j)) := by
    simpa [ChainCovariance] using hCov (σ j) i
  constructor
  · intro hij
    have hTrueL : decide (d.blockIndex i ≤ d.blockIndex j) = true :=
      decide_eq_true hij
    have hTrueR :
        decide (d.blockIndex (σ i) ≤ d.blockIndex (σ j)) = true := by
      simpa [hDec] using hTrueL
    exact of_decide_eq_true hTrueR
  · intro hij
    have hTrueR :
        decide (d.blockIndex (σ i) ≤ d.blockIndex (σ j)) = true :=
      decide_eq_true hij
    have hTrueL : decide (d.blockIndex i ≤ d.blockIndex j) = true := by
      simpa [hDec] using hTrueR
    exact of_decide_eq_true hTrueL

theorem blockIndex_image_eq_of_blockIndex_eq_of_chainCovariance
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ)
    {i j : Fin n} (hij : d.blockIndex i = d.blockIndex j) :
    d.blockIndex (σ i) = d.blockIndex (σ j) := by
  apply le_antisymm
  · exact (d.blockIndex_le_iff_image_le_of_chainCovariance hCov i j).1
      (by simpa [hij])
  · exact (d.blockIndex_le_iff_image_le_of_chainCovariance hCov j i).1
      (by simpa [hij])

noncomputable def blockPerm
    (d : GroundOrbitChainSealData (n := n) G)
    (σ : Equiv.Perm (Fin n)) : Fin d.m → Fin d.m :=
  fun b => d.blockIndex (σ (d.rep b))

theorem blockIndex_image_eq_blockPerm_of_chainCovariance
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ)
    (i : Fin n) :
    d.blockIndex (σ i) = d.blockPerm σ (d.blockIndex i) := by
  have hEq :
      d.blockIndex i = d.blockIndex (d.rep (d.blockIndex i)) :=
    (d.blockIndex_rep (d.blockIndex i)).symm
  have hImg :
      d.blockIndex (σ i) =
        d.blockIndex (σ (d.rep (d.blockIndex i))) :=
    d.blockIndex_image_eq_of_blockIndex_eq_of_chainCovariance hCov hEq
  simpa [blockPerm] using hImg

theorem blockPerm_le_iff_of_chainCovariance
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ)
    (a b : Fin d.m) :
    d.blockPerm σ a ≤ d.blockPerm σ b ↔ a ≤ b := by
  have hIff := d.blockIndex_le_iff_image_le_of_chainCovariance hCov (d.rep a) (d.rep b)
  simpa [blockPerm, d.blockIndex_rep a, d.blockIndex_rep b] using hIff.symm

theorem blockPerm_injective_of_chainCovariance
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ) :
    Function.Injective (d.blockPerm σ) := by
  intro a b hab
  apply le_antisymm
  · exact (d.blockPerm_le_iff_of_chainCovariance hCov a b).1 (by simpa [hab])
  · exact (d.blockPerm_le_iff_of_chainCovariance hCov b a).1 (by simpa [hab])

theorem blockPerm_surjective_of_chainCovariance
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ) :
    Function.Surjective (d.blockPerm σ) := by
  intro b
  let i : Fin n := σ⁻¹ (d.rep b)
  refine ⟨d.blockIndex i, ?_⟩
  have hImg :
      d.blockIndex (σ i) = d.blockPerm σ (d.blockIndex i) :=
    d.blockIndex_image_eq_blockPerm_of_chainCovariance hCov i
  have hLeft : d.blockIndex (σ i) = b := by
    change d.blockIndex (σ (σ⁻¹ (d.rep b))) = b
    simpa [d.blockIndex_rep b]
  exact hImg.symm.trans hLeft

theorem blockPerm_bijective_of_chainCovariance
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ) :
    Function.Bijective (d.blockPerm σ) :=
  ⟨d.blockPerm_injective_of_chainCovariance hCov,
    d.blockPerm_surjective_of_chainCovariance hCov⟩

noncomputable def blockPermOrderIso_of_chainCovariance
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ) :
    Fin d.m ≃o Fin d.m where
  toEquiv := Equiv.ofBijective (d.blockPerm σ)
    (d.blockPerm_bijective_of_chainCovariance hCov)
  map_rel_iff' := by
    intro a b
    exact d.blockPerm_le_iff_of_chainCovariance hCov a b

theorem blockPerm_eq_id_of_chainCovariance
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ) (b : Fin d.m) :
    d.blockPerm σ b = b := by
  let e : Fin d.m ≃o Fin d.m := d.blockPermOrderIso_of_chainCovariance hCov
  have hVal : ((e b : Fin d.m) : ℕ) = (b : ℕ) := Fin.coe_orderIso_apply e b
  apply Fin.ext
  simpa [e, blockPermOrderIso_of_chainCovariance, blockPerm] using hVal

theorem chainCovariance_forces_blockPreserving
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hCov : d.ChainCovariance σ) :
    ∀ i : Fin n, d.blockIndex (σ i) = d.blockIndex i := by
  intro i
  calc
    d.blockIndex (σ i) = d.blockPerm σ (d.blockIndex i) :=
      d.blockIndex_image_eq_blockPerm_of_chainCovariance hCov i
    _ = d.blockIndex i :=
      d.blockPerm_eq_id_of_chainCovariance hCov (d.blockIndex i)

/-- The actual total map: rank-1 uses the chain displacement, all other ranks
use the complement branch. -/
noncomputable def totalMap
    (d : GroundOrbitChainSealData (n := n) G) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx1 : rank x = 1 then
      d.rankOneDisplacement
        (Classical.choose (exists_singletonSeq_of_rank_one (n := n) hx1))
    else x.complement

theorem totalMap_of_not_rank_one
    (d : GroundOrbitChainSealData (n := n) G)
    {x : BoolSeq n} (hx1 : rank x ≠ 1) :
    d.totalMap x = x.complement := by
  unfold totalMap
  by_cases hCard : x.lambda.card = 1
  · exact (hx1 (by simpa [rank] using hCard)).elim
  · simp [rank, hCard]

theorem totalMap_of_rank_one
    (d : GroundOrbitChainSealData (n := n) G)
    {x : BoolSeq n} (hx1 : rank x = 1) :
    ∃ i : Fin n, x = singletonSeq i ∧ d.totalMap x = d.rankOneDisplacement i := by
  classical
  refine ⟨Classical.choose (exists_singletonSeq_of_rank_one (n := n) hx1), ?_, ?_⟩
  · exact Classical.choose_spec (exists_singletonSeq_of_rank_one (n := n) hx1)
  unfold totalMap
  have hCard : x.lambda.card = 1 := by simpa [rank] using hx1
  simp [rank, hCard]

theorem totalMap_singleton
    (d : GroundOrbitChainSealData (n := n) G)
    (i : Fin n) :
    d.totalMap (singletonSeq i) = d.rankOneDisplacement i := by
  have hRank : rank (singletonSeq i) = 1 := rank_singletonSeq (n := n) i
  rcases d.totalMap_of_rank_one (x := singletonSeq i) hRank with
    ⟨j, hj, hMap⟩
  have hij : i = j := singletonSeq_injective hj
  simpa [hij] using hMap

theorem totalMap_isGMap
    (d : GroundOrbitChainSealData (n := n) G) :
    IsGMap G d.totalMap := by
  intro σ hσ x
  by_cases hx1 : rank x = 1
  · rcases exists_singletonSeq_of_rank_one (n := n) hx1 with ⟨i, rfl⟩
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    have hBlock : d.blockIndex (σ⁻¹ i) = d.blockIndex i :=
      d.block_stable σ⁻¹ hσinv i
    calc
      d.totalMap ((singletonSeq i).rightAct σ)
          = d.totalMap (singletonSeq (σ⁻¹ i)) := by
              simp [singletonSeq_rightAct]
      _ = d.rankOneDisplacement (σ⁻¹ i) := d.totalMap_singleton (σ⁻¹ i)
      _ = d.rankOneDisplacement i :=
            d.rankOneDisplacement_eq_of_blockIndex_eq hBlock
      _ = (d.rankOneDisplacement i).rightAct σ := by
            symm
            exact d.rankOneDisplacement_rightAct_of_mem hσ i
      _ = (d.totalMap (singletonSeq i)).rightAct σ := by
            rw [d.totalMap_singleton]
  · have hx1σ : rank (x.rightAct σ) ≠ 1 := by
      rw [rank_rightAct]
      exact hx1
    rw [d.totalMap_of_not_rank_one hx1σ, d.totalMap_of_not_rank_one hx1]
    exact complement_rightAct x σ

theorem blockIndex_image_le_of_mem_outsideStab
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) (i : Fin n) :
    d.blockIndex (σ i) ≤ d.blockIndex i := by
  have hFix := d.rankOneDisplacement_rightAct_of_mem_outsideStab hσ i
  have hEval := congrFun hFix i
  have hTrue : decide (d.blockIndex (σ i) ≤ d.blockIndex i) = true := by
    simpa [rankOneDisplacement, BoolSeq.rightAct_apply] using hEval
  exact of_decide_eq_true hTrue

theorem blockPreserving_of_mem_outsideStab
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) :
    ∀ i : Fin n, d.blockIndex (σ i) = d.blockIndex i := by
  intro i
  apply le_antisymm
  · exact d.blockIndex_image_le_of_mem_outsideStab hσ i
  · have hσinv : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσ
    simpa using d.blockIndex_image_le_of_mem_outsideStab hσinv (σ i)

theorem totalMap_isOutsideStabMap
    (d : GroundOrbitChainSealData (n := n) G) :
    IsGMap (outsideStab G) d.totalMap := by
  intro σ hσ x
  by_cases hx1 : rank x = 1
  · rcases exists_singletonSeq_of_rank_one (n := n) hx1 with ⟨i, rfl⟩
    have hσinv : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσ
    have hBlock : d.blockIndex (σ⁻¹ i) = d.blockIndex i :=
      d.blockPreserving_of_mem_outsideStab hσinv i
    calc
      d.totalMap ((singletonSeq i).rightAct σ)
          = d.totalMap (singletonSeq (σ⁻¹ i)) := by
              simp [singletonSeq_rightAct]
      _ = d.rankOneDisplacement (σ⁻¹ i) := d.totalMap_singleton (σ⁻¹ i)
      _ = d.rankOneDisplacement i :=
            d.rankOneDisplacement_eq_of_blockIndex_eq hBlock
      _ = (d.rankOneDisplacement i).rightAct σ := by
            symm
            exact d.rankOneDisplacement_rightAct_of_mem_outsideStab hσ i
      _ = (d.totalMap (singletonSeq i)).rightAct σ := by
            rw [d.totalMap_singleton]
  · have hx1σ : rank (x.rightAct σ) ≠ 1 := by
      rw [rank_rightAct]
      exact hx1
    rw [d.totalMap_of_not_rank_one hx1σ, d.totalMap_of_not_rank_one hx1]
    exact complement_rightAct x σ

theorem totalMap_fixedPointFree
    [NeZero n]
    (d : GroundOrbitChainSealData (n := n) G) :
    FixedPointFree d.totalMap := by
  intro x hFix
  by_cases hx1 : rank x = 1
  · rcases exists_singletonSeq_of_rank_one (n := n) hx1 with ⟨i, rfl⟩
    have hMove := d.rankOne_displacement_ne_singleton i
    have hMap : d.totalMap (singletonSeq i) = d.rankOneDisplacement i :=
      d.totalMap_singleton i
    exact hMove (by simpa [hMap] using hFix)
  · have hMap : d.totalMap x = x.complement := d.totalMap_of_not_rank_one hx1
    have hComp : x.complement = x := by
      simpa [hMap] using hFix
    exact complement_ne_self (n := n) x hComp

theorem rankOneDisplacement_covariance_of_mem_Sym
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.totalMap) :
    ∀ i : Fin n,
      d.rankOneDisplacement (σ⁻¹ i) = (d.rankOneDisplacement i).rightAct σ := by
  intro i
  have hCov := hσ (singletonSeq i)
  calc
    d.rankOneDisplacement (σ⁻¹ i)
        = d.totalMap (singletonSeq (σ⁻¹ i)) := (d.totalMap_singleton (σ⁻¹ i)).symm
    _ = d.totalMap ((singletonSeq i).rightAct σ) := by
          simp [singletonSeq_rightAct]
    _ = (d.totalMap (singletonSeq i)).rightAct σ := hCov
    _ = (d.rankOneDisplacement i).rightAct σ := by
          rw [d.totalMap_singleton]

theorem chainCovariance_of_mem_Sym
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.totalMap) :
    d.ChainCovariance σ := by
  intro i j
  have hCov := d.rankOneDisplacement_covariance_of_mem_Sym hσ i
  have hEval := congrFun hCov j
  simpa [ChainCovariance, rankOneDisplacement, BoolSeq.rightAct_apply] using hEval

theorem blockPreserving_of_mem_Sym
    (d : GroundOrbitChainSealData (n := n) G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.totalMap) :
    ∀ i : Fin n, d.blockIndex (σ i) = d.blockIndex i := by
  exact d.chainCovariance_forces_blockPreserving (d.chainCovariance_of_mem_Sym hσ)

theorem Sym_totalMap_le_outsideStab
    (d : GroundOrbitChainSealData (n := n) G) :
    Sym d.totalMap ≤ outsideStab G := by
  intro σ hσ
  exact d.blockPreserving_mem_outsideStab σ (d.blockPreserving_of_mem_Sym hσ)

theorem outsideStab_le_Sym_totalMap
    (d : GroundOrbitChainSealData (n := n) G) :
    outsideStab G ≤ Sym d.totalMap :=
  IsGMap.le_Sym d.totalMap_isOutsideStabMap

theorem Sym_totalMap_eq_outsideStab
    (d : GroundOrbitChainSealData (n := n) G) :
    Sym d.totalMap = outsideStab G := by
  apply le_antisymm
  · exact d.Sym_totalMap_le_outsideStab
  · exact d.outsideStab_le_Sym_totalMap

/-- Bundled endpoint produced by the asymmetric chain seal constructor. -/
structure GroundOrbitChainSealEndpoint
    (G : Subgroup (Equiv.Perm (Fin n))) where
  map : BoolSeq n → BoolSeq n
  fixedPointFree : FixedPointFree map
  isGMap : IsGMap G map
  symm_le_outsideStab : Sym map ≤ outsideStab G
  symm_eq_outsideStab : Sym map = outsideStab G

noncomputable def buildEndpoint
    [NeZero n]
    (d : GroundOrbitChainSealData (n := n) G) :
    GroundOrbitChainSealEndpoint (n := n) G where
  map := d.totalMap
  fixedPointFree := d.totalMap_fixedPointFree
  isGMap := d.totalMap_isGMap
  symm_le_outsideStab := d.Sym_totalMap_le_outsideStab
  symm_eq_outsideStab := d.Sym_totalMap_eq_outsideStab

end GroundOrbitChainSealData

end PermGroupBoolean.Q2fpf

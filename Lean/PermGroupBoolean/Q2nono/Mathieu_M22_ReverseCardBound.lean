import PermGroupBoolean.Q2nono.Mathieu_M22_ReverseSetup

/-!
# Card-bound scaffolding for the `M_22` Witt-block stabilizer

The 77 blocks in `ConcreteBaseCases_Mathieu5` form the Steiner system
`S(3,6,22)`.  The displayed `M_22` generator closure preserves those blocks,
but the ambient setwise stabilizer of the block set is larger than the intended
`M_22` bound.  This file therefore records the checked setup and the exact
fiber-count obligation that would imply the requested `443520` bound, without
asserting the false unconditional bound.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

instance : DecidablePred M22Tuple3.distinct := by
  intro t
  unfold M22Tuple3.distinct
  infer_instance

noncomputable instance : Fintype {t : M22Tuple3 // t.distinct} := by
  classical
  exact Subtype.fintype _

noncomputable instance : Fintype M22WittOrbitStabilizer := by
  classical
  exact Subtype.fintype (fun σ : ConcretePerm 22 => σ ∈ M22WittOrbitStabilizer)

theorem M22PermMapsWittBlocks_of_stabilizes {σ : ConcretePerm 22}
    (hσ : rightActImage σ M22WittOrbit = M22WittOrbit) :
    M22PermMapsWittBlocks σ = true := by
  unfold M22PermMapsWittBlocks
  apply List.all_eq_true.mpr
  intro m hm
  apply decide_eq_true
  have hx : maskSeq (n := 22) m ∈ M22WittOrbit := by
    change
      maskSeq (n := 22) m ∈
        (M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m)).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩)
  rw [← hσ]
  exact Finset.mem_image.mpr ⟨maskSeq (n := 22) m, hx, rfl⟩

private theorem M22WittOrbit_seed3_unique_list :
    (M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m)).all
      (fun x => decide (M22Seed3 ⊆ x.lambda → x = M22_Witt_candidate_base)) =
        true := by
  native_decide

theorem M22WittOrbit_seed3_unique (x : BoolSeq 22) :
    x ∈ M22WittOrbit → M22Seed3 ⊆ x.lambda →
      x = M22_Witt_candidate_base := by
  intro hx hseed
  change x ∈ (M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m)).toFinset at hx
  have hxList : x ∈ M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m) :=
    List.mem_toFinset.mp hx
  have hdec :=
    (List.all_eq_true.mp M22WittOrbit_seed3_unique_list) x hxList
  exact (of_decide_eq_true hdec) hseed

theorem M22_Witt_candidate_base_rightAct_seed3_subset (σ : ConcretePerm 22)
    (h0 : σ (0 : Fin 22) = 0)
    (h1 : σ (1 : Fin 22) = 1)
    (h2 : σ (2 : Fin 22) = 2) :
    M22Seed3 ⊆ (M22_Witt_candidate_base.rightAct σ).lambda := by
  intro i hi
  fin_cases i <;> simp [M22Seed3] at hi ⊢
  · rw [h0]; native_decide
  · rw [h1]; native_decide
  · rw [h2]; native_decide

theorem M22WittSupport_mem_baseTail_of_mem_not_seed (p : Fin 22) :
    p ∈ M22WittSupport → p ≠ 0 → p ≠ 1 → p ≠ 2 → p ∈ M22BaseTail := by
  native_decide +revert

theorem M22BaseTail_subset_WittSupport :
    M22BaseTail ⊆ M22WittSupport := by
  native_decide

theorem M22OutsideSet_card :
    M22OutsideSet.card = 16 := by
  native_decide

theorem M22_fix_seed3_maps_base_tail (σ : ConcretePerm 22)
    (h0 : σ (0 : Fin 22) = 0)
    (h1 : σ (1 : Fin 22) = 1)
    (h2 : σ (2 : Fin 22) = 2)
    (hbase : M22_Witt_candidate_base.rightAct σ = M22_Witt_candidate_base) :
    ∀ p : Fin 22, p ∈ M22BaseTail → σ p ∈ M22BaseTail := by
  intro p hp
  have hpSupport : p ∈ M22WittSupport :=
    M22BaseTail_subset_WittSupport hp
  have hmem : σ p ∈ M22WittSupport := by
    rw [← M22_Witt_candidate_base_support]
    rw [BoolSeq.mem_lambda]
    have h := congrFun hbase p
    change
      M22_Witt_candidate_base (σ p) =
        M22_Witt_candidate_base p at h
    rw [h]
    rw [← BoolSeq.mem_lambda]
    rw [M22_Witt_candidate_base_support]
    exact hpSupport
  have hne0 : σ p ≠ 0 := by
    intro h
    have hp0 : p = 0 := σ.injective (by rw [h, h0])
    have : (0 : Fin 22) ∈ M22BaseTail := hp0 ▸ hp
    exact (by native_decide : (0 : Fin 22) ∉ M22BaseTail) this
  have hne1 : σ p ≠ 1 := by
    intro h
    have hp1 : p = 1 := σ.injective (by rw [h, h1])
    have : (1 : Fin 22) ∈ M22BaseTail := hp1 ▸ hp
    exact (by native_decide : (1 : Fin 22) ∉ M22BaseTail) this
  have hne2 : σ p ≠ 2 := by
    intro h
    have hp2 : p = 2 := σ.injective (by rw [h, h2])
    have : (2 : Fin 22) ∈ M22BaseTail := hp2 ▸ hp
    exact (by native_decide : (2 : Fin 22) ∉ M22BaseTail) this
  exact M22WittSupport_mem_baseTail_of_mem_not_seed (σ p) hmem hne0 hne1 hne2

theorem M22WittOrbitStabilizer_fix_seed3_preserves_base_tail
    (σ : ConcretePerm 22)
    (hσ : rightActImage σ M22WittOrbit = M22WittOrbit)
    (h0 : σ (0 : Fin 22) = 0)
    (h1 : σ (1 : Fin 22) = 1)
    (h2 : σ (2 : Fin 22) = 2) :
    ∀ p : Fin 22, p ∈ M22BaseTail → σ p ∈ M22BaseTail := by
  have hbase_mem :
      M22_Witt_candidate_base.rightAct σ ∈ M22WittOrbit := by
    rw [← hσ]
    exact Finset.mem_image.mpr
      ⟨M22_Witt_candidate_base, M22_Witt_candidate_base_mem, rfl⟩
  have hbase :
      M22_Witt_candidate_base.rightAct σ = M22_Witt_candidate_base :=
    M22WittOrbit_seed3_unique
      (M22_Witt_candidate_base.rightAct σ)
      hbase_mem
      (M22_Witt_candidate_base_rightAct_seed3_subset σ h0 h1 h2)
  exact M22_fix_seed3_maps_base_tail σ h0 h1 h2 hbase

theorem M22Tuple3_distinct_of_perm (σ : ConcretePerm 22) :
    (M22Tuple3.ofPerm σ).distinct := by
  unfold M22Tuple3.distinct M22Tuple3.ofPerm
  constructor
  · intro h
    have h01 : (0 : Fin 22) = 1 := σ.injective h
    exact (by native_decide : (0 : Fin 22) ≠ 1) h01
  constructor
  · intro h
    have h02 : (0 : Fin 22) = 2 := σ.injective h
    exact (by native_decide : (0 : Fin 22) ≠ 2) h02
  · intro h
    have h12 : (1 : Fin 22) = 2 := σ.injective h
    exact (by native_decide : (1 : Fin 22) ≠ 2) h12

def M22StabilizerTuple :
    M22WittOrbitStabilizer → {t : M22Tuple3 // t.distinct} :=
  fun σ => ⟨M22Tuple3.ofPerm σ.1, M22Tuple3_distinct_of_perm σ.1⟩

/--
The fiber of the stabilizer action over an ordered seed image.  Bounding every
such fiber by `48` is exactly the missing finite certificate for the requested
`443520` ambient-stabilizer bound.
-/
def M22StabilizerFiber (t : {t : M22Tuple3 // t.distinct}) : Type :=
  {σ : M22WittOrbitStabilizer // M22StabilizerTuple σ = t}

noncomputable instance (t : {t : M22Tuple3 // t.distinct}) :
    Fintype (M22StabilizerFiber t) := by
  classical
  exact Subtype.fintype _

/-- The disjoint union of all ordered-triple fibers. -/
def M22StabilizerFiberTag : Type :=
  Σ t : {t : M22Tuple3 // t.distinct}, M22StabilizerFiber t

noncomputable instance : Fintype M22StabilizerFiberTag := by
  classical
  unfold M22StabilizerFiberTag
  infer_instance

def M22StabilizerFiberTag.ofStabilizer
    (σ : M22WittOrbitStabilizer) : M22StabilizerFiberTag :=
  ⟨M22StabilizerTuple σ, ⟨σ, rfl⟩⟩

def M22StabilizerFiberTag.toStabilizer
    (u : M22StabilizerFiberTag) : M22WittOrbitStabilizer :=
  u.2.1

theorem M22StabilizerFiberTag_ofStabilizer_injective :
    Function.Injective M22StabilizerFiberTag.ofStabilizer := by
  intro σ τ h
  have h' := congrArg M22StabilizerFiberTag.toStabilizer h
  simpa [M22StabilizerFiberTag.ofStabilizer,
    M22StabilizerFiberTag.toStabilizer] using h'

theorem M22Tuple3_distinct_card :
    Fintype.card {t : M22Tuple3 // t.distinct} = 9240 := by
  rw [Fintype.card_subtype]
  native_decide

theorem M22StabilizerFiberTag_card_le_443520_of_fiber_bound
    (hfiber : ∀ t : {t : M22Tuple3 // t.distinct},
      Fintype.card (M22StabilizerFiber t) ≤ 48) :
    Fintype.card M22StabilizerFiberTag ≤ 443520 := by
  unfold M22StabilizerFiberTag
  rw [Fintype.card_sigma]
  calc
    (Finset.univ.sum fun t : {t : M22Tuple3 // t.distinct} =>
        Fintype.card (M22StabilizerFiber t))
        ≤ Finset.univ.sum fun _ : {t : M22Tuple3 // t.distinct} => 48 := by
          exact Finset.sum_le_sum (fun t _ht => hfiber t)
    _ = Fintype.card {t : M22Tuple3 // t.distinct} * 48 := by
          simp
    _ = 443520 := by
          rw [M22Tuple3_distinct_card]

theorem M22WittOrbitStabilizer_card_le_443520_of_fiber_bound
    (hfiber : ∀ t : {t : M22Tuple3 // t.distinct},
      Fintype.card (M22StabilizerFiber t) ≤ 48) :
    Fintype.card M22WittOrbitStabilizer ≤ 443520 := by
  have hle :
      Fintype.card M22WittOrbitStabilizer ≤
        Fintype.card M22StabilizerFiberTag :=
    Fintype.card_le_of_injective
      M22StabilizerFiberTag.ofStabilizer
      M22StabilizerFiberTag_ofStabilizer_injective
  exact hle.trans
    (M22StabilizerFiberTag_card_le_443520_of_fiber_bound hfiber)

/-- The requested unconditional card-bound target, recorded but not asserted. -/
def M22WittOrbitStabilizer_card_le_443520_statement : Prop :=
  Fintype.card M22WittOrbitStabilizer ≤ 443520

/--
The missing finite certificate behind
`M22WittOrbitStabilizer_card_le_443520_of_fiber_bound`.
-/
def M22StabilizerFiber_card_le_48_statement : Prop :=
  ∀ t : {t : M22Tuple3 // t.distinct},
    Fintype.card (M22StabilizerFiber t) ≤ 48

end PermGroupBoolean.Q2nono

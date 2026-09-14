import PermGroupBoolean.Q2nono.Mathieu_M23_ReverseSetup

/-!
# Card-bound scaffolding for the `M_23` Witt-block stabilizer

The 253 blocks in `ConcreteBaseCases_Mathieu6` form the degree-23 Witt
heptad reserve.  The displayed `M_23` generator closure preserves those blocks,
but this file does not assert the reverse stabilizer equality.  It records the
checked setup and the exact fiber-count obligation that would imply the
requested `10200960` ambient-stabilizer bound.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

instance : DecidablePred M23Tuple4.distinct := by
  intro t
  unfold M23Tuple4.distinct
  infer_instance

noncomputable instance : Fintype {t : M23Tuple4 // t.distinct} := by
  classical
  exact Subtype.fintype _

noncomputable instance : Fintype M23WittOrbitStabilizer := by
  classical
  exact Subtype.fintype (fun σ : ConcretePerm 23 => σ ∈ M23WittOrbitStabilizer)

theorem M23PermMapsWittBlocks_of_stabilizes {σ : ConcretePerm 23}
    (hσ : rightActImage σ M23WittOrbit = M23WittOrbit) :
    M23PermMapsWittBlocks σ = true := by
  unfold M23PermMapsWittBlocks
  apply List.all_eq_true.mpr
  intro m hm
  apply decide_eq_true
  have hx : maskSeq (n := 23) m ∈ M23WittOrbit := by
    change
      maskSeq (n := 23) m ∈
        (M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m)).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩)
  rw [← hσ]
  exact Finset.mem_image.mpr ⟨maskSeq (n := 23) m, hx, rfl⟩

private theorem M23WittOrbit_seed4_unique_list :
    (M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m)).all
      (fun x => decide (M23Seed4 ⊆ x.lambda → x = M23_Witt_candidate_base)) =
        true := by
  native_decide

theorem M23WittOrbit_seed4_unique (x : BoolSeq 23) :
    x ∈ M23WittOrbit → M23Seed4 ⊆ x.lambda →
      x = M23_Witt_candidate_base := by
  intro hx hseed
  change x ∈ (M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m)).toFinset at hx
  have hxList : x ∈ M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m) :=
    List.mem_toFinset.mp hx
  have hdec :=
    (List.all_eq_true.mp M23WittOrbit_seed4_unique_list) x hxList
  exact (of_decide_eq_true hdec) hseed

theorem M23_Witt_candidate_base_rightAct_seed4_subset (σ : ConcretePerm 23)
    (h0 : σ (0 : Fin 23) = 0)
    (h2 : σ (2 : Fin 23) = 2)
    (h4 : σ (4 : Fin 23) = 4)
    (h5 : σ (5 : Fin 23) = 5) :
    M23Seed4 ⊆ (M23_Witt_candidate_base.rightAct σ).lambda := by
  intro i hi
  fin_cases i <;> simp [M23Seed4] at hi ⊢
  · rw [h0]; native_decide
  · rw [h2]; native_decide
  · rw [h4]; native_decide
  · rw [h5]; native_decide

theorem M23WittSupport_mem_baseTail_of_mem_not_seed (p : Fin 23) :
    p ∈ M23WittSupport →
      p ≠ 0 → p ≠ 2 → p ≠ 4 → p ≠ 5 → p ∈ M23BaseTail := by
  native_decide +revert

theorem M23BaseTail_subset_WittSupport :
    M23BaseTail ⊆ M23WittSupport := by
  native_decide

theorem M23OutsideSet_card :
    M23OutsideSet.card = 16 := by
  native_decide

theorem M23_fix_seed4_maps_base_tail (σ : ConcretePerm 23)
    (h0 : σ (0 : Fin 23) = 0)
    (h2 : σ (2 : Fin 23) = 2)
    (h4 : σ (4 : Fin 23) = 4)
    (h5 : σ (5 : Fin 23) = 5)
    (hbase : M23_Witt_candidate_base.rightAct σ = M23_Witt_candidate_base) :
    ∀ p : Fin 23, p ∈ M23BaseTail → σ p ∈ M23BaseTail := by
  intro p hp
  have hpSupport : p ∈ M23WittSupport :=
    M23BaseTail_subset_WittSupport hp
  have hmem : σ p ∈ M23WittSupport := by
    rw [← M23_Witt_candidate_base_support]
    rw [BoolSeq.mem_lambda]
    have h := congrFun hbase p
    change
      M23_Witt_candidate_base (σ p) =
        M23_Witt_candidate_base p at h
    rw [h]
    rw [← BoolSeq.mem_lambda]
    rw [M23_Witt_candidate_base_support]
    exact hpSupport
  have hne0 : σ p ≠ 0 := by
    intro h
    have hp0 : p = 0 := σ.injective (by rw [h, h0])
    have : (0 : Fin 23) ∈ M23BaseTail := hp0 ▸ hp
    exact (by native_decide : (0 : Fin 23) ∉ M23BaseTail) this
  have hne2 : σ p ≠ 2 := by
    intro h
    have hp2 : p = 2 := σ.injective (by rw [h, h2])
    have : (2 : Fin 23) ∈ M23BaseTail := hp2 ▸ hp
    exact (by native_decide : (2 : Fin 23) ∉ M23BaseTail) this
  have hne4 : σ p ≠ 4 := by
    intro h
    have hp4 : p = 4 := σ.injective (by rw [h, h4])
    have : (4 : Fin 23) ∈ M23BaseTail := hp4 ▸ hp
    exact (by native_decide : (4 : Fin 23) ∉ M23BaseTail) this
  have hne5 : σ p ≠ 5 := by
    intro h
    have hp5 : p = 5 := σ.injective (by rw [h, h5])
    have : (5 : Fin 23) ∈ M23BaseTail := hp5 ▸ hp
    exact (by native_decide : (5 : Fin 23) ∉ M23BaseTail) this
  exact M23WittSupport_mem_baseTail_of_mem_not_seed (σ p) hmem hne0 hne2 hne4 hne5

theorem M23WittOrbitStabilizer_fix_seed4_preserves_base_tail
    (σ : ConcretePerm 23)
    (hσ : rightActImage σ M23WittOrbit = M23WittOrbit)
    (h0 : σ (0 : Fin 23) = 0)
    (h2 : σ (2 : Fin 23) = 2)
    (h4 : σ (4 : Fin 23) = 4)
    (h5 : σ (5 : Fin 23) = 5) :
    ∀ p : Fin 23, p ∈ M23BaseTail → σ p ∈ M23BaseTail := by
  have hbase_mem :
      M23_Witt_candidate_base.rightAct σ ∈ M23WittOrbit := by
    rw [← hσ]
    exact Finset.mem_image.mpr
      ⟨M23_Witt_candidate_base, M23_Witt_candidate_base_mem, rfl⟩
  have hbase :
      M23_Witt_candidate_base.rightAct σ = M23_Witt_candidate_base :=
    M23WittOrbit_seed4_unique
      (M23_Witt_candidate_base.rightAct σ)
      hbase_mem
      (M23_Witt_candidate_base_rightAct_seed4_subset σ h0 h2 h4 h5)
  exact M23_fix_seed4_maps_base_tail σ h0 h2 h4 h5 hbase

theorem M23Tuple4_distinct_of_perm (σ : ConcretePerm 23) :
    (M23Tuple4.ofPerm σ).distinct := by
  unfold M23Tuple4.distinct M23Tuple4.ofPerm
  constructor
  · intro h
    have h02 : (0 : Fin 23) = 2 := σ.injective h
    exact (by native_decide : (0 : Fin 23) ≠ 2) h02
  constructor
  · intro h
    have h04 : (0 : Fin 23) = 4 := σ.injective h
    exact (by native_decide : (0 : Fin 23) ≠ 4) h04
  constructor
  · intro h
    have h05 : (0 : Fin 23) = 5 := σ.injective h
    exact (by native_decide : (0 : Fin 23) ≠ 5) h05
  constructor
  · intro h
    have h24 : (2 : Fin 23) = 4 := σ.injective h
    exact (by native_decide : (2 : Fin 23) ≠ 4) h24
  constructor
  · intro h
    have h25 : (2 : Fin 23) = 5 := σ.injective h
    exact (by native_decide : (2 : Fin 23) ≠ 5) h25
  · intro h
    have h45 : (4 : Fin 23) = 5 := σ.injective h
    exact (by native_decide : (4 : Fin 23) ≠ 5) h45

def M23StabilizerTuple :
    M23WittOrbitStabilizer → {t : M23Tuple4 // t.distinct} :=
  fun σ => ⟨M23Tuple4.ofPerm σ.1, M23Tuple4_distinct_of_perm σ.1⟩

/--
The fiber of the stabilizer action over an ordered seed image.  Bounding every
such fiber by `48` is exactly the missing finite certificate for the requested
`10200960` ambient-stabilizer bound.
-/
def M23StabilizerFiber (t : {t : M23Tuple4 // t.distinct}) : Type :=
  {σ : M23WittOrbitStabilizer // M23StabilizerTuple σ = t}

noncomputable instance (t : {t : M23Tuple4 // t.distinct}) :
    Fintype (M23StabilizerFiber t) := by
  classical
  exact Subtype.fintype _

/-- The disjoint union of all ordered-tuple fibers. -/
def M23StabilizerFiberTag : Type :=
  Σ t : {t : M23Tuple4 // t.distinct}, M23StabilizerFiber t

noncomputable instance : Fintype M23StabilizerFiberTag := by
  classical
  unfold M23StabilizerFiberTag
  infer_instance

def M23StabilizerFiberTag.ofStabilizer
    (σ : M23WittOrbitStabilizer) : M23StabilizerFiberTag :=
  ⟨M23StabilizerTuple σ, ⟨σ, rfl⟩⟩

def M23StabilizerFiberTag.toStabilizer
    (u : M23StabilizerFiberTag) : M23WittOrbitStabilizer :=
  u.2.1

theorem M23StabilizerFiberTag_ofStabilizer_injective :
    Function.Injective M23StabilizerFiberTag.ofStabilizer := by
  intro σ τ h
  have h' := congrArg M23StabilizerFiberTag.toStabilizer h
  simpa [M23StabilizerFiberTag.ofStabilizer,
    M23StabilizerFiberTag.toStabilizer] using h'

private def M23Tuple4.get (t : M23Tuple4) (i : Fin 4) : Fin 23 :=
  if i = 0 then t.a else
    if i = 1 then t.b else
      if i = 2 then t.c else t.d

private def M23Tuple4.toEmbedding
    (t : {t : M23Tuple4 // t.distinct}) : Fin 4 ↪ Fin 23 where
  toFun := M23Tuple4.get t.1
  inj' := by
    intro i j h
    rcases t.2 with ⟨hab, hac, had, hbc, hbd, hcd⟩
    fin_cases i <;> fin_cases j <;>
      simp [M23Tuple4.get] at h ⊢
    all_goals
      first
      | exact hab h
      | exact hab h.symm
      | exact hac h
      | exact hac h.symm
      | exact had h
      | exact had h.symm
      | exact hbc h
      | exact hbc h.symm
      | exact hbd h
      | exact hbd h.symm
      | exact hcd h
      | exact hcd h.symm

private def M23Embedding.toTuple
    (f : Fin 4 ↪ Fin 23) : {t : M23Tuple4 // t.distinct} :=
  ⟨⟨f 0, f 1, f 2, f 3⟩, by
    unfold M23Tuple4.distinct
    constructor
    · intro h
      exact (by native_decide : (0 : Fin 4) ≠ 1) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (0 : Fin 4) ≠ 2) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (0 : Fin 4) ≠ 3) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (1 : Fin 4) ≠ 2) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (1 : Fin 4) ≠ 3) (f.injective h)
    · intro h
      exact (by native_decide : (2 : Fin 4) ≠ 3) (f.injective h)⟩

private def M23Tuple4DistinctEquivEmbedding :
    {t : M23Tuple4 // t.distinct} ≃ (Fin 4 ↪ Fin 23) where
  toFun := M23Tuple4.toEmbedding
  invFun := M23Embedding.toTuple
  left_inv := by
    intro t
    apply Subtype.ext
    cases t with
    | mk t ht =>
      cases t
      simp [M23Tuple4.toEmbedding, M23Embedding.toTuple, M23Tuple4.get]
  right_inv := by
    intro f
    ext i
    fin_cases i <;>
      simp [M23Tuple4.toEmbedding, M23Embedding.toTuple, M23Tuple4.get]

theorem M23Tuple4_distinct_card :
    Fintype.card {t : M23Tuple4 // t.distinct} = 212520 := by
  rw [Fintype.card_congr M23Tuple4DistinctEquivEmbedding]
  rw [Fintype.card_embedding_eq]
  native_decide

theorem M23StabilizerFiberTag_card_le_10200960_of_fiber_bound
    (hfiber : ∀ t : {t : M23Tuple4 // t.distinct},
      Fintype.card (M23StabilizerFiber t) ≤ 48) :
    Fintype.card M23StabilizerFiberTag ≤ 10200960 := by
  unfold M23StabilizerFiberTag
  rw [Fintype.card_sigma]
  calc
    (Finset.univ.sum fun t : {t : M23Tuple4 // t.distinct} =>
        Fintype.card (M23StabilizerFiber t))
        ≤ Finset.univ.sum fun _ : {t : M23Tuple4 // t.distinct} => 48 := by
          exact Finset.sum_le_sum (fun t _ht => hfiber t)
    _ = Fintype.card {t : M23Tuple4 // t.distinct} * 48 := by
          rw [Finset.sum_const_nat]
          rw [Finset.card_univ]
          intro _ _
          rfl
    _ = 10200960 := by
          rw [M23Tuple4_distinct_card]

theorem M23WittOrbitStabilizer_card_le_10200960_of_fiber_bound
    (hfiber : ∀ t : {t : M23Tuple4 // t.distinct},
      Fintype.card (M23StabilizerFiber t) ≤ 48) :
    Fintype.card M23WittOrbitStabilizer ≤ 10200960 := by
  have hle :
      Fintype.card M23WittOrbitStabilizer ≤
        Fintype.card M23StabilizerFiberTag :=
    Fintype.card_le_of_injective
      M23StabilizerFiberTag.ofStabilizer
      M23StabilizerFiberTag_ofStabilizer_injective
  exact hle.trans
    (M23StabilizerFiberTag_card_le_10200960_of_fiber_bound hfiber)

/-- The requested unconditional card-bound target, recorded but not asserted. -/
def M23WittOrbitStabilizer_card_le_10200960_statement : Prop :=
  Fintype.card M23WittOrbitStabilizer ≤ 10200960

/--
The missing finite certificate behind
`M23WittOrbitStabilizer_card_le_10200960_of_fiber_bound`.
-/
def M23StabilizerFiber_card_le_48_statement : Prop :=
  ∀ t : {t : M23Tuple4 // t.distinct},
    Fintype.card (M23StabilizerFiber t) ≤ 48

end PermGroupBoolean.Q2nono

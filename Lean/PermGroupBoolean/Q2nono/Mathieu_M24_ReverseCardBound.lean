import PermGroupBoolean.Q2nono.Mathieu_M24_ReverseSetup

/-!
# Card-bound scaffolding for the `M_24` Witt-block stabilizer

The 759 blocks in `ConcreteBaseCases_Mathieu7` form the degree-24 Witt octad
reserve.  This file does not assert the reverse stabilizer equality.  It
records the checked setup and the exact fiber-count obligation that would imply
the requested `244823040` ambient-stabilizer bound.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

instance : DecidablePred M24Tuple5.distinct := by
  intro t
  unfold M24Tuple5.distinct
  infer_instance

noncomputable instance : Fintype {t : M24Tuple5 // t.distinct} := by
  classical
  exact Subtype.fintype _

noncomputable instance : Fintype M24WittOrbitStabilizer := by
  classical
  exact Subtype.fintype (fun σ : ConcretePerm 24 => σ ∈ M24WittOrbitStabilizer)

theorem M24PermMapsWittBlocks_of_stabilizes {σ : ConcretePerm 24}
    (hσ : rightActImage σ M24WittOrbit = M24WittOrbit) :
    M24PermMapsWittBlocks σ = true := by
  unfold M24PermMapsWittBlocks
  apply List.all_eq_true.mpr
  intro m hm
  apply decide_eq_true
  have hx : maskSeq (n := 24) m ∈ M24WittOrbit := by
    change
      maskSeq (n := 24) m ∈
        (M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m)).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩)
  rw [← hσ]
  exact Finset.mem_image.mpr ⟨maskSeq (n := 24) m, hx, rfl⟩

private theorem M24WittOrbit_seed5_unique_list :
    (M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m)).all
      (fun x => decide (M24Seed5 ⊆ x.lambda → x = M24_Witt_candidate_base)) =
        true := by
  native_decide

theorem M24WittOrbit_seed5_unique (x : BoolSeq 24) :
    x ∈ M24WittOrbit → M24Seed5 ⊆ x.lambda →
      x = M24_Witt_candidate_base := by
  intro hx hseed
  change x ∈ (M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m)).toFinset at hx
  have hxList : x ∈ M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m) :=
    List.mem_toFinset.mp hx
  have hdec :=
    (List.all_eq_true.mp M24WittOrbit_seed5_unique_list) x hxList
  exact (of_decide_eq_true hdec) hseed

theorem M24_Witt_candidate_base_rightAct_seed5_subset (σ : ConcretePerm 24)
    (h0 : σ (0 : Fin 24) = 0)
    (h1 : σ (1 : Fin 24) = 1)
    (h2 : σ (2 : Fin 24) = 2)
    (h3 : σ (3 : Fin 24) = 3)
    (h4 : σ (4 : Fin 24) = 4) :
    M24Seed5 ⊆ (M24_Witt_candidate_base.rightAct σ).lambda := by
  intro i hi
  fin_cases i <;> simp [M24Seed5] at hi ⊢
  · rw [h0]; native_decide
  · rw [h1]; native_decide
  · rw [h2]; native_decide
  · rw [h3]; native_decide
  · rw [h4]; native_decide

theorem M24WittSupport_mem_baseTail_of_mem_not_seed (p : Fin 24) :
    p ∈ M24WittSupport →
      p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 3 → p ≠ 4 → p ∈ M24BaseTail := by
  native_decide +revert

theorem M24BaseTail_subset_WittSupport :
    M24BaseTail ⊆ M24WittSupport := by
  native_decide

theorem M24OutsideSet_card :
    M24OutsideSet.card = 16 := by
  native_decide

theorem M24_fix_seed5_maps_base_tail (σ : ConcretePerm 24)
    (h0 : σ (0 : Fin 24) = 0)
    (h1 : σ (1 : Fin 24) = 1)
    (h2 : σ (2 : Fin 24) = 2)
    (h3 : σ (3 : Fin 24) = 3)
    (h4 : σ (4 : Fin 24) = 4)
    (hbase : M24_Witt_candidate_base.rightAct σ = M24_Witt_candidate_base) :
    ∀ p : Fin 24, p ∈ M24BaseTail → σ p ∈ M24BaseTail := by
  intro p hp
  have hpSupport : p ∈ M24WittSupport :=
    M24BaseTail_subset_WittSupport hp
  have hmem : σ p ∈ M24WittSupport := by
    rw [← M24_Witt_candidate_base_support]
    rw [BoolSeq.mem_lambda]
    have h := congrFun hbase p
    change
      M24_Witt_candidate_base (σ p) =
        M24_Witt_candidate_base p at h
    rw [h]
    rw [← BoolSeq.mem_lambda]
    rw [M24_Witt_candidate_base_support]
    exact hpSupport
  have hne0 : σ p ≠ 0 := by
    intro h
    have hp0 : p = 0 := σ.injective (by rw [h, h0])
    have : (0 : Fin 24) ∈ M24BaseTail := hp0 ▸ hp
    exact (by native_decide : (0 : Fin 24) ∉ M24BaseTail) this
  have hne1 : σ p ≠ 1 := by
    intro h
    have hp1 : p = 1 := σ.injective (by rw [h, h1])
    have : (1 : Fin 24) ∈ M24BaseTail := hp1 ▸ hp
    exact (by native_decide : (1 : Fin 24) ∉ M24BaseTail) this
  have hne2 : σ p ≠ 2 := by
    intro h
    have hp2 : p = 2 := σ.injective (by rw [h, h2])
    have : (2 : Fin 24) ∈ M24BaseTail := hp2 ▸ hp
    exact (by native_decide : (2 : Fin 24) ∉ M24BaseTail) this
  have hne3 : σ p ≠ 3 := by
    intro h
    have hp3 : p = 3 := σ.injective (by rw [h, h3])
    have : (3 : Fin 24) ∈ M24BaseTail := hp3 ▸ hp
    exact (by native_decide : (3 : Fin 24) ∉ M24BaseTail) this
  have hne4 : σ p ≠ 4 := by
    intro h
    have hp4 : p = 4 := σ.injective (by rw [h, h4])
    have : (4 : Fin 24) ∈ M24BaseTail := hp4 ▸ hp
    exact (by native_decide : (4 : Fin 24) ∉ M24BaseTail) this
  exact M24WittSupport_mem_baseTail_of_mem_not_seed
    (σ p) hmem hne0 hne1 hne2 hne3 hne4

theorem M24WittOrbitStabilizer_fix_seed5_preserves_base_tail
    (σ : ConcretePerm 24)
    (hσ : rightActImage σ M24WittOrbit = M24WittOrbit)
    (h0 : σ (0 : Fin 24) = 0)
    (h1 : σ (1 : Fin 24) = 1)
    (h2 : σ (2 : Fin 24) = 2)
    (h3 : σ (3 : Fin 24) = 3)
    (h4 : σ (4 : Fin 24) = 4) :
    ∀ p : Fin 24, p ∈ M24BaseTail → σ p ∈ M24BaseTail := by
  have hbase_mem :
      M24_Witt_candidate_base.rightAct σ ∈ M24WittOrbit := by
    rw [← hσ]
    exact Finset.mem_image.mpr
      ⟨M24_Witt_candidate_base, M24_Witt_candidate_base_mem, rfl⟩
  have hbase :
      M24_Witt_candidate_base.rightAct σ = M24_Witt_candidate_base :=
    M24WittOrbit_seed5_unique
      (M24_Witt_candidate_base.rightAct σ)
      hbase_mem
      (M24_Witt_candidate_base_rightAct_seed5_subset σ h0 h1 h2 h3 h4)
  exact M24_fix_seed5_maps_base_tail σ h0 h1 h2 h3 h4 hbase

theorem M24Tuple5_distinct_of_perm (σ : ConcretePerm 24) :
    (M24Tuple5.ofPerm σ).distinct := by
  unfold M24Tuple5.distinct M24Tuple5.ofPerm
  constructor
  · intro h
    have h01 : (0 : Fin 24) = 1 := σ.injective h
    exact (by native_decide : (0 : Fin 24) ≠ 1) h01
  constructor
  · intro h
    have h02 : (0 : Fin 24) = 2 := σ.injective h
    exact (by native_decide : (0 : Fin 24) ≠ 2) h02
  constructor
  · intro h
    have h03 : (0 : Fin 24) = 3 := σ.injective h
    exact (by native_decide : (0 : Fin 24) ≠ 3) h03
  constructor
  · intro h
    have h04 : (0 : Fin 24) = 4 := σ.injective h
    exact (by native_decide : (0 : Fin 24) ≠ 4) h04
  constructor
  · intro h
    have h12 : (1 : Fin 24) = 2 := σ.injective h
    exact (by native_decide : (1 : Fin 24) ≠ 2) h12
  constructor
  · intro h
    have h13 : (1 : Fin 24) = 3 := σ.injective h
    exact (by native_decide : (1 : Fin 24) ≠ 3) h13
  constructor
  · intro h
    have h14 : (1 : Fin 24) = 4 := σ.injective h
    exact (by native_decide : (1 : Fin 24) ≠ 4) h14
  constructor
  · intro h
    have h23 : (2 : Fin 24) = 3 := σ.injective h
    exact (by native_decide : (2 : Fin 24) ≠ 3) h23
  constructor
  · intro h
    have h24 : (2 : Fin 24) = 4 := σ.injective h
    exact (by native_decide : (2 : Fin 24) ≠ 4) h24
  · intro h
    have h34 : (3 : Fin 24) = 4 := σ.injective h
    exact (by native_decide : (3 : Fin 24) ≠ 4) h34

def M24StabilizerTuple :
    M24WittOrbitStabilizer → {t : M24Tuple5 // t.distinct} :=
  fun σ => ⟨M24Tuple5.ofPerm σ.1, M24Tuple5_distinct_of_perm σ.1⟩

/--
The fiber of the stabilizer action over an ordered seed image.  Bounding every
such fiber by `48` is exactly the missing finite certificate for the requested
`244823040` ambient-stabilizer bound.
-/
def M24StabilizerFiber (t : {t : M24Tuple5 // t.distinct}) : Type :=
  {σ : M24WittOrbitStabilizer // M24StabilizerTuple σ = t}

noncomputable instance (t : {t : M24Tuple5 // t.distinct}) :
    Fintype (M24StabilizerFiber t) := by
  classical
  exact Subtype.fintype _

/-- The disjoint union of all ordered-tuple fibers. -/
def M24StabilizerFiberTag : Type :=
  Σ t : {t : M24Tuple5 // t.distinct}, M24StabilizerFiber t

noncomputable instance : Fintype M24StabilizerFiberTag := by
  classical
  unfold M24StabilizerFiberTag
  infer_instance

def M24StabilizerFiberTag.ofStabilizer
    (σ : M24WittOrbitStabilizer) : M24StabilizerFiberTag :=
  ⟨M24StabilizerTuple σ, ⟨σ, rfl⟩⟩

def M24StabilizerFiberTag.toStabilizer
    (u : M24StabilizerFiberTag) : M24WittOrbitStabilizer :=
  u.2.1

theorem M24StabilizerFiberTag_ofStabilizer_injective :
    Function.Injective M24StabilizerFiberTag.ofStabilizer := by
  intro σ τ h
  have h' := congrArg M24StabilizerFiberTag.toStabilizer h
  simpa [M24StabilizerFiberTag.ofStabilizer,
    M24StabilizerFiberTag.toStabilizer] using h'

private def M24Tuple5.get (t : M24Tuple5) (i : Fin 5) : Fin 24 :=
  if i = 0 then t.a else
    if i = 1 then t.b else
      if i = 2 then t.c else
        if i = 3 then t.d else t.e

private def M24Tuple5.toEmbedding
    (t : {t : M24Tuple5 // t.distinct}) : Fin 5 ↪ Fin 24 where
  toFun := M24Tuple5.get t.1
  inj' := by
    intro i j h
    rcases t.2 with ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
    fin_cases i <;> fin_cases j <;>
      simp [M24Tuple5.get] at h ⊢
    all_goals
      first
      | exact hab h
      | exact hab h.symm
      | exact hac h
      | exact hac h.symm
      | exact had h
      | exact had h.symm
      | exact hae h
      | exact hae h.symm
      | exact hbc h
      | exact hbc h.symm
      | exact hbd h
      | exact hbd h.symm
      | exact hbe h
      | exact hbe h.symm
      | exact hcd h
      | exact hcd h.symm
      | exact hce h
      | exact hce h.symm
      | exact hde h
      | exact hde h.symm

private def M24Embedding.toTuple
    (f : Fin 5 ↪ Fin 24) : {t : M24Tuple5 // t.distinct} :=
  ⟨⟨f 0, f 1, f 2, f 3, f 4⟩, by
    unfold M24Tuple5.distinct
    constructor
    · intro h
      exact (by native_decide : (0 : Fin 5) ≠ 1) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (0 : Fin 5) ≠ 2) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (0 : Fin 5) ≠ 3) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (0 : Fin 5) ≠ 4) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (1 : Fin 5) ≠ 2) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (1 : Fin 5) ≠ 3) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (1 : Fin 5) ≠ 4) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (2 : Fin 5) ≠ 3) (f.injective h)
    constructor
    · intro h
      exact (by native_decide : (2 : Fin 5) ≠ 4) (f.injective h)
    · intro h
      exact (by native_decide : (3 : Fin 5) ≠ 4) (f.injective h)⟩

private def M24Tuple5DistinctEquivEmbedding :
    {t : M24Tuple5 // t.distinct} ≃ (Fin 5 ↪ Fin 24) where
  toFun := M24Tuple5.toEmbedding
  invFun := M24Embedding.toTuple
  left_inv := by
    intro t
    apply Subtype.ext
    cases t with
    | mk t ht =>
      cases t
      simp [M24Tuple5.toEmbedding, M24Embedding.toTuple, M24Tuple5.get]
  right_inv := by
    intro f
    ext i
    fin_cases i <;>
      simp [M24Tuple5.toEmbedding, M24Embedding.toTuple, M24Tuple5.get]

theorem M24Tuple5_distinct_card :
    Fintype.card {t : M24Tuple5 // t.distinct} = 5100480 := by
  rw [Fintype.card_congr M24Tuple5DistinctEquivEmbedding]
  rw [Fintype.card_embedding_eq]
  native_decide

theorem M24StabilizerFiberTag_card_le_244823040_of_fiber_bound
    (hfiber : ∀ t : {t : M24Tuple5 // t.distinct},
      Fintype.card (M24StabilizerFiber t) ≤ 48) :
    Fintype.card M24StabilizerFiberTag ≤ 244823040 := by
  unfold M24StabilizerFiberTag
  rw [Fintype.card_sigma]
  calc
    (Finset.univ.sum fun t : {t : M24Tuple5 // t.distinct} =>
        Fintype.card (M24StabilizerFiber t))
        ≤ Finset.univ.sum fun _ : {t : M24Tuple5 // t.distinct} => 48 := by
          exact Finset.sum_le_sum (fun t _ht => hfiber t)
    _ = Fintype.card {t : M24Tuple5 // t.distinct} * 48 := by
          rw [Finset.sum_const_nat]
          rw [Finset.card_univ]
          intro _ _
          rfl
    _ = 244823040 := by
          rw [M24Tuple5_distinct_card]

theorem M24WittOrbitStabilizer_card_le_244823040_of_fiber_bound
    (hfiber : ∀ t : {t : M24Tuple5 // t.distinct},
      Fintype.card (M24StabilizerFiber t) ≤ 48) :
    Fintype.card M24WittOrbitStabilizer ≤ 244823040 := by
  have hle :
      Fintype.card M24WittOrbitStabilizer ≤
        Fintype.card M24StabilizerFiberTag :=
    Fintype.card_le_of_injective
      M24StabilizerFiberTag.ofStabilizer
      M24StabilizerFiberTag_ofStabilizer_injective
  exact hle.trans
    (M24StabilizerFiberTag_card_le_244823040_of_fiber_bound hfiber)

/-- The requested unconditional card-bound target, recorded but not asserted. -/
def M24WittOrbitStabilizer_card_le_244823040_statement : Prop :=
  Fintype.card M24WittOrbitStabilizer ≤ 244823040

/--
The missing finite certificate behind
`M24WittOrbitStabilizer_card_le_244823040_of_fiber_bound`.
-/
def M24StabilizerFiber_card_le_48_statement : Prop :=
  ∀ t : {t : M24Tuple5 // t.distinct},
    Fintype.card (M24StabilizerFiber t) ≤ 48

end PermGroupBoolean.Q2nono

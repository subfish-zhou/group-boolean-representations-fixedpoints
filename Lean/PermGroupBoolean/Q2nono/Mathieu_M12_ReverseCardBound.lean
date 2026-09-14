import PermGroupBoolean.Q2nono.Mathieu_M12_ReverseSetup

/-!
# Upper bound for the `M_12` Witt-block stabilizer

The stabilizer of the listed Witt blocks acts faithfully on the ordered images
of `(0,1,2,3,4)`.  The key point is a small finite audit on the six points
outside the base block after the Steiner uniqueness has forced the sixth
base-block point `6`.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

instance : DecidablePred M12Tuple5.distinct := by
  intro t
  unfold M12Tuple5.distinct
  infer_instance

noncomputable instance : Fintype {t : M12Tuple5 // t.distinct} := by
  classical
  exact Subtype.fintype _

noncomputable instance : Fintype M12WittOrbitStabilizer := by
  classical
  exact Subtype.fintype (fun σ : S12Perm => σ ∈ M12WittOrbitStabilizer)

theorem M12PermMapsWittBlocks_of_stabilizes {σ : S12Perm}
    (hσ : rightActImage σ M12WittOrbit = M12WittOrbit) :
    M12PermMapsWittBlocks σ = true := by
  unfold M12PermMapsWittBlocks
  apply List.all_eq_true.mpr
  intro m hm
  apply decide_eq_true
  have hx : maskSeq (n := 12) m ∈ M12WittOrbit := by
    change
      maskSeq (n := 12) m ∈
        (M12WittOrbitMasks.map (fun m => maskSeq (n := 12) m)).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩)
  rw [← hσ]
  exact Finset.mem_image.mpr ⟨maskSeq (n := 12) m, hx, rfl⟩

theorem M12WittOrbit_seed5_unique (x : BoolSeq 12) :
    x ∈ M12WittOrbit → M12Seed5 ⊆ x.lambda →
      x = M12_Witt_candidate_base := by
  native_decide +revert

theorem M12_Witt_candidate_base_rightAct_seed5_subset (σ : S12Perm)
    (h0 : σ (0 : Fin 12) = 0)
    (h1 : σ (1 : Fin 12) = 1)
    (h2 : σ (2 : Fin 12) = 2)
    (h3 : σ (3 : Fin 12) = 3)
    (h4 : σ (4 : Fin 12) = 4) :
    M12Seed5 ⊆ (M12_Witt_candidate_base.rightAct σ).lambda := by
  intro i hi
  fin_cases i <;> simp [M12Seed5] at hi ⊢
  · rw [h0]; native_decide
  · rw [h1]; native_decide
  · rw [h2]; native_decide
  · rw [h3]; native_decide
  · rw [h4]; native_decide

theorem M12WittSupport_eq_six_of_mem_not_seed (p : Fin 12) :
    p ∈ M12WittSupport →
      p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 3 → p ≠ 4 → p = 6 := by
  native_decide +revert

theorem M12_fix_seed5_fixes_six (σ : S12Perm)
    (h0 : σ (0 : Fin 12) = 0)
    (h1 : σ (1 : Fin 12) = 1)
    (h2 : σ (2 : Fin 12) = 2)
    (h3 : σ (3 : Fin 12) = 3)
    (h4 : σ (4 : Fin 12) = 4)
    (hbase : M12_Witt_candidate_base.rightAct σ = M12_Witt_candidate_base) :
    σ (6 : Fin 12) = 6 := by
  have hmem : σ (6 : Fin 12) ∈ M12WittSupport := by
    rw [← M12_Witt_candidate_base_support]
    rw [BoolSeq.mem_lambda]
    have h := congrFun hbase (6 : Fin 12)
    change
      M12_Witt_candidate_base (σ (6 : Fin 12)) =
        M12_Witt_candidate_base (6 : Fin 12) at h
    rw [h]
    native_decide
  have hne0 : σ (6 : Fin 12) ≠ 0 := by
    intro h
    have h60 : (6 : Fin 12) = 0 := σ.injective (by rw [h, h0])
    exact (by native_decide : (6 : Fin 12) ≠ 0) h60
  have hne1 : σ (6 : Fin 12) ≠ 1 := by
    intro h
    have h61 : (6 : Fin 12) = 1 := σ.injective (by rw [h, h1])
    exact (by native_decide : (6 : Fin 12) ≠ 1) h61
  have hne2 : σ (6 : Fin 12) ≠ 2 := by
    intro h
    have h62 : (6 : Fin 12) = 2 := σ.injective (by rw [h, h2])
    exact (by native_decide : (6 : Fin 12) ≠ 2) h62
  have hne3 : σ (6 : Fin 12) ≠ 3 := by
    intro h
    have h63 : (6 : Fin 12) = 3 := σ.injective (by rw [h, h3])
    exact (by native_decide : (6 : Fin 12) ≠ 3) h63
  have hne4 : σ (6 : Fin 12) ≠ 4 := by
    intro h
    have h64 : (6 : Fin 12) = 4 := σ.injective (by rw [h, h4])
    exact (by native_decide : (6 : Fin 12) ≠ 4) h64
  exact
    M12WittSupport_eq_six_of_mem_not_seed
      (σ 6) hmem hne0 hne1 hne2 hne3 hne4

theorem M12Outside_fixed_of_not_mem (σ : S12Perm)
    (h0 : σ (0 : Fin 12) = 0)
    (h1 : σ (1 : Fin 12) = 1)
    (h2 : σ (2 : Fin 12) = 2)
    (h3 : σ (3 : Fin 12) = 3)
    (h4 : σ (4 : Fin 12) = 4)
    (h6 : σ (6 : Fin 12) = 6) :
    ∀ x : Fin 12, x ∉ M12OutsideSet → σ x = x := by
  intro x hx
  fin_cases x <;> simp [M12OutsideSet] at hx ⊢
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h6

theorem M12_perm_maps_finset_iff_of_fixes_compl {α : Type} [DecidableEq α]
    (S : Finset α) (σ : Equiv.Perm α)
    (hfix : ∀ x : α, x ∉ S → σ x = x) :
    ∀ x : α, σ x ∈ S ↔ x ∈ S := by
  intro x
  constructor
  · intro hxσ
    by_contra hx
    have hσx : σ x = x := hfix x hx
    exact hx (hσx ▸ hxσ)
  · intro hx
    by_contra hxσ
    have hfixσx : σ (σ x) = σ x := hfix (σ x) hxσ
    have hσx : σ x = x := σ.injective hfixσx
    exact hxσ (by simpa [hσx] using hx)

theorem M12Outside_subtype_stabilizer_eq_one :
    ∀ ρ : Equiv.Perm {i : Fin 12 // i ∈ M12OutsideSet},
      M12PermMapsWittBlocks (M12ExtendOutside ρ) = true →
        ρ = 1 := by
  native_decide +revert

theorem M12WittOrbitStabilizer_fix_seed5_eq_one (σ : S12Perm)
    (hσ : rightActImage σ M12WittOrbit = M12WittOrbit)
    (h0 : σ (0 : Fin 12) = 0)
    (h1 : σ (1 : Fin 12) = 1)
    (h2 : σ (2 : Fin 12) = 2)
    (h3 : σ (3 : Fin 12) = 3)
    (h4 : σ (4 : Fin 12) = 4) :
    σ = 1 := by
  have hbase_mem :
      M12_Witt_candidate_base.rightAct σ ∈ M12WittOrbit := by
    rw [← hσ]
    exact Finset.mem_image.mpr
      ⟨M12_Witt_candidate_base, M12_Witt_candidate_base_mem, rfl⟩
  have hbase :
      M12_Witt_candidate_base.rightAct σ = M12_Witt_candidate_base :=
    M12WittOrbit_seed5_unique
      (M12_Witt_candidate_base.rightAct σ)
      hbase_mem
      (M12_Witt_candidate_base_rightAct_seed5_subset σ h0 h1 h2 h3 h4)
  have h6 : σ (6 : Fin 12) = 6 :=
    M12_fix_seed5_fixes_six σ h0 h1 h2 h3 h4 hbase
  have hfixOutsideCompl :
      ∀ x : Fin 12, x ∉ M12OutsideSet → σ x = x :=
    M12Outside_fixed_of_not_mem σ h0 h1 h2 h3 h4 h6
  have hiff :
      ∀ x : Fin 12, σ x ∈ M12OutsideSet ↔ x ∈ M12OutsideSet :=
    M12_perm_maps_finset_iff_of_fixes_compl
      M12OutsideSet σ hfixOutsideCompl
  let ρ : Equiv.Perm {i : Fin 12 // i ∈ M12OutsideSet} :=
    σ.subtypePerm hiff
  have hmoveOutside :
      ∀ x : Fin 12, σ x ≠ x → x ∈ M12OutsideSet := by
    intro x hxmove
    by_contra hxnot
    exact hxmove (hfixOutsideCompl x hxnot)
  have hρ_ext : M12ExtendOutside ρ = σ := by
    change Equiv.Perm.ofSubtype (σ.subtypePerm hiff) = σ
    exact Equiv.Perm.ofSubtype_subtypePerm hiff hmoveOutside
  have hmaps : M12PermMapsWittBlocks (M12ExtendOutside ρ) = true := by
    rw [hρ_ext]
    exact M12PermMapsWittBlocks_of_stabilizes hσ
  have hρ : ρ = 1 :=
    M12Outside_subtype_stabilizer_eq_one ρ hmaps
  rw [← hρ_ext, hρ]
  simp [M12ExtendOutside]

theorem M12Tuple5_distinct_of_perm (σ : S12Perm) :
    (M12Tuple5.ofPerm σ).distinct := by
  unfold M12Tuple5.distinct M12Tuple5.ofPerm
  constructor
  · intro h
    have h01 : (0 : Fin 12) = 1 := σ.injective h
    exact (by native_decide : (0 : Fin 12) ≠ 1) h01
  constructor
  · intro h
    have h02 : (0 : Fin 12) = 2 := σ.injective h
    exact (by native_decide : (0 : Fin 12) ≠ 2) h02
  constructor
  · intro h
    have h03 : (0 : Fin 12) = 3 := σ.injective h
    exact (by native_decide : (0 : Fin 12) ≠ 3) h03
  constructor
  · intro h
    have h04 : (0 : Fin 12) = 4 := σ.injective h
    exact (by native_decide : (0 : Fin 12) ≠ 4) h04
  constructor
  · intro h
    have h12 : (1 : Fin 12) = 2 := σ.injective h
    exact (by native_decide : (1 : Fin 12) ≠ 2) h12
  constructor
  · intro h
    have h13 : (1 : Fin 12) = 3 := σ.injective h
    exact (by native_decide : (1 : Fin 12) ≠ 3) h13
  constructor
  · intro h
    have h14 : (1 : Fin 12) = 4 := σ.injective h
    exact (by native_decide : (1 : Fin 12) ≠ 4) h14
  constructor
  · intro h
    have h23 : (2 : Fin 12) = 3 := σ.injective h
    exact (by native_decide : (2 : Fin 12) ≠ 3) h23
  constructor
  · intro h
    have h24 : (2 : Fin 12) = 4 := σ.injective h
    exact (by native_decide : (2 : Fin 12) ≠ 4) h24
  · intro h
    have h34 : (3 : Fin 12) = 4 := σ.injective h
    exact (by native_decide : (3 : Fin 12) ≠ 4) h34

def M12StabilizerTuple :
    M12WittOrbitStabilizer → {t : M12Tuple5 // t.distinct} :=
  fun σ => ⟨M12Tuple5.ofPerm σ.1, M12Tuple5_distinct_of_perm σ.1⟩

theorem M12StabilizerTuple_injective :
    Function.Injective M12StabilizerTuple := by
  intro σ τ htuple
  have htuple' : M12Tuple5.ofPerm σ.1 = M12Tuple5.ofPerm τ.1 :=
    Subtype.mk.inj htuple
  have h0eq : σ.1 (0 : Fin 12) = τ.1 (0 : Fin 12) :=
    congrArg M12Tuple5.a htuple'
  have h1eq : σ.1 (1 : Fin 12) = τ.1 (1 : Fin 12) :=
    congrArg M12Tuple5.b htuple'
  have h2eq : σ.1 (2 : Fin 12) = τ.1 (2 : Fin 12) :=
    congrArg M12Tuple5.c htuple'
  have h3eq : σ.1 (3 : Fin 12) = τ.1 (3 : Fin 12) :=
    congrArg M12Tuple5.d htuple'
  have h4eq : σ.1 (4 : Fin 12) = τ.1 (4 : Fin 12) :=
    congrArg M12Tuple5.e htuple'
  have hδstab :
      rightActImage (τ.1⁻¹ * σ.1) M12WittOrbit = M12WittOrbit := by
    change τ.1⁻¹ * σ.1 ∈ M12WittOrbitStabilizer
    exact M12WittOrbitStabilizer.mul_mem
      (M12WittOrbitStabilizer.inv_mem τ.2) σ.2
  have hδ0 : (τ.1⁻¹ * σ.1) (0 : Fin 12) = 0 := by
    rw [Equiv.Perm.mul_apply, h0eq]
    simp
  have hδ1 : (τ.1⁻¹ * σ.1) (1 : Fin 12) = 1 := by
    rw [Equiv.Perm.mul_apply, h1eq]
    simp
  have hδ2 : (τ.1⁻¹ * σ.1) (2 : Fin 12) = 2 := by
    rw [Equiv.Perm.mul_apply, h2eq]
    simp
  have hδ3 : (τ.1⁻¹ * σ.1) (3 : Fin 12) = 3 := by
    rw [Equiv.Perm.mul_apply, h3eq]
    simp
  have hδ4 : (τ.1⁻¹ * σ.1) (4 : Fin 12) = 4 := by
    rw [Equiv.Perm.mul_apply, h4eq]
    simp
  have hδ :
      τ.1⁻¹ * σ.1 = 1 :=
    M12WittOrbitStabilizer_fix_seed5_eq_one
      (τ.1⁻¹ * σ.1) hδstab hδ0 hδ1 hδ2 hδ3 hδ4
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have hi := congrArg (fun f : S12Perm => f i) hδ
  change (τ.1⁻¹ * σ.1) i = i at hi
  rw [Equiv.Perm.mul_apply] at hi
  simpa [Equiv.apply_symm_apply] using congrArg τ.1 hi

theorem M12Tuple5_distinct_card :
    Fintype.card {t : M12Tuple5 // t.distinct} = 95040 := by
  rw [Fintype.card_subtype]
  native_decide

theorem M12WittOrbitStabilizer_card_le_95040 :
    Fintype.card M12WittOrbitStabilizer ≤ 95040 := by
  have hle :
      Fintype.card M12WittOrbitStabilizer ≤
        Fintype.card {t : M12Tuple5 // t.distinct} :=
    Fintype.card_le_of_injective
      M12StabilizerTuple M12StabilizerTuple_injective
  simpa [M12Tuple5_distinct_card] using hle

end PermGroupBoolean.Q2nono

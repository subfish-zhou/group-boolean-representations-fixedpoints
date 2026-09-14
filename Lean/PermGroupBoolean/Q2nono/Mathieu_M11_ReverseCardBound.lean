import PermGroupBoolean.Q2nono.Mathieu_M11_ReverseSetup

/-!
# Upper bound for the `M_11` Witt-block stabilizer

The stabilizer of the listed Witt blocks acts faithfully on the ordered images
of `(0,1,2,3)`.  The key point is a small finite audit on the six points outside
the base block after the Steiner uniqueness has forced the fifth base-block
point `9`.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

instance : DecidablePred M11Tuple4.distinct := by
  intro t
  unfold M11Tuple4.distinct
  infer_instance

noncomputable instance : Fintype {t : M11Tuple4 // t.distinct} := by
  classical
  exact Subtype.fintype _

noncomputable instance : Fintype M11WittOrbitStabilizer := by
  classical
  exact Subtype.fintype (fun σ : S11Perm => σ ∈ M11WittOrbitStabilizer)

theorem M11PermMapsWittBlocks_of_stabilizes {σ : S11Perm}
    (hσ : rightActImage σ M11WittOrbit = M11WittOrbit) :
    M11PermMapsWittBlocks σ = true := by
  unfold M11PermMapsWittBlocks
  apply List.all_eq_true.mpr
  intro m hm
  apply decide_eq_true
  have hx : maskSeq (n := 11) m ∈ M11WittOrbit := by
    change
      maskSeq (n := 11) m ∈
        (M11WittOrbitMasks.map (fun m => maskSeq (n := 11) m)).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩)
  rw [← hσ]
  exact Finset.mem_image.mpr ⟨maskSeq (n := 11) m, hx, rfl⟩

theorem M11WittOrbit_seed4_unique (x : BoolSeq 11) :
    x ∈ M11WittOrbit → M11Seed4 ⊆ x.lambda →
      x = M11_Witt_candidate_base := by
  native_decide +revert

theorem M11_Witt_candidate_base_rightAct_seed4_subset (σ : S11Perm)
    (h0 : σ (0 : Fin 11) = 0)
    (h1 : σ (1 : Fin 11) = 1)
    (h2 : σ (2 : Fin 11) = 2)
    (h3 : σ (3 : Fin 11) = 3) :
    M11Seed4 ⊆ (M11_Witt_candidate_base.rightAct σ).lambda := by
  intro i hi
  fin_cases i <;> simp [M11Seed4] at hi ⊢
  · rw [h0]; native_decide
  · rw [h1]; native_decide
  · rw [h2]; native_decide
  · rw [h3]; native_decide

theorem M11WittSupport_eq_nine_of_mem_not_seed (p : Fin 11) :
    p ∈ M11WittSupport → p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 3 → p = 9 := by
  native_decide +revert

theorem M11_fix_seed4_fixes_nine (σ : S11Perm)
    (h0 : σ (0 : Fin 11) = 0)
    (h1 : σ (1 : Fin 11) = 1)
    (h2 : σ (2 : Fin 11) = 2)
    (h3 : σ (3 : Fin 11) = 3)
    (hbase : M11_Witt_candidate_base.rightAct σ = M11_Witt_candidate_base) :
    σ (9 : Fin 11) = 9 := by
  have hmem : σ (9 : Fin 11) ∈ M11WittSupport := by
    rw [← M11_Witt_candidate_base_support]
    rw [BoolSeq.mem_lambda]
    have h := congrFun hbase (9 : Fin 11)
    change
      M11_Witt_candidate_base (σ (9 : Fin 11)) =
        M11_Witt_candidate_base (9 : Fin 11) at h
    rw [h]
    native_decide
  have hne0 : σ (9 : Fin 11) ≠ 0 := by
    intro h
    have h90 : (9 : Fin 11) = 0 := σ.injective (by rw [h, h0])
    exact (by native_decide : (9 : Fin 11) ≠ 0) h90
  have hne1 : σ (9 : Fin 11) ≠ 1 := by
    intro h
    have h91 : (9 : Fin 11) = 1 := σ.injective (by rw [h, h1])
    exact (by native_decide : (9 : Fin 11) ≠ 1) h91
  have hne2 : σ (9 : Fin 11) ≠ 2 := by
    intro h
    have h92 : (9 : Fin 11) = 2 := σ.injective (by rw [h, h2])
    exact (by native_decide : (9 : Fin 11) ≠ 2) h92
  have hne3 : σ (9 : Fin 11) ≠ 3 := by
    intro h
    have h93 : (9 : Fin 11) = 3 := σ.injective (by rw [h, h3])
    exact (by native_decide : (9 : Fin 11) ≠ 3) h93
  exact
    M11WittSupport_eq_nine_of_mem_not_seed
      (σ 9) hmem hne0 hne1 hne2 hne3

theorem M11Outside_fixed_of_not_mem (σ : S11Perm)
    (h0 : σ (0 : Fin 11) = 0)
    (h1 : σ (1 : Fin 11) = 1)
    (h2 : σ (2 : Fin 11) = 2)
    (h3 : σ (3 : Fin 11) = 3)
    (h9 : σ (9 : Fin 11) = 9) :
    ∀ x : Fin 11, x ∉ M11OutsideSet → σ x = x := by
  intro x hx
  fin_cases x <;> simp [M11OutsideSet] at hx ⊢
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h9

theorem perm_maps_finset_iff_of_fixes_compl {α : Type} [DecidableEq α]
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

theorem M11Outside_subtype_stabilizer_eq_one :
    ∀ ρ : Equiv.Perm {i : Fin 11 // i ∈ M11OutsideSet},
      M11PermMapsWittBlocks (M11ExtendOutside ρ) = true →
        ρ = 1 := by
  native_decide +revert

theorem M11WittOrbitStabilizer_fix_seed4_eq_one (σ : S11Perm)
    (hσ : rightActImage σ M11WittOrbit = M11WittOrbit)
    (h0 : σ (0 : Fin 11) = 0)
    (h1 : σ (1 : Fin 11) = 1)
    (h2 : σ (2 : Fin 11) = 2)
    (h3 : σ (3 : Fin 11) = 3) :
    σ = 1 := by
  have hbase_mem :
      M11_Witt_candidate_base.rightAct σ ∈ M11WittOrbit := by
    rw [← hσ]
    exact Finset.mem_image.mpr
      ⟨M11_Witt_candidate_base, M11_Witt_candidate_base_mem, rfl⟩
  have hbase :
      M11_Witt_candidate_base.rightAct σ = M11_Witt_candidate_base :=
    M11WittOrbit_seed4_unique
      (M11_Witt_candidate_base.rightAct σ)
      hbase_mem
      (M11_Witt_candidate_base_rightAct_seed4_subset σ h0 h1 h2 h3)
  have h9 : σ (9 : Fin 11) = 9 :=
    M11_fix_seed4_fixes_nine σ h0 h1 h2 h3 hbase
  have hfixOutsideCompl :
      ∀ x : Fin 11, x ∉ M11OutsideSet → σ x = x :=
    M11Outside_fixed_of_not_mem σ h0 h1 h2 h3 h9
  have hiff :
      ∀ x : Fin 11, σ x ∈ M11OutsideSet ↔ x ∈ M11OutsideSet :=
    perm_maps_finset_iff_of_fixes_compl M11OutsideSet σ hfixOutsideCompl
  let ρ : Equiv.Perm {i : Fin 11 // i ∈ M11OutsideSet} :=
    σ.subtypePerm hiff
  have hmoveOutside :
      ∀ x : Fin 11, σ x ≠ x → x ∈ M11OutsideSet := by
    intro x hxmove
    by_contra hxnot
    exact hxmove (hfixOutsideCompl x hxnot)
  have hρ_ext : M11ExtendOutside ρ = σ := by
    change Equiv.Perm.ofSubtype (σ.subtypePerm hiff) = σ
    exact Equiv.Perm.ofSubtype_subtypePerm hiff hmoveOutside
  have hmaps : M11PermMapsWittBlocks (M11ExtendOutside ρ) = true := by
    rw [hρ_ext]
    exact M11PermMapsWittBlocks_of_stabilizes hσ
  have hρ : ρ = 1 :=
    M11Outside_subtype_stabilizer_eq_one ρ hmaps
  rw [← hρ_ext, hρ]
  simp [M11ExtendOutside]

theorem M11Tuple4_distinct_of_perm (σ : S11Perm) :
    (M11Tuple4.ofPerm σ).distinct := by
  unfold M11Tuple4.distinct M11Tuple4.ofPerm
  constructor
  · intro h
    have h01 : (0 : Fin 11) = 1 := σ.injective h
    exact (by native_decide : (0 : Fin 11) ≠ 1) h01
  constructor
  · intro h
    have h02 : (0 : Fin 11) = 2 := σ.injective h
    exact (by native_decide : (0 : Fin 11) ≠ 2) h02
  constructor
  · intro h
    have h03 : (0 : Fin 11) = 3 := σ.injective h
    exact (by native_decide : (0 : Fin 11) ≠ 3) h03
  constructor
  · intro h
    have h12 : (1 : Fin 11) = 2 := σ.injective h
    exact (by native_decide : (1 : Fin 11) ≠ 2) h12
  constructor
  · intro h
    have h13 : (1 : Fin 11) = 3 := σ.injective h
    exact (by native_decide : (1 : Fin 11) ≠ 3) h13
  · intro h
    have h23 : (2 : Fin 11) = 3 := σ.injective h
    exact (by native_decide : (2 : Fin 11) ≠ 3) h23

def M11StabilizerTuple :
    M11WittOrbitStabilizer → {t : M11Tuple4 // t.distinct} :=
  fun σ => ⟨M11Tuple4.ofPerm σ.1, M11Tuple4_distinct_of_perm σ.1⟩

theorem M11StabilizerTuple_injective :
    Function.Injective M11StabilizerTuple := by
  intro σ τ htuple
  have htuple' : M11Tuple4.ofPerm σ.1 = M11Tuple4.ofPerm τ.1 :=
    Subtype.mk.inj htuple
  have h0eq : σ.1 (0 : Fin 11) = τ.1 (0 : Fin 11) :=
    congrArg M11Tuple4.a htuple'
  have h1eq : σ.1 (1 : Fin 11) = τ.1 (1 : Fin 11) :=
    congrArg M11Tuple4.b htuple'
  have h2eq : σ.1 (2 : Fin 11) = τ.1 (2 : Fin 11) :=
    congrArg M11Tuple4.c htuple'
  have h3eq : σ.1 (3 : Fin 11) = τ.1 (3 : Fin 11) :=
    congrArg M11Tuple4.d htuple'
  have hδstab :
      rightActImage (τ.1⁻¹ * σ.1) M11WittOrbit = M11WittOrbit := by
    change τ.1⁻¹ * σ.1 ∈ M11WittOrbitStabilizer
    exact M11WittOrbitStabilizer.mul_mem
      (M11WittOrbitStabilizer.inv_mem τ.2) σ.2
  have hδ0 : (τ.1⁻¹ * σ.1) (0 : Fin 11) = 0 := by
    rw [Equiv.Perm.mul_apply, h0eq]
    simp
  have hδ1 : (τ.1⁻¹ * σ.1) (1 : Fin 11) = 1 := by
    rw [Equiv.Perm.mul_apply, h1eq]
    simp
  have hδ2 : (τ.1⁻¹ * σ.1) (2 : Fin 11) = 2 := by
    rw [Equiv.Perm.mul_apply, h2eq]
    simp
  have hδ3 : (τ.1⁻¹ * σ.1) (3 : Fin 11) = 3 := by
    rw [Equiv.Perm.mul_apply, h3eq]
    simp
  have hδ :
      τ.1⁻¹ * σ.1 = 1 :=
    M11WittOrbitStabilizer_fix_seed4_eq_one
      (τ.1⁻¹ * σ.1) hδstab hδ0 hδ1 hδ2 hδ3
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have hi := congrArg (fun f : S11Perm => f i) hδ
  change (τ.1⁻¹ * σ.1) i = i at hi
  rw [Equiv.Perm.mul_apply] at hi
  simpa [Equiv.apply_symm_apply] using congrArg τ.1 hi

theorem M11Tuple4_distinct_card :
    Fintype.card {t : M11Tuple4 // t.distinct} = 7920 := by
  rw [Fintype.card_subtype]
  native_decide

theorem M11WittOrbitStabilizer_card_le_7920 :
    Fintype.card M11WittOrbitStabilizer ≤ 7920 := by
  have hle :
      Fintype.card M11WittOrbitStabilizer ≤
        Fintype.card {t : M11Tuple4 // t.distinct} :=
    Fintype.card_le_of_injective
      M11StabilizerTuple M11StabilizerTuple_injective
  simpa [M11Tuple4_distinct_card] using hle

end PermGroupBoolean.Q2nono

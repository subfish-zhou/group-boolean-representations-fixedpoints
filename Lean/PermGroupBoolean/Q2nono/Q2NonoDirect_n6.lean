import PermGroupBoolean.Q2nono.Q2NonoDirect_n5_uncovered

/-!
# Direct n = 6 no-no surface

This file records the current finite `S₆` surface for the `Q2nono` direction.

It does not classify all 56 conjugacy classes of subgroups of `S₆`.  Instead,
it exposes the representatives that are already covered by the concrete
no-no library, structural closures, and finite non-representability audits:
padded cyclic, symmetric, dihedral, Frobenius, and diagonal atoms; small block
products; alternating point-stabilizer obstructions; the available degree-six
wreath atoms; `PSL(2,5)` on six points; natural `A₆`; and `S₆`.

The theorem
`Q2NonoConjecture_at_n_eq_6_for_library_conjugacy_representatives` is the
standard-cone contribution in this file.  The round-32a
`Q2NonoConjecture_at_n_eq_6_full` alias below covers all 56 representative
classes; arbitrary-subgroup coverage is isolated as the explicit conjugacy
coverage hypothesis
`Q2NonoConjecture_at_n_eq_6_true_full_of_conjugacy_covered`.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2
open BooleanQ2.StructuralProduct

abbrev S6Perm := Equiv.Perm (Fin 6)

namespace DirectN6

/-! ## Library-covered `S₆` representatives -/

def S6_C2_transposition_subgroup : Subgroup S6Perm :=
  C_2_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 4)))

theorem NoNoRepresentable_S6_C2_transposition :
    NoNoRepresentable S6_C2_transposition_subgroup :=
  NoNoRepresentable_pad C_2_subgroup NoNoRepresentable_C_2

def S6_C2_doubleTransposition_subgroup : Subgroup S6Perm :=
  DirectN4.S4_C2_doubleTransposition_subgroup.blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 2)))

theorem NoNoRepresentable_S6_C2_doubleTransposition :
    NoNoRepresentable S6_C2_doubleTransposition_subgroup :=
  NoNoRepresentable_pad DirectN4.S4_C2_doubleTransposition_subgroup
    DirectN4.NoNoRepresentable_S4_C2_doubleTransposition

def S6_C2_tripleTransposition_subgroup : Subgroup S6Perm :=
  (C_2_subgroup.blockDiag C_2_subgroup).blockDiag C_2_subgroup

theorem NoNoRepresentable_S6_C2_tripleTransposition :
    NoNoRepresentable S6_C2_tripleTransposition_subgroup :=
  NoNoRepresentable_product (C_2_subgroup.blockDiag C_2_subgroup) C_2_subgroup
    (NoNoRepresentable_product C_2_subgroup C_2_subgroup
      NoNoRepresentable_C_2 NoNoRepresentable_C_2)
    NoNoRepresentable_C_2

def S6_C2_doubleTransposition_times_C2_subgroup : Subgroup S6Perm :=
  DirectN4.S4_C2_doubleTransposition_subgroup.blockDiag C_2_subgroup

theorem NoNoRepresentable_S6_C2_doubleTransposition_times_C2 :
    NoNoRepresentable S6_C2_doubleTransposition_times_C2_subgroup :=
  NoNoRepresentable_product DirectN4.S4_C2_doubleTransposition_subgroup
    C_2_subgroup DirectN4.NoNoRepresentable_S4_C2_doubleTransposition
    NoNoRepresentable_C_2

def S6_C3_subgroup : Subgroup S6Perm :=
  C_3_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 3)))

theorem NoNoRepresentable_S6_C3 :
    NoNoRepresentable S6_C3_subgroup :=
  NoNoRepresentable_pad C_3_subgroup NoNoRepresentable_C_3

def S6_C3_times_C3_subgroup : Subgroup S6Perm :=
  C_3_subgroup.blockDiag C_3_subgroup

theorem NoNoRepresentable_S6_C3_times_C3 :
    NoNoRepresentable S6_C3_times_C3_subgroup :=
  NoNoRepresentable_product C_3_subgroup C_3_subgroup
    NoNoRepresentable_C_3 NoNoRepresentable_C_3

def S6_C3_times_S3_subgroup : Subgroup S6Perm :=
  C_3_subgroup.blockDiag (⊤ : Subgroup (Equiv.Perm (Fin 3)))

theorem NoNoRepresentable_S6_C3_times_S3 :
    NoNoRepresentable S6_C3_times_S3_subgroup :=
  NoNoRepresentable_product C_3_subgroup
    (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    NoNoRepresentable_C_3 NoNoRepresentable_S_3

def S6_C4_subgroup : Subgroup S6Perm :=
  C_4_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 2)))

theorem NoNoRepresentable_S6_C4 :
    NoNoRepresentable S6_C4_subgroup :=
  NoNoRepresentable_pad C_4_subgroup NoNoRepresentable_C_4

def S6_C4_times_C2_subgroup : Subgroup S6Perm :=
  C_4_subgroup.blockDiag C_2_subgroup

theorem NoNoRepresentable_S6_C4_times_C2 :
    NoNoRepresentable S6_C4_times_C2_subgroup :=
  NoNoRepresentable_product C_4_subgroup C_2_subgroup
    NoNoRepresentable_C_4 NoNoRepresentable_C_2

def S6_C5_subgroup : Subgroup S6Perm :=
  C_5_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S6_C5 :
    NoNoRepresentable S6_C5_subgroup :=
  NoNoRepresentable_pad C_5_subgroup NoNoRepresentable_C_5

def S6_C6_cycle_subgroup : Subgroup S6Perm :=
  C_6_subgroup

theorem NoNoRepresentable_S6_C6_cycle :
    NoNoRepresentable S6_C6_cycle_subgroup :=
  NoNoRepresentable_C_6

def S6_C6_three_two_subgroup : Subgroup S6Perm :=
  (C_3_subgroup.blockDiag C_2_subgroup).blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S6_C6_three_two :
    NoNoRepresentable S6_C6_three_two_subgroup :=
  NoNoRepresentable_pad (C_3_subgroup.blockDiag C_2_subgroup)
    (NoNoRepresentable_product C_3_subgroup C_2_subgroup
      NoNoRepresentable_C_3 NoNoRepresentable_C_2)

def S6_V4_product_subgroup : Subgroup S6Perm :=
  DirectN4.S4_V4_product_subgroup.blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 2)))

theorem NoNoRepresentable_S6_V4_product :
    NoNoRepresentable S6_V4_product_subgroup :=
  NoNoRepresentable_pad DirectN4.S4_V4_product_subgroup
    DirectN4.NoNoRepresentable_S4_V4_product

def S6_V4_normal_subgroup : Subgroup S6Perm :=
  DirectN4.S4_V4_normal_subgroup.blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 2)))

theorem NoNoRepresentable_S6_V4_normal :
    NoNoRepresentable S6_V4_normal_subgroup :=
  NoNoRepresentable_pad DirectN4.S4_V4_normal_subgroup
    DirectN4.NoNoRepresentable_S4_V4_normal

def S6_V4_normal_times_C2_subgroup : Subgroup S6Perm :=
  DirectN4.S4_V4_normal_subgroup.blockDiag C_2_subgroup

theorem NoNoRepresentable_S6_V4_normal_times_C2 :
    NoNoRepresentable S6_V4_normal_times_C2_subgroup :=
  NoNoRepresentable_product DirectN4.S4_V4_normal_subgroup C_2_subgroup
    DirectN4.NoNoRepresentable_S4_V4_normal NoNoRepresentable_C_2

def S6_C2_wr_S2_padded_subgroup : Subgroup S6Perm :=
  C2_wr_S2_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 2)))

theorem NoNoRepresentable_S6_C2_wr_S2_padded :
    NoNoRepresentable S6_C2_wr_S2_padded_subgroup :=
  NoNoRepresentable_pad C2_wr_S2_subgroup NoNoRepresentable_C2_wr_S2

def S6_S3_fixing_three_subgroup : Subgroup S6Perm :=
  (⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 3)))

theorem NoNoRepresentable_S6_S3_fixing_three :
    NoNoRepresentable S6_S3_fixing_three_subgroup :=
  NoNoRepresentable_pad (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    NoNoRepresentable_S_3

def S6_S3_times_C2_subgroup : Subgroup S6Perm :=
  ((⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag C_2_subgroup).blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S6_S3_times_C2 :
    NoNoRepresentable S6_S3_times_C2_subgroup :=
  NoNoRepresentable_pad
    ((⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag C_2_subgroup)
    (NoNoRepresentable_product (⊤ : Subgroup (Equiv.Perm (Fin 3))) C_2_subgroup
      NoNoRepresentable_S_3 NoNoRepresentable_C_2)

def S6_S3_times_S3_subgroup : Subgroup S6Perm :=
  (⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag
    (⊤ : Subgroup (Equiv.Perm (Fin 3)))

theorem NoNoRepresentable_S6_S3_times_S3 :
    NoNoRepresentable S6_S3_times_S3_subgroup :=
  NoNoRepresentable_product
    (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    NoNoRepresentable_S_3 NoNoRepresentable_S_3

def S6_S4_fixing_two_subgroup : Subgroup S6Perm :=
  (⊤ : Subgroup (Equiv.Perm (Fin 4))).blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 2)))

theorem NoNoRepresentable_S6_S4_fixing_two :
    NoNoRepresentable S6_S4_fixing_two_subgroup :=
  NoNoRepresentable_pad (⊤ : Subgroup (Equiv.Perm (Fin 4)))
    NoNoRepresentable_S_4

def S6_S4_times_C2_subgroup : Subgroup S6Perm :=
  (⊤ : Subgroup (Equiv.Perm (Fin 4))).blockDiag C_2_subgroup

theorem NoNoRepresentable_S6_S4_times_C2 :
    NoNoRepresentable S6_S4_times_C2_subgroup :=
  NoNoRepresentable_product
    (⊤ : Subgroup (Equiv.Perm (Fin 4))) C_2_subgroup
    NoNoRepresentable_S_4 NoNoRepresentable_C_2

def S6_S5_pointStabilizer_subgroup : Subgroup S6Perm :=
  (⊤ : Subgroup (Equiv.Perm (Fin 5))).blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S6_S5_pointStabilizer :
    NoNoRepresentable S6_S5_pointStabilizer_subgroup :=
  NoNoRepresentable_pad (⊤ : Subgroup (Equiv.Perm (Fin 5)))
    NoNoRepresentable_S_5

def S6_A4_pointStabilizer_set : Finset S6Perm :=
  Finset.univ.filter (fun σ : S6Perm =>
    (∀ i ∈ ({(4 : Fin 6), (5 : Fin 6)} : Finset (Fin 6)), σ i = i) ∧
      Equiv.Perm.sign σ = 1)

def S6_A5_pointStabilizer_set : Finset S6Perm :=
  Finset.univ.filter (fun σ : S6Perm =>
    σ (5 : Fin 6) = (5 : Fin 6) ∧ Equiv.Perm.sign σ = 1)

def S6_A6_set : Finset S6Perm :=
  Finset.univ.filter (fun σ : S6Perm => Equiv.Perm.sign σ = 1)

def S6_A4_pointStabilizer_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_A4_pointStabilizer_set
    (by simp [S6_A4_pointStabilizer_set])
    (by
      intro a b ha hb
      simp only [S6_A4_pointStabilizer_set, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha hb ⊢
      constructor
      · intro i hi
        rw [Equiv.Perm.mul_apply, hb.1 i hi, ha.1 i hi]
      · simp [Equiv.Perm.sign_mul, ha.2, hb.2])
    (by
      intro a ha
      simp only [S6_A4_pointStabilizer_set, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha ⊢
      constructor
      · intro i hi
        exact Equiv.Perm.inv_eq_iff_eq.mpr (ha.1 i hi).symm
      · simp [Equiv.Perm.sign_inv, ha.2])

def S6_A5_pointStabilizer_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_A5_pointStabilizer_set
    (by simp [S6_A5_pointStabilizer_set])
    (by
      intro a b ha hb
      simp only [S6_A5_pointStabilizer_set, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha hb ⊢
      constructor
      · rw [Equiv.Perm.mul_apply, hb.1, ha.1]
      · simp [Equiv.Perm.sign_mul, ha.2, hb.2])
    (by
      intro a ha
      simp only [S6_A5_pointStabilizer_set, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha ⊢
      constructor
      · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.1.symm
      · simp [Equiv.Perm.sign_inv, ha.2])

def S6_A6_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_A6_set
    (by simp [S6_A6_set])
    (by
      intro a b ha hb
      simp only [S6_A6_set, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      simp [Equiv.Perm.sign_mul, ha, hb])
    (by
      intro a ha
      simp only [S6_A6_set, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simp [Equiv.Perm.sign_inv, ha])

def S6_odd_swap01 : S6Perm :=
  Equiv.swap (0 : Fin 6) 1

def S6_swap04 : S6Perm :=
  Equiv.swap (0 : Fin 6) 4

def S6_embeddedS4Perm (σ : S4Perm) : S6Perm :=
  σ.viaFintypeEmbedding (Fin.castLEEmb (by decide : 4 ≤ 6))

@[simp] theorem S6_embeddedS4Perm_apply_finCastLE
    (σ : S4Perm) (i : Fin 4) :
    S6_embeddedS4Perm σ (Fin.castLE (by decide : 4 ≤ 6) i) =
      Fin.castLE (by decide : 4 ≤ 6) (σ i) := by
  simpa [S6_embeddedS4Perm] using
    Equiv.Perm.viaFintypeEmbedding_apply_image (e := σ)
      (f := Fin.castLEEmb (by decide : 4 ≤ 6)) i

theorem S6_embeddedS4_swap01_eq :
    S6_embeddedS4Perm DirectN4.S4_swap01 = S6_odd_swap01 := by
  native_decide

private theorem S4_A4_set_sign_one :
    ∀ σ : S4Perm, σ ∈ DirectN4.S4_A4_set → Equiv.Perm.sign σ = 1 := by
  native_decide

theorem S6_embeddedS4Perm_mem_A4_pointStabilizer_set
    {σ : S4Perm} (hσ : σ ∈ DirectN4.S4_A4_set) :
    S6_embeddedS4Perm σ ∈ S6_A4_pointStabilizer_set := by
  simp only [S6_A4_pointStabilizer_set, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro i hi
    have hnot :
        i ∉ Set.range (Fin.castLEEmb (by decide : 4 ≤ 6)) := by
      fin_cases i <;> simp at hi ⊢
    simpa [S6_embeddedS4Perm] using
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
        (e := σ) (f := Fin.castLEEmb (by decide : 4 ≤ 6)) hnot
  · change Equiv.Perm.sign
        (Equiv.Perm.viaFintypeEmbedding σ
          (Fin.castLEEmb (by decide : 4 ≤ 6))) = 1
    rw [Equiv.Perm.viaFintypeEmbedding_sign]
    exact S4_A4_set_sign_one σ hσ

def S6_first4Seq (x : BoolSeq 6) : BoolSeq 4 :=
  fun i => x (Fin.castLE (by decide : 4 ≤ 6) i)

@[simp] theorem S6_first4Seq_rightAct_embedded
    (x : BoolSeq 6) (σ : S4Perm) :
    S6_first4Seq (x.rightAct (S6_embeddedS4Perm σ)) =
      (S6_first4Seq x).rightAct σ := by
  funext i
  change x (S6_embeddedS4Perm σ (Fin.castLE (by decide : 4 ≤ 6) i)) =
    x (Fin.castLE (by decide : 4 ≤ 6) (σ i))
  rw [S6_embeddedS4Perm_apply_finCastLE]

theorem S6_rightAct_embedded_eq_iff_first4
    (x : BoolSeq 6) (σ : S4Perm) :
    x.rightAct (S6_embeddedS4Perm σ) = x ↔
      (S6_first4Seq x).rightAct σ = S6_first4Seq x := by
  constructor
  · intro hx
    funext i
    have hcoord := congrFun hx (Fin.castLE (by decide : 4 ≤ 6) i)
    change x (S6_embeddedS4Perm σ (Fin.castLE (by decide : 4 ≤ 6) i)) =
      x (Fin.castLE (by decide : 4 ≤ 6) i) at hcoord
    rw [S6_embeddedS4Perm_apply_finCastLE] at hcoord
    simpa [S6_first4Seq, BoolSeq.rightAct] using hcoord
  · intro hx
    funext i
    by_cases hi : i ∈ Set.range (Fin.castLEEmb (by decide : 4 ≤ 6))
    · rcases hi with ⟨j, rfl⟩
      have hcoord := congrFun hx j
      change x (S6_embeddedS4Perm σ (Fin.castLE (by decide : 4 ≤ 6) j)) =
        x (Fin.castLE (by decide : 4 ≤ 6) j)
      rw [S6_embeddedS4Perm_apply_finCastLE]
      simpa [S6_first4Seq, BoolSeq.rightAct] using hcoord
    · have hfix :
          S6_embeddedS4Perm σ i = i := by
        simpa [S6_embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := σ) (f := Fin.castLEEmb (by decide : 4 ≤ 6)) hi
      simp [BoolSeq.rightAct, hfix]

theorem S6_A4_pointStabilizer_swap01_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm // a ∈ S6_A4_pointStabilizer_set},
      x.rightAct S6_odd_swap01 = x.rightAct (a : S6Perm) ∧
      ∀ y : BoolSeq 6,
        (∀ γ : {γ : S6Perm // γ ∈ S6_A4_pointStabilizer_set},
          x.rightAct (γ : S6Perm) = x → y.rightAct (γ : S6Perm) = y) →
        y.rightAct (a : S6Perm) = y.rightAct S6_odd_swap01 := by
  let x4 : BoolSeq 4 := S6_first4Seq x
  rcases DirectN4.S4_A4_swap01_aux x4 with ⟨a4, hxa4, hstab4⟩
  refine ⟨⟨S6_embeddedS4Perm (a4 : S4Perm),
    S6_embeddedS4Perm_mem_A4_pointStabilizer_set a4.property⟩, ?_, ?_⟩
  · rw [← S6_embeddedS4_swap01_eq]
    funext i
    by_cases hi : i ∈ Set.range (Fin.castLEEmb (by decide : 4 ≤ 6))
    · rcases hi with ⟨j, rfl⟩
      have hcoord := congrFun hxa4 j
      change
        x (S6_embeddedS4Perm DirectN4.S4_swap01
          (Fin.castLE (by decide : 4 ≤ 6) j)) =
          x (S6_embeddedS4Perm (a4 : S4Perm)
            (Fin.castLE (by decide : 4 ≤ 6) j))
      rw [S6_embeddedS4Perm_apply_finCastLE,
        S6_embeddedS4Perm_apply_finCastLE]
      simpa [x4, S6_first4Seq, BoolSeq.rightAct] using hcoord
    · have hswap :
          S6_embeddedS4Perm DirectN4.S4_swap01 i = i := by
        simpa [S6_embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := DirectN4.S4_swap01)
            (f := Fin.castLEEmb (by decide : 4 ≤ 6)) hi
      have ha :
          S6_embeddedS4Perm (a4 : S4Perm) i = i := by
        simpa [S6_embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := (a4 : S4Perm))
            (f := Fin.castLEEmb (by decide : 4 ≤ 6)) hi
      simp [BoolSeq.rightAct, hswap, ha]
  · intro y hy
    let y4 : BoolSeq 4 := S6_first4Seq y
    have hy4 :
        ∀ γ : {γ : S4Perm // γ ∈ DirectN4.S4_A4_set},
          x4.rightAct (γ : S4Perm) = x4 →
            y4.rightAct (γ : S4Perm) = y4 := by
      intro γ hxγ
      have hxemb :
          x.rightAct (S6_embeddedS4Perm (γ : S4Perm)) = x :=
        (S6_rightAct_embedded_eq_iff_first4 x (γ : S4Perm)).mpr
          (by simpa [x4] using hxγ)
      have hyemb := hy
        ⟨S6_embeddedS4Perm (γ : S4Perm),
          S6_embeddedS4Perm_mem_A4_pointStabilizer_set γ.property⟩ hxemb
      exact (S6_rightAct_embedded_eq_iff_first4 y (γ : S4Perm)).mp
        (by simpa using hyemb)
    have h4 := hstab4 y4 hy4
    rw [← S6_embeddedS4_swap01_eq]
    funext i
    by_cases hi : i ∈ Set.range (Fin.castLEEmb (by decide : 4 ≤ 6))
    · rcases hi with ⟨j, rfl⟩
      have hcoord := congrFun h4 j
      change
        y (S6_embeddedS4Perm (a4 : S4Perm)
          (Fin.castLE (by decide : 4 ≤ 6) j)) =
          y (S6_embeddedS4Perm DirectN4.S4_swap01
            (Fin.castLE (by decide : 4 ≤ 6) j))
      rw [S6_embeddedS4Perm_apply_finCastLE,
        S6_embeddedS4Perm_apply_finCastLE]
      simpa [y4, S6_first4Seq, BoolSeq.rightAct] using hcoord
    · have ha :
          S6_embeddedS4Perm (a4 : S4Perm) i = i := by
        simpa [S6_embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := (a4 : S4Perm))
            (f := Fin.castLEEmb (by decide : 4 ≤ 6)) hi
      have hswap :
          S6_embeddedS4Perm DirectN4.S4_swap01 i = i := by
        simpa [S6_embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := DirectN4.S4_swap01)
            (f := Fin.castLEEmb (by decide : 4 ≤ 6)) hi
      simp [BoolSeq.rightAct, ha, hswap]

theorem S6_A4_pointStabilizer_set_subset_A5_pointStabilizer :
    S6_A4_pointStabilizer_set ⊆ S6_A5_pointStabilizer_set := by
  intro σ hσ
  simp only [S6_A4_pointStabilizer_set, S6_A5_pointStabilizer_set,
    Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  exact ⟨hσ.1 (5 : Fin 6) (by simp), hσ.2⟩

theorem S6_A4_pointStabilizer_set_subset_A6 :
    S6_A4_pointStabilizer_set ⊆ S6_A6_set := by
  intro σ hσ
  simp only [S6_A4_pointStabilizer_set, S6_A6_set, Finset.mem_filter,
    Finset.mem_univ, true_and] at hσ ⊢
  exact hσ.2

theorem S6_A5_pointStabilizer_swap01_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm // a ∈ S6_A5_pointStabilizer_set},
      x.rightAct S6_odd_swap01 = x.rightAct (a : S6Perm) ∧
      ∀ y : BoolSeq 6,
        (∀ γ : {γ : S6Perm // γ ∈ S6_A5_pointStabilizer_set},
          x.rightAct (γ : S6Perm) = x → y.rightAct (γ : S6Perm) = y) →
        y.rightAct (a : S6Perm) = y.rightAct S6_odd_swap01 := by
  rcases S6_A4_pointStabilizer_swap01_aux x with ⟨a, hxa, hstab⟩
  refine ⟨⟨(a : S6Perm),
    S6_A4_pointStabilizer_set_subset_A5_pointStabilizer a.property⟩,
    hxa, ?_⟩
  intro y hy
  exact hstab y (by
    intro γ hxγ
    exact hy
      ⟨(γ : S6Perm),
        S6_A4_pointStabilizer_set_subset_A5_pointStabilizer γ.property⟩ hxγ)

theorem S6_A6_swap01_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm // a ∈ S6_A6_set},
      x.rightAct S6_odd_swap01 = x.rightAct (a : S6Perm) ∧
      ∀ y : BoolSeq 6,
        (∀ γ : {γ : S6Perm // γ ∈ S6_A6_set},
          x.rightAct (γ : S6Perm) = x → y.rightAct (γ : S6Perm) = y) →
        y.rightAct (a : S6Perm) = y.rightAct S6_odd_swap01 := by
  rcases S6_A4_pointStabilizer_swap01_aux x with ⟨a, hxa, hstab⟩
  refine ⟨⟨(a : S6Perm),
    S6_A4_pointStabilizer_set_subset_A6 a.property⟩, hxa, ?_⟩
  intro y hy
  exact hstab y (by
    intro γ hxγ
    exact hy
      ⟨(γ : S6Perm), S6_A4_pointStabilizer_set_subset_A6 γ.property⟩ hxγ)

theorem S6_forced_perm_mem_Sym_of_aux
    (τ : S6Perm)
    {S : Finset S6Perm} {G : Subgroup S6Perm}
    (hG : ∀ σ : S6Perm, σ ∈ G ↔ σ ∈ S)
    (haux :
      ∀ x : BoolSeq 6,
        ∃ a : {a : S6Perm // a ∈ S},
          x.rightAct τ = x.rightAct (a : S6Perm) ∧
          ∀ y : BoolSeq 6,
            (∀ γ : {γ : S6Perm // γ ∈ S},
              x.rightAct (γ : S6Perm) = x →
                y.rightAct (γ : S6Perm) = y) →
            y.rightAct (a : S6Perm) = y.rightAct τ)
    {f : BoolSeq 6 → BoolSeq 6}
    (hf : IsGMap G f) :
    τ ∈ Sym f := by
  intro x
  rcases haux x with ⟨a, hxa, hstab⟩
  calc
    f (x.rightAct τ)
        = f (x.rightAct (a : S6Perm)) := by rw [hxa]
    _ = (f x).rightAct (a : S6Perm) := by
          exact hf (a : S6Perm) ((hG (a : S6Perm)).mpr a.property) x
    _ = (f x).rightAct τ := by
          exact hstab (f x) (by
            intro γ hxγ
            have h := hf (γ : S6Perm)
              ((hG (γ : S6Perm)).mpr γ.property) x
            rw [hxγ] at h
            exact h.symm)

theorem S6_forced_swap_mem_Sym_of_aux
    {S : Finset S6Perm} {G : Subgroup S6Perm}
    (hG : ∀ σ : S6Perm, σ ∈ G ↔ σ ∈ S)
    (haux :
      ∀ x : BoolSeq 6,
        ∃ a : {a : S6Perm // a ∈ S},
          x.rightAct S6_odd_swap01 = x.rightAct (a : S6Perm) ∧
          ∀ y : BoolSeq 6,
            (∀ γ : {γ : S6Perm // γ ∈ S},
              x.rightAct (γ : S6Perm) = x →
                y.rightAct (γ : S6Perm) = y) →
            y.rightAct (a : S6Perm) = y.rightAct S6_odd_swap01)
    {f : BoolSeq 6 → BoolSeq 6}
    (hf : IsGMap G f) :
    S6_odd_swap01 ∈ Sym f :=
  S6_forced_perm_mem_Sym_of_aux S6_odd_swap01 hG haux hf

theorem S6_not_representable_of_forced_perm_aux
    (τ : S6Perm)
    {S : Finset S6Perm} {G : Subgroup S6Perm}
    (hG : ∀ σ : S6Perm, σ ∈ G ↔ σ ∈ S)
    (haux :
      ∀ x : BoolSeq 6,
        ∃ a : {a : S6Perm // a ∈ S},
          x.rightAct τ = x.rightAct (a : S6Perm) ∧
          ∀ y : BoolSeq 6,
            (∀ γ : {γ : S6Perm // γ ∈ S},
              x.rightAct (γ : S6Perm) = x →
                y.rightAct (γ : S6Perm) = y) →
            y.rightAct (a : S6Perm) = y.rightAct τ)
    (hτ : τ ∉ G) :
    ¬ Representable G := by
  rintro ⟨f, hSym⟩
  have hf : IsGMap G f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hτG : τ ∈ G := by
    rw [← hSym]
    exact S6_forced_perm_mem_Sym_of_aux τ hG haux hf
  exact hτ hτG

theorem S6_forced_perm_mem_Sym_of_coord_aux
    (τ : S6Perm)
    {S : Finset S6Perm} {G : Subgroup S6Perm}
    (hG : ∀ σ : S6Perm, σ ∈ G ↔ σ ∈ S)
    (haux :
      ∀ x : BoolSeq 6,
        ∃ a : {a : S6Perm // a ∈ S},
          x.rightAct τ = x.rightAct (a : S6Perm) ∧
          ∀ i : Fin 6,
            ∃ γ : {γ : S6Perm // γ ∈ S},
              x.rightAct (γ : S6Perm) = x ∧
                (γ : S6Perm) (τ i) = (a : S6Perm) i)
    {f : BoolSeq 6 → BoolSeq 6}
    (hf : IsGMap G f) :
    τ ∈ Sym f := by
  intro x
  rcases haux x with ⟨a, hxa, hcoords⟩
  calc
    f (x.rightAct τ)
        = f (x.rightAct (a : S6Perm)) := by rw [hxa]
    _ = (f x).rightAct (a : S6Perm) := by
          exact hf (a : S6Perm) ((hG (a : S6Perm)).mpr a.property) x
    _ = (f x).rightAct τ := by
          funext i
          rcases hcoords i with ⟨γ, hγfix, hγcoord⟩
          have hγmap := hf (γ : S6Perm)
            ((hG (γ : S6Perm)).mpr γ.property) x
          rw [hγfix] at hγmap
          have hγfx : (f x).rightAct (γ : S6Perm) = f x := hγmap.symm
          have hcoord := congrFun hγfx (τ i)
          change (f x) ((γ : S6Perm) (τ i)) = (f x) (τ i) at hcoord
          change (f x) ((a : S6Perm) i) = (f x) (τ i)
          simpa [hγcoord] using hcoord

theorem S6_not_representable_of_forced_perm_coord_aux
    (τ : S6Perm)
    {S : Finset S6Perm} {G : Subgroup S6Perm}
    (hG : ∀ σ : S6Perm, σ ∈ G ↔ σ ∈ S)
    (haux :
      ∀ x : BoolSeq 6,
        ∃ a : {a : S6Perm // a ∈ S},
          x.rightAct τ = x.rightAct (a : S6Perm) ∧
          ∀ i : Fin 6,
            ∃ γ : {γ : S6Perm // γ ∈ S},
              x.rightAct (γ : S6Perm) = x ∧
                (γ : S6Perm) (τ i) = (a : S6Perm) i)
    (hτ : τ ∉ G) :
    ¬ Representable G := by
  rintro ⟨f, hSym⟩
  have hf : IsGMap G f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hτG : τ ∈ G := by
    rw [← hSym]
    exact S6_forced_perm_mem_Sym_of_coord_aux τ hG haux hf
  exact hτ hτG

theorem S6_odd_swap01_not_mem_A4_pointStabilizer :
    S6_odd_swap01 ∉ S6_A4_pointStabilizer_subgroup := by
  change S6_odd_swap01 ∉ S6_A4_pointStabilizer_set
  native_decide

theorem S6_odd_swap01_not_mem_A5_pointStabilizer :
    S6_odd_swap01 ∉ S6_A5_pointStabilizer_subgroup := by
  change S6_odd_swap01 ∉ S6_A5_pointStabilizer_set
  native_decide

theorem S6_odd_swap01_not_mem_A6 :
    S6_odd_swap01 ∉ S6_A6_subgroup := by
  change S6_odd_swap01 ∉ S6_A6_set
  native_decide

theorem not_representable_S6_A4_pointStabilizer :
    ¬ Representable S6_A4_pointStabilizer_subgroup := by
  rintro ⟨f, hSym⟩
  have hf : IsGMap S6_A4_pointStabilizer_subgroup f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hswap : S6_odd_swap01 ∈ S6_A4_pointStabilizer_subgroup := by
    rw [← hSym]
    exact S6_forced_swap_mem_Sym_of_aux
      (G := S6_A4_pointStabilizer_subgroup)
      (S := S6_A4_pointStabilizer_set)
      (by intro σ; rfl) S6_A4_pointStabilizer_swap01_aux hf
  exact S6_odd_swap01_not_mem_A4_pointStabilizer hswap

theorem not_representable_S6_A5_pointStabilizer :
    ¬ Representable S6_A5_pointStabilizer_subgroup := by
  rintro ⟨f, hSym⟩
  have hf : IsGMap S6_A5_pointStabilizer_subgroup f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hswap : S6_odd_swap01 ∈ S6_A5_pointStabilizer_subgroup := by
    rw [← hSym]
    exact S6_forced_swap_mem_Sym_of_aux
      (G := S6_A5_pointStabilizer_subgroup)
      (S := S6_A5_pointStabilizer_set)
      (by intro σ; rfl) S6_A5_pointStabilizer_swap01_aux hf
  exact S6_odd_swap01_not_mem_A5_pointStabilizer hswap

theorem not_representable_S6_A6 :
    ¬ Representable S6_A6_subgroup := by
  rintro ⟨f, hSym⟩
  have hf : IsGMap S6_A6_subgroup f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hswap : S6_odd_swap01 ∈ S6_A6_subgroup := by
    rw [← hSym]
    exact S6_forced_swap_mem_Sym_of_aux
      (G := S6_A6_subgroup)
      (S := S6_A6_set)
      (by intro σ; rfl) S6_A6_swap01_aux hf
  exact S6_odd_swap01_not_mem_A6 hswap

def S6_A4_times_C2_subgroup : Subgroup S6Perm :=
  DirectN4.S4_A4_subgroup.blockDiag C_2_subgroup

theorem S6_A4_pointStabilizer_le_A4_times_C2 :
    S6_A4_pointStabilizer_subgroup ≤ S6_A4_times_C2_subgroup := by
  intro σ hσ
  change σ ∈ DirectN4.S4_A4_subgroup.blockDiag C_2_subgroup
  rw [mem_blockDiag_iff]
  simp only [C_2_subgroup_mem_iff_enum]
  change ∃ σ4 : S4Perm, σ4 ∈ DirectN4.S4_A4_set ∧
    ∃ τ : Equiv.Perm (Fin 2), τ ∈ C_2_enum ∧ σ = blockDiagPerm σ4 τ
  change σ ∈ S6_A4_pointStabilizer_set at hσ
  native_decide +revert

theorem S6_odd_swap01_not_mem_A4_times_C2 :
    S6_odd_swap01 ∉ S6_A4_times_C2_subgroup := by
  change ¬ S6_odd_swap01 ∈ DirectN4.S4_A4_subgroup.blockDiag C_2_subgroup
  rw [mem_blockDiag_iff]
  simp only [C_2_subgroup_mem_iff_enum]
  change ¬ ∃ σ4 : S4Perm, σ4 ∈ DirectN4.S4_A4_set ∧
    ∃ τ : Equiv.Perm (Fin 2), τ ∈ C_2_enum ∧ S6_odd_swap01 = blockDiagPerm σ4 τ
  native_decide

theorem not_representable_S6_A4_times_C2 :
    ¬ Representable S6_A4_times_C2_subgroup := by
  rintro ⟨f, hSym⟩
  have hfG : IsGMap S6_A4_times_C2_subgroup f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hfH : IsGMap S6_A4_pointStabilizer_subgroup f := by
    intro σ hσ x
    exact hfG σ (S6_A4_pointStabilizer_le_A4_times_C2 hσ) x
  have hswapSym : S6_odd_swap01 ∈ Sym f :=
    S6_forced_swap_mem_Sym_of_aux
      (G := S6_A4_pointStabilizer_subgroup)
      (S := S6_A4_pointStabilizer_set)
      (by intro σ; rfl) S6_A4_pointStabilizer_swap01_aux hfH
  have hswapG : S6_odd_swap01 ∈ S6_A4_times_C2_subgroup := by
    rw [← hSym]
    exact hswapSym
  exact S6_odd_swap01_not_mem_A4_times_C2 hswapG

def S6_F20_pointStabilizer_subgroup : Subgroup S6Perm :=
  DirectN5Uncovered.S5_F20_subgroup.blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S6_F20_pointStabilizer :
    NoNoRepresentable S6_F20_pointStabilizer_subgroup :=
  NoNoRepresentable_pad DirectN5Uncovered.S5_F20_subgroup
    DirectN5Uncovered.NoNoRepresentable_S5_F20

def S6_diagonalS3_padded_subgroup : Subgroup S6Perm :=
  DirectN5Uncovered.S5_diagonalS3_subgroup.blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S6_diagonalS3_padded :
    NoNoRepresentable S6_diagonalS3_padded_subgroup :=
  NoNoRepresentable_pad DirectN5Uncovered.S5_diagonalS3_subgroup
    DirectN5Uncovered.NoNoRepresentable_S5_diagonalS3

def S6_D4_subgroup : Subgroup S6Perm :=
  D_4_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 2)))

theorem NoNoRepresentable_S6_D4 :
    NoNoRepresentable S6_D4_subgroup :=
  NoNoRepresentable_pad D_4_subgroup NoNoRepresentable_D_4

def S6_D4_times_C2_subgroup : Subgroup S6Perm :=
  D_4_subgroup.blockDiag C_2_subgroup

theorem NoNoRepresentable_S6_D4_times_C2 :
    NoNoRepresentable S6_D4_times_C2_subgroup :=
  NoNoRepresentable_product D_4_subgroup C_2_subgroup
    NoNoRepresentable_D_4 NoNoRepresentable_C_2

def S6_D5_subgroup : Subgroup S6Perm :=
  D_5_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S6_D5 :
    NoNoRepresentable S6_D5_subgroup :=
  NoNoRepresentable_pad D_5_subgroup NoNoRepresentable_D_5

def S6_D6_subgroup : Subgroup S6Perm :=
  D_6_subgroup

theorem NoNoRepresentable_S6_D6 :
    NoNoRepresentable S6_D6_subgroup :=
  NoNoRepresentable_D_6

def S6_PSL_2_5_subgroup : Subgroup S6Perm :=
  PSL_2_5_subgroup

theorem NoNoRepresentable_S6_PSL_2_5 :
    NoNoRepresentable S6_PSL_2_5_subgroup :=
  NoNoRepresentable_PSL_2_5

def S6_C3_wr_C2_subgroup : Subgroup S6Perm :=
  C3_wr_C2_subgroup

theorem NoNoRepresentable_S6_C3_wr_C2 :
    NoNoRepresentable S6_C3_wr_C2_subgroup :=
  NoNoRepresentable_C3_wr_C2

def S6_S2_wr_S3_subgroup : Subgroup S6Perm :=
  S2_wr_S3_subgroup

theorem NoNoRepresentable_S6_S2_wr_S3 :
    NoNoRepresentable S6_S2_wr_S3_subgroup :=
  NoNoRepresentable_S2_wr_S3

/-! ## Additional finite reserve witnesses from the `S₆` class table -/

def S6_closureStep (L : List S6Perm) : List S6Perm :=
  (1 :: (L ++ L.map (fun σ => σ⁻¹) ++
    L.flatMap (fun σ => L.map (fun τ => σ * τ)))).eraseDups

def S6_closureList : Nat → List S6Perm → List S6Perm
| 0, L => L.eraseDups
| k + 1, L => S6_closureList k (S6_closureStep L)

def S6_reserveNoNoMask (reserve : List Nat) (m : Nat) : Nat :=
  if m = 0 then 63 else if m = 63 then 0 else if m ∈ reserve then m else 0

/-- Transparent compiler for the repeated degree-six concrete no-no certificate
wiring.  The finite function, symmetry audit, and no-no audit remain explicit. -/
def compileS6NoNoCertificate {G : Subgroup S6Perm}
    (f : BoolSeq 6 → BoolSeq 6) (hSym : Sym f = G) (hNoNo : NoNoType f) :
    NoNoRepresentable G :=
  ⟨f, hSym, hNoNo⟩

def S6_C2_tripleTransposition_cyclic_gen : S6Perm :=
  Equiv.swap (0 : Fin 6) 3 * Equiv.swap (1 : Fin 6) 5 *
    Equiv.swap (2 : Fin 6) 4

def S6_C2_tripleTransposition_cyclic_list : List S6Perm :=
  S6_closureList 3 [S6_C2_tripleTransposition_cyclic_gen]

def S6_C2_tripleTransposition_cyclic_set : Finset S6Perm :=
  S6_C2_tripleTransposition_cyclic_list.toFinset

def S6_C2_tripleTransposition_cyclic_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_C2_tripleTransposition_cyclic_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_C2_tripleTransposition_cyclic_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_C2_tripleTransposition_cyclic_list
      (by native_decide))

def S6_C2_tripleTransposition_cyclic_reserve : List Nat :=
  [3, 15, 40, 57]

def S6_C2_tripleTransposition_cyclic_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_C2_tripleTransposition_cyclic_reserve m

def fS6_C2_tripleTransposition_cyclic_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_C2_tripleTransposition_cyclic_mask (concreteMaskOf6 x))

theorem Sym_fS6_C2_tripleTransposition_cyclic_nono_eq :
    Sym fS6_C2_tripleTransposition_cyclic_nono =
      S6_C2_tripleTransposition_cyclic_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_C2_tripleTransposition_cyclic_nono (x.rightAct σ) =
          (fS6_C2_tripleTransposition_cyclic_nono x).rightAct σ) ↔
        σ ∈ S6_C2_tripleTransposition_cyclic_set
  native_decide +revert

theorem fS6_C2_tripleTransposition_cyclic_nono_noNoType :
    NoNoType fS6_C2_tripleTransposition_cyclic_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 3, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_C2_tripleTransposition_cyclic_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_C2_tripleTransposition_cyclic_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_C2_tripleTransposition_cyclic :
    NoNoRepresentable S6_C2_tripleTransposition_cyclic_subgroup :=
  compileS6NoNoCertificate fS6_C2_tripleTransposition_cyclic_nono Sym_fS6_C2_tripleTransposition_cyclic_nono_eq fS6_C2_tripleTransposition_cyclic_nono_noNoType

def S6_C3_diagonal_33_gen : S6Perm :=
  (Equiv.swap (0 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 4) *
    (Equiv.swap (1 : Fin 6) 3 * Equiv.swap (3 : Fin 6) 5)

def S6_C3_diagonal_33_list : List S6Perm :=
  S6_closureList 4 [S6_C3_diagonal_33_gen]

def S6_C3_diagonal_33_set : Finset S6Perm :=
  S6_C3_diagonal_33_list.toFinset

def S6_C3_diagonal_33_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_C3_diagonal_33_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_C3_diagonal_33_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_C3_diagonal_33_list
      (by native_decide))

def S6_C3_diagonal_33_reserve : List Nat :=
  [3, 7, 12, 28, 48, 49]

def S6_C3_diagonal_33_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_C3_diagonal_33_reserve m

def fS6_C3_diagonal_33_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_C3_diagonal_33_mask (concreteMaskOf6 x))

theorem Sym_fS6_C3_diagonal_33_nono_eq :
    Sym fS6_C3_diagonal_33_nono = S6_C3_diagonal_33_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_C3_diagonal_33_nono (x.rightAct σ) =
          (fS6_C3_diagonal_33_nono x).rightAct σ) ↔
        σ ∈ S6_C3_diagonal_33_set
  native_decide +revert

theorem fS6_C3_diagonal_33_nono_noNoType :
    NoNoType fS6_C3_diagonal_33_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 3, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_C3_diagonal_33_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_C3_diagonal_33_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_C3_diagonal_33 :
    NoNoRepresentable S6_C3_diagonal_33_subgroup :=
  compileS6NoNoCertificate fS6_C3_diagonal_33_nono Sym_fS6_C3_diagonal_33_nono_eq fS6_C3_diagonal_33_nono_noNoType

def S6_V4_threePair_even_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 1 * Equiv.swap (4 : Fin 6) 5

def S6_V4_threePair_even_gen_b : S6Perm :=
  Equiv.swap (2 : Fin 6) 3 * Equiv.swap (4 : Fin 6) 5

def S6_V4_threePair_even_list : List S6Perm :=
  S6_closureList 4 [S6_V4_threePair_even_gen_a, S6_V4_threePair_even_gen_b]

def S6_V4_threePair_even_set : Finset S6Perm :=
  S6_V4_threePair_even_list.toFinset

def S6_V4_threePair_even_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_V4_threePair_even_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_V4_threePair_even_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_V4_threePair_even_list
      (by native_decide))

def S6_V4_threePair_even_reserve : List Nat :=
  [7, 11, 21, 26, 38, 41]

def S6_V4_threePair_even_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_V4_threePair_even_reserve m

def fS6_V4_threePair_even_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_V4_threePair_even_mask (concreteMaskOf6 x))

theorem Sym_fS6_V4_threePair_even_nono_eq :
    Sym fS6_V4_threePair_even_nono = S6_V4_threePair_even_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_V4_threePair_even_nono (x.rightAct σ) =
          (fS6_V4_threePair_even_nono x).rightAct σ) ↔
        σ ∈ S6_V4_threePair_even_set
  native_decide +revert

theorem fS6_V4_threePair_even_nono_noNoType :
    NoNoType fS6_V4_threePair_even_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 7, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_V4_threePair_even_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_V4_threePair_even_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_V4_threePair_even :
    NoNoRepresentable S6_V4_threePair_even_subgroup :=
  compileS6NoNoCertificate fS6_V4_threePair_even_nono Sym_fS6_V4_threePair_even_nono_eq fS6_V4_threePair_even_nono_noNoType

def S6_C4_twist_42_gen : S6Perm :=
  Equiv.swap (0 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 2 *
    Equiv.swap (2 : Fin 6) 4 * Equiv.swap (3 : Fin 6) 5

def S6_C4_twist_42_list : List S6Perm :=
  S6_closureList 5 [S6_C4_twist_42_gen]

def S6_C4_twist_42_set : Finset S6Perm :=
  S6_C4_twist_42_list.toFinset

def S6_C4_twist_42_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_C4_twist_42_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_C4_twist_42_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_C4_twist_42_list
      (by native_decide))

def S6_C4_twist_42_reserve : List Nat :=
  [9, 11, 12, 28, 34, 38, 48, 49]

def S6_C4_twist_42_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_C4_twist_42_reserve m

def fS6_C4_twist_42_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_C4_twist_42_mask (concreteMaskOf6 x))

theorem Sym_fS6_C4_twist_42_nono_eq :
    Sym fS6_C4_twist_42_nono = S6_C4_twist_42_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_C4_twist_42_nono (x.rightAct σ) =
          (fS6_C4_twist_42_nono x).rightAct σ) ↔
        σ ∈ S6_C4_twist_42_set
  native_decide +revert

theorem fS6_C4_twist_42_nono_noNoType :
    NoNoType fS6_C4_twist_42_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 9, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_C4_twist_42_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_C4_twist_42_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_C4_twist_42 :
    NoNoRepresentable S6_C4_twist_42_subgroup :=
  compileS6NoNoCertificate fS6_C4_twist_42_nono Sym_fS6_C4_twist_42_nono_eq fS6_C4_twist_42_nono_noNoType

def S6_V4_doubleTriple_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap (1 : Fin 6) 3

def S6_V4_doubleTriple_gen_b : S6Perm :=
  Equiv.swap (0 : Fin 6) 1 * Equiv.swap (2 : Fin 6) 3 *
    Equiv.swap (4 : Fin 6) 5

def S6_V4_doubleTriple_list : List S6Perm :=
  S6_closureList 4 [S6_V4_doubleTriple_gen_a, S6_V4_doubleTriple_gen_b]

def S6_V4_doubleTriple_set : Finset S6Perm :=
  S6_V4_doubleTriple_list.toFinset

def S6_V4_doubleTriple_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_V4_doubleTriple_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_V4_doubleTriple_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_V4_doubleTriple_list
      (by native_decide))

def S6_V4_doubleTriple_reserve : List Nat :=
  [3, 12, 21, 42]

def S6_V4_doubleTriple_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_V4_doubleTriple_reserve m

def fS6_V4_doubleTriple_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_V4_doubleTriple_mask (concreteMaskOf6 x))

theorem Sym_fS6_V4_doubleTriple_nono_eq :
    Sym fS6_V4_doubleTriple_nono = S6_V4_doubleTriple_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_V4_doubleTriple_nono (x.rightAct σ) =
          (fS6_V4_doubleTriple_nono x).rightAct σ) ↔
        σ ∈ S6_V4_doubleTriple_set
  native_decide +revert

theorem fS6_V4_doubleTriple_nono_noNoType :
    NoNoType fS6_V4_doubleTriple_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 3, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_V4_doubleTriple_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_V4_doubleTriple_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_V4_doubleTriple :
    NoNoRepresentable S6_V4_doubleTriple_subgroup :=
  compileS6NoNoCertificate fS6_V4_doubleTriple_nono Sym_fS6_V4_doubleTriple_nono_eq fS6_V4_doubleTriple_nono_noNoType

def S6_S3_regular_transitive_gen_a : S6Perm :=
  (Equiv.swap (0 : Fin 6) 5 * Equiv.swap (5 : Fin 6) 4) *
    (Equiv.swap (1 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 3)

def S6_S3_regular_transitive_gen_b : S6Perm :=
  Equiv.swap (0 : Fin 6) 3 * Equiv.swap (1 : Fin 6) 4 *
    Equiv.swap (2 : Fin 6) 5

def S6_S3_regular_transitive_list : List S6Perm :=
  S6_closureList 5
    [S6_S3_regular_transitive_gen_a, S6_S3_regular_transitive_gen_b]

def S6_S3_regular_transitive_set : Finset S6Perm :=
  S6_S3_regular_transitive_list.toFinset

def S6_S3_regular_transitive_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_S3_regular_transitive_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_S3_regular_transitive_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_S3_regular_transitive_list
      (by native_decide))

def S6_S3_regular_transitive_reserve : List Nat :=
  [3, 7, 19, 24, 26, 36, 37, 44, 56]

def S6_S3_regular_transitive_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_S3_regular_transitive_reserve m

def fS6_S3_regular_transitive_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_S3_regular_transitive_mask (concreteMaskOf6 x))

theorem Sym_fS6_S3_regular_transitive_nono_eq :
    Sym fS6_S3_regular_transitive_nono =
      S6_S3_regular_transitive_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_S3_regular_transitive_nono (x.rightAct σ) =
          (fS6_S3_regular_transitive_nono x).rightAct σ) ↔
        σ ∈ S6_S3_regular_transitive_set
  native_decide +revert

theorem fS6_S3_regular_transitive_nono_noNoType :
    NoNoType fS6_S3_regular_transitive_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 3, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_S3_regular_transitive_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_S3_regular_transitive_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_S3_regular_transitive :
    NoNoRepresentable S6_S3_regular_transitive_subgroup :=
  compileS6NoNoCertificate fS6_S3_regular_transitive_nono Sym_fS6_S3_regular_transitive_nono_eq fS6_S3_regular_transitive_nono_noNoType

def S6_S3_diagonal_33_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 4 * Equiv.swap (2 : Fin 6) 3

def S6_S3_diagonal_33_gen_b : S6Perm :=
  (Equiv.swap (0 : Fin 6) 5 * Equiv.swap (5 : Fin 6) 4) *
    (Equiv.swap (1 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 3)

def S6_S3_diagonal_33_list : List S6Perm :=
  S6_closureList 5 [S6_S3_diagonal_33_gen_a, S6_S3_diagonal_33_gen_b]

def S6_S3_diagonal_33_set : Finset S6Perm :=
  S6_S3_diagonal_33_list.toFinset

def S6_S3_diagonal_33_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_S3_diagonal_33_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_S3_diagonal_33_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_S3_diagonal_33_list
      (by native_decide))

def S6_S3_diagonal_33_reserve : List Nat :=
  [7, 26, 44]

def S6_S3_diagonal_33_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_S3_diagonal_33_reserve m

def fS6_S3_diagonal_33_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_S3_diagonal_33_mask (concreteMaskOf6 x))

theorem Sym_fS6_S3_diagonal_33_nono_eq :
    Sym fS6_S3_diagonal_33_nono = S6_S3_diagonal_33_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_S3_diagonal_33_nono (x.rightAct σ) =
          (fS6_S3_diagonal_33_nono x).rightAct σ) ↔
        σ ∈ S6_S3_diagonal_33_set
  native_decide +revert

theorem fS6_S3_diagonal_33_nono_noNoType :
    NoNoType fS6_S3_diagonal_33_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 7, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_S3_diagonal_33_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_S3_diagonal_33_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_S3_diagonal_33 :
    NoNoRepresentable S6_S3_diagonal_33_subgroup :=
  compileS6NoNoCertificate fS6_S3_diagonal_33_nono Sym_fS6_S3_diagonal_33_nono_eq fS6_S3_diagonal_33_nono_noNoType

def S6_order8_imprimitive_42a_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 1 *
    Equiv.swap (1 : Fin 6) 3 * Equiv.swap (4 : Fin 6) 5

def S6_order8_imprimitive_42a_gen_b : S6Perm :=
  Equiv.swap (2 : Fin 6) 3

def S6_order8_imprimitive_42a_list : List S6Perm :=
  S6_closureList 5
    [S6_order8_imprimitive_42a_gen_a, S6_order8_imprimitive_42a_gen_b]

def S6_order8_imprimitive_42a_set : Finset S6Perm :=
  S6_order8_imprimitive_42a_list.toFinset

def S6_order8_imprimitive_42a_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_order8_imprimitive_42a_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_order8_imprimitive_42a_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_order8_imprimitive_42a_list
      (by native_decide))

def S6_order8_imprimitive_42a_reserve : List Nat :=
  [17, 18, 36, 40]

def S6_order8_imprimitive_42a_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_order8_imprimitive_42a_reserve m

def fS6_order8_imprimitive_42a_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_order8_imprimitive_42a_mask (concreteMaskOf6 x))

theorem Sym_fS6_order8_imprimitive_42a_nono_eq :
    Sym fS6_order8_imprimitive_42a_nono =
      S6_order8_imprimitive_42a_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_order8_imprimitive_42a_nono (x.rightAct σ) =
          (fS6_order8_imprimitive_42a_nono x).rightAct σ) ↔
        σ ∈ S6_order8_imprimitive_42a_set
  native_decide +revert

theorem fS6_order8_imprimitive_42a_nono_noNoType :
    NoNoType fS6_order8_imprimitive_42a_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 17, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_order8_imprimitive_42a_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_order8_imprimitive_42a_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_order8_imprimitive_42a :
    NoNoRepresentable S6_order8_imprimitive_42a_subgroup :=
  compileS6NoNoCertificate fS6_order8_imprimitive_42a_nono Sym_fS6_order8_imprimitive_42a_nono_eq fS6_order8_imprimitive_42a_nono_noNoType

def S6_order8_imprimitive_42b_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap (1 : Fin 6) 3

def S6_order8_imprimitive_42b_gen_b : S6Perm :=
  Equiv.swap (2 : Fin 6) 3 * Equiv.swap (4 : Fin 6) 5

def S6_order8_imprimitive_42b_list : List S6Perm :=
  S6_closureList 5
    [S6_order8_imprimitive_42b_gen_a, S6_order8_imprimitive_42b_gen_b]

def S6_order8_imprimitive_42b_set : Finset S6Perm :=
  S6_order8_imprimitive_42b_list.toFinset

def S6_order8_imprimitive_42b_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_order8_imprimitive_42b_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_order8_imprimitive_42b_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_order8_imprimitive_42b_list
      (by native_decide))

def S6_order8_imprimitive_42b_reserve : List Nat :=
  [1, 2, 4, 8, 21, 26, 38, 41]

def S6_order8_imprimitive_42b_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_order8_imprimitive_42b_reserve m

def fS6_order8_imprimitive_42b_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_order8_imprimitive_42b_mask (concreteMaskOf6 x))

theorem Sym_fS6_order8_imprimitive_42b_nono_eq :
    Sym fS6_order8_imprimitive_42b_nono =
      S6_order8_imprimitive_42b_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_order8_imprimitive_42b_nono (x.rightAct σ) =
          (fS6_order8_imprimitive_42b_nono x).rightAct σ) ↔
        σ ∈ S6_order8_imprimitive_42b_set
  native_decide +revert

theorem fS6_order8_imprimitive_42b_nono_noNoType :
    NoNoType fS6_order8_imprimitive_42b_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 1, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_order8_imprimitive_42b_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_order8_imprimitive_42b_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_order8_imprimitive_42b :
    NoNoRepresentable S6_order8_imprimitive_42b_subgroup :=
  compileS6NoNoCertificate fS6_order8_imprimitive_42b_nono Sym_fS6_order8_imprimitive_42b_nono_eq fS6_order8_imprimitive_42b_nono_noNoType

def S6_order8_imprimitive_42c_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 1 *
    Equiv.swap (1 : Fin 6) 3

def S6_order8_imprimitive_42c_gen_b : S6Perm :=
  Equiv.swap (2 : Fin 6) 3 * Equiv.swap (4 : Fin 6) 5

def S6_order8_imprimitive_42c_list : List S6Perm :=
  S6_closureList 6
    [S6_order8_imprimitive_42c_gen_a, S6_order8_imprimitive_42c_gen_b]

def S6_order8_imprimitive_42c_set : Finset S6Perm :=
  S6_order8_imprimitive_42c_list.toFinset

def S6_order8_imprimitive_42c_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_order8_imprimitive_42c_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_order8_imprimitive_42c_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_order8_imprimitive_42c_list
      (by native_decide))

def S6_order8_imprimitive_42c_mask (m : Nat) : Nat :=
  #[63, 60, 60, 60, 51, 0, 0, 48,
    51, 0, 0, 48, 51, 48, 48, 63,
    48, 38, 41, 63, 42, 45, 39, 23,
    37, 43, 46, 27, 63, 29, 30, 31,
    48, 26, 21, 63, 25, 23, 30, 39,
    22, 29, 27, 43, 63, 45, 46, 47,
    15, 49, 50, 12, 52, 5, 6, 48,
    56, 9, 10, 48, 3, 48, 48, 0].getD m 0

def fS6_order8_imprimitive_42c_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_order8_imprimitive_42c_mask (concreteMaskOf6 x))

theorem Sym_fS6_order8_imprimitive_42c_nono_eq :
    Sym fS6_order8_imprimitive_42c_nono =
      S6_order8_imprimitive_42c_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_order8_imprimitive_42c_nono (x.rightAct σ) =
          (fS6_order8_imprimitive_42c_nono x).rightAct σ) ↔
        σ ∈ S6_order8_imprimitive_42c_set
  native_decide +revert

theorem fS6_order8_imprimitive_42c_nono_noNoType :
    NoNoType fS6_order8_imprimitive_42c_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 23, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_order8_imprimitive_42c_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_order8_imprimitive_42c_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_order8_imprimitive_42c :
    NoNoRepresentable S6_order8_imprimitive_42c_subgroup :=
  compileS6NoNoCertificate fS6_order8_imprimitive_42c_nono Sym_fS6_order8_imprimitive_42c_nono_eq fS6_order8_imprimitive_42c_nono_noNoType

def S6_A4_transitive_gen_a : S6Perm :=
  (Equiv.swap (0 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 4) *
    (Equiv.swap (1 : Fin 6) 3 * Equiv.swap (3 : Fin 6) 5)

def S6_A4_transitive_gen_b : S6Perm :=
  (Equiv.swap (0 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 5) *
    (Equiv.swap (1 : Fin 6) 3 * Equiv.swap (3 : Fin 6) 4)

def S6_A4_transitive_list : List S6Perm :=
  S6_closureList 5 [S6_A4_transitive_gen_a, S6_A4_transitive_gen_b]

def S6_A4_transitive_set : Finset S6Perm :=
  S6_A4_transitive_list.toFinset

def S6_A4_transitive_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_A4_transitive_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_A4_transitive_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_A4_transitive_list
      (by native_decide))

def S6_A4_transitive_reserve : List Nat :=
  [3, 7, 11, 12, 21, 26, 28, 38, 41, 44, 48, 49, 50]

def S6_A4_transitive_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_A4_transitive_reserve m

def fS6_A4_transitive_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_A4_transitive_mask (concreteMaskOf6 x))

theorem Sym_fS6_A4_transitive_nono_eq :
    Sym fS6_A4_transitive_nono = S6_A4_transitive_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_A4_transitive_nono (x.rightAct σ) =
          (fS6_A4_transitive_nono x).rightAct σ) ↔
        σ ∈ S6_A4_transitive_set
  native_decide +revert

theorem fS6_A4_transitive_nono_noNoType :
    NoNoType fS6_A4_transitive_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 3, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_A4_transitive_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_A4_transitive_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_A4_transitive :
    NoNoRepresentable S6_A4_transitive_subgroup :=
  compileS6NoNoCertificate fS6_A4_transitive_nono Sym_fS6_A4_transitive_nono_eq fS6_A4_transitive_nono_noNoType

def S6_C2xA4_transitive_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 4 *
    Equiv.swap (4 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 3 *
    Equiv.swap (3 : Fin 6) 5

def S6_C2xA4_transitive_gen_b : S6Perm :=
  Equiv.swap (4 : Fin 6) 5

def S6_C2xA4_transitive_list : List S6Perm :=
  S6_closureList 6
    [S6_C2xA4_transitive_gen_a, S6_C2xA4_transitive_gen_b]

def S6_C2xA4_transitive_set : Finset S6Perm :=
  S6_C2xA4_transitive_list.toFinset

def S6_C2xA4_transitive_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_C2xA4_transitive_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_C2xA4_transitive_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_C2xA4_transitive_list
      (by native_decide))

def S6_C2xA4_transitive_reserve : List Nat :=
  [7, 11, 28, 44, 49, 50]

def S6_C2xA4_transitive_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_C2xA4_transitive_reserve m

def fS6_C2xA4_transitive_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_C2xA4_transitive_mask (concreteMaskOf6 x))

theorem Sym_fS6_C2xA4_transitive_nono_eq :
    Sym fS6_C2xA4_transitive_nono = S6_C2xA4_transitive_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_C2xA4_transitive_nono (x.rightAct σ) =
          (fS6_C2xA4_transitive_nono x).rightAct σ) ↔
        σ ∈ S6_C2xA4_transitive_set
  native_decide +revert

theorem fS6_C2xA4_transitive_nono_noNoType :
    NoNoType fS6_C2xA4_transitive_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 7, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_C2xA4_transitive_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_C2xA4_transitive_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_C2xA4_transitive :
    NoNoRepresentable S6_C2xA4_transitive_subgroup :=
  compileS6NoNoCertificate fS6_C2xA4_transitive_nono Sym_fS6_C2xA4_transitive_nono_eq fS6_C2xA4_transitive_nono_noNoType

def S6_S4_parity_42_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 1 * Equiv.swap (4 : Fin 6) 5

def S6_S4_parity_42_gen_b : S6Perm :=
  (Equiv.swap (0 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 2 *
    Equiv.swap (2 : Fin 6) 3) * Equiv.swap (4 : Fin 6) 5

def S6_S4_parity_42_list : List S6Perm :=
  S6_closureList 6 [S6_S4_parity_42_gen_a, S6_S4_parity_42_gen_b]

def S6_S4_parity_42_set : Finset S6Perm :=
  S6_S4_parity_42_list.toFinset

def S6_S4_parity_42_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_S4_parity_42_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_S4_parity_42_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_S4_parity_42_list
      (by native_decide))

theorem S6_A4_pointStabilizer_le_S4_parity_42 :
    S6_A4_pointStabilizer_subgroup ≤ S6_S4_parity_42_subgroup := by
  intro σ hσ
  change σ ∈ S6_S4_parity_42_set
  change σ ∈ S6_A4_pointStabilizer_set at hσ
  native_decide +revert

theorem S6_odd_swap01_not_mem_S4_parity_42 :
    S6_odd_swap01 ∉ S6_S4_parity_42_subgroup := by
  change S6_odd_swap01 ∉ S6_S4_parity_42_set
  native_decide

theorem not_representable_S6_S4_parity_42 :
    ¬ Representable S6_S4_parity_42_subgroup := by
  rintro ⟨f, hSym⟩
  have hfG : IsGMap S6_S4_parity_42_subgroup f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hfH : IsGMap S6_A4_pointStabilizer_subgroup f := by
    intro σ hσ x
    exact hfG σ (S6_A4_pointStabilizer_le_S4_parity_42 hσ) x
  have hswapSym : S6_odd_swap01 ∈ Sym f :=
    S6_forced_swap_mem_Sym_of_aux
      (G := S6_A4_pointStabilizer_subgroup)
      (S := S6_A4_pointStabilizer_set)
      (by intro σ; rfl) S6_A4_pointStabilizer_swap01_aux hfH
  have hswapG : S6_odd_swap01 ∈ S6_S4_parity_42_subgroup := by
    rw [← hSym]
    exact hswapSym
  exact S6_odd_swap01_not_mem_S4_parity_42 hswapG

def S6_S4_transitive_6a_gen_a : S6Perm :=
  Equiv.swap (2 : Fin 6) 4 * Equiv.swap (3 : Fin 6) 5

def S6_S4_transitive_6a_gen_b : S6Perm :=
  S6_A4_transitive_gen_b

def S6_S4_transitive_6a_gen_c : S6Perm :=
  S6_A4_transitive_gen_a

def S6_S4_transitive_6a_list : List S6Perm :=
  S6_closureList 5
    [S6_S4_transitive_6a_gen_a, S6_S4_transitive_6a_gen_b,
      S6_S4_transitive_6a_gen_c]

def S6_S4_transitive_6a_set : Finset S6Perm :=
  S6_S4_transitive_6a_list.toFinset

def S6_S4_transitive_6a_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_S4_transitive_6a_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_S4_transitive_6a_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_S4_transitive_6a_list
      (by native_decide))

def S6_S4_transitive_6a_reserve : List Nat :=
  [21, 26, 38, 41]

def S6_S4_transitive_6a_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_S4_transitive_6a_reserve m

def fS6_S4_transitive_6a_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_S4_transitive_6a_mask (concreteMaskOf6 x))

theorem Sym_fS6_S4_transitive_6a_nono_eq :
    Sym fS6_S4_transitive_6a_nono = S6_S4_transitive_6a_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_S4_transitive_6a_nono (x.rightAct σ) =
          (fS6_S4_transitive_6a_nono x).rightAct σ) ↔
        σ ∈ S6_S4_transitive_6a_set
  native_decide +revert

theorem fS6_S4_transitive_6a_nono_noNoType :
    NoNoType fS6_S4_transitive_6a_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 21, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_S4_transitive_6a_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_S4_transitive_6a_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_S4_transitive_6a :
    NoNoRepresentable S6_S4_transitive_6a_subgroup :=
  compileS6NoNoCertificate fS6_S4_transitive_6a_nono Sym_fS6_S4_transitive_6a_nono_eq fS6_S4_transitive_6a_nono_noNoType

/-! ## Round 32a finite non-representability audits for the remaining classes -/

def S6_forcedWitnessOfList
    (L : List S6Perm) (indices : List Nat) (x : BoolSeq 6) : S6Perm :=
  L.getD (indices.getD (concreteMaskOf6 x) 0) 1

def S6_forcedCoordWitnessOfList
    (L : List S6Perm) (indices : List Nat) (x : BoolSeq 6)
    (i : Fin 6) : S6Perm :=
  L.getD (indices.getD (6 * concreteMaskOf6 x + i.1) 0) 1

def S6_order18_parity_33_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 4 * Equiv.swap (4 : Fin 6) 5

def S6_order18_parity_33_gen_b : S6Perm :=
  S6_order18_parity_33_gen_a *
    (Equiv.swap (1 : Fin 6) 3 * Equiv.swap (3 : Fin 6) 2)

def S6_order18_parity_33_gen_c : S6Perm :=
  Equiv.swap (0 : Fin 6) 5 * Equiv.swap (2 : Fin 6) 3

def S6_order18_parity_33_list : List S6Perm :=
  S6_closureList 2
    [S6_order18_parity_33_gen_a, S6_order18_parity_33_gen_b,
      S6_order18_parity_33_gen_c]

def S6_order18_parity_33_set : Finset S6Perm :=
  S6_order18_parity_33_list.toFinset

def S6_order18_parity_33_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_order18_parity_33_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_order18_parity_33_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_order18_parity_33_list
      (by native_decide))

def S6_order18_parity_33_forced_swap04_indices : List Nat :=
  [0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4,
    1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
    0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1,
    4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0]

def S6_order18_parity_33_forced_swap04_witness (x : BoolSeq 6) : S6Perm :=
  S6_forcedWitnessOfList S6_order18_parity_33_list
    S6_order18_parity_33_forced_swap04_indices x

theorem S6_order18_parity_33_forced_swap04_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm // a ∈ S6_order18_parity_33_set},
      x.rightAct S6_swap04 = x.rightAct (a : S6Perm) ∧
      ∀ i : Fin 6,
        ∃ γ : {γ : S6Perm // γ ∈ S6_order18_parity_33_set},
          x.rightAct (γ : S6Perm) = x ∧
            (γ : S6Perm) (S6_swap04 i) = (a : S6Perm) i := by
  refine ⟨⟨S6_order18_parity_33_forced_swap04_witness x, ?_⟩, ?_⟩
  · change S6_order18_parity_33_forced_swap04_witness x ∈
      S6_order18_parity_33_set
    native_decide +revert
  · constructor
    · native_decide +revert
    · intro i
      native_decide +revert

theorem S6_swap04_not_mem_order18_parity_33 :
    S6_swap04 ∉ S6_order18_parity_33_subgroup := by
  change S6_swap04 ∉ S6_order18_parity_33_set
  native_decide

theorem not_representable_S6_order18_parity_33 :
    ¬ Representable S6_order18_parity_33_subgroup :=
  S6_not_representable_of_forced_perm_coord_aux S6_swap04
    (G := S6_order18_parity_33_subgroup)
    (S := S6_order18_parity_33_set)
    (by intro σ; rfl)
    S6_order18_parity_33_forced_swap04_aux
    S6_swap04_not_mem_order18_parity_33

def S6_S4_transitive_6b_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 1 *
    Equiv.swap (1 : Fin 6) 3

def S6_S4_transitive_6b_gen_b : S6Perm :=
  (Equiv.swap (0 : Fin 6) 5 * Equiv.swap (5 : Fin 6) 2) *
    (Equiv.swap (1 : Fin 6) 4 * Equiv.swap (4 : Fin 6) 3)

def S6_S4_transitive_6b_list : List S6Perm :=
  S6_closureList 3
    [S6_S4_transitive_6b_gen_a, S6_S4_transitive_6b_gen_b]

def S6_S4_transitive_6b_set : Finset S6Perm :=
  S6_S4_transitive_6b_list.toFinset

def S6_S4_transitive_6b_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_S4_transitive_6b_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_S4_transitive_6b_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_S4_transitive_6b_list
      (by native_decide))

def S6_S4_transitive_6b_forced_swap01_indices : List Nat :=
  [0, 5, 5, 0, 0, 3, 1, 0, 0, 1, 3, 0, 0, 5, 5, 0,
    0, 5, 5, 0, 0, 3, 1, 0, 0, 1, 3, 0, 0, 5, 5, 0,
    0, 5, 5, 0, 0, 3, 1, 0, 0, 1, 3, 0, 0, 5, 5, 0,
    0, 5, 5, 0, 0, 3, 1, 0, 0, 1, 3, 0, 0, 5, 5, 0]

def S6_S4_transitive_6b_forced_swap01_witness (x : BoolSeq 6) : S6Perm :=
  S6_forcedWitnessOfList S6_S4_transitive_6b_list
    S6_S4_transitive_6b_forced_swap01_indices x

theorem S6_S4_transitive_6b_forced_swap01_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm // a ∈ S6_S4_transitive_6b_set},
      x.rightAct S6_odd_swap01 = x.rightAct (a : S6Perm) ∧
      ∀ i : Fin 6,
        ∃ γ : {γ : S6Perm // γ ∈ S6_S4_transitive_6b_set},
          x.rightAct (γ : S6Perm) = x ∧
            (γ : S6Perm) (S6_odd_swap01 i) = (a : S6Perm) i := by
  refine ⟨⟨S6_S4_transitive_6b_forced_swap01_witness x, ?_⟩, ?_⟩
  · change S6_S4_transitive_6b_forced_swap01_witness x ∈
      S6_S4_transitive_6b_set
    native_decide +revert
  · constructor
    · native_decide +revert
    · intro i
      native_decide +revert

theorem S6_swap01_not_mem_S4_transitive_6b :
    S6_odd_swap01 ∉ S6_S4_transitive_6b_subgroup := by
  change S6_odd_swap01 ∉ S6_S4_transitive_6b_set
  native_decide

theorem not_representable_S6_S4_transitive_6b :
    ¬ Representable S6_S4_transitive_6b_subgroup :=
  S6_not_representable_of_forced_perm_coord_aux S6_odd_swap01
    (G := S6_S4_transitive_6b_subgroup)
    (S := S6_S4_transitive_6b_set)
    (by intro σ; rfl)
    S6_S4_transitive_6b_forced_swap01_aux
    S6_swap01_not_mem_S4_transitive_6b

def S6_order36_transitive_6a_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 5 *
    Equiv.swap (5 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 4 *
    Equiv.swap (4 : Fin 6) 3

def S6_order36_transitive_6a_gen_b : S6Perm :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 4 *
    Equiv.swap (4 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 5 *
    Equiv.swap (5 : Fin 6) 3

def S6_order36_transitive_6a_gen_c : S6Perm :=
  Equiv.swap (0 : Fin 6) 4 * Equiv.swap (4 : Fin 6) 5

def S6_order36_transitive_6a_list : List S6Perm :=
  S6_closureList 2
    [S6_order36_transitive_6a_gen_a, S6_order36_transitive_6a_gen_b,
      S6_order36_transitive_6a_gen_c]

def S6_order36_transitive_6a_set : Finset S6Perm :=
  S6_order36_transitive_6a_list.toFinset

def S6_order36_transitive_6a_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_order36_transitive_6a_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_order36_transitive_6a_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_order36_transitive_6a_list
      (by native_decide))

def S6_order36_transitive_6a_forced_swap04_indices : List Nat :=
  [0, 6, 0, 6, 0, 5, 0, 6, 0, 1, 0, 6, 0, 6, 0, 6,
    3, 0, 3, 0, 2, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0,
    0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 2, 0, 3, 0, 3,
    6, 0, 6, 0, 6, 0, 1, 0, 6, 0, 5, 0, 6, 0, 6, 0]

def S6_order36_transitive_6a_forced_swap04_witness (x : BoolSeq 6) : S6Perm :=
  S6_forcedWitnessOfList S6_order36_transitive_6a_list
    S6_order36_transitive_6a_forced_swap04_indices x

theorem S6_order36_transitive_6a_forced_swap04_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm // a ∈ S6_order36_transitive_6a_set},
      x.rightAct S6_swap04 = x.rightAct (a : S6Perm) ∧
      ∀ i : Fin 6,
        ∃ γ : {γ : S6Perm // γ ∈ S6_order36_transitive_6a_set},
          x.rightAct (γ : S6Perm) = x ∧
            (γ : S6Perm) (S6_swap04 i) = (a : S6Perm) i := by
  refine ⟨⟨S6_order36_transitive_6a_forced_swap04_witness x, ?_⟩, ?_⟩
  · change S6_order36_transitive_6a_forced_swap04_witness x ∈
      S6_order36_transitive_6a_set
    native_decide +revert
  · constructor
    · native_decide +revert
    · intro i
      native_decide +revert

theorem S6_swap04_not_mem_order36_transitive_6a :
    S6_swap04 ∉ S6_order36_transitive_6a_subgroup := by
  change S6_swap04 ∉ S6_order36_transitive_6a_set
  native_decide

theorem not_representable_S6_order36_transitive_6a :
    ¬ Representable S6_order36_transitive_6a_subgroup :=
  S6_not_representable_of_forced_perm_coord_aux S6_swap04
    (G := S6_order36_transitive_6a_subgroup)
    (S := S6_order36_transitive_6a_set)
    (by intro σ; rfl)
    S6_order36_transitive_6a_forced_swap04_aux
    S6_swap04_not_mem_order36_transitive_6a

def S6_order36_transitive_6b_gen_a : S6Perm :=
  (Equiv.swap (0 : Fin 6) 3 * Equiv.swap (3 : Fin 6) 4 *
    Equiv.swap (4 : Fin 6) 2) * Equiv.swap (1 : Fin 6) 5

def S6_order36_transitive_6b_gen_b : S6Perm :=
  Equiv.swap (0 : Fin 6) 4 * Equiv.swap (4 : Fin 6) 5

def S6_order36_transitive_6b_list : List S6Perm :=
  S6_closureList 3
    [S6_order36_transitive_6b_gen_a, S6_order36_transitive_6b_gen_b]

def S6_order36_transitive_6b_set : Finset S6Perm :=
  S6_order36_transitive_6b_list.toFinset

def S6_order36_transitive_6b_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_order36_transitive_6b_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_order36_transitive_6b_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_order36_transitive_6b_list
      (by native_decide))

def S6_order36_transitive_6b_forced_swap04_indices : List Nat :=
  [0, 4, 0, 4, 0, 1, 0, 4, 0, 3, 0, 4, 0, 4, 0, 4,
    2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 0,
    0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2,
    4, 0, 4, 0, 4, 0, 3, 0, 4, 0, 1, 0, 4, 0, 4, 0]

def S6_order36_transitive_6b_forced_swap04_witness (x : BoolSeq 6) : S6Perm :=
  S6_forcedWitnessOfList S6_order36_transitive_6b_list
    S6_order36_transitive_6b_forced_swap04_indices x

theorem S6_order36_transitive_6b_forced_swap04_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm // a ∈ S6_order36_transitive_6b_set},
      x.rightAct S6_swap04 = x.rightAct (a : S6Perm) ∧
      ∀ i : Fin 6,
        ∃ γ : {γ : S6Perm // γ ∈ S6_order36_transitive_6b_set},
          x.rightAct (γ : S6Perm) = x ∧
            (γ : S6Perm) (S6_swap04 i) = (a : S6Perm) i := by
  refine ⟨⟨S6_order36_transitive_6b_forced_swap04_witness x, ?_⟩, ?_⟩
  · change S6_order36_transitive_6b_forced_swap04_witness x ∈
      S6_order36_transitive_6b_set
    native_decide +revert
  · constructor
    · native_decide +revert
    · intro i
      native_decide +revert

theorem S6_swap04_not_mem_order36_transitive_6b :
    S6_swap04 ∉ S6_order36_transitive_6b_subgroup := by
  change S6_swap04 ∉ S6_order36_transitive_6b_set
  native_decide

theorem not_representable_S6_order36_transitive_6b :
    ¬ Representable S6_order36_transitive_6b_subgroup :=
  S6_not_representable_of_forced_perm_coord_aux S6_swap04
    (G := S6_order36_transitive_6b_subgroup)
    (S := S6_order36_transitive_6b_set)
    (by intro σ; rfl)
    S6_order36_transitive_6b_forced_swap04_aux
    S6_swap04_not_mem_order36_transitive_6b

def S6_S5_transitive_PGL_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 3 * Equiv.swap (3 : Fin 6) 2 *
    Equiv.swap (2 : Fin 6) 1

def S6_S5_transitive_PGL_gen_b : S6Perm :=
  Equiv.swap (0 : Fin 6) 3 * Equiv.swap (1 : Fin 6) 5 *
    Equiv.swap (2 : Fin 6) 4

def S6_S5_transitive_PGL_eta : S6Perm :=
  S6_S5_transitive_PGL_gen_b

def S6_S5_transitive_PGL_list : List S6Perm :=
  PSL_2_5_list ++
    PSL_2_5_list.map (fun σ => σ * S6_S5_transitive_PGL_eta)

def S6_S5_transitive_PGL_set : Finset S6Perm :=
  Finset.univ.filter (fun σ : S6Perm =>
    σ ∈ PSL_2_5_set ∨
      σ * S6_S5_transitive_PGL_eta⁻¹ ∈ PSL_2_5_set)

theorem S6_PSL_2_5_set_mul_mem {a b : S6Perm}
    (ha : a ∈ PSL_2_5_set) (hb : b ∈ PSL_2_5_set) :
    a * b ∈ PSL_2_5_set := by
  change a * b ∈ PSL_2_5_subgroup
  exact PSL_2_5_subgroup.mul_mem
    (by change a ∈ PSL_2_5_set; exact ha)
    (by change b ∈ PSL_2_5_set; exact hb)

theorem S6_PSL_2_5_set_inv_mem {a : S6Perm}
    (ha : a ∈ PSL_2_5_set) :
    a⁻¹ ∈ PSL_2_5_set := by
  change a⁻¹ ∈ PSL_2_5_subgroup
  exact PSL_2_5_subgroup.inv_mem
    (by change a ∈ PSL_2_5_set; exact ha)

theorem S6_S5_transitive_PGL_eta_normalizes_PSL
    {σ : S6Perm} (hσ : σ ∈ PSL_2_5_set) :
    S6_S5_transitive_PGL_eta * σ * S6_S5_transitive_PGL_eta⁻¹ ∈
      PSL_2_5_set := by
  native_decide +revert

theorem S6_S5_transitive_PGL_eta_sq_mem_PSL :
    S6_S5_transitive_PGL_eta * S6_S5_transitive_PGL_eta ∈
      PSL_2_5_set := by
  native_decide

def S6_S5_transitive_PGL_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_S5_transitive_PGL_set
    (by
      simp only [S6_S5_transitive_PGL_set, Finset.mem_filter, Finset.mem_univ,
        true_and]
      left
      change (1 : S6Perm) ∈ PSL_2_5_subgroup
      exact PSL_2_5_subgroup.one_mem)
    (by
      intro a b ha hb
      simp only [S6_S5_transitive_PGL_set, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha hb ⊢
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (S6_PSL_2_5_set_mul_mem ha hb)
      · right
        have h :
            (a * b) * S6_S5_transitive_PGL_eta⁻¹ =
              a * (b * S6_S5_transitive_PGL_eta⁻¹) := by
          group
        rw [h]
        exact S6_PSL_2_5_set_mul_mem ha hb
      · right
        have hnorm := S6_S5_transitive_PGL_eta_normalizes_PSL hb
        have h :
            (a * b) * S6_S5_transitive_PGL_eta⁻¹ =
              (a * S6_S5_transitive_PGL_eta⁻¹) *
                (S6_S5_transitive_PGL_eta * b *
                  S6_S5_transitive_PGL_eta⁻¹) := by
          group
        rw [h]
        exact S6_PSL_2_5_set_mul_mem ha hnorm
      · left
        have hnorm := S6_S5_transitive_PGL_eta_normalizes_PSL hb
        have heta2 := S6_S5_transitive_PGL_eta_sq_mem_PSL
        have h :
            a * b =
              (a * S6_S5_transitive_PGL_eta⁻¹) *
                (S6_S5_transitive_PGL_eta *
                  (b * S6_S5_transitive_PGL_eta⁻¹) *
                  S6_S5_transitive_PGL_eta⁻¹) *
                (S6_S5_transitive_PGL_eta *
                  S6_S5_transitive_PGL_eta) := by
          group
        rw [h]
        exact S6_PSL_2_5_set_mul_mem
          (S6_PSL_2_5_set_mul_mem ha hnorm) heta2)
    (by
      intro a ha
      simp only [S6_S5_transitive_PGL_set, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha ⊢
      native_decide +revert)

def S6_S5_transitive_PGL_forced_swap01_indices : List Nat :=
  [0, 4, 2, 0, 0, 17, 7, 0, 0, 5, 10, 0, 0, 72, 70, 0,
    0, 15, 22, 0, 0, 10, 5, 0, 0, 63, 62, 0, 0, 2, 14, 0,
    0, 14, 2, 0, 0, 62, 63, 0, 0, 5, 10, 0, 0, 22, 15, 0,
    0, 70, 72, 0, 0, 10, 5, 0, 0, 7, 17, 0, 0, 2, 4, 0]

def S6_S5_transitive_PGL_forced_swap01_coordIndices : List Nat :=
  [4, 2, 0, 0, 0, 0, 6, 0, 6, 21, 6, 8, 0, 33, 33, 13,
    20, 0, 22, 22, 0, 0, 0, 0, 22, 22, 0, 0, 0, 0, 24, 24,
    24, 92, 0, 71, 47, 19, 47, 64, 0, 64, 22, 22, 0, 0, 0, 0,
    29, 16, 0, 0, 0, 0, 47, 19, 60, 19, 107, 0, 34, 20, 75, 34,
    75, 0, 40, 32, 0, 0, 0, 0, 73, 70, 0, 0, 0, 0, 24, 24,
    38, 19, 42, 19, 0, 11, 0, 0, 11, 11, 74, 91, 0, 0, 0, 0,
    22, 22, 0, 0, 0, 0, 34, 20, 0, 69, 20, 69, 0, 0, 0, 71,
    0, 68, 22, 22, 0, 0, 0, 0, 22, 22, 0, 0, 0, 0, 37, 37,
    24, 31, 36, 0, 44, 44, 36, 41, 1, 0, 22, 22, 0, 0, 0, 0,
    63, 63, 0, 0, 0, 0, 0, 0, 20, 35, 23, 20, 1, 1, 39, 34,
    43, 34, 63, 63, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 24,
    106, 46, 84, 0, 0, 1, 82, 55, 85, 1, 18, 2, 0, 0, 0, 0,
    18, 2, 0, 0, 0, 0, 0, 1, 82, 55, 85, 1, 0, 24, 106, 46,
    84, 0, 4, 14, 0, 0, 0, 0, 63, 63, 0, 0, 0, 0, 1, 1,
    39, 34, 43, 34, 0, 0, 20, 35, 23, 20, 63, 63, 0, 0, 0, 0,
    22, 22, 0, 0, 0, 0, 44, 44, 36, 41, 1, 0, 37, 37, 24, 31,
    36, 0, 22, 22, 0, 0, 0, 0, 22, 22, 0, 0, 0, 0, 0, 0,
    0, 71, 0, 68, 34, 20, 0, 69, 20, 69, 22, 22, 0, 0, 0, 0,
    74, 91, 0, 0, 0, 0, 0, 11, 0, 0, 11, 11, 24, 24, 38, 19,
    42, 19, 73, 70, 0, 0, 0, 0, 40, 32, 0, 0, 0, 0, 34, 20,
    75, 34, 75, 0, 47, 19, 60, 19, 107, 0, 29, 16, 0, 0, 0, 0,
    22, 22, 0, 0, 0, 0, 47, 19, 47, 64, 0, 64, 24, 24, 24, 92,
    0, 71, 22, 22, 0, 0, 0, 0, 22, 22, 0, 0, 0, 0, 0, 33,
    33, 13, 20, 0, 6, 0, 6, 21, 6, 8, 4, 2, 0, 0, 0, 0]

def S6_S5_transitive_PGL_forced_swap01_witness (x : BoolSeq 6) : S6Perm :=
  S6_forcedWitnessOfList S6_S5_transitive_PGL_list
    S6_S5_transitive_PGL_forced_swap01_indices x

def S6_S5_transitive_PGL_forced_swap01_coordWitness
    (x : BoolSeq 6) (i : Fin 6) : S6Perm :=
  S6_forcedCoordWitnessOfList S6_S5_transitive_PGL_list
    S6_S5_transitive_PGL_forced_swap01_coordIndices x i

theorem S6_S5_transitive_PGL_forced_swap01_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm // a ∈ S6_S5_transitive_PGL_set},
      x.rightAct S6_odd_swap01 = x.rightAct (a : S6Perm) ∧
      ∀ i : Fin 6,
        ∃ γ : {γ : S6Perm // γ ∈ S6_S5_transitive_PGL_set},
          x.rightAct (γ : S6Perm) = x ∧
            (γ : S6Perm) (S6_odd_swap01 i) = (a : S6Perm) i := by
  refine ⟨⟨S6_S5_transitive_PGL_forced_swap01_witness x, ?_⟩, ?_⟩
  · change S6_S5_transitive_PGL_forced_swap01_witness x ∈
      S6_S5_transitive_PGL_set
    native_decide +revert
  · constructor
    · native_decide +revert
    · intro i
      refine ⟨⟨S6_S5_transitive_PGL_forced_swap01_coordWitness x i, ?_⟩, ?_, ?_⟩
      · change S6_S5_transitive_PGL_forced_swap01_coordWitness x i ∈
          S6_S5_transitive_PGL_set
        native_decide +revert
      · native_decide +revert
      · native_decide +revert

theorem S6_swap01_not_mem_S5_transitive_PGL :
    S6_odd_swap01 ∉ S6_S5_transitive_PGL_subgroup := by
  change S6_odd_swap01 ∉ S6_S5_transitive_PGL_set
  native_decide

theorem not_representable_S6_S5_transitive_PGL :
    ¬ Representable S6_S5_transitive_PGL_subgroup :=
  S6_not_representable_of_forced_perm_coord_aux S6_odd_swap01
    (G := S6_S5_transitive_PGL_subgroup)
    (S := S6_S5_transitive_PGL_set)
    (by intro σ; rfl)
    S6_S5_transitive_PGL_forced_swap01_aux
    S6_swap01_not_mem_S5_transitive_PGL

def S6_S3_wr_C2_gen_a : S6Perm :=
  Equiv.swap (0 : Fin 6) 3 * Equiv.swap (3 : Fin 6) 5 *
    Equiv.swap (5 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 4 *
    Equiv.swap (4 : Fin 6) 2

def S6_S3_wr_C2_gen_b : S6Perm :=
  Equiv.swap (4 : Fin 6) 5

def S6_S3_wr_C2_left_cycle : S6Perm :=
  Equiv.swap (1 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 3

def S6_S3_wr_C2_left_reflection : S6Perm :=
  Equiv.swap (2 : Fin 6) 3

def S6_S3_wr_C2_right_cycle : S6Perm :=
  Equiv.swap (0 : Fin 6) 4 * Equiv.swap (4 : Fin 6) 5

def S6_S3_wr_C2_right_reflection : S6Perm :=
  Equiv.swap (4 : Fin 6) 5

def S6_S3_wr_C2_blockSwap : S6Perm :=
  Equiv.swap (1 : Fin 6) 0 * Equiv.swap (2 : Fin 6) 4 *
    Equiv.swap (3 : Fin 6) 5

def S6_S3_wr_C2_leftList : List S6Perm :=
  concreteDihedralList S6_S3_wr_C2_left_cycle
    S6_S3_wr_C2_left_reflection 3

def S6_S3_wr_C2_rightList : List S6Perm :=
  concreteDihedralList S6_S3_wr_C2_right_cycle
    S6_S3_wr_C2_right_reflection 3

def S6_S3_wr_C2_baseList : List S6Perm :=
  S6_S3_wr_C2_leftList.flatMap (fun σ =>
    S6_S3_wr_C2_rightList.map (fun τ => σ * τ))

def S6_S3_wr_C2_list : List S6Perm :=
  S6_S3_wr_C2_baseList ++
    S6_S3_wr_C2_baseList.map (fun σ => σ * S6_S3_wr_C2_blockSwap)

def S6_S3_wr_C2_reserve : List Nat :=
  [14, 49]

def S6_S3_wr_C2_set : Finset S6Perm :=
  S6_S3_wr_C2_list.toFinset

def S6_S3_wr_C2_subgroup : Subgroup S6Perm :=
  concreteSubgroupOfFinset S6_S3_wr_C2_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S6_S3_wr_C2_list
      (by native_decide))
    (concrete_inv_mem_of_list_audit S6_S3_wr_C2_list
      (by native_decide))

def S6_S3_wr_C2_mask (m : Nat) : Nat :=
  S6_reserveNoNoMask S6_S3_wr_C2_reserve m

def fS6_S3_wr_C2_nono : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6)
    (S6_S3_wr_C2_mask (concreteMaskOf6 x))

theorem Sym_fS6_S3_wr_C2_nono_eq :
    Sym fS6_S3_wr_C2_nono = S6_S3_wr_C2_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS6_S3_wr_C2_nono (x.rightAct σ) =
          (fS6_S3_wr_C2_nono x).rightAct σ) ↔
        σ ∈ S6_S3_wr_C2_set
  native_decide +revert

theorem fS6_S3_wr_C2_nono_noNoType :
    NoNoType fS6_S3_wr_C2_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 14, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_S3_wr_C2_nono_eq]
    change ∃ σ : S6Perm, σ ∈ S6_S3_wr_C2_set ∧
      σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S6_S3_wr_C2 :
    NoNoRepresentable S6_S3_wr_C2_subgroup :=
  compileS6NoNoCertificate fS6_S3_wr_C2_nono Sym_fS6_S3_wr_C2_nono_eq fS6_S3_wr_C2_nono_noNoType

def S6_top_subgroup : Subgroup S6Perm :=
  ⊤

theorem NoNoRepresentable_S6_top :
    NoNoRepresentable S6_top_subgroup :=
  NoNoRepresentable_S_6

end DirectN6

/-!
The predicate below records one concrete representative for each of the 56
Sage conjugacy classes of subgroups of `S₆`.  It is still a representative
surface, not a proof that every arbitrary `Subgroup S6Perm` is conjugate to one
of these carriers.
-/
inductive InLibraryConjugacyRepresentative : Subgroup S6Perm → Prop where
  | trivial :
      InLibraryConjugacyRepresentative (⊥ : Subgroup S6Perm)
  | c2_transposition :
      InLibraryConjugacyRepresentative DirectN6.S6_C2_transposition_subgroup
  | c2_doubleTransposition :
      InLibraryConjugacyRepresentative DirectN6.S6_C2_doubleTransposition_subgroup
  | c2_tripleTransposition :
      InLibraryConjugacyRepresentative DirectN6.S6_C2_tripleTransposition_subgroup
  | c2_tripleTransposition_cyclic :
      InLibraryConjugacyRepresentative
        DirectN6.S6_C2_tripleTransposition_cyclic_subgroup
  | c2_doubleTransposition_times_c2 :
      InLibraryConjugacyRepresentative
        DirectN6.S6_C2_doubleTransposition_times_C2_subgroup
  | c3 :
      InLibraryConjugacyRepresentative DirectN6.S6_C3_subgroup
  | c3_diagonal_33 :
      InLibraryConjugacyRepresentative DirectN6.S6_C3_diagonal_33_subgroup
  | c3_times_c3 :
      InLibraryConjugacyRepresentative DirectN6.S6_C3_times_C3_subgroup
  | c3_times_s3 :
      InLibraryConjugacyRepresentative DirectN6.S6_C3_times_S3_subgroup
  | c4 :
      InLibraryConjugacyRepresentative DirectN6.S6_C4_subgroup
  | c4_twist_42 :
      InLibraryConjugacyRepresentative DirectN6.S6_C4_twist_42_subgroup
  | c4_times_c2 :
      InLibraryConjugacyRepresentative DirectN6.S6_C4_times_C2_subgroup
  | c5 :
      InLibraryConjugacyRepresentative DirectN6.S6_C5_subgroup
  | c6_cycle :
      InLibraryConjugacyRepresentative DirectN6.S6_C6_cycle_subgroup
  | c6_three_two :
      InLibraryConjugacyRepresentative DirectN6.S6_C6_three_two_subgroup
  | v4_product :
      InLibraryConjugacyRepresentative DirectN6.S6_V4_product_subgroup
  | v4_normal :
      InLibraryConjugacyRepresentative DirectN6.S6_V4_normal_subgroup
  | v4_normal_times_c2 :
      InLibraryConjugacyRepresentative DirectN6.S6_V4_normal_times_C2_subgroup
  | v4_threePair_even :
      InLibraryConjugacyRepresentative DirectN6.S6_V4_threePair_even_subgroup
  | v4_doubleTriple :
      InLibraryConjugacyRepresentative DirectN6.S6_V4_doubleTriple_subgroup
  | s3_fixing_three :
      InLibraryConjugacyRepresentative DirectN6.S6_S3_fixing_three_subgroup
  | s3_times_c2 :
      InLibraryConjugacyRepresentative DirectN6.S6_S3_times_C2_subgroup
  | s3_times_s3 :
      InLibraryConjugacyRepresentative DirectN6.S6_S3_times_S3_subgroup
  | s3_regular_transitive :
      InLibraryConjugacyRepresentative DirectN6.S6_S3_regular_transitive_subgroup
  | s3_diagonal_33 :
      InLibraryConjugacyRepresentative DirectN6.S6_S3_diagonal_33_subgroup
  | s4_fixing_two :
      InLibraryConjugacyRepresentative DirectN6.S6_S4_fixing_two_subgroup
  | s4_times_c2 :
      InLibraryConjugacyRepresentative DirectN6.S6_S4_times_C2_subgroup
  | s5_pointStabilizer :
      InLibraryConjugacyRepresentative DirectN6.S6_S5_pointStabilizer_subgroup
  | a4_pointStabilizer :
      InLibraryConjugacyRepresentative DirectN6.S6_A4_pointStabilizer_subgroup
  | a4_times_c2 :
      InLibraryConjugacyRepresentative DirectN6.S6_A4_times_C2_subgroup
  | a5_pointStabilizer :
      InLibraryConjugacyRepresentative DirectN6.S6_A5_pointStabilizer_subgroup
  | a6 :
      InLibraryConjugacyRepresentative DirectN6.S6_A6_subgroup
  | f20_pointStabilizer :
      InLibraryConjugacyRepresentative DirectN6.S6_F20_pointStabilizer_subgroup
  | diagonalS3_padded :
      InLibraryConjugacyRepresentative DirectN6.S6_diagonalS3_padded_subgroup
  | d4 :
      InLibraryConjugacyRepresentative DirectN6.S6_D4_subgroup
  | d4_times_c2 :
      InLibraryConjugacyRepresentative DirectN6.S6_D4_times_C2_subgroup
  | d5 :
      InLibraryConjugacyRepresentative DirectN6.S6_D5_subgroup
  | d6 :
      InLibraryConjugacyRepresentative DirectN6.S6_D6_subgroup
  | psl_2_5 :
      InLibraryConjugacyRepresentative DirectN6.S6_PSL_2_5_subgroup
  | c3_wr_c2 :
      InLibraryConjugacyRepresentative DirectN6.S6_C3_wr_C2_subgroup
  | order18_parity_33 :
      InLibraryConjugacyRepresentative DirectN6.S6_order18_parity_33_subgroup
  | s2_wr_s3 :
      InLibraryConjugacyRepresentative DirectN6.S6_S2_wr_S3_subgroup
  | order8_imprimitive_42a :
      InLibraryConjugacyRepresentative DirectN6.S6_order8_imprimitive_42a_subgroup
  | order8_imprimitive_42b :
      InLibraryConjugacyRepresentative DirectN6.S6_order8_imprimitive_42b_subgroup
  | order8_imprimitive_42c :
      InLibraryConjugacyRepresentative DirectN6.S6_order8_imprimitive_42c_subgroup
  | a4_transitive :
      InLibraryConjugacyRepresentative DirectN6.S6_A4_transitive_subgroup
  | c2xa4_transitive :
      InLibraryConjugacyRepresentative DirectN6.S6_C2xA4_transitive_subgroup
  | s4_parity_42 :
      InLibraryConjugacyRepresentative DirectN6.S6_S4_parity_42_subgroup
  | s4_transitive_6a :
      InLibraryConjugacyRepresentative DirectN6.S6_S4_transitive_6a_subgroup
  | s4_transitive_6b :
      InLibraryConjugacyRepresentative DirectN6.S6_S4_transitive_6b_subgroup
  | order36_transitive_6a :
      InLibraryConjugacyRepresentative DirectN6.S6_order36_transitive_6a_subgroup
  | order36_transitive_6b :
      InLibraryConjugacyRepresentative DirectN6.S6_order36_transitive_6b_subgroup
  | s5_transitive_PGL :
      InLibraryConjugacyRepresentative DirectN6.S6_S5_transitive_PGL_subgroup
  | s3_wr_c2 :
      InLibraryConjugacyRepresentative DirectN6.S6_S3_wr_C2_subgroup
  | top :
      InLibraryConjugacyRepresentative DirectN6.S6_top_subgroup

theorem Q2NonoConjecture_at_n_eq_6_for_library_conjugacy_representatives :
    ∀ (G : Subgroup (Equiv.Perm (Fin 6))),
      InLibraryConjugacyRepresentative G →
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hcov _hGne _hRep
  cases hcov
  case trivial => exact False.elim (_hGne rfl)
  case c2_transposition => exact DirectN6.NoNoRepresentable_S6_C2_transposition
  case c2_doubleTransposition => exact DirectN6.NoNoRepresentable_S6_C2_doubleTransposition
  case c2_tripleTransposition => exact DirectN6.NoNoRepresentable_S6_C2_tripleTransposition
  case c2_tripleTransposition_cyclic => exact DirectN6.NoNoRepresentable_S6_C2_tripleTransposition_cyclic
  case c2_doubleTransposition_times_c2 => exact DirectN6.NoNoRepresentable_S6_C2_doubleTransposition_times_C2
  case c3 => exact DirectN6.NoNoRepresentable_S6_C3
  case c3_diagonal_33 => exact DirectN6.NoNoRepresentable_S6_C3_diagonal_33
  case c3_times_c3 => exact DirectN6.NoNoRepresentable_S6_C3_times_C3
  case c3_times_s3 => exact DirectN6.NoNoRepresentable_S6_C3_times_S3
  case c4 => exact DirectN6.NoNoRepresentable_S6_C4
  case c4_twist_42 => exact DirectN6.NoNoRepresentable_S6_C4_twist_42
  case c4_times_c2 => exact DirectN6.NoNoRepresentable_S6_C4_times_C2
  case c5 => exact DirectN6.NoNoRepresentable_S6_C5
  case c6_cycle => exact DirectN6.NoNoRepresentable_S6_C6_cycle
  case c6_three_two => exact DirectN6.NoNoRepresentable_S6_C6_three_two
  case v4_product => exact DirectN6.NoNoRepresentable_S6_V4_product
  case v4_normal => exact DirectN6.NoNoRepresentable_S6_V4_normal
  case v4_normal_times_c2 => exact DirectN6.NoNoRepresentable_S6_V4_normal_times_C2
  case v4_threePair_even => exact DirectN6.NoNoRepresentable_S6_V4_threePair_even
  case v4_doubleTriple => exact DirectN6.NoNoRepresentable_S6_V4_doubleTriple
  case s3_fixing_three => exact DirectN6.NoNoRepresentable_S6_S3_fixing_three
  case s3_times_c2 => exact DirectN6.NoNoRepresentable_S6_S3_times_C2
  case s3_times_s3 => exact DirectN6.NoNoRepresentable_S6_S3_times_S3
  case s3_regular_transitive => exact DirectN6.NoNoRepresentable_S6_S3_regular_transitive
  case s3_diagonal_33 => exact DirectN6.NoNoRepresentable_S6_S3_diagonal_33
  case s4_fixing_two => exact DirectN6.NoNoRepresentable_S6_S4_fixing_two
  case s4_times_c2 => exact DirectN6.NoNoRepresentable_S6_S4_times_C2
  case s5_pointStabilizer => exact DirectN6.NoNoRepresentable_S6_S5_pointStabilizer
  case a4_pointStabilizer => exact False.elim (DirectN6.not_representable_S6_A4_pointStabilizer _hRep)
  case a4_times_c2 => exact False.elim (DirectN6.not_representable_S6_A4_times_C2 _hRep)
  case a5_pointStabilizer => exact False.elim (DirectN6.not_representable_S6_A5_pointStabilizer _hRep)
  case a6 => exact False.elim (DirectN6.not_representable_S6_A6 _hRep)
  case f20_pointStabilizer => exact DirectN6.NoNoRepresentable_S6_F20_pointStabilizer
  case diagonalS3_padded => exact DirectN6.NoNoRepresentable_S6_diagonalS3_padded
  case d4 => exact DirectN6.NoNoRepresentable_S6_D4
  case d4_times_c2 => exact DirectN6.NoNoRepresentable_S6_D4_times_C2
  case d5 => exact DirectN6.NoNoRepresentable_S6_D5
  case d6 => exact DirectN6.NoNoRepresentable_S6_D6
  case psl_2_5 => exact DirectN6.NoNoRepresentable_S6_PSL_2_5
  case c3_wr_c2 => exact DirectN6.NoNoRepresentable_S6_C3_wr_C2
  case order18_parity_33 => exact False.elim (DirectN6.not_representable_S6_order18_parity_33 _hRep)
  case s2_wr_s3 => exact DirectN6.NoNoRepresentable_S6_S2_wr_S3
  case order8_imprimitive_42a => exact DirectN6.NoNoRepresentable_S6_order8_imprimitive_42a
  case order8_imprimitive_42b => exact DirectN6.NoNoRepresentable_S6_order8_imprimitive_42b
  case order8_imprimitive_42c => exact DirectN6.NoNoRepresentable_S6_order8_imprimitive_42c
  case a4_transitive => exact DirectN6.NoNoRepresentable_S6_A4_transitive
  case c2xa4_transitive => exact DirectN6.NoNoRepresentable_S6_C2xA4_transitive
  case s4_parity_42 => exact False.elim (DirectN6.not_representable_S6_S4_parity_42 _hRep)
  case s4_transitive_6a => exact DirectN6.NoNoRepresentable_S6_S4_transitive_6a
  case s4_transitive_6b => exact False.elim (DirectN6.not_representable_S6_S4_transitive_6b _hRep)
  case order36_transitive_6a => exact False.elim (DirectN6.not_representable_S6_order36_transitive_6a _hRep)
  case order36_transitive_6b => exact False.elim (DirectN6.not_representable_S6_order36_transitive_6b _hRep)
  case s5_transitive_PGL => exact False.elim (DirectN6.not_representable_S6_S5_transitive_PGL _hRep)
  case s3_wr_c2 => exact DirectN6.NoNoRepresentable_S6_S3_wr_C2
  case top => exact DirectN6.NoNoRepresentable_S6_top

/-- Alias with the requested round-32a name for the complete 56-representative
surface.  This is not an arbitrary-subgroup classifier. -/
theorem Q2NonoConjecture_at_n_eq_6_full :
    ∀ (G : Subgroup (Equiv.Perm (Fin 6))),
      InLibraryConjugacyRepresentative G →
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  exact Q2NonoConjecture_at_n_eq_6_for_library_conjugacy_representatives

/-! ## Conditional transport from representatives to all conjugates -/

theorem representable_permCongr {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : Representable G) :
    Representable
      (G.map (Equiv.permCongrHom e :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin m))) :=
  BooleanQ2.Representable_permCongr e G hG

theorem representable_conjMap {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hG : Representable G) :
    Representable
      (G.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) :=
  BooleanQ2.Representable_conjMap G σ hG

theorem conjugate_map_conj_cancel {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
      Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))).map
      ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)) = G :=
  BooleanQ2.conjugate_map_conj_cancel G σ

def S6ConjugacyRepresentativeCovered : Prop :=
  ∀ G : Subgroup S6Perm,
    ∃ H : Subgroup S6Perm,
      InLibraryConjugacyRepresentative H ∧
        ∃ σ : S6Perm,
          G =
            H.map ((MulAut.conj σ⁻¹ : MulAut S6Perm) :
              S6Perm →* S6Perm)

theorem Q2NonoConjecture_at_n_eq_6_true_full_of_conjugacy_covered
    (hcovered : S6ConjugacyRepresentativeCovered) :
    ∀ (G : Subgroup S6Perm),
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hGne hRep
  rcases hcovered G with ⟨H, hHcov, σ, hG⟩
  have hHne : H ≠ ⊥ := by
    intro hHbot
    apply hGne
    rw [hG, hHbot]
    ext τ
    simp
  have hRepH : Representable H := by
    rw [hG] at hRep
    exact (BooleanQ2.Representable_conjugate_iff H σ).1 hRep
  have hNoNoH :
      NoNoRepresentable H :=
    Q2NonoConjecture_at_n_eq_6_for_library_conjugacy_representatives
      H hHcov hHne hRepH
  rw [hG]
  exact NoNoRepresentable_conjugate H σ hNoNoH

end PermGroupBoolean.Q2nono

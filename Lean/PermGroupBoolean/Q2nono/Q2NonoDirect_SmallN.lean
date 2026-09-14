import PermGroupBoolean.Q2nono.Statement
import PermGroupBoolean.Q2nono.ConcreteBaseCases_C2
import PermGroupBoolean.Q2nono.ConcreteBaseCases_Cyclic
import PermGroupBoolean.Q2nono.ConcreteBaseCases_NonCyclic
import PermGroupBoolean.Q2nono.StructuralClosures_Padding
import PermGroupBoolean.Q2nono.StructuralTransport_Conjugate
import Mathlib.Tactic

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-!
# Direct small-degree Q2nono cases

This file closes the stronger no-no conjecture for permutation groups on
`Fin n` with `n <= 3`.  The subgroup classification is done directly from the
six elements of `S_3`; no global `Subgroup` enumeration instance is needed.
-/

abbrev PermFin (n : ℕ) := Equiv.Perm (Fin n)

def transposition01 : PermFin 3 := Equiv.swap 0 1
def transposition02 : PermFin 3 := Equiv.swap 0 2
def transposition12 : PermFin 3 := Equiv.swap 1 2

def C2_01_subgroup : Subgroup (PermFin 3) where
  carrier := {σ | σ = 1 ∨ σ = transposition01}
  one_mem' := by exact Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    native_decide +revert
  inv_mem' := by
    intro a ha
    native_decide +revert

def C2_02_subgroup : Subgroup (PermFin 3) where
  carrier := {σ | σ = 1 ∨ σ = transposition02}
  one_mem' := by exact Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    native_decide +revert
  inv_mem' := by
    intro a ha
    native_decide +revert

def C2_12_subgroup : Subgroup (PermFin 3) where
  carrier := {σ | σ = 1 ∨ σ = transposition12}
  one_mem' := by exact Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    native_decide +revert
  inv_mem' := by
    intro a ha
    native_decide +revert

/-! ## The three transposition subgroups on `Fin 3` -/

def fC2_01_nono : BoolSeq 3 → BoolSeq 3 :=
  BooleanQ2.StructuralProduct.productFunction
    BooleanQ2.fC2_nono
    (BooleanQ2.StructuralPadding.rigidPadFunction (n := 1))

def fC2_02_nono : BoolSeq 3 → BoolSeq 3 :=
  BooleanQ2.relabelFunction (Equiv.swap (1 : Fin 3) (2 : Fin 3)) fC2_01_nono

def fC2_12_nono : BoolSeq 3 → BoolSeq 3 :=
  BooleanQ2.relabelFunction (Equiv.swap (0 : Fin 3) (2 : Fin 3)) fC2_01_nono

theorem Sym_fC2_01_nono_eq_C2_01 :
    Sym fC2_01_nono = C2_01_subgroup := by
  ext σ
  change (∀ x : BoolSeq 3,
      fC2_01_nono (x.rightAct σ) = (fC2_01_nono x).rightAct σ) ↔
    (σ = 1 ∨ σ = transposition01)
  native_decide +revert

theorem Sym_fC2_02_nono_eq_C2_02 :
    Sym fC2_02_nono = C2_02_subgroup := by
  ext σ
  change (∀ x : BoolSeq 3,
      fC2_02_nono (x.rightAct σ) = (fC2_02_nono x).rightAct σ) ↔
    (σ = 1 ∨ σ = transposition02)
  native_decide +revert

theorem Sym_fC2_12_nono_eq_C2_12 :
    Sym fC2_12_nono = C2_12_subgroup := by
  ext σ
  change (∀ x : BoolSeq 3,
      fC2_12_nono (x.rightAct σ) = (fC2_12_nono x).rightAct σ) ↔
    (σ = 1 ∨ σ = transposition12)
  native_decide +revert

theorem fC2_01_nono_noNoType : NoNoType fC2_01_nono :=
  BooleanQ2.StructuralPadding.productFunction_noNoType_of_right_fixed
    BooleanQ2.fC2_nono_noNoType
    (BooleanQ2.StructuralPadding.rigidPadFunction_has_fix 1)

theorem fC2_02_nono_noNoType : NoNoType fC2_02_nono :=
  BooleanQ2.NoNoType_relabelFunction (Equiv.swap (1 : Fin 3) (2 : Fin 3))
    fC2_01_nono_noNoType

theorem fC2_12_nono_noNoType : NoNoType fC2_12_nono :=
  BooleanQ2.NoNoType_relabelFunction (Equiv.swap (0 : Fin 3) (2 : Fin 3))
    fC2_01_nono_noNoType

theorem NoNoRepresentable_C_2_01 : NoNoRepresentable C2_01_subgroup :=
  ⟨fC2_01_nono, Sym_fC2_01_nono_eq_C2_01, fC2_01_nono_noNoType⟩

theorem NoNoRepresentable_C_2_02 : NoNoRepresentable C2_02_subgroup :=
  ⟨fC2_02_nono, Sym_fC2_02_nono_eq_C2_02, fC2_02_nono_noNoType⟩

theorem NoNoRepresentable_C_2_12 : NoNoRepresentable C2_12_subgroup :=
  ⟨fC2_12_nono, Sym_fC2_12_nono_eq_C2_12, fC2_12_nono_noNoType⟩

/-! ## Finite subgroup classification for degrees one, two, and three -/

theorem perm_fin2_eq_one_or_swap (σ : PermFin 2) :
    σ = 1 ∨ σ = BooleanQ2.C_2_perm := by
  native_decide +revert

theorem perm_fin3_exhaustive (σ : PermFin 3) :
    σ = 1 ∨ σ = transposition01 ∨ σ = transposition02 ∨ σ = transposition12 ∨
      σ = BooleanQ2.C_3_rotation ∨ σ = BooleanQ2.C_3_rotation ^ 2 := by
  native_decide +revert

private theorem mem_of_mul_eq {G : Subgroup (PermFin 3)} {a b c : PermFin 3}
    (ha : a ∈ G) (hb : b ∈ G) (hab : a * b = c) : c ∈ G := by
  rw [← hab]
  exact G.mul_mem ha hb

private theorem subgroup_fin3_eq_top_of_all_mem {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∈ G) (h02 : transposition02 ∈ G)
    (h12 : transposition12 ∈ G) (hr : BooleanQ2.C_3_rotation ∈ G)
    (hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G) : G = ⊤ := by
  ext σ
  constructor
  · intro _
    simp
  · intro _
    rcases perm_fin3_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact G.one_mem
    · exact h01
    · exact h02
    · exact h12
    · exact hr
    · exact hr2

private theorem subgroup_fin3_eq_top_of_t01_t02 {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∈ G) (h02 : transposition02 ∈ G) : G = ⊤ := by
  have hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G := mem_of_mul_eq h01 h02 (by native_decide)
  have hr : BooleanQ2.C_3_rotation ∈ G := mem_of_mul_eq h02 h01 (by native_decide)
  have h12 : transposition12 ∈ G := mem_of_mul_eq h01 hr (by native_decide)
  exact subgroup_fin3_eq_top_of_all_mem h01 h02 h12 hr hr2

private theorem subgroup_fin3_eq_top_of_t01_t12 {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∈ G) (h12 : transposition12 ∈ G) : G = ⊤ := by
  have hr : BooleanQ2.C_3_rotation ∈ G := mem_of_mul_eq h01 h12 (by native_decide)
  have hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G := mem_of_mul_eq h12 h01 (by native_decide)
  have h02 : transposition02 ∈ G := mem_of_mul_eq hr h01 (by native_decide)
  exact subgroup_fin3_eq_top_of_all_mem h01 h02 h12 hr hr2

private theorem subgroup_fin3_eq_top_of_t02_t12 {G : Subgroup (PermFin 3)}
    (h02 : transposition02 ∈ G) (h12 : transposition12 ∈ G) : G = ⊤ := by
  have hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G := mem_of_mul_eq h02 h12 (by native_decide)
  have hr : BooleanQ2.C_3_rotation ∈ G := mem_of_mul_eq h12 h02 (by native_decide)
  have h01 : transposition01 ∈ G := mem_of_mul_eq h02 hr (by native_decide)
  exact subgroup_fin3_eq_top_of_all_mem h01 h02 h12 hr hr2

private theorem subgroup_fin3_eq_top_of_t01_r {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∈ G) (hr : BooleanQ2.C_3_rotation ∈ G) :
    G = ⊤ := by
  have h02 : transposition02 ∈ G := mem_of_mul_eq hr h01 (by native_decide)
  exact subgroup_fin3_eq_top_of_t01_t02 h01 h02

private theorem subgroup_fin3_eq_top_of_t01_r2 {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∈ G) (hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G) :
    G = ⊤ := by
  have h02 : transposition02 ∈ G := mem_of_mul_eq h01 hr2 (by native_decide)
  exact subgroup_fin3_eq_top_of_t01_t02 h01 h02

private theorem subgroup_fin3_eq_top_of_t02_r {G : Subgroup (PermFin 3)}
    (h02 : transposition02 ∈ G) (hr : BooleanQ2.C_3_rotation ∈ G) :
    G = ⊤ := by
  have h01 : transposition01 ∈ G := mem_of_mul_eq h02 hr (by native_decide)
  exact subgroup_fin3_eq_top_of_t01_t02 h01 h02

private theorem subgroup_fin3_eq_top_of_t02_r2 {G : Subgroup (PermFin 3)}
    (h02 : transposition02 ∈ G) (hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G) :
    G = ⊤ := by
  have h01 : transposition01 ∈ G := mem_of_mul_eq hr2 h02 (by native_decide)
  exact subgroup_fin3_eq_top_of_t01_t02 h01 h02

private theorem subgroup_fin3_eq_top_of_t12_r {G : Subgroup (PermFin 3)}
    (h12 : transposition12 ∈ G) (hr : BooleanQ2.C_3_rotation ∈ G) :
    G = ⊤ := by
  have h01 : transposition01 ∈ G := mem_of_mul_eq hr h12 (by native_decide)
  exact subgroup_fin3_eq_top_of_t01_t12 h01 h12

private theorem subgroup_fin3_eq_top_of_t12_r2 {G : Subgroup (PermFin 3)}
    (h12 : transposition12 ∈ G) (hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G) :
    G = ⊤ := by
  have h01 : transposition01 ∈ G := mem_of_mul_eq h12 hr2 (by native_decide)
  exact subgroup_fin3_eq_top_of_t01_t12 h01 h12

private theorem subgroup_fin3_eq_bot_of_no_nontrivial {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∉ G) (h02 : transposition02 ∉ G)
    (h12 : transposition12 ∉ G) (hr : BooleanQ2.C_3_rotation ∉ G)
    (hr2 : BooleanQ2.C_3_rotation ^ 2 ∉ G) : G = ⊥ := by
  ext σ
  constructor
  · intro hσ
    rw [Subgroup.mem_bot]
    rcases perm_fin3_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (h01 hσ)
    · exact False.elim (h02 hσ)
    · exact False.elim (h12 hσ)
    · exact False.elim (hr hσ)
    · exact False.elim (hr2 hσ)
  · intro hσ
    rw [Subgroup.mem_bot] at hσ
    rw [hσ]
    exact G.one_mem

private theorem subgroup_fin3_eq_C2_01_of_only_t01 {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∈ G) (h02 : transposition02 ∉ G)
    (h12 : transposition12 ∉ G) (hr : BooleanQ2.C_3_rotation ∉ G)
    (hr2 : BooleanQ2.C_3_rotation ^ 2 ∉ G) : G = C2_01_subgroup := by
  ext σ
  constructor
  · intro hσ
    change σ = 1 ∨ σ = transposition01
    rcases perm_fin3_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (h02 hσ)
    · exact False.elim (h12 hσ)
    · exact False.elim (hr hσ)
    · exact False.elim (hr2 hσ)
  · intro hσ
    change σ = 1 ∨ σ = transposition01 at hσ
    rcases hσ with rfl | rfl
    · exact G.one_mem
    · exact h01

private theorem subgroup_fin3_eq_C2_02_of_only_t02 {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∉ G) (h02 : transposition02 ∈ G)
    (h12 : transposition12 ∉ G) (hr : BooleanQ2.C_3_rotation ∉ G)
    (hr2 : BooleanQ2.C_3_rotation ^ 2 ∉ G) : G = C2_02_subgroup := by
  ext σ
  constructor
  · intro hσ
    change σ = 1 ∨ σ = transposition02
    rcases perm_fin3_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (h01 hσ)
    · exact Or.inr rfl
    · exact False.elim (h12 hσ)
    · exact False.elim (hr hσ)
    · exact False.elim (hr2 hσ)
  · intro hσ
    change σ = 1 ∨ σ = transposition02 at hσ
    rcases hσ with rfl | rfl
    · exact G.one_mem
    · exact h02

private theorem subgroup_fin3_eq_C2_12_of_only_t12 {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∉ G) (h02 : transposition02 ∉ G)
    (h12 : transposition12 ∈ G) (hr : BooleanQ2.C_3_rotation ∉ G)
    (hr2 : BooleanQ2.C_3_rotation ^ 2 ∉ G) : G = C2_12_subgroup := by
  ext σ
  constructor
  · intro hσ
    change σ = 1 ∨ σ = transposition12
    rcases perm_fin3_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (h01 hσ)
    · exact False.elim (h02 hσ)
    · exact Or.inr rfl
    · exact False.elim (hr hσ)
    · exact False.elim (hr2 hσ)
  · intro hσ
    change σ = 1 ∨ σ = transposition12 at hσ
    rcases hσ with rfl | rfl
    · exact G.one_mem
    · exact h12

private theorem subgroup_fin3_eq_C3_of_r {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∉ G) (h02 : transposition02 ∉ G)
    (h12 : transposition12 ∉ G) (hr : BooleanQ2.C_3_rotation ∈ G) :
    G = BooleanQ2.C_3_subgroup := by
  have hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G := mem_of_mul_eq hr hr (by native_decide)
  ext σ
  constructor
  · intro hσ
    change σ = 1 ∨ σ = BooleanQ2.C_3_rotation ∨ σ = BooleanQ2.C_3_rotation ^ 2
    rcases perm_fin3_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (h01 hσ)
    · exact False.elim (h02 hσ)
    · exact False.elim (h12 hσ)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro hσ
    change σ = 1 ∨ σ = BooleanQ2.C_3_rotation ∨ σ = BooleanQ2.C_3_rotation ^ 2 at hσ
    rcases hσ with rfl | rfl | rfl
    · exact G.one_mem
    · exact hr
    · exact hr2

private theorem subgroup_fin3_eq_C3_of_r2 {G : Subgroup (PermFin 3)}
    (h01 : transposition01 ∉ G) (h02 : transposition02 ∉ G)
    (h12 : transposition12 ∉ G) (hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G) :
    G = BooleanQ2.C_3_subgroup := by
  have hr : BooleanQ2.C_3_rotation ∈ G := mem_of_mul_eq hr2 hr2 (by native_decide)
  exact subgroup_fin3_eq_C3_of_r h01 h02 h12 hr

theorem subgroup_fin1_eq_bot (G : Subgroup (PermFin 1)) : G = ⊥ := by
  ext σ
  constructor
  · intro _hσ
    rw [Subgroup.mem_bot]
    exact Subsingleton.elim σ 1
  · intro hσ
    rw [Subgroup.mem_bot] at hσ
    rw [hσ]
    exact G.one_mem

theorem subgroup_fin2_eq_bot_or_top (G : Subgroup (PermFin 2)) :
    G = ⊥ ∨ G = ⊤ := by
  by_cases hswap : BooleanQ2.C_2_perm ∈ G
  · right
    ext σ
    constructor
    · intro _
      simp
    · intro _
      rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
      · exact G.one_mem
      · exact hswap
  · left
    ext σ
    constructor
    · intro hσ
      rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
      · simp
      · exact False.elim (hswap hσ)
    · intro hσ
      rw [Subgroup.mem_bot] at hσ
      rw [hσ]
      exact G.one_mem

theorem subgroup_fin3_classification (G : Subgroup (PermFin 3)) :
    G = ⊥ ∨ G = C2_01_subgroup ∨ G = C2_02_subgroup ∨ G = C2_12_subgroup ∨
      G = BooleanQ2.C_3_subgroup ∨ G = ⊤ := by
  by_cases h01 : transposition01 ∈ G
  · by_cases h02 : transposition02 ∈ G
    · iterate 5 right
      exact subgroup_fin3_eq_top_of_t01_t02 h01 h02
    · by_cases h12 : transposition12 ∈ G
      · iterate 5 right
        exact subgroup_fin3_eq_top_of_t01_t12 h01 h12
      · by_cases hr : BooleanQ2.C_3_rotation ∈ G
        · iterate 5 right
          exact subgroup_fin3_eq_top_of_t01_r h01 hr
        · by_cases hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G
          · iterate 5 right
            exact subgroup_fin3_eq_top_of_t01_r2 h01 hr2
          · right; left
            exact subgroup_fin3_eq_C2_01_of_only_t01 h01 h02 h12 hr hr2
  · by_cases h02 : transposition02 ∈ G
    · by_cases h12 : transposition12 ∈ G
      · iterate 5 right
        exact subgroup_fin3_eq_top_of_t02_t12 h02 h12
      · by_cases hr : BooleanQ2.C_3_rotation ∈ G
        · iterate 5 right
          exact subgroup_fin3_eq_top_of_t02_r h02 hr
        · by_cases hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G
          · iterate 5 right
            exact subgroup_fin3_eq_top_of_t02_r2 h02 hr2
          · (iterate 2 right); left
            exact subgroup_fin3_eq_C2_02_of_only_t02 h01 h02 h12 hr hr2
    · by_cases h12 : transposition12 ∈ G
      · by_cases hr : BooleanQ2.C_3_rotation ∈ G
        · iterate 5 right
          exact subgroup_fin3_eq_top_of_t12_r h12 hr
        · by_cases hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G
          · iterate 5 right
            exact subgroup_fin3_eq_top_of_t12_r2 h12 hr2
          · (iterate 3 right); left
            exact subgroup_fin3_eq_C2_12_of_only_t12 h01 h02 h12 hr hr2
      · by_cases hr : BooleanQ2.C_3_rotation ∈ G
        · (iterate 4 right); left
          exact subgroup_fin3_eq_C3_of_r h01 h02 h12 hr
        · by_cases hr2 : BooleanQ2.C_3_rotation ^ 2 ∈ G
          · (iterate 4 right); left
            exact subgroup_fin3_eq_C3_of_r2 h01 h02 h12 hr2
          · left
            exact subgroup_fin3_eq_bot_of_no_nontrivial h01 h02 h12 hr hr2

/-! ## Restricted `Q2NonoConjecture` theorems -/

theorem Q2NonoConjecture_at_n_eq_1 :
    ∀ (G : Subgroup (Equiv.Perm (Fin 1))),
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hnontriv _hRep
  exact False.elim (hnontriv (subgroup_fin1_eq_bot G))

theorem Q2NonoConjecture_at_n_eq_2 :
    ∀ (G : Subgroup (Equiv.Perm (Fin 2))),
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hnontriv _hRep
  rcases subgroup_fin2_eq_bot_or_top G with hbot | htop
  · exact False.elim (hnontriv hbot)
  · rw [htop]
    simpa [BooleanQ2.C_2_subgroup_eq_top] using BooleanQ2.NoNoRepresentable_C_2

theorem Q2NonoConjecture_at_n_eq_3 :
    ∀ (G : Subgroup (Equiv.Perm (Fin 3))),
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hnontriv _hRep
  rcases subgroup_fin3_classification G with hbot | h01 | h02 | h12 | hC3 | htop
  · exact False.elim (hnontriv hbot)
  · rw [h01]
    exact NoNoRepresentable_C_2_01
  · rw [h02]
    exact NoNoRepresentable_C_2_02
  · rw [h12]
    exact NoNoRepresentable_C_2_12
  · rw [hC3]
    exact BooleanQ2.NoNoRepresentable_C_3
  · rw [htop]
    exact BooleanQ2.NoNoRepresentable_S_3

theorem Q2NonoConjecture_at_n_le_3 :
    ∀ (n : ℕ) [Fact (0 < n)], n ≤ 3 →
      ∀ (G : Subgroup (Equiv.Perm (Fin n))),
        G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro n _ hnle G hnontriv hRep
  have hnpos : 0 < n := Fact.out
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · exact Q2NonoConjecture_at_n_eq_1 G hnontriv hRep
  · exact Q2NonoConjecture_at_n_eq_2 G hnontriv hRep
  · exact Q2NonoConjecture_at_n_eq_3 G hnontriv hRep

end PermGroupBoolean.Q2nono

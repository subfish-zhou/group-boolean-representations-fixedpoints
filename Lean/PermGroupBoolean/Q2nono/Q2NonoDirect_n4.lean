import PermGroupBoolean.Q2nono.Statement
import PermGroupBoolean.Q2nono.Q2nonoMain
import PermGroupBoolean.Q2nono.ConcreteBaseCases_Cyclic
import PermGroupBoolean.Q2nono.ConcreteBaseCases_NonCyclic
import PermGroupBoolean.Q2nono.ConcreteBaseCases_Alternating
import PermGroupBoolean.Q2nono.ConcreteBaseCases_Alternating2
import PermGroupBoolean.Q2nono.StructuralComposition_Product
import PermGroupBoolean.Q2nono.StructuralClosures_Padding
import PermGroupBoolean.Q2nono.RowCommandTerminal

/-!
# Direct n = 4 no-no surface

This file records a finite `S₄` surface for the `Q2nono` direction.

The completely arbitrary subgroup classification is deliberately not asserted
here: Lean's `Fintype (Subgroup (Equiv.Perm (Fin 4)))` is noncomputable enough
that a universal case split over arbitrary subgroups is not a good proof
primitive.  Instead, this file supplies direct audited representatives for the
conjugacy classes used in the round-19b plan, and records the natural `A₄`
vacuity check.

The final theorem `Q2NonoConjecture_at_n_eq_4` is only the specialization of
the existing open global `q2nono_theorem` marker.  The standard-cone content in
this file is the class-representative theorem
`Q2NonoConjecture_at_n_eq_4_for_conjugacy_class_representatives`.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

abbrev S4Perm := Equiv.Perm (Fin 4)

namespace DirectN4

/-! ## Small explicit subgroup certificates -/

def S4_C2_transposition_gen : S4Perm :=
  Equiv.swap (0 : Fin 4) 1

def S4_C2_transposition_list : List S4Perm :=
  [1, S4_C2_transposition_gen]

def S4_C2_transposition_set : Finset S4Perm :=
  S4_C2_transposition_list.toFinset

def S4_C2_transposition_subgroup : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_C2_transposition_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_C2_transposition_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_C2_transposition_list (by native_decide))

def S4_C2_doubleTransposition_gen : S4Perm :=
  (Equiv.swap (0 : Fin 4) 1) * Equiv.swap (2 : Fin 4) 3

def S4_C2_doubleTransposition_list : List S4Perm :=
  [1, S4_C2_doubleTransposition_gen]

def S4_C2_doubleTransposition_set : Finset S4Perm :=
  S4_C2_doubleTransposition_list.toFinset

def S4_C2_doubleTransposition_subgroup : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_C2_doubleTransposition_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_C2_doubleTransposition_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_C2_doubleTransposition_list (by native_decide))

def S4_V4_product_list : List S4Perm :=
  [1,
    Equiv.swap (0 : Fin 4) 1,
    Equiv.swap (2 : Fin 4) 3,
    (Equiv.swap (0 : Fin 4) 1) * Equiv.swap (2 : Fin 4) 3]

def S4_V4_product_set : Finset S4Perm :=
  S4_V4_product_list.toFinset

def S4_V4_product_subgroup : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_V4_product_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_V4_product_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_V4_product_list (by native_decide))

def S4_V4_normal_list : List S4Perm :=
  [1,
    (Equiv.swap (0 : Fin 4) 1) * Equiv.swap (2 : Fin 4) 3,
    (Equiv.swap (0 : Fin 4) 2) * Equiv.swap (1 : Fin 4) 3,
    (Equiv.swap (0 : Fin 4) 3) * Equiv.swap (1 : Fin 4) 2]

def S4_V4_normal_set : Finset S4Perm :=
  S4_V4_normal_list.toFinset

def S4_V4_normal_subgroup : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_V4_normal_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_V4_normal_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_V4_normal_list (by native_decide))

/-! ## Direct no-no witnesses for the two `C₂` classes and two `V₄` classes -/

def S4_C2_transposition_mask : Nat → Nat
  | 0 => 3
  | 1 => 15
  | 2 => 15
  | 3 => 7
  | 4 => 0
  | 5 => 9
  | 6 => 10
  | 7 => 4
  | 8 => 3
  | 9 => 9
  | 10 => 10
  | 11 => 12
  | 12 => 11
  | 13 => 9
  | 14 => 10
  | 15 => 12
  | _ => 0

def fS4_C2_transposition_nono : BoolSeq 4 → BoolSeq 4 :=
  fun x => concreteMaskSeq (n := 4) (S4_C2_transposition_mask (cyclicMaskOf x))

theorem Sym_fS4_C2_transposition_nono_eq :
    Sym fS4_C2_transposition_nono = S4_C2_transposition_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 4,
        fS4_C2_transposition_nono (x.rightAct σ) =
          (fS4_C2_transposition_nono x).rightAct σ) ↔
        σ ∈ S4_C2_transposition_set
  native_decide +revert

theorem fS4_C2_transposition_nono_noNoType :
    NoNoType fS4_C2_transposition_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 4) 9, by native_decide⟩
  · intro x hx
    rw [Sym_fS4_C2_transposition_nono_eq]
    change ∃ σ : S4Perm, σ ∈ S4_C2_transposition_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S4_C2_transposition :
    NoNoRepresentable S4_C2_transposition_subgroup :=
  ⟨fS4_C2_transposition_nono, Sym_fS4_C2_transposition_nono_eq,
    fS4_C2_transposition_nono_noNoType⟩

def S4_C2_doubleTransposition_mask : Nat → Nat
  | 0 => 15
  | 1 => 3
  | 2 => 3
  | 3 => 12
  | 4 => 13
  | 5 => 10
  | 6 => 6
  | 7 => 15
  | 8 => 14
  | 9 => 9
  | 10 => 5
  | 11 => 15
  | 12 => 15
  | 13 => 8
  | 14 => 4
  | 15 => 0
  | _ => 0

def fS4_C2_doubleTransposition_nono : BoolSeq 4 → BoolSeq 4 :=
  fun x => concreteMaskSeq (n := 4) (S4_C2_doubleTransposition_mask (cyclicMaskOf x))

theorem Sym_fS4_C2_doubleTransposition_nono_eq :
    Sym fS4_C2_doubleTransposition_nono = S4_C2_doubleTransposition_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 4,
        fS4_C2_doubleTransposition_nono (x.rightAct σ) =
          (fS4_C2_doubleTransposition_nono x).rightAct σ) ↔
        σ ∈ S4_C2_doubleTransposition_set
  native_decide +revert

theorem fS4_C2_doubleTransposition_nono_noNoType :
    NoNoType fS4_C2_doubleTransposition_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 4) 6, by native_decide⟩
  · intro x hx
    rw [Sym_fS4_C2_doubleTransposition_nono_eq]
    change ∃ σ : S4Perm, σ ∈ S4_C2_doubleTransposition_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S4_C2_doubleTransposition :
    NoNoRepresentable S4_C2_doubleTransposition_subgroup :=
  ⟨fS4_C2_doubleTransposition_nono, Sym_fS4_C2_doubleTransposition_nono_eq,
    fS4_C2_doubleTransposition_nono_noNoType⟩

def S4_V4_product_mask : Nat → Nat
  | 0 => 15
  | 1 => 15
  | 2 => 15
  | 3 => 12
  | 4 => 15
  | 5 => 15
  | 6 => 15
  | 7 => 7
  | 8 => 15
  | 9 => 15
  | 10 => 15
  | 11 => 11
  | 12 => 3
  | 13 => 0
  | 14 => 0
  | 15 => 12
  | _ => 0

def fS4_V4_product_nono : BoolSeq 4 → BoolSeq 4 :=
  fun x => concreteMaskSeq (n := 4) (S4_V4_product_mask (cyclicMaskOf x))

theorem Sym_fS4_V4_product_nono_eq :
    Sym fS4_V4_product_nono = S4_V4_product_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 4,
        fS4_V4_product_nono (x.rightAct σ) =
          (fS4_V4_product_nono x).rightAct σ) ↔
        σ ∈ S4_V4_product_set
  native_decide +revert

theorem fS4_V4_product_nono_noNoType :
    NoNoType fS4_V4_product_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 4) 7, by native_decide⟩
  · intro x hx
    rw [Sym_fS4_V4_product_nono_eq]
    change ∃ σ : S4Perm, σ ∈ S4_V4_product_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S4_V4_product :
    NoNoRepresentable S4_V4_product_subgroup :=
  ⟨fS4_V4_product_nono, Sym_fS4_V4_product_nono_eq,
    fS4_V4_product_nono_noNoType⟩

def S4_V4_normal_mask : Nat → Nat
  | 0 => 15
  | 1 => 7
  | 2 => 11
  | 3 => 12
  | 4 => 13
  | 5 => 5
  | 6 => 6
  | 7 => 5
  | 8 => 14
  | 9 => 9
  | 10 => 10
  | 11 => 10
  | 12 => 3
  | 13 => 5
  | 14 => 10
  | 15 => 0
  | _ => 0

def fS4_V4_normal_nono : BoolSeq 4 → BoolSeq 4 :=
  fun x => concreteMaskSeq (n := 4) (S4_V4_normal_mask (cyclicMaskOf x))

theorem Sym_fS4_V4_normal_nono_eq :
    Sym fS4_V4_normal_nono = S4_V4_normal_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 4,
        fS4_V4_normal_nono (x.rightAct σ) =
          (fS4_V4_normal_nono x).rightAct σ) ↔
        σ ∈ S4_V4_normal_set
  native_decide +revert

theorem fS4_V4_normal_nono_noNoType :
    NoNoType fS4_V4_normal_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 4) 5, by native_decide⟩
  · intro x hx
    rw [Sym_fS4_V4_normal_nono_eq]
    change ∃ σ : S4Perm, σ ∈ S4_V4_normal_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_S4_V4_normal :
    NoNoRepresentable S4_V4_normal_subgroup :=
  ⟨fS4_V4_normal_nono, Sym_fS4_V4_normal_nono_eq,
    fS4_V4_normal_nono_noNoType⟩

/-! ## Natural `A₄` obstruction -/

def S4_A4_list : List S4Perm :=
  [1,
    finThreeCycle (0 : Fin 4) 1 2,
    finThreeCycle (0 : Fin 4) 2 1,
    finThreeCycle (0 : Fin 4) 1 3,
    finThreeCycle (0 : Fin 4) 3 1,
    finThreeCycle (0 : Fin 4) 2 3,
    finThreeCycle (0 : Fin 4) 3 2,
    finThreeCycle (1 : Fin 4) 2 3,
    finThreeCycle (1 : Fin 4) 3 2,
    (Equiv.swap (0 : Fin 4) 1) * Equiv.swap (2 : Fin 4) 3,
    (Equiv.swap (0 : Fin 4) 2) * Equiv.swap (1 : Fin 4) 3,
    (Equiv.swap (0 : Fin 4) 3) * Equiv.swap (1 : Fin 4) 2]

def S4_A4_set : Finset S4Perm :=
  S4_A4_list.toFinset

def S4_A4_subgroup : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_A4_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_A4_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_A4_list (by native_decide))

def S4_swap01 : S4Perm :=
  Equiv.swap (0 : Fin 4) 1

theorem S4_A4_swap01_aux (x : BoolSeq 4) :
    ∃ a : {a : S4Perm // a ∈ S4_A4_set},
      x.rightAct S4_swap01 = x.rightAct (a : S4Perm) ∧
      ∀ y : BoolSeq 4,
        (∀ γ : {γ : S4Perm // γ ∈ S4_A4_set},
          x.rightAct (γ : S4Perm) = x → y.rightAct (γ : S4Perm) = y) →
        y.rightAct (a : S4Perm) = y.rightAct S4_swap01 := by
  native_decide +revert

theorem isGMap_S4_A4_implies_swap01_mem_Sym
    {f : BoolSeq 4 → BoolSeq 4}
    (hf : IsGMap S4_A4_subgroup f) :
    S4_swap01 ∈ Sym f :=
  rowCommand_mem_sym
    (G := S4_A4_subgroup) (S := S4_A4_set) (τ := S4_swap01)
    (by intro σ; rfl) S4_A4_swap01_aux hf

theorem S4_swap01_not_mem_A4 : S4_swap01 ∉ S4_A4_subgroup := by
  change S4_swap01 ∉ S4_A4_set
  native_decide

theorem not_representable_S4_A4 : ¬ Representable S4_A4_subgroup := by
  rintro ⟨f, hSym⟩
  have hf : IsGMap S4_A4_subgroup f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hswap : S4_swap01 ∈ S4_A4_subgroup := by
    rw [← hSym]
    exact isGMap_S4_A4_implies_swap01_mem_Sym hf
  exact S4_swap01_not_mem_A4 hswap

/-! ## Conjugacy-class representative theorem -/

def S4ConjugacyRepresentativeCovered (G : Subgroup S4Perm) : Prop :=
  G = S4_C2_transposition_subgroup ∨
  G = S4_C2_doubleTransposition_subgroup ∨
  G = (C_3_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 1)))) ∨
  G = S4_V4_product_subgroup ∨
  G = S4_V4_normal_subgroup ∨
  G = C_4_subgroup ∨
  G = ((⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag
        (⊥ : Subgroup (Equiv.Perm (Fin 1)))) ∨
  G = D_4_subgroup ∨
  G = S4_A4_subgroup ∨
  G = (⊤ : Subgroup S4Perm)

theorem Q2NonoConjecture_at_n_eq_4_for_conjugacy_class_representatives :
    ∀ (G : Subgroup S4Perm),
      S4ConjugacyRepresentativeCovered G →
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hcov _hGne hRep
  rcases hcov with hG | hG | hG | hG | hG | hG | hG | hG | hG | hG
  · rw [hG]
    exact NoNoRepresentable_S4_C2_transposition
  · rw [hG]
    exact NoNoRepresentable_S4_C2_doubleTransposition
  · rw [hG]
    exact NoNoRepresentable_pad C_3_subgroup NoNoRepresentable_C_3
  · rw [hG]
    exact NoNoRepresentable_S4_V4_product
  · rw [hG]
    exact NoNoRepresentable_S4_V4_normal
  · rw [hG]
    exact NoNoRepresentable_C_4
  · rw [hG]
    exact NoNoRepresentable_pad (⊤ : Subgroup (Equiv.Perm (Fin 3)))
      NoNoRepresentable_S_3
  · rw [hG]
    exact NoNoRepresentable_D_4
  · rw [hG] at hRep
    exact False.elim (not_representable_S4_A4 hRep)
  · rw [hG]
    exact NoNoRepresentable_S_4

end DirectN4

/- 历史从 sorry 壳导出的全称包装已隔离；具体家族证明保留。 -/

end PermGroupBoolean.Q2nono

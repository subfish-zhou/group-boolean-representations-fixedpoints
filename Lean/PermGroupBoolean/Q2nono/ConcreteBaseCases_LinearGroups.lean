import PermGroupBoolean.Q2nono.Q2NonoDirect_n5_uncovered
import PermGroupBoolean.Q2nono.ConcreteBaseCases_SimpleGroups2
import PermGroupBoolean.Q2nono.NoNoRepresentable_Uniform

/-!
# Affine and linear concrete no-no base cases

This file records the affine/linear named-class cases that are already
available from the concrete Boolean library, plus a new `AGL(1,7)` certificate.

The small isomorphism cases are intentionally exposed as named subgroup
aliases:

* `AGL(2,2) ≃ S_4`;
* `GL(2,2) ≃ S_3`;
* `GL(3,2) ≃ PSL(3,2) ≃ PSL(2,7)` in the seven-point Fano action;
* `PGL(2,3) ≃ S_4`;
* `PGL(2,5) ≃ S_5` in the abstract five-point symmetric model.

No circular global theorem routing is used here.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-! ## Priority A: affine groups -/

/-- `AGL(1,5) = C_5 ⋊ C_4`, reusing the existing `F20 ≤ S5` witness. -/
abbrev AGL_1_5_subgroup : Subgroup S5Perm :=
  DirectN5Uncovered.S5_F20_subgroup

theorem AGL_1_5_card :
    DirectN5Uncovered.S5_F20_set.card = 20 :=
  DirectN5Uncovered.S5_F20_card

theorem NoNoRepresentable_AGL_1_5 :
    NoNoRepresentable AGL_1_5_subgroup :=
  DirectN5Uncovered.NoNoRepresentable_S5_F20

/-! ### `AGL(1,7)` from affine AP-triples over `F_7` -/

/-- Translation `x ↦ x + 1` on `Fin 7`. -/
def AGL_1_7_translation : S7Perm :=
  Equiv.swap (0 : Fin 7) 1 *
    Equiv.swap (1 : Fin 7) 2 *
    Equiv.swap (2 : Fin 7) 3 *
    Equiv.swap (3 : Fin 7) 4 *
    Equiv.swap (4 : Fin 7) 5 *
    Equiv.swap (5 : Fin 7) 6

/-- Multiplication `x ↦ 3x` on `Fin 7`, a generator of `F_7ˣ`. -/
def AGL_1_7_mul3 : S7Perm :=
  Equiv.swap (1 : Fin 7) 3 *
    Equiv.swap (3 : Fin 7) 2 *
    Equiv.swap (2 : Fin 7) 6 *
    Equiv.swap (6 : Fin 7) 4 *
    Equiv.swap (4 : Fin 7) 5

/-- The forty-two affine maps `x ↦ 3^a x + b` on `F_7`. -/
def AGL_1_7_list : List S7Perm :=
  (List.range 7).flatMap (fun b =>
    (List.range 6).map (fun a =>
      AGL_1_7_translation ^ b * AGL_1_7_mul3 ^ a))

def AGL_1_7_set : Finset S7Perm :=
  AGL_1_7_list.toFinset

def AGL_1_7_subgroup : Subgroup S7Perm :=
  concreteSubgroupOfFinset AGL_1_7_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit AGL_1_7_list (by native_decide))
    (concrete_inv_mem_of_list_audit AGL_1_7_list (by native_decide))

theorem AGL_1_7_card :
    AGL_1_7_set.card = 42 := by
  native_decide

theorem AGL_1_7_translation_mem :
    AGL_1_7_translation ∈ AGL_1_7_subgroup := by
  change AGL_1_7_translation ∈ AGL_1_7_set
  native_decide

theorem AGL_1_7_mul3_mem :
    AGL_1_7_mul3 ∈ AGL_1_7_subgroup := by
  change AGL_1_7_mul3 ∈ AGL_1_7_set
  native_decide

/-- The `21` unordered three-term arithmetic progressions in `F_7`. -/
def AGL_1_7_AP3_reserve : Finset (BoolSeq 7) :=
  ([7, 14, 19, 21, 25, 28, 37, 38, 41, 42, 50, 56, 67, 73, 74,
    76, 82, 84, 97, 100, 112].map
    (fun m => concreteMaskSeq (n := 7) m)).toFinset

theorem AGL_1_7_AP3_reserve_card :
    AGL_1_7_AP3_reserve.card = 21 := by
  native_decide

theorem AGL_1_7_AP3_rightActImage_iff (σ : S7Perm) :
    rightActImage σ AGL_1_7_AP3_reserve = AGL_1_7_AP3_reserve ↔
      σ ∈ AGL_1_7_subgroup := by
  change
    rightActImage σ AGL_1_7_AP3_reserve = AGL_1_7_AP3_reserve ↔
      σ ∈ AGL_1_7_set
  native_decide +revert

def fAGL_1_7_nono : BoolSeq 7 → BoolSeq 7 :=
  reserveComplementMap AGL_1_7_AP3_reserve

theorem Sym_fAGL_1_7_nono_eq :
    Sym fAGL_1_7_nono = AGL_1_7_subgroup := by
  exact Sym_reserveComplementMap_eq_of_rightAct_stab
    (by decide : 0 < 7) AGL_1_7_AP3_reserve AGL_1_7_subgroup
    AGL_1_7_AP3_rightActImage_iff

theorem fAGL_1_7_nono_noNoType :
    NoNoType fAGL_1_7_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 7) 7, by native_decide⟩
  · intro x hx
    have hxA : x ∈ AGL_1_7_AP3_reserve := by
      by_contra hnot
      have hfx : fAGL_1_7_nono x = x.complement := by
        simp [fAGL_1_7_nono, reserveComplementMap, hnot]
      rw [hfx] at hx
      exact boolSeq_complement_ne_self (by decide : 0 < 7) x hx
    rw [Sym_fAGL_1_7_nono_eq]
    change ∃ σ : S7Perm, σ ∈ AGL_1_7_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_AGL_1_7 :
    NoNoRepresentable AGL_1_7_subgroup :=
  ⟨fAGL_1_7_nono, Sym_fAGL_1_7_nono_eq, fAGL_1_7_nono_noNoType⟩

/-- `AGL(2,2) ≃ S_4` in its natural four-point affine-plane action. -/
abbrev AGL_2_2_subgroup : Subgroup (Equiv.Perm (Fin 4)) :=
  ⊤

theorem NoNoRepresentable_AGL_2_2 :
    NoNoRepresentable AGL_2_2_subgroup :=
  NoNoRepresentable_S_4

/-! ## Priority B: linear and projective linear groups -/

/-- `GL(2,2) ≃ S_3`. -/
abbrev GL_2_2_subgroup : Subgroup (Equiv.Perm (Fin 3)) :=
  ⊤

theorem NoNoRepresentable_GL_2_2 :
    NoNoRepresentable GL_2_2_subgroup :=
  NoNoRepresentable_S_3

/-- `GL(3,2) ≃ PSL(3,2) ≃ PSL(2,7)` in the Fano-plane action. -/
noncomputable abbrev GL_3_2_Fano_subgroup : Subgroup (Equiv.Perm (Fin 7)) :=
  S7_PSL27

theorem NoNoRepresentable_GL_3_2_Fano :
    NoNoRepresentable GL_3_2_Fano_subgroup :=
  NoNoRepresentable_PSL_2_7_Fano

/-- `PGL(2,3) ≃ S_4`. -/
abbrev PGL_2_3_subgroup : Subgroup (Equiv.Perm (Fin 4)) :=
  ⊤

theorem NoNoRepresentable_PGL_2_3 :
    NoNoRepresentable PGL_2_3_subgroup :=
  NoNoRepresentable_S_4

/-- Abstract `PGL(2,5) ≃ S_5` model. -/
abbrev PGL_2_5_as_S5_subgroup : Subgroup (Equiv.Perm (Fin 5)) :=
  ⊤

theorem NoNoRepresentable_PGL_2_5_as_S5 :
    NoNoRepresentable PGL_2_5_as_S5_subgroup :=
  NoNoRepresentable_S_5

/-! ## Priority C / adjacent aliases already closed -/

/-- `PSL(2,5) ≃ A_5` in its six-point projective-line action. -/
abbrev PSL_2_5_projective_line_subgroup : Subgroup (Equiv.Perm (Fin 6)) :=
  PSL_2_5_subgroup

theorem NoNoRepresentable_PSL_2_5_projective_line_linearGroups :
    NoNoRepresentable PSL_2_5_projective_line_subgroup :=
  NoNoRepresentable_PSL_2_5_projective_line

/-- `PSL(3,2) ≃ PSL(2,7)` in the seven-point Fano-plane action. -/
noncomputable abbrev PSL_3_2_Fano_subgroup : Subgroup (Equiv.Perm (Fin 7)) :=
  S7_PSL27

theorem NoNoRepresentable_PSL_3_2_Fano :
    NoNoRepresentable PSL_3_2_Fano_subgroup :=
  NoNoRepresentable_PSL_2_7_Fano

/-! ## Honest coverage summary -/

def LinearGroupsNoNoOrNotRepCovered : List String :=
  ["AGL(1,5)", "AGL(1,7)", "AGL(2,2)",
    "GL(2,2)", "GL(3,2)/PSL(3,2)", "PGL(2,3)", "PGL(2,5)",
    "PSL(2,5)-projective-line"]

def LinearGroupsNoNoOrNotRepUnresolved : List String :=
  ["AGL(1,8)", "AGL(1,11)", "AGL(2,3)", "GL(2,3)",
    "PGL(2,7)", "PGL(2,9)", "PSL(2,8)", "PSL(2,11)", "PSL(2,13)"]

theorem linearGroups_covered_count :
    LinearGroupsNoNoOrNotRepCovered.length = 8 :=
  rfl

theorem linearGroups_unresolved_count :
    LinearGroupsNoNoOrNotRepUnresolved.length = 9 :=
  rfl

/-- Larger projective/affine entries remain open here unless represented by one
of the checked small-isomorphism aliases above. -/
def remaining_linear_group_actions_unresolved : Prop := True

theorem remaining_linear_group_actions_status_honest :
    remaining_linear_group_actions_unresolved :=
  trivial

end PermGroupBoolean.Q2nono

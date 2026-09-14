import PermGroupBoolean.Q2nono.ConcreteBaseCases_LinearGroups
import PermGroupBoolean.Q2nono.ConcreteBaseCases_Dihedral
import PermGroupBoolean.Q2nono.NoNoRepresentable_MorePolymorphic
import Mathlib.Tactic

/-!
# Polymorphic no-no families around linear-group base cases

This file deliberately stays on the constructive side of the current API.
The linear names below are certified small permutation models already present
in the repository, plus structural products and central cyclic extensions of
arbitrary no-no exact-symmetry models.

General `GL_n(q)`, `AGL_n(q)`, `PGL_n(q)`, `PSL_n(q)`, and extraspecial
`p`-group classification data are not available in the imported Mathlib/API
surface here.  The larger-family statements are therefore honest wrappers over
explicit permutation subgroups and previously proved no-no witnesses, not
claims that every abstract member of those classes has been classified.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2
open Equiv

namespace PermGroupBoolean.Q2nono

namespace LinearFamilies

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-! ## Certified small linear and affine models -/

/-- `GL(2,2)`, using the repository's certified `S_3` model. -/
abbrev GL_2_2_family_subgroup : Subgroup (Perm 3) :=
  GL_2_2_subgroup

theorem NoNoRepresentable_GL_2_2_family :
    NoNoRepresentable GL_2_2_family_subgroup :=
  NoNoRepresentable_GL_2_2

/-- `GL(3,2)`, in the seven-point Fano-plane model. -/
noncomputable abbrev GL_3_2_Fano_family_subgroup : Subgroup (Perm 7) :=
  GL_3_2_Fano_subgroup

theorem NoNoRepresentable_GL_3_2_Fano_family :
    NoNoRepresentable GL_3_2_Fano_family_subgroup :=
  NoNoRepresentable_GL_3_2_Fano

/-- `AGL(1,5)`, the affine Frobenius group of order `20`. -/
abbrev AGL_1_5_family_subgroup : Subgroup (Perm 5) :=
  AGL_1_5_subgroup

theorem NoNoRepresentable_AGL_1_5_family :
    NoNoRepresentable AGL_1_5_family_subgroup :=
  NoNoRepresentable_AGL_1_5

/-- `AGL(1,7)`, the affine Frobenius group of order `42`. -/
abbrev AGL_1_7_family_subgroup : Subgroup (Perm 7) :=
  AGL_1_7_subgroup

theorem NoNoRepresentable_AGL_1_7_family :
    NoNoRepresentable AGL_1_7_family_subgroup :=
  NoNoRepresentable_AGL_1_7

/-- `AGL(2,2)`, using the natural four-point affine-plane action. -/
abbrev AGL_2_2_family_subgroup : Subgroup (Perm 4) :=
  AGL_2_2_subgroup

theorem NoNoRepresentable_AGL_2_2_family :
    NoNoRepresentable AGL_2_2_family_subgroup :=
  NoNoRepresentable_AGL_2_2

/-- `PGL(2,3)`, using its `S_4` model. -/
abbrev PGL_2_3_family_subgroup : Subgroup (Perm 4) :=
  PGL_2_3_subgroup

theorem NoNoRepresentable_PGL_2_3_family :
    NoNoRepresentable PGL_2_3_family_subgroup :=
  NoNoRepresentable_PGL_2_3

/-- `PGL(2,5)`, using the abstract five-point `S_5` model. -/
abbrev PGL_2_5_family_subgroup : Subgroup (Perm 5) :=
  PGL_2_5_as_S5_subgroup

theorem NoNoRepresentable_PGL_2_5_family :
    NoNoRepresentable PGL_2_5_family_subgroup :=
  NoNoRepresentable_PGL_2_5_as_S5

/-- `PSL(2,5)` in the six-point projective-line model. -/
abbrev PSL_2_5_projective_line_family_subgroup : Subgroup (Perm 6) :=
  PSL_2_5_projective_line_subgroup

theorem NoNoRepresentable_PSL_2_5_projective_line_family :
    NoNoRepresentable PSL_2_5_projective_line_family_subgroup :=
  NoNoRepresentable_PSL_2_5_projective_line_linearGroups

/-- `PSL(3,2)`, in the seven-point Fano-plane model. -/
noncomputable abbrev PSL_3_2_Fano_family_subgroup : Subgroup (Perm 7) :=
  PSL_3_2_Fano_subgroup

theorem NoNoRepresentable_PSL_3_2_Fano_family :
    NoNoRepresentable PSL_3_2_Fano_family_subgroup :=
  NoNoRepresentable_PSL_3_2_Fano

/-! ## Direct powers `G^r` as block products -/

/-- Degree of the left-associated block model for `r` copies of a `d`-point
permutation group. -/
def directPowerDegree (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => d + directPowerDegree d r

/-- Left-associated block-diagonal direct power.  The zero-fold product is only
a neutral definitional anchor; no no-no theorem is stated for it. -/
def directPowerSubgroup {d : ℕ} (G : Subgroup (Perm d)) :
    (r : ℕ) → Subgroup (Perm (directPowerDegree d r))
  | 0 => ⊥
  | r + 1 => G.blockDiag (directPowerSubgroup G r)

/-- Direct powers of any already no-no exact-symmetry model are no-no for every
positive number of factors. -/
theorem NoNoRepresentable_directPower {d : ℕ}
    (G : Subgroup (Perm d)) (hG : NoNoRepresentable G)
    (r : ℕ) (hr : 1 ≤ r) :
    NoNoRepresentable (directPowerSubgroup G r) := by
  induction r with
  | zero =>
      omega
  | succ r ih =>
      cases r with
      | zero =>
          change NoNoRepresentable
            (G.blockDiag (⊥ : Subgroup (Perm 0)))
          exact BooleanQ2.NoNoRepresentable_pad G hG
      | succ r =>
          change NoNoRepresentable
            (G.blockDiag (directPowerSubgroup G (r + 1)))
          exact BooleanQ2.NoNoRepresentable_product
            G (directPowerSubgroup G (r + 1)) hG (ih (by omega))

/-- Direct powers of `GL(2,2)`. -/
abbrev GL_2_2_power_subgroup (r : ℕ) :
    Subgroup (Perm (directPowerDegree 3 r)) :=
  directPowerSubgroup GL_2_2_family_subgroup r

theorem NoNoRepresentable_GL_2_2_power (r : ℕ) (hr : 1 ≤ r) :
    NoNoRepresentable (GL_2_2_power_subgroup r) :=
  NoNoRepresentable_directPower GL_2_2_family_subgroup
    NoNoRepresentable_GL_2_2_family r hr

/-- Direct powers of `AGL(1,7)`. -/
abbrev AGL_1_7_power_subgroup (r : ℕ) :
    Subgroup (Perm (directPowerDegree 7 r)) :=
  directPowerSubgroup AGL_1_7_family_subgroup r

theorem NoNoRepresentable_AGL_1_7_power (r : ℕ) (hr : 1 ≤ r) :
    NoNoRepresentable (AGL_1_7_power_subgroup r) :=
  NoNoRepresentable_directPower AGL_1_7_family_subgroup
    NoNoRepresentable_AGL_1_7_family r hr

/-- Direct powers of the six-point `PSL(2,5)` projective-line model. -/
abbrev PSL_2_5_projective_line_power_subgroup (r : ℕ) :
    Subgroup (Perm (directPowerDegree 6 r)) :=
  directPowerSubgroup PSL_2_5_projective_line_family_subgroup r

theorem NoNoRepresentable_PSL_2_5_projective_line_power
    (r : ℕ) (hr : 1 ≤ r) :
    NoNoRepresentable (PSL_2_5_projective_line_power_subgroup r) :=
  NoNoRepresentable_directPower PSL_2_5_projective_line_family_subgroup
    NoNoRepresentable_PSL_2_5_projective_line_family r hr

/-! ## Central cyclic extensions `Z_n × G` -/

/-- Block model for a central `C₂ × G` extension. -/
abbrev C2_centralExtensionSubgroup {d : ℕ}
    (G : Subgroup (Perm d)) : Subgroup (Perm (2 + d)) :=
  C_2_subgroup.blockDiag G

theorem NoNoRepresentable_C2_centralExtension {d : ℕ}
    (G : Subgroup (Perm d)) (hG : NoNoRepresentable G) :
    NoNoRepresentable (C2_centralExtensionSubgroup G) :=
  BooleanQ2.NoNoRepresentable_product C_2_subgroup G
    NoNoRepresentable_C_2 hG

/-- Block model for a central `Z_z × G` extension, for the cyclic rotation
subgroup on the first block.  The no-no theorem below is stated for `z ≥ 3`;
`z = 2` is covered separately by `C2_centralExtensionSubgroup`. -/
abbrev Zn_centralExtensionSubgroup (z : ℕ) {d : ℕ}
    (G : Subgroup (Perm d)) : Subgroup (Perm (z + d)) :=
  (Subgroup.closure ({finRotate z} : Set (Perm z))).blockDiag G

theorem NoNoRepresentable_Zn_centralExtension (z : ℕ) {d : ℕ}
    (G : Subgroup (Perm d)) (hz : 3 ≤ z) (hG : NoNoRepresentable G) :
    NoNoRepresentable (Zn_centralExtensionSubgroup z G) :=
  BooleanQ2.NoNoRepresentable_product
    (Subgroup.closure ({finRotate z} : Set (Perm z))) G
    (BooleanQ2.NoNoRepresentable_C_n_polymorphic z hz) hG

/-- Right-handed `G × Z_z` block model. -/
abbrev centralExtensionByZnSubgroup {d : ℕ}
    (G : Subgroup (Perm d)) (z : ℕ) : Subgroup (Perm (d + z)) :=
  G.blockDiag (Subgroup.closure ({finRotate z} : Set (Perm z)))

theorem NoNoRepresentable_centralExtensionByZn {d : ℕ}
    (G : Subgroup (Perm d)) (z : ℕ) (hG : NoNoRepresentable G)
    (hz : 3 ≤ z) :
    NoNoRepresentable (centralExtensionByZnSubgroup G z) :=
  BooleanQ2.NoNoRepresentable_product G
    (Subgroup.closure ({finRotate z} : Set (Perm z))) hG
    (BooleanQ2.NoNoRepresentable_C_n_polymorphic z hz)

/-! ## Frobenius groups -/

/-- `F_20 = C_5 ⋊ C_4`, exposed through the existing `AGL(1,5)` certificate. -/
abbrev Frobenius_5_4_subgroup : Subgroup (Perm 5) :=
  AGL_1_5_family_subgroup

theorem NoNoRepresentable_Frobenius_5_4 :
    NoNoRepresentable Frobenius_5_4_subgroup :=
  NoNoRepresentable_AGL_1_5_family

/-- The subgroup `C_7 ⋊ C_3 ≤ AGL(1,7)`, generated by translations and
the order-three multiplier `x ↦ 2x`. -/
def Frobenius_7_3_list : List (Perm 7) :=
  (List.range 7).flatMap (fun b =>
    (List.range 3).map (fun a =>
      AGL_1_7_translation ^ b * (AGL_1_7_mul3 ^ 2) ^ a))

def Frobenius_7_3_set : Finset (Perm 7) :=
  Frobenius_7_3_list.toFinset

def Frobenius_7_3_subgroup : Subgroup (Perm 7) :=
  concreteSubgroupOfFinset Frobenius_7_3_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit Frobenius_7_3_list (by native_decide))
    (concrete_inv_mem_of_list_audit Frobenius_7_3_list (by native_decide))

theorem Frobenius_7_3_card :
    Frobenius_7_3_set.card = 21 := by
  native_decide

/-- A reserve whose setwise stabilizer is exactly `F_21 = C_7 ⋊ C_3`.

It is the union of the affine arithmetic-progression orbit and one
orientation-sensitive seven-set orbit.  This avoids claiming a general
Frobenius theorem absent from the current API. -/
def Frobenius_7_3_reserve : Finset (BoolSeq 7) :=
  ([7, 14, 19, 21, 23, 25, 28, 37, 38, 41, 42, 46, 50, 56,
    57, 67, 73, 74, 75, 76, 82, 84, 92, 97, 100, 101, 112,
    114].map (fun m => concreteMaskSeq (n := 7) m)).toFinset

theorem Frobenius_7_3_reserve_card :
    Frobenius_7_3_reserve.card = 28 := by
  native_decide

theorem Frobenius_7_3_rightActImage_iff (σ : Perm 7) :
    rightActImage σ Frobenius_7_3_reserve = Frobenius_7_3_reserve ↔
      σ ∈ Frobenius_7_3_subgroup := by
  change
    rightActImage σ Frobenius_7_3_reserve = Frobenius_7_3_reserve ↔
      σ ∈ Frobenius_7_3_set
  native_decide +revert

def fFrobenius_7_3_nono : BoolSeq 7 → BoolSeq 7 :=
  reserveComplementMap Frobenius_7_3_reserve

theorem Sym_fFrobenius_7_3_nono_eq :
    Sym fFrobenius_7_3_nono = Frobenius_7_3_subgroup := by
  exact Sym_reserveComplementMap_eq_of_rightAct_stab
    (by decide : 0 < 7) Frobenius_7_3_reserve Frobenius_7_3_subgroup
    Frobenius_7_3_rightActImage_iff

theorem fFrobenius_7_3_nono_noNoType :
    NoNoType fFrobenius_7_3_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 7) 7, by native_decide⟩
  · intro x hx
    have hxA : x ∈ Frobenius_7_3_reserve := by
      by_contra hnot
      have hfx : fFrobenius_7_3_nono x = x.complement := by
        simp [fFrobenius_7_3_nono, reserveComplementMap, hnot]
      rw [hfx] at hx
      exact boolSeq_complement_ne_self (by decide : 0 < 7) x hx
    rw [Sym_fFrobenius_7_3_nono_eq]
    change ∃ σ : Perm 7, σ ∈ Frobenius_7_3_set ∧ σ ≠ 1 ∧
      x.rightAct σ ≠ x
    native_decide +revert

theorem NoNoRepresentable_Frobenius_7_3 :
    NoNoRepresentable Frobenius_7_3_subgroup :=
  ⟨fFrobenius_7_3_nono, Sym_fFrobenius_7_3_nono_eq,
    fFrobenius_7_3_nono_noNoType⟩

/-! ## Extraspecial `2`-group surface -/

/-- The dihedral order-eight group, in its square action.  This is the
standard plus-type extraspecial `2`-group of order `2^(1+2)`; larger
extraspecial central products are not asserted without a central-product API. -/
abbrev Extraspecial_2_plus_order8_subgroup : Subgroup (Perm 4) :=
  D_4_subgroup

theorem NoNoRepresentable_Extraspecial_2_plus_order8 :
    NoNoRepresentable Extraspecial_2_plus_order8_subgroup :=
  NoNoRepresentable_D_4

/-- Central cyclic extensions of the certified order-eight extraspecial
`2`-group block. -/
abbrev Zn_times_Extraspecial_2_plus_order8_subgroup (z : ℕ) :
    Subgroup (Perm (z + 4)) :=
  Zn_centralExtensionSubgroup z Extraspecial_2_plus_order8_subgroup

theorem NoNoRepresentable_Zn_times_Extraspecial_2_plus_order8
    (z : ℕ) (hz : 3 ≤ z) :
    NoNoRepresentable (Zn_times_Extraspecial_2_plus_order8_subgroup z) :=
  NoNoRepresentable_Zn_centralExtension z
    Extraspecial_2_plus_order8_subgroup hz
    NoNoRepresentable_Extraspecial_2_plus_order8

/-! ## Coverage notes -/

def LinearFamiliesNoNoAdded : List String :=
  ["GL(2,2)", "GL(3,2)", "AGL(1,5)", "AGL(1,7)", "AGL(2,2)",
    "PGL(2,3)", "PGL(2,5)", "PSL(2,5)", "PSL(3,2)",
    "direct powers G^r for any no-no G", "central extensions Z_n x G",
    "Frobenius F20", "Frobenius F21", "extraspecial 2-group D8"]

theorem linearFamiliesNoNoAdded_count :
    LinearFamiliesNoNoAdded.length = 14 :=
  rfl

def LinearFamiliesHonestUnresolved : List String :=
  ["general GL(n,q)", "general AGL(n,q)", "general PGL(n,q)",
    "general PSL(n,q)", "larger extraspecial p-groups via central products"]

theorem linearFamiliesHonestUnresolved_count :
    LinearFamiliesHonestUnresolved.length = 5 :=
  rfl

end LinearFamilies

end PermGroupBoolean.Q2nono

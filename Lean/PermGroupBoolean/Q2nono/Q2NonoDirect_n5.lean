import PermGroupBoolean.Q2nono.Statement
import PermGroupBoolean.Q2nono.Q2nonoMain
import PermGroupBoolean.Q2nono.Q2NonoDirect_n4
import PermGroupBoolean.Q2nono.Q2NonoDirect_hDegenerateLibraryClosure

/-!
# Direct n = 5 no-no surface

This file records the current finite `S₅` surface for the `Q2nono` direction.

The unrestricted subgroup classification of `S₅` is not asserted here.  Instead
we expose the class representatives that are already covered by the concrete
no-no library and its structural closures: cyclic representatives, the two
`C₂` classes, the two `V₄` classes, `C₆`, the available dihedral classes,
`S₃ × S₂`, `S₄`, and `S₅`.

As in `Q2NonoDirect_n4`, the fully unrestricted specialization below is only a
wrapper around the existing open global marker `q2nono_theorem`.  The honest
standard-cone content added here is
`Q2NonoConjecture_at_n_eq_5_for_library_conjugacy_representatives`.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

abbrev S5Perm := Equiv.Perm (Fin 5)

namespace DirectN5

/-! ## Library-covered `S₅` conjugacy-class representatives -/

def S5_C2_transposition_subgroup : Subgroup S5Perm :=
  C_2_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 3)))

theorem NoNoRepresentable_S5_C2_transposition :
    NoNoRepresentable S5_C2_transposition_subgroup :=
  NoNoRepresentable_pad C_2_subgroup NoNoRepresentable_C_2

def S5_C2_doubleTransposition_subgroup : Subgroup S5Perm :=
  DirectN4.S4_C2_doubleTransposition_subgroup.blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S5_C2_doubleTransposition :
    NoNoRepresentable S5_C2_doubleTransposition_subgroup :=
  NoNoRepresentable_pad DirectN4.S4_C2_doubleTransposition_subgroup
    DirectN4.NoNoRepresentable_S4_C2_doubleTransposition

def S5_C3_subgroup : Subgroup S5Perm :=
  C_3_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 2)))

theorem NoNoRepresentable_S5_C3 :
    NoNoRepresentable S5_C3_subgroup :=
  NoNoRepresentable_pad C_3_subgroup NoNoRepresentable_C_3

def S5_C4_subgroup : Subgroup S5Perm :=
  C_4_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S5_C4 :
    NoNoRepresentable S5_C4_subgroup :=
  NoNoRepresentable_pad C_4_subgroup NoNoRepresentable_C_4

def S5_C5_subgroup : Subgroup S5Perm :=
  C_5_subgroup

theorem NoNoRepresentable_S5_C5 :
    NoNoRepresentable S5_C5_subgroup :=
  NoNoRepresentable_C_5

def S5_V4_product_subgroup : Subgroup S5Perm :=
  DirectN4.S4_V4_product_subgroup.blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S5_V4_product :
    NoNoRepresentable S5_V4_product_subgroup :=
  NoNoRepresentable_pad DirectN4.S4_V4_product_subgroup
    DirectN4.NoNoRepresentable_S4_V4_product

def S5_V4_normal_subgroup : Subgroup S5Perm :=
  DirectN4.S4_V4_normal_subgroup.blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S5_V4_normal :
    NoNoRepresentable S5_V4_normal_subgroup :=
  NoNoRepresentable_pad DirectN4.S4_V4_normal_subgroup
    DirectN4.NoNoRepresentable_S4_V4_normal

def S5_C6_subgroup : Subgroup S5Perm :=
  C_3_subgroup.blockDiag C_2_subgroup

theorem NoNoRepresentable_S5_C6 :
    NoNoRepresentable S5_C6_subgroup :=
  NoNoRepresentable_product C_3_subgroup C_2_subgroup
    NoNoRepresentable_C_3 NoNoRepresentable_C_2

def S5_S3_fixing_two_subgroup : Subgroup S5Perm :=
  (⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 2)))

theorem NoNoRepresentable_S5_S3_fixing_two :
    NoNoRepresentable S5_S3_fixing_two_subgroup :=
  NoNoRepresentable_pad (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    NoNoRepresentable_S_3

def S5_D4_subgroup : Subgroup S5Perm :=
  D_4_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S5_D4 :
    NoNoRepresentable S5_D4_subgroup :=
  NoNoRepresentable_pad D_4_subgroup NoNoRepresentable_D_4

def S5_D5_subgroup : Subgroup S5Perm :=
  D_5_subgroup

theorem NoNoRepresentable_S5_D5 :
    NoNoRepresentable S5_D5_subgroup :=
  NoNoRepresentable_D_5

def S5_S3_times_S2_subgroup : Subgroup S5Perm :=
  (⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag C_2_subgroup

theorem NoNoRepresentable_S5_S3_times_S2 :
    NoNoRepresentable S5_S3_times_S2_subgroup :=
  NoNoRepresentable_product (⊤ : Subgroup (Equiv.Perm (Fin 3))) C_2_subgroup
    NoNoRepresentable_S_3 NoNoRepresentable_C_2

def S5_S4_pointStabilizer_subgroup : Subgroup S5Perm :=
  (⊤ : Subgroup (Equiv.Perm (Fin 4))).blockDiag
    (⊥ : Subgroup (Equiv.Perm (Fin 1)))

theorem NoNoRepresentable_S5_S4_pointStabilizer :
    NoNoRepresentable S5_S4_pointStabilizer_subgroup :=
  NoNoRepresentable_pad (⊤ : Subgroup (Equiv.Perm (Fin 4)))
    NoNoRepresentable_S_4

def S5_top_subgroup : Subgroup S5Perm :=
  ⊤

theorem NoNoRepresentable_S5_top :
    NoNoRepresentable S5_top_subgroup :=
  NoNoRepresentable_S_5

/-!
`S₅` has more conjugacy classes than the representatives listed below.  The
unsupported classes include the natural-degree `A₄`/`A₅` obstructions, the
affine Frobenius group `AGL(1,5)`, and the diagonal/sign `S₃` action.  They are
left out of this coverage predicate rather than silently routed through the
global open theorem.
-/
def S5LibraryConjugacyRepresentativeCovered (G : Subgroup S5Perm) : Prop :=
  G = S5_C2_transposition_subgroup ∨
  G = S5_C2_doubleTransposition_subgroup ∨
  G = S5_C3_subgroup ∨
  G = S5_C4_subgroup ∨
  G = S5_C5_subgroup ∨
  G = S5_V4_product_subgroup ∨
  G = S5_V4_normal_subgroup ∨
  G = S5_C6_subgroup ∨
  G = S5_S3_fixing_two_subgroup ∨
  G = S5_D4_subgroup ∨
  G = S5_D5_subgroup ∨
  G = S5_S3_times_S2_subgroup ∨
  G = S5_S4_pointStabilizer_subgroup ∨
  G = S5_top_subgroup

theorem Q2NonoConjecture_at_n_eq_5_for_library_conjugacy_representatives :
    ∀ (G : Subgroup S5Perm),
      S5LibraryConjugacyRepresentativeCovered G →
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hcov _hGne _hRep
  rcases hcov with hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG |
    hG | hG | hG
  · rw [hG]
    exact NoNoRepresentable_S5_C2_transposition
  · rw [hG]
    exact NoNoRepresentable_S5_C2_doubleTransposition
  · rw [hG]
    exact NoNoRepresentable_S5_C3
  · rw [hG]
    exact NoNoRepresentable_S5_C4
  · rw [hG]
    exact NoNoRepresentable_S5_C5
  · rw [hG]
    exact NoNoRepresentable_S5_V4_product
  · rw [hG]
    exact NoNoRepresentable_S5_V4_normal
  · rw [hG]
    exact NoNoRepresentable_S5_C6
  · rw [hG]
    exact NoNoRepresentable_S5_S3_fixing_two
  · rw [hG]
    exact NoNoRepresentable_S5_D4
  · rw [hG]
    exact NoNoRepresentable_S5_D5
  · rw [hG]
    exact NoNoRepresentable_S5_S3_times_S2
  · rw [hG]
    exact NoNoRepresentable_S5_S4_pointStabilizer
  · rw [hG]
    exact NoNoRepresentable_S5_top

end DirectN5

/- 历史从 sorry 壳导出的全称包装已隔离；具体家族证明保留。 -/

end PermGroupBoolean.Q2nono

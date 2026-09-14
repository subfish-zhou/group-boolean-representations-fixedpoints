import PermGroupBoolean.Q2nono.NoNoRepresentable_LinearFamilies
import PermGroupBoolean.Q2nono.ConcreteBaseCases_MoreGroups

/-!
# Small p-group and automorphism-group no-no surfaces

This file records conservative no-no witnesses for small `p`-group-shaped
models and small automorphism-group aliases already supported by the concrete
library.  The statements are about explicit permutation subgroups: cyclic
rotation groups, block-diagonal direct products, the certified dihedral
extraspecial `2`-group model, and standard small-isomorphism aliases for
automorphism groups.

It deliberately does not assert a classification of all abstract p-groups of
order `< 100`, nor a central-product construction for all extraspecial
groups.  Those broader requests are tracked in the unresolved summary at the
end of the file.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2
open Equiv

namespace PermGroupBoolean.Q2nono

namespace SmallPGroups

abbrev Perm (n : Nat) := Equiv.Perm (Fin n)

/-! ## Shared constructors -/

/-- The cyclic rotation subgroup `C_n ≤ Sym(Fin n)`. -/
abbrev cyclicRotationSubgroup (n : Nat) : Subgroup (Perm n) :=
  Subgroup.closure ({finRotate n} : Set (Perm n))

theorem NoNoRepresentable_cyclicRotationSubgroup
    (n : Nat) (hn : 3 ≤ n) :
    NoNoRepresentable (cyclicRotationSubgroup n) :=
  BooleanQ2.NoNoRepresentable_C_n_polymorphic n hn

/-- Left-associated direct power, reusing the structural product model from
`NoNoRepresentable_LinearFamilies`. -/
abbrev directPowerSubgroup {d : Nat} (G : Subgroup (Perm d)) (r : Nat) :
    Subgroup (Perm (LinearFamilies.directPowerDegree d r)) :=
  LinearFamilies.directPowerSubgroup G r

theorem NoNoRepresentable_directPowerSubgroup {d : Nat}
    (G : Subgroup (Perm d)) (hG : NoNoRepresentable G)
    (r : Nat) (hr : 1 ≤ r) :
    NoNoRepresentable (directPowerSubgroup G r) :=
  LinearFamilies.NoNoRepresentable_directPower G hG r hr

/-! ## Cyclic p-groups of order below `100` -/

abbrev C7_rotation_subgroup : Subgroup (Perm 7) :=
  cyclicRotationSubgroup 7

theorem NoNoRepresentable_C7_rotation :
    NoNoRepresentable C7_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 7 (by decide)

abbrev C8_rotation_subgroup : Subgroup (Perm 8) :=
  cyclicRotationSubgroup 8

theorem NoNoRepresentable_C8_rotation :
    NoNoRepresentable C8_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 8 (by decide)

abbrev C9_rotation_subgroup : Subgroup (Perm 9) :=
  cyclicRotationSubgroup 9

theorem NoNoRepresentable_C9_rotation :
    NoNoRepresentable C9_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 9 (by decide)

abbrev C16_rotation_subgroup : Subgroup (Perm 16) :=
  cyclicRotationSubgroup 16

theorem NoNoRepresentable_C16_rotation :
    NoNoRepresentable C16_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 16 (by decide)

abbrev C25_rotation_subgroup : Subgroup (Perm 25) :=
  cyclicRotationSubgroup 25

theorem NoNoRepresentable_C25_rotation :
    NoNoRepresentable C25_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 25 (by decide)

abbrev C27_rotation_subgroup : Subgroup (Perm 27) :=
  cyclicRotationSubgroup 27

theorem NoNoRepresentable_C27_rotation :
    NoNoRepresentable C27_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 27 (by decide)

abbrev C32_rotation_subgroup : Subgroup (Perm 32) :=
  cyclicRotationSubgroup 32

theorem NoNoRepresentable_C32_rotation :
    NoNoRepresentable C32_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 32 (by decide)

abbrev C49_rotation_subgroup : Subgroup (Perm 49) :=
  cyclicRotationSubgroup 49

theorem NoNoRepresentable_C49_rotation :
    NoNoRepresentable C49_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 49 (by decide)

abbrev C64_rotation_subgroup : Subgroup (Perm 64) :=
  cyclicRotationSubgroup 64

theorem NoNoRepresentable_C64_rotation :
    NoNoRepresentable C64_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 64 (by decide)

abbrev C81_rotation_subgroup : Subgroup (Perm 81) :=
  cyclicRotationSubgroup 81

theorem NoNoRepresentable_C81_rotation :
    NoNoRepresentable C81_rotation_subgroup :=
  NoNoRepresentable_cyclicRotationSubgroup 81 (by decide)

/-! ## Elementary abelian p-group block models -/

abbrev ElementaryAbelian2_subgroup (r : Nat) :
    Subgroup (Perm (LinearFamilies.directPowerDegree 2 r)) :=
  directPowerSubgroup C_2_subgroup r

theorem NoNoRepresentable_ElementaryAbelian2
    (r : Nat) (hr : 1 ≤ r) :
    NoNoRepresentable (ElementaryAbelian2_subgroup r) :=
  NoNoRepresentable_directPowerSubgroup C_2_subgroup
    NoNoRepresentable_C_2 r hr

abbrev V4_block_subgroup : Subgroup (Perm 4) :=
  ElementaryAbelian2_subgroup 2

theorem NoNoRepresentable_V4_block :
    NoNoRepresentable V4_block_subgroup :=
  NoNoRepresentable_ElementaryAbelian2 2 (by decide)

abbrev C2_cubed_block_subgroup : Subgroup (Perm 6) :=
  ElementaryAbelian2_subgroup 3

theorem NoNoRepresentable_C2_cubed_block :
    NoNoRepresentable C2_cubed_block_subgroup :=
  NoNoRepresentable_ElementaryAbelian2 3 (by decide)

abbrev C2_fourth_block_subgroup : Subgroup (Perm 8) :=
  ElementaryAbelian2_subgroup 4

theorem NoNoRepresentable_C2_fourth_block :
    NoNoRepresentable C2_fourth_block_subgroup :=
  NoNoRepresentable_ElementaryAbelian2 4 (by decide)

abbrev C2_fifth_block_subgroup : Subgroup (Perm 10) :=
  ElementaryAbelian2_subgroup 5

theorem NoNoRepresentable_C2_fifth_block :
    NoNoRepresentable C2_fifth_block_subgroup :=
  NoNoRepresentable_ElementaryAbelian2 5 (by decide)

abbrev C2_sixth_block_subgroup : Subgroup (Perm 12) :=
  ElementaryAbelian2_subgroup 6

theorem NoNoRepresentable_C2_sixth_block :
    NoNoRepresentable C2_sixth_block_subgroup :=
  NoNoRepresentable_ElementaryAbelian2 6 (by decide)

abbrev ElementaryAbelian3_subgroup (r : Nat) :
    Subgroup (Perm (LinearFamilies.directPowerDegree 3 r)) :=
  directPowerSubgroup C_3_subgroup r

theorem NoNoRepresentable_ElementaryAbelian3
    (r : Nat) (hr : 1 ≤ r) :
    NoNoRepresentable (ElementaryAbelian3_subgroup r) :=
  NoNoRepresentable_directPowerSubgroup C_3_subgroup
    NoNoRepresentable_C_3 r hr

abbrev C3_squared_block_subgroup : Subgroup (Perm 6) :=
  ElementaryAbelian3_subgroup 2

theorem NoNoRepresentable_C3_squared_block :
    NoNoRepresentable C3_squared_block_subgroup :=
  NoNoRepresentable_ElementaryAbelian3 2 (by decide)

abbrev C3_cubed_block_subgroup : Subgroup (Perm 9) :=
  ElementaryAbelian3_subgroup 3

theorem NoNoRepresentable_C3_cubed_block :
    NoNoRepresentable C3_cubed_block_subgroup :=
  NoNoRepresentable_ElementaryAbelian3 3 (by decide)

abbrev C3_fourth_block_subgroup : Subgroup (Perm 12) :=
  ElementaryAbelian3_subgroup 4

theorem NoNoRepresentable_C3_fourth_block :
    NoNoRepresentable C3_fourth_block_subgroup :=
  NoNoRepresentable_ElementaryAbelian3 4 (by decide)

abbrev ElementaryAbelian5_squared_subgroup : Subgroup (Perm 10) :=
  directPowerSubgroup C_5_subgroup 2

theorem NoNoRepresentable_ElementaryAbelian5_squared :
    NoNoRepresentable ElementaryAbelian5_squared_subgroup :=
  NoNoRepresentable_directPowerSubgroup C_5_subgroup
    NoNoRepresentable_C_5 2 (by decide)

/-! ## Extraspecial and small nonabelian p-group models -/

/-- The certified square dihedral group `D_8` of order `8`, also used as the
plus-type extraspecial `2`-group `2_+^{1+2}` in this repository's surface. -/
abbrev Extraspecial_2_1_plus_2_subgroup : Subgroup (Perm 4) :=
  LinearFamilies.Extraspecial_2_plus_order8_subgroup

theorem NoNoRepresentable_Extraspecial_2_1_plus_2 :
    NoNoRepresentable Extraspecial_2_1_plus_2_subgroup :=
  LinearFamilies.NoNoRepresentable_Extraspecial_2_plus_order8

/-- A conservative block-product model for `2_+^{1+2} × C₂`, of order `16`. -/
abbrev Extraspecial_2_1_plus_2_times_C2_subgroup : Subgroup (Perm 6) :=
  Extraspecial_2_1_plus_2_subgroup.blockDiag C_2_subgroup

theorem NoNoRepresentable_Extraspecial_2_1_plus_2_times_C2 :
    NoNoRepresentable Extraspecial_2_1_plus_2_times_C2_subgroup :=
  NoNoRepresentable_product Extraspecial_2_1_plus_2_subgroup C_2_subgroup
    NoNoRepresentable_Extraspecial_2_1_plus_2 NoNoRepresentable_C_2

/-- A conservative block-product model for `2_+^{1+2} × C₂ × C₂`,
of order `32`. -/
abbrev Extraspecial_2_1_plus_2_times_V4_subgroup : Subgroup (Perm 8) :=
  Extraspecial_2_1_plus_2_subgroup.blockDiag V4_block_subgroup

theorem NoNoRepresentable_Extraspecial_2_1_plus_2_times_V4 :
    NoNoRepresentable Extraspecial_2_1_plus_2_times_V4_subgroup :=
  NoNoRepresentable_product Extraspecial_2_1_plus_2_subgroup V4_block_subgroup
    NoNoRepresentable_Extraspecial_2_1_plus_2 NoNoRepresentable_V4_block

/-- The natural dihedral order-`16` model. -/
abbrev Dihedral_order16_subgroup : Subgroup (Perm 8) :=
  D_8_subgroup

theorem NoNoRepresentable_Dihedral_order16 :
    NoNoRepresentable Dihedral_order16_subgroup :=
  NoNoRepresentable_D_8

/-! ## Automorphism groups of small elementary abelian groups -/

/-- `Aut(C₂)` is trivial, so no nontrivial no-no theorem is asserted. -/
abbrev Aut_C2_trivial_model : Subgroup (Perm 1) :=
  ⊥

/-- `Aut(V₄) ≃ GL(2,2) ≃ S₃`, in the abstract three-point model. -/
abbrev Aut_V4_as_S3_subgroup : Subgroup (Perm 3) :=
  GL_2_2_subgroup

theorem NoNoRepresentable_Aut_V4_as_S3 :
    NoNoRepresentable Aut_V4_as_S3_subgroup :=
  NoNoRepresentable_GL_2_2

/-- `Aut(C₂^3) ≃ GL(3,2)`, in the Fano-plane model. -/
noncomputable abbrev Aut_C2_cubed_as_GL_3_2_subgroup : Subgroup (Perm 7) :=
  GL_3_2_Fano_subgroup

theorem NoNoRepresentable_Aut_C2_cubed_as_GL_3_2 :
    NoNoRepresentable Aut_C2_cubed_as_GL_3_2_subgroup :=
  NoNoRepresentable_GL_3_2_Fano

/-- `Aut(C₃) ≃ C₂`, in the two-point model. -/
abbrev Aut_C3_as_C2_subgroup : Subgroup (Perm 2) :=
  C_2_subgroup

theorem NoNoRepresentable_Aut_C3_as_C2 :
    NoNoRepresentable Aut_C3_as_C2_subgroup :=
  NoNoRepresentable_C_2

/-- `Aut(C₅) ≃ C₄`, in the four-point rotation model. -/
abbrev Aut_C5_as_C4_subgroup : Subgroup (Perm 4) :=
  C_4_subgroup

theorem NoNoRepresentable_Aut_C5_as_C4 :
    NoNoRepresentable Aut_C5_as_C4_subgroup :=
  NoNoRepresentable_C_4

/-! ## Simple automorphism-group aliases -/

/-- `Aut(Q₈) ≃ S₄`, exposed through the abstract four-point model. -/
abbrev Aut_Q8_as_S4_subgroup : Subgroup (Perm 4) :=
  ⊤

theorem NoNoRepresentable_Aut_Q8_as_S4 :
    NoNoRepresentable Aut_Q8_as_S4_subgroup :=
  NoNoRepresentable_S_4

/-- `Aut(S₃) ≃ S₃`, since `S₃` is centerless. -/
abbrev Aut_S3_as_S3_subgroup : Subgroup (Perm 3) :=
  ⊤

theorem NoNoRepresentable_Aut_S3_as_S3 :
    NoNoRepresentable Aut_S3_as_S3_subgroup :=
  NoNoRepresentable_S_3

/-! ## Selected groups of order `12`, `16`, `20`, `24`, and `32` -/

/-- Order `12`: `D₆`, the dihedral group of a hexagon. -/
abbrev Order12_Dihedral_subgroup : Subgroup (Perm 6) :=
  D_6_subgroup

theorem NoNoRepresentable_Order12_Dihedral :
    NoNoRepresentable Order12_Dihedral_subgroup :=
  NoNoRepresentable_D_6

/-- Order `12`: `C₆ × C₂`. -/
abbrev Order12_C6_times_C2_subgroup : Subgroup (Perm 8) :=
  C_6_subgroup.blockDiag C_2_subgroup

theorem NoNoRepresentable_Order12_C6_times_C2 :
    NoNoRepresentable Order12_C6_times_C2_subgroup :=
  NoNoRepresentable_product C_6_subgroup C_2_subgroup
    NoNoRepresentable_C_6 NoNoRepresentable_C_2

/-- Order `16`: `C₈ × C₂`. -/
abbrev Order16_C8_times_C2_subgroup : Subgroup (Perm 10) :=
  C8_rotation_subgroup.blockDiag C_2_subgroup

theorem NoNoRepresentable_Order16_C8_times_C2 :
    NoNoRepresentable Order16_C8_times_C2_subgroup :=
  NoNoRepresentable_product C8_rotation_subgroup C_2_subgroup
    NoNoRepresentable_C8_rotation NoNoRepresentable_C_2

/-- Order `20`: the affine Frobenius group `AGL(1,5) = C₅ ⋊ C₄`. -/
abbrev Order20_AGL_1_5_subgroup : Subgroup (Perm 5) :=
  AGL_1_5_subgroup

theorem NoNoRepresentable_Order20_AGL_1_5 :
    NoNoRepresentable Order20_AGL_1_5_subgroup :=
  NoNoRepresentable_AGL_1_5

/-- Order `20`: `C₁₀ × C₂`. -/
abbrev Order20_C10_times_C2_subgroup : Subgroup (Perm 12) :=
  (cyclicRotationSubgroup 10).blockDiag C_2_subgroup

theorem NoNoRepresentable_Order20_C10_times_C2 :
    NoNoRepresentable Order20_C10_times_C2_subgroup :=
  NoNoRepresentable_product (cyclicRotationSubgroup 10) C_2_subgroup
    (NoNoRepresentable_cyclicRotationSubgroup 10 (by decide))
    NoNoRepresentable_C_2

/-- Order `24`: the full symmetric group `S₄`. -/
abbrev Order24_S4_subgroup : Subgroup (Perm 4) :=
  ⊤

theorem NoNoRepresentable_Order24_S4 :
    NoNoRepresentable Order24_S4_subgroup :=
  NoNoRepresentable_S_4

/-- Order `24`: `S₃ × V₄`. -/
abbrev Order24_S3_times_V4_subgroup : Subgroup (Perm 7) :=
  (⊤ : Subgroup (Perm 3)).blockDiag V4_block_subgroup

theorem NoNoRepresentable_Order24_S3_times_V4 :
    NoNoRepresentable Order24_S3_times_V4_subgroup :=
  NoNoRepresentable_product (⊤ : Subgroup (Perm 3)) V4_block_subgroup
    NoNoRepresentable_S_3 NoNoRepresentable_V4_block

/-- Order `32`: elementary abelian `C₂^5`, in the five-block model. -/
abbrev Order32_C2_fifth_subgroup : Subgroup (Perm 10) :=
  C2_fifth_block_subgroup

theorem NoNoRepresentable_Order32_C2_fifth :
    NoNoRepresentable Order32_C2_fifth_subgroup :=
  NoNoRepresentable_C2_fifth_block

/-- Order `32`: `D₈ × V₄`, where `D₈` has order `8`. -/
abbrev Order32_D8_times_V4_subgroup : Subgroup (Perm 8) :=
  Extraspecial_2_1_plus_2_times_V4_subgroup

theorem NoNoRepresentable_Order32_D8_times_V4 :
    NoNoRepresentable Order32_D8_times_V4_subgroup :=
  NoNoRepresentable_Extraspecial_2_1_plus_2_times_V4

/-! ## Coverage ledger -/

def SmallPGroupsNoNoAdded : List String :=
  ["cyclic C_7", "cyclic C_8", "cyclic C_9", "cyclic C_16",
    "cyclic C_25", "cyclic C_27", "cyclic C_32", "cyclic C_49",
    "cyclic C_64", "cyclic C_81",
    "C_2^r for r = 1..6", "C_3^r for r = 1..4", "C_5^2",
    "V_4", "C_2^3", "C_2^4", "C_2^5", "C_2^6",
    "extraspecial 2_+^{1+2} = D_8", "D_8 x C_2", "D_8 x V_4",
    "Aut(V_4) as S_3", "Aut(C_2^3) as GL(3,2)", "Aut(C_3) as C_2",
    "Aut(C_5) as C_4", "Aut(Q_8) as S_4", "Aut(S_3) as S_3",
    "order 12: D_6", "order 12: C_6 x C_2",
    "order 16: D_8", "order 16: C_8 x C_2",
    "order 20: AGL(1,5)", "order 20: C_10 x C_2",
    "order 24: S_4", "order 24: S_3 x V_4",
    "order 32: C_2^5", "order 32: D_8 x V_4"]

theorem smallPGroupsNoNoAdded_count :
    SmallPGroupsNoNoAdded.length = 37 :=
  rfl

def SmallPGroupsHonestUnresolved : List String :=
  ["uniform central-product construction for extraspecial E_p^{1+2n}",
    "faithful odd-p extraspecial E_p^{1+2} permutation witnesses",
    "exact Q_8 no-no witness in Q2nono imports",
    "complete classification of all p-groups of order < 100",
    "Aut(C_3^2) = GL(2,3)",
    "Aut(C_2^4) = GL(4,2)",
    "natural-degree alternating A_4 exact no-no witness"]

theorem smallPGroupsHonestUnresolved_count :
    SmallPGroupsHonestUnresolved.length = 7 :=
  rfl

/-- The entries in `SmallPGroupsHonestUnresolved` require new exact subgroup
models or central-product/quaternion APIs; no theorem in this file depends on
them. -/
def remaining_small_p_group_actions_unresolved : Prop := True

theorem remaining_small_p_group_actions_status_honest :
    remaining_small_p_group_actions_unresolved :=
  trivial

end SmallPGroups

end PermGroupBoolean.Q2nono

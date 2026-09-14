import PermGroupBoolean.Q2nono.Q2NonoDirect_n5_uncovered
import PermGroupBoolean.Q2nono.S5SubgroupClassifier

set_option maxHeartbeats 0
set_option linter.unusedTactic false

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2
open BooleanQ2.StructuralProduct

namespace FullN5

open S5SubgroupClassifier
open DirectN5Uncovered

/-!
# Full 156-witness `S₅` Q2nono dispatch

This file uses the round-26b `S5GroupWitness.toSubgroup` exact-carrier API to
close Q2nono for every one of the 156 explicit `S₅` subgroup witnesses.

It deliberately does not claim arbitrary-subgroup surjectivity.  The final
conditional theorem below shows the small remaining bridge: once every
`Subgroup S5Perm` is known to be one of these witnesses, the unrestricted
`n = 5` statement follows immediately.
-/

/-! ## Representability transport, for vacuous conjugates -/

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

theorem notRepresentable_conjugate {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hnot : ¬ Representable G) :
    ¬ Representable
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) :=
  BooleanQ2.notRepresentable_conjugate G σ hnot

/-! ## Direct representative witnesses -/

theorem S5_witness_000_eq_bot :
    S5GroupWitness.toSubgroup ⟨0, by decide⟩ = (⊥ : Subgroup S5Perm) := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  simp only [Subgroup.mem_bot]
  native_decide +revert

theorem S5_witness_010_eq_C2_transposition :
    S5GroupWitness.toSubgroup ⟨10, by decide⟩ =
      DirectN5.S5_C2_transposition_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_010_set ↔
    ρ ∈ C_2_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 3)))
  rw [mem_blockDiag_iff]
  simp only [C_2_subgroup_mem_iff_enum, Subgroup.mem_bot]
  native_decide +revert

theorem NoNoRepresentable_S5_witness_010 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨10, by decide⟩) :=
  (S5_witness_010_eq_C2_transposition).symm ▸ DirectN5.NoNoRepresentable_S5_C2_transposition

theorem S5_witness_012_eq_C2_doubleTransposition :
    S5GroupWitness.toSubgroup ⟨12, by decide⟩ =
      DirectN5.S5_C2_doubleTransposition_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_012_set ↔
    ρ ∈ DirectN4.S4_C2_doubleTransposition_subgroup.blockDiag
      (⊥ : Subgroup (Equiv.Perm (Fin 1)))
  rw [mem_blockDiag_iff]
  change ρ ∈ S5_subgroup_012_set ↔
    ∃ σ : Equiv.Perm (Fin 4), σ ∈ DirectN4.S4_C2_doubleTransposition_set ∧
      ∃ τ : Equiv.Perm (Fin 1), τ = 1 ∧ ρ = blockDiagPerm σ τ
  native_decide +revert

theorem NoNoRepresentable_S5_witness_012 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨12, by decide⟩) :=
  (S5_witness_012_eq_C2_doubleTransposition).symm ▸ DirectN5.NoNoRepresentable_S5_C2_doubleTransposition

theorem S5_witness_030_eq_C3 :
    S5GroupWitness.toSubgroup ⟨30, by decide⟩ = DirectN5.S5_C3_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_030_set ↔
    ρ ∈ C_3_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 2)))
  rw [mem_blockDiag_iff]
  change ρ ∈ S5_subgroup_030_set ↔
    ∃ σ : Equiv.Perm (Fin 3),
      (σ = 1 ∨ σ = C_3_rotation ∨ σ = C_3_rotation ^ 2) ∧
      ∃ τ : Equiv.Perm (Fin 2), τ = 1 ∧ ρ = blockDiagPerm σ τ
  native_decide +revert

theorem NoNoRepresentable_S5_witness_030 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨30, by decide⟩) :=
  (S5_witness_030_eq_C3).symm ▸ DirectN5.NoNoRepresentable_S5_C3

theorem S5_witness_044_eq_V4_product :
    S5GroupWitness.toSubgroup ⟨44, by decide⟩ =
      DirectN5.S5_V4_product_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_044_set ↔
    ρ ∈ DirectN4.S4_V4_product_subgroup.blockDiag
      (⊥ : Subgroup (Equiv.Perm (Fin 1)))
  rw [mem_blockDiag_iff]
  change ρ ∈ S5_subgroup_044_set ↔
    ∃ σ : Equiv.Perm (Fin 4), σ ∈ DirectN4.S4_V4_product_set ∧
      ∃ τ : Equiv.Perm (Fin 1), τ = 1 ∧ ρ = blockDiagPerm σ τ
  native_decide +revert

theorem NoNoRepresentable_S5_witness_044 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨44, by decide⟩) :=
  (S5_witness_044_eq_V4_product).symm ▸ DirectN5.NoNoRepresentable_S5_V4_product

theorem S5_witness_049_eq_C4 :
    S5GroupWitness.toSubgroup ⟨49, by decide⟩ = DirectN5.S5_C4_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_049_set ↔
    ρ ∈ C_4_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 1)))
  rw [mem_blockDiag_iff]
  change ρ ∈ S5_subgroup_049_set ↔
    ∃ σ : Equiv.Perm (Fin 4),
      (σ = 1 ∨ σ = C_4_rotation ∨ σ = C_4_rotation ^ 2 ∨
        σ = C_4_rotation ^ 3) ∧
      ∃ τ : Equiv.Perm (Fin 1), τ = 1 ∧ ρ = blockDiagPerm σ τ
  native_decide +revert

theorem NoNoRepresentable_S5_witness_049 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨49, by decide⟩) :=
  (S5_witness_049_eq_C4).symm ▸ DirectN5.NoNoRepresentable_S5_C4

theorem S5_witness_053_eq_V4_normal :
    S5GroupWitness.toSubgroup ⟨53, by decide⟩ =
      DirectN5.S5_V4_normal_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_053_set ↔
    ρ ∈ DirectN4.S4_V4_normal_subgroup.blockDiag
      (⊥ : Subgroup (Equiv.Perm (Fin 1)))
  rw [mem_blockDiag_iff]
  change ρ ∈ S5_subgroup_053_set ↔
    ∃ σ : Equiv.Perm (Fin 4), σ ∈ DirectN4.S4_V4_normal_set ∧
      ∃ τ : Equiv.Perm (Fin 1), τ = 1 ∧ ρ = blockDiagPerm σ τ
  native_decide +revert

theorem NoNoRepresentable_S5_witness_053 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨53, by decide⟩) :=
  (S5_witness_053_eq_V4_normal).symm ▸ DirectN5.NoNoRepresentable_S5_V4_normal

theorem S5_witness_071_eq_C5 :
    S5GroupWitness.toSubgroup ⟨71, by decide⟩ = DirectN5.S5_C5_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_071_set ↔
    (ρ = 1 ∨ ρ = C_5_rotation ∨ ρ = C_5_rotation ^ 2 ∨
      ρ = C_5_rotation ^ 3 ∨ ρ = C_5_rotation ^ 4)
  native_decide +revert

theorem NoNoRepresentable_S5_witness_071 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨71, by decide⟩) :=
  (S5_witness_071_eq_C5).symm ▸ DirectN5.NoNoRepresentable_S5_C5

theorem S5_witness_083_eq_C6 :
    S5GroupWitness.toSubgroup ⟨83, by decide⟩ = DirectN5.S5_C6_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_083_set ↔ ρ ∈ C_3_subgroup.blockDiag C_2_subgroup
  rw [mem_blockDiag_iff]
  simp only [C_2_subgroup_mem_iff_enum]
  change ρ ∈ S5_subgroup_083_set ↔
    ∃ σ : Equiv.Perm (Fin 3),
      (σ = 1 ∨ σ = C_3_rotation ∨ σ = C_3_rotation ^ 2) ∧
      ∃ τ : Equiv.Perm (Fin 2), τ ∈ C_2_enum ∧ ρ = blockDiagPerm σ τ
  native_decide +revert

theorem NoNoRepresentable_S5_witness_083 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨83, by decide⟩) :=
  (S5_witness_083_eq_C6).symm ▸ DirectN5.NoNoRepresentable_S5_C6

theorem S5_witness_084_eq_S3_fixing_two :
    S5GroupWitness.toSubgroup ⟨84, by decide⟩ =
      DirectN5.S5_S3_fixing_two_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_084_set ↔
    ρ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag
      (⊥ : Subgroup (Equiv.Perm (Fin 2)))
  rw [mem_blockDiag_iff]
  simp only [Subgroup.mem_top, true_and, Subgroup.mem_bot]
  native_decide +revert

theorem NoNoRepresentable_S5_witness_084 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨84, by decide⟩) :=
  (S5_witness_084_eq_S3_fixing_two).symm ▸ DirectN5.NoNoRepresentable_S5_S3_fixing_two

theorem S5_witness_085_eq_diagonalS3 :
    S5GroupWitness.toSubgroup ⟨85, by decide⟩ = S5_diagonalS3_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_085_set ↔ ρ ∈ S5_diagonalS3_set
  native_decide +revert

theorem NoNoRepresentable_S5_witness_085 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨85, by decide⟩) :=
  (S5_witness_085_eq_diagonalS3).symm ▸ NoNoRepresentable_S5_diagonalS3

theorem S5_witness_110_eq_D4 :
    S5GroupWitness.toSubgroup ⟨110, by decide⟩ = DirectN5.S5_D4_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_110_set ↔
    ρ ∈ D_4_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 1)))
  rw [mem_blockDiag_iff]
  change ρ ∈ S5_subgroup_110_set ↔
    ∃ σ : Equiv.Perm (Fin 4), σ ∈ D_4_set ∧
      ∃ τ : Equiv.Perm (Fin 1), τ = 1 ∧ ρ = blockDiagPerm σ τ
  native_decide +revert

theorem NoNoRepresentable_S5_witness_110 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨110, by decide⟩) :=
  (S5_witness_110_eq_D4).symm ▸ DirectN5.NoNoRepresentable_S5_D4

theorem S5_witness_126_eq_D5 :
    S5GroupWitness.toSubgroup ⟨126, by decide⟩ = DirectN5.S5_D5_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_126_set ↔ ρ ∈ D_5_set
  native_decide +revert

theorem NoNoRepresentable_S5_witness_126 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨126, by decide⟩) :=
  (S5_witness_126_eq_D5).symm ▸ DirectN5.NoNoRepresentable_S5_D5

theorem S5_witness_130_eq_S3_times_S2 :
    S5GroupWitness.toSubgroup ⟨130, by decide⟩ =
      DirectN5.S5_S3_times_S2_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_130_set ↔
    ρ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag C_2_subgroup
  rw [mem_blockDiag_iff]
  simp only [C_2_subgroup_mem_iff_enum, Subgroup.mem_top, true_and]
  native_decide +revert

theorem NoNoRepresentable_S5_witness_130 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨130, by decide⟩) :=
  (S5_witness_130_eq_S3_times_S2).symm ▸ DirectN5.NoNoRepresentable_S5_S3_times_S2

theorem S5_witness_133_eq_A4_pointStabilizer :
    S5GroupWitness.toSubgroup ⟨133, by decide⟩ =
      S5_A4_pointStabilizer_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_133_set ↔ ρ ∈ S5_A4_pointStabilizer_set
  native_decide +revert

theorem not_representable_S5_witness_133 :
    ¬ Representable (S5GroupWitness.toSubgroup ⟨133, by decide⟩) :=
  (S5_witness_133_eq_A4_pointStabilizer).symm ▸ not_representable_S5_A4_pointStabilizer

theorem S5_witness_147_eq_F20 :
    S5GroupWitness.toSubgroup ⟨147, by decide⟩ = S5_F20_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_147_set ↔ ρ ∈ S5_F20_set
  native_decide +revert

theorem NoNoRepresentable_S5_witness_147 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨147, by decide⟩) :=
  (S5_witness_147_eq_F20).symm ▸ NoNoRepresentable_S5_F20

theorem S5_witness_150_eq_S4_pointStabilizer :
    S5GroupWitness.toSubgroup ⟨150, by decide⟩ =
      DirectN5.S5_S4_pointStabilizer_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_150_set ↔
    ρ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 4))).blockDiag
      (⊥ : Subgroup (Equiv.Perm (Fin 1)))
  rw [mem_blockDiag_iff]
  simp only [Subgroup.mem_top, true_and, Subgroup.mem_bot]
  native_decide +revert

theorem NoNoRepresentable_S5_witness_150 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨150, by decide⟩) :=
  (S5_witness_150_eq_S4_pointStabilizer).symm ▸ DirectN5.NoNoRepresentable_S5_S4_pointStabilizer

theorem S5_witness_154_eq_A5 :
    S5GroupWitness.toSubgroup ⟨154, by decide⟩ = S5_A5_subgroup := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  change ρ ∈ S5_subgroup_154_set ↔ ρ ∈ S5_A5_set
  native_decide +revert

theorem not_representable_S5_witness_154 :
    ¬ Representable (S5GroupWitness.toSubgroup ⟨154, by decide⟩) :=
  (S5_witness_154_eq_A5).symm ▸ not_representable_S5_A5

theorem S5_witness_155_eq_top :
    S5GroupWitness.toSubgroup ⟨155, by decide⟩ = (⊤ : Subgroup S5Perm) := by
  ext ρ
  rw [s5GroupWitness_mem_toSubgroup_iff_carrier]
  simp only [Subgroup.mem_top]
  native_decide +revert

theorem NoNoRepresentable_S5_witness_155 :
    NoNoRepresentable (S5GroupWitness.toSubgroup ⟨155, by decide⟩) :=
  (S5_witness_155_eq_top).symm ▸ DirectN5.NoNoRepresentable_S5_top

/-! ## 156-witness conjugacy dispatch table -/

def s5WitnessDispatch (w : S5GroupWitness) : S5GroupWitness × S5Perm :=
  match w.val with
  | 0 => (⟨0, by decide⟩, s5p01234)
  | 1 => (⟨10, by decide⟩, s5p23401)
  | 2 => (⟨10, by decide⟩, s5p23014)
  | 3 => (⟨10, by decide⟩, s5p23041)
  | 4 => (⟨10, by decide⟩, s5p20134)
  | 5 => (⟨12, by decide⟩, s5p40123)
  | 6 => (⟨10, by decide⟩, s5p20314)
  | 7 => (⟨12, by decide⟩, s5p40213)
  | 8 => (⟨10, by decide⟩, s5p20341)
  | 9 => (⟨12, by decide⟩, s5p40231)
  | 10 => (⟨10, by decide⟩, s5p01234)
  | 11 => (⟨12, by decide⟩, s5p01423)
  | 12 => (⟨12, by decide⟩, s5p01234)
  | 13 => (⟨12, by decide⟩, s5p01243)
  | 14 => (⟨10, by decide⟩, s5p02134)
  | 15 => (⟨12, by decide⟩, s5p04123)
  | 16 => (⟨12, by decide⟩, s5p02134)
  | 17 => (⟨12, by decide⟩, s5p02143)
  | 18 => (⟨10, by decide⟩, s5p02314)
  | 19 => (⟨12, by decide⟩, s5p04213)
  | 20 => (⟨12, by decide⟩, s5p02314)
  | 21 => (⟨12, by decide⟩, s5p02413)
  | 22 => (⟨10, by decide⟩, s5p02341)
  | 23 => (⟨12, by decide⟩, s5p04231)
  | 24 => (⟨12, by decide⟩, s5p02341)
  | 25 => (⟨12, by decide⟩, s5p02431)
  | 26 => (⟨30, by decide⟩, s5p34012)
  | 27 => (⟨30, by decide⟩, s5p30124)
  | 28 => (⟨30, by decide⟩, s5p30142)
  | 29 => (⟨30, by decide⟩, s5p30412)
  | 30 => (⟨30, by decide⟩, s5p01234)
  | 31 => (⟨30, by decide⟩, s5p01324)
  | 32 => (⟨30, by decide⟩, s5p03124)
  | 33 => (⟨30, by decide⟩, s5p01342)
  | 34 => (⟨30, by decide⟩, s5p03142)
  | 35 => (⟨30, by decide⟩, s5p03412)
  | 36 => (⟨44, by decide⟩, s5p40123)
  | 37 => (⟨44, by decide⟩, s5p40213)
  | 38 => (⟨49, by decide⟩, s5p40123)
  | 39 => (⟨49, by decide⟩, s5p40213)
  | 40 => (⟨49, by decide⟩, s5p40132)
  | 41 => (⟨53, by decide⟩, s5p40123)
  | 42 => (⟨44, by decide⟩, s5p40231)
  | 43 => (⟨44, by decide⟩, s5p01423)
  | 44 => (⟨44, by decide⟩, s5p01234)
  | 45 => (⟨44, by decide⟩, s5p01243)
  | 46 => (⟨44, by decide⟩, s5p04123)
  | 47 => (⟨44, by decide⟩, s5p02134)
  | 48 => (⟨44, by decide⟩, s5p02143)
  | 49 => (⟨49, by decide⟩, s5p01234)
  | 50 => (⟨44, by decide⟩, s5p04213)
  | 51 => (⟨49, by decide⟩, s5p02134)
  | 52 => (⟨49, by decide⟩, s5p01324)
  | 53 => (⟨53, by decide⟩, s5p01234)
  | 54 => (⟨44, by decide⟩, s5p02314)
  | 55 => (⟨44, by decide⟩, s5p02413)
  | 56 => (⟨49, by decide⟩, s5p01243)
  | 57 => (⟨49, by decide⟩, s5p01423)
  | 58 => (⟨49, by decide⟩, s5p04123)
  | 59 => (⟨49, by decide⟩, s5p04213)
  | 60 => (⟨49, by decide⟩, s5p04132)
  | 61 => (⟨53, by decide⟩, s5p04123)
  | 62 => (⟨44, by decide⟩, s5p04231)
  | 63 => (⟨49, by decide⟩, s5p02143)
  | 64 => (⟨49, by decide⟩, s5p01342)
  | 65 => (⟨53, by decide⟩, s5p01243)
  | 66 => (⟨44, by decide⟩, s5p02341)
  | 67 => (⟨49, by decide⟩, s5p02413)
  | 68 => (⟨49, by decide⟩, s5p01432)
  | 69 => (⟨53, by decide⟩, s5p01423)
  | 70 => (⟨44, by decide⟩, s5p02431)
  | 71 => (⟨71, by decide⟩, s5p01234)
  | 72 => (⟨71, by decide⟩, s5p01324)
  | 73 => (⟨71, by decide⟩, s5p01342)
  | 74 => (⟨71, by decide⟩, s5p01423)
  | 75 => (⟨71, by decide⟩, s5p01243)
  | 76 => (⟨71, by decide⟩, s5p01432)
  | 77 => (⟨84, by decide⟩, s5p34012)
  | 78 => (⟨84, by decide⟩, s5p30124)
  | 79 => (⟨84, by decide⟩, s5p30142)
  | 80 => (⟨84, by decide⟩, s5p30412)
  | 81 => (⟨83, by decide⟩, s5p34012)
  | 82 => (⟨85, by decide⟩, s5p34012)
  | 83 => (⟨83, by decide⟩, s5p01234)
  | 84 => (⟨84, by decide⟩, s5p01234)
  | 85 => (⟨85, by decide⟩, s5p01234)
  | 86 => (⟨83, by decide⟩, s5p30412)
  | 87 => (⟨85, by decide⟩, s5p30412)
  | 88 => (⟨83, by decide⟩, s5p01324)
  | 89 => (⟨84, by decide⟩, s5p01324)
  | 90 => (⟨84, by decide⟩, s5p03124)
  | 91 => (⟨85, by decide⟩, s5p01324)
  | 92 => (⟨83, by decide⟩, s5p03124)
  | 93 => (⟨83, by decide⟩, s5p30142)
  | 94 => (⟨85, by decide⟩, s5p03124)
  | 95 => (⟨85, by decide⟩, s5p30142)
  | 96 => (⟨83, by decide⟩, s5p01342)
  | 97 => (⟨84, by decide⟩, s5p01342)
  | 98 => (⟨84, by decide⟩, s5p03142)
  | 99 => (⟨84, by decide⟩, s5p03412)
  | 100 => (⟨85, by decide⟩, s5p01342)
  | 101 => (⟨83, by decide⟩, s5p03412)
  | 102 => (⟨85, by decide⟩, s5p03412)
  | 103 => (⟨83, by decide⟩, s5p03142)
  | 104 => (⟨83, by decide⟩, s5p30124)
  | 105 => (⟨85, by decide⟩, s5p03142)
  | 106 => (⟨85, by decide⟩, s5p30124)
  | 107 => (⟨110, by decide⟩, s5p40123)
  | 108 => (⟨110, by decide⟩, s5p40132)
  | 109 => (⟨110, by decide⟩, s5p40213)
  | 110 => (⟨110, by decide⟩, s5p01234)
  | 111 => (⟨110, by decide⟩, s5p01324)
  | 112 => (⟨110, by decide⟩, s5p02134)
  | 113 => (⟨110, by decide⟩, s5p04123)
  | 114 => (⟨110, by decide⟩, s5p04132)
  | 115 => (⟨110, by decide⟩, s5p04213)
  | 116 => (⟨110, by decide⟩, s5p01243)
  | 117 => (⟨110, by decide⟩, s5p01342)
  | 118 => (⟨110, by decide⟩, s5p02143)
  | 119 => (⟨110, by decide⟩, s5p01423)
  | 120 => (⟨110, by decide⟩, s5p01432)
  | 121 => (⟨110, by decide⟩, s5p02413)
  | 122 => (⟨126, by decide⟩, s5p01342)
  | 123 => (⟨126, by decide⟩, s5p01324)
  | 124 => (⟨126, by decide⟩, s5p01243)
  | 125 => (⟨126, by decide⟩, s5p01432)
  | 126 => (⟨126, by decide⟩, s5p01234)
  | 127 => (⟨126, by decide⟩, s5p01423)
  | 128 => (⟨133, by decide⟩, s5p40123)
  | 129 => (⟨130, by decide⟩, s5p34012)
  | 130 => (⟨130, by decide⟩, s5p01234)
  | 131 => (⟨130, by decide⟩, s5p30412)
  | 132 => (⟨130, by decide⟩, s5p01324)
  | 133 => (⟨133, by decide⟩, s5p01234)
  | 134 => (⟨130, by decide⟩, s5p03124)
  | 135 => (⟨130, by decide⟩, s5p30142)
  | 136 => (⟨133, by decide⟩, s5p04123)
  | 137 => (⟨130, by decide⟩, s5p01342)
  | 138 => (⟨133, by decide⟩, s5p01243)
  | 139 => (⟨130, by decide⟩, s5p03412)
  | 140 => (⟨133, by decide⟩, s5p01423)
  | 141 => (⟨130, by decide⟩, s5p03142)
  | 142 => (⟨130, by decide⟩, s5p30124)
  | 143 => (⟨147, by decide⟩, s5p01243)
  | 144 => (⟨147, by decide⟩, s5p01432)
  | 145 => (⟨147, by decide⟩, s5p01342)
  | 146 => (⟨147, by decide⟩, s5p01324)
  | 147 => (⟨147, by decide⟩, s5p01234)
  | 148 => (⟨147, by decide⟩, s5p01423)
  | 149 => (⟨150, by decide⟩, s5p40123)
  | 150 => (⟨150, by decide⟩, s5p01234)
  | 151 => (⟨150, by decide⟩, s5p04123)
  | 152 => (⟨150, by decide⟩, s5p01243)
  | 153 => (⟨150, by decide⟩, s5p01423)
  | 154 => (⟨154, by decide⟩, s5p01234)
  | 155 => (⟨155, by decide⟩, s5p01234)
  | _ => (⟨155, by decide⟩, s5p01234)

def s5WitnessBase (w : S5GroupWitness) : S5GroupWitness :=
  (s5WitnessDispatch w).1

def s5WitnessConjugator (w : S5GroupWitness) : S5Perm :=
  (s5WitnessDispatch w).2

theorem s5Witness_eq_conjugate_base (w : S5GroupWitness) :
    S5GroupWitness.toSubgroup w =
      (S5GroupWitness.toSubgroup (s5WitnessBase w)).map
        ((MulAut.conj ((s5WitnessConjugator w)⁻¹) : MulAut S5Perm) :
          S5Perm →* S5Perm) := by
  fin_cases w <;>
    (ext ρ
     rw [s5GroupWitness_mem_toSubgroup_iff_carrier, Subgroup.mem_map]
     simp only [s5GroupWitness_mem_toSubgroup_iff_carrier]
     simp [s5WitnessBase, s5WitnessConjugator, s5WitnessDispatch]
     native_decide +revert)

inductive S5DispatchBaseCovered : S5GroupWitness → Prop where
  | bot : S5DispatchBaseCovered ⟨0, by decide⟩
  | C2t : S5DispatchBaseCovered ⟨10, by decide⟩
  | C2d : S5DispatchBaseCovered ⟨12, by decide⟩
  | C3 : S5DispatchBaseCovered ⟨30, by decide⟩
  | V4p : S5DispatchBaseCovered ⟨44, by decide⟩
  | C4 : S5DispatchBaseCovered ⟨49, by decide⟩
  | V4n : S5DispatchBaseCovered ⟨53, by decide⟩
  | C5 : S5DispatchBaseCovered ⟨71, by decide⟩
  | C6 : S5DispatchBaseCovered ⟨83, by decide⟩
  | S3fix : S5DispatchBaseCovered ⟨84, by decide⟩
  | diagS3 : S5DispatchBaseCovered ⟨85, by decide⟩
  | D4 : S5DispatchBaseCovered ⟨110, by decide⟩
  | D5 : S5DispatchBaseCovered ⟨126, by decide⟩
  | S3xS2 : S5DispatchBaseCovered ⟨130, by decide⟩
  | A4 : S5DispatchBaseCovered ⟨133, by decide⟩
  | F20 : S5DispatchBaseCovered ⟨147, by decide⟩
  | S4 : S5DispatchBaseCovered ⟨150, by decide⟩
  | A5 : S5DispatchBaseCovered ⟨154, by decide⟩
  | top : S5DispatchBaseCovered ⟨155, by decide⟩

theorem s5WitnessBaseCovered (w : S5GroupWitness) :
    S5DispatchBaseCovered (s5WitnessBase w) := by
  fin_cases w <;>
    simp [s5WitnessBase, s5WitnessDispatch] <;>
    first
    | exact S5DispatchBaseCovered.bot
    | exact S5DispatchBaseCovered.C2t
    | exact S5DispatchBaseCovered.C2d
    | exact S5DispatchBaseCovered.C3
    | exact S5DispatchBaseCovered.V4p
    | exact S5DispatchBaseCovered.C4
    | exact S5DispatchBaseCovered.V4n
    | exact S5DispatchBaseCovered.C5
    | exact S5DispatchBaseCovered.C6
    | exact S5DispatchBaseCovered.S3fix
    | exact S5DispatchBaseCovered.diagS3
    | exact S5DispatchBaseCovered.D4
    | exact S5DispatchBaseCovered.D5
    | exact S5DispatchBaseCovered.S3xS2
    | exact S5DispatchBaseCovered.A4
    | exact S5DispatchBaseCovered.F20
    | exact S5DispatchBaseCovered.S4
    | exact S5DispatchBaseCovered.A5
    | exact S5DispatchBaseCovered.top

theorem q2nono_for_conjugate_s5DispatchBase
    {b : S5GroupWitness} (hb : S5DispatchBaseCovered b) (σ : S5Perm) :
    ((S5GroupWitness.toSubgroup b).map
      ((MulAut.conj (σ⁻¹) : MulAut S5Perm) : S5Perm →* S5Perm)) ≠ ⊥ →
    Representable
      ((S5GroupWitness.toSubgroup b).map
        ((MulAut.conj (σ⁻¹) : MulAut S5Perm) : S5Perm →* S5Perm)) →
    NoNoRepresentable
      ((S5GroupWitness.toSubgroup b).map
        ((MulAut.conj (σ⁻¹) : MulAut S5Perm) : S5Perm →* S5Perm)) := by
  cases hb with
  | bot =>
      intro hne _hRep
      exact False.elim (hne (by
        rw [S5_witness_000_eq_bot]
        ext ρ
        simp))
  | C2t =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨10, by decide⟩) σ NoNoRepresentable_S5_witness_010
  | C2d =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨12, by decide⟩) σ NoNoRepresentable_S5_witness_012
  | C3 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨30, by decide⟩) σ NoNoRepresentable_S5_witness_030
  | V4p =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨44, by decide⟩) σ NoNoRepresentable_S5_witness_044
  | C4 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨49, by decide⟩) σ NoNoRepresentable_S5_witness_049
  | V4n =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨53, by decide⟩) σ NoNoRepresentable_S5_witness_053
  | C5 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨71, by decide⟩) σ NoNoRepresentable_S5_witness_071
  | C6 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨83, by decide⟩) σ NoNoRepresentable_S5_witness_083
  | S3fix =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨84, by decide⟩) σ NoNoRepresentable_S5_witness_084
  | diagS3 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨85, by decide⟩) σ NoNoRepresentable_S5_witness_085
  | D4 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨110, by decide⟩) σ NoNoRepresentable_S5_witness_110
  | D5 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨126, by decide⟩) σ NoNoRepresentable_S5_witness_126
  | S3xS2 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨130, by decide⟩) σ NoNoRepresentable_S5_witness_130
  | A4 =>
      intro _hne hRep
      exact False.elim
        (notRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨133, by decide⟩) σ not_representable_S5_witness_133 hRep)
  | F20 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨147, by decide⟩) σ NoNoRepresentable_S5_witness_147
  | S4 =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨150, by decide⟩) σ NoNoRepresentable_S5_witness_150
  | A5 =>
      intro _hne hRep
      exact False.elim
        (notRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨154, by decide⟩) σ not_representable_S5_witness_154 hRep)
  | top =>
      intro _hne _hRep
      exact NoNoRepresentable_conjugate (S5GroupWitness.toSubgroup ⟨155, by decide⟩) σ NoNoRepresentable_S5_witness_155

theorem Q2NonoConjecture_at_n_eq_5_all_156_witnesses :
    ∀ w : S5GroupWitness,
      S5GroupWitness.toSubgroup w ≠ ⊥ →
      Representable (S5GroupWitness.toSubgroup w) →
      NoNoRepresentable (S5GroupWitness.toSubgroup w) := by
  intro w hne hRep
  rw [s5Witness_eq_conjugate_base w] at hne hRep ⊢
  exact q2nono_for_conjugate_s5DispatchBase
    (s5WitnessBaseCovered w) (s5WitnessConjugator w) hne hRep

theorem Q2NonoConjecture_at_n_eq_5_full_via_S5Classifier :
    ∀ w : S5GroupWitness,
      S5GroupWitness.toSubgroup w ≠ ⊥ →
      Representable (S5GroupWitness.toSubgroup w) →
      NoNoRepresentable (S5GroupWitness.toSubgroup w) :=
  Q2NonoConjecture_at_n_eq_5_all_156_witnesses

/-! ## Conditional arbitrary-subgroup wrapper -/

theorem s5_subgroup_covered_witness_unique {G : Subgroup S5Perm}
    {w₁ w₂ : S5GroupWitness}
    (h₁ : S5GroupWitness.toSubgroup w₁ = G)
    (h₂ : S5GroupWitness.toSubgroup w₂ = G) : w₁ = w₂ :=
  s5GroupWitness_toSubgroup_injective (h₁.trans h₂.symm)

theorem Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_covered
    (hcovered : ∀ G : Subgroup S5Perm,
      ∃ w : S5GroupWitness, S5GroupWitness.toSubgroup w = G) :
    ∀ G : Subgroup S5Perm,
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hne hRep
  rcases hcovered G with ⟨w, hw⟩
  rw [← hw] at hne hRep ⊢
  exact Q2NonoConjecture_at_n_eq_5_all_156_witnesses w hne hRep

end FullN5

export FullN5
  (Q2NonoConjecture_at_n_eq_5_all_156_witnesses
   Q2NonoConjecture_at_n_eq_5_full_via_S5Classifier
   Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_covered)

end PermGroupBoolean.Q2nono

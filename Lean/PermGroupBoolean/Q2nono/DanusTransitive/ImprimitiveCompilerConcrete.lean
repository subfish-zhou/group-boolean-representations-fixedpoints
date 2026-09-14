import PermGroupBoolean.Q2nono.DanusTransitive.Interfaces
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2RegularSix
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3General
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4S2D4Final
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4S2D5Final
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4EndpointAugmentedLow
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4ThreeRankMultisetEndpointLowActual
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4ThreeRankMultisetLowActual
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4FourRankEndpointAugmented
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4FiveRankEndpointAugmented
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4SixRankEndpointAugmented
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4SevenRankEndpointAugmented
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4EightRankEndpointAugmented
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4NineRankEndpointAugmented
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4Final

/-! # Concrete imprimitive dispatcher

This file contains the parameter dispatcher only.  Every leaf is one of the
actual representable-to-`NoNoRepresentable` wrappers proved in the profile
files; no profile mathematics is repeated here.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive

open BooleanQ2.DanusIntransitive

variable {n : Nat}

/-- The `d ≥ 4` dispatcher.  The split is exhaustive in both the number of
blocks and the block size, and each branch calls an actual profile wrapper. -/
theorem imprimitive_dGe4_noNo_of_representable
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : 4 ≤ (minimalBlock G himp).ncard)
    (hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G := by
  let d := (minimalBlock G himp).ncard
  let s := blockCount G himp
  have hd : (minimalBlock G himp).ncard = d := rfl
  have hs2 : 2 ≤ s := by
    have hproper := (minimalBlock_spec G himp).2.1
    have hground := ground_card_eq_mul_blockCount G himp hd
    have hspos : 0 < s := by
      change 0 < Fintype.card (MinimalBlockIndex G himp)
      apply Fintype.card_pos_iff.mpr
      exact ⟨⟨minimalBlock G himp, 1, G.one_mem, by simp⟩⟩
    have hcardle : (minimalBlock G himp).ncard ≤ n := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (minimalBlock G himp))
    by_contra h
    have hsle : s ≤ 1 := by omega
    have hsone : s = 1 := by omega
    have hBc : blockCount G himp = 1 := by exact hsone
    rw [hBc, Nat.mul_one] at hground
    have hBn : (minimalBlock G himp).ncard = n := hd.trans hground.symm
    apply hproper
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hBn])
  rcases lt_or_ge s 19 with hs19 | hs19
  · have hsCases : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨
        s = 7 ∨ s = 8 ∨ (9 ≤ s ∧ s ≤ 18) := by omega
    rcases hsCases with hs | hs | hs | hs | hs | hs | hs | hs
    · by_cases hd4eq : d = 4
      · exact imprimitive_s2_d4_noNo_HB HB G himp (hd.trans hd4eq) hs hne hrep
      by_cases hd5eq : d = 5
      · exact imprimitive_s2_d5_noNo_HB HB G himp (hd.trans hd5eq) hs hne hrep
      exact imprimitive_dGe4_twoBlocks_dge6_noNo_HB HB G himp hd hs
        (by omega) hne hrep
    · by_cases hd5 : d ≤ 5
      · have hcases : d = 4 ∨ d = 5 := by omega
        rcases hcases with h4 | h5
        · exact imprimitive_dGe4_threeBlocks_multisetLow_four_noNo_HB
            HB G himp (hd.trans h4) hs hne hrep
        · exact imprimitive_dGe4_threeBlocks_multisetLow_five_noNo_HB
            HB G himp (hd.trans h5) hs hne hrep
      · by_cases hd10 : 10 ≤ d
        · exact imprimitive_dGe4_threeBlocks_repeatedRank_noNo_HB
            HB G himp hd hs hd10 hne hrep
        · have hcases : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
          rcases hcases with h6 | h7 | h8 | h9
          · exact imprimitive_dGe4_threeBlocks_multisetLow_six_noNo_HB
              HB G himp (hd.trans h6) hs hne hrep
          · exact imprimitive_dGe4_threeBlocks_multisetLow_seven_noNo_HB
              HB G himp (hd.trans h7) hs hne hrep
          · exact imprimitive_dGe4_threeBlocks_multisetLow_eight_noNo_HB
              HB G himp (hd.trans h8) hs hne hrep
          · exact imprimitive_dGe4_threeBlocks_multisetLow_nine_noNo_HB
              HB G himp (hd.trans h9) hs hne hrep
    · by_cases hd5 : d ≤ 5
      · exact imprimitive_dGe4_fourBlocks_endpoint_noNo_HB_d45
          HB G himp hd hs (by omega) hne hrep
      · by_cases hd6 : d = 6
        · exact imprimitive_dGe4_fourBlocks_fourMultiset_noNo_HB_d6
            HB G himp (hd.trans hd6) hs hne hrep
        · exact imprimitive_dGe4_fourBlocks_fourMultiset_noNo_HB_d7
            HB G himp hd hs (by omega) hne hrep
    · by_cases hd4eq : d = 4
      · exact imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_d4
          HB G himp (hd.trans hd4eq) hs hne hrep
      · by_cases hd7 : d ≤ 7
        · exact imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_low
            HB G himp hd hs (by omega) hne hrep
        · exact imprimitive_dGe4_noNo_of_allPairsParameterRange_HB
            HB G himp hd hd4 (by exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
            hne hrep
    · by_cases hd7 : d ≤ 7
      · exact imprimitive_dGe4_sixBlocks_endpoint_noNo_HB_low
          HB G himp hd hs (by omega) hne hrep
      · exact imprimitive_dGe4_noNo_of_allPairsParameterRange_HB
          HB G himp hd hd4 (by exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
          hne hrep
    · by_cases hd7 : d ≤ 7
      · exact imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_low
          HB G himp hd hs (by omega) hne hrep
      · exact imprimitive_dGe4_noNo_of_allPairsParameterRange_HB
          HB G himp hd hd4 (by exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
          hne hrep
    · by_cases hd5 : d ≤ 5
      · exact imprimitive_dGe4_eightBlocks_endpoint_noNo_HB_low
          HB G himp hd hs (by omega) hne hrep
      · exact imprimitive_dGe4_noNo_of_allPairsParameterRange_HB HB G himp hd hd4
          (by
            by_cases hd8 : 8 ≤ d
            · exact Or.inr (Or.inr (Or.inr ⟨hd8, by omega⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) hne hrep
    · by_cases hd4eq : d = 4
      · exact imprimitive_dGe4_nineToEighteenBlocks_endpoint_noNo_HB
          HB G himp (hd.trans hd4eq) hs.1 hs.2 hne hrep
      · exact imprimitive_dGe4_noNo_of_allPairsParameterRange_HB HB G himp hd hd4
          (by
            by_cases hd5eq : d = 5
            · exact Or.inr (Or.inl ⟨hd5eq, hs.1⟩)
            by_cases hd7 : d ≤ 7
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) hne hrep
  · exact imprimitive_dGe4_noNo_of_allPairsParameterRange_HB HB G himp hd hd4
      (by
        by_cases hd4eq : d = 4
        · exact Or.inl ⟨hd4eq, hs19⟩
        by_cases hd5eq : d = 5
        · exact Or.inr (Or.inl ⟨hd5eq, by omega⟩)
        by_cases hd7 : d ≤ 7
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) hne hrep

/-- The chosen block has the lower bound built into the corrected definition
of a nontrivial block. -/
theorem two_le_minimalBlock_ncard
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    2 ≤ (minimalBlock G himp).ncard :=
  (minimalBlock_spec G himp).2.2.2

/-- Total actual dispatcher.  The three branches are the integrated d2, d3,
and d≥4 compilers. -/
theorem imprimitive_noNo_of_representable
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G := by
  have hd2 := two_le_minimalBlock_ncard G himp
  by_cases h2 : (minimalBlock G himp).ncard = 2
  · exact imprimitive_d2_noNo_all_blocks_HB HB G himp h2 hne hrep
  by_cases h3 : (minimalBlock G himp).ncard = 3
  · exact imprimitive_d3_noNo_of_representable HB G himp h3 hne hrep
  exact imprimitive_dGe4_noNo_of_representable HB G himp (by omega) hne hrep

/-- Bridge to the public compiler interface, parameterized by the same single
numerical HB theorem as the actual profile leaves. -/
def ImprimitiveCompilerConcrete
    (HB : HelfgottBabaiSymmetricChainBound) :
    ImprimitiveCompiler := by
  intro m H _hneFin himp hne hrep
  exact imprimitive_noNo_of_representable HB H himp hne hrep

end BooleanQ2.DanusTransitive

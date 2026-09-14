import PermGroupBoolean.Q2fpf.SourceComplementRankRelocation
import PermGroupBoolean.Q2fpf.TwoTailZeroHeader

open PermGroupBoolean
open BoolSeq

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Transparent combined displacement for two rank-1 assignments:
`a` on rank `1`, source-complement relocation of `b` on rank `n-1`,
and `0` on all other ranks. -/
def twoTailTwoMapDisplacement
    (a b : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := fun x =>
  if boolRank x = 1 then
    a x
  else if boolRank x = n - 1 then
    sourceComplementRelocate b x
  else
    BoolSeq.zero

theorem twoTailTwoMapDisplacement_of_rank_one
    {a b : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : boolRank x = 1) :
    twoTailTwoMapDisplacement (n := n) a b x = a x := by
  simp [twoTailTwoMapDisplacement, hx]

theorem twoTailTwoMapDisplacement_of_rank_coone_branch
    {a b : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx1 : boolRank x ≠ 1) (hxCoone : boolRank x = n - 1) :
    twoTailTwoMapDisplacement (n := n) a b x =
      sourceComplementRelocate b x := by
  unfold twoTailTwoMapDisplacement
  rw [if_neg hx1, if_pos hxCoone]

private theorem one_ne_coone (hn : 4 ≤ n) : (1 : ℕ) ≠ n - 1 := by
  omega

private theorem boolRank_ne_one_of_rank_coone
    (hn : 4 ≤ n) {x : BoolSeq n} (hx : boolRank x = n - 1) :
    boolRank x ≠ 1 := by
  intro hx1
  exact (one_ne_coone (n := n) hn) (by simpa [hx1] using hx)

theorem twoTailTwoMapDisplacement_of_rank_coone
    {a b : BoolSeq n → BoolSeq n} (hn : 4 ≤ n) {x : BoolSeq n}
    (hx : boolRank x = n - 1) :
    twoTailTwoMapDisplacement (n := n) a b x =
      sourceComplementRelocate b x := by
  exact twoTailTwoMapDisplacement_of_rank_coone_branch
    (n := n) (a := a) (b := b) (boolRank_ne_one_of_rank_coone (n := n) hn hx) hx

theorem twoTailTwoMapDisplacement_of_rank_coone_apply_complement
    {a b : BoolSeq n → BoolSeq n} (hn : 4 ≤ n) {x : BoolSeq n}
    (hx : boolRank x = n - 1) :
    twoTailTwoMapDisplacement (n := n) a b x = b x.complement := by
  simpa [sourceComplementRelocate] using
    twoTailTwoMapDisplacement_of_rank_coone
      (n := n) (a := a) (b := b) hn hx

theorem twoTailTwoMapDisplacement_of_other_rank
    {a b : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx1 : boolRank x ≠ 1) (hxCoone : boolRank x ≠ n - 1) :
    twoTailTwoMapDisplacement (n := n) a b x = BoolSeq.zero := by
  simp [twoTailTwoMapDisplacement, hx1, hxCoone]

theorem twoTailTwoMapDisplacement_isGMap
    {a b : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGa : IsGMap G a) (hGb : IsGMap G b) :
    IsGMap G (twoTailTwoMapDisplacement (n := n) a b) := by
  have hGRelocB : IsGMap G (sourceComplementRelocate b) :=
    (isGMap_sourceComplementRelocate_iff (G := G) (h := b)).2 hGb
  intro σ hσ x
  have hRank : boolRank (x.rightAct σ) = boolRank x := boolRank_rightAct x σ
  by_cases hx1 : boolRank x = 1
  · have hx1Act : boolRank (x.rightAct σ) = 1 := by simpa [hRank] using hx1
    calc
      twoTailTwoMapDisplacement a b (x.rightAct σ)
          = a (x.rightAct σ) :=
            twoTailTwoMapDisplacement_of_rank_one
              (n := n) (a := a) (b := b) hx1Act
      _ = (a x).rightAct σ := hGa σ hσ x
      _ = (twoTailTwoMapDisplacement a b x).rightAct σ := by
            rw [twoTailTwoMapDisplacement_of_rank_one
              (n := n) (a := a) (b := b) hx1]
  · by_cases hxCoone : boolRank x = n - 1
    · have hx1Act : boolRank (x.rightAct σ) ≠ 1 := by simpa [hRank] using hx1
      have hxCooneAct : boolRank (x.rightAct σ) = n - 1 := by simpa [hRank] using hxCoone
      calc
        twoTailTwoMapDisplacement a b (x.rightAct σ)
            = sourceComplementRelocate b (x.rightAct σ) :=
              twoTailTwoMapDisplacement_of_rank_coone_branch
                (n := n) (a := a) (b := b) hx1Act hxCooneAct
        _ = (sourceComplementRelocate b x).rightAct σ := hGRelocB σ hσ x
        _ = (twoTailTwoMapDisplacement a b x).rightAct σ := by
              rw [twoTailTwoMapDisplacement_of_rank_coone_branch
                (n := n) (a := a) (b := b) hx1 hxCoone]
    · have hx1Act : boolRank (x.rightAct σ) ≠ 1 := by simpa [hRank] using hx1
      have hxCooneAct : boolRank (x.rightAct σ) ≠ n - 1 := by simpa [hRank] using hxCoone
      calc
        twoTailTwoMapDisplacement a b (x.rightAct σ)
            = BoolSeq.zero :=
              twoTailTwoMapDisplacement_of_other_rank
                (n := n) (a := a) (b := b) hx1Act hxCooneAct
        _ = (BoolSeq.zero : BoolSeq n).rightAct σ := by
              symm
              simp
        _ = (twoTailTwoMapDisplacement a b x).rightAct σ := by
              rw [twoTailTwoMapDisplacement_of_other_rank
                (n := n) (a := a) (b := b) hx1 hxCoone]

/-- Rank-1 covariance of both `a` and `b` is sufficient to force membership in `G`. -/
def TwoMapRankOneIntersectionDetermines
    (a b : BoolSeq n → BoolSeq n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    RankCovariantAt a 1 σ →
    RankCovariantAt b 1 σ →
    σ ∈ G

theorem twoMapRankOneIntersectionDetermines_iff_stabilizerInter_subset
    {a b : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))} :
    TwoMapRankOneIntersectionDetermines (n := n) a b G ↔
      rankCovarianceStabilizer a 1 ∩ rankCovarianceStabilizer b 1 ⊆
        (G : Set (Equiv.Perm (Fin n))) := by
  constructor
  · intro h σ hσ
    exact h σ hσ.1 hσ.2
  · intro h σ hA hB
    exact h ⟨hA, hB⟩

theorem twoMapRankOneIntersectionDetermines_of_stabilizerInter_eq
    {a b : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hInter :
      rankCovarianceStabilizer a 1 ∩ rankCovarianceStabilizer b 1 =
        (G : Set (Equiv.Perm (Fin n)))) :
    TwoMapRankOneIntersectionDetermines (n := n) a b G := by
  intro σ hA hB
  have hMem :
      σ ∈ rankCovarianceStabilizer a 1 ∩ rankCovarianceStabilizer b 1 :=
    ⟨hA, hB⟩
  simpa [hInter] using hMem

theorem twoTailDeterminesSymmetry_of_twoMapRankOneIntersection
    {a b : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 4 ≤ n)
    (hDetermine : TwoMapRankOneIntersectionDetermines (n := n) a b G) :
    TwoTailDeterminesSymmetry (n := n) (twoTailTwoMapDisplacement (n := n) a b) G := by
  intro σ hCovRankOne hCovRankCoone
  have hA : RankCovariantAt a 1 σ := by
    intro x hx
    have hxRank : rank x = 1 := by simpa [boolRank, rank] using hx
    have hxAct : boolRank (x.rightAct σ) = 1 := by
      simpa [hx] using (boolRank_rightAct x σ)
    calc
      a (x.rightAct σ)
          = twoTailTwoMapDisplacement a b (x.rightAct σ) := by
              symm
              exact twoTailTwoMapDisplacement_of_rank_one
                (n := n) (a := a) (b := b) hxAct
      _ = (twoTailTwoMapDisplacement a b x).rightAct σ := hCovRankOne x hxRank
      _ = (a x).rightAct σ := by
            rw [twoTailTwoMapDisplacement_of_rank_one
              (n := n) (a := a) (b := b) hx]
  have hRelocB : RankCovariantAt (sourceComplementRelocate b) (n - 1) σ := by
    intro x hx
    have hxRank : rank x = n - 1 := by simpa [boolRank, rank] using hx
    have hxAct : boolRank (x.rightAct σ) = n - 1 := by
      simpa [hx] using (boolRank_rightAct x σ)
    calc
      sourceComplementRelocate b (x.rightAct σ)
          = twoTailTwoMapDisplacement a b (x.rightAct σ) := by
              symm
              exact twoTailTwoMapDisplacement_of_rank_coone
                (n := n) (a := a) (b := b) hn hxAct
      _ = (twoTailTwoMapDisplacement a b x).rightAct σ := hCovRankCoone x hxRank
      _ = (sourceComplementRelocate b x).rightAct σ := by
            rw [twoTailTwoMapDisplacement_of_rank_coone
              (n := n) (a := a) (b := b) hn hx]
  have hk : n - 1 ≤ n := Nat.sub_le n 1
  have hBStep : RankCovariantAt b (n - (n - 1)) σ :=
    (rankCovariantAt_sourceComplementRelocate_iff
      (h := b) (k := n - 1) hk σ).1 hRelocB
  have hB : RankCovariantAt b 1 σ := by
    have hSub : n - (n - 1) = 1 := by omega
    simpa [hSub] using hBStep
  exact hDetermine σ hA hB

theorem Sym_twoTailZeroHeaderMap_twoTailTwoMapDisplacement_eq
    {a b : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 4 ≤ n)
    (hGa : IsGMap G a) (hGb : IsGMap G b)
    (hDetermine : TwoMapRankOneIntersectionDetermines (n := n) a b G) :
    Sym (twoTailZeroHeaderMap
      (n := n) (twoTailTwoMapDisplacement (n := n) a b)) = G := by
  exact Sym_twoTailZeroHeaderMap_eq
    (n := n)
    (h := twoTailTwoMapDisplacement (n := n) a b)
    (G := G)
    hn
    (twoTailTwoMapDisplacement_isGMap (n := n) (a := a) (b := b) hGa hGb)
    (twoTailDeterminesSymmetry_of_twoMapRankOneIntersection
      (n := n) (a := a) (b := b) hn hDetermine)

theorem FPFRepresentable_of_twoTailTwoMapPacking
    {a b : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 4 ≤ n)
    (hGa : IsGMap G a) (hGb : IsGMap G b)
    (hDetermine : TwoMapRankOneIntersectionDetermines (n := n) a b G) :
    FPFRepresentable G := by
  exact FPFRepresentable_of_twoTailZeroHeader
    (n := n)
    (h := twoTailTwoMapDisplacement (n := n) a b)
    (G := G)
    hn
    (twoTailTwoMapDisplacement_isGMap (n := n) (a := a) (b := b) hGa hGb)
    (twoTailDeterminesSymmetry_of_twoMapRankOneIntersection
      (n := n) (a := a) (b := b) hn hDetermine)

end PermGroupBoolean.Q2fpf

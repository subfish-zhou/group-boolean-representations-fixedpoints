import PermGroupBoolean.Q2fpf.RankOneZeroHeaderPuncture

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Source-complement conjugation of a displacement map. -/
def rankCooneConjugatedDisplacement
    (h : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => h x.complement

theorem rankCooneConjugatedDisplacement_covariant_iff
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)} :
    (∀ x : BoolSeq n, h (x.rightAct σ) = (h x).rightAct σ) ↔
      (∀ x : BoolSeq n,
        rankCooneConjugatedDisplacement (n := n) h (x.rightAct σ) =
          (rankCooneConjugatedDisplacement (n := n) h x).rightAct σ) := by
  constructor
  · intro hCov x
    calc
      rankCooneConjugatedDisplacement h (x.rightAct σ)
          = h ((x.rightAct σ).complement) := rfl
      _ = h (x.complement.rightAct σ) := by rw [complement_rightAct]
      _ = (h x.complement).rightAct σ := hCov x.complement
      _ = (rankCooneConjugatedDisplacement h x).rightAct σ := rfl
  · intro hCov x
    simpa [rankCooneConjugatedDisplacement, complement_rightAct] using
      (hCov x.complement)

theorem rankCooneConjugatedDisplacement_isGMap_iff
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))} :
    IsGMap G (rankCooneConjugatedDisplacement (n := n) h) ↔ IsGMap G h := by
  constructor
  · intro hG σ hσ
    exact (rankCooneConjugatedDisplacement_covariant_iff
      (n := n) (h := h) (σ := σ)).2 (hG σ hσ)
  · intro hG σ hσ
    exact (rankCooneConjugatedDisplacement_covariant_iff
      (n := n) (h := h) (σ := σ)).1 (hG σ hσ)

/-- Rank-`n-1` canonical zero-header puncture via source/target complement
conjugation of the rank-1 compiler. -/
noncomputable def rankCooneZeroHeaderPunctureMap
    (h : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  intro x
  exact
    (rankOneZeroHeaderPunctureMap
      (n := n) (rankCooneConjugatedDisplacement (n := n) h) x.complement).complement

theorem rankCooneZeroHeaderPuncture_covariant_iff_rankOne
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)} :
    (∀ x : BoolSeq n,
      rankCooneZeroHeaderPunctureMap (n := n) h (x.rightAct σ) =
        (rankCooneZeroHeaderPunctureMap (n := n) h x).rightAct σ) ↔
      (∀ x : BoolSeq n,
        rankOneZeroHeaderPunctureMap
          (n := n) (rankCooneConjugatedDisplacement (n := n) h) (x.rightAct σ) =
            (rankOneZeroHeaderPunctureMap
              (n := n) (rankCooneConjugatedDisplacement (n := n) h) x).rightAct σ) := by
  constructor
  · intro hCov y
    have hAt := hCov y.complement
    have hComp := congrArg BoolSeq.complement hAt
    simpa [rankCooneZeroHeaderPunctureMap, complement_rightAct] using hComp
  · intro hCov x
    calc
      rankCooneZeroHeaderPunctureMap h (x.rightAct σ)
          = (rankOneZeroHeaderPunctureMap
              (rankCooneConjugatedDisplacement h) ((x.rightAct σ).complement)).complement := rfl
      _ = (rankOneZeroHeaderPunctureMap
            (rankCooneConjugatedDisplacement h) (x.complement.rightAct σ)).complement := by
            rw [complement_rightAct]
      _ = ((rankOneZeroHeaderPunctureMap
            (rankCooneConjugatedDisplacement h) x.complement).rightAct σ).complement := by
            rw [hCov x.complement]
      _ = ((rankOneZeroHeaderPunctureMap
            (rankCooneConjugatedDisplacement h) x.complement).complement).rightAct σ := by
            simpa using (complement_rightAct
              (rankOneZeroHeaderPunctureMap (rankCooneConjugatedDisplacement h) x.complement) σ)
      _ = (rankCooneZeroHeaderPunctureMap h x).rightAct σ := rfl

theorem mem_Sym_rankCooneZeroHeaderPunctureMap_iff
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ Sym (rankCooneZeroHeaderPunctureMap (n := n) h) ↔
      σ ∈ Sym (rankOneZeroHeaderPunctureMap
        (n := n) (rankCooneConjugatedDisplacement (n := n) h)) := by
  change
    (∀ x : BoolSeq n,
      rankCooneZeroHeaderPunctureMap (n := n) h (x.rightAct σ) =
        (rankCooneZeroHeaderPunctureMap (n := n) h x).rightAct σ) ↔
      (∀ x : BoolSeq n,
        rankOneZeroHeaderPunctureMap
          (n := n) (rankCooneConjugatedDisplacement (n := n) h) (x.rightAct σ) =
            (rankOneZeroHeaderPunctureMap
              (n := n) (rankCooneConjugatedDisplacement (n := n) h) x).rightAct σ)
  exact rankCooneZeroHeaderPuncture_covariant_iff_rankOne (n := n) (h := h) (σ := σ)

theorem rankCooneZeroHeaderPunctureMap_fixedPointFree
    {h : BoolSeq n → BoolSeq n}
    (hn : 2 ≤ n) :
    FixedPointFree (rankCooneZeroHeaderPunctureMap (n := n) h) := by
  have hRankOneFpf :
      FixedPointFree (rankOneZeroHeaderPunctureMap
        (n := n) (rankCooneConjugatedDisplacement (n := n) h)) :=
    rankOneZeroHeaderPunctureMap_fixedPointFree
      (n := n) (h := rankCooneConjugatedDisplacement (n := n) h) hn
  intro x hFix
  have hFix' :
      rankOneZeroHeaderPunctureMap
          (n := n) (rankCooneConjugatedDisplacement (n := n) h) x.complement
        = x.complement := by
    have hComp := congrArg BoolSeq.complement hFix
    simpa [rankCooneZeroHeaderPunctureMap] using hComp
  exact hRankOneFpf x.complement hFix'

theorem rankCooneZeroHeaderPunctureMap_isGMap
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hGh : IsGMap G h) :
    IsGMap G (rankCooneZeroHeaderPunctureMap (n := n) h) := by
  have hConjG : IsGMap G (rankCooneConjugatedDisplacement (n := n) h) :=
    (rankCooneConjugatedDisplacement_isGMap_iff
      (n := n) (h := h) (G := G)).2 hGh
  have hRankOneG :
      IsGMap G (rankOneZeroHeaderPunctureMap
        (n := n) (rankCooneConjugatedDisplacement (n := n) h)) :=
    rankOneZeroHeaderPunctureMap_isGMap
      (n := n) (h := rankCooneConjugatedDisplacement (n := n) h) hConjG
  intro σ hσ
  exact (rankCooneZeroHeaderPuncture_covariant_iff_rankOne
    (n := n) (h := h) (σ := σ)).2 (hRankOneG σ hσ)

theorem rank_complement (x : BoolSeq n) :
    rank x.complement = n - rank x := by
  unfold rank
  simpa [BoolSeq.lambda_complement] using Finset.card_compl (x.lambda)

theorem rankCoone_raw_covariant_of_mem_Sym
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hn : 2 ≤ n)
    (hσ : σ ∈ Sym (rankCooneZeroHeaderPunctureMap (n := n) h)) :
    ∀ x : BoolSeq n, rank x = n - 1 →
      h (x.rightAct σ) = (h x).rightAct σ := by
  intro x hx
  have hσRankOne :
      σ ∈ Sym (rankOneZeroHeaderPunctureMap
        (n := n) (rankCooneConjugatedDisplacement (n := n) h)) :=
    (mem_Sym_rankCooneZeroHeaderPunctureMap_iff
      (n := n) (h := h) (σ := σ)).1 hσ
  have hRawRankOne :=
    rankOne_raw_covariant_of_mem_Sym
      (n := n) (h := rankCooneConjugatedDisplacement (n := n) h) hσRankOne
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have hxComp : rank x.complement = 1 := by
    calc
      rank x.complement = n - rank x := rank_complement (n := n) x
      _ = n - (n - 1) := by rw [hx]
      _ = 1 := by omega
  simpa [rankCooneConjugatedDisplacement, complement_rightAct] using
    (hRawRankOne x.complement hxComp)

/-- Exactness premise: rank-`n-1` raw covariance determines membership in `G`. -/
def RankCooneDeterminesSymmetry
    (h : BoolSeq n → BoolSeq n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    (∀ x : BoolSeq n, rank x = n - 1 →
      h (x.rightAct σ) = (h x).rightAct σ) →
    σ ∈ G

theorem Sym_rankCooneZeroHeaderPunctureMap_eq
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 2 ≤ n)
    (hGh : IsGMap G h)
    (hDetermine : RankCooneDeterminesSymmetry (n := n) h G) :
    Sym (rankCooneZeroHeaderPunctureMap (n := n) h) = G := by
  apply le_antisymm
  · intro σ hσ
    exact hDetermine σ <|
      rankCoone_raw_covariant_of_mem_Sym
        (n := n) (h := h) (σ := σ) hn hσ
  · exact IsGMap.le_Sym <|
      rankCooneZeroHeaderPunctureMap_isGMap (n := n) (h := h) hGh

theorem FPFRepresentable_of_rankCooneZeroHeaderPuncture
    {h : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 2 ≤ n)
    (hGh : IsGMap G h)
    (hDetermine : RankCooneDeterminesSymmetry (n := n) h G) :
    FPFRepresentable G := by
  refine ⟨rankCooneZeroHeaderPunctureMap h, ?_, ?_⟩
  · exact Sym_rankCooneZeroHeaderPunctureMap_eq
      (n := n) (h := h) (G := G) hn hGh hDetermine
  · exact rankCooneZeroHeaderPunctureMap_fixedPointFree
      (n := n) (h := h) hn

end PermGroupBoolean.Q2fpf

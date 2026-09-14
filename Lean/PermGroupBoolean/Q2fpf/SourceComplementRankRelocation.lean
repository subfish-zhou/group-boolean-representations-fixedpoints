import PermGroupBoolean.Q2fpf.RankwiseComplementSwitch

open PermGroupBoolean
open BoolSeq

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

/-- Precompose a Boolean map with source complementation. -/
def sourceComplementRelocate (h : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => h x.complement

/-- Covariance of a map at one Boolean rank for one permutation. -/
def RankCovariantAt
    (h : BoolSeq n → BoolSeq n) (k : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x : BoolSeq n, boolRank x = k →
    h (x.rightAct σ) = (h x).rightAct σ

/-- The permutations for which a map is covariant on one Boolean rank. -/
def rankCovarianceStabilizer
    (h : BoolSeq n → BoolSeq n) (k : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {σ | RankCovariantAt h k σ}

/-- Rank-`k` covariance by `h` is sufficient to establish membership in `G`. -/
def RankCovarianceDetermines
    (G : Subgroup (Equiv.Perm (Fin n))) (h : BoolSeq n → BoolSeq n) (k : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), RankCovariantAt h k σ → σ ∈ G

theorem isGMap_sourceComplementRelocate_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {h : BoolSeq n → BoolSeq n} :
    IsGMap G (sourceComplementRelocate h) ↔ IsGMap G h := by
  constructor
  · intro hRel σ hσ x
    simpa [sourceComplementRelocate, complement_rightAct] using hRel σ hσ x.complement
  · intro hG σ hσ x
    simpa [sourceComplementRelocate, complement_rightAct] using hG σ hσ x.complement

theorem rankCovariantAt_sourceComplementRelocate_iff
    {h : BoolSeq n → BoolSeq n} {k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    RankCovariantAt (sourceComplementRelocate h) k σ ↔
      RankCovariantAt h (n - k) σ := by
  constructor
  · intro hRel x hx
    have hxComplement : boolRank x.complement = k := by
      rw [boolRank_complement, hx]
      omega
    simpa [sourceComplementRelocate, complement_rightAct] using hRel x.complement hxComplement
  · intro hCov x hx
    have hxComplement : boolRank x.complement = n - k := by
      rw [boolRank_complement, hx]
    simpa [sourceComplementRelocate, complement_rightAct] using hCov x.complement hxComplement

theorem rankCovarianceStabilizer_sourceComplementRelocate
    {h : BoolSeq n → BoolSeq n} {k : ℕ} (hk : k ≤ n) :
    rankCovarianceStabilizer (sourceComplementRelocate h) k =
      rankCovarianceStabilizer h (n - k) := by
  ext σ
  exact rankCovariantAt_sourceComplementRelocate_iff hk σ

theorem rankCovarianceDetermines_sourceComplementRelocate_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {h : BoolSeq n → BoolSeq n} {k : ℕ} (hk : k ≤ n) :
    RankCovarianceDetermines G (sourceComplementRelocate h) k ↔
      RankCovarianceDetermines G h (n - k) := by
  simp only [RankCovarianceDetermines]
  constructor <;> intro h σ hσ
  · exact h σ ((rankCovariantAt_sourceComplementRelocate_iff hk σ).2 hσ)
  · exact h σ ((rankCovariantAt_sourceComplementRelocate_iff hk σ).1 hσ)

theorem rankCovarianceStabilizer_eq_subgroup_sourceComplementRelocate_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {h : BoolSeq n → BoolSeq n} {k : ℕ} (hk : k ≤ n) :
    rankCovarianceStabilizer (sourceComplementRelocate h) k = (G : Set (Equiv.Perm (Fin n))) ↔
      rankCovarianceStabilizer h (n - k) = (G : Set (Equiv.Perm (Fin n))) := by
  rw [rankCovarianceStabilizer_sourceComplementRelocate hk]

theorem Sym_sourceComplementRelocate
    (h : BoolSeq n → BoolSeq n) :
    Sym (sourceComplementRelocate h) = Sym h := by
  ext σ
  constructor
  · intro hRel x
    simpa [sourceComplementRelocate, complement_rightAct] using hRel x.complement
  · intro hSym x
    simpa [sourceComplementRelocate, complement_rightAct] using hSym x.complement

theorem sourceComplementRelocate_involutive :
    Function.Involutive (sourceComplementRelocate (n := n)) := by
  intro h
  funext x
  simp [sourceComplementRelocate]

theorem sourceComplementRelocate_sourceComplementRelocate
    (h : BoolSeq n → BoolSeq n) :
    sourceComplementRelocate (sourceComplementRelocate h) = h :=
  sourceComplementRelocate_involutive h

end PermGroupBoolean.Q2fpf

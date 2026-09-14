import PermGroupBoolean.Q2fpf.EndClRepresentability
import PermGroupBoolean.Q2fpf.LowerShadowStorage

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Rank-transitivity on Boolean sequences: any two sources of the same rank
lie in the same `G`-orbit under the paper right action. -/
def RankTransport (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ A C : BoolSeq n, rank A = rank C →
    ∃ g : Equiv.Perm (Fin n), g ∈ G ∧ A.rightAct g = C

/-- Four-value fixed-locus classification for targets fixed by the source
stabilizer. The source dependence remains explicit through `BoolSeq.le G A B`. -/
def FourTargetFixedLocus (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ A B : BoolSeq n, BoolSeq.le G A B →
    B = BoolSeq.zero ∨ B = BoolSeq.one ∨ B = A ∨ B = A.complement

/-- Under the fixed-locus hypothesis, every `G`-equivariant target is one of
the four natural values attached to its source. -/
theorem apply_eq_zero_or_one_or_self_or_complement
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hFour : FourTargetFixedLocus G)
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f) (A : BoolSeq n) :
    f A = BoolSeq.zero ∨ f A = BoolSeq.one ∨ f A = A ∨ f A = A.complement := by
  exact hFour A (f A) (hf.le_apply A)

/-- Rank transport plus the four-value fixed-locus classification force every
`G`-map to commute with every permutation, hence with any prescribed `σ`. -/
theorem isGMap_rightAct_allPerm
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRank : RankTransport G)
    (hFour : FourTargetFixedLocus G)
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f)
    (A : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    f (A.rightAct σ) = (f A).rightAct σ := by
  have hRankEq : rank (A.rightAct σ) = rank A := rank_rightAct A σ
  obtain ⟨g, hgG, htransport⟩ := hRank (A.rightAct σ) A hRankEq
  have htransport_mul : A.rightAct (σ * g) = A := by
    simpa [BoolSeq.rightAct_mul] using htransport
  have hFg :
      f A = (f (A.rightAct σ)).rightAct g := by
    simpa [htransport] using hf g hgG (A.rightAct σ)
  have hFourAtσ :
      f (A.rightAct σ) = BoolSeq.zero ∨
        f (A.rightAct σ) = BoolSeq.one ∨
        f (A.rightAct σ) = A.rightAct σ ∨
        f (A.rightAct σ) = (A.rightAct σ).complement :=
    apply_eq_zero_or_one_or_self_or_complement hFour hf (A.rightAct σ)
  rcases hFourAtσ with hZero | hOne | hSelf | hComp
  · have hFA : f A = BoolSeq.zero := by
      calc
        f A = (f (A.rightAct σ)).rightAct g := hFg
        _ = (BoolSeq.zero : BoolSeq n).rightAct g := by rw [hZero]
        _ = BoolSeq.zero := by simp
    calc
      f (A.rightAct σ) = BoolSeq.zero := hZero
      _ = (BoolSeq.zero : BoolSeq n).rightAct σ := by simp
      _ = (f A).rightAct σ := by rw [hFA]
  · have hFA : f A = BoolSeq.one := by
      calc
        f A = (f (A.rightAct σ)).rightAct g := hFg
        _ = (BoolSeq.one : BoolSeq n).rightAct g := by rw [hOne]
        _ = BoolSeq.one := by simp
    calc
      f (A.rightAct σ) = BoolSeq.one := hOne
      _ = (BoolSeq.one : BoolSeq n).rightAct σ := by simp
      _ = (f A).rightAct σ := by rw [hFA]
  · have hFA : f A = A := by
      calc
        f A = (f (A.rightAct σ)).rightAct g := hFg
        _ = ((A.rightAct σ).rightAct g) := by rw [hSelf]
        _ = A := htransport
    calc
      f (A.rightAct σ) = A.rightAct σ := hSelf
      _ = (f A).rightAct σ := by rw [hFA]
  · have hCompTransport :
      ((A.rightAct σ).complement).rightAct g = A.complement := by
      calc
        ((A.rightAct σ).complement).rightAct g
            = (A.complement.rightAct σ).rightAct g := by
                rw [complement_rightAct]
        _ = A.complement.rightAct (σ * g) := by
              rw [← BoolSeq.rightAct_mul]
        _ = A.complement := by
              have hcomp := complement_rightAct A (σ * g)
              rw [htransport_mul] at hcomp
              exact hcomp.symm
    have hFA : f A = A.complement := by
      calc
        f A = (f (A.rightAct σ)).rightAct g := hFg
        _ = ((A.rightAct σ).complement).rightAct g := by rw [hComp]
        _ = A.complement := hCompTransport
    calc
      f (A.rightAct σ) = (A.rightAct σ).complement := hComp
      _ = A.complement.rightAct σ := complement_rightAct A σ
      _ = (f A).rightAct σ := by rw [hFA]

/-- Every permutation belongs to `EndCl G` once same-rank sources transport by
`G` and every stabilizer-fixed target is one of the four natural values. -/
theorem mem_EndCl_of_rankTransport_fourTargetFixedLocus
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRank : RankTransport G)
    (hFour : FourTargetFixedLocus G)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ EndCl G := by
  intro f hf A
  exact isGMap_rightAct_allPerm hRank hFour hf A σ

/-- The two transparent structural hypotheses force the endomorphism closure
to be the full symmetric group. -/
theorem EndCl_eq_top_of_rankTransport_fourTargetFixedLocus
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRank : RankTransport G)
    (hFour : FourTargetFixedLocus G) :
    EndCl G = ⊤ := by
  apply le_antisymm le_top
  intro σ _
  exact mem_EndCl_of_rankTransport_fourTargetFixedLocus hRank hFour σ

/-- If `G` is proper in the full symmetric group, the preceding closure result
excludes representability. -/
theorem not_representable_of_lt_top_of_rankTransport_fourTargetFixedLocus
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRank : RankTransport G)
    (hFour : FourTargetFixedLocus G)
    (hGt : G < ⊤) :
    ¬ Representable G := by
  apply lt_EndCl_implies_not_representable
  simpa [EndCl_eq_top_of_rankTransport_fourTargetFixedLocus hRank hFour] using hGt

end PermGroupBoolean.Q2fpf

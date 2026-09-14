import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2IncidenceArithmetic

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

/-- Two coordinates lie in a common actual minimal block exactly when their
chosen blocks in the minimal-block partition agree. -/
theorem sameMinimalBlock_iff_minimalBlockOf_eq
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (p q : Fin n) :
    sameMinimalBlock G himp p q ↔
      minimalBlockOf G himp p = minimalBlockOf G himp q := by
  constructor
  · rintro ⟨C, hC, hpC, hqC⟩
    exact (minimalBlockOf_eq_of_mem G himp p ⟨C, hC⟩ hpC).trans
      (minimalBlockOf_eq_of_mem G himp q ⟨C, hC⟩ hqC).symm
  · intro heq
    refine ⟨(minimalBlockOf G himp p).1, (minimalBlockOf G himp p).2,
      mem_minimalBlockOf G himp p, ?_⟩
    rw [heq]
    exact mem_minimalBlockOf G himp q

/-- On every positive nondegenerate profile, the actual pair-incidence count
recognizes whether two distinct coordinates belong to the same minimal block. -/
theorem pairIncidenceCount_Profile_eq_samePairChooseCount_iff_sameMinimalBlock_of_nondegenerate
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (ha : 0 < a) (hc : 0 < c)
    (hnd : 4 * a * c ≠ b * (b - 1))
    (p q : Fin n) (hpq : p ≠ q) :
    pairIncidenceCount (Profile G himp a b c) p q =
        samePairChooseCount (blockCount G himp) a b ↔
      sameMinimalBlock G himp p q := by
  constructor
  · intro hcount
    by_contra hnot
    have hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q := by
      intro heq
      exact hnot ((sameMinimalBlock_iff_minimalBlockOf_eq G himp p q).2 heq)
    have hdifferent := pairIncidenceCount_Profile_differentMinimalBlock_guarded
      G himp h2 a b c hsplit p q hdiff
    exact hnd (samePairChooseCount_eq_different_imp_degenerate
      hsplit ha hc (hcount.symm.trans hdifferent))
  · intro hsame
    exact pairIncidenceCount_Profile_sameMinimalBlock
      G himp h2 a b c hsplit p q hpq hsame

/-- The six-singleton recognition theorem is the direct specialization of the
positive nondegenerate criterion. -/
theorem pairIncidenceCount_Profile_eq_samePairChooseCount_iff_sameMinimalBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (ha : 0 < a) (hc : 0 < c)
    (hb : b ∈ recognizableSingletonCounts)
    (p q : Fin n) (hpq : p ≠ q) :
    pairIncidenceCount (Profile G himp a b c) p q =
        samePairChooseCount (blockCount G himp) a b ↔
      sameMinimalBlock G himp p q := by
  exact pairIncidenceCount_Profile_eq_samePairChooseCount_iff_sameMinimalBlock_of_nondegenerate
    G himp h2 a b c hsplit ha hc
      (recognizableSingletonCounts_nondegenerate ha hc hb) p q hpq

/-- Every positive nondegenerate profile stabilizer is contained in the full
stabilizer of the actual minimal-block system. -/
theorem relationStabilizer_Profile_le_blockSystemStabilizer_of_nondegenerate
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (ha : 0 < a) (hc : 0 < c)
    (hnd : 4 * a * c ≠ b * (b - 1)) :
    relationStabilizer (Profile G himp a b c) ≤
      blockSystemStabilizer G himp := by
  apply relationStabilizer_le_blockSystemStabilizer_of_pairIncidence
    G himp h2 (Profile G himp a b c)
      (samePairChooseCount (blockCount G himp) a b)
  intro p q hpq
  exact pairIncidenceCount_Profile_eq_samePairChooseCount_iff_sameMinimalBlock_of_nondegenerate
    G himp h2 a b c hsplit ha hc hnd p q hpq

/-- The original six-singleton stabilizer theorem. -/
theorem relationStabilizer_Profile_le_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (ha : 0 < a) (hc : 0 < c)
    (hb : b ∈ recognizableSingletonCounts) :
    relationStabilizer (Profile G himp a b c) ≤
      blockSystemStabilizer G himp := by
  apply relationStabilizer_Profile_le_blockSystemStabilizer_of_nondegenerate
    G himp h2 a b c hsplit ha hc
  exact recognizableSingletonCounts_nondegenerate ha hc hb

end BooleanQ2.DanusTransitive

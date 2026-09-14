import PermGroupBoolean.Q2fpf.TwoLanePointedRelationCompiler

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open TwoLanePointedRelationCompiler

def exactRankHeader (m r : ℕ) : StrictPointedRelation (2 * m + 1) :=
  {e | e.row.lambda.card = r}

def offRankHeader (m r : ℕ) : StrictPointedRelation (2 * m + 1) :=
  {e | e.row.lambda.card ≠ r}

theorem exactRankHeader_invariant
    (m r : ℕ) (G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))) :
    IsInvariantStrictPointedRelation G (exactRankHeader m r) := by
  intro σ _ e
  simp [exactRankHeader, BoolSeq.lambda_rightAct, Finset.card_map]

theorem offRankHeader_invariant
    (m r : ℕ) (G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))) :
    IsInvariantStrictPointedRelation G (offRankHeader m r) := by
  intro σ _ e
  simp [offRankHeader, BoolSeq.lambda_rightAct, Finset.card_map]

theorem strictPointedEdgeOrbit_invariant
    {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (e₀ : StrictPointedEdge n) :
    IsInvariantStrictPointedRelation G (strictPointedEdgeOrbit G e₀) := by
  intro σ hσ e
  constructor
  · intro he
    rcases (mem_strictPointedEdgeOrbit_iff G e₀ e).1 he with ⟨τ, rfl⟩
    apply (mem_strictPointedEdgeOrbit_iff G e₀ (σ • (τ • e₀))).2
    exact ⟨⟨σ, hσ⟩ * τ, by
      change σ • (τ • e₀) = σ • (τ • e₀)
      rfl⟩
  · intro he
    rcases (mem_strictPointedEdgeOrbit_iff G e₀ (σ • e)).1 he with ⟨τ, hτ⟩
    apply (mem_strictPointedEdgeOrbit_iff G e₀ e).2
    refine ⟨⟨σ, hσ⟩⁻¹ * τ, ?_⟩
    rw [mul_smul, hτ]
    exact inv_smul_smul (⟨σ, hσ⟩ : G) e

structure M3TwoLaneEndpointData (m : ℕ)
    (G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))) where
  O1 : StrictPointedRelation (2 * m + 1)
  O2 : StrictPointedRelation (2 * m + 1)
  O3 : StrictPointedRelation (2 * m + 1)
  e1 : StrictPointedEdge (2 * m + 1)
  e2 : StrictPointedEdge (2 * m + 1)
  e3 : StrictPointedEdge (2 * m + 1)
  O1_eq_orbit : O1 = strictPointedEdgeOrbit G e1
  O2_eq_orbit : O2 = strictPointedEdgeOrbit G e2
  O3_eq_orbit : O3 = strictPointedEdgeOrbit G e3
  stabilizerMeet_eq :
    strictPointedRelationStabilizer (O3 ∪ offRankHeader m m) ⊓
      strictPointedRelationStabilizer (O2 ∪ exactRankHeader m (m + 1)) = G

def R_out {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))}
    (d : M3TwoLaneEndpointData m G) : StrictPointedRelation (2 * m + 1) :=
  d.O3 ∪ offRankHeader m m

def R_in {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))}
    (d : M3TwoLaneEndpointData m G) : StrictPointedRelation (2 * m + 1) :=
  d.O2 ∪ exactRankHeader m (m + 1)

theorem R_out_invariant {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))}
    (d : M3TwoLaneEndpointData m G) :
    IsInvariantStrictPointedRelation G (R_out d) := by
  rw [R_out, d.O3_eq_orbit]
  intro σ hσ e
  simp only [Set.mem_union]
  constructor
  · rintro (h | h)
    · exact Or.inl ((strictPointedEdgeOrbit_invariant d.e3 σ hσ e).1 h)
    · exact Or.inr ((offRankHeader_invariant m m G σ hσ e).1 h)
  · rintro (h | h)
    · exact Or.inl ((strictPointedEdgeOrbit_invariant d.e3 σ hσ e).2 h)
    · exact Or.inr ((offRankHeader_invariant m m G σ hσ e).2 h)

theorem R_in_invariant {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))}
    (d : M3TwoLaneEndpointData m G) :
    IsInvariantStrictPointedRelation G (R_in d) := by
  rw [R_in, d.O2_eq_orbit]
  intro σ hσ e
  simp only [Set.mem_union]
  constructor
  · rintro (h | h)
    · exact Or.inl ((strictPointedEdgeOrbit_invariant d.e2 σ hσ e).1 h)
    · exact Or.inr ((exactRankHeader_invariant m (m + 1) G σ hσ e).1 h)
  · rintro (h | h)
    · exact Or.inl ((strictPointedEdgeOrbit_invariant d.e2 σ hσ e).2 h)
    · exact Or.inr ((exactRankHeader_invariant m (m + 1) G σ hσ e).2 h)

private theorem exists_false_coordinate
    {n : ℕ} {A : BoolSeq n} (hA1 : A ≠ BoolSeq.one) :
    ∃ i : Fin n, A i = false := by
  by_contra h
  apply hA1
  funext i
  cases hbit : A i
  · exact False.elim (h ⟨i, hbit⟩)
  · simp [BoolSeq.one]

private theorem exists_true_coordinate
    {n : ℕ} {A : BoolSeq n} (hA0 : A ≠ BoolSeq.zero) :
    ∃ i : Fin n, A i = true := by
  by_contra h
  apply hA0
  funext i
  cases hbit : A i
  · simp [BoolSeq.zero]
  · exact False.elim (h ⟨i, hbit⟩)

private theorem complement_rank_two_m
    (m : ℕ) (A : BoolSeq (2 * m + 1))
    (hA : A.lambda.card = m) :
    A.complement.lambda.card = m + 1 := by
  rw [BoolSeq.lambda_complement, Finset.card_compl, Fintype.card_fin, hA]
  omega

theorem row_has_two_lane_discrepancy
    {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))}
    (d : M3TwoLaneEndpointData m G)
    (A : BoolSeq (2 * m + 1))
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) :
    HasTwoLaneDiscrepancy (R_out d) (R_in d) A hA0 hA1 := by
  by_cases hRank : A.lambda.card ≠ m
  · rcases exists_false_coordinate hA1 with ⟨i, hAi⟩
    exact Or.inl ⟨i, hAi, Or.inr hRank⟩
  · have hRank' : A.lambda.card = m := by exact not_ne_iff.mp hRank
    rcases exists_true_coordinate hA0 with ⟨i, hAi⟩
    have hComp : A.complement.lambda.card = m + 1 :=
      complement_rank_two_m m A hRank'
    exact Or.inr ⟨i, hAi, Or.inr hComp⟩

theorem m3TwoLaneEndpoint_compiledMap
    {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))}
    (d : M3TwoLaneEndpointData m G) :
    TwoLanePointedRelationCompiler.compiledMap (R_out d) (R_in d) =
      TwoLanePointedRelationCompiler.compiledMap
        (d.O3 ∪ offRankHeader m m) (d.O2 ∪ exactRankHeader m (m + 1)) := rfl

theorem fpfRepresentable_of_m3TwoLaneEndpoint
    {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (2 * m + 1)))}
    (d : M3TwoLaneEndpointData m G) :
    FPFRepresentable G := by
  apply fpfRepresentable_of_stabilizerMeet_eq
    (R_out := R_out d) (R_in := R_in d) d.stabilizerMeet_eq
  intro A hA0 hA1
  exact row_has_two_lane_discrepancy d A hA0 hA1

end PermGroupBoolean.Q2fpf

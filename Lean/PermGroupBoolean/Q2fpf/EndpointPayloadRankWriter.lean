import PermGroupBoolean.Q2fpf.EndpointPayloadTwoLaneCompiler
import PermGroupBoolean.Q2fpf.LowerShadowStorage
import PermGroupBoolean.Q2fpf.XorOffsetLabelRelocation

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage
open EndpointPayloadTwoLaneCompiler

variable {n : ℕ}

/-- The strict-pointed rank writer for payload `r` at source rank `k`.

It writes exactly on legal strict-pointed coordinates `(A, i)` whose row has
rank `k`, and the written bit is the endpoint payload bit encoded as
`(BoolSeq.xor A r) i`. -/
def endpointPayloadRankRelation (r : BoolSeq n) (k : ℕ) : StrictPointedRelation n :=
  fun e => rank e.row = k ∧ BoolSeq.xor e.row r e.point = true

@[simp] theorem mem_endpointPayloadRankRelation_iff
    {r : BoolSeq n} {k : ℕ} {e : StrictPointedEdge n} :
    e ∈ endpointPayloadRankRelation r k ↔
      rank e.row = k ∧ BoolSeq.xor e.row r e.point = true :=
  Iff.rfl

/-- Indicator row of a finite support set. -/
noncomputable def finsetRow (s : Finset (Fin n)) : BoolSeq n := by
  classical
  intro i
  exact decide (i ∈ s)

@[simp] theorem finsetRow_apply
    (s : Finset (Fin n)) (i : Fin n) :
    finsetRow s i = decide (i ∈ s) := by
  classical
  rfl

@[simp] theorem finsetRow_lambda
    (s : Finset (Fin n)) :
    (finsetRow s).lambda = s := by
  classical
  ext i
  simp [finsetRow, BoolSeq.lambda]

@[simp] theorem finsetRow_rank
    (s : Finset (Fin n)) :
    rank (finsetRow s) = s.card := by
  simp [rank]

theorem endpointPayloadRankRelation_row_eq_payload_of_rank
    {r : BoolSeq n} {k : ℕ} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) (hRank : rank A = k) :
    rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A i =
      r i := by
  let e : StrictPointedEdge n := ⟨A, i, hA0, hA1, hAi⟩
  have hRank' : A.lambda.card = k := by
    simpa [rank] using hRank
  have hiff :
      rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A i = true ↔
        r i = true := by
    rw [rowOfStrictPointedRelation_apply_eq_true_iff
      (R := endpointPayloadRankRelation r k) hA0 hA1 hAi]
    simpa [e, endpointPayloadRankRelation, hRank', BoolSeq.xor_apply, hAi]
  cases hRow : rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A i <;>
    cases hr : r i <;> simp [hRow, hr] at hiff ⊢

theorem endpointPayloadRankRelation_row_eq_xor_of_rank
    {r : BoolSeq n} {k : ℕ} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) (hRank : rank A = k) :
    rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A i =
      BoolSeq.xor A r i := by
  rw [endpointPayloadRankRelation_row_eq_payload_of_rank hA0 hA1 hAi hRank]
  simp [BoolSeq.xor_apply, hAi]

theorem endpointPayloadRankRelation_row_eq_false_of_rank_ne
    {r : BoolSeq n} {k : ℕ} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) (hRank : rank A ≠ k) :
    rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A i = false := by
  have hNotMem :
      ¬ ((⟨A, i, hA0, hA1, hAi⟩ : StrictPointedEdge n) ∈ endpointPayloadRankRelation r k) := by
    intro hMem
    exact hRank hMem.1
  have hNotTrue :
      rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A i ≠ true := by
    intro hTrue
    exact hNotMem ((rowOfStrictPointedRelation_apply_eq_true_iff
      (R := endpointPayloadRankRelation r k) hA0 hA1 hAi).1 hTrue)
  cases hBit : rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A i <;> simp [hBit] at hNotTrue ⊢

theorem ne_zero_of_rank_pos
    {A : BoolSeq n} (hA : 0 < rank A) :
    A ≠ BoolSeq.zero := by
  intro h0
  simpa [h0, rank] using hA

theorem ne_one_of_rank_lt
    {A : BoolSeq n} (hA : rank A < n) :
    A ≠ BoolSeq.one := by
  intro h1
  simpa [h1, rank] using hA

/-- For every coordinate, a nondegenerate rank layer `0 < k < n` admits a
legal strict probe row of rank `k` avoiding that coordinate. -/
theorem exists_rankProbeRow_avoiding
    {k : ℕ} (i : Fin n) (hk0 : 0 < k) (hkn : k < n) :
    ∃ A : BoolSeq n,
      A ≠ BoolSeq.zero ∧
      A ≠ BoolSeq.one ∧
      A i = false ∧
      rank A = k := by
  classical
  let t : Finset (Fin n) := Finset.univ.erase i
  have htk : k ≤ t.card := by
    have : k ≤ n - 1 := by omega
    simpa [t] using this
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq htk
  refine ⟨finsetRow s, ?_, ?_, ?_, ?_⟩
  · exact ne_zero_of_rank_pos (by simpa [hscard] using hk0)
  · exact ne_one_of_rank_lt (by simpa [hscard] using hkn)
  · have hi_not_mem_t : i ∉ t := by
      simp [t]
    have hi_not_mem_s : i ∉ s := fun hi => hi_not_mem_t (hs hi)
    simp [finsetRow, hi_not_mem_s]
  · simpa [hscard]

theorem exists_rankProbeEdge_avoiding
    {k : ℕ} (i : Fin n) (hk0 : 0 < k) (hkn : k < n) :
    ∃ e : StrictPointedEdge n, e.point = i ∧ rank e.row = k := by
  obtain ⟨A, hA0, hA1, hAi, hRank⟩ := exists_rankProbeRow_avoiding (i := i) hk0 hkn
  refine ⟨⟨A, i, hA0, hA1, hAi⟩, rfl, hRank⟩

theorem endpointPayloadRankRelation_invariant_of_le_endpointValueStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))}
    {r : BoolSeq n} {k : ℕ}
    (hG : G ≤ endpointValueStabilizer r) :
    IsInvariantStrictPointedRelation G (endpointPayloadRankRelation r k) := by
  let R := endpointPayloadRankRelation r k
  have hforward :
      ∀ {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ G) {e : StrictPointedEdge n},
        e ∈ R → τ • e ∈ R := by
    intro τ hτ e he
    rcases he with ⟨hRank, hXor⟩
    have hr :
        r.rightAct τ⁻¹ = r :=
      (mem_endpointValueStabilizer_iff r τ⁻¹).1 (hG (G.inv_mem hτ))
    refine ⟨?_, ?_⟩
    · calc
        rank ((τ • e).row)
            = rank (e.row.rightAct τ⁻¹) := rfl
        _ = rank e.row := rank_rightAct e.row τ⁻¹
        _ = k := hRank
    · calc
        BoolSeq.xor (τ • e).row r (τ • e).point
            = r (τ e.point) := by
                simpa [BoolSeq.xor_apply, StrictPointedEdge.point_smul, e.point_not_mem]
        _ = r e.point := by
              have hrpoint : r e.point = r (τ e.point) := by
                simpa [BoolSeq.rightAct] using congrFun hr (τ e.point)
              exact hrpoint.symm
        _ = BoolSeq.xor e.row r e.point := by
              simp [BoolSeq.xor_apply, e.point_not_mem]
        _ = true := hXor
  intro σ hσ e
  constructor
  · exact hforward hσ
  · intro hσe
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    have hback : σ⁻¹ • (σ • e) ∈ R := hforward hσinv hσe
    simpa [R, smul_smul] using hback

theorem endpointPayloadRankRelation_payload_fixed_of_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {r : BoolSeq n} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n)
    (hInv : IsInvariantStrictPointedRelation G (endpointPayloadRankRelation r k)) :
    G ≤ endpointValueStabilizer r := by
  intro σ hσ
  refine (mem_endpointValueStabilizer_iff r σ).2 ?_
  funext i
  obtain ⟨A, hA0, hA1, hAσi, hRank⟩ := exists_rankProbeRow_avoiding (i := σ i) hk0 hkn
  have hMap :
      IsGMap G (rowOfStrictPointedRelation (endpointPayloadRankRelation r k)) :=
    rowOfStrictPointedRelation_isGMap hInv
  have hEq :
      rowOfStrictPointedRelation (endpointPayloadRankRelation r k) (A.rightAct σ) i =
        (rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A).rightAct σ i :=
    congrFun (hMap σ hσ A) i
  have hAi : (A.rightAct σ) i = false := by
    simpa [BoolSeq.rightAct] using hAσi
  have hAσ0 : A.rightAct σ ≠ BoolSeq.zero := by
    intro h0
    exact hA0 ((rightAct_eq_zero_iff A σ).1 h0)
  have hAσ1 : A.rightAct σ ≠ BoolSeq.one := by
    intro h1
    exact hA1 ((rightAct_eq_one_iff A σ).1 h1)
  have hRankσ : rank (A.rightAct σ) = k := by
    calc
      rank (A.rightAct σ) = rank A := rank_rightAct A σ
      _ = k := hRank
  have hPayloadEq : r i = r (σ i) := by
    calc
      r i = rowOfStrictPointedRelation (endpointPayloadRankRelation r k) (A.rightAct σ) i := by
        symm
        exact endpointPayloadRankRelation_row_eq_payload_of_rank hAσ0 hAσ1 hAi hRankσ
      _ = (rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A).rightAct σ i := hEq
      _ = rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A (σ i) := by
            rfl
      _ = r (σ i) :=
        endpointPayloadRankRelation_row_eq_payload_of_rank hA0 hA1 hAσi hRank
  simpa [BoolSeq.rightAct] using hPayloadEq.symm

theorem endpointPayloadRankRelation_invariant_iff_le_endpointValueStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))}
    {r : BoolSeq n} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) :
    IsInvariantStrictPointedRelation G (endpointPayloadRankRelation r k) ↔
      G ≤ endpointValueStabilizer r := by
  constructor
  · exact endpointPayloadRankRelation_payload_fixed_of_invariant hk0 hkn
  · exact endpointPayloadRankRelation_invariant_of_le_endpointValueStabilizer

theorem strictPointedRelationStabilizer_le_endpointValueStabilizer_endpointPayloadRankRelation
    {r : BoolSeq n} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) :
    strictPointedRelationStabilizer (endpointPayloadRankRelation r k) ≤
      endpointValueStabilizer r := by
  exact endpointPayloadRankRelation_payload_fixed_of_invariant hk0 hkn
    (invariant_of_le_strictPointedRelationStabilizer
      (R := endpointPayloadRankRelation r k) le_rfl)

theorem endpointValueStabilizer_le_strictPointedRelationStabilizer_endpointPayloadRankRelation
    {r : BoolSeq n} {k : ℕ} :
    endpointValueStabilizer r ≤
      strictPointedRelationStabilizer (endpointPayloadRankRelation r k) := by
  have hInv :
      IsInvariantStrictPointedRelation (endpointValueStabilizer r)
        (endpointPayloadRankRelation r k) :=
    endpointPayloadRankRelation_invariant_of_le_endpointValueStabilizer
      (G := endpointValueStabilizer r) (r := r) (k := k) le_rfl
  intro σ hσ
  exact (mem_strictPointedRelationStabilizer_iff
    (endpointPayloadRankRelation r k) σ).2 (hInv σ hσ)

theorem strictPointedRelationStabilizer_eq_endpointValueStabilizer_endpointPayloadRankRelation
    {r : BoolSeq n} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) :
    strictPointedRelationStabilizer (endpointPayloadRankRelation r k) =
      endpointValueStabilizer r := by
  apply le_antisymm
  · exact strictPointedRelationStabilizer_le_endpointValueStabilizer_endpointPayloadRankRelation
      hk0 hkn
  · exact endpointValueStabilizer_le_strictPointedRelationStabilizer_endpointPayloadRankRelation

theorem endpointPayloadRankRelation_disjoint_of_ne
    {r s : BoolSeq n} {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (endpointPayloadRankRelation r k) (endpointPayloadRankRelation s l) := by
  refine Set.disjoint_left.2 ?_
  intro e heR heS
  exact hkl (by rw [← heR.1, heS.1])

theorem endpointPayloadRankRelation_payload_recover_at_probe
    {r : BoolSeq n} {k : ℕ} {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hAi : A i = false) (hRank : rank A = k) :
    r i = rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A i := by
  symm
  exact endpointPayloadRankRelation_row_eq_payload_of_rank hA0 hA1 hAi hRank

theorem endpointPayloadRankRelation_eq_iff_payload_eq
    {r s : BoolSeq n} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) :
    endpointPayloadRankRelation r k = endpointPayloadRankRelation s k ↔ r = s := by
  constructor
  · intro hRel
    funext i
    obtain ⟨A, hA0, hA1, hAi, hRank⟩ := exists_rankProbeRow_avoiding (i := i) hk0 hkn
    calc
      r i = rowOfStrictPointedRelation (endpointPayloadRankRelation r k) A i :=
        endpointPayloadRankRelation_payload_recover_at_probe hA0 hA1 hAi hRank
      _ = rowOfStrictPointedRelation (endpointPayloadRankRelation s k) A i := by
            rw [hRel]
      _ = s i := by
            symm
            exact endpointPayloadRankRelation_payload_recover_at_probe hA0 hA1 hAi hRank
  · intro hrs
    subst hrs
    rfl

end PermGroupBoolean.Q2fpf

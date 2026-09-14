import PermGroupBoolean.Q2fpf.SourceStabilizerTargetSupply
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-!
# Minimal separating source-rank layer for exact Boolean maps

This file isolates the basic source-rank filtration attached to the exact graph
of a Boolean map `f : BoolSeq n → BoolSeq n`.

The results here are deliberately limited to the filtration and the resulting
entropy split for source stabilizers. They do not claim motion, seal, or any
automatic compiler output.
-/

/-- The exact graph of `f` restricted to sources of Hamming weight exactly `k`. -/
def sourceRankGraph (f : BoolSeq n → BoolSeq n) (k : ℕ) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1.lambda.card = k ∧ p.2 = f p.1}

/-- The exact graph of `f` restricted to sources of Hamming weight at most `k`. -/
def cumulativeSourceRankGraph (f : BoolSeq n → BoolSeq n) (k : ℕ) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1.lambda.card ≤ k ∧ p.2 = f p.1}

/-- The exact graph of `f` restricted to sources of Hamming weight strictly
below `k`. This handles `k = 0` uniformly. -/
def strictLowerSourceRankGraph (f : BoolSeq n → BoolSeq n) (k : ℕ) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1.lambda.card < k ∧ p.2 = f p.1}

/-- The full exact graph of `f`. -/
def fullSourceGraph (f : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.2 = f p.1}

/-- The ambient full-permutation stabilizer of the cumulative source-rank graph
through rank `k`. -/
def cumulativeSourceRankStabilizer (f : BoolSeq n → BoolSeq n) (k : ℕ) :
    Subgroup (Equiv.Perm (Fin n)) :=
  graphStabIn ⊤ (cumulativeSourceRankGraph f k)

/-- The ambient full-permutation stabilizer of the strict-lower source-rank
graph. -/
def strictLowerSourceRankStabilizer (f : BoolSeq n → BoolSeq n) (k : ℕ) :
    Subgroup (Equiv.Perm (Fin n)) :=
  graphStabIn ⊤ (strictLowerSourceRankGraph f k)

@[simp] theorem mem_sourceRankGraph_iff
    {f : BoolSeq n → BoolSeq n} {k : ℕ} {p : BoolSeq n × BoolSeq n} :
    p ∈ sourceRankGraph f k ↔ p.1.lambda.card = k ∧ p.2 = f p.1 :=
  Iff.rfl

@[simp] theorem mem_cumulativeSourceRankGraph_iff
    {f : BoolSeq n → BoolSeq n} {k : ℕ} {p : BoolSeq n × BoolSeq n} :
    p ∈ cumulativeSourceRankGraph f k ↔ p.1.lambda.card ≤ k ∧ p.2 = f p.1 :=
  Iff.rfl

@[simp] theorem mem_strictLowerSourceRankGraph_iff
    {f : BoolSeq n → BoolSeq n} {k : ℕ} {p : BoolSeq n × BoolSeq n} :
    p ∈ strictLowerSourceRankGraph f k ↔ p.1.lambda.card < k ∧ p.2 = f p.1 :=
  Iff.rfl

@[simp] theorem mem_fullSourceGraph_iff
    {f : BoolSeq n → BoolSeq n} {p : BoolSeq n × BoolSeq n} :
    p ∈ fullSourceGraph f ↔ p.2 = f p.1 :=
  Iff.rfl

/-- Source Hamming rank is preserved by the paper right action. -/
theorem sourceRank_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).lambda.card = x.lambda.card := by
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

theorem sourceRank_le_dimension (x : BoolSeq n) : x.lambda.card ≤ n := by
  have hsubset : x.lambda ⊆ (Finset.univ : Finset (Fin n)) := by
    intro i hi
    simp
  simpa using Finset.card_le_card hsubset

theorem preservesPairwise_fullSourceGraph_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) :
    preservesPairwise (fullSourceGraph f) σ := by
  intro p hp
  change p.2.rightAct σ = f (p.1.rightAct σ)
  rw [hp]
  exact (hσ p.1).symm

theorem Sym_le_cumulativeSourceRankStabilizer
    (f : BoolSeq n → BoolSeq n) (k : ℕ) :
    Sym f ≤ cumulativeSourceRankStabilizer f k := by
  intro σ hσ
  refine (graphStabIn_mem_iff ⊤ (cumulativeSourceRankGraph f k) σ).2 ?_
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · simpa [sourceRank_rightAct] using hp.1
    · change p.2.rightAct σ = f (p.1.rightAct σ)
      simpa [hp.2] using (hσ p.1).symm
  · intro p hp
    refine ⟨?_, ?_⟩
    · simpa [sourceRank_rightAct] using hp.1
    · change p.2.rightAct σ⁻¹ = f (p.1.rightAct σ⁻¹)
      simpa [hp.2] using (((Sym f).inv_mem hσ) p.1).symm

theorem Sym_le_strictLowerSourceRankStabilizer
    (f : BoolSeq n → BoolSeq n) (k : ℕ) :
    Sym f ≤ strictLowerSourceRankStabilizer f k := by
  intro σ hσ
  refine (graphStabIn_mem_iff ⊤ (strictLowerSourceRankGraph f k) σ).2 ?_
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · simpa [sourceRank_rightAct] using hp.1
    · change p.2.rightAct σ = f (p.1.rightAct σ)
      simpa [hp.2] using (hσ p.1).symm
  · intro p hp
    refine ⟨?_, ?_⟩
    · simpa [sourceRank_rightAct] using hp.1
    · change p.2.rightAct σ⁻¹ = f (p.1.rightAct σ⁻¹)
      simpa [hp.2] using (((Sym f).inv_mem hσ) p.1).symm

theorem preservesPairwise_cumulativeSourceRankGraph_of_le
    {f : BoolSeq n → BoolSeq n} {k l : ℕ} (hkl : k ≤ l)
    {σ : Equiv.Perm (Fin n)}
    (hσ : preservesPairwise (cumulativeSourceRankGraph f l) σ) :
    preservesPairwise (cumulativeSourceRankGraph f k) σ := by
  intro p hp
  have hp' : p ∈ cumulativeSourceRankGraph f l := ⟨Nat.le_trans hp.1 hkl, hp.2⟩
  have hImage := hσ p hp'
  exact ⟨by simpa [sourceRank_rightAct] using hp.1, hImage.2⟩

/-- The cumulative source-rank stabilizers form a decreasing filtration. -/
theorem cumulativeSourceRankStabilizer_antiMono
    (f : BoolSeq n → BoolSeq n) {k l : ℕ} (hkl : k ≤ l) :
    cumulativeSourceRankStabilizer f l ≤ cumulativeSourceRankStabilizer f k := by
  intro σ hσ
  rcases (graphStabIn_mem_iff ⊤ (cumulativeSourceRankGraph f l) σ).1 hσ with
    ⟨_, hForward, hBackward⟩
  refine (graphStabIn_mem_iff ⊤ (cumulativeSourceRankGraph f k) σ).2 ?_
  refine ⟨by simp, ?_, ?_⟩
  · exact preservesPairwise_cumulativeSourceRankGraph_of_le hkl hForward
  · exact preservesPairwise_cumulativeSourceRankGraph_of_le hkl hBackward

theorem cumulativeSourceRankGraph_top_eq_fullSourceGraph
    (f : BoolSeq n → BoolSeq n) :
    cumulativeSourceRankGraph f n = fullSourceGraph f := by
  ext p
  constructor
  · intro hp
    exact hp.2
  · intro hp
    exact ⟨sourceRank_le_dimension p.1, hp⟩

/-- At the terminal layer `n`, the cumulative graph is the full exact graph. -/
theorem cumulativeSourceRankStabilizer_top_eq_Sym
    (f : BoolSeq n → BoolSeq n) :
    cumulativeSourceRankStabilizer f n = Sym f := by
  ext σ
  constructor
  · intro hσ
    have hForward :=
      (graphStabIn_mem_iff ⊤ (cumulativeSourceRankGraph f n) σ).1 hσ |>.2.1
    intro x
    have hx : (x, f x) ∈ cumulativeSourceRankGraph f n := by
      rw [cumulativeSourceRankGraph_top_eq_fullSourceGraph]
      exact rfl
    have hImage := hForward (x, f x) hx
    exact hImage.2.symm
  · intro hσ
    have hMem :
        σ ∈ graphStabIn ⊤ (fullSourceGraph f) := by
      refine (graphStabIn_mem_iff ⊤ (fullSourceGraph f) σ).2 ?_
      refine ⟨by simp, ?_, ?_⟩
      · exact preservesPairwise_fullSourceGraph_of_mem_Sym hσ
      · exact preservesPairwise_fullSourceGraph_of_mem_Sym ((Sym f).inv_mem hσ)
    simpa [cumulativeSourceRankStabilizer, cumulativeSourceRankGraph_top_eq_fullSourceGraph]
      using hMem

@[simp] theorem strictLowerSourceRankGraph_zero_eq
    (f : BoolSeq n → BoolSeq n) :
    strictLowerSourceRankGraph f 0 = ∅ := by
  ext p
  simp [strictLowerSourceRankGraph]

@[simp] theorem strictLowerSourceRankStabilizer_zero_eq_top
    (f : BoolSeq n → BoolSeq n) :
    strictLowerSourceRankStabilizer f 0 = ⊤ := by
  ext σ
  simp [strictLowerSourceRankStabilizer, strictLowerSourceRankGraph_zero_eq,
    graphStabIn_mem_iff, preservesPairwise]

@[simp] theorem strictLowerSourceRankGraph_succ_eq_cumulative
    (f : BoolSeq n → BoolSeq n) (k : ℕ) :
    strictLowerSourceRankGraph f (k + 1) = cumulativeSourceRankGraph f k := by
  ext p
  simp [strictLowerSourceRankGraph, cumulativeSourceRankGraph]

@[simp] theorem strictLowerSourceRankStabilizer_succ_eq_cumulative
    (f : BoolSeq n → BoolSeq n) (k : ℕ) :
    strictLowerSourceRankStabilizer f (k + 1) =
      cumulativeSourceRankStabilizer f k := by
  ext σ
  simp [strictLowerSourceRankStabilizer, cumulativeSourceRankStabilizer,
    strictLowerSourceRankGraph_succ_eq_cumulative, graphStabIn_mem_iff]

/-- The finite set of source ranks whose cumulative layer already recovers the
full symmetry group. -/
noncomputable def separatingSourceRanks (f : BoolSeq n → BoolSeq n) : Finset ℕ :=
  by
    classical
    exact
      (Finset.range (n + 1)).filter
        (fun k => cumulativeSourceRankStabilizer f k = Sym f)

theorem separatingSourceRanks_nonempty (f : BoolSeq n → BoolSeq n) :
    (separatingSourceRanks f).Nonempty := by
  classical
  refine ⟨n, ?_⟩
  simp [separatingSourceRanks, cumulativeSourceRankStabilizer_top_eq_Sym]

/-- The least source-rank layer whose cumulative graph already recovers
`Sym f`. -/
noncomputable def minimalSeparatingSourceRank (f : BoolSeq n → BoolSeq n) : ℕ :=
  (separatingSourceRanks f).min' (separatingSourceRanks_nonempty f)

theorem minimalSeparatingSourceRank_mem
    (f : BoolSeq n → BoolSeq n) :
    minimalSeparatingSourceRank f ∈ separatingSourceRanks f := by
  classical
  simpa [minimalSeparatingSourceRank] using
    (Finset.min'_mem (separatingSourceRanks f) (separatingSourceRanks_nonempty f))

theorem minimalSeparatingSourceRank_le
    (f : BoolSeq n → BoolSeq n) :
    minimalSeparatingSourceRank f ≤ n := by
  classical
  have hmem := (Finset.mem_filter.1 (minimalSeparatingSourceRank_mem f)).1
  exact Nat.le_of_lt_succ (Finset.mem_range.1 hmem)

theorem cumulativeSourceRankStabilizer_minimal_eq_Sym
    (f : BoolSeq n → BoolSeq n) :
    cumulativeSourceRankStabilizer f (minimalSeparatingSourceRank f) = Sym f := by
  classical
  exact (Finset.mem_filter.1 (minimalSeparatingSourceRank_mem f)).2

theorem cumulativeSourceRankStabilizer_ne_Sym_of_lt_minimal
    (f : BoolSeq n → BoolSeq n) {j : ℕ}
    (hj : j < minimalSeparatingSourceRank f) :
    cumulativeSourceRankStabilizer f j ≠ Sym f := by
  classical
  intro hEq
  have hjRange : j < n + 1 := by
    exact Nat.lt_succ_of_lt (lt_of_lt_of_le hj (minimalSeparatingSourceRank_le f))
  have hjMem : j ∈ separatingSourceRanks f := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjRange, hEq⟩
  have hmin : minimalSeparatingSourceRank f ≤ j :=
    Finset.min'_le _ _ hjMem
  exact (Nat.not_le_of_gt hj) hmin

/-- Minimal-layer packaging against an exact subgroup `G`. -/
theorem minimalSeparatingSourceRank_spec
    {f : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hSym : Sym f = G) (_hProper : G < ⊤) :
    let k := minimalSeparatingSourceRank f
    k ≤ n ∧
      cumulativeSourceRankStabilizer f k = G ∧
      ∀ ⦃j : ℕ⦄, j < k → cumulativeSourceRankStabilizer f j ≠ G := by
  let k := minimalSeparatingSourceRank f
  refine ⟨minimalSeparatingSourceRank_le f, ?_, ?_⟩
  · rw [cumulativeSourceRankStabilizer_minimal_eq_Sym, hSym]
  · intro j hj
    simpa [hSym] using cumulativeSourceRankStabilizer_ne_Sym_of_lt_minimal f hj

theorem preservesPairwise_cumulativeSourceRankGraph_of_preserves_strictLower_and_rank
    {f : BoolSeq n → BoolSeq n} {k : ℕ} {σ : Equiv.Perm (Fin n)}
    (hLower : preservesPairwise (strictLowerSourceRankGraph f k) σ)
    (hRank :
      ∀ x : BoolSeq n, x.lambda.card = k →
        f (x.rightAct σ) = (f x).rightAct σ) :
    preservesPairwise (cumulativeSourceRankGraph f k) σ := by
  intro p hp
  by_cases hlt : p.1.lambda.card < k
  · have hImage := hLower p ⟨hlt, hp.2⟩
    exact ⟨Nat.le_of_lt hImage.1, hImage.2⟩
  · have hEqRank : p.1.lambda.card = k := by
      exact Nat.le_antisymm hp.1 (Nat.ge_of_not_lt hlt)
    refine ⟨by simp [sourceRank_rightAct, hEqRank], ?_⟩
    change p.2.rightAct σ = f (p.1.rightAct σ)
    rw [hp.2]
    exact (hRank p.1 hEqRank).symm

theorem exists_rankWitness_of_preserves_strictLower_not_preserves_cumulative
    {f : BoolSeq n → BoolSeq n} {k : ℕ} {σ : Equiv.Perm (Fin n)}
    (hLower : preservesPairwise (strictLowerSourceRankGraph f k) σ)
    (hNot :
      ¬ preservesPairwise (cumulativeSourceRankGraph f k) σ) :
    ∃ x : BoolSeq n, x.lambda.card = k ∧
      f (x.rightAct σ) ≠ (f x).rightAct σ := by
  classical
  by_contra hNo
  apply hNot
  refine preservesPairwise_cumulativeSourceRankGraph_of_preserves_strictLower_and_rank
    hLower ?_
  intro x hx
  by_contra hBreak
  exact hNo ⟨x, hx, hBreak⟩

theorem strictLowerSourceRankStabilizer_ne_Sym_at_minimal
    (f : BoolSeq n → BoolSeq n) (hProper : Sym f < ⊤) :
    strictLowerSourceRankStabilizer f (minimalSeparatingSourceRank f) ≠ Sym f := by
  by_cases hk : minimalSeparatingSourceRank f = 0
  · rw [hk, strictLowerSourceRankStabilizer_zero_eq_top]
    simpa [eq_comm] using hProper.ne
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hj, strictLowerSourceRankStabilizer_succ_eq_cumulative]
    exact cumulativeSourceRankStabilizer_ne_Sym_of_lt_minimal f
      (by simp [hj])

/-- At the minimal separating layer, there is an outsider permutation that
already preserves all lower source-rank layers but genuinely breaks equivariance
on some source of the minimal rank itself. -/
theorem exists_criticalOutsider_at_minimalSeparatingSourceRank
    (f : BoolSeq n → BoolSeq n) (hProper : Sym f < ⊤) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ∈ strictLowerSourceRankStabilizer f (minimalSeparatingSourceRank f) ∧
      σ ∉ Sym f ∧
      ∃ x : BoolSeq n, x.lambda.card = minimalSeparatingSourceRank f ∧
        f (x.rightAct σ) ≠ (f x).rightAct σ := by
  have hStrictNe :
      strictLowerSourceRankStabilizer f (minimalSeparatingSourceRank f) ≠ Sym f :=
    strictLowerSourceRankStabilizer_ne_Sym_at_minimal f hProper
  have hLt :
      Sym f < strictLowerSourceRankStabilizer f (minimalSeparatingSourceRank f) :=
    lt_of_le_of_ne
      (Sym_le_strictLowerSourceRankStabilizer f (minimalSeparatingSourceRank f))
      hStrictNe.symm
  obtain ⟨τ, hτLower, hτNotSym⟩ := SetLike.exists_of_lt hLt
  have hτNotCum :
      τ ∉ cumulativeSourceRankStabilizer f (minimalSeparatingSourceRank f) := by
    simpa [cumulativeSourceRankStabilizer_minimal_eq_Sym f] using hτNotSym
  let Γ := cumulativeSourceRankGraph f (minimalSeparatingSourceRank f)
  have hSplit :
      ¬ preservesPairwise Γ τ ∨ ¬ preservesPairwise Γ τ⁻¹ := by
    have hNotBoth : ¬ (preservesPairwise Γ τ ∧ preservesPairwise Γ τ⁻¹) := by
      intro hBoth
      apply hτNotCum
      exact (graphStabIn_mem_iff ⊤ Γ τ).2 ⟨by simp, hBoth.1, hBoth.2⟩
    exact not_and_or.mp hNotBoth
  cases hSplit with
  | inl hForward =>
      have hLowerForward :=
        (graphStabIn_mem_iff ⊤
          (strictLowerSourceRankGraph f (minimalSeparatingSourceRank f)) τ).1 hτLower |>.2.1
      obtain ⟨x, hxRank, hxBreak⟩ :=
        exists_rankWitness_of_preserves_strictLower_not_preserves_cumulative
          hLowerForward (by simpa [Γ] using hForward)
      exact ⟨τ, hτLower, hτNotSym, x, hxRank, hxBreak⟩
  | inr hBackward =>
      have hτInvLower :
          τ⁻¹ ∈ strictLowerSourceRankStabilizer f (minimalSeparatingSourceRank f) :=
        (strictLowerSourceRankStabilizer f (minimalSeparatingSourceRank f)).inv_mem hτLower
      have hτInvNotSym : τ⁻¹ ∉ Sym f := by
        intro hInv
        exact hτNotSym ((Sym f).inv_mem hInv)
      have hLowerBackward :=
        (graphStabIn_mem_iff ⊤
          (strictLowerSourceRankGraph f (minimalSeparatingSourceRank f)) τ⁻¹).1 hτInvLower |>.2.1
      obtain ⟨x, hxRank, hxBreak⟩ :=
        exists_rankWitness_of_preserves_strictLower_not_preserves_cumulative
          hLowerBackward (by simpa [Γ] using hBackward)
      exact ⟨τ⁻¹, hτInvLower, hτInvNotSym, x, hxRank, hxBreak⟩

/-- Exact-subgroup form of the minimal-rank outsider corollary. -/
theorem exists_criticalOutsider_of_symm_eq
    {f : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hSym : Sym f = G) (hProper : G < ⊤) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ∈ strictLowerSourceRankStabilizer f (minimalSeparatingSourceRank f) ∧
      σ ∉ G ∧
      ∃ x : BoolSeq n, x.lambda.card = minimalSeparatingSourceRank f ∧
        f (x.rightAct σ) ≠ (f x).rightAct σ := by
  have hProperSym : Sym f < ⊤ := by
    simpa [hSym] using hProper
  obtain ⟨σ, hσLower, hσNotSym, x, hxRank, hxBreak⟩ :=
    exists_criticalOutsider_at_minimalSeparatingSourceRank f hProperSym
  exact ⟨σ, hσLower, by simpa [hSym] using hσNotSym, x, hxRank, hxBreak⟩

/-- The source-stabilizer entropy split recorded at the orbit-quotient rank. -/
def SourceStabilizerEntropySplit
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) : Prop :=
  let r := Fintype.card (SourceStabilizerGroundOrbitQuotient G x)
  r = 2 ∨ 3 ≤ r

/-- The corresponding fixed-target cardinality split. -/
def SourceStabilizerFixedTargetsSplit
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) : Prop :=
  let c := Fintype.card (FixedTargets G x)
  c = 4 ∨ 8 ≤ c

theorem twoPow_entropySplit_iff_fixedTargetsSplit (r : ℕ) :
    (r = 2 ∨ 3 ≤ r) ↔ (2 ^ r = 4 ∨ 8 ≤ 2 ^ r) := by
  constructor
  · intro h
    rcases h with rfl | hr
    · left
      norm_num
    · right
      have hpow : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      simpa using hpow
  · intro h
    rcases h with hEq | hGe
    · left
      have hEq' : 2 ^ r = 2 ^ 2 := by simpa using hEq
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hEq'
    · right
      by_contra hr
      have hr' : r ≤ 2 := by omega
      interval_cases r <;> simp at hGe

theorem sourceStabilizerEntropySplit_iff_fixedTargetsSplit
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    SourceStabilizerEntropySplit G x ↔
      SourceStabilizerFixedTargetsSplit G x := by
  unfold SourceStabilizerEntropySplit SourceStabilizerFixedTargetsSplit
  simpa [card_fixedTargets] using
    (twoPow_entropySplit_iff_fixedTargetsSplit
      (Fintype.card (SourceStabilizerGroundOrbitQuotient G x)))

theorem sourceStabilizerEntropySplit_implies_fixedTargetsSplit
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    SourceStabilizerEntropySplit G x →
      SourceStabilizerFixedTargetsSplit G x :=
  (sourceStabilizerEntropySplit_iff_fixedTargetsSplit G x).1

end PermGroupBoolean.Q2fpf

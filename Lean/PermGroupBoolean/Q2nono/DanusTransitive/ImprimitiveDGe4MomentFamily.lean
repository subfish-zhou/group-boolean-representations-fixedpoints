import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4PairRecognition

/-!
# Actual ordered-pair double counts for rank-distribution profiles
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n d : Nat}

/-- Ordered distinct points in one actual minimal block. -/
abbrev DGe4SamePair
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :=
  {pq : Fin n × Fin n // pq.1 ≠ pq.2 ∧
    minimalBlockOf G himp pq.1 = minimalBlockOf G himp pq.2}

/-- Ordered points in two different actual minimal blocks. -/
abbrev DGe4DifferentPair
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :=
  {pq : Fin n × Fin n //
    minimalBlockOf G himp pq.1 ≠ minimalBlockOf G himp pq.2}

private theorem card_orderedDistinct {α : Type} [Fintype α] [DecidableEq α] :
    Fintype.card {uv : α × α // uv.1 ≠ uv.2} =
      Fintype.card α * (Fintype.card α - 1) := by
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_prod]
  have heq : Fintype.card {uv : α × α // uv.1 = uv.2} = Fintype.card α := by
    let e : α ≃ {uv : α × α // uv.1 = uv.2} := {
      toFun := fun u => ⟨(u, u), rfl⟩
      invFun := fun uv => uv.1.1
      left_inv := fun _ => rfl
      right_inv := by intro uv; apply Subtype.ext; exact Prod.ext rfl uv.2 }
    exact Fintype.card_congr e.symm
  rw [heq, Nat.mul_sub_one]

private theorem sum_orderedDistinctIndicator {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) :
    (∑ uv : {uv : α × α // uv.1 ≠ uv.2},
      if uv.1.1 ∈ S ∧ uv.1.2 ∈ S then 1 else 0) = S.card * (S.card - 1) := by
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Nat.smul_one_eq_cast]
  let A := Finset.univ.filter (fun uv : {uv : α × α // uv.1 ≠ uv.2} =>
    uv.1.1 ∈ S ∧ uv.1.2 ∈ S)
  let e : ↥A ≃ {uv : (↥S) × (↥S) // uv.1 ≠ uv.2} := {
    toFun := fun uv => ⟨
      (⟨uv.1.1.1, (Finset.mem_filter.mp uv.2).2.1⟩,
       ⟨uv.1.1.2, (Finset.mem_filter.mp uv.2).2.2⟩),
      fun h => uv.1.2 (congrArg Subtype.val h)⟩
    invFun := fun uv => ⟨⟨(uv.1.1.1, uv.1.2.1),
      fun h => uv.2 (Subtype.ext h)⟩, by simp [A]⟩
    left_inv := by intro uv; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro uv; apply Subtype.ext; rfl }
  change A.card = _
  rw [← Fintype.card_coe, Fintype.card_congr e, card_orderedDistinct]
  simp

private theorem sum_prodIndicator {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β) :
    (∑ uv : α × β, if uv.1 ∈ S ∧ uv.2 ∈ T then 1 else 0) = S.card * T.card := by
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Nat.smul_one_eq_cast]
  let A := Finset.univ.filter (fun uv : α × β => uv.1 ∈ S ∧ uv.2 ∈ T)
  let e : ↥A ≃ (↥S) × (↥T) := {
    toFun := fun uv =>
      (⟨uv.1.1, (Finset.mem_filter.mp uv.2).2.1⟩,
       ⟨uv.1.2, (Finset.mem_filter.mp uv.2).2.2⟩)
    invFun := fun uv => ⟨(uv.1.1, uv.2.1), by simp [A]⟩
    left_inv := by intro uv; apply Subtype.ext; rfl
    right_inv := by intro uv; ext <;> rfl }
  change A.card = _
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod]
  simp

/-- Actual same-block pairs, split into their actual block and two numbered endpoints. -/
noncomputable def dGe4SamePairEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) :
    DGe4SamePair G himp ≃
      Σ C : MinimalBlockIndex G himp, {uv : Fin d × Fin d // uv.1 ≠ uv.2} where
  toFun pq := by
    let E := dGe4FinSigmaEquiv G himp hd
    let ep := E pq.1.1
    let eq := E pq.1.2
    have hC : ep.1 = eq.1 := by simpa [E, ep, eq] using pq.2.2
    refine ⟨ep.1, ⟨(ep.2, eq.2), ?_⟩⟩
    intro huv
    apply pq.2.1
    apply E.injective
    apply Sigma.ext hC
    exact heq_of_eq huv
  invFun z := by
    let E := dGe4FinSigmaEquiv G himp hd
    refine ⟨(E.symm ⟨z.1, z.2.1.1⟩, E.symm ⟨z.1, z.2.1.2⟩), ?_⟩
    constructor
    · intro h
      have hh := E.symm.injective h
      exact z.2.2 (by simpa using congrArg Sigma.snd hh)
    · have hp := dGe4FinSigmaEquiv_fst G himp hd (E.symm ⟨z.1, z.2.1.1⟩)
      have hq := dGe4FinSigmaEquiv_fst G himp hd (E.symm ⟨z.1, z.2.1.2⟩)
      simp only [E, Equiv.apply_symm_apply] at hp hq
      exact hp.symm.trans hq
  left_inv pq := by
    apply Subtype.ext
    apply Prod.ext
    · apply (dGe4FinSigmaEquiv G himp hd).injective
      rw [Equiv.apply_symm_apply]
    · apply (dGe4FinSigmaEquiv G himp hd).injective
      rw [Equiv.apply_symm_apply]
      apply Sigma.ext pq.2.2
      rfl
  right_inv z := by
    let E := dGe4FinSigmaEquiv G himp hd
    rcases z with ⟨C, ⟨⟨u, v⟩, huv⟩⟩
    have hu : E (E.symm ⟨C, u⟩) = ⟨C, u⟩ := E.apply_symm_apply _
    have hv : E (E.symm ⟨C, v⟩) = ⟨C, v⟩ := E.apply_symm_apply _
    dsimp
    have hpu := dGe4FinSigmaEquiv_fst G himp hd (E.symm ⟨C, u⟩)
    have heu := dGe4FinSigmaEquiv_snd G himp hd (E.symm ⟨C, u⟩)
    have hev := dGe4FinSigmaEquiv_snd G himp hd (E.symm ⟨C, v⟩)
    apply Sigma.ext (hpu.symm.trans (congrArg Sigma.fst hu))
    apply heq_of_eq
    apply Subtype.ext
    exact Prod.ext (heu.symm.trans (congrArg Sigma.snd hu))
      (hev.symm.trans (congrArg Sigma.snd hv))

/-- Actual different-block pairs, split into an ordered distinct block pair and endpoints. -/
noncomputable def dGe4DifferentPairEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) :
    DGe4DifferentPair G himp ≃
      Σ CD : {CD : MinimalBlockIndex G himp × MinimalBlockIndex G himp //
        CD.1 ≠ CD.2}, Fin d × Fin d where
  toFun pq := by
    let E := dGe4FinSigmaEquiv G himp hd
    let ep := E pq.1.1
    let eq := E pq.1.2
    refine ⟨⟨(ep.1, eq.1), ?_⟩, (ep.2, eq.2)⟩
    simpa [E, ep, eq] using pq.2
  invFun z := by
    let E := dGe4FinSigmaEquiv G himp hd
    refine ⟨(E.symm ⟨z.1.1.1, z.2.1⟩, E.symm ⟨z.1.1.2, z.2.2⟩), ?_⟩
    have hp := dGe4FinSigmaEquiv_fst G himp hd (E.symm ⟨z.1.1.1, z.2.1⟩)
    have hq := dGe4FinSigmaEquiv_fst G himp hd (E.symm ⟨z.1.1.2, z.2.2⟩)
    simp only [E, Equiv.apply_symm_apply] at hp hq
    exact fun h => z.1.2 (hp.trans (h.trans hq.symm))
  left_inv pq := by
    apply Subtype.ext
    apply Prod.ext <;> apply (dGe4FinSigmaEquiv G himp hd).injective <;>
      rw [Equiv.apply_symm_apply]
  right_inv z := by
    let E := dGe4FinSigmaEquiv G himp hd
    rcases z with ⟨⟨⟨C, D⟩, hCD⟩, ⟨u, v⟩⟩
    have hu : E (E.symm ⟨C, u⟩) = ⟨C, u⟩ := E.apply_symm_apply _
    have hv : E (E.symm ⟨D, v⟩) = ⟨D, v⟩ := E.apply_symm_apply _
    dsimp
    have hpu := dGe4FinSigmaEquiv_fst G himp hd (E.symm ⟨C, u⟩)
    have hpv := dGe4FinSigmaEquiv_fst G himp hd (E.symm ⟨D, v⟩)
    have heu := dGe4FinSigmaEquiv_snd G himp hd (E.symm ⟨C, u⟩)
    have hev := dGe4FinSigmaEquiv_snd G himp hd (E.symm ⟨D, v⟩)
    apply Sigma.ext
    · apply Subtype.ext
      exact Prod.ext (hpu.symm.trans (congrArg Sigma.fst hu))
        (hpv.symm.trans (congrArg Sigma.fst hv))
    · exact heq_of_eq (Prod.ext (heu.symm.trans (congrArg Sigma.snd hu))
        (hev.symm.trans (congrArg Sigma.snd hv)))

/-- Cardinality of the actual ordered distinct same-block class. -/
theorem card_dGe4SamePair
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) :
    Fintype.card (DGe4SamePair G himp) = blockCount G himp * d * (d - 1) := by
  rw [Fintype.card_congr (dGe4SamePairEquiv G himp hd), Fintype.card_sigma]
  have hcard : Fintype.card {uv : Fin d × Fin d // uv.1 ≠ uv.2} =
      d * (d - 1) := by
    simpa using (card_orderedDistinct (α := Fin d))
  rw [hcard]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, blockCount]
  ac_rfl

/-- Cardinality of the actual ordered different-block class. -/
theorem card_dGe4DifferentPair
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) :
    Fintype.card (DGe4DifferentPair G himp) =
      blockCount G himp * (blockCount G himp - 1) * d ^ 2 := by
  rw [Fintype.card_congr (dGe4DifferentPairEquiv G himp hd), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  have hCD := card_orderedDistinct (α := MinimalBlockIndex G himp)
  rw [hCD]
  simp [blockCount, pow_two, Nat.mul_assoc]

/-- Finite actual rows of a prescribed rank-distribution profile. -/
abbrev DGe4RankDistributionRow
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) :=
  {x : BoolSeq n // x ∈ DGe4RankDistributionProfile G himp d m}

/-- The different-block ordered incidence determined by the two moments. -/
def dGe4RankDifferentMoment (d : Nat) (m : Fin (d + 1) → Nat) : Nat :=
  dGe4RankFirstMoment d m * dGe4RankFirstMoment d m -
    (dGe4RankSecondFallingMoment d m + dGe4RankFirstMoment d m)

/-- Division-free arithmetic separation of the two ordered-pair averages. -/
def DGe4RankMomentNondegenerate
    (d s : Nat) (m : Fin (d + 1) → Nat) : Prop :=
  dGe4RankSecondFallingMoment d m * (s * (s - 1) * d ^ 2) ≠
    dGe4RankDifferentMoment d m * (s * d * (d - 1))

/-- The subtraction defining the different moment is exact for every realized state. -/
theorem dGe4DifferentBlockOrderedIncidence_eq_differentMoment
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {d : Nat} {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m) :
    dGe4DifferentBlockOrderedIncidence G himp q =
      dGe4RankDifferentMoment d m := by
  have h := dGe4DifferentBlockOrderedIncidence_moment_decomposition G himp q
  unfold dGe4RankDifferentMoment
  omega

/-- Pair incidence is the finite sum of its row indicators. -/
theorem pairIncidenceCount_rankDistribution_eq_sum_indicator
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (m : Fin (d + 1) → Nat) (p q : Fin n) :
    pairIncidenceCount (DGe4RankDistributionProfile G himp d m) p q =
      ∑ x : DGe4RankDistributionRow G himp d m,
        if x.1 p = true ∧ x.1 q = true then 1 else 0 := by
  classical
  unfold pairIncidenceCount
  let T := {x : DGe4RankDistributionRow G himp d m |
    x.1 p = true ∧ x.1 q = true}
  calc
    {x : BoolSeq n | x ∈ DGe4RankDistributionProfile G himp d m ∧
      x p = true ∧ x q = true}.ncard = T.ncard := by
      apply Set.ncard_congr (fun x hx => ⟨x, hx.1⟩)
      · intro x hx; exact hx.2
      · intro a b ha hb h; exact congrArg Subtype.val h
      · intro y hy; exact ⟨y.1, ⟨y.2, hy⟩, rfl⟩
    _ = _ := by
      rw [Set.ncard_eq_toFinset_card]
      have hfin : T.toFinite.toFinset = Finset.univ.filter
          (fun x : DGe4RankDistributionRow G himp d m =>
            x.1 p = true ∧ x.1 q = true) := by
        ext x
        simp [T]
      rw [hfin]
      exact Finset.card_filter _ _

private theorem true_iff_finSigma_snd_mem_endpointSet
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (x : BoolSeq n) (p : Fin n) :
    x p = true ↔
      (dGe4FinSigmaEquiv G himp hd p).2 ∈
        dGe4EndpointSet G himp hd x (dGe4FinSigmaEquiv G himp hd p).1 := by
  rw [mem_dGe4EndpointSet_iff]
  simp

/-- In a fixed row, summing over actual same-block pairs gives its second moment. -/
theorem sum_samePair_indicator_eq_secondMoment
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (m : Fin (d + 1) → Nat) (x : DGe4RankDistributionRow G himp d m) :
    (∑ pq : DGe4SamePair G himp,
      if x.1 pq.1.1 = true ∧ x.1 pq.1.2 = true then 1 else 0) =
      dGe4RankSecondFallingMoment d m := by
  classical
  let q := encodeDGe4RankDistribution G himp hd m x
  calc
    (∑ pq : DGe4SamePair G himp,
      if x.1 pq.1.1 = true ∧ x.1 pq.1.2 = true then 1 else 0) =
        ∑ z : Σ C : MinimalBlockIndex G himp,
          {uv : Fin d × Fin d // uv.1 ≠ uv.2},
          if z.2.1.1 ∈ q.endpoints z.1 ∧ z.2.1.2 ∈ q.endpoints z.1 then 1 else 0 := by
      apply Fintype.sum_equiv (dGe4SamePairEquiv G himp hd)
      intro pq
      have hp := true_iff_finSigma_snd_mem_endpointSet G himp hd x.1 pq.1.1
      have hq := true_iff_finSigma_snd_mem_endpointSet G himp hd x.1 pq.1.2
      have hq' : x.1 pq.1.2 = true ↔
          (dGe4FinSigmaEquiv G himp hd pq.1.2).2 ∈
            dGe4EndpointSet G himp hd x.1
              (dGe4FinSigmaEquiv G himp hd pq.1.1).1 := by
        simpa [pq.2.2] using hq
      dsimp [dGe4SamePairEquiv, q, encodeDGe4RankDistribution]
      exact if_congr (and_congr hp hq') rfl rfl
    _ = ∑ C, (q.endpoints C).card * ((q.endpoints C).card - 1) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro C _
      exact sum_orderedDistinctIndicator (q.endpoints C)
    _ = dGe4RankSecondFallingMoment d m :=
      dGe4SameBlockOrderedIncidence_eq_secondMoment G himp q

/-- In a fixed row, summing over actual different-block pairs gives its different moment. -/
theorem sum_differentPair_indicator_eq_differentMoment
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (m : Fin (d + 1) → Nat) (x : DGe4RankDistributionRow G himp d m) :
    (∑ pq : DGe4DifferentPair G himp,
      if x.1 pq.1.1 = true ∧ x.1 pq.1.2 = true then 1 else 0) =
      dGe4RankDifferentMoment d m := by
  classical
  let q := encodeDGe4RankDistribution G himp hd m x
  calc
    (∑ pq : DGe4DifferentPair G himp,
      if x.1 pq.1.1 = true ∧ x.1 pq.1.2 = true then 1 else 0) =
        ∑ z : Σ CD : {CD : MinimalBlockIndex G himp × MinimalBlockIndex G himp //
          CD.1 ≠ CD.2}, Fin d × Fin d,
          if z.2.1 ∈ q.endpoints z.1.1.1 ∧
            z.2.2 ∈ q.endpoints z.1.1.2 then 1 else 0 := by
      apply Fintype.sum_equiv (dGe4DifferentPairEquiv G himp hd)
      intro pq
      have hp := true_iff_finSigma_snd_mem_endpointSet G himp hd x.1 pq.1.1
      have hq := true_iff_finSigma_snd_mem_endpointSet G himp hd x.1 pq.1.2
      dsimp [dGe4DifferentPairEquiv, q, encodeDGe4RankDistribution]
      exact if_congr (and_congr hp hq) rfl rfl
    _ = ∑ C, ∑ D with D ≠ C,
          (q.endpoints C).card * (q.endpoints D).card := by
      rw [Fintype.sum_sigma]
      simp_rw [sum_prodIndicator]
      calc
        (∑ x : {CD : MinimalBlockIndex G himp × MinimalBlockIndex G himp //
            CD.1 ≠ CD.2},
            (q.endpoints x.1.1).card * (q.endpoints x.1.2).card) =
            (∑ CD ∈ Finset.univ.filter (fun CD : MinimalBlockIndex G himp ×
              MinimalBlockIndex G himp => CD.1 ≠ CD.2),
              (q.endpoints CD.1).card * (q.endpoints CD.2).card) := by
          symm
          exact Finset.sum_subtype _ (by simp) _
        _ = _ := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro C _
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro D _
          by_cases h : C ≠ D
          · simp [h, h.symm]
          · push_neg at h
            subst D
            simp
    _ = dGe4RankDifferentMoment d m :=
      dGe4DifferentBlockOrderedIncidence_eq_differentMoment G himp q

/-- Row/pair double count for the actual same-block ordered-pair class. -/
theorem sum_pairIncidence_same_eq_card_mul_secondMoment
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (m : Fin (d + 1) → Nat) :
    (∑ pq : DGe4SamePair G himp,
      pairIncidenceCount (DGe4RankDistributionProfile G himp d m) pq.1.1 pq.1.2) =
      Fintype.card (DGe4RankDistributionRow G himp d m) *
        dGe4RankSecondFallingMoment d m := by
  classical
  simp_rw [pairIncidenceCount_rankDistribution_eq_sum_indicator]
  rw [Finset.sum_comm]
  simp_rw [sum_samePair_indicator_eq_secondMoment G himp hd m]
  simp

/-- Row/pair double count for the actual different-block ordered-pair class. -/
theorem sum_pairIncidence_different_eq_card_mul_differentMoment
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (m : Fin (d + 1) → Nat) :
    (∑ pq : DGe4DifferentPair G himp,
      pairIncidenceCount (DGe4RankDistributionProfile G himp d m) pq.1.1 pq.1.2) =
      Fintype.card (DGe4RankDistributionRow G himp d m) *
        dGe4RankDifferentMoment d m := by
  classical
  simp_rw [pairIncidenceCount_rankDistribution_eq_sum_indicator]
  rw [Finset.sum_comm]
  simp_rw [sum_differentPair_indicator_eq_differentMoment G himp hd m]
  simp

/-- Exact cross-multiplied same-class equation, obtained from constancy and the
actual row/pair double count. -/
theorem dGe4_same_pair_cross_count
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (m : Fin (d + 1) → Nat) (p q : Fin n) (hpq : p ≠ q)
    (hsame : minimalBlockOf G himp p = minimalBlockOf G himp q) :
    (blockCount G himp * d * (d - 1)) *
        pairIncidenceCount (DGe4RankDistributionProfile G himp d m) p q =
      Fintype.card (DGe4RankDistributionRow G himp d m) *
        dGe4RankSecondFallingMoment d m := by
  rw [← card_dGe4SamePair G himp hd,
    ← sum_pairIncidence_same_eq_card_mul_secondMoment G himp hd m]
  symm
  apply Finset.sum_const_nat
  intro pq _
  exact pairIncidenceCount_rankDistribution_eq_of_same G himp hd hd4 m
    pq.1.1 pq.1.2 p q pq.2.1 hpq pq.2.2 hsame

/-- Exact cross-multiplied different-class equation. -/
theorem dGe4_different_pair_cross_count
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (m : Fin (d + 1) → Nat) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    (blockCount G himp * (blockCount G himp - 1) * d ^ 2) *
        pairIncidenceCount (DGe4RankDistributionProfile G himp d m) p q =
      Fintype.card (DGe4RankDistributionRow G himp d m) *
        dGe4RankDifferentMoment d m := by
  rw [← card_dGe4DifferentPair G himp hd,
    ← sum_pairIncidence_different_eq_card_mul_differentMoment G himp hd m]
  symm
  apply Finset.sum_const_nat
  intro pq _
  exact pairIncidenceCount_rankDistribution_eq_of_different G himp hd hd4 m
    pq.1.1 pq.1.2 p q pq.2 hdiff

/-- A realized (hence admissible) distribution has a nonempty actual profile. -/
theorem card_DGe4RankDistributionRow_pos_of_state
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (m : Fin (d + 1) → Nat)
    (q : DGe4RankDistributionState G himp d m) :
    0 < Fintype.card (DGe4RankDistributionRow G himp d m) := by
  rw [Fintype.card_pos_iff]
  exact ⟨⟨decodeDGe4RankDistribution G himp hd q,
    decodeDGe4RankDistribution_mem G himp hd q⟩⟩

private theorem dGe4_pair_values_ne_of_cross_counts
    (A sameCard diffCard sameValue diffValue sameMoment diffMoment : Nat)
    (hA : 0 < A) (hsame : sameCard * sameValue = A * sameMoment)
    (hdiff : diffCard * diffValue = A * diffMoment)
    (hcross : sameMoment * diffCard ≠ diffMoment * sameCard) :
    sameValue ≠ diffValue := by
  intro heq
  apply hcross
  apply Nat.eq_of_mul_eq_mul_left hA
  calc
    A * (sameMoment * diffCard) = (sameCard * sameValue) * diffCard := by
      rw [hsame]
      ac_rfl
    _ = (diffCard * diffValue) * sameCard := by rw [heq]; ac_rfl
    _ = A * (diffMoment * sameCard) := by rw [hdiff]; ac_rfl

/-- Moment nondegeneracy unconditionally recognizes the two actual pair classes
for every realized rank distribution. -/
theorem DGe4RankMomentNondegenerate.toPairNondegenerate
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (m : Fin (d + 1) → Nat) (qstate : DGe4RankDistributionState G himp d m)
    (h : DGe4RankMomentNondegenerate d (blockCount G himp) m) :
    DGe4RankDistributionPairNondegenerate G himp d m := by
  intro p q r t hpq hrt hpqs hrtd
  exact dGe4_pair_values_ne_of_cross_counts
    (Fintype.card (DGe4RankDistributionRow G himp d m))
    (blockCount G himp * d * (d - 1))
    (blockCount G himp * (blockCount G himp - 1) * d ^ 2)
    (pairIncidenceCount (DGe4RankDistributionProfile G himp d m) p q)
    (pairIncidenceCount (DGe4RankDistributionProfile G himp d m) r t)
    (dGe4RankSecondFallingMoment d m) (dGe4RankDifferentMoment d m)
    (card_DGe4RankDistributionRow_pos_of_state G himp hd m qstate)
    (dGe4_same_pair_cross_count G himp hd hd4 m p q hpq hpqs)
    (dGe4_different_pair_cross_count G himp hd hd4 m r t hrtd) h

/-- Final unconditional moment-recognition inclusion. -/
theorem relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (m : Fin (d + 1) → Nat) (qstate : DGe4RankDistributionState G himp d m)
    (h : DGe4RankMomentNondegenerate d (blockCount G himp) m) :
    relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤
      blockSystemStabilizer G himp :=
  relationStabilizer_DGe4RankDistributionProfile_le_blockSystemStabilizer
    G himp hd hd4 m (h.toPairNondegenerate G himp hd hd4 m qstate)

/-- Convenient arithmetic form of the different moment for a realized state. -/
theorem dGe4RankDifferentMoment_add_moments
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {d : Nat} {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m) :
    dGe4RankDifferentMoment d m + dGe4RankSecondFallingMoment d m +
        dGe4RankFirstMoment d m =
      dGe4RankFirstMoment d m * dGe4RankFirstMoment d m := by
  rw [← dGe4DifferentBlockOrderedIncidence_eq_differentMoment G himp q]
  exact dGe4DifferentBlockOrderedIncidence_moment_decomposition G himp q

end BooleanQ2.DanusTransitive

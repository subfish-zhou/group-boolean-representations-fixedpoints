import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4Family

/-!
# Actual rank-distribution profiles for the `d ≥ 4` block system

A rank distribution records, for every `r ≤ d`, the number of actual minimal
blocks containing exactly `r` true coordinates.  The state below is deliberately
built from the actual block index and actual endpoint coordinates.  It is not a
packet and does not replace the given action.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n d : Nat}

/-- The actual relation having prescribed numbers of blocks of each rank. -/
def DGe4RankDistributionProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) : Set (BoolSeq n) :=
  {x | ∀ r, (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
    onesInBlock x C.1 = r.1).card = m r}

@[simp] theorem mem_DGe4RankDistributionProfile_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (m : Fin (d + 1) → Nat) (x : BoolSeq n) :
    x ∈ DGe4RankDistributionProfile G himp d m ↔
      ∀ r, (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
        onesInBlock x C.1 = r.1).card = m r := Iff.rfl

/-- A finite state consists of an assignment of actual blocks to ranks, with the
advertised fibre sizes, and an actual subset of the `Fin d` endpoint coordinates
in every block whose cardinality is that assigned rank. -/
structure DGe4RankDistributionState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) where
  rank : MinimalBlockIndex G himp → Fin (d + 1)
  rank_fiber_card : ∀ r, (Finset.univ.filter fun C => rank C = r).card = m r
  endpoints : MinimalBlockIndex G himp → Finset (Fin d)
  endpoints_card : ∀ C, (endpoints C).card = (rank C).1

@[ext] theorem DGe4RankDistributionState.ext
    {G : Subgroup (Equiv.Perm (Fin n))} {himp : ImprimitiveOn G}
    {m : Fin (d + 1) → Nat} {q k : DGe4RankDistributionState G himp d m}
    (hr : q.rank = k.rank) (he : q.endpoints = k.endpoints) : q = k := by
  cases q
  cases k
  cases hr
  cases he
  rfl

noncomputable instance dGe4RankDistributionStateFinite
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (m : Fin (d + 1) → Nat) :
    Finite (DGe4RankDistributionState G himp d m) := by
  classical
  apply Finite.of_injective (fun q => (q.rank, q.endpoints))
  intro q k h
  exact DGe4RankDistributionState.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance dGe4RankDistributionStateFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (m : Fin (d + 1) → Nat) :
    Fintype (DGe4RankDistributionState G himp d m) := Fintype.ofFinite _

/-- Rank assignments with prescribed fibres.  Its cardinal is the assignment
multinomial occurring in the closed profile formula below. -/
def DGe4RankAssignment
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) :=
  {rank : MinimalBlockIndex G himp → Fin (d + 1) //
    ∀ r, (Finset.univ.filter fun C => rank C = r).card = m r}

noncomputable instance dGe4RankAssignmentFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) :
    Fintype (DGe4RankAssignment G himp d m) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

/-- The fixed-fibre assignment multinomial.  This definition remains useful
when the requested fibre sizes are inconsistent: in that case it is zero. -/
noncomputable def dGe4RankAssignmentMultinomial
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) : Nat :=
  Fintype.card (DGe4RankAssignment G himp d m)

/-- Explicit symbolic cardinal expression: the assignment multinomial times,
for every rank, one binomial choice for every block in that fibre. -/
noncomputable def dGe4RankDistributionCardFormula
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) : Nat :=
  dGe4RankAssignmentMultinomial G himp d m *
    ∏ r : Fin (d + 1), (d.choose r.1) ^ m r

/-- Split a rank-distribution state into its prescribed rank assignment and
independent endpoint subsets in the actual blocks. -/
noncomputable def dGe4RankDistributionStateEquivSigma
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) :
    DGe4RankDistributionState G himp d m ≃
      Σ q : DGe4RankAssignment G himp d m,
        ∀ C : MinimalBlockIndex G himp,
          {S : Finset (Fin d) // S.card = (q.1 C).1} where
  toFun q := ⟨⟨q.rank, q.rank_fiber_card⟩,
    fun C => ⟨q.endpoints C, q.endpoints_card C⟩⟩
  invFun q :=
    { rank := q.1.1
      rank_fiber_card := q.1.2
      endpoints := fun C => (q.2 C).1
      endpoints_card := fun C => (q.2 C).2 }
  left_inv q := by cases q; rfl
  right_inv q := by cases q with | mk a b => cases a; rfl

/-- For a prescribed assignment, the product of endpoint binomials depends
only on its fibre cardinalities. -/
theorem prod_choose_rank_eq_prod_choose_pow_m
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat)
    (q : DGe4RankAssignment G himp d m) :
    (∏ C : MinimalBlockIndex G himp, d.choose (q.1 C).1) =
      ∏ r : Fin (d + 1), (d.choose r.1) ^ m r := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ q.1 (fun C => d.choose (q.1 C).1)]
  apply Finset.prod_congr rfl
  intro r _
  calc
    (∏ i with q.1 i = r, d.choose (q.1 i).1) =
        ∏ _i with q.1 _i = r, d.choose r.1 := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = (d.choose r.1) ^ m r := by rw [Finset.prod_const, q.2 r]

/-- Cardinality of the finite assignment-and-endpoint state in closed symbolic
form. -/
theorem card_DGe4RankDistributionState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) :
    Fintype.card (DGe4RankDistributionState G himp d m) =
      dGe4RankDistributionCardFormula G himp d m := by
  classical
  rw [Fintype.card_congr (dGe4RankDistributionStateEquivSigma G himp d m),
    Fintype.card_sigma]
  simp [prod_choose_rank_eq_prod_choose_pow_m G himp d m,
    dGe4RankDistributionCardFormula, dGe4RankAssignmentMultinomial]

/-- The endpoint subset of one actual block, transported through its canonical
`Fin d` numbering. -/
noncomputable def dGe4EndpointSet
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (x : BoolSeq n)
    (C : MinimalBlockIndex G himp) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun j => x ((dGe4EndpointEquiv G himp hd C).symm j).1 = true

@[simp] theorem mem_dGe4EndpointSet_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (x : BoolSeq n)
    (C : MinimalBlockIndex G himp) (j : Fin d) :
    j ∈ dGe4EndpointSet G himp hd x C ↔
      x ((dGe4EndpointEquiv G himp hd C).symm j).1 = true := by
  classical
  simp [dGe4EndpointSet]

/-- The transported endpoint subset has exactly the actual block rank. -/
theorem card_dGe4EndpointSet
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (x : BoolSeq n)
    (C : MinimalBlockIndex G himp) :
    (dGe4EndpointSet G himp hd x C).card = onesInBlock x C.1 := by
  classical
  rw [← ncard_trueEndpointsInBlock, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun j _ =>
    (dGe4EndpointEquiv G himp hd C).symm j)
  · intro j hj
    exact (mem_dGe4EndpointSet_iff G himp hd x C j).mp hj
  · intro i j _ _ hij
    exact (dGe4EndpointEquiv G himp hd C).symm.injective hij
  · intro i hi
    refine ⟨dGe4EndpointEquiv G himp hd C i, ?_, ?_⟩
    · apply (mem_dGe4EndpointSet_iff G himp hd x C _).2
      have hi' : x i.1 = true := hi
      simpa using hi'
    · simp

/-- Every block rank of an actual row lies in `Fin (d+1)`. -/
noncomputable def dGe4BlockRank
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (x : BoolSeq n)
    (C : MinimalBlockIndex G himp) : Fin (d + 1) :=
  ⟨onesInBlock x C.1, by
    have hle : onesInBlock x C.1 ≤ d := by
      unfold onesInBlock
      exact (Set.ncard_le_ncard (by intro i hi; exact hi.1)).trans_eq
        (minimalBlockIndex_ncard_eq_d G himp hd C)
    omega⟩

/-- Encode an actual profile row by its rank assignment and endpoint subsets. -/
noncomputable def encodeDGe4RankDistribution
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (m : Fin (d + 1) → Nat)
    (x : {x : BoolSeq n // x ∈ DGe4RankDistributionProfile G himp d m}) :
    DGe4RankDistributionState G himp d m where
  rank := dGe4BlockRank G himp hd x.1
  rank_fiber_card := by
    intro r
    have hf : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
        dGe4BlockRank G himp hd x.1 C = r) =
        Finset.univ.filter fun C => onesInBlock x.1 C.1 = r.1 := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact congrArg Fin.val h
      · intro h; apply Fin.ext; exact h
    rw [hf]
    exact x.2 r
  endpoints := dGe4EndpointSet G himp hd x.1
  endpoints_card := by
    intro C
    exact card_dGe4EndpointSet G himp hd x.1 C

/-- Decode the endpoint subset in each actual block to a Boolean row on the
original ground set. -/
noncomputable def decodeDGe4RankDistribution
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m) : BoolSeq n := by
  classical
  intro i
  let C := minimalBlockOf G himp i
  exact decide (dGe4EndpointEquiv G himp hd C
    ⟨i, mem_minimalBlockOf G himp i⟩ ∈ q.endpoints C)

@[simp] theorem decodeDGe4RankDistribution_eq_true_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m)
    (C : MinimalBlockIndex G himp) (i : Fin n) (hi : i ∈ C.1) :
    decodeDGe4RankDistribution G himp hd q i = true ↔
      dGe4EndpointEquiv G himp hd C ⟨i, hi⟩ ∈ q.endpoints C := by
  classical
  have heq := minimalBlockOf_eq_of_mem G himp i C hi
  subst C
  simp [decodeDGe4RankDistribution]

@[simp] theorem endpointSet_decodeDGe4RankDistribution
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m)
    (C : MinimalBlockIndex G himp) :
    dGe4EndpointSet G himp hd (decodeDGe4RankDistribution G himp hd q) C =
      q.endpoints C := by
  classical
  ext j
  rw [mem_dGe4EndpointSet_iff]
  rw [decodeDGe4RankDistribution_eq_true_iff G himp hd q C
    ((dGe4EndpointEquiv G himp hd C).symm j).1
    ((dGe4EndpointEquiv G himp hd C).symm j).2]
  simp

@[simp] theorem onesInBlock_decodeDGe4RankDistribution
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m)
    (C : MinimalBlockIndex G himp) :
    onesInBlock (decodeDGe4RankDistribution G himp hd q) C.1 = q.rank C := by
  rw [← card_dGe4EndpointSet G himp hd _ C,
    endpointSet_decodeDGe4RankDistribution, q.endpoints_card]

/-- Decoding has exactly the advertised actual rank distribution. -/
theorem decodeDGe4RankDistribution_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m) :
    decodeDGe4RankDistribution G himp hd q ∈
      DGe4RankDistributionProfile G himp d m := by
  intro r
  have hf : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock (decodeDGe4RankDistribution G himp hd q) C.1 = r.1) =
      Finset.univ.filter fun C => q.rank C = r := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [onesInBlock_decodeDGe4RankDistribution]
    constructor
    · intro h; apply Fin.ext; exact h
    · intro h; exact congrArg Fin.val h
  rw [hf, q.rank_fiber_card]

/-- Decoder after encoder recovers the original row coordinatewise. -/
theorem decode_encodeDGe4RankDistribution
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (m : Fin (d + 1) → Nat)
    (x : {x : BoolSeq n // x ∈ DGe4RankDistributionProfile G himp d m}) :
    decodeDGe4RankDistribution G himp hd
      (encodeDGe4RankDistribution G himp hd m x) = x.1 := by
  funext i
  let C := minimalBlockOf G himp i
  have hi : i ∈ C.1 := mem_minimalBlockOf G himp i
  apply Bool.eq_iff_iff.mpr
  rw [decodeDGe4RankDistribution_eq_true_iff G himp hd _ C i hi]
  change dGe4EndpointEquiv G himp hd C ⟨i, hi⟩ ∈
      dGe4EndpointSet G himp hd x.1 C ↔ _
  rw [mem_dGe4EndpointSet_iff]
  simp

/-- Encoder after decoder recovers both the rank assignment and every endpoint
subset. -/
theorem encode_decodeDGe4RankDistribution
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m) :
    encodeDGe4RankDistribution G himp hd m
      ⟨decodeDGe4RankDistribution G himp hd q,
        decodeDGe4RankDistribution_mem G himp hd q⟩ = q := by
  cases q with
  | mk rank rank_fiber endpoints endpoints_card =>
    apply DGe4RankDistributionState.ext
    · funext C
      apply Fin.ext
      exact onesInBlock_decodeDGe4RankDistribution G himp hd
        ⟨rank, rank_fiber, endpoints, endpoints_card⟩ C
    · funext C
      exact endpointSet_decodeDGe4RankDistribution G himp hd
        ⟨rank, rank_fiber, endpoints, endpoints_card⟩ C

/-- Canonical finite-state equivalence for the actual rank-distribution profile. -/
noncomputable def dGe4RankDistributionProfileEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (m : Fin (d + 1) → Nat) :
    {x : BoolSeq n // x ∈ DGe4RankDistributionProfile G himp d m} ≃
      DGe4RankDistributionState G himp d m where
  toFun := encodeDGe4RankDistribution G himp hd m
  invFun := fun q => ⟨decodeDGe4RankDistribution G himp hd q,
    decodeDGe4RankDistribution_mem G himp hd q⟩
  left_inv := fun x => Subtype.ext (decode_encodeDGe4RankDistribution G himp hd m x)
  right_inv := encode_decodeDGe4RankDistribution G himp hd

noncomputable instance dGe4RankDistributionProfileFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (m : Fin (d + 1) → Nat) :
    Fintype {x : BoolSeq n // x ∈ DGe4RankDistributionProfile G himp d m} :=
  Fintype.ofFinite _

/-- Exact symbolic cardinality: assignment multinomial times
`∏ r, choose d r ^ m r`, with no enumeration of permutations or rows. -/
theorem card_DGe4RankDistributionProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (m : Fin (d + 1) → Nat) :
    Fintype.card {x : BoolSeq n // x ∈ DGe4RankDistributionProfile G himp d m} =
      dGe4RankDistributionCardFormula G himp d m := by
  rw [Fintype.card_congr (dGe4RankDistributionProfileEquiv G himp hd m),
    card_DGe4RankDistributionState]

/-- First rank moment (the number of selected endpoints in every row of the
profile). -/
def dGe4RankFirstMoment (d : Nat) (m : Fin (d + 1) → Nat) : Nat :=
  ∑ r, m r * r.1

/-- Second falling rank moment.  It counts ordered distinct selected endpoint
pairs which lie in one block. -/
def dGe4RankSecondFallingMoment (d : Nat) (m : Fin (d + 1) → Nat) : Nat :=
  ∑ r, m r * (r.1 * (r.1 - 1))

/-- Fibrewise summation over an actual prescribed rank assignment. -/
theorem sum_rankAssignment_eq_sum_fibers
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat)
    (q : DGe4RankAssignment G himp d m) (f : Fin (d + 1) → Nat) :
    (∑ C, f (q.1 C)) = ∑ r, m r * f r := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ q.1 (fun C => f (q.1 C))]
  apply Finset.sum_congr rfl
  intro r _
  calc
    (∑ C with q.1 C = r, f (q.1 C)) =
        ∑ _C with q.1 _C = r, f r := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [(Finset.mem_filter.mp hC).2]
    _ = m r * f r := by simp [q.2 r]

/-- Actual ordered same-block endpoint incidence in one finite state. -/
noncomputable def dGe4SameBlockOrderedIncidence
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {d : Nat} {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m) : Nat :=
  ∑ C, (q.endpoints C).card * ((q.endpoints C).card - 1)

/-- Actual ordered different-block endpoint incidence in one finite state. -/
noncomputable def dGe4DifferentBlockOrderedIncidence
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {d : Nat} {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m) : Nat :=
  ∑ C, ∑ D with D ≠ C, (q.endpoints C).card * (q.endpoints D).card

/-- The actual same-block incidence is exactly the second falling moment. -/
theorem dGe4SameBlockOrderedIncidence_eq_secondMoment
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {d : Nat} {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m) :
    dGe4SameBlockOrderedIncidence G himp q =
      dGe4RankSecondFallingMoment d m := by
  let a : DGe4RankAssignment G himp d m := ⟨q.rank, q.rank_fiber_card⟩
  simp only [dGe4SameBlockOrderedIncidence, q.endpoints_card]
  exact sum_rankAssignment_eq_sum_fibers G himp d m a
    (fun r => r.1 * (r.1 - 1))

/-- Rank squares decompose into the first and second falling moments. -/
theorem sum_rankAssignment_sq_eq_moments
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat)
    (q : DGe4RankAssignment G himp d m) :
    (∑ C, (q.1 C).1 * (q.1 C).1) =
      dGe4RankSecondFallingMoment d m + dGe4RankFirstMoment d m := by
  unfold dGe4RankSecondFallingMoment dGe4RankFirstMoment
  rw [← sum_rankAssignment_eq_sum_fibers G himp d m q
      (fun r => r.1 * (r.1 - 1)),
    ← sum_rankAssignment_eq_sum_fibers G himp d m q (fun r => r.1)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  generalize (q.1 C).1 = k
  cases k with
  | zero => simp
  | succ k => simp [Nat.succ_mul, Nat.mul_succ]

/-- Division-free different-block incidence formula.  Together with the
same-block formula above, this says
`different = firstMoment^2 - firstMoment - secondMoment`, but is stated by
cross multiplication/addition so no exact natural-number division or truncated
subtraction is hidden. -/
theorem dGe4DifferentBlockOrderedIncidence_moment_decomposition
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {d : Nat} {m : Fin (d + 1) → Nat}
    (q : DGe4RankDistributionState G himp d m) :
    dGe4DifferentBlockOrderedIncidence G himp q +
        dGe4RankSecondFallingMoment d m + dGe4RankFirstMoment d m =
      dGe4RankFirstMoment d m * dGe4RankFirstMoment d m := by
  classical
  let a : DGe4RankAssignment G himp d m := ⟨q.rank, q.rank_fiber_card⟩
  have hfirst : (∑ C, (a.1 C).1) = dGe4RankFirstMoment d m :=
    sum_rankAssignment_eq_sum_fibers G himp d m a (fun r => r.1)
  have hsquare := sum_rankAssignment_sq_eq_moments G himp d m a
  simp only [dGe4DifferentBlockOrderedIncidence, q.endpoints_card]
  rw [add_assoc, ← hsquare, ← Finset.sum_add_distrib]
  calc
    (∑ C, ((∑ D with D ≠ C, (a.1 C).1 * (a.1 D).1) +
        (a.1 C).1 * (a.1 C).1)) =
        ∑ C, ∑ D, (a.1 C).1 * (a.1 D).1 := by
      apply Finset.sum_congr rfl
      intro C _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun D => D ≠ C) (fun D => (a.1 C).1 * (a.1 D).1)]
      congr 1
      have hfilter : Finset.univ.filter
          (fun x : MinimalBlockIndex G himp => ¬ x ≠ C) = {C} := by
        ext x
        simp
      rw [hfilter]
      simp
    _ = (∑ C, (a.1 C).1) * (∑ C, (a.1 C).1) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ = dGe4RankFirstMoment d m * dGe4RankFirstMoment d m := by rw [hfirst]

/-- Every actual rank-distribution relation is invariant under the full actual
block-system stabilizer `W`. -/
theorem mem_DGe4RankDistributionProfile_rightAct_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ blockSystemStabilizer G himp)
    (m : Fin (d + 1) → Nat) (x : BoolSeq n) :
    x.rightAct σ ∈ DGe4RankDistributionProfile G himp d m ↔
      x ∈ DGe4RankDistributionProfile G himp d m := by
  simp only [mem_DGe4RankDistributionProfile_iff]
  constructor <;> intro h r
  · rw [card_filter_onesInBlock G himp x r.1]
    rw [← ncard_blockClass_rightAct_eq G himp σ hσ x r.1]
    rw [← card_filter_onesInBlock G himp (x.rightAct σ) r.1]
    exact h r
  · rw [card_filter_onesInBlock G himp (x.rightAct σ) r.1]
    rw [ncard_blockClass_rightAct_eq G himp σ hσ x r.1]
    rw [← card_filter_onesInBlock G himp x r.1]
    exact h r

/-- The finite family of admissible weak rank distributions. -/
abbrev DGe4AdmissibleRankDistribution
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat) :=
  {m : Fin (d + 1) → Fin (blockCount G himp + 1) //
    ∑ r, (m r : Nat) = blockCount G himp}

noncomputable instance dGe4AdmissibleRankDistributionFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat) :
    Fintype (DGe4AdmissibleRankDistribution G himp d) := Fintype.ofFinite _

/-- Stars-and-bars equivalence: admissible weak rank distributions are exactly
Mathlib's antidiagonal tuples of length `d+1` and weight `blockCount`.  In
particular this is the standard finite model counted by
`choose (blockCount+d) d`. -/
noncomputable def dGe4AdmissibleRankDistributionEquivAntidiagonal
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat) :
    DGe4AdmissibleRankDistribution G himp d ≃
      ↥(Finset.Nat.antidiagonalTuple (d + 1) (blockCount G himp)) where
  toFun m := ⟨fun r => m.1 r,
    Finset.Nat.mem_antidiagonalTuple.mpr m.2⟩
  invFun f := by
    refine ⟨fun r => ⟨f.1 r, ?_⟩, ?_⟩
    · have hle : f.1 r ≤ blockCount G himp := by
        calc
          f.1 r ≤ ∑ j, f.1 j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          _ = blockCount G himp := Finset.Nat.mem_antidiagonalTuple.mp f.2
      omega
    · exact Finset.Nat.mem_antidiagonalTuple.mp f.2
  left_inv m := by
    apply Subtype.ext
    funext r
    apply Fin.ext
    rfl
  right_inv f := by
    apply Subtype.ext
    funext r
    rfl

/-- Exact family cardinality, expressed as the cardinal of the canonical
stars-and-bars antidiagonal. -/
theorem card_DGe4AdmissibleRankDistribution
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat) :
    Fintype.card (DGe4AdmissibleRankDistribution G himp d) =
      (Finset.Nat.antidiagonalTuple (d + 1) (blockCount G himp)).card := by
  classical
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    (dGe4AdmissibleRankDistributionEquivAntidiagonal G himp d)

/-- Forgetting the harmless finite bounds embeds every admissible distribution
in the family indexing actual rank-distribution profiles. -/
def dGe4AdmissibleRankDistributionValues
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat) :
    DGe4AdmissibleRankDistribution G himp d → (Fin (d + 1) → Nat) :=
  fun m r => m.1 r

 theorem dGe4AdmissibleRankDistributionValues_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat) :
    Function.Injective (dGe4AdmissibleRankDistributionValues G himp d) := by
  intro m k h
  apply Subtype.ext
  funext r
  apply Fin.ext
  exact congrFun h r

end BooleanQ2.DanusTransitive

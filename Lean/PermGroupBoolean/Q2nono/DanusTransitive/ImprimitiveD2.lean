import PermGroupBoolean.Q2nono.DanusImprimitiveCompiler
import PermGroupBoolean.Q2nono.DanusTransitive.Interfaces
import Mathlib.Tactic

/-!
# Two-point-block carrier primitives

This file records the endpoint-safe pieces of the two-point-block argument.  In
particular, motion is proved from transitivity on the original `Fin n`; it is
not inferred from a moved-to-empty witness.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n : Nat}

/-! ## The actual two-point block system on `Fin n` -/

/-- The orbit of a block, kept as subsets of the original ground set. -/
def blockOrbit (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) :
    Set (Set (Fin n)) :=
  {C | ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ C = σ '' B}

/-- Choose a block of least cardinality among the nontrivial blocks.  This is a
genuine finite-ground choice: the minimisation is over the natural-valued
cardinalities of witnesses supplied by `ImprimitiveOn`. -/
noncomputable def minimalBlock (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) : Set (Fin n) := by
  classical
  let hex : ∃ k, ∃ B : Set (Fin n), NontrivialBlock G B ∧ B.ncard = k := by
    obtain ⟨B, hB⟩ := himp.2
    exact ⟨B.ncard, B, hB, rfl⟩
  exact Classical.choose (Nat.find_spec hex)

theorem minimalBlock_spec (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) : NontrivialBlock G (minimalBlock G himp) := by
  classical
  unfold minimalBlock
  dsimp only
  exact (Classical.choose_spec (Nat.find_spec (show ∃ k, ∃ B : Set (Fin n),
    NontrivialBlock G B ∧ B.ncard = k from by
      obtain ⟨B, hB⟩ := himp.2
      exact ⟨B.ncard, B, hB, rfl⟩))).1

theorem minimalBlock_minimal (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) {C : Set (Fin n)} (hC : NontrivialBlock G C) :
    (minimalBlock G himp).ncard ≤ C.ncard := by
  classical
  let hex : ∃ k, ∃ B : Set (Fin n), NontrivialBlock G B ∧ B.ncard = k := by
    obtain ⟨B, hB⟩ := himp.2
    exact ⟨B.ncard, B, hB, rfl⟩
  have hfind : Nat.find hex ≤ C.ncard := Nat.find_min' hex ⟨C, hC, rfl⟩
  unfold minimalBlock
  dsimp only
  rw [(Classical.choose_spec (Nat.find_spec hex)).2]
  exact hfind

/-- Two translates of a block in a transitive block system are equal or
pairwise disjoint.  This is stated directly on the original ground set, so it
can be used without replacing the action by an abstract block action. -/
theorem blockOrbit_eq_or_disjoint
    (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n))
    (hB : NontrivialBlock G B) {C D : Set (Fin n)}
    (hC : C ∈ blockOrbit G B) (hD : D ∈ blockOrbit G B) :
    C = D ∨ Disjoint C D := by
  classical
  obtain ⟨σ, hσG, rfl⟩ := hC
  obtain ⟨τ, hτG, rfl⟩ := hD
  have hγG : τ⁻¹ * σ ∈ G := G.mul_mem (G.inv_mem hτG) hσG
  rcases hB.2.2.1 (τ⁻¹ * σ) hγG with heq | hdisj
  · left
    ext z
    constructor
    · rintro ⟨x, hxB, rfl⟩
      refine ⟨(τ⁻¹ * σ) x, ?_, by simp⟩
      rw [← heq]
      exact ⟨x, hxB, rfl⟩
    · rintro ⟨y, hyB, rfl⟩
      rw [← heq] at hyB
      obtain ⟨x, hxB, hxy⟩ := hyB
      refine ⟨x, hxB, ?_⟩
      rw [← hxy]
      simp
  · right
    rw [Set.disjoint_left]
    intro z hzσ hzτ
    obtain ⟨x, hxB, rfl⟩ := hzσ
    obtain ⟨y, hyB, hxy⟩ := hzτ
    have hγxy : (τ⁻¹ * σ) x = y := by
      apply τ.injective
      simpa using hxy.symm
    have hγmem : (τ⁻¹ * σ) x ∈ B := hγxy ▸ hyB
    exact Set.disjoint_left.1 hdisj ⟨x, hxB, rfl⟩ hγmem

/-- The orbit of every nonempty block covers the whole ground set. -/
theorem iUnion_blockOrbit_eq_univ
    (G : Subgroup (Equiv.Perm (Fin n))) (htrans : TransitiveOn G)
    (B : Set (Fin n)) (hB : B.Nonempty) :
    ⋃ C ∈ blockOrbit G B, C = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro i
  obtain ⟨b, hbB⟩ := hB
  obtain ⟨σ, hσG, hσbi⟩ := htrans b i
  apply Set.mem_iUnion.2 ⟨σ '' B, ?_⟩
  apply Set.mem_iUnion.2
  exact ⟨⟨σ, hσG, rfl⟩, ⟨b, hbB, hσbi⟩⟩

/-- In particular, the selected minimal block orbit is a genuine partition:
it covers `Fin n`, and distinct indexed blocks are disjoint. -/
theorem minimalBlockOrbit_partition
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    (⋃ C ∈ blockOrbit G (minimalBlock G himp), C = Set.univ) ∧
      ∀ C ∈ blockOrbit G (minimalBlock G himp),
        ∀ D ∈ blockOrbit G (minimalBlock G himp), C ≠ D → Disjoint C D := by
  constructor
  · exact iUnion_blockOrbit_eq_univ G himp.1 _ (minimalBlock_spec G himp).1
  · intro C hC D hD hne
    rcases blockOrbit_eq_or_disjoint G _ (minimalBlock_spec G himp) hC hD with heq | hd
    · exact (hne heq).elim
    · exact hd

/-- The finite type enumerating the translates of the selected minimal block. -/
abbrev MinimalBlockIndex (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) := blockOrbit G (minimalBlock G himp)

noncomputable instance minimalBlockIndexFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (MinimalBlockIndex G himp) := Fintype.ofFinite _

noncomputable instance minimalBlockIndexDecidableEq
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    DecidableEq (MinimalBlockIndex G himp) := Classical.decEq _

theorem minimalBlockIndex_ncard_eq (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (h2 : (minimalBlock G himp).ncard = 2)
    (b : MinimalBlockIndex G himp) : b.1.ncard = 2 := by
  classical
  obtain ⟨σ, _, hb⟩ := b.2
  rw [hb, Set.ncard_image_of_injective _ σ.injective, h2]

/-! ## The full block stabilizer and concrete profile fibres -/

/-- Number of blocks in the selected block system. -/
noncomputable def blockCount (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) : Nat :=
  Fintype.card (MinimalBlockIndex G himp)

/-- The Boolean incidence row of an actual subset of `Fin n`. -/
noncomputable def incidenceRow (C : Set (Fin n)) : BoolSeq n :=
  by
    classical
    exact fun i => decide (i ∈ C)

@[simp] theorem incidenceRow_apply_eq_true_iff (C : Set (Fin n)) (i : Fin n) :
    incidenceRow C i = true ↔ i ∈ C := by
  classical
  simp [incidenceRow]

/-- The relation consisting of the incidence rows of the actual minimal-block
orbit. -/
def blockRelation (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) : Set (BoolSeq n) :=
  {x | ∃ C ∈ blockOrbit G (minimalBlock G himp), x = incidenceRow C}

/-- `W` is the full setwise stabilizer of the selected block system, represented
on the original `Fin n` rather than on a replacement action. -/
def blockSystemStabilizer (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) : Subgroup (Equiv.Perm (Fin n)) :=
  relationStabilizer (blockRelation G himp)

/-- Number of `true` endpoints of `x` lying in one actual block. -/
noncomputable def onesInBlock (x : BoolSeq n) (C : Set (Fin n)) : Nat :=
  Set.ncard {i | i ∈ C ∧ x i = true}

/-- The actual `(a,b,c)` block-profile fibre: `a`, `b`, and `c` count blocks
containing respectively zero, one, and two true endpoints.  When the minimal
blocks have size two these three classes exhaust the block system. -/
noncomputable def Profile (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (a b c : Nat) : Set (BoolSeq n) :=
  {x |
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 0} = a ∧
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 1} = b ∧
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 2} = c}

@[simp] theorem mem_Profile_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (a b c : Nat) (x : BoolSeq n) :
    x ∈ Profile G himp a b c ↔
      Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 0} = a ∧
      Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 1} = b ∧
      Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 2} = c :=
  Iff.rfl

/-! ## Finite block-state choices

For a finite block index type, a state first chooses the zero blocks, then the
singleton blocks among their complement, and finally one of the two endpoints
in every singleton block. Blocks outside the two displayed sets are implicitly
full. This is deliberately only the finite state space; its identification
with actual Boolean rows is kept separate. -/

/-- Finite choices of `a` zero blocks, `b` disjoint singleton blocks, and one of
two endpoints in each singleton block. -/
abbrev BlockStateChoice (I : Type) [Fintype I] [DecidableEq I] (a b : Nat) :=
  Sigma fun Z : (Finset.univ : Finset I).powersetCard a =>
    Sigma fun S : ((Finset.univ : Finset I) \ Z.1).powersetCard b => (S.1 → Fin 2)

namespace BlockStateChoice

variable {I : Type} [Fintype I] [DecidableEq I] {a b : Nat}

/-- The selected zero blocks of a block-state choice. -/
def zeroBlocks (x : BlockStateChoice I a b) : Finset I := x.1.1

/-- The selected singleton blocks of a block-state choice. -/
def singletonBlocks (x : BlockStateChoice I a b) : Finset I := x.2.1.1

/-- Blocks not selected as zero or singleton blocks; these are the implicit
full blocks of the state. -/
def fullBlocks (x : BlockStateChoice I a b) : Finset I :=
  Finset.univ \ (zeroBlocks x ∪ singletonBlocks x)

@[simp] theorem zeroBlocks_card (x : BlockStateChoice I a b) :
    (zeroBlocks x).card = a :=
  (Finset.mem_powersetCard.mp x.1.2).2

@[simp] theorem singletonBlocks_card (x : BlockStateChoice I a b) :
    (singletonBlocks x).card = b :=
  (Finset.mem_powersetCard.mp x.2.1.2).2

theorem zeroBlocks_disjoint_singletonBlocks (x : BlockStateChoice I a b) :
    Disjoint (zeroBlocks x) (singletonBlocks x) := by
  rw [Finset.disjoint_left]
  intro i hiZ hiS
  have hiComp := (Finset.mem_powersetCard.mp x.2.1.2).1 hiS
  exact (Finset.mem_sdiff.mp hiComp).2 hiZ

@[simp] theorem mem_fullBlocks_iff (x : BlockStateChoice I a b) (i : I) :
    i ∈ fullBlocks x ↔ i ∉ zeroBlocks x ∧ i ∉ singletonBlocks x := by
  simp [fullBlocks]

end BlockStateChoice

/-- Cardinality of the finite block-state encoder. -/
theorem card_BlockStateChoice
    (I : Type) [Fintype I] [DecidableEq I] (a b : Nat) :
    Fintype.card (BlockStateChoice I a b) =
      (Fintype.card I).choose a * (Fintype.card I - a).choose b * 2 ^ b := by
  classical
  have hZ (Z : (Finset.univ : Finset I).powersetCard a) : Z.1.card = a :=
    (Finset.mem_powersetCard.mp Z.2).2
  have hS (Z : (Finset.univ : Finset I).powersetCard a)
      (S : ((Finset.univ : Finset I) \ Z.1).powersetCard b) : S.1.card = b :=
    (Finset.mem_powersetCard.mp S.2).2
  have hInner (Z : (Finset.univ : Finset I).powersetCard a) :
      Fintype.card (((Finset.univ : Finset I) \ Z.1).powersetCard b) =
        (Fintype.card I - a).choose b := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), hZ, Finset.card_univ]
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  have hPow (Z : (Finset.univ : Finset I).powersetCard a)
      (S : ((Finset.univ : Finset I) \ Z.1).powersetCard b) :
      2 ^ Fintype.card S.1 = 2 ^ b := by rw [Fintype.card_coe, hS]
  simp_rw [hPow]
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, hInner]
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  ring

/-! ## Actual rows as finite block-state choices -/

/-- The canonical two-endpoint numbering on each actual minimal block. -/
noncomputable def minimalBlockEndpointEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (C : MinimalBlockIndex G himp) :
    C.1 ≃ Fin 2 := by
  classical
  letI : Fintype C.1 := Fintype.ofFinite C.1
  apply Fintype.equivFinOfCardEq
  calc
    Fintype.card C.1 = C.1.toFinset.card := (Set.toFinset_card C.1).symm
    _ = C.1.ncard := (Set.ncard_eq_toFinset_card C.1).symm
    _ = 2 := minimalBlockIndex_ncard_eq G himp h2 C

/-- Every coordinate is covered by an actual minimal block. -/
theorem exists_minimalBlock_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (i : Fin n) :
    ∃ C ∈ blockOrbit G (minimalBlock G himp), i ∈ C := by
  have hi : i ∈ ⋃ C ∈ blockOrbit G (minimalBlock G himp), C := by
    rw [(minimalBlockOrbit_partition G himp).1]
    trivial
  simp only [Set.mem_iUnion] at hi
  rcases hi with ⟨C, hC, hiC⟩
  exact ⟨C, hC, hiC⟩

/-- The unique block of the minimal-block partition containing a coordinate. -/
noncomputable def minimalBlockOf
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (i : Fin n) :
    MinimalBlockIndex G himp := by
  classical
  have hi := exists_minimalBlock_mem G himp i
  exact ⟨Classical.choose hi, (Classical.choose_spec hi).1⟩

@[simp] theorem mem_minimalBlockOf
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (i : Fin n) :
    i ∈ (minimalBlockOf G himp i).1 := by
  classical
  unfold minimalBlockOf
  dsimp only
  exact (Classical.choose_spec (exists_minimalBlock_mem G himp i)).2

/-- A coordinate belongs to no indexed block other than its chosen block. -/
theorem minimalBlockOf_eq_of_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (i : Fin n) (C : MinimalBlockIndex G himp) (hiC : i ∈ C.1) :
    minimalBlockOf G himp i = C := by
  by_contra hne
  have hd := (minimalBlockOrbit_partition G himp).2
    (minimalBlockOf G himp i).1 (minimalBlockOf G himp i).2 C.1 C.2
    (fun h => hne (Subtype.ext h))
  exact Set.disjoint_left.1 hd (mem_minimalBlockOf G himp i) hiC

/-- The true endpoints of a row, viewed inside one indexed block. -/
noncomputable def trueEndpointsInBlock
    (x : BoolSeq n) (C : Set (Fin n)) : Set C :=
  {i | x i.1 = true}

@[simp] theorem ncard_trueEndpointsInBlock
    (x : BoolSeq n) (C : Set (Fin n)) :
    (trueEndpointsInBlock x C).ncard = onesInBlock x C := by
  classical
  unfold trueEndpointsInBlock onesInBlock
  apply Set.ncard_congr (fun i _ => i.1)
  · simp
  · intro i j _ _ hij
    exact Subtype.ext hij
  · intro i hi
    exact ⟨⟨i, hi.1⟩, by simpa using hi.2, rfl⟩

/-- The unique true endpoint of a singleton block. -/
noncomputable def singletonEndpoint
    (x : BoolSeq n) (C : Set (Fin n)) (hC : onesInBlock x C = 1) : C := by
  classical
  have hcard : (trueEndpointsInBlock x C).ncard = 1 := by
    rw [ncard_trueEndpointsInBlock, hC]
  exact Classical.choose (Set.ncard_eq_one.mp hcard)

@[simp] theorem singletonEndpoint_true
    (x : BoolSeq n) (C : Set (Fin n)) (hC : onesInBlock x C = 1) :
    x (singletonEndpoint x C hC).1 = true := by
  classical
  have hs := Classical.choose_spec (Set.ncard_eq_one.mp
    (show (trueEndpointsInBlock x C).ncard = 1 by rw [ncard_trueEndpointsInBlock, hC]))
  have : singletonEndpoint x C hC ∈ trueEndpointsInBlock x C := by
    rw [hs]
    exact Set.mem_singleton _
  exact this

/-- In a singleton block, every true endpoint is the selected endpoint. -/
theorem eq_singletonEndpoint_of_true
    (x : BoolSeq n) (C : Set (Fin n)) (hC : onesInBlock x C = 1)
    (i : C) (hi : x i.1 = true) : i = singletonEndpoint x C hC := by
  classical
  have hs := Classical.choose_spec (Set.ncard_eq_one.mp
    (show (trueEndpointsInBlock x C).ncard = 1 by rw [ncard_trueEndpointsInBlock, hC]))
  have hi' : i ∈ trueEndpointsInBlock x C := hi
  rw [hs] at hi'
  exact hi'

/-- The profile count of a block class agrees with the corresponding filter of
`MinimalBlockIndex`. -/
theorem card_filter_onesInBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (x : BoolSeq n) (k : Nat) :
    (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = k).card =
      Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧
        onesInBlock x C = k} := by
  classical
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun C _ => C.1)
  · simp
  · intro C D _ _ h
    exact Subtype.ext h
  · intro C hC
    refine ⟨⟨C, hC.1⟩, ?_, rfl⟩
    simp [hC.2]

/-- Decode a finite block state into a Boolean row on the original coordinates. -/
noncomputable def decodeBlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) {a b : Nat}
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b) : BoolSeq n := by
  classical
  intro i
  let C := minimalBlockOf G himp i
  if C ∈ BlockStateChoice.zeroBlocks q then
    exact false
  else if hS : C ∈ BlockStateChoice.singletonBlocks q then
    exact decide (minimalBlockEndpointEquiv G himp h2 C
      ⟨i, mem_minimalBlockOf G himp i⟩ = q.2.2 ⟨C, hS⟩)
  else
    exact true

@[simp] theorem decodeBlockState_eq_false_of_mem_zeroBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) {a b : Nat}
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp) (hC : C ∈ BlockStateChoice.zeroBlocks q)
    (i : Fin n) (hi : i ∈ C.1) :
    decodeBlockState G himp h2 q i = false := by
  classical
  simp [decodeBlockState, minimalBlockOf_eq_of_mem G himp i C hi, hC]

@[simp] theorem decodeBlockState_eq_true_iff_of_mem_singletonBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) {a b : Nat}
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp)
    (hC : C ∈ BlockStateChoice.singletonBlocks q)
    (i : Fin n) (hi : i ∈ C.1) :
    decodeBlockState G himp h2 q i = true ↔
      minimalBlockEndpointEquiv G himp h2 C ⟨i, hi⟩ = q.2.2 ⟨C, hC⟩ := by
  classical
  have hnZ : C ∉ BlockStateChoice.zeroBlocks q := by
    intro hZ
    exact Finset.disjoint_left.1
      (BlockStateChoice.zeroBlocks_disjoint_singletonBlocks q) hZ hC
  have heq : minimalBlockOf G himp i = C :=
    minimalBlockOf_eq_of_mem G himp i C hi
  subst C
  simp [decodeBlockState, hnZ, hC]

@[simp] theorem decodeBlockState_eq_true_of_mem_fullBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) {a b : Nat}
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp) (hC : C ∈ BlockStateChoice.fullBlocks q)
    (i : Fin n) (hi : i ∈ C.1) :
    decodeBlockState G himp h2 q i = true := by
  classical
  have hmem := (BlockStateChoice.mem_fullBlocks_iff q C).mp hC
  simp [decodeBlockState, minimalBlockOf_eq_of_mem G himp i C hi, hmem.1, hmem.2]

@[simp] theorem onesInBlock_decodeBlockState_of_mem_zeroBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) {a b : Nat}
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp) (hC : C ∈ BlockStateChoice.zeroBlocks q) :
    onesInBlock (decodeBlockState G himp h2 q) C.1 = 0 := by
  classical
  rw [← ncard_trueEndpointsInBlock, Set.ncard_eq_zero]
  ext i
  simp only [Set.mem_empty_iff_false, iff_false, trueEndpointsInBlock]
  intro htrue
  have hfalse := decodeBlockState_eq_false_of_mem_zeroBlocks
    G himp h2 q C hC i.1 i.2
  exact Bool.noConfusion (hfalse.symm.trans htrue)

@[simp] theorem onesInBlock_decodeBlockState_of_mem_singletonBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) {a b : Nat}
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp)
    (hC : C ∈ BlockStateChoice.singletonBlocks q) :
    onesInBlock (decodeBlockState G himp h2 q) C.1 = 1 := by
  classical
  rw [← ncard_trueEndpointsInBlock, Set.ncard_eq_one]
  let j : C.1 := (minimalBlockEndpointEquiv G himp h2 C).symm (q.2.2 ⟨C, hC⟩)
  refine ⟨j, Set.ext ?_⟩
  intro i
  rw [Set.mem_singleton_iff]
  change decodeBlockState G himp h2 q i.1 = true ↔ i = j
  rw [decodeBlockState_eq_true_iff_of_mem_singletonBlocks G himp h2 q C hC i.1 i.2]
  constructor
  · intro h
    apply (minimalBlockEndpointEquiv G himp h2 C).injective
    simpa [j] using h
  · rintro rfl
    simp [j]

@[simp] theorem onesInBlock_decodeBlockState_of_mem_fullBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) {a b : Nat}
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp) (hC : C ∈ BlockStateChoice.fullBlocks q) :
    onesInBlock (decodeBlockState G himp h2 q) C.1 = 2 := by
  classical
  rw [← ncard_trueEndpointsInBlock]
  have hall : trueEndpointsInBlock (decodeBlockState G himp h2 q) C.1 = Set.univ := by
    ext i
    simp only [Set.mem_univ, iff_true, trueEndpointsInBlock]
    exact decodeBlockState_eq_true_of_mem_fullBlocks G himp h2 q C hC i.1 i.2
  rw [hall]
  calc
    Set.univ.ncard = C.1.ncard := by
      apply Set.ncard_congr (fun i _ => i.1)
      · simp
      · intro i j _ _ hij
        exact Subtype.ext hij
      · intro i hi
        exact ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
    _ = 2 := minimalBlockIndex_ncard_eq G himp h2 C

/-- Decoding a state has exactly its advertised zero/singleton/full profile. -/
theorem decodeBlockState_mem_Profile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b) :
    decodeBlockState G himp h2 q ∈ Profile G himp a b c := by
  classical
  let x := decodeBlockState G himp h2 q
  have hzero : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = 0) = BlockStateChoice.zeroBlocks q := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcount
      by_contra hnZ
      by_cases hS : C ∈ BlockStateChoice.singletonBlocks q
      · have := onesInBlock_decodeBlockState_of_mem_singletonBlocks G himp h2 q C hS
        simp [x, hcount] at this
      · have hF : C ∈ BlockStateChoice.fullBlocks q :=
          (BlockStateChoice.mem_fullBlocks_iff q C).2 ⟨hnZ, hS⟩
        have := onesInBlock_decodeBlockState_of_mem_fullBlocks G himp h2 q C hF
        simp [x, hcount] at this
    · intro hZ
      exact onesInBlock_decodeBlockState_of_mem_zeroBlocks G himp h2 q C hZ
  have hsingle : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = 1) = BlockStateChoice.singletonBlocks q := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcount
      by_contra hnS
      by_cases hZ : C ∈ BlockStateChoice.zeroBlocks q
      · have := onesInBlock_decodeBlockState_of_mem_zeroBlocks G himp h2 q C hZ
        simp [x, hcount] at this
      · have hF : C ∈ BlockStateChoice.fullBlocks q :=
          (BlockStateChoice.mem_fullBlocks_iff q C).2 ⟨hZ, hnS⟩
        have := onesInBlock_decodeBlockState_of_mem_fullBlocks G himp h2 q C hF
        simp [x, hcount] at this
    · intro hS
      exact onesInBlock_decodeBlockState_of_mem_singletonBlocks G himp h2 q C hS
  have hfull : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = 2) = BlockStateChoice.fullBlocks q := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcount
      by_contra hnF
      by_cases hZ : C ∈ BlockStateChoice.zeroBlocks q
      · have := onesInBlock_decodeBlockState_of_mem_zeroBlocks G himp h2 q C hZ
        simp [x, hcount] at this
      · have hS : C ∈ BlockStateChoice.singletonBlocks q := by
          by_contra hnS
          exact hnF ((BlockStateChoice.mem_fullBlocks_iff q C).2 ⟨hZ, hnS⟩)
        have := onesInBlock_decodeBlockState_of_mem_singletonBlocks G himp h2 q C hS
        simp [x, hcount] at this
    · intro hF
      exact onesInBlock_decodeBlockState_of_mem_fullBlocks G himp h2 q C hF
  have hfullcard : (BlockStateChoice.fullBlocks q).card = c := by
    have hdisj := BlockStateChoice.zeroBlocks_disjoint_singletonBlocks q
    have hcardI : Fintype.card (MinimalBlockIndex G himp) = blockCount G himp := rfl
    rw [BlockStateChoice.fullBlocks, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj,
      BlockStateChoice.zeroBlocks_card, BlockStateChoice.singletonBlocks_card,
      Finset.card_univ, hcardI]
    omega
  rw [mem_Profile_iff]
  constructor
  · rw [← card_filter_onesInBlock G himp x 0, hzero]
    exact BlockStateChoice.zeroBlocks_card q
  constructor
  · rw [← card_filter_onesInBlock G himp x 1, hsingle]
    exact BlockStateChoice.singletonBlocks_card q
  · rw [← card_filter_onesInBlock G himp x 2, hfull]
    exact hfullcard

/-- The number of true endpoints in a two-point indexed block is at most two. -/
theorem onesInBlock_le_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (x : BoolSeq n)
    (C : MinimalBlockIndex G himp) : onesInBlock x C.1 ≤ 2 := by
  unfold onesInBlock
  calc
    Set.ncard {i | i ∈ C.1 ∧ x i = true} ≤ C.1.ncard :=
      Set.ncard_le_ncard (by intro i hi; exact hi.1)
    _ = 2 := minimalBlockIndex_ncard_eq G himp h2 C

/-- Count zero forces every endpoint in the block to be false. -/
theorem eq_false_of_onesInBlock_eq_zero
    (x : BoolSeq n) (C : Set (Fin n)) (hC : onesInBlock x C = 0)
    (i : Fin n) (hi : i ∈ C) : x i = false := by
  cases hxi : x i with
  | false => rfl
  | true =>
      have hmem : i ∈ {j | j ∈ C ∧ x j = true} := ⟨hi, hxi⟩
      unfold onesInBlock at hC
      rw [Set.ncard_eq_zero] at hC
      have hempty : {j | j ∈ C ∧ x j = true} = ∅ := hC
      rw [hempty] at hmem
      exact hmem.elim

/-- Count two in a two-point block forces every endpoint to be true. -/
theorem eq_true_of_onesInBlock_eq_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (x : BoolSeq n)
    (C : MinimalBlockIndex G himp) (hC : onesInBlock x C.1 = 2)
    (i : Fin n) (hi : i ∈ C.1) : x i = true := by
  classical
  have hcard : (trueEndpointsInBlock x C.1).ncard = 2 := by
    rw [ncard_trueEndpointsInBlock, hC]
  have hUcard : (Set.univ : Set C.1).ncard = 2 := by
    calc
      (Set.univ : Set C.1).ncard = C.1.ncard := by
        apply Set.ncard_congr (fun j _ => j.1)
        · simp
        · intro j k _ _ hjk
          exact Subtype.ext hjk
        · intro j hj
          exact ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩
      _ = 2 := minimalBlockIndex_ncard_eq G himp h2 C
  have hall : trueEndpointsInBlock x C.1 = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by omega)
  have : (⟨i, hi⟩ : C.1) ∈ trueEndpointsInBlock x C.1 := by
    rw [hall]
    trivial
  exact this

/-- Encode an actual profile row by its zero blocks, singleton blocks, and the
canonical number of the unique true endpoint in each singleton block. -/
noncomputable def encodeBlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ Profile G himp a b c}) :
    BlockStateChoice (MinimalBlockIndex G himp) a b := by
  classical
  let Z : Finset (MinimalBlockIndex G himp) :=
    Finset.univ.filter fun C => onesInBlock x.1 C.1 = 0
  have hZcard : Z.card = a := by
    rw [card_filter_onesInBlock G himp x.1 0]
    exact x.2.1
  let Z' : (Finset.univ : Finset (MinimalBlockIndex G himp)).powersetCard a :=
    ⟨Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hZcard⟩⟩
  let S : Finset (MinimalBlockIndex G himp) :=
    Finset.univ.filter fun C => onesInBlock x.1 C.1 = 1
  have hScard : S.card = b := by
    rw [card_filter_onesInBlock G himp x.1 1]
    exact x.2.2.1
  have hSsub : S ⊆ (Finset.univ : Finset (MinimalBlockIndex G himp)) \ Z := by
    intro C hCS
    have hC1 : onesInBlock x.1 C.1 = 1 := (Finset.mem_filter.mp hCS).2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hCZ
    have hC0 : onesInBlock x.1 C.1 = 0 := (Finset.mem_filter.mp hCZ).2
    omega
  let S' : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ Z').powersetCard b :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨Z', S', ?_⟩
  intro C
  have hC1 : onesInBlock x.1 C.1.1 = 1 := by
    exact (Finset.mem_filter.mp C.2).2
  exact minimalBlockEndpointEquiv G himp h2 C.1
    (singletonEndpoint x.1 C.1.1 hC1)

@[simp] theorem zeroBlocks_encodeBlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ Profile G himp a b c}) :
    BlockStateChoice.zeroBlocks (encodeBlockState G himp h2 a b c x) =
      Finset.univ.filter fun C => onesInBlock x.1 C.1 = 0 := by
  rfl

@[simp] theorem singletonBlocks_encodeBlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ Profile G himp a b c}) :
    BlockStateChoice.singletonBlocks (encodeBlockState G himp h2 a b c x) =
      Finset.univ.filter fun C => onesInBlock x.1 C.1 = 1 := by
  rfl

@[simp] theorem endpointChoice_encodeBlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ Profile G himp a b c})
    (C : MinimalBlockIndex G himp)
    (hC : C ∈ BlockStateChoice.singletonBlocks
      (encodeBlockState G himp h2 a b c x)) :
    (encodeBlockState G himp h2 a b c x).2.2 ⟨C, hC⟩ =
      minimalBlockEndpointEquiv G himp h2 C
        (singletonEndpoint x.1 C.1 (by
          simpa using hC)) := by
  rfl

/-- Decoding the state extracted from an actual row recovers that row on every
original coordinate. -/
theorem decode_encodeBlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ Profile G himp a b c}) :
    decodeBlockState G himp h2 (encodeBlockState G himp h2 a b c x) = x.1 := by
  classical
  funext i
  let C := minimalBlockOf G himp i
  have hi : i ∈ C.1 := mem_minimalBlockOf G himp i
  have hle : onesInBlock x.1 C.1 ≤ 2 := onesInBlock_le_two G himp h2 x.1 C
  by_cases h0 : onesInBlock x.1 C.1 = 0
  · have hZ : C ∈ BlockStateChoice.zeroBlocks
        (encodeBlockState G himp h2 a b c x) := by
      simp [h0]
    rw [decodeBlockState_eq_false_of_mem_zeroBlocks G himp h2 _ C hZ i hi]
    exact (eq_false_of_onesInBlock_eq_zero x.1 C.1 h0 i hi).symm
  by_cases h1 : onesInBlock x.1 C.1 = 1
  · have hS : C ∈ BlockStateChoice.singletonBlocks
        (encodeBlockState G himp h2 a b c x) := by
      simp [h1]
    apply Bool.eq_iff_iff.mpr
    rw [decodeBlockState_eq_true_iff_of_mem_singletonBlocks G himp h2 _ C hS i hi]
    rw [endpointChoice_encodeBlockState G himp h2 a b c x C hS]
    constructor
    · intro heq
      have hiend : (⟨i, hi⟩ : C.1) = singletonEndpoint x.1 C.1 h1 :=
        (minimalBlockEndpointEquiv G himp h2 C).injective heq
      have hval : i = (singletonEndpoint x.1 C.1 h1).1 :=
        congrArg Subtype.val hiend
      rw [hval]
      exact singletonEndpoint_true x.1 C.1 h1
    · intro htrue
      exact congrArg (minimalBlockEndpointEquiv G himp h2 C)
        (eq_singletonEndpoint_of_true x.1 C.1 h1 ⟨i, hi⟩ htrue)
  · have hcount : onesInBlock x.1 C.1 = 2 := by omega
    have hF : C ∈ BlockStateChoice.fullBlocks
        (encodeBlockState G himp h2 a b c x) := by
      rw [BlockStateChoice.mem_fullBlocks_iff]
      simp [h0, h1]
    rw [decodeBlockState_eq_true_of_mem_fullBlocks G himp h2 _ C hF i hi]
    exact (eq_true_of_onesInBlock_eq_two G himp h2 x.1 C hcount i hi).symm

@[simp] theorem zeroBlocks_encode_decodeBlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b) :
    BlockStateChoice.zeroBlocks (encodeBlockState G himp h2 a b c
      ⟨decodeBlockState G himp h2 q,
        decodeBlockState_mem_Profile G himp h2 a b c hsplit q⟩) =
      BlockStateChoice.zeroBlocks q := by
  classical
  ext C
  simp only [zeroBlocks_encodeBlockState, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hcount
    by_contra hnZ
    by_cases hS : C ∈ BlockStateChoice.singletonBlocks q
    · have := onesInBlock_decodeBlockState_of_mem_singletonBlocks G himp h2 q C hS
      omega
    · have hF : C ∈ BlockStateChoice.fullBlocks q :=
        (BlockStateChoice.mem_fullBlocks_iff q C).2 ⟨hnZ, hS⟩
      have := onesInBlock_decodeBlockState_of_mem_fullBlocks G himp h2 q C hF
      omega
  · exact onesInBlock_decodeBlockState_of_mem_zeroBlocks G himp h2 q C

@[simp] theorem singletonBlocks_encode_decodeBlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b) :
    BlockStateChoice.singletonBlocks (encodeBlockState G himp h2 a b c
      ⟨decodeBlockState G himp h2 q,
        decodeBlockState_mem_Profile G himp h2 a b c hsplit q⟩) =
      BlockStateChoice.singletonBlocks q := by
  classical
  ext C
  simp only [singletonBlocks_encodeBlockState, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hcount
    by_contra hnS
    by_cases hZ : C ∈ BlockStateChoice.zeroBlocks q
    · have := onesInBlock_decodeBlockState_of_mem_zeroBlocks G himp h2 q C hZ
      omega
    · have hF : C ∈ BlockStateChoice.fullBlocks q :=
        (BlockStateChoice.mem_fullBlocks_iff q C).2 ⟨hZ, hnS⟩
      have := onesInBlock_decodeBlockState_of_mem_fullBlocks G himp h2 q C hF
      omega
  · exact onesInBlock_decodeBlockState_of_mem_singletonBlocks G himp h2 q C

/-- Encoding a decoded state recovers all three finite choices. -/
theorem encode_decodeBlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (q : BlockStateChoice (MinimalBlockIndex G himp) a b) :
    encodeBlockState G himp h2 a b c
      ⟨decodeBlockState G himp h2 q,
        decodeBlockState_mem_Profile G himp h2 a b c hsplit q⟩ = q := by
  classical
  rcases q with ⟨Z, S, choice⟩
  let q : BlockStateChoice (MinimalBlockIndex G himp) a b := ⟨Z, S, choice⟩
  change encodeBlockState G himp h2 a b c
      ⟨decodeBlockState G himp h2 q,
        decodeBlockState_mem_Profile G himp h2 a b c hsplit q⟩ = q
  let x : {x : BoolSeq n // x ∈ Profile G himp a b c} :=
    ⟨decodeBlockState G himp h2 q,
      decodeBlockState_mem_Profile G himp h2 a b c hsplit q⟩
  have hZ : BlockStateChoice.zeroBlocks (encodeBlockState G himp h2 a b c x) =
      BlockStateChoice.zeroBlocks q :=
    zeroBlocks_encode_decodeBlockState G himp h2 a b c hsplit q
  have hS : BlockStateChoice.singletonBlocks (encodeBlockState G himp h2 a b c x) =
      BlockStateChoice.singletonBlocks q :=
    singletonBlocks_encode_decodeBlockState G himp h2 a b c hsplit q
  let e := encodeBlockState G himp h2 a b c x
  have hZ' : e.1 = q.1 := Subtype.ext hZ
  have hSe : e.2.1.1 = q.2.1.1 := by
    simpa [e] using hS
  have transport_outer_fst_val
      (Z Z' : (Finset.univ : Finset (MinimalBlockIndex G himp)).powersetCard a)
      (hz : Z = Z')
      (p : Sigma fun S : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ Z.1).powersetCard b =>
        (S.1 → Fin 2)) :
      (hz ▸ p).1.1 = p.1.1 := by
    subst Z'
    rfl
  have transport_choice_apply
      (Z Z' : (Finset.univ : Finset (MinimalBlockIndex G himp)).powersetCard a)
      (hz : Z = Z')
      (p : Sigma fun S : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ Z.1).powersetCard b =>
        (S.1 → Fin 2))
      (S' : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ Z'.1).powersetCard b)
      (hs : (hz ▸ p).1 = S') (C : MinimalBlockIndex G himp)
      (hC : C ∈ p.1.1) (hC' : C ∈ S'.1) :
      Eq.rec (motive := fun S _ => S.1 → Fin 2) (hz ▸ p).2 hs ⟨C, hC'⟩ =
        p.2 ⟨C, hC⟩ := by
    subst Z'
    simp at hs ⊢
    subst S'
    rfl
  apply Sigma.ext hZ'
  let r : Sigma fun S : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ q.1.1).powersetCard b =>
      (S.1 → Fin 2) := hZ' ▸ e.2
  have her : HEq e.2 r := by
    dsimp only [r]
    exact (eqRec_heq
      (φ := fun Z : (Finset.univ : Finset (MinimalBlockIndex G himp)).powersetCard a =>
        Sigma fun S : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ Z.1).powersetCard b =>
          (S.1 → Fin 2)) hZ' e.2).symm
  apply her.trans
  apply heq_of_eq
  have hS' : r.1 = q.2.1 := by
    apply Subtype.ext
    exact (transport_outer_fst_val e.1 q.1 hZ' e.2).trans hSe
  apply Sigma.ext hS'
  let t : q.2.1.1 → Fin 2 := hS' ▸ r.2
  have hert : HEq r.2 t := by
    dsimp only [t]
    exact (eqRec_heq (φ := fun S : ((Finset.univ : Finset
      (MinimalBlockIndex G himp)) \ q.1.1).powersetCard b => (S.1 → Fin 2))
      hS' r.2).symm
  apply hert.trans
  apply heq_of_eq
  funext C
  dsimp only [t, r]
  rw [transport_choice_apply e.1 q.1 hZ' e.2 q.2.1 hS' C.1
    (by rw [hSe]; exact C.2) C.2]
  dsimp only [e]
  apply (minimalBlockEndpointEquiv G himp h2 C.1).symm.injective
  rw [endpointChoice_encodeBlockState]
  simp only [Equiv.symm_apply_apply]
  symm
  apply eq_singletonEndpoint_of_true
  exact decodeBlockState_eq_true_iff_of_mem_singletonBlocks
    G himp h2 q C.1 C.2
      ((minimalBlockEndpointEquiv G himp h2 C.1).symm (q.2.2 C)).1
      ((minimalBlockEndpointEquiv G himp h2 C.1).symm (q.2.2 C)).2 |>.2 (by simp)

/-- The concrete equivalence between actual profile rows and finite block-state
choices. -/
noncomputable def profileEquivBlockStateChoice
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) :
    {x : BoolSeq n // x ∈ Profile G himp a b c} ≃
      BlockStateChoice (MinimalBlockIndex G himp) a b where
  toFun := encodeBlockState G himp h2 a b c
  invFun := fun q => ⟨decodeBlockState G himp h2 q,
    decodeBlockState_mem_Profile G himp h2 a b c hsplit q⟩
  left_inv := fun x => Subtype.ext (decode_encodeBlockState G himp h2 a b c x)
  right_inv := encode_decodeBlockState G himp h2 a b c hsplit

/-- Parity of a row on one actual block of the original action. -/
noncomputable def blockParity (x : BoolSeq n) (B : Set (Fin n)) : Bool := by
  classical
  exact decide (Odd ((Finset.univ.filter fun i => i ∈ B ∧ x i).card))

/-- The concrete parity profile indexed by all translates of the minimal block. -/
noncomputable def parityProfile (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (x : BoolSeq n) : MinimalBlockIndex G himp → Bool :=
  fun b => blockParity x b.1

/-- A row fibre is an actual set of Boolean rows on `Fin n`, not an abstract
packet or a replacement action. -/
noncomputable def parityRowFiber (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (p : MinimalBlockIndex G himp → Bool) : Set (BoolSeq n) :=
  {x | parityProfile G himp x = p}

@[simp] theorem mem_parityRowFiber_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (p : MinimalBlockIndex G himp → Bool) (x : BoolSeq n) :
    x ∈ parityRowFiber G himp p ↔ parityProfile G himp x = p := Iff.rfl

/-- A nonconstant Boolean row is genuinely moved in every transitive action.
This is the motion fact needed by a block profile containing a singleton block. -/
theorem exists_mover_of_transitive_of_values
    (G : Subgroup (Equiv.Perm (Fin n))) (htrans : TransitiveOn G)
    (x : BoolSeq n) {i j : Fin n} (hi : x i = false) (hj : x j = true) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  obtain ⟨σ, hσG, hσij⟩ := htrans i j
  have hmove : x.rightAct σ ≠ x := by
    intro h
    have hAt := congrFun h i
    simp only [BoolSeq.rightAct_apply, hσij, hj, hi] at hAt
    exact Bool.noConfusion hAt
  exact ⟨σ, hσG, fun hσ => hmove (by rw [hσ, rightAct_one_perm]), hmove⟩

/-- Extensional form: every row which takes both Boolean values is moved by a
nonidentity element of the transitive group. -/
theorem exists_mover_of_transitive_of_nonconstant
    (G : Subgroup (Equiv.Perm (Fin n))) (htrans : TransitiveOn G)
    (x : BoolSeq n) (hx0 : ∃ i, x i = false) (hx1 : ∃ j, x j = true) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  obtain ⟨i, hi⟩ := hx0
  obtain ⟨j, hj⟩ := hx1
  exact exists_mover_of_transitive_of_values G htrans x hi hj

/-! ## An actual control producer from the exact FPF base -/

/-- All endpoints of concrete equivariance failures of the old exact table.
Unlike a packet assumption, this set is defined directly from `base` on
`BoolSeq n`. -/
def exactBaseControl (G : Subgroup (Equiv.Perm (Fin n)))
    (base : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {y | ∃ σ : Equiv.Perm (Fin n), σ ∉ G ∧ ∃ x : BoolSeq n,
    base (x.rightAct σ) ≠ (base x).rightAct σ ∧
      (y = x ∨ y = x.rightAct σ)}

/-- Exact symmetry itself produces a genuine `BreaksOutside` control family;
both endpoints are retained by construction. -/
theorem exactBaseControl_breaksOutside
    (G : Subgroup (Equiv.Perm (Fin n))) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) :
    BreaksOutside G base (exactBaseControl G base) := by
  intro σ hσ
  have hnot : σ ∉ Sym base := by simpa [hexact]
  have hnot' : ¬ ∀ x, base (x.rightAct σ) = (base x).rightAct σ := hnot
  push_neg at hnot'
  obtain ⟨x, hx⟩ := hnot'
  refine ⟨x, ?_, ?_, hx⟩
  · exact ⟨σ, hσ, x, hx, Or.inl rfl⟩
  · exact ⟨σ, hσ, x, hx, Or.inr rfl⟩

/-- Once concrete profile thinning has selected a row whose orbit avoids the
control above, the actual `ImprimitiveCompilerPieces` are built and compiled;
there is no additional producer, packet, or compiler parameter. -/
theorem compile_of_d2_profile_avoids_exact_control
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) (x : BoolSeq n)
    (hx0 : ∃ i, x i = false) (hx1 : ∃ i, x i = true)
    (hdisj : Disjoint (exactBaseControl G base) (rowOrbit G x)) :
    NoNoRepresentable G := by
  have _hblocks := minimalBlockIndex_ncard_eq G himp h2
  obtain ⟨ρ, hρG, _, hρmove⟩ :=
    exists_mover_of_transitive_of_nonconstant G himp.1 x hx0 hx1
  exact noNoRepresentable_of_imprimitive_orbit_pieces G base x ρ
    (exactBaseControl G base) hρG hρmove hexact hfpf hdisj
    (exactBaseControl_breaksOutside G base hexact)

/-- Numerical external-profile count from the verified two-point-block
calculation, for an even number `s = 2r` of blocks. -/
def evenExternalProfileCount (r : Nat) : Nat := 3 * r * (r - 1) / 2

/-- Numerical external-profile count for an odd number `s = 2r+1` of blocks. -/
def oddExternalProfileCount (r : Nat) : Nat := (3 * r * r - r) / 2

/-- For at least eighteen blocks, the even two-point-block external profiles
strictly outnumber the `4s-3` control budget. -/
theorem even_external_profile_excess {r : Nat} (hr : 9 ≤ r) :
    4 * (2 * r) - 3 < evenExternalProfileCount r := by
  unfold evenExternalProfileCount
  rw [Nat.lt_div_iff_mul_lt (by decide)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  norm_num at *
  have hbudget : 4 * (2 * (9 + k)) - 3 = 69 + 8 * k := by omega
  have hexpand : 3 * (9 + k) * (8 + k) = 216 + 51 * k + 3 * k * k := by ring
  have hsub : 216 + 51 * k + 3 * k * k - 1 = 215 + 51 * k + 3 * k * k := by omega
  rw [hbudget] at *
  rw [hexpand] at *
  rw [hsub] at *
  nlinarith

/-- For at least nineteen blocks, the odd two-point-block external profiles
strictly outnumber the `4s-3` control budget. -/
theorem odd_external_profile_excess {r : Nat} (hr : 9 ≤ r) :
    4 * (2 * r + 1) - 3 < oddExternalProfileCount r := by
  unfold oddExternalProfileCount
  rw [Nat.lt_div_iff_mul_lt (by decide)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  norm_num at *
  have hbudget : 4 * (2 * (9 + k) + 1) - 3 = 73 + 8 * k := by omega
  have hexpand : 3 * (9 + k) * (9 + k) = 243 + 54 * k + 3 * k * k := by ring
  have hsub : 243 + 54 * k + 3 * k * k - (9 + k) - 1 =
      233 + 53 * k + 3 * k * k := by omega
  rw [hbudget] at *
  rw [hexpand] at *
  rw [hsub] at *
  nlinarith

/-! ## Obstruction to pair-incidence recognition

The proposed short route attempts to recover the two-point blocks from incidence
inside one `Profile`.  The first natural invariant is the number of profile rows
containing a given pair of points.  If the pair is one block, this count is

`(s-1)! / (a! b! (c-1)!) * 2^b`.

For points in two different blocks it is the sum of the full/full,
full/singleton, and singleton/singleton cases below.  The two counts differ by a
positive multinomial factor times `4*a*c - b*(b-1)`.  Consequently pair
incidence does *not* always recognize the block system, even with
`a,b,c ≥ 1`.  The first relevant frontier already contains the degenerate
profile `(a,b,c) = (3,9,6)` on eighteen blocks. -/

def sameBlockPairIncidenceCount (s a b c : Nat) : Nat :=
  (s - 1).factorial / (a.factorial * b.factorial * (c - 1).factorial) * 2 ^ b

def differentBlockPairIncidenceCount (s a b c : Nat) : Nat :=
  (s - 2).factorial / (a.factorial * b.factorial * (c - 2).factorial) * 2 ^ b +
  2 * ((s - 2).factorial /
    (a.factorial * (b - 1).factorial * (c - 1).factorial) * 2 ^ (b - 1)) +
  (s - 2).factorial / (a.factorial * (b - 2).factorial * c.factorial) * 2 ^ (b - 2)

/-- At the required eighteen-block frontier, the profile `(3,9,6)` gives
exactly the same pair-incidence count for block pairs and non-block pairs.
Thus the advertised unrestricted `a,c≥1`, `b≥1` pair-reconstruction argument
cannot prove profile recognizability. -/
theorem profile_3_9_6_pair_incidence_obstruction :
    sameBlockPairIncidenceCount 18 3 9 6 = 697016320 ∧
    differentBlockPairIncidenceCount 18 3 9 6 = 697016320 ∧
    4 * 3 * 6 = 9 * (9 - 1) := by
  norm_num [sameBlockPairIncidenceCount, differentBlockPairIncidenceCount,
    Nat.factorial]

/-! ## A uniform nondegenerate six-profile slice

The obstruction above is avoided by fixing the singleton-block count to one of
the following six values.  This section isolates the arithmetic part of that
argument.  In particular, it does not silently use integer subtraction: all
statements are over `Nat` and carry the positivity hypotheses needed for a
genuine profile split. -/

/-- The six singleton-block counts used at the eighteen-block frontier. -/
def recognizableSingletonCounts : Finset Nat := {1, 2, 3, 6, 7, 10}

@[simp] theorem mem_recognizableSingletonCounts_iff (b : Nat) :
    b ∈ recognizableSingletonCounts ↔
      b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ b = 7 ∨ b = 10 := by
  simp [recognizableSingletonCounts]

/-- Every positive `(a,c)` split belonging to the explicit six-`b` slice is
away from the pair-incidence degeneracy `4ac=b(b-1)`. -/
theorem recognizableSingletonCounts_nondegenerate
    {a b c : Nat} (ha : 0 < a) (hc : 0 < c)
    (hb : b ∈ recognizableSingletonCounts) :
    4 * a * c ≠ b * (b - 1) := by
  rw [mem_recognizableSingletonCounts_iff] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · intro h
    have hp : 0 < 4 * a * c := by positivity
    norm_num at h
    omega
  all_goals
    intro h
    have hm := congrArg (fun z : Nat => z % 4) h
    norm_num [Nat.mul_mod] at hm

/-- Number of positive splits `a+c=s-b` for the six displayed values of `b`.
Writing the sum out explicitly keeps this numerical lemma independent of any
later encoding of profile families. -/
def recognizableProfileCount (s : Nat) : Nat :=
  (s - 1 - 1) + (s - 2 - 1) + (s - 3 - 1) +
    (s - 6 - 1) + (s - 7 - 1) + (s - 10 - 1)

/-- The explicit family has exactly `6s-35` members once all six positive-split
ranges are active. -/
theorem recognizableProfileCount_eq {s : Nat} (hs : 11 ≤ s) :
    recognizableProfileCount s = 6 * s - 35 := by
  unfold recognizableProfileCount
  omega

/-- At eighteen or more blocks the six-profile slice strictly exceeds the
Helfgott--Babai control budget `4s-3`. -/
theorem recognizableProfileCount_exceeds_control {s : Nat} (hs : 18 ≤ s) :
    4 * s - 3 < recognizableProfileCount s := by
  rw [recognizableProfileCount_eq (by omega)]
  omega

/-- Cancellation of the common positive multinomial factor reduces equality of
the two pair-incidence expressions precisely to the advertised obstruction.
The preceding factorial formulas supply this common factor after their standard
factorial cancellation. -/
theorem pairIncidence_common_factor_cancellation
    {k a b c : Nat} (hk : 0 < k) :
    k * (4 * a * c) = k * (b * (b - 1)) ↔
      4 * a * c = b * (b - 1) := by
  exact Nat.mul_left_cancel_iff hk

/-- Consequently all members of the explicit slice have unequal reduced
same-block and different-block pair-incidence counts. -/
theorem recognizable_pairIncidence_unequal
    {k a b c : Nat} (hk : 0 < k) (ha : 0 < a) (hc : 0 < c)
    (hb : b ∈ recognizableSingletonCounts) :
    k * (4 * a * c) ≠ k * (b * (b - 1)) := by
  intro h
  exact recognizableSingletonCounts_nondegenerate ha hc hb
    ((pairIncidence_common_factor_cancellation hk).mp h)

/-! ## Actual pair incidence and its functoriality

The numerical expressions above are useful only after they have been connected
to the rows of the concrete relation.  We therefore keep the incidence count
itself as a finite-ground `Set.ncard`.  The covariance lemma below is completely
independent of an enumeration of `BoolSeq n`: its proof is the explicit
bijection given by right action by the inverse permutation. -/

/-- Number of rows of `R` which contain both coordinate points `p` and `q`. -/
noncomputable def pairIncidenceCount (R : Set (BoolSeq n)) (p q : Fin n) : Nat :=
  Set.ncard {x | x ∈ R ∧ x p = true ∧ x q = true}

@[simp] theorem pairIncidenceCount_comm (R : Set (BoolSeq n)) (p q : Fin n) :
    pairIncidenceCount R p q = pairIncidenceCount R q p := by
  unfold pairIncidenceCount
  congr 1
  ext x
  aesop

/-- A setwise stabilizer preserves the actual co-occurrence count.  The map in
this `ncard_congr` proof is `x ↦ x • σ⁻¹`; thus the proof uses a finite
bijection, not native enumeration of Boolean rows. -/
theorem pairIncidenceCount_eq_of_mem_relationStabilizer
    (R : Set (BoolSeq n)) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ relationStabilizer R) (p q : Fin n) :
    pairIncidenceCount R (σ p) (σ q) = pairIncidenceCount R p q := by
  classical
  unfold pairIncidenceCount
  apply Set.ncard_congr (fun x _ => x.rightAct σ)
  · intro x hx
    have hstab : ∀ y : BoolSeq n, y.rightAct σ ∈ R ↔ y ∈ R := hσ
    refine ⟨(hstab x).2 hx.1, ?_, ?_⟩
    · exact hx.2.1
    · exact hx.2.2
  · intro x y hx hy hxy
    funext i
    have hi := congrFun hxy (σ⁻¹ i)
    simpa [BoolSeq.rightAct_apply] using hi
  · intro y hy
    refine ⟨y.rightAct σ⁻¹, ?_, ?_⟩
    · have hstab : ∀ z : BoolSeq n, z.rightAct σ ∈ R ↔ z ∈ R := hσ
      have hact : (y.rightAct σ⁻¹).rightAct σ = y := by
        funext i
        simp [BoolSeq.rightAct_apply]
      refine ⟨?_, ?_, ?_⟩
      · apply (hstab (y.rightAct σ⁻¹)).mp
        rw [hact]
        exact hy.1
      · simpa [BoolSeq.rightAct_apply] using hy.2.1
      · simpa [BoolSeq.rightAct_apply] using hy.2.2
    · funext i
      simp [BoolSeq.rightAct_apply]

/-- Two coordinate points lie in a common block of the selected actual block
orbit.  This is the relation that pair incidence is intended to reconstruct. -/
def sameMinimalBlock (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (p q : Fin n) : Prop :=
  ∃ C ∈ blockOrbit G (minimalBlock G himp), p ∈ C ∧ q ∈ C

/-- The concrete block-incidence relation detects the same-block predicate
literally.  No abstract replacement action is involved. -/
theorem exists_blockRelation_row_true_iff_sameMinimalBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (p q : Fin n) :
    (∃ x ∈ blockRelation G himp, x p = true ∧ x q = true) ↔
      sameMinimalBlock G himp p q := by
  constructor
  · rintro ⟨x, ⟨C, hC, rfl⟩, hp, hq⟩
    exact ⟨C, hC, (incidenceRow_apply_eq_true_iff C p).mp hp,
      (incidenceRow_apply_eq_true_iff C q).mp hq⟩
  · rintro ⟨C, hC, hp, hq⟩
    exact ⟨incidenceRow C, ⟨C, hC, rfl⟩,
      (incidenceRow_apply_eq_true_iff C p).2 hp,
      (incidenceRow_apply_eq_true_iff C q).2 hq⟩

/-- Right action on an incidence row is inverse image of its underlying set. -/
theorem incidenceRow_rightAct (C : Set (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (incidenceRow C).rightAct σ = incidenceRow ((⇑σ⁻¹) '' C) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [BoolSeq.rightAct_apply]

/-- For two-point blocks, any permutation preserving the concrete same-block
predicate sends inverse images of actual blocks to actual blocks. -/
theorem inv_image_mem_blockOrbit_of_preserves_sameMinimalBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ p q, sameMinimalBlock G himp (σ p) (σ q) ↔
      sameMinimalBlock G himp p q)
    (C : Set (Fin n)) (hC : C ∈ blockOrbit G (minimalBlock G himp)) :
    (⇑σ⁻¹) '' C ∈ blockOrbit G (minimalBlock G himp) := by
  classical
  have hC2 : C.ncard = 2 := minimalBlockIndex_ncard_eq G himp h2 ⟨C, hC⟩
  obtain ⟨p, q, hpq, rfl⟩ := Set.ncard_eq_two.mp hC2
  have hpqSame : sameMinimalBlock G himp p q :=
    ⟨{p, q}, hC, by simp, by simp⟩
  have hinvSame : sameMinimalBlock G himp (σ⁻¹ p) (σ⁻¹ q) := by
    apply (hσ (σ⁻¹ p) (σ⁻¹ q)).mp
    simpa using hpqSame
  obtain ⟨D, hD, hpD, hqD⟩ := hinvSame
  have hD2 : D.ncard = 2 := minimalBlockIndex_ncard_eq G himp h2 ⟨D, hD⟩
  have hsub : (⇑σ⁻¹) '' ({p, q} : Set (Fin n)) ⊆ D := by
    rintro z ⟨w, hw, rfl⟩
    rcases hw with (rfl | rfl)
    · exact hpD
    · exact hqD
  have himage2 : ((⇑σ⁻¹) '' ({p, q} : Set (Fin n))).ncard = 2 := by
    rw [Set.ncard_image_of_injective _ σ⁻¹.injective]
    exact Set.ncard_pair hpq
  have heq : (⇑σ⁻¹) '' ({p, q} : Set (Fin n)) = D :=
    Set.eq_of_subset_of_ncard_le hsub (by omega)
  rw [heq]
  exact hD

/-- In the two-point case, preservation of the reconstructed same-block
predicate is already membership in the full block-system stabilizer. -/
theorem mem_blockSystemStabilizer_of_preserves_sameMinimalBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ p q, sameMinimalBlock G himp (σ p) (σ q) ↔
      sameMinimalBlock G himp p q) :
    σ ∈ blockSystemStabilizer G himp := by
  classical
  change ∀ x : BoolSeq n, x.rightAct σ ∈ blockRelation G himp ↔
    x ∈ blockRelation G himp
  intro x
  constructor
  · rintro ⟨C, hC, hx⟩
    have hσinv : ∀ p q, sameMinimalBlock G himp (σ⁻¹ p) (σ⁻¹ q) ↔
        sameMinimalBlock G himp p q := by
      intro p q
      simpa using (hσ (σ⁻¹ p) (σ⁻¹ q)).symm
    have hpost := inv_image_mem_blockOrbit_of_preserves_sameMinimalBlock
      G himp h2 σ⁻¹ hσinv C hC
    refine ⟨(⇑(σ⁻¹)⁻¹) '' C, hpost, ?_⟩
    have hx' := congrArg (fun y => y.rightAct σ⁻¹) hx
    calc
      x = (incidenceRow C).rightAct σ⁻¹ := by
        funext i
        have hi := congrFun hx' i
        simpa [BoolSeq.rightAct_apply] using hi
      _ = incidenceRow ((⇑(σ⁻¹)⁻¹) '' C) := incidenceRow_rightAct C σ⁻¹
  · rintro ⟨C, hC, rfl⟩
    exact ⟨(⇑σ⁻¹) '' C,
      inv_image_mem_blockOrbit_of_preserves_sameMinimalBlock G himp h2 σ hσ C hC,
      incidenceRow_rightAct C σ⟩

@[refl] theorem sameMinimalBlock_refl
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (p : Fin n) :
    sameMinimalBlock G himp p p := by
  have hcover := (minimalBlockOrbit_partition G himp).1
  have hp : p ∈ ⋃ C ∈ blockOrbit G (minimalBlock G himp), C := by
    rw [hcover]
    trivial
  simp only [Set.mem_iUnion] at hp
  obtain ⟨C, hC, hpC⟩ := hp
  exact ⟨C, hC, hpC, hpC⟩

/-- Once an exact incidence computation identifies the same-block pairs, the
covariance equivalence above turns every profile stabilizer into a block-system
stabilizer.  This theorem isolates the stabilizer argument from the separate
finite multinomial count. -/
theorem relationStabilizer_le_blockSystemStabilizer_of_pairIncidence
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (R : Set (BoolSeq n)) (Nsame : Nat)
    (hrecognizes : ∀ p q, p ≠ q →
      (pairIncidenceCount R p q = Nsame ↔ sameMinimalBlock G himp p q)) :
    relationStabilizer R ≤ blockSystemStabilizer G himp := by
  intro σ hσ
  apply mem_blockSystemStabilizer_of_preserves_sameMinimalBlock G himp h2 σ
  intro p q
  by_cases hpq : p = q
  · subst q
    simp only [sameMinimalBlock_refl]
  · have hσpq : σ p ≠ σ q := fun h => hpq (σ.injective h)
    rw [← hrecognizes (σ p) (σ q) hσpq, ← hrecognizes p q hpq]
    rw [pairIncidenceCount_eq_of_mem_relationStabilizer R σ hσ p q]

end BooleanQ2.DanusTransitive

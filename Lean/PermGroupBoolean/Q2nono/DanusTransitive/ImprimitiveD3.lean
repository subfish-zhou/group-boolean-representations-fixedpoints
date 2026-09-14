import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2
import Mathlib.Tactic

/-!
# Three-point-block carrier primitives

This file records the actual three-point block profile combinatorics and the
finite state encoder for the imprimitive `d = 3` argument.  The generic
minimal-block partition machinery is reused verbatim from `ImprimitiveD2.lean`;
only the block cardinal `3`, the `Fin 3` singleton endpoint choices, and the
concrete `(a,b,c)` profile with `a` full three-point blocks, `b` singleton
intersections, `c` empty blocks, and no intermediate two-point intersection are
specialised here.

Motion of every positive profile row is proved from transitivity on the original
`Fin n`; nothing here uses a moved-to-empty witness.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n : Nat}

/-! ## Every minimal block has cardinal three -/

/-- With a three-point minimal block, every translate has cardinal three. -/
theorem minimalBlockIndex_ncard_eq3 (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (h3 : (minimalBlock G himp).ncard = 3)
    (b : MinimalBlockIndex G himp) : b.1.ncard = 3 := by
  classical
  obtain ⟨σ, _, hb⟩ := b.2
  rw [hb, Set.ncard_image_of_injective _ σ.injective, h3]

/-- The canonical three-endpoint numbering on each actual minimal block. -/
noncomputable def minimalBlockEndpointEquiv3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (C : MinimalBlockIndex G himp) :
    C.1 ≃ Fin 3 := by
  classical
  letI : Fintype C.1 := Fintype.ofFinite C.1
  apply Fintype.equivFinOfCardEq
  calc
    Fintype.card C.1 = C.1.toFinset.card := (Set.toFinset_card C.1).symm
    _ = C.1.ncard := (Set.ncard_eq_toFinset_card C.1).symm
    _ = 3 := minimalBlockIndex_ncard_eq3 G himp h3 C

/-! ## The actual `(a,b,c)` three-point profile

`a` counts full three-point blocks, `b` counts singleton intersections, `c`
counts empty blocks, and no block is a two-point intersection.  This is a
concrete set of Boolean rows on the original `Fin n`, not an abstract action. -/

/-- The actual `(a,b,c)` three-point block-profile fibre. -/
noncomputable def ProfileD3 (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (a b c : Nat) : Set (BoolSeq n) :=
  {x |
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 3} = a ∧
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 1} = b ∧
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 0} = c ∧
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 2} = 0}

@[simp] theorem mem_ProfileD3_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (a b c : Nat) (x : BoolSeq n) :
    x ∈ ProfileD3 G himp a b c ↔
      Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 3} = a ∧
      Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 1} = b ∧
      Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 0} = c ∧
      Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 2} = 0 :=
  Iff.rfl

/-! ## Finite block-state choices with three-point endpoints

A state first chooses the `a` full blocks, then the `b` singleton blocks among
their complement, and finally one of the three endpoints in every singleton
block.  Blocks outside the two displayed sets are implicitly empty. -/

/-- Finite choices of `a` full blocks, `b` disjoint singleton blocks, and one of
three endpoints in each singleton block. -/
abbrev BlockStateChoiceD3 (I : Type) [Fintype I] [DecidableEq I] (a b : Nat) :=
  Sigma fun F : (Finset.univ : Finset I).powersetCard a =>
    Sigma fun S : ((Finset.univ : Finset I) \ F.1).powersetCard b => (S.1 → Fin 3)

namespace BlockStateChoiceD3

variable {I : Type} [Fintype I] [DecidableEq I] {a b : Nat}

/-- The selected full blocks of a block-state choice. -/
def fullBlocks (x : BlockStateChoiceD3 I a b) : Finset I := x.1.1

/-- The selected singleton blocks of a block-state choice. -/
def singletonBlocks (x : BlockStateChoiceD3 I a b) : Finset I := x.2.1.1

/-- Blocks not selected as full or singleton blocks; these are the implicit
empty blocks of the state. -/
def emptyBlocks (x : BlockStateChoiceD3 I a b) : Finset I :=
  Finset.univ \ (fullBlocks x ∪ singletonBlocks x)

@[simp] theorem fullBlocks_card (x : BlockStateChoiceD3 I a b) :
    (fullBlocks x).card = a :=
  (Finset.mem_powersetCard.mp x.1.2).2

@[simp] theorem singletonBlocks_card (x : BlockStateChoiceD3 I a b) :
    (singletonBlocks x).card = b :=
  (Finset.mem_powersetCard.mp x.2.1.2).2

theorem fullBlocks_disjoint_singletonBlocks (x : BlockStateChoiceD3 I a b) :
    Disjoint (fullBlocks x) (singletonBlocks x) := by
  rw [Finset.disjoint_left]
  intro i hiF hiS
  have hiComp := (Finset.mem_powersetCard.mp x.2.1.2).1 hiS
  exact (Finset.mem_sdiff.mp hiComp).2 hiF

@[simp] theorem mem_emptyBlocks_iff (x : BlockStateChoiceD3 I a b) (i : I) :
    i ∈ emptyBlocks x ↔ i ∉ fullBlocks x ∧ i ∉ singletonBlocks x := by
  simp [emptyBlocks]

end BlockStateChoiceD3

/-- Cardinality of the finite three-point block-state encoder. -/
theorem card_BlockStateChoiceD3
    (I : Type) [Fintype I] [DecidableEq I] (a b : Nat) :
    Fintype.card (BlockStateChoiceD3 I a b) =
      (Fintype.card I).choose a * (Fintype.card I - a).choose b * 3 ^ b := by
  classical
  have hF (F : (Finset.univ : Finset I).powersetCard a) : F.1.card = a :=
    (Finset.mem_powersetCard.mp F.2).2
  have hS (F : (Finset.univ : Finset I).powersetCard a)
      (S : ((Finset.univ : Finset I) \ F.1).powersetCard b) : S.1.card = b :=
    (Finset.mem_powersetCard.mp S.2).2
  have hInner (F : (Finset.univ : Finset I).powersetCard a) :
      Fintype.card (((Finset.univ : Finset I) \ F.1).powersetCard b) =
        (Fintype.card I - a).choose b := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), hF, Finset.card_univ]
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  have hPow (F : (Finset.univ : Finset I).powersetCard a)
      (S : ((Finset.univ : Finset I) \ F.1).powersetCard b) :
      3 ^ Fintype.card S.1 = 3 ^ b := by rw [Fintype.card_coe, hS]
  simp_rw [hPow]
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, hInner]
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  ring

/-! ## Number of true endpoints per block, bounded by three -/

/-- The number of true endpoints in a three-point indexed block is at most three. -/
theorem onesInBlock_le_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (x : BoolSeq n)
    (C : MinimalBlockIndex G himp) : onesInBlock x C.1 ≤ 3 := by
  unfold onesInBlock
  calc
    Set.ncard {i | i ∈ C.1 ∧ x i = true} ≤ C.1.ncard :=
      Set.ncard_le_ncard (by intro i hi; exact hi.1)
    _ = 3 := minimalBlockIndex_ncard_eq3 G himp h3 C

/-- Count three in a three-point block forces every endpoint to be true. -/
theorem eq_true_of_onesInBlock_eq_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (x : BoolSeq n)
    (C : MinimalBlockIndex G himp) (hC : onesInBlock x C.1 = 3)
    (i : Fin n) (hi : i ∈ C.1) : x i = true := by
  classical
  have hcard : (trueEndpointsInBlock x C.1).ncard = 3 := by
    rw [ncard_trueEndpointsInBlock, hC]
  have hUcard : (Set.univ : Set C.1).ncard = 3 := by
    calc
      (Set.univ : Set C.1).ncard = C.1.ncard := by
        apply Set.ncard_congr (fun j _ => j.1)
        · simp
        · intro j k _ _ hjk
          exact Subtype.ext hjk
        · intro j hj
          exact ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩
      _ = 3 := minimalBlockIndex_ncard_eq3 G himp h3 C
  have hall : trueEndpointsInBlock x C.1 = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by omega)
  have : (⟨i, hi⟩ : C.1) ∈ trueEndpointsInBlock x C.1 := by
    rw [hall]
    trivial
  exact this

/-! ## Decoding a finite three-point block state -/

/-- Decode a finite three-point block state into a Boolean row. -/
noncomputable def decodeBlockStateD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) {a b : Nat}
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b) : BoolSeq n := by
  classical
  intro i
  let C := minimalBlockOf G himp i
  if C ∈ BlockStateChoiceD3.fullBlocks q then
    exact true
  else if hS : C ∈ BlockStateChoiceD3.singletonBlocks q then
    exact decide (minimalBlockEndpointEquiv3 G himp h3 C
      ⟨i, mem_minimalBlockOf G himp i⟩ = q.2.2 ⟨C, hS⟩)
  else
    exact false

@[simp] theorem decodeBlockStateD3_eq_true_of_mem_fullBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) {a b : Nat}
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp) (hC : C ∈ BlockStateChoiceD3.fullBlocks q)
    (i : Fin n) (hi : i ∈ C.1) :
    decodeBlockStateD3 G himp h3 q i = true := by
  classical
  simp [decodeBlockStateD3, minimalBlockOf_eq_of_mem G himp i C hi, hC]

@[simp] theorem decodeBlockStateD3_eq_false_of_mem_emptyBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) {a b : Nat}
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp) (hC : C ∈ BlockStateChoiceD3.emptyBlocks q)
    (i : Fin n) (hi : i ∈ C.1) :
    decodeBlockStateD3 G himp h3 q i = false := by
  classical
  have hmem := (BlockStateChoiceD3.mem_emptyBlocks_iff q C).mp hC
  simp [decodeBlockStateD3, minimalBlockOf_eq_of_mem G himp i C hi, hmem.1, hmem.2]

@[simp] theorem decodeBlockStateD3_eq_true_iff_of_mem_singletonBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) {a b : Nat}
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp)
    (hC : C ∈ BlockStateChoiceD3.singletonBlocks q)
    (i : Fin n) (hi : i ∈ C.1) :
    decodeBlockStateD3 G himp h3 q i = true ↔
      minimalBlockEndpointEquiv3 G himp h3 C ⟨i, hi⟩ = q.2.2 ⟨C, hC⟩ := by
  classical
  have hnF : C ∉ BlockStateChoiceD3.fullBlocks q := by
    intro hF
    exact Finset.disjoint_left.1
      (BlockStateChoiceD3.fullBlocks_disjoint_singletonBlocks q) hF hC
  have heq : minimalBlockOf G himp i = C :=
    minimalBlockOf_eq_of_mem G himp i C hi
  subst C
  simp [decodeBlockStateD3, hnF, hC]

@[simp] theorem onesInBlock_decodeBlockStateD3_of_mem_emptyBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) {a b : Nat}
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp) (hC : C ∈ BlockStateChoiceD3.emptyBlocks q) :
    onesInBlock (decodeBlockStateD3 G himp h3 q) C.1 = 0 := by
  classical
  rw [← ncard_trueEndpointsInBlock, Set.ncard_eq_zero]
  ext i
  simp only [Set.mem_empty_iff_false, iff_false, trueEndpointsInBlock]
  intro htrue
  have hfalse := decodeBlockStateD3_eq_false_of_mem_emptyBlocks
    G himp h3 q C hC i.1 i.2
  exact Bool.noConfusion (hfalse.symm.trans htrue)

@[simp] theorem onesInBlock_decodeBlockStateD3_of_mem_singletonBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) {a b : Nat}
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp)
    (hC : C ∈ BlockStateChoiceD3.singletonBlocks q) :
    onesInBlock (decodeBlockStateD3 G himp h3 q) C.1 = 1 := by
  classical
  rw [← ncard_trueEndpointsInBlock, Set.ncard_eq_one]
  let j : C.1 := (minimalBlockEndpointEquiv3 G himp h3 C).symm (q.2.2 ⟨C, hC⟩)
  refine ⟨j, Set.ext ?_⟩
  intro i
  rw [Set.mem_singleton_iff]
  change decodeBlockStateD3 G himp h3 q i.1 = true ↔ i = j
  rw [decodeBlockStateD3_eq_true_iff_of_mem_singletonBlocks G himp h3 q C hC i.1 i.2]
  constructor
  · intro h
    apply (minimalBlockEndpointEquiv3 G himp h3 C).injective
    simpa [j] using h
  · rintro rfl
    simp [j]

@[simp] theorem onesInBlock_decodeBlockStateD3_of_mem_fullBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) {a b : Nat}
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b)
    (C : MinimalBlockIndex G himp) (hC : C ∈ BlockStateChoiceD3.fullBlocks q) :
    onesInBlock (decodeBlockStateD3 G himp h3 q) C.1 = 3 := by
  classical
  rw [← ncard_trueEndpointsInBlock]
  have hall : trueEndpointsInBlock (decodeBlockStateD3 G himp h3 q) C.1 = Set.univ := by
    ext i
    simp only [Set.mem_univ, iff_true, trueEndpointsInBlock]
    exact decodeBlockStateD3_eq_true_of_mem_fullBlocks G himp h3 q C hC i.1 i.2
  rw [hall]
  calc
    Set.univ.ncard = C.1.ncard := by
      apply Set.ncard_congr (fun i _ => i.1)
      · simp
      · intro i j _ _ hij
        exact Subtype.ext hij
      · intro i hi
        exact ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
    _ = 3 := minimalBlockIndex_ncard_eq3 G himp h3 C

/-- Decoding a three-point state has exactly its advertised profile. -/
theorem decodeBlockStateD3_mem_ProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b) :
    decodeBlockStateD3 G himp h3 q ∈ ProfileD3 G himp a b c := by
  classical
  let x := decodeBlockStateD3 G himp h3 q
  have hfull : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = 3) = BlockStateChoiceD3.fullBlocks q := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcount
      by_contra hnF
      by_cases hS : C ∈ BlockStateChoiceD3.singletonBlocks q
      · have := onesInBlock_decodeBlockStateD3_of_mem_singletonBlocks G himp h3 q C hS
        simp [x, hcount] at this
      · have hE : C ∈ BlockStateChoiceD3.emptyBlocks q :=
          (BlockStateChoiceD3.mem_emptyBlocks_iff q C).2 ⟨hnF, hS⟩
        have := onesInBlock_decodeBlockStateD3_of_mem_emptyBlocks G himp h3 q C hE
        simp [x, hcount] at this
    · intro hF
      exact onesInBlock_decodeBlockStateD3_of_mem_fullBlocks G himp h3 q C hF
  have hsingle : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = 1) = BlockStateChoiceD3.singletonBlocks q := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcount
      by_contra hnS
      by_cases hF : C ∈ BlockStateChoiceD3.fullBlocks q
      · have := onesInBlock_decodeBlockStateD3_of_mem_fullBlocks G himp h3 q C hF
        simp [x, hcount] at this
      · have hE : C ∈ BlockStateChoiceD3.emptyBlocks q :=
          (BlockStateChoiceD3.mem_emptyBlocks_iff q C).2 ⟨hF, hnS⟩
        have := onesInBlock_decodeBlockStateD3_of_mem_emptyBlocks G himp h3 q C hE
        simp [x, hcount] at this
    · intro hS
      exact onesInBlock_decodeBlockStateD3_of_mem_singletonBlocks G himp h3 q C hS
  have hempty : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = 0) = BlockStateChoiceD3.emptyBlocks q := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcount
      by_contra hnE
      by_cases hF : C ∈ BlockStateChoiceD3.fullBlocks q
      · have := onesInBlock_decodeBlockStateD3_of_mem_fullBlocks G himp h3 q C hF
        simp [x, hcount] at this
      · have hS : C ∈ BlockStateChoiceD3.singletonBlocks q := by
          by_contra hnS
          exact hnE ((BlockStateChoiceD3.mem_emptyBlocks_iff q C).2 ⟨hF, hnS⟩)
        have := onesInBlock_decodeBlockStateD3_of_mem_singletonBlocks G himp h3 q C hS
        simp [x, hcount] at this
    · intro hE
      exact onesInBlock_decodeBlockStateD3_of_mem_emptyBlocks G himp h3 q C hE
  have htwo : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = 2) = (∅ : Finset (MinimalBlockIndex G himp)) := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    rw [Finset.mem_filter] at hC
    have hcount := hC.2
    by_cases hF : C ∈ BlockStateChoiceD3.fullBlocks q
    · have := onesInBlock_decodeBlockStateD3_of_mem_fullBlocks G himp h3 q C hF
      simp [x, hcount] at this
    · by_cases hS : C ∈ BlockStateChoiceD3.singletonBlocks q
      · have := onesInBlock_decodeBlockStateD3_of_mem_singletonBlocks G himp h3 q C hS
        simp [x, hcount] at this
      · have hE : C ∈ BlockStateChoiceD3.emptyBlocks q :=
          (BlockStateChoiceD3.mem_emptyBlocks_iff q C).2 ⟨hF, hS⟩
        have := onesInBlock_decodeBlockStateD3_of_mem_emptyBlocks G himp h3 q C hE
        simp [x, hcount] at this
  have hemptycard : (BlockStateChoiceD3.emptyBlocks q).card = c := by
    have hdisj := BlockStateChoiceD3.fullBlocks_disjoint_singletonBlocks q
    have hcardI : Fintype.card (MinimalBlockIndex G himp) = blockCount G himp := rfl
    rw [BlockStateChoiceD3.emptyBlocks, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj,
      BlockStateChoiceD3.fullBlocks_card, BlockStateChoiceD3.singletonBlocks_card,
      Finset.card_univ, hcardI]
    omega
  rw [mem_ProfileD3_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← card_filter_onesInBlock G himp x 3, hfull]
    exact BlockStateChoiceD3.fullBlocks_card q
  · rw [← card_filter_onesInBlock G himp x 1, hsingle]
    exact BlockStateChoiceD3.singletonBlocks_card q
  · rw [← card_filter_onesInBlock G himp x 0, hempty]
    exact hemptycard
  · rw [← card_filter_onesInBlock G himp x 2, htwo]
    exact Finset.card_empty

/-! ## Actual rows as finite three-point block-state choices -/

/-- Encode an actual three-point profile row by its full blocks, singleton
blocks, and the canonical number of the unique true endpoint in each singleton
block. -/
noncomputable def encodeBlockStateD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c}) :
    BlockStateChoiceD3 (MinimalBlockIndex G himp) a b := by
  classical
  let F : Finset (MinimalBlockIndex G himp) :=
    Finset.univ.filter fun C => onesInBlock x.1 C.1 = 3
  have hFcard : F.card = a := by
    rw [card_filter_onesInBlock G himp x.1 3]
    exact x.2.1
  let F' : (Finset.univ : Finset (MinimalBlockIndex G himp)).powersetCard a :=
    ⟨F, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hFcard⟩⟩
  let S : Finset (MinimalBlockIndex G himp) :=
    Finset.univ.filter fun C => onesInBlock x.1 C.1 = 1
  have hScard : S.card = b := by
    rw [card_filter_onesInBlock G himp x.1 1]
    exact x.2.2.1
  have hSsub : S ⊆ (Finset.univ : Finset (MinimalBlockIndex G himp)) \ F := by
    intro C hCS
    have hC1 : onesInBlock x.1 C.1 = 1 := (Finset.mem_filter.mp hCS).2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hCF
    have hC3 : onesInBlock x.1 C.1 = 3 := (Finset.mem_filter.mp hCF).2
    omega
  let S' : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ F').powersetCard b :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨F', S', ?_⟩
  intro C
  have hC1 : onesInBlock x.1 C.1.1 = 1 := by
    exact (Finset.mem_filter.mp C.2).2
  exact minimalBlockEndpointEquiv3 G himp h3 C.1
    (singletonEndpoint x.1 C.1.1 hC1)

@[simp] theorem fullBlocks_encodeBlockStateD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c}) :
    BlockStateChoiceD3.fullBlocks (encodeBlockStateD3 G himp h3 a b c x) =
      Finset.univ.filter fun C => onesInBlock x.1 C.1 = 3 := by
  rfl

@[simp] theorem singletonBlocks_encodeBlockStateD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c}) :
    BlockStateChoiceD3.singletonBlocks (encodeBlockStateD3 G himp h3 a b c x) =
      Finset.univ.filter fun C => onesInBlock x.1 C.1 = 1 := by
  rfl

@[simp] theorem endpointChoice_encodeBlockStateD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c})
    (C : MinimalBlockIndex G himp)
    (hC : C ∈ BlockStateChoiceD3.singletonBlocks
      (encodeBlockStateD3 G himp h3 a b c x)) :
    (encodeBlockStateD3 G himp h3 a b c x).2.2 ⟨C, hC⟩ =
      minimalBlockEndpointEquiv3 G himp h3 C
        (singletonEndpoint x.1 C.1 (by
          simpa using hC)) := by
  rfl

/-- Decoding the state extracted from an actual three-point row recovers that
row on every original coordinate. -/
theorem decode_encodeBlockStateD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c}) :
    decodeBlockStateD3 G himp h3 (encodeBlockStateD3 G himp h3 a b c x) = x.1 := by
  classical
  funext i
  let C := minimalBlockOf G himp i
  have hi : i ∈ C.1 := mem_minimalBlockOf G himp i
  have hle : onesInBlock x.1 C.1 ≤ 3 := onesInBlock_le_three G himp h3 x.1 C
  have hne2 : onesInBlock x.1 C.1 ≠ 2 := by
    intro h2c
    have hmem : C ∈ Finset.univ.filter
        (fun D : MinimalBlockIndex G himp => onesInBlock x.1 D.1 = 2) := by
      simp [h2c]
    have hcard : (Finset.univ.filter
        (fun D : MinimalBlockIndex G himp => onesInBlock x.1 D.1 = 2)).card = 0 := by
      rw [card_filter_onesInBlock G himp x.1 2]
      exact x.2.2.2.2
    rw [Finset.card_eq_zero] at hcard
    rw [hcard] at hmem
    exact absurd hmem (by simp)
  by_cases h0 : onesInBlock x.1 C.1 = 0
  · have hE : C ∈ BlockStateChoiceD3.emptyBlocks
        (encodeBlockStateD3 G himp h3 a b c x) := by
      rw [BlockStateChoiceD3.mem_emptyBlocks_iff]
      constructor
      · simp [h0]
      · simp [h0]
    rw [decodeBlockStateD3_eq_false_of_mem_emptyBlocks G himp h3 _ C hE i hi]
    exact (eq_false_of_onesInBlock_eq_zero x.1 C.1 h0 i hi).symm
  by_cases h1 : onesInBlock x.1 C.1 = 1
  · have hS : C ∈ BlockStateChoiceD3.singletonBlocks
        (encodeBlockStateD3 G himp h3 a b c x) := by
      simp [h1]
    apply Bool.eq_iff_iff.mpr
    rw [decodeBlockStateD3_eq_true_iff_of_mem_singletonBlocks G himp h3 _ C hS i hi]
    rw [endpointChoice_encodeBlockStateD3 G himp h3 a b c x C hS]
    constructor
    · intro heq
      have hiend : (⟨i, hi⟩ : C.1) = singletonEndpoint x.1 C.1 h1 :=
        (minimalBlockEndpointEquiv3 G himp h3 C).injective heq
      have hval : i = (singletonEndpoint x.1 C.1 h1).1 :=
        congrArg Subtype.val hiend
      rw [hval]
      exact singletonEndpoint_true x.1 C.1 h1
    · intro htrue
      exact congrArg (minimalBlockEndpointEquiv3 G himp h3 C)
        (eq_singletonEndpoint_of_true x.1 C.1 h1 ⟨i, hi⟩ htrue)
  · have hcount : onesInBlock x.1 C.1 = 3 := by omega
    have hF : C ∈ BlockStateChoiceD3.fullBlocks
        (encodeBlockStateD3 G himp h3 a b c x) := by
      simp [hcount]
    rw [decodeBlockStateD3_eq_true_of_mem_fullBlocks G himp h3 _ C hF i hi]
    exact (eq_true_of_onesInBlock_eq_three G himp h3 x.1 C hcount i hi).symm

@[simp] theorem fullBlocks_encode_decodeBlockStateD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b) :
    BlockStateChoiceD3.fullBlocks (encodeBlockStateD3 G himp h3 a b c
      ⟨decodeBlockStateD3 G himp h3 q,
        decodeBlockStateD3_mem_ProfileD3 G himp h3 a b c hsplit q⟩) =
      BlockStateChoiceD3.fullBlocks q := by
  classical
  ext C
  simp only [fullBlocks_encodeBlockStateD3, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hcount
    by_contra hnF
    by_cases hS : C ∈ BlockStateChoiceD3.singletonBlocks q
    · have := onesInBlock_decodeBlockStateD3_of_mem_singletonBlocks G himp h3 q C hS
      omega
    · have hE : C ∈ BlockStateChoiceD3.emptyBlocks q :=
        (BlockStateChoiceD3.mem_emptyBlocks_iff q C).2 ⟨hnF, hS⟩
      have := onesInBlock_decodeBlockStateD3_of_mem_emptyBlocks G himp h3 q C hE
      omega
  · exact onesInBlock_decodeBlockStateD3_of_mem_fullBlocks G himp h3 q C

@[simp] theorem singletonBlocks_encode_decodeBlockStateD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b) :
    BlockStateChoiceD3.singletonBlocks (encodeBlockStateD3 G himp h3 a b c
      ⟨decodeBlockStateD3 G himp h3 q,
        decodeBlockStateD3_mem_ProfileD3 G himp h3 a b c hsplit q⟩) =
      BlockStateChoiceD3.singletonBlocks q := by
  classical
  ext C
  simp only [singletonBlocks_encodeBlockStateD3, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hcount
    by_contra hnS
    by_cases hF : C ∈ BlockStateChoiceD3.fullBlocks q
    · have := onesInBlock_decodeBlockStateD3_of_mem_fullBlocks G himp h3 q C hF
      omega
    · have hE : C ∈ BlockStateChoiceD3.emptyBlocks q :=
        (BlockStateChoiceD3.mem_emptyBlocks_iff q C).2 ⟨hF, hnS⟩
      have := onesInBlock_decodeBlockStateD3_of_mem_emptyBlocks G himp h3 q C hE
      omega
  · exact onesInBlock_decodeBlockStateD3_of_mem_singletonBlocks G himp h3 q C

/-- Encoding a decoded three-point state recovers all three finite choices. -/
theorem encode_decodeBlockStateD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b) :
    encodeBlockStateD3 G himp h3 a b c
      ⟨decodeBlockStateD3 G himp h3 q,
        decodeBlockStateD3_mem_ProfileD3 G himp h3 a b c hsplit q⟩ = q := by
  classical
  rcases q with ⟨F, S, choice⟩
  let q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b := ⟨F, S, choice⟩
  change encodeBlockStateD3 G himp h3 a b c
      ⟨decodeBlockStateD3 G himp h3 q,
        decodeBlockStateD3_mem_ProfileD3 G himp h3 a b c hsplit q⟩ = q
  let x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} :=
    ⟨decodeBlockStateD3 G himp h3 q,
      decodeBlockStateD3_mem_ProfileD3 G himp h3 a b c hsplit q⟩
  have hF : BlockStateChoiceD3.fullBlocks (encodeBlockStateD3 G himp h3 a b c x) =
      BlockStateChoiceD3.fullBlocks q :=
    fullBlocks_encode_decodeBlockStateD3 G himp h3 a b c hsplit q
  have hS : BlockStateChoiceD3.singletonBlocks (encodeBlockStateD3 G himp h3 a b c x) =
      BlockStateChoiceD3.singletonBlocks q :=
    singletonBlocks_encode_decodeBlockStateD3 G himp h3 a b c hsplit q
  let e := encodeBlockStateD3 G himp h3 a b c x
  have hF' : e.1 = q.1 := Subtype.ext hF
  have hSe : e.2.1.1 = q.2.1.1 := by
    simpa [e] using hS
  have transport_outer_fst_val
      (F F' : (Finset.univ : Finset (MinimalBlockIndex G himp)).powersetCard a)
      (hf : F = F')
      (p : Sigma fun S : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ F.1).powersetCard b =>
        (S.1 → Fin 3)) :
      (hf ▸ p).1.1 = p.1.1 := by
    subst F'
    rfl
  have transport_choice_apply
      (F F' : (Finset.univ : Finset (MinimalBlockIndex G himp)).powersetCard a)
      (hf : F = F')
      (p : Sigma fun S : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ F.1).powersetCard b =>
        (S.1 → Fin 3))
      (S' : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ F'.1).powersetCard b)
      (hs : (hf ▸ p).1 = S') (C : MinimalBlockIndex G himp)
      (hC : C ∈ p.1.1) (hC' : C ∈ S'.1) :
      Eq.rec (motive := fun S _ => S.1 → Fin 3) (hf ▸ p).2 hs ⟨C, hC'⟩ =
        p.2 ⟨C, hC⟩ := by
    subst F'
    simp at hs ⊢
    subst S'
    rfl
  apply Sigma.ext hF'
  let r : Sigma fun S : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ q.1.1).powersetCard b =>
      (S.1 → Fin 3) := hF' ▸ e.2
  have her : HEq e.2 r := by
    dsimp only [r]
    exact (eqRec_heq
      (φ := fun F : (Finset.univ : Finset (MinimalBlockIndex G himp)).powersetCard a =>
        Sigma fun S : ((Finset.univ : Finset (MinimalBlockIndex G himp)) \ F.1).powersetCard b =>
          (S.1 → Fin 3)) hF' e.2).symm
  apply her.trans
  apply heq_of_eq
  have hS' : r.1 = q.2.1 := by
    apply Subtype.ext
    exact (transport_outer_fst_val e.1 q.1 hF' e.2).trans hSe
  apply Sigma.ext hS'
  let t : q.2.1.1 → Fin 3 := hS' ▸ r.2
  have hert : HEq r.2 t := by
    dsimp only [t]
    exact (eqRec_heq (φ := fun S : ((Finset.univ : Finset
      (MinimalBlockIndex G himp)) \ q.1.1).powersetCard b => (S.1 → Fin 3))
      hS' r.2).symm
  apply hert.trans
  apply heq_of_eq
  funext C
  dsimp only [t, r]
  rw [transport_choice_apply e.1 q.1 hF' e.2 q.2.1 hS' C.1
    (by rw [hSe]; exact C.2) C.2]
  dsimp only [e]
  apply (minimalBlockEndpointEquiv3 G himp h3 C.1).symm.injective
  rw [endpointChoice_encodeBlockStateD3]
  simp only [Equiv.symm_apply_apply]
  symm
  apply eq_singletonEndpoint_of_true
  exact decodeBlockStateD3_eq_true_iff_of_mem_singletonBlocks
    G himp h3 q C.1 C.2
      ((minimalBlockEndpointEquiv3 G himp h3 C.1).symm (q.2.2 C)).1
      ((minimalBlockEndpointEquiv3 G himp h3 C.1).symm (q.2.2 C)).2 |>.2 (by simp)

/-- The concrete equivalence between actual three-point profile rows and finite
block-state choices. -/
noncomputable def profileD3EquivBlockStateChoiceD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) :
    {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} ≃
      BlockStateChoiceD3 (MinimalBlockIndex G himp) a b where
  toFun := encodeBlockStateD3 G himp h3 a b c
  invFun := fun q => ⟨decodeBlockStateD3 G himp h3 q,
    decodeBlockStateD3_mem_ProfileD3 G himp h3 a b c hsplit q⟩
  left_inv := fun x => Subtype.ext (decode_encodeBlockStateD3 G himp h3 a b c x)
  right_inv := encode_decodeBlockStateD3 G himp h3 a b c hsplit

/-! ## Positive three-point profiles are nonconstant and hence moved -/

/-- A positive full block of a profile row contains a true endpoint. -/
theorem exists_true_of_ProfileD3_full_pos
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {a b c : Nat} (ha : 0 < a) {x : BoolSeq n} (hx : x ∈ ProfileD3 G himp a b c) :
    ∃ i, x i = true := by
  classical
  have hne : {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 3}.Nonempty := by
    rw [← Set.ncard_pos]
    · rw [hx.1]; exact ha
  obtain ⟨C, hCorbit, hC3⟩ := hne
  have hneset : {i | i ∈ C ∧ x i = true}.Nonempty := by
    rw [← Set.ncard_pos]
    · change 0 < onesInBlock x C; rw [hC3]; norm_num
  obtain ⟨i, _, hi⟩ := hneset
  exact ⟨i, hi⟩

/-- A positive empty block of a profile row contains a false endpoint. -/
theorem exists_false_of_ProfileD3_empty_pos
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    {a b c : Nat} (hc : 0 < c) {x : BoolSeq n} (hx : x ∈ ProfileD3 G himp a b c) :
    ∃ j, x j = false := by
  classical
  have hne : {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 0}.Nonempty := by
    rw [← Set.ncard_pos]
    · rw [hx.2.2.1]; exact hc
  obtain ⟨C, hCorbit, hC0⟩ := hne
  have hCcard : C.ncard = 3 := minimalBlockIndex_ncard_eq3 G himp h3 ⟨C, hCorbit⟩
  have hCne : C.Nonempty := by
    rw [← Set.ncard_pos]
    · rw [hCcard]; norm_num
  obtain ⟨j, hjC⟩ := hCne
  exact ⟨j, eq_false_of_onesInBlock_eq_zero x C hC0 j hjC⟩

/-- A singleton block supplies both Boolean values, including at the endpoint
of the profile simplex where there need not be a full or an empty block. -/
theorem exists_true_false_of_ProfileD3_singleton_pos
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    {a b c : Nat} (hb : 0 < b) {x : BoolSeq n} (hx : x ∈ ProfileD3 G himp a b c) :
    (∃ i, x i = true) ∧ ∃ j, x j = false := by
  classical
  have hne : {C | C ∈ blockOrbit G (minimalBlock G himp) ∧
      onesInBlock x C = 1}.Nonempty := by
    rw [← Set.ncard_pos]
    rw [hx.2.1]
    exact hb
  obtain ⟨C, hCorbit, hC1⟩ := hne
  let C' : MinimalBlockIndex G himp := ⟨C, hCorbit⟩
  have htrue : {i | i ∈ C ∧ x i = true}.Nonempty := by
    rw [← Set.ncard_pos]
    change 0 < onesInBlock x C
    omega
  obtain ⟨i, hiC, hit⟩ := htrue
  have hfalse : {j | j ∈ C ∧ x j = false}.Nonempty := by
    by_contra hempty
    have hall : ∀ j ∈ C, x j = true := by
      intro j hj
      cases h : x j
      · have hm : j ∈ {j | j ∈ C ∧ x j = false} := ⟨hj, h⟩
        rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hm
        simpa using hm
      · rfl
    have hcount : onesInBlock x C = 3 := by
      rw [← ncard_trueEndpointsInBlock]
      have heq : trueEndpointsInBlock x C = Set.univ := by
        ext j
        simp only [trueEndpointsInBlock, Set.mem_univ, iff_true]
        exact hall j.1 j.2
      rw [heq]
      calc
        (Set.univ : Set C).ncard = C.ncard := by
          apply Set.ncard_congr (fun j _ => j.1)
          · simp
          · intro j k _ _ hjk
            exact Subtype.ext hjk
          · intro j hj
            exact ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩
        _ = 3 := minimalBlockIndex_ncard_eq3 G himp h3 C'
    omega
  obtain ⟨j, _, hjf⟩ := hfalse
  exact ⟨⟨i, hit⟩, ⟨j, hjf⟩⟩

/-- Every member of a positive three-point profile (`a>0`, `c>0`) is nonconstant,
hence moved by a nonidentity element of the transitive group. -/
theorem exists_mover_of_ProfileD3_pos
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    {a b c : Nat} (ha : 0 < a) (hc : 0 < c)
    {x : BoolSeq n} (hx : x ∈ ProfileD3 G himp a b c) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x :=
  exists_mover_of_transitive_of_nonconstant G himp.1 x
    (exists_false_of_ProfileD3_empty_pos G himp h3 hc hx)
    (exists_true_of_ProfileD3_full_pos G himp ha hx)

/-- Endpoint-augmented mover criterion.  A row is nonconstant either because it
has a singleton block, or because it has both a full and an empty block. -/
theorem exists_mover_of_ProfileD3_endpoint
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    {a b c : Nat} (hendpoint : 0 < b ∨ (0 < a ∧ 0 < c))
    {x : BoolSeq n} (hx : x ∈ ProfileD3 G himp a b c) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  rcases hendpoint with hb | ⟨ha, hc⟩
  · obtain ⟨ht, hf⟩ := exists_true_false_of_ProfileD3_singleton_pos G himp h3 hb hx
    exact exists_mover_of_transitive_of_nonconstant G himp.1 x hf ht
  · exact exists_mover_of_ProfileD3_pos G himp h3 ha hc hx

end BooleanQ2.DanusTransitive

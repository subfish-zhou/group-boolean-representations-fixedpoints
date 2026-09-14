import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2SameCount

open PermGroupBoolean
open BooleanQ2.DanusTransitive
open BooleanQ2.DanusTransitive.BlockStateChoice

namespace BooleanQ2.DanusTransitive

@[simp] theorem mem_fullBlocks_restrictFullState
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (q : BlockStateChoice I a b) (hi : i ∈ fullBlocks q)
    (j : {j : I // j ≠ i}) :
    j ∈ fullBlocks (restrictFullState i a b q hi) ↔ j.1 ∈ fullBlocks q := by
  classical
  rw [mem_fullBlocks_iff, mem_fullBlocks_iff]
  change (j ∉ Finset.subtype (fun k : I => k ≠ i) (zeroBlocks q) ∧
      j ∉ Finset.subtype (fun k : I => k ≠ i) (singletonBlocks q)) ↔ _
  simp

@[simp] theorem mem_fullBlocks_extendPuncturedState
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (r : BlockStateChoice {j : I // j ≠ i} a b)
    (j : {j : I // j ≠ i}) :
    j.1 ∈ fullBlocks (extendPuncturedState i a b r) ↔ j ∈ fullBlocks r := by
  classical
  rw [mem_fullBlocks_iff, mem_fullBlocks_iff]
  simp [j.2]

@[simp] theorem inserted_mem_fullBlocks_extendPuncturedState
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (r : BlockStateChoice {j : I // j ≠ i} a b) :
    i ∈ fullBlocks (extendPuncturedState i a b r) := by
  classical
  rw [mem_fullBlocks_iff, zeroBlocks_extendPuncturedState,
    singletonBlocks_extendPuncturedState]
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact j.2 hj
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact j.2 hj

/-- Requiring two distinct block indices to be full is equivalent to deleting
both indices and making an unrestricted block-state choice on the remainder. -/
noncomputable def fullFullStateEquivTwicePunctured
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) :
    {q : BlockStateChoice I a b // i ∈ fullBlocks q ∧ j ∈ fullBlocks q} ≃
      BlockStateChoice {k : {k : I // k ≠ i} //
        k ≠ (⟨j, hij.symm⟩ : {k : I // k ≠ i})} a b where
  toFun q :=
    let j' : {k : I // k ≠ i} := ⟨j, hij.symm⟩
    let qi := restrictFullState i a b q.1 q.2.1
    restrictFullState j' a b qi ((mem_fullBlocks_restrictFullState
      i a b q.1 q.2.1 j').2 q.2.2)
  invFun r :=
    let j' : {k : I // k ≠ i} := ⟨j, hij.symm⟩
    let qi := extendPuncturedState j' a b r
    let q := extendPuncturedState i a b qi
    ⟨q, by
      constructor
      · exact inserted_mem_fullBlocks_extendPuncturedState i a b qi
      · exact (mem_fullBlocks_extendPuncturedState i a b qi j').2
          (inserted_mem_fullBlocks_extendPuncturedState j' a b r)⟩
  left_inv q := by
    apply Subtype.ext
    dsimp only
    rw [extendPuncturedState_restrictFullState,
      extendPuncturedState_restrictFullState]
  right_inv r := by
    dsimp only
    simp only [restrictFullState_extendPuncturedState]

/-- Generic finite-state count for two specified, distinct full blocks. -/
theorem card_fullFullBlockStateChoice
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) :
    Fintype.card {q : BlockStateChoice I a b //
      i ∈ fullBlocks q ∧ j ∈ fullBlocks q} =
      (Fintype.card I - 2).choose a *
      (Fintype.card I - 2 - a).choose b * 2 ^ b := by
  classical
  rw [Fintype.card_congr (fullFullStateEquivTwicePunctured i j hij a b),
    card_BlockStateChoice]
  have hcard₁ : Fintype.card {k : I // k ≠ i} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun k : I => k = i)]
    simp
  have hcard₂ : Fintype.card {k : {k : I // k ≠ i} //
      k ≠ (⟨j, hij.symm⟩ : {k : I // k ≠ i})} =
      Fintype.card I - 2 := by
    let j' : {k : I // k ≠ i} := ⟨j, hij.symm⟩
    change Fintype.card {k : {k : I // k ≠ i} // k ≠ j'} = _
    rw [Fintype.card_subtype_compl (fun k : {k : I // k ≠ i} => k = j')]
    simp [hcard₁]
    omega
  rw [hcard₂]

/-- The concrete full/full component among actual profile rows. -/
noncomputable def DifferentFullFullProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n) :=
  {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
    minimalBlockOf G himp p ∈
        fullBlocks (encodeBlockState G himp h2 a b c x) ∧
      minimalBlockOf G himp q ∈
        fullBlocks (encodeBlockState G himp h2 a b c x)}

/-- Transport of the concrete full/full component through the actual profile
encoder. -/
noncomputable def differentFullFullProfileEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n) :
    DifferentFullFullProfile G himp h2 a b c p q ≃
      {r : BlockStateChoice (MinimalBlockIndex G himp) a b //
        minimalBlockOf G himp p ∈ fullBlocks r ∧
        minimalBlockOf G himp q ∈ fullBlocks r} :=
  Equiv.subtypeEquiv (profileEquivBlockStateChoice G himp h2 a b c hsplit)
    (fun _ => Iff.rfl)

/-- In the full/full component both specified coordinates are genuinely true. -/
theorem differentFullFullProfile_pair_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n)
    (x : DifferentFullFullProfile G himp h2 a b c p q) :
    x.1.1 p = true ∧ x.1.1 q = true := by
  constructor
  · have hp := decodeBlockState_eq_true_of_mem_fullBlocks G himp h2
      (encodeBlockState G himp h2 a b c x.1) _ x.2.1 p
      (mem_minimalBlockOf G himp p)
    rw [decode_encodeBlockState G himp h2 a b c x.1] at hp
    exact hp
  · have hq := decodeBlockState_eq_true_of_mem_fullBlocks G himp h2
      (encodeBlockState G himp h2 a b c x.1) _ x.2.2 q
      (mem_minimalBlockOf G himp q)
    rw [decode_encodeBlockState G himp h2 a b c x.1] at hq
    exact hq

/-- Cardinality of the actual profile component where the two distinct
containing blocks are both full. -/
theorem card_DifferentFullFullProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    Nat.card (DifferentFullFullProfile G himp h2 a b c p q) =
      (blockCount G himp - 2).choose a *
      (blockCount G himp - 2 - a).choose b * 2 ^ b := by
  classical
  calc
    Nat.card (DifferentFullFullProfile G himp h2 a b c p q) =
        Nat.card {r : BlockStateChoice (MinimalBlockIndex G himp) a b //
          minimalBlockOf G himp p ∈ fullBlocks r ∧
          minimalBlockOf G himp q ∈ fullBlocks r} :=
      Nat.card_congr (differentFullFullProfileEquiv
        G himp h2 a b c hsplit p q)
    _ = Fintype.card {r : BlockStateChoice (MinimalBlockIndex G himp) a b //
          minimalBlockOf G himp p ∈ fullBlocks r ∧
          minimalBlockOf G himp q ∈ fullBlocks r} := Nat.card_eq_fintype_card
    _ = _ := by
      rw [card_fullFullBlockStateChoice _ _ hdiff]
      rfl

/-! ## Different-block full/singleton components -/

/-- A full/singleton state with the endpoint at the singleton block fixed. -/
def FullSingletonState (I : Type) [Fintype I] [DecidableEq I]
    (i j : I) (a b : Nat) (v : Fin 2) :=
  {r : BlockStateChoice I a b //
    i ∈ fullBlocks r ∧ ∃ hj : j ∈ singletonBlocks r, r.2.2 ⟨j, hj⟩ = v}

noncomputable instance fullSingletonStateFintype
    (I : Type) [Fintype I] [DecidableEq I] (i j : I) (a b : Nat) (v : Fin 2) :
    Fintype (FullSingletonState I i j a b v) := by
  classical
  unfold FullSingletonState
  infer_instance

/-- Delete a specified singleton block, including its forced endpoint choice. -/
noncomputable def restrictSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat)
    (q : BlockStateChoice I a b) (hj : j ∈ singletonBlocks q) (hb : 0 < b) :
    BlockStateChoice {k : I // k ≠ j} a (b - 1) := by
  classical
  let p : I → Prop := fun k => k ≠ j
  let Z : Finset {k : I // k ≠ j} := (zeroBlocks q).subtype p
  have hjZ : j ∉ zeroBlocks q := fun h =>
    Finset.disjoint_left.1 (zeroBlocks_disjoint_singletonBlocks q) h hj
  have hZcard : Z.card = a := by
    rw [Finset.card_subtype]
    have : (zeroBlocks q).filter p = zeroBlocks q := by
      ext k
      simp only [Finset.mem_filter, p]
      constructor
      · exact And.left
      · intro hk
        exact ⟨hk, fun h => hjZ (h ▸ hk)⟩
    rw [this, zeroBlocks_card]
  let Z' : (Finset.univ : Finset {k : I // k ≠ j}).powersetCard a :=
    ⟨Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hZcard⟩⟩
  let S : Finset {k : I // k ≠ j} := (singletonBlocks q).subtype p
  have hScard : S.card = b - 1 := by
    rw [Finset.card_subtype]
    have heq : (singletonBlocks q).filter p = (singletonBlocks q).erase j := by
      ext k
      simp [p, and_comm]
    rw [heq, Finset.card_erase_of_mem hj, singletonBlocks_card]
  have hSsub : S ⊆ (Finset.univ : Finset {k : I // k ≠ j}) \ Z := by
    intro k hk
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hz
    exact Finset.disjoint_left.1 (zeroBlocks_disjoint_singletonBlocks q)
      (Finset.mem_subtype.mp hz) (Finset.mem_subtype.mp hk)
  let S' : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z').powersetCard (b - 1) :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨Z', S', fun C => q.2.2 ⟨C.1.1, ?_⟩⟩
  exact Finset.mem_subtype.mp C.2

/-- Reinsert a singleton block with a prescribed endpoint choice. -/
noncomputable def extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 2)
    (hb : 0 < b)
    (r : BlockStateChoice {k : I // k ≠ j} a (b - 1)) :
    BlockStateChoice I a b := by
  classical
  let emb : {k : I // k ≠ j} ↪ I := Function.Embedding.subtype _
  let Z : Finset I := (zeroBlocks r).map emb
  have hZcard : Z.card = a := by simp [Z]
  let Z' : (Finset.univ : Finset I).powersetCard a :=
    ⟨Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hZcard⟩⟩
  let S0 : Finset I := (singletonBlocks r).map emb
  have hjS0 : j ∉ S0 := by
    intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp h
    exact k.2 hk
  let S : Finset I := insert j S0
  have hScard : S.card = b := by
    rw [Finset.card_insert_of_notMem hjS0]
    simp only [S0, Finset.card_map, singletonBlocks_card]
    omega
  have hSsub : S ⊆ (Finset.univ : Finset I) \ Z := by
    intro k hk
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [S, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · intro hz
      obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hz
      exact t.2 ht
    · intro hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨u, hu, htu⟩ := Finset.mem_map.mp hz
      have : u = t := Subtype.ext htu
      subst u
      exact Finset.disjoint_left.1 (zeroBlocks_disjoint_singletonBlocks r) hu ht
  let S' : ((Finset.univ : Finset I) \ Z').powersetCard b :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨Z', S', fun C => if h : C.1 = j then v else r.2.2 ⟨⟨C.1, h⟩, ?_⟩⟩
  have hm : C.1 ∈ S := C.2
  simp only [S, Finset.mem_insert] at hm
  have hm0 : C.1 ∈ S0 := hm.resolve_left h
  obtain ⟨t, ht, heq⟩ := Finset.mem_map.mp hm0
  have hteq : t = (⟨C.1, h⟩ : {k : I // k ≠ j}) := Subtype.ext heq
  simpa [hteq] using ht

@[simp] theorem zeroBlocks_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 2)
    (hb : 0 < b)
    (r : BlockStateChoice {k : I // k ≠ j} a (b - 1)) :
    zeroBlocks (extendSingletonState j a b v hb r) =
      (zeroBlocks r).map (Function.Embedding.subtype _) := by
  rfl

@[simp] theorem singletonBlocks_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 2)
    (hb : 0 < b)
    (r : BlockStateChoice {k : I // k ≠ j} a (b - 1)) :
    singletonBlocks (extendSingletonState j a b v hb r) =
      insert j ((singletonBlocks r).map (Function.Embedding.subtype _)) := by
  rfl

@[simp] theorem inserted_choice_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 2)
    (hb : 0 < b)
    (r : BlockStateChoice {k : I // k ≠ j} a (b - 1))
    (hj : j ∈ singletonBlocks (extendSingletonState j a b v hb r)) :
    (extendSingletonState j a b v hb r).2.2 ⟨j, hj⟩ = v := by
  classical
  simp [extendSingletonState]

theorem restrictSingletonState_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 2)
    (hb : 0 < b) (r : BlockStateChoice {k : I // k ≠ j} a (b - 1)) :
    restrictSingletonState j a b (extendSingletonState j a b v hb r)
      (by simp) hb = r := by
  classical
  rcases r with ⟨Z, S, choice⟩
  let lhs := restrictSingletonState j a b
    (extendSingletonState j a b v hb ⟨Z, S, choice⟩) (by simp) hb
  have hZ : lhs.1 = Z := by
    apply Subtype.ext
    ext k
    change k ∈ Finset.subtype (fun t : I => t ≠ j)
      (zeroBlocks (extendSingletonState j a b v hb ⟨Z, S, choice⟩)) ↔ k ∈ Z.1
    rw [zeroBlocks_extendSingletonState, Finset.mem_subtype]
    simp [zeroBlocks, k.2]
  apply Sigma.ext hZ
  let rr : Sigma fun T : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z.1).powersetCard
      (b - 1) => (T.1 → Fin 2) := hZ ▸ lhs.2
  have herr : HEq lhs.2 rr := by
    dsimp only [rr]
    exact (eqRec_heq
      (φ := fun Z : (Finset.univ : Finset {k : I // k ≠ j}).powersetCard a =>
        Sigma fun T : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z.1).powersetCard
          (b - 1) => (T.1 → Fin 2)) hZ lhs.2).symm
  apply herr.trans
  apply heq_of_eq
  have hSval : lhs.2.1.1 = S.1 := by
    ext k
    change k ∈ Finset.subtype (fun t : I => t ≠ j)
      (singletonBlocks (extendSingletonState j a b v hb ⟨Z, S, choice⟩)) ↔ k ∈ S.1
    rw [singletonBlocks_extendSingletonState, Finset.mem_subtype]
    simp [singletonBlocks, k.2]
  have transport_outer_fst_val
      (Z Z' : (Finset.univ : Finset {k : I // k ≠ j}).powersetCard a)
      (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z.1).powersetCard
        (b - 1) => (T.1 → Fin 2)) : (hz ▸ u).1.1 = u.1.1 := by
    subst Z'
    rfl
  have hS : rr.1 = S := by
    apply Subtype.ext
    exact (transport_outer_fst_val lhs.1 Z hZ lhs.2).trans hSval
  apply Sigma.ext hS
  let t : S.1 → Fin 2 := hS ▸ rr.2
  have hert : HEq rr.2 t := by
    dsimp only [t]
    exact (eqRec_heq
      (φ := fun T : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z.1).powersetCard
        (b - 1) => (T.1 → Fin 2)) hS rr.2).symm
  apply hert.trans
  apply heq_of_eq
  have transport_choice_apply
      (Z Z' : (Finset.univ : Finset {k : I // k ≠ j}).powersetCard a)
      (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z.1).powersetCard
        (b - 1) => (T.1 → Fin 2))
      (T' : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z'.1).powersetCard (b - 1))
      (hs : (hz ▸ u).1 = T') (C : {k : I // k ≠ j})
      (hC : C ∈ u.1.1) (hC' : C ∈ T'.1) :
      Eq.rec (motive := fun T _ => T.1 → Fin 2) (hz ▸ u).2 hs
          (⟨C, hC'⟩ : T'.1) =
        u.2 (⟨C, hC⟩ : u.1.1) := by
    subst Z'
    simp at hs ⊢
    subst T'
    rfl
  funext C
  dsimp only [t, rr]
  rw [transport_choice_apply lhs.1 Z hZ lhs.2 S hS C.1
    (by rw [hSval]; exact C.2) C.2]
  simp [lhs, restrictSingletonState, extendSingletonState, C.1.2]

/-- Reinserting a deleted singleton recovers a state when its endpoint is the
prescribed one. -/
theorem extendSingletonState_restrictSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 2)
    (hb : 0 < b) (q : BlockStateChoice I a b)
    (hj : j ∈ singletonBlocks q) (hv : q.2.2 ⟨j, hj⟩ = v) :
    extendSingletonState j a b v hb (restrictSingletonState j a b q hj hb) = q := by
  classical
  rcases q with ⟨Z, S, choice⟩
  let lhs := extendSingletonState j a b v hb
    (restrictSingletonState j a b ⟨Z, S, choice⟩ hj hb)
  have hjZ : j ∉ Z.1 := fun h =>
    Finset.disjoint_left.1 (zeroBlocks_disjoint_singletonBlocks ⟨Z, S, choice⟩) h hj
  have hZ : lhs.1 = Z := by
    apply Subtype.ext
    ext k
    change k ∈ (zeroBlocks (restrictSingletonState j a b ⟨Z, S, choice⟩ hj hb)).map
      (Function.Embedding.subtype _) ↔ k ∈ Z.1
    rw [Finset.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Finset.mem_subtype.mp ht
    · intro hk
      exact ⟨⟨k, fun h => hjZ (h ▸ hk)⟩, Finset.mem_subtype.mpr hk, rfl⟩
  apply Sigma.ext hZ
  let rr : Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
      (T.1 → Fin 2) := hZ ▸ lhs.2
  have herr : HEq lhs.2 rr := by
    dsimp only [rr]
    exact (eqRec_heq
      (φ := fun Z : (Finset.univ : Finset I).powersetCard a =>
        Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
          (T.1 → Fin 2)) hZ lhs.2).symm
  apply herr.trans
  apply heq_of_eq
  have hSval : lhs.2.1.1 = S.1 := by
    ext k
    change k ∈ insert j ((singletonBlocks
      (restrictSingletonState j a b ⟨Z, S, choice⟩ hj hb)).map
        (Function.Embedding.subtype _)) ↔ k ∈ S.1
    constructor
    · intro hk
      simp only [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exact hj
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hk
        exact Finset.mem_subtype.mp ht
    · intro hk
      by_cases h : k = j
      · simp [h]
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_map.mpr ⟨⟨k, h⟩, Finset.mem_subtype.mpr hk, rfl⟩
  have transport_outer_fst_val
      (Z Z' : (Finset.univ : Finset I).powersetCard a) (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
        (T.1 → Fin 2)) : (hz ▸ u).1.1 = u.1.1 := by
    subst Z'
    rfl
  have hS : rr.1 = S := by
    apply Subtype.ext
    exact (transport_outer_fst_val lhs.1 Z hZ lhs.2).trans hSval
  apply Sigma.ext hS
  let t : S.1 → Fin 2 := hS ▸ rr.2
  have hert : HEq rr.2 t := by
    dsimp only [t]
    exact (eqRec_heq
      (φ := fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
        (T.1 → Fin 2)) hS rr.2).symm
  apply hert.trans
  apply heq_of_eq
  have transport_choice_apply
      (Z Z' : (Finset.univ : Finset I).powersetCard a) (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
        (T.1 → Fin 2))
      (T' : ((Finset.univ : Finset I) \ Z'.1).powersetCard b)
      (hs : (hz ▸ u).1 = T') (C : I)
      (hC : C ∈ u.1.1) (hC' : C ∈ T'.1) :
      Eq.rec (motive := fun T _ => T.1 → Fin 2) (hz ▸ u).2 hs
          (⟨C, hC'⟩ : T'.1) = u.2 (⟨C, hC⟩ : u.1.1) := by
    subst Z'
    simp at hs ⊢
    subst T'
    rfl
  funext C
  dsimp only [t, rr]
  rw [transport_choice_apply lhs.1 Z hZ lhs.2 S hS C.1
    (by rw [hSval]; exact C.2) C.2]
  by_cases hCj : C.1 = j
  · have hCe : C = (⟨j, hj⟩ : S.1) := Subtype.ext hCj
    subst C
    simpa [lhs, extendSingletonState] using hv.symm
  · simp [lhs, extendSingletonState, restrictSingletonState, hCj]

@[simp] theorem mem_fullBlocks_restrictSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat)
    (q : BlockStateChoice I a b) (hj : j ∈ singletonBlocks q) (hb : 0 < b)
    (k : {k : I // k ≠ j}) :
    k ∈ fullBlocks (restrictSingletonState j a b q hj hb) ↔ k.1 ∈ fullBlocks q := by
  classical
  rw [mem_fullBlocks_iff, mem_fullBlocks_iff]
  change (k ∉ Finset.subtype (fun t : I => t ≠ j) (zeroBlocks q) ∧
    k ∉ Finset.subtype (fun t : I => t ≠ j) (singletonBlocks q)) ↔ _
  simp

@[simp] theorem mem_fullBlocks_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 2)
    (hb : 0 < b) (r : BlockStateChoice {k : I // k ≠ j} a (b - 1))
    (k : {k : I // k ≠ j}) :
    k.1 ∈ fullBlocks (extendSingletonState j a b v hb r) ↔ k ∈ fullBlocks r := by
  classical
  rw [mem_fullBlocks_iff, mem_fullBlocks_iff]
  simp [k.2]

/-- Delete the singleton block and then the distinct full block. -/
noncomputable def fullSingletonStateEquivTwicePunctured
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) (v : Fin 2) (hb : 0 < b) :
    FullSingletonState I i j a b v ≃
      BlockStateChoice {k : {k : I // k ≠ j} //
        k ≠ (⟨i, hij⟩ : {k : I // k ≠ j})} a (b - 1) where
  toFun q :=
    let i' : {k : I // k ≠ j} := ⟨i, hij⟩
    let qj := restrictSingletonState j a b q.1 q.2.2.choose hb
    restrictFullState i' a (b - 1) qj
      ((mem_fullBlocks_restrictSingletonState j a b q.1 q.2.2.choose hb i').2 q.2.1)
  invFun r :=
    let i' : {k : I // k ≠ j} := ⟨i, hij⟩
    let qj := extendPuncturedState i' a (b - 1) r
    let q := extendSingletonState j a b v hb qj
    ⟨q, by
      constructor
      · exact (mem_fullBlocks_extendSingletonState j a b v hb qj i').2
          (inserted_mem_fullBlocks_extendPuncturedState i' a (b - 1) r)
      · let hjq : j ∈ singletonBlocks q := by simp [q]
        exact ⟨hjq, inserted_choice_extendSingletonState j a b v hb qj hjq⟩⟩
  left_inv q := by
    apply Subtype.ext
    dsimp only
    rw [extendPuncturedState_restrictFullState]
    exact extendSingletonState_restrictSingletonState j a b v hb q.1
      q.2.2.choose q.2.2.choose_spec
  right_inv r := by
    dsimp only
    simp only [restrictSingletonState_extendSingletonState,
      restrictFullState_extendPuncturedState]

/-- Generic oriented full/singleton count with the singleton endpoint fixed. -/
theorem card_fullSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) (v : Fin 2) (hb : 0 < b) :
    Fintype.card (FullSingletonState I i j a b v) =
      (Fintype.card I - 2).choose a *
      (Fintype.card I - 2 - a).choose (b - 1) * 2 ^ (b - 1) := by
  classical
  rw [Fintype.card_congr (fullSingletonStateEquivTwicePunctured i j hij a b v hb),
    card_BlockStateChoice]
  have hcard₁ : Fintype.card {k : I // k ≠ j} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun k : I => k = j)]
    simp
  have hcard₂ : Fintype.card {k : {k : I // k ≠ j} //
      k ≠ (⟨i, hij⟩ : {k : I // k ≠ j})} = Fintype.card I - 2 := by
    rw [Fintype.card_subtype_compl
      (fun k : {k : I // k ≠ j} => k = (⟨i, hij⟩ : {k : I // k ≠ j}))]
    simp [hcard₁]
    omega
  rw [hcard₂]

/-- Actual profile rows with the block of `p` full and the block of `q`
singleton, whose true endpoint is `q`. -/
noncomputable def DifferentFullSingletonProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n) :=
  {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
    minimalBlockOf G himp p ∈ fullBlocks (encodeBlockState G himp h2 a b c x) ∧
    ∃ hq : minimalBlockOf G himp q ∈
        singletonBlocks (encodeBlockState G himp h2 a b c x),
      (encodeBlockState G himp h2 a b c x).2.2 ⟨minimalBlockOf G himp q, hq⟩ =
        minimalBlockEndpointEquiv G himp h2 (minimalBlockOf G himp q)
          ⟨q, mem_minimalBlockOf G himp q⟩}

/-- Concrete transport of an oriented full/singleton component. -/
noncomputable def differentFullSingletonProfileEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n) :
    DifferentFullSingletonProfile G himp h2 a b c p q ≃
      FullSingletonState (MinimalBlockIndex G himp)
        (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
        (minimalBlockEndpointEquiv G himp h2 (minimalBlockOf G himp q)
          ⟨q, mem_minimalBlockOf G himp q⟩) :=
  Equiv.subtypeEquiv (profileEquivBlockStateChoice G himp h2 a b c hsplit)
    (fun _ => Iff.rfl)

/-- Both named coordinates are true in an oriented full/singleton component. -/
theorem differentFullSingletonProfile_pair_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n)
    (x : DifferentFullSingletonProfile G himp h2 a b c p q) :
    x.1.1 p = true ∧ x.1.1 q = true := by
  constructor
  · have hp := decodeBlockState_eq_true_of_mem_fullBlocks G himp h2
      (encodeBlockState G himp h2 a b c x.1) _ x.2.1 p
      (mem_minimalBlockOf G himp p)
    rw [decode_encodeBlockState G himp h2 a b c x.1] at hp
    exact hp
  · obtain ⟨hq, hchoice⟩ := x.2.2
    have htrue := (decodeBlockState_eq_true_iff_of_mem_singletonBlocks G himp h2
      (encodeBlockState G himp h2 a b c x.1) _ hq q
      (mem_minimalBlockOf G himp q)).2 hchoice.symm
    rw [decode_encodeBlockState G himp h2 a b c x.1] at htrue
    exact htrue

/-- Cardinality of one concrete full/singleton orientation. -/
theorem card_DifferentFullSingletonProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) (hb : 0 < b) :
    Nat.card (DifferentFullSingletonProfile G himp h2 a b c p q) =
      (blockCount G himp - 2).choose a *
      (blockCount G himp - 2 - a).choose (b - 1) * 2 ^ (b - 1) := by
  classical
  calc
    Nat.card (DifferentFullSingletonProfile G himp h2 a b c p q) =
        Nat.card (FullSingletonState (MinimalBlockIndex G himp)
          (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
          (minimalBlockEndpointEquiv G himp h2 (minimalBlockOf G himp q)
            ⟨q, mem_minimalBlockOf G himp q⟩)) :=
      Nat.card_congr (differentFullSingletonProfileEquiv G himp h2 a b c hsplit p q)
    _ = Fintype.card (FullSingletonState (MinimalBlockIndex G himp)
          (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
          (minimalBlockEndpointEquiv G himp h2 (minimalBlockOf G himp q)
            ⟨q, mem_minimalBlockOf G himp q⟩)) := Nat.card_eq_fintype_card
    _ = _ := by
      rw [card_fullSingletonState _ _ hdiff _ _ _ hb]
      rfl

/-- A full/singleton component is empty when there are no singleton blocks. -/
theorem differentFullSingletonProfile_isEmpty_of_b_eq_zero
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n)
    (hb : b = 0) :
    IsEmpty (DifferentFullSingletonProfile G himp h2 a b c p q) := by
  constructor
  intro x
  obtain ⟨hq, _⟩ := x.2.2
  have hpos : 0 < (singletonBlocks
      (encodeBlockState G himp h2 a b c x.1)).card :=
    Finset.card_pos.mpr ⟨_, hq⟩
  rw [singletonBlocks_card, hb] at hpos
  omega

/-- Boundary-safe cardinality of one full/singleton orientation. -/
theorem card_DifferentFullSingletonProfile_guarded
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    Nat.card (DifferentFullSingletonProfile G himp h2 a b c p q) =
      if 1 ≤ b then
        (blockCount G himp - 2).choose a *
        (blockCount G himp - 2 - a).choose (b - 1) * 2 ^ (b - 1)
      else 0 := by
  by_cases hb : 1 ≤ b
  · rw [if_pos hb]
    exact card_DifferentFullSingletonProfile G himp h2 a b c hsplit p q hdiff hb
  · have hb0 : b = 0 := by omega
    rw [if_neg hb]
    exact Nat.card_eq_zero.mpr
      (Or.inl (differentFullSingletonProfile_isEmpty_of_b_eq_zero
        G himp h2 a b c p q hb0))

/-- The reverse orientation has the same concrete count. -/
theorem card_DifferentSingletonFullProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) (hb : 0 < b) :
    Nat.card (DifferentFullSingletonProfile G himp h2 a b c q p) =
      (blockCount G himp - 2).choose a *
      (blockCount G himp - 2 - a).choose (b - 1) * 2 ^ (b - 1) :=
  card_DifferentFullSingletonProfile G himp h2 a b c hsplit q p hdiff.symm hb

/-! ## Different-block singleton/singleton component -/

/-- A block state in which two specified, distinct singleton blocks have
prescribed endpoint choices. -/
def SingletonSingletonState (I : Type) [Fintype I] [DecidableEq I]
    (i j : I) (a b : Nat) (v w : Fin 2) :=
  {r : BlockStateChoice I a b //
    (∃ hi : i ∈ singletonBlocks r, r.2.2 ⟨i, hi⟩ = v) ∧
    (∃ hj : j ∈ singletonBlocks r, r.2.2 ⟨j, hj⟩ = w)}

noncomputable instance singletonSingletonStateFintype
    (I : Type) [Fintype I] [DecidableEq I] (i j : I) (a b : Nat) (v w : Fin 2) :
    Fintype (SingletonSingletonState I i j a b v w) := by
  classical
  unfold SingletonSingletonState
  infer_instance

@[simp] theorem mem_singletonBlocks_restrictSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat)
    (q : BlockStateChoice I a b) (hj : j ∈ singletonBlocks q) (hb : 0 < b)
    (k : {k : I // k ≠ j}) :
    k ∈ singletonBlocks (restrictSingletonState j a b q hj hb) ↔
      k.1 ∈ singletonBlocks q := by
  classical
  change k ∈ Finset.subtype (fun t : I => t ≠ j) (singletonBlocks q) ↔ _
  simp

theorem choice_restrictSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat)
    (q : BlockStateChoice I a b) (hj : j ∈ singletonBlocks q) (hb : 0 < b)
    (k : {k : I // k ≠ j})
    (hk : k ∈ singletonBlocks (restrictSingletonState j a b q hj hb)) :
    (restrictSingletonState j a b q hj hb).2.2 ⟨k, hk⟩ =
      q.2.2 ⟨k.1, (mem_singletonBlocks_restrictSingletonState
        j a b q hj hb k).1 hk⟩ := by
  rfl

@[simp] theorem mem_singletonBlocks_extendSingletonState_of_ne
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 2)
    (hb : 0 < b) (r : BlockStateChoice {k : I // k ≠ j} a (b - 1))
    (k : {k : I // k ≠ j}) :
    k.1 ∈ singletonBlocks (extendSingletonState j a b v hb r) ↔
      k ∈ singletonBlocks r := by
  classical
  rw [singletonBlocks_extendSingletonState]
  simp [k.2]

theorem choice_extendSingletonState_of_ne
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 2)
    (hb : 0 < b) (r : BlockStateChoice {k : I // k ≠ j} a (b - 1))
    (k : {k : I // k ≠ j})
    (hk : k.1 ∈ singletonBlocks (extendSingletonState j a b v hb r)) :
    (extendSingletonState j a b v hb r).2.2 ⟨k.1, hk⟩ =
      r.2.2 ⟨k, (mem_singletonBlocks_extendSingletonState_of_ne
        j a b v hb r k).1 hk⟩ := by
  classical
  simp [extendSingletonState, k.2]

/-- Deleting two specified singleton blocks, with their endpoint choices fixed,
is an equivalence with an unrestricted state on the twice-punctured type. -/
noncomputable def singletonSingletonStateEquivTwicePunctured
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) (v w : Fin 2) (hb : 2 ≤ b) :
    SingletonSingletonState I i j a b v w ≃
      BlockStateChoice {k : {k : I // k ≠ j} //
        k ≠ (⟨i, hij⟩ : {k : I // k ≠ j})} a (b - 2) where
  toFun q :=
    let i' : {k : I // k ≠ j} := ⟨i, hij⟩
    let qj := restrictSingletonState j a b q.1 q.2.2.choose (by omega)
    restrictSingletonState i' a (b - 1) qj
      ((mem_singletonBlocks_restrictSingletonState
        j a b q.1 q.2.2.choose (by omega) i').2 q.2.1.choose) (by omega)
  invFun r :=
    let i' : {k : I // k ≠ j} := ⟨i, hij⟩
    let qj := extendSingletonState i' a (b - 1) v (by omega) r
    let q := extendSingletonState j a b w (by omega) qj
    ⟨q, by
      constructor
      · let hiqj : i' ∈ singletonBlocks qj := by simp [qj]
        let hiq : i ∈ singletonBlocks q :=
          (mem_singletonBlocks_extendSingletonState_of_ne
            j a b w (by omega) qj i').2 hiqj
        refine ⟨hiq, ?_⟩
        rw [choice_extendSingletonState_of_ne j a b w (by omega) qj i' hiq]
        exact inserted_choice_extendSingletonState i' a (b - 1) v
          (by omega) r hiqj
      · let hjq : j ∈ singletonBlocks q := by simp [q]
        exact ⟨hjq, inserted_choice_extendSingletonState j a b w
          (by omega) qj hjq⟩⟩
  left_inv q := by
    apply Subtype.ext
    let i' : {k : I // k ≠ j} := ⟨i, hij⟩
    let hj : j ∈ singletonBlocks q.1 := q.2.2.choose
    let qj := restrictSingletonState j a b q.1 hj (by omega)
    let hiqj : i' ∈ singletonBlocks qj :=
      (mem_singletonBlocks_restrictSingletonState
        j a b q.1 hj (by omega) i').2 q.2.1.choose
    have hvi : qj.2.2 ⟨i', hiqj⟩ = v := by
      rw [choice_restrictSingletonState]
      exact q.2.1.choose_spec
    change extendSingletonState j a b w (by omega)
      (extendSingletonState i' a (b - 1) v (by omega)
        (restrictSingletonState i' a (b - 1) qj hiqj (by omega))) = q.1
    rw [extendSingletonState_restrictSingletonState i' a (b - 1) v
      (by omega) qj hiqj hvi]
    exact extendSingletonState_restrictSingletonState j a b w (by omega) q.1
      hj q.2.2.choose_spec
  right_inv r := by
    dsimp only
    simp only [restrictSingletonState_extendSingletonState]

/-- Generic count for two specified distinct singleton blocks with both endpoint
choices fixed. -/
theorem card_singletonSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) (v w : Fin 2) (hb : 2 ≤ b) :
    Fintype.card (SingletonSingletonState I i j a b v w) =
      (Fintype.card I - 2).choose a *
      (Fintype.card I - 2 - a).choose (b - 2) * 2 ^ (b - 2) := by
  classical
  rw [Fintype.card_congr
    (singletonSingletonStateEquivTwicePunctured i j hij a b v w hb),
    card_BlockStateChoice]
  have hcard₁ : Fintype.card {k : I // k ≠ j} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun k : I => k = j)]
    simp
  have hcard₂ : Fintype.card {k : {k : I // k ≠ j} //
      k ≠ (⟨i, hij⟩ : {k : I // k ≠ j})} = Fintype.card I - 2 := by
    rw [Fintype.card_subtype_compl
      (fun k : {k : I // k ≠ j} => k = (⟨i, hij⟩ : {k : I // k ≠ j}))]
    simp [hcard₁]
    omega
  rw [hcard₂]

/-- Actual profile rows where the distinct blocks containing `p` and `q` are
singleton, with true endpoints respectively `p` and `q`. -/
noncomputable def DifferentSingletonSingletonProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n) :=
  {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
    (∃ hp : minimalBlockOf G himp p ∈
        singletonBlocks (encodeBlockState G himp h2 a b c x),
      (encodeBlockState G himp h2 a b c x).2.2 ⟨_, hp⟩ =
        minimalBlockEndpointEquiv G himp h2 _ ⟨p, mem_minimalBlockOf G himp p⟩) ∧
    (∃ hq : minimalBlockOf G himp q ∈
        singletonBlocks (encodeBlockState G himp h2 a b c x),
      (encodeBlockState G himp h2 a b c x).2.2 ⟨_, hq⟩ =
        minimalBlockEndpointEquiv G himp h2 _ ⟨q, mem_minimalBlockOf G himp q⟩)}

noncomputable def differentSingletonSingletonProfileEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n) :
    DifferentSingletonSingletonProfile G himp h2 a b c p q ≃
      SingletonSingletonState (MinimalBlockIndex G himp)
        (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
        (minimalBlockEndpointEquiv G himp h2 _ ⟨p, mem_minimalBlockOf G himp p⟩)
        (minimalBlockEndpointEquiv G himp h2 _ ⟨q, mem_minimalBlockOf G himp q⟩) :=
  Equiv.subtypeEquiv (profileEquivBlockStateChoice G himp h2 a b c hsplit)
    (fun _ => Iff.rfl)

/-- Both named coordinates are true in the concrete singleton/singleton
component. -/
theorem differentSingletonSingletonProfile_pair_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n)
    (x : DifferentSingletonSingletonProfile G himp h2 a b c p q) :
    x.1.1 p = true ∧ x.1.1 q = true := by
  constructor
  · obtain ⟨hp, hchoice⟩ := x.2.1
    have htrue := (decodeBlockState_eq_true_iff_of_mem_singletonBlocks G himp h2
      (encodeBlockState G himp h2 a b c x.1) _ hp p
      (mem_minimalBlockOf G himp p)).2 hchoice.symm
    rw [decode_encodeBlockState G himp h2 a b c x.1] at htrue
    exact htrue
  · obtain ⟨hq, hchoice⟩ := x.2.2
    have htrue := (decodeBlockState_eq_true_iff_of_mem_singletonBlocks G himp h2
      (encodeBlockState G himp h2 a b c x.1) _ hq q
      (mem_minimalBlockOf G himp q)).2 hchoice.symm
    rw [decode_encodeBlockState G himp h2 a b c x.1] at htrue
    exact htrue

/-- Cardinality of the concrete singleton/singleton component. -/
theorem card_DifferentSingletonSingletonProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) (hb : 2 ≤ b) :
    Nat.card (DifferentSingletonSingletonProfile G himp h2 a b c p q) =
      (blockCount G himp - 2).choose a *
      (blockCount G himp - 2 - a).choose (b - 2) * 2 ^ (b - 2) := by
  classical
  calc
    Nat.card (DifferentSingletonSingletonProfile G himp h2 a b c p q) =
        Nat.card (SingletonSingletonState (MinimalBlockIndex G himp)
          (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
          (minimalBlockEndpointEquiv G himp h2 _ ⟨p, mem_minimalBlockOf G himp p⟩)
          (minimalBlockEndpointEquiv G himp h2 _ ⟨q, mem_minimalBlockOf G himp q⟩)) :=
      Nat.card_congr (differentSingletonSingletonProfileEquiv
        G himp h2 a b c hsplit p q)
    _ = Fintype.card (SingletonSingletonState (MinimalBlockIndex G himp)
          (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
          (minimalBlockEndpointEquiv G himp h2 _ ⟨p, mem_minimalBlockOf G himp p⟩)
          (minimalBlockEndpointEquiv G himp h2 _ ⟨q, mem_minimalBlockOf G himp q⟩)) :=
      Nat.card_eq_fintype_card
    _ = _ := by
      rw [card_singletonSingletonState _ _ hdiff _ _ _ _ hb]
      rfl

/-- A singleton/singleton component on two distinct specified blocks is empty
when fewer than two singleton blocks are available. -/
theorem differentSingletonSingletonProfile_isEmpty_of_b_lt_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q)
    (hb : b < 2) :
    IsEmpty (DifferentSingletonSingletonProfile G himp h2 a b c p q) := by
  constructor
  intro x
  obtain ⟨hp, _⟩ := x.2.1
  obtain ⟨hq, _⟩ := x.2.2
  have hcard : 1 < (singletonBlocks
      (encodeBlockState G himp h2 a b c x.1)).card :=
    Finset.one_lt_card.mpr ⟨_, hp, _, hq, hdiff⟩
  rw [singletonBlocks_card] at hcard
  omega

/-- Boundary-safe cardinality of the singleton/singleton component. -/
theorem card_DifferentSingletonSingletonProfile_guarded
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    Nat.card (DifferentSingletonSingletonProfile G himp h2 a b c p q) =
      if 2 ≤ b then
        (blockCount G himp - 2).choose a *
        (blockCount G himp - 2 - a).choose (b - 2) * 2 ^ (b - 2)
      else 0 := by
  by_cases hb : 2 ≤ b
  · rw [if_pos hb]
    exact card_DifferentSingletonSingletonProfile G himp h2 a b c
      hsplit p q hdiff hb
  · rw [if_neg hb]
    exact Nat.card_eq_zero.mpr
      (Or.inl (differentSingletonSingletonProfile_isEmpty_of_b_lt_two
        G himp h2 a b c p q hdiff (by omega)))

/-- The two concrete orientations are disjoint: a specified block cannot be
both full and singleton in one encoded profile row. -/
theorem differentFullSingleton_orientations_disjoint
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n) :
    Disjoint
      {x : {x : BoolSeq n // x ∈ Profile G himp a b c} |
        minimalBlockOf G himp p ∈ fullBlocks (encodeBlockState G himp h2 a b c x) ∧
        ∃ hq : minimalBlockOf G himp q ∈ singletonBlocks
            (encodeBlockState G himp h2 a b c x),
          (encodeBlockState G himp h2 a b c x).2.2 ⟨_, hq⟩ =
            minimalBlockEndpointEquiv G himp h2 _ ⟨q, mem_minimalBlockOf G himp q⟩}
      {x : {x : BoolSeq n // x ∈ Profile G himp a b c} |
        minimalBlockOf G himp q ∈ fullBlocks (encodeBlockState G himp h2 a b c x) ∧
        ∃ hp : minimalBlockOf G himp p ∈ singletonBlocks
            (encodeBlockState G himp h2 a b c x),
          (encodeBlockState G himp h2 a b c x).2.2 ⟨_, hp⟩ =
            minimalBlockEndpointEquiv G himp h2 _ ⟨p, mem_minimalBlockOf G himp p⟩} := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨hpfull, _⟩ := hx
  obtain ⟨_, hp, _⟩ := hy
  exact ((mem_fullBlocks_iff _ _).mp hpfull).2 hp

/-! ## Exhaustive assembly of the four different-block components -/

/-- If a coordinate of an actual profile row is true, its encoded block is
either full, or singleton with that coordinate as its selected endpoint. -/
theorem full_or_selectedSingleton_of_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ Profile G himp a b c}) (p : Fin n)
    (hp : x.1 p = true) :
    minimalBlockOf G himp p ∈ fullBlocks (encodeBlockState G himp h2 a b c x) ∨
      ∃ hS : minimalBlockOf G himp p ∈
          singletonBlocks (encodeBlockState G himp h2 a b c x),
        (encodeBlockState G himp h2 a b c x).2.2 ⟨_, hS⟩ =
          minimalBlockEndpointEquiv G himp h2 _ ⟨p, mem_minimalBlockOf G himp p⟩ := by
  classical
  let r := encodeBlockState G himp h2 a b c x
  by_cases hF : minimalBlockOf G himp p ∈ fullBlocks r
  · exact Or.inl hF
  · right
    have hnZ : minimalBlockOf G himp p ∉ zeroBlocks r := by
      intro hZ
      have hf := decodeBlockState_eq_false_of_mem_zeroBlocks G himp h2 r
        (minimalBlockOf G himp p) hZ p (mem_minimalBlockOf G himp p)
      rw [show decodeBlockState G himp h2 r = x.1 by
        exact decode_encodeBlockState G himp h2 a b c x] at hf
      exact Bool.noConfusion (hf.symm.trans hp)
    have hS : minimalBlockOf G himp p ∈ singletonBlocks r := by
      by_contra hnS
      exact hF ((mem_fullBlocks_iff r _).2 ⟨hnZ, hnS⟩)
    refine ⟨hS, ?_⟩
    have ht := (decodeBlockState_eq_true_iff_of_mem_singletonBlocks G himp h2 r
      (minimalBlockOf G himp p) hS p (mem_minimalBlockOf G himp p)).1 ?_
    · exact ht.symm
    · rw [show decodeBlockState G himp h2 r = x.1 by
        exact decode_encodeBlockState G himp h2 a b c x]
      exact hp

/-- The pair-containing rows of a different-block profile are exactly the four
possibilities full/full, full/singleton, singleton/full, and
singleton/singleton.  The nested sum makes disjointness part of the type. -/
noncomputable def differentPairProfileEquivFourComponents
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n) :
    {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
      x.1 p = true ∧ x.1 q = true} ≃
      DifferentFullFullProfile G himp h2 a b c p q ⊕
        (DifferentFullSingletonProfile G himp h2 a b c p q ⊕
          (DifferentFullSingletonProfile G himp h2 a b c q p ⊕
            DifferentSingletonSingletonProfile G himp h2 a b c p q)) := by
  classical
  let toFun : {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
      x.1 p = true ∧ x.1 q = true} →
      DifferentFullFullProfile G himp h2 a b c p q ⊕
        (DifferentFullSingletonProfile G himp h2 a b c p q ⊕
          (DifferentFullSingletonProfile G himp h2 a b c q p ⊕
            DifferentSingletonSingletonProfile G himp h2 a b c p q)) := fun x =>
    if hpF : minimalBlockOf G himp p ∈
        fullBlocks (encodeBlockState G himp h2 a b c x.1) then
      if hqF : minimalBlockOf G himp q ∈
          fullBlocks (encodeBlockState G himp h2 a b c x.1) then
        Sum.inl ⟨x.1, hpF, hqF⟩
      else
        Sum.inr (Sum.inl ⟨x.1, hpF,
          (full_or_selectedSingleton_of_true G himp h2 a b c x.1 q x.2.2).resolve_left hqF⟩)
    else
      if hqF : minimalBlockOf G himp q ∈
          fullBlocks (encodeBlockState G himp h2 a b c x.1) then
        Sum.inr (Sum.inr (Sum.inl ⟨x.1, hqF,
          (full_or_selectedSingleton_of_true G himp h2 a b c x.1 p x.2.1).resolve_left hpF⟩))
      else
        Sum.inr (Sum.inr (Sum.inr ⟨x.1,
          (full_or_selectedSingleton_of_true G himp h2 a b c x.1 p x.2.1).resolve_left hpF,
          (full_or_selectedSingleton_of_true G himp h2 a b c x.1 q x.2.2).resolve_left hqF⟩))
  let invFun : DifferentFullFullProfile G himp h2 a b c p q ⊕
        (DifferentFullSingletonProfile G himp h2 a b c p q ⊕
          (DifferentFullSingletonProfile G himp h2 a b c q p ⊕
            DifferentSingletonSingletonProfile G himp h2 a b c p q)) →
      {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
        x.1 p = true ∧ x.1 q = true}
    | Sum.inl x => ⟨x.1, differentFullFullProfile_pair_true G himp h2 a b c p q x⟩
    | Sum.inr (Sum.inl x) =>
        ⟨x.1, differentFullSingletonProfile_pair_true G himp h2 a b c p q x⟩
    | Sum.inr (Sum.inr (Sum.inl x)) =>
        ⟨x.1, (differentFullSingletonProfile_pair_true
          G himp h2 a b c q p x).symm⟩
    | Sum.inr (Sum.inr (Sum.inr x)) =>
        ⟨x.1, differentSingletonSingletonProfile_pair_true G himp h2 a b c p q x⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro x
    by_cases hpF : minimalBlockOf G himp p ∈
        fullBlocks (encodeBlockState G himp h2 a b c x.1)
    · by_cases hqF : minimalBlockOf G himp q ∈
          fullBlocks (encodeBlockState G himp h2 a b c x.1)
      · simp only [toFun, dif_pos hpF, dif_pos hqF, invFun]
      · simp only [toFun, dif_pos hpF, dif_neg hqF, invFun]
    · by_cases hqF : minimalBlockOf G himp q ∈
          fullBlocks (encodeBlockState G himp h2 a b c x.1)
      · simp only [toFun, dif_neg hpF, dif_pos hqF, invFun]
      · simp only [toFun, dif_neg hpF, dif_neg hqF, invFun]
  · intro y
    rcases y with x | x
    · simp only [invFun, toFun]
      rw [dif_pos x.2.1, dif_pos x.2.2]
      congr 1
    · rcases x with x | x
      · have hnq : minimalBlockOf G himp q ∉
            fullBlocks (encodeBlockState G himp h2 a b c x.1) := by
          intro hqF
          exact ((mem_fullBlocks_iff _ _).mp hqF).2 x.2.2.choose
        simp only [invFun, toFun]
        rw [dif_pos x.2.1, dif_neg hnq]
        congr 1
      · rcases x with x | x
        · have hnp : minimalBlockOf G himp p ∉
              fullBlocks (encodeBlockState G himp h2 a b c x.1) := by
            intro hpF
            exact ((mem_fullBlocks_iff _ _).mp hpF).2 x.2.2.choose
          simp only [invFun, toFun]
          rw [dif_neg hnp, dif_pos x.2.1]
          congr 1
        · have hnp : minimalBlockOf G himp p ∉
              fullBlocks (encodeBlockState G himp h2 a b c x.1) := by
            intro hpF
            exact ((mem_fullBlocks_iff _ _).mp hpF).2 x.2.1.choose
          have hnq : minimalBlockOf G himp q ∉
              fullBlocks (encodeBlockState G himp h2 a b c x.1) := by
            intro hqF
            exact ((mem_fullBlocks_iff _ _).mp hqF).2 x.2.2.choose
          simp only [invFun, toFun]
          rw [dif_neg hnp, dif_neg hnq]
          congr 1

/-- Cardinality of the pair-containing profile subtype as the sum of the four
concrete, disjoint components. -/
theorem card_differentPairProfile_eq_fourComponents
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat) (p q : Fin n) :
    Nat.card {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
        x.1 p = true ∧ x.1 q = true} =
      Nat.card (DifferentFullFullProfile G himp h2 a b c p q) +
      Nat.card (DifferentFullSingletonProfile G himp h2 a b c p q) +
      Nat.card (DifferentFullSingletonProfile G himp h2 a b c q p) +
      Nat.card (DifferentSingletonSingletonProfile G himp h2 a b c p q) := by
  letI : Finite (DifferentFullFullProfile G himp h2 a b c p q) :=
    Finite.of_injective (fun x => x.1.1) (by
      intro x y h
      exact Subtype.ext (Subtype.ext h))
  letI : Finite (DifferentFullSingletonProfile G himp h2 a b c p q) :=
    Finite.of_injective (fun x => x.1.1) (by
      intro x y h
      exact Subtype.ext (Subtype.ext h))
  letI : Finite (DifferentFullSingletonProfile G himp h2 a b c q p) :=
    Finite.of_injective (fun x => x.1.1) (by
      intro x y h
      exact Subtype.ext (Subtype.ext h))
  letI : Finite (DifferentSingletonSingletonProfile G himp h2 a b c p q) :=
    Finite.of_injective (fun x => x.1.1) (by
      intro x y h
      exact Subtype.ext (Subtype.ext h))
  rw [Nat.card_congr (differentPairProfileEquivFourComponents
    G himp h2 a b c p q)]
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum]
  omega

/-- Complete choose-form count for a pair in two distinct minimal blocks. -/
theorem pairIncidenceCount_Profile_differentMinimalBlock_choose
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q)
    (hb : 2 ≤ b) :
    pairIncidenceCount (Profile G himp a b c) p q =
      ((blockCount G himp - 2).choose a *
        (blockCount G himp - 2 - a).choose b * 2 ^ b) +
      2 * ((blockCount G himp - 2).choose a *
        (blockCount G himp - 2 - a).choose (b - 1) * 2 ^ (b - 1)) +
      ((blockCount G himp - 2).choose a *
        (blockCount G himp - 2 - a).choose (b - 2) * 2 ^ (b - 2)) := by
  classical
  unfold pairIncidenceCount
  let P := {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
    x.1 p = true ∧ x.1 q = true}
  calc
    Set.ncard {x | x ∈ Profile G himp a b c ∧ x p = true ∧ x q = true} =
        Nat.card P := by
      rw [← Set.ncard_univ]
      apply Set.ncard_congr (fun x hx => (⟨⟨x, hx.1⟩, hx.2⟩ : P))
      · intro x hx
        exact Set.mem_univ _
      · intro x y hx hy hxy
        exact congrArg (fun z : P => z.1.1) hxy
      · intro y hy
        exact ⟨y.1.1, ⟨y.1.2, y.2⟩, rfl⟩
    _ = Nat.card (DifferentFullFullProfile G himp h2 a b c p q) +
        Nat.card (DifferentFullSingletonProfile G himp h2 a b c p q) +
        Nat.card (DifferentFullSingletonProfile G himp h2 a b c q p) +
        Nat.card (DifferentSingletonSingletonProfile G himp h2 a b c p q) := by
      exact card_differentPairProfile_eq_fourComponents G himp h2 a b c p q
    _ = _ := by
      rw [card_DifferentFullFullProfile G himp h2 a b c hsplit p q hdiff,
        card_DifferentFullSingletonProfile G himp h2 a b c hsplit p q hdiff (by omega),
        card_DifferentSingletonFullProfile G himp h2 a b c hsplit p q hdiff (by omega),
        card_DifferentSingletonSingletonProfile G himp h2 a b c hsplit p q hdiff hb]
      ring

/-- Complete guarded choose-form count for a pair in two distinct minimal
blocks, including the boundary cases `b = 0, 1`. -/
theorem pairIncidenceCount_Profile_differentMinimalBlock_guarded_choose
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    pairIncidenceCount (Profile G himp a b c) p q =
      ((blockCount G himp - 2).choose a *
        (blockCount G himp - 2 - a).choose b * 2 ^ b) +
      (if 1 ≤ b then
        2 * ((blockCount G himp - 2).choose a *
          (blockCount G himp - 2 - a).choose (b - 1) * 2 ^ (b - 1))
      else 0) +
      (if 2 ≤ b then
        (blockCount G himp - 2).choose a *
          (blockCount G himp - 2 - a).choose (b - 2) * 2 ^ (b - 2)
      else 0) := by
  classical
  unfold pairIncidenceCount
  let P := {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
    x.1 p = true ∧ x.1 q = true}
  calc
    Set.ncard {x | x ∈ Profile G himp a b c ∧ x p = true ∧ x q = true} =
        Nat.card P := by
      rw [← Set.ncard_univ]
      apply Set.ncard_congr (fun x hx => (⟨⟨x, hx.1⟩, hx.2⟩ : P))
      · intro x hx
        exact Set.mem_univ _
      · intro x y hx hy hxy
        exact congrArg (fun z : P => z.1.1) hxy
      · intro y hy
        exact ⟨y.1.1, ⟨y.1.2, y.2⟩, rfl⟩
    _ = Nat.card (DifferentFullFullProfile G himp h2 a b c p q) +
        Nat.card (DifferentFullSingletonProfile G himp h2 a b c p q) +
        Nat.card (DifferentFullSingletonProfile G himp h2 a b c q p) +
        Nat.card (DifferentSingletonSingletonProfile G himp h2 a b c p q) := by
      exact card_differentPairProfile_eq_fourComponents G himp h2 a b c p q
    _ = _ := by
      rw [card_DifferentFullFullProfile G himp h2 a b c hsplit p q hdiff,
        card_DifferentFullSingletonProfile_guarded G himp h2 a b c hsplit p q hdiff,
        card_DifferentFullSingletonProfile_guarded G himp h2 a b c hsplit q p hdiff.symm,
        card_DifferentSingletonSingletonProfile_guarded
          G himp h2 a b c hsplit p q hdiff]
      by_cases hb1 : 1 ≤ b
      · simp only [if_pos hb1]
        ring
      · simp only [if_neg hb1, add_zero]

end BooleanQ2.DanusTransitive

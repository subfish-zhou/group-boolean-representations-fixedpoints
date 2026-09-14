import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3Incidence

open PermGroupBoolean
open BooleanQ2.DanusTransitive
open BooleanQ2.DanusTransitive.BlockStateChoiceD3

namespace BooleanQ2.DanusTransitive

namespace D3Incidence

@[simp] theorem mem_fullBlocks_restrictFullStateD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (q : BlockStateChoiceD3 I a b) (hi : i ∈ fullBlocks q)
    (j : {j : I // j ≠ i}) :
    j ∈ fullBlocks (restrictFullStateD3 i a b q hi) ↔ j.1 ∈ fullBlocks q := by
  classical
  change j ∈ Finset.subtype (fun k : I => k ≠ i) (fullBlocks q) ↔ _
  simp

@[simp] theorem mem_fullBlocks_extendFullPuncturedStateD3'
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a)
    (r : BlockStateChoiceD3 {j : I // j ≠ i} (a - 1) b)
    (j : {j : I // j ≠ i}) :
    j.1 ∈ fullBlocks (extendFullPuncturedStateD3 i a b ha r) ↔ j ∈ fullBlocks r := by
  classical
  rw [fullBlocks_extendFullPuncturedStateD3]
  simp [j.2]

theorem extend_restrictFullStateD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a)
    (q : BlockStateChoiceD3 I a b) (hi : i ∈ fullBlocks q) :
    extendFullPuncturedStateD3 i a b ha (restrictFullStateD3 i a b q hi) = q :=
  congrArg Subtype.val
    ((fullStateD3EquivPunctured i a b ha).symm_apply_apply ⟨q, hi⟩)

theorem restrict_extendFullStateD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a)
    (r : BlockStateChoiceD3 {j : I // j ≠ i} (a - 1) b) :
    restrictFullStateD3 i a b (extendFullPuncturedStateD3 i a b ha r) (by simp) = r :=
  (fullStateD3EquivPunctured i a b ha).apply_symm_apply r

noncomputable def fullFullStateEquivTwicePunctured
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) (ha : 2 ≤ a) :
    {q : BlockStateChoiceD3 I a b // i ∈ fullBlocks q ∧ j ∈ fullBlocks q} ≃
      BlockStateChoiceD3 {k : {k : I // k ≠ i} //
        k ≠ (⟨j, hij.symm⟩ : {k : I // k ≠ i})} (a - 2) b where
  toFun q :=
    let j' : {k : I // k ≠ i} := ⟨j, hij.symm⟩
    let qi := restrictFullStateD3 i a b q.1 q.2.1
    restrictFullStateD3 j' (a - 1) b qi ((mem_fullBlocks_restrictFullStateD3
      i a b q.1 q.2.1 j').2 q.2.2)
  invFun r :=
    let j' : {k : I // k ≠ i} := ⟨j, hij.symm⟩
    let qi := extendFullPuncturedStateD3 j' (a - 1) b (by omega) r
    let q := extendFullPuncturedStateD3 i a b (by omega) qi
    ⟨q, by
      constructor
      · simp [q]
      · exact (mem_fullBlocks_extendFullPuncturedStateD3' i a b (by omega) qi j').2
          (by simp [qi])⟩
  left_inv q := by
    apply Subtype.ext
    dsimp only
    rw [extend_restrictFullStateD3, extend_restrictFullStateD3]
  right_inv r := by
    dsimp only
    simp only [restrict_extendFullStateD3]

theorem card_fullFullBlockStateChoiceD3
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) (ha : 2 ≤ a) :
    Fintype.card {q : BlockStateChoiceD3 I a b //
      i ∈ fullBlocks q ∧ j ∈ fullBlocks q} =
      (Fintype.card I - 2).choose (a - 2) *
      (Fintype.card I - 2 - (a - 2)).choose b * 3 ^ b := by
  classical
  rw [Fintype.card_congr (fullFullStateEquivTwicePunctured i j hij a b ha),
    card_BlockStateChoiceD3]
  have hcard₁ : Fintype.card {k : I // k ≠ i} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun k : I => k = i)]
    simp
  have hcard₂ : Fintype.card {k : {k : I // k ≠ i} //
      k ≠ (⟨j, hij.symm⟩ : {k : I // k ≠ i})} =
      Fintype.card I - 2 := by
    rw [Fintype.card_subtype_compl]
    simp [hcard₁]
    omega
  rw [hcard₂]

/-- The concrete full/full component among actual profile rows. -/
noncomputable def DifferentFullFullProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n) :=
  {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
    minimalBlockOf G himp p ∈
        fullBlocks (encodeBlockStateD3 G himp h3 a b c x) ∧
      minimalBlockOf G himp q ∈
        fullBlocks (encodeBlockStateD3 G himp h3 a b c x)}

/-- Transport of the concrete full/full component through the actual profile
encoder. -/
noncomputable def differentFullFullProfileEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n) :
    DifferentFullFullProfileD3 G himp h3 a b c p q ≃
      {r : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b //
        minimalBlockOf G himp p ∈ fullBlocks r ∧
        minimalBlockOf G himp q ∈ fullBlocks r} :=
  Equiv.subtypeEquiv (profileD3EquivBlockStateChoiceD3 G himp h3 a b c hsplit)
    (fun _ => Iff.rfl)

/-- In the full/full component both specified coordinates are genuinely true. -/
theorem differentFullFullProfile_pair_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n)
    (x : DifferentFullFullProfileD3 G himp h3 a b c p q) :
    x.1.1 p = true ∧ x.1.1 q = true := by
  constructor
  · have hp := decodeBlockStateD3_eq_true_of_mem_fullBlocks G himp h3
      (encodeBlockStateD3 G himp h3 a b c x.1) _ x.2.1 p
      (mem_minimalBlockOf G himp p)
    rw [decode_encodeBlockStateD3 G himp h3 a b c x.1] at hp
    exact hp
  · have hq := decodeBlockStateD3_eq_true_of_mem_fullBlocks G himp h3
      (encodeBlockStateD3 G himp h3 a b c x.1) _ x.2.2 q
      (mem_minimalBlockOf G himp q)
    rw [decode_encodeBlockStateD3 G himp h3 a b c x.1] at hq
    exact hq

/-- Cardinality of the actual profile component where the two distinct
containing blocks are both full. -/
theorem card_DifferentFullFullProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) (ha : 2 ≤ a) :
    Nat.card (DifferentFullFullProfileD3 G himp h3 a b c p q) =
      (blockCount G himp - 2).choose (a - 2) *
      (blockCount G himp - a).choose b * 3 ^ b := by
  classical
  calc
    Nat.card (DifferentFullFullProfileD3 G himp h3 a b c p q) =
        Nat.card {r : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b //
          minimalBlockOf G himp p ∈ fullBlocks r ∧
          minimalBlockOf G himp q ∈ fullBlocks r} :=
      Nat.card_congr (differentFullFullProfileEquiv
        G himp h3 a b c hsplit p q)
    _ = Fintype.card {r : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b //
          minimalBlockOf G himp p ∈ fullBlocks r ∧
          minimalBlockOf G himp q ∈ fullBlocks r} := Nat.card_eq_fintype_card
    _ = _ := by
      rw [card_fullFullBlockStateChoiceD3 _ _ hdiff _ _ ha]
      have hcard : Fintype.card (MinimalBlockIndex G himp) = blockCount G himp := rfl
      rw [hcard]
      have hsub : blockCount G himp - 2 - (a - 2) = blockCount G himp - a := by
        omega
      rw [hsub]

/-- Two distinct prescribed full blocks are impossible when fewer than two
full blocks are present. -/
theorem differentFullFullProfile_isEmpty_of_a_lt_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) (ha : a < 2) :
    IsEmpty (DifferentFullFullProfileD3 G himp h3 a b c p q) := by
  constructor
  intro x
  have hcard : 1 < (fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1)).card :=
    Finset.one_lt_card.mpr ⟨_, x.2.1, _, x.2.2, hdiff⟩
  rw [fullBlocks_card] at hcard
  omega

/-- Boundary-safe full/full component count. -/
theorem card_DifferentFullFullProfile_guarded
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    Nat.card (DifferentFullFullProfileD3 G himp h3 a b c p q) =
      if 2 ≤ a then
        (blockCount G himp - 2).choose (a - 2) *
        (blockCount G himp - a).choose b * 3 ^ b
      else 0 := by
  by_cases ha : 2 ≤ a
  · rw [if_pos ha]
    exact card_DifferentFullFullProfileD3 G himp h3 a b c hsplit p q hdiff ha
  · rw [if_neg ha]
    exact Nat.card_eq_zero.mpr (Or.inl
      (differentFullFullProfile_isEmpty_of_a_lt_two G himp h3 a b c p q hdiff (by omega)))

/-! ## Different-block full/singleton components -/

/-- A full/singleton state with the endpoint at the singleton block fixed. -/
def FullSingletonState (I : Type) [Fintype I] [DecidableEq I]
    (i j : I) (a b : Nat) (v : Fin 3) :=
  {r : BlockStateChoiceD3 I a b //
    i ∈ fullBlocks r ∧ ∃ hj : j ∈ singletonBlocks r, r.2.2 ⟨j, hj⟩ = v}

noncomputable instance fullSingletonStateFintype
    (I : Type) [Fintype I] [DecidableEq I] (i j : I) (a b : Nat) (v : Fin 3) :
    Fintype (FullSingletonState I i j a b v) := by
  classical
  unfold FullSingletonState
  infer_instance

/-- Delete a specified singleton block, including its forced endpoint choice. -/
noncomputable def restrictSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat)
    (q : BlockStateChoiceD3 I a b) (hj : j ∈ singletonBlocks q) (hb : 0 < b) :
    BlockStateChoiceD3 {k : I // k ≠ j} a (b - 1) := by
  classical
  let p : I → Prop := fun k => k ≠ j
  let Z : Finset {k : I // k ≠ j} := (fullBlocks q).subtype p
  have hjZ : j ∉ fullBlocks q := fun h =>
    Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks q) h hj
  have hZcard : Z.card = a := by
    rw [Finset.card_subtype]
    have : (fullBlocks q).filter p = fullBlocks q := by
      ext k
      simp only [Finset.mem_filter, p]
      constructor
      · exact And.left
      · intro hk
        exact ⟨hk, fun h => hjZ (h ▸ hk)⟩
    rw [this, fullBlocks_card]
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
    exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks q)
      (Finset.mem_subtype.mp hz) (Finset.mem_subtype.mp hk)
  let S' : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z').powersetCard (b - 1) :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨Z', S', fun C => q.2.2 ⟨C.1.1, ?_⟩⟩
  exact Finset.mem_subtype.mp C.2

/-- Reinsert a singleton block with a prescribed endpoint choice. -/
noncomputable def extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 3)
    (hb : 0 < b)
    (r : BlockStateChoiceD3 {k : I // k ≠ j} a (b - 1)) :
    BlockStateChoiceD3 I a b := by
  classical
  let emb : {k : I // k ≠ j} ↪ I := Function.Embedding.subtype _
  let Z : Finset I := (fullBlocks r).map emb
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
      exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks r) hu ht
  let S' : ((Finset.univ : Finset I) \ Z').powersetCard b :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨Z', S', fun C => if h : C.1 = j then v else r.2.2 ⟨⟨C.1, h⟩, ?_⟩⟩
  have hm : C.1 ∈ S := C.2
  simp only [S, Finset.mem_insert] at hm
  have hm0 : C.1 ∈ S0 := hm.resolve_left h
  obtain ⟨t, ht, heq⟩ := Finset.mem_map.mp hm0
  have hteq : t = (⟨C.1, h⟩ : {k : I // k ≠ j}) := Subtype.ext heq
  simpa [hteq] using ht

@[simp] theorem fullBlocks_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 3)
    (hb : 0 < b)
    (r : BlockStateChoiceD3 {k : I // k ≠ j} a (b - 1)) :
    fullBlocks (extendSingletonState j a b v hb r) =
      (fullBlocks r).map (Function.Embedding.subtype _) := by
  rfl

@[simp] theorem singletonBlocks_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 3)
    (hb : 0 < b)
    (r : BlockStateChoiceD3 {k : I // k ≠ j} a (b - 1)) :
    singletonBlocks (extendSingletonState j a b v hb r) =
      insert j ((singletonBlocks r).map (Function.Embedding.subtype _)) := by
  rfl

@[simp] theorem inserted_choice_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 3)
    (hb : 0 < b)
    (r : BlockStateChoiceD3 {k : I // k ≠ j} a (b - 1))
    (hj : j ∈ singletonBlocks (extendSingletonState j a b v hb r)) :
    (extendSingletonState j a b v hb r).2.2 ⟨j, hj⟩ = v := by
  classical
  simp [extendSingletonState]

theorem restrictSingletonState_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 3)
    (hb : 0 < b) (r : BlockStateChoiceD3 {k : I // k ≠ j} a (b - 1)) :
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
      (fullBlocks (extendSingletonState j a b v hb ⟨Z, S, choice⟩)) ↔ k ∈ Z.1
    rw [fullBlocks_extendSingletonState, Finset.mem_subtype]
    simp [fullBlocks, k.2]
  apply Sigma.ext hZ
  let rr : Sigma fun T : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z.1).powersetCard
      (b - 1) => (T.1 → Fin 3) := hZ ▸ lhs.2
  have herr : HEq lhs.2 rr := by
    dsimp only [rr]
    exact (eqRec_heq
      (φ := fun Z : (Finset.univ : Finset {k : I // k ≠ j}).powersetCard a =>
        Sigma fun T : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z.1).powersetCard
          (b - 1) => (T.1 → Fin 3)) hZ lhs.2).symm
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
        (b - 1) => (T.1 → Fin 3)) : (hz ▸ u).1.1 = u.1.1 := by
    subst Z'
    rfl
  have hS : rr.1 = S := by
    apply Subtype.ext
    exact (transport_outer_fst_val lhs.1 Z hZ lhs.2).trans hSval
  apply Sigma.ext hS
  let t : S.1 → Fin 3 := hS ▸ rr.2
  have hert : HEq rr.2 t := by
    dsimp only [t]
    exact (eqRec_heq
      (φ := fun T : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z.1).powersetCard
        (b - 1) => (T.1 → Fin 3)) hS rr.2).symm
  apply hert.trans
  apply heq_of_eq
  have transport_choice_apply
      (Z Z' : (Finset.univ : Finset {k : I // k ≠ j}).powersetCard a)
      (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z.1).powersetCard
        (b - 1) => (T.1 → Fin 3))
      (T' : ((Finset.univ : Finset {k : I // k ≠ j}) \ Z'.1).powersetCard (b - 1))
      (hs : (hz ▸ u).1 = T') (C : {k : I // k ≠ j})
      (hC : C ∈ u.1.1) (hC' : C ∈ T'.1) :
      Eq.rec (motive := fun T _ => T.1 → Fin 3) (hz ▸ u).2 hs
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
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 3)
    (hb : 0 < b) (q : BlockStateChoiceD3 I a b)
    (hj : j ∈ singletonBlocks q) (hv : q.2.2 ⟨j, hj⟩ = v) :
    extendSingletonState j a b v hb (restrictSingletonState j a b q hj hb) = q := by
  classical
  rcases q with ⟨Z, S, choice⟩
  let lhs := extendSingletonState j a b v hb
    (restrictSingletonState j a b ⟨Z, S, choice⟩ hj hb)
  have hjZ : j ∉ Z.1 := fun h =>
    Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks ⟨Z, S, choice⟩) h hj
  have hZ : lhs.1 = Z := by
    apply Subtype.ext
    ext k
    change k ∈ (fullBlocks (restrictSingletonState j a b ⟨Z, S, choice⟩ hj hb)).map
      (Function.Embedding.subtype _) ↔ k ∈ Z.1
    rw [Finset.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Finset.mem_subtype.mp ht
    · intro hk
      exact ⟨⟨k, fun h => hjZ (h ▸ hk)⟩, Finset.mem_subtype.mpr hk, rfl⟩
  apply Sigma.ext hZ
  let rr : Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
      (T.1 → Fin 3) := hZ ▸ lhs.2
  have herr : HEq lhs.2 rr := by
    dsimp only [rr]
    exact (eqRec_heq
      (φ := fun Z : (Finset.univ : Finset I).powersetCard a =>
        Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
          (T.1 → Fin 3)) hZ lhs.2).symm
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
        (T.1 → Fin 3)) : (hz ▸ u).1.1 = u.1.1 := by
    subst Z'
    rfl
  have hS : rr.1 = S := by
    apply Subtype.ext
    exact (transport_outer_fst_val lhs.1 Z hZ lhs.2).trans hSval
  apply Sigma.ext hS
  let t : S.1 → Fin 3 := hS ▸ rr.2
  have hert : HEq rr.2 t := by
    dsimp only [t]
    exact (eqRec_heq
      (φ := fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
        (T.1 → Fin 3)) hS rr.2).symm
  apply hert.trans
  apply heq_of_eq
  have transport_choice_apply
      (Z Z' : (Finset.univ : Finset I).powersetCard a) (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
        (T.1 → Fin 3))
      (T' : ((Finset.univ : Finset I) \ Z'.1).powersetCard b)
      (hs : (hz ▸ u).1 = T') (C : I)
      (hC : C ∈ u.1.1) (hC' : C ∈ T'.1) :
      Eq.rec (motive := fun T _ => T.1 → Fin 3) (hz ▸ u).2 hs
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
    (q : BlockStateChoiceD3 I a b) (hj : j ∈ singletonBlocks q) (hb : 0 < b)
    (k : {k : I // k ≠ j}) :
    k ∈ fullBlocks (restrictSingletonState j a b q hj hb) ↔ k.1 ∈ fullBlocks q := by
  classical
  change k ∈ Finset.subtype (fun t : I => t ≠ j) (fullBlocks q) ↔ _
  simp

@[simp] theorem mem_fullBlocks_extendSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 3)
    (hb : 0 < b) (r : BlockStateChoiceD3 {k : I // k ≠ j} a (b - 1))
    (k : {k : I // k ≠ j}) :
    k.1 ∈ fullBlocks (extendSingletonState j a b v hb r) ↔ k ∈ fullBlocks r := by
  classical
  rw [fullBlocks_extendSingletonState]
  simp [k.2]

/-- Delete the singleton block and then the distinct full block. -/
noncomputable def fullSingletonStateEquivTwicePunctured
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) (v : Fin 3) (ha : 0 < a) (hb : 0 < b) :
    FullSingletonState I i j a b v ≃
      BlockStateChoiceD3 {k : {k : I // k ≠ j} //
        k ≠ (⟨i, hij⟩ : {k : I // k ≠ j})} (a - 1) (b - 1) where
  toFun q :=
    let i' : {k : I // k ≠ j} := ⟨i, hij⟩
    let qj := restrictSingletonState j a b q.1 q.2.2.choose hb
    restrictFullStateD3 i' a (b - 1) qj
      ((mem_fullBlocks_restrictSingletonState j a b q.1 q.2.2.choose hb i').2 q.2.1)
  invFun r :=
    let i' : {k : I // k ≠ j} := ⟨i, hij⟩
    let qj := extendFullPuncturedStateD3 i' a (b - 1) ha r
    let q := extendSingletonState j a b v hb qj
    ⟨q, by
      constructor
      · exact (mem_fullBlocks_extendSingletonState j a b v hb qj i').2 (by simp [qj])
      · let hjq : j ∈ singletonBlocks q := by simp [q]
        exact ⟨hjq, inserted_choice_extendSingletonState j a b v hb qj hjq⟩⟩
  left_inv q := by
    apply Subtype.ext
    dsimp only
    rw [extend_restrictFullStateD3]
    exact extendSingletonState_restrictSingletonState j a b v hb q.1
      q.2.2.choose q.2.2.choose_spec
  right_inv r := by
    dsimp only
    simp only [restrictSingletonState_extendSingletonState,
      restrict_extendFullStateD3]

theorem card_fullSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (a b : Nat) (v : Fin 3) (ha : 0 < a) (hb : 0 < b) :
    Fintype.card (FullSingletonState I i j a b v) =
      (Fintype.card I - 2).choose (a - 1) *
      (Fintype.card I - 2 - (a - 1)).choose (b - 1) * 3 ^ (b - 1) := by
  classical
  rw [Fintype.card_congr (fullSingletonStateEquivTwicePunctured i j hij a b v ha hb),
    card_BlockStateChoiceD3]
  have hcard₁ : Fintype.card {k : I // k ≠ j} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun k : I => k = j)]
    simp
  have hcard₂ : Fintype.card {k : {k : I // k ≠ j} //
      k ≠ (⟨i, hij⟩ : {k : I // k ≠ j})} = Fintype.card I - 2 := by
    rw [Fintype.card_subtype_compl]
    simp [hcard₁]
    omega
  rw [hcard₂]

/-- Actual profile rows with the block of `p` full and the block of `q`
singleton, whose true endpoint is `q`. -/
noncomputable def DifferentFullSingletonProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n) :=
  {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
    minimalBlockOf G himp p ∈ fullBlocks (encodeBlockStateD3 G himp h3 a b c x) ∧
    ∃ hq : minimalBlockOf G himp q ∈
        singletonBlocks (encodeBlockStateD3 G himp h3 a b c x),
      (encodeBlockStateD3 G himp h3 a b c x).2.2 ⟨minimalBlockOf G himp q, hq⟩ =
        minimalBlockEndpointEquiv3 G himp h3 (minimalBlockOf G himp q)
          ⟨q, mem_minimalBlockOf G himp q⟩}

/-- Concrete transport of an oriented full/singleton component. -/
noncomputable def differentFullSingletonProfileEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n) :
    DifferentFullSingletonProfileD3 G himp h3 a b c p q ≃
      FullSingletonState (MinimalBlockIndex G himp)
        (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
        (minimalBlockEndpointEquiv3 G himp h3 (minimalBlockOf G himp q)
          ⟨q, mem_minimalBlockOf G himp q⟩) :=
  Equiv.subtypeEquiv (profileD3EquivBlockStateChoiceD3 G himp h3 a b c hsplit)
    (fun _ => Iff.rfl)

/-- Both named coordinates are true in an oriented full/singleton component. -/
theorem differentFullSingletonProfile_pair_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n)
    (x : DifferentFullSingletonProfileD3 G himp h3 a b c p q) :
    x.1.1 p = true ∧ x.1.1 q = true := by
  constructor
  · have hp := decodeBlockStateD3_eq_true_of_mem_fullBlocks G himp h3
      (encodeBlockStateD3 G himp h3 a b c x.1) _ x.2.1 p
      (mem_minimalBlockOf G himp p)
    rw [decode_encodeBlockStateD3 G himp h3 a b c x.1] at hp
    exact hp
  · obtain ⟨hq, hchoice⟩ := x.2.2
    have htrue := (decodeBlockStateD3_eq_true_iff_of_mem_singletonBlocks G himp h3
      (encodeBlockStateD3 G himp h3 a b c x.1) _ hq q
      (mem_minimalBlockOf G himp q)).2 hchoice.symm
    rw [decode_encodeBlockStateD3 G himp h3 a b c x.1] at htrue
    exact htrue

/-- Cardinality of one concrete full/singleton orientation. -/
theorem card_DifferentFullSingletonProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q)
    (ha : 0 < a) (hb : 0 < b) :
    Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c p q) =
      (blockCount G himp - 2).choose (a - 1) *
      (blockCount G himp - a - 1).choose (b - 1) * 3 ^ (b - 1) := by
  classical
  calc
    Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c p q) =
        Nat.card (FullSingletonState (MinimalBlockIndex G himp)
          (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
          (minimalBlockEndpointEquiv3 G himp h3 (minimalBlockOf G himp q)
            ⟨q, mem_minimalBlockOf G himp q⟩)) :=
      Nat.card_congr (differentFullSingletonProfileEquiv G himp h3 a b c hsplit p q)
    _ = Fintype.card (FullSingletonState (MinimalBlockIndex G himp)
          (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
          (minimalBlockEndpointEquiv3 G himp h3 (minimalBlockOf G himp q)
            ⟨q, mem_minimalBlockOf G himp q⟩)) := Nat.card_eq_fintype_card
    _ = _ := by
      rw [card_fullSingletonState _ _ hdiff _ _ _ ha hb]
      have hcard : Fintype.card (MinimalBlockIndex G himp) = blockCount G himp := rfl
      rw [hcard]
      have hsub : blockCount G himp - 2 - (a - 1) = blockCount G himp - a - 1 := by
        omega
      rw [hsub]

/-- A full/singleton component is empty when there are no singleton blocks. -/
theorem differentFullSingletonProfile_isEmpty_of_b_eq_zero
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n)
    (hb : b = 0) :
    IsEmpty (DifferentFullSingletonProfileD3 G himp h3 a b c p q) := by
  constructor
  intro x
  obtain ⟨hq, _⟩ := x.2.2
  have hpos : 0 < (singletonBlocks
      (encodeBlockStateD3 G himp h3 a b c x.1)).card :=
    Finset.card_pos.mpr ⟨_, hq⟩
  rw [singletonBlocks_card, hb] at hpos
  omega

/-- A full/singleton component is also empty when there is no full block. -/
theorem differentFullSingletonProfile_isEmpty_of_a_eq_zero
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n)
    (ha : a = 0) :
    IsEmpty (DifferentFullSingletonProfileD3 G himp h3 a b c p q) := by
  constructor
  intro x
  have hpos : 0 < (fullBlocks
      (encodeBlockStateD3 G himp h3 a b c x.1)).card :=
    Finset.card_pos.mpr ⟨_, x.2.1⟩
  rw [fullBlocks_card, ha] at hpos
  omega

/-- Boundary-safe cardinality of one full/singleton orientation. -/
theorem card_DifferentFullSingletonProfile_guarded
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c p q) =
      if 1 ≤ a ∧ 1 ≤ b then
        (blockCount G himp - 2).choose (a - 1) *
        (blockCount G himp - a - 1).choose (b - 1) * 3 ^ (b - 1)
      else 0 := by
  by_cases h : 1 ≤ a ∧ 1 ≤ b
  · rw [if_pos h]
    exact card_DifferentFullSingletonProfileD3 G himp h3 a b c hsplit p q hdiff h.1 h.2
  · rw [if_neg h]
    by_cases ha : 1 ≤ a
    · have hb : b < 1 := by
        by_contra hb
        exact h ⟨ha, by omega⟩
      exact Nat.card_eq_zero.mpr (Or.inl
        (differentFullSingletonProfile_isEmpty_of_b_eq_zero
          G himp h3 a b c p q (by omega)))
    · exact Nat.card_eq_zero.mpr (Or.inl
        (differentFullSingletonProfile_isEmpty_of_a_eq_zero
          G himp h3 a b c p q (by omega)))

/-- The reverse orientation has the same concrete count. -/
theorem card_DifferentSingletonFullProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q)
    (ha : 0 < a) (hb : 0 < b) :
    Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c q p) =
      (blockCount G himp - 2).choose (a - 1) *
      (blockCount G himp - a - 1).choose (b - 1) * 3 ^ (b - 1) :=
  card_DifferentFullSingletonProfileD3 G himp h3 a b c hsplit q p hdiff.symm ha hb

/-! ## Different-block singleton/singleton component -/

/-- A block state in which two specified, distinct singleton blocks have
prescribed endpoint choices. -/
def SingletonSingletonState (I : Type) [Fintype I] [DecidableEq I]
    (i j : I) (a b : Nat) (v w : Fin 3) :=
  {r : BlockStateChoiceD3 I a b //
    (∃ hi : i ∈ singletonBlocks r, r.2.2 ⟨i, hi⟩ = v) ∧
    (∃ hj : j ∈ singletonBlocks r, r.2.2 ⟨j, hj⟩ = w)}

noncomputable instance singletonSingletonStateFintype
    (I : Type) [Fintype I] [DecidableEq I] (i j : I) (a b : Nat) (v w : Fin 3) :
    Fintype (SingletonSingletonState I i j a b v w) := by
  classical
  unfold SingletonSingletonState
  infer_instance

@[simp] theorem mem_singletonBlocks_restrictSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat)
    (q : BlockStateChoiceD3 I a b) (hj : j ∈ singletonBlocks q) (hb : 0 < b)
    (k : {k : I // k ≠ j}) :
    k ∈ singletonBlocks (restrictSingletonState j a b q hj hb) ↔
      k.1 ∈ singletonBlocks q := by
  classical
  change k ∈ Finset.subtype (fun t : I => t ≠ j) (singletonBlocks q) ↔ _
  simp

theorem choice_restrictSingletonState
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat)
    (q : BlockStateChoiceD3 I a b) (hj : j ∈ singletonBlocks q) (hb : 0 < b)
    (k : {k : I // k ≠ j})
    (hk : k ∈ singletonBlocks (restrictSingletonState j a b q hj hb)) :
    (restrictSingletonState j a b q hj hb).2.2 ⟨k, hk⟩ =
      q.2.2 ⟨k.1, (mem_singletonBlocks_restrictSingletonState
        j a b q hj hb k).1 hk⟩ := by
  rfl

@[simp] theorem mem_singletonBlocks_extendSingletonState_of_ne
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 3)
    (hb : 0 < b) (r : BlockStateChoiceD3 {k : I // k ≠ j} a (b - 1))
    (k : {k : I // k ≠ j}) :
    k.1 ∈ singletonBlocks (extendSingletonState j a b v hb r) ↔
      k ∈ singletonBlocks r := by
  classical
  rw [singletonBlocks_extendSingletonState]
  simp [k.2]

theorem choice_extendSingletonState_of_ne
    {I : Type} [Fintype I] [DecidableEq I] (j : I) (a b : Nat) (v : Fin 3)
    (hb : 0 < b) (r : BlockStateChoiceD3 {k : I // k ≠ j} a (b - 1))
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
    (a b : Nat) (v w : Fin 3) (hb : 2 ≤ b) :
    SingletonSingletonState I i j a b v w ≃
      BlockStateChoiceD3 {k : {k : I // k ≠ j} //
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
    (a b : Nat) (v w : Fin 3) (hb : 2 ≤ b) :
    Fintype.card (SingletonSingletonState I i j a b v w) =
      (Fintype.card I - 2).choose a *
      (Fintype.card I - 2 - a).choose (b - 2) * 3 ^ (b - 2) := by
  classical
  rw [Fintype.card_congr
    (singletonSingletonStateEquivTwicePunctured i j hij a b v w hb),
    card_BlockStateChoiceD3]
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
noncomputable def DifferentSingletonSingletonProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n) :=
  {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
    (∃ hp : minimalBlockOf G himp p ∈
        singletonBlocks (encodeBlockStateD3 G himp h3 a b c x),
      (encodeBlockStateD3 G himp h3 a b c x).2.2 ⟨_, hp⟩ =
        minimalBlockEndpointEquiv3 G himp h3 _ ⟨p, mem_minimalBlockOf G himp p⟩) ∧
    (∃ hq : minimalBlockOf G himp q ∈
        singletonBlocks (encodeBlockStateD3 G himp h3 a b c x),
      (encodeBlockStateD3 G himp h3 a b c x).2.2 ⟨_, hq⟩ =
        minimalBlockEndpointEquiv3 G himp h3 _ ⟨q, mem_minimalBlockOf G himp q⟩)}

noncomputable def differentSingletonSingletonProfileEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n) :
    DifferentSingletonSingletonProfileD3 G himp h3 a b c p q ≃
      SingletonSingletonState (MinimalBlockIndex G himp)
        (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
        (minimalBlockEndpointEquiv3 G himp h3 _ ⟨p, mem_minimalBlockOf G himp p⟩)
        (minimalBlockEndpointEquiv3 G himp h3 _ ⟨q, mem_minimalBlockOf G himp q⟩) :=
  Equiv.subtypeEquiv (profileD3EquivBlockStateChoiceD3 G himp h3 a b c hsplit)
    (fun _ => Iff.rfl)

/-- Both named coordinates are true in the concrete singleton/singleton
component. -/
theorem differentSingletonSingletonProfile_pair_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n)
    (x : DifferentSingletonSingletonProfileD3 G himp h3 a b c p q) :
    x.1.1 p = true ∧ x.1.1 q = true := by
  constructor
  · obtain ⟨hp, hchoice⟩ := x.2.1
    have htrue := (decodeBlockStateD3_eq_true_iff_of_mem_singletonBlocks G himp h3
      (encodeBlockStateD3 G himp h3 a b c x.1) _ hp p
      (mem_minimalBlockOf G himp p)).2 hchoice.symm
    rw [decode_encodeBlockStateD3 G himp h3 a b c x.1] at htrue
    exact htrue
  · obtain ⟨hq, hchoice⟩ := x.2.2
    have htrue := (decodeBlockStateD3_eq_true_iff_of_mem_singletonBlocks G himp h3
      (encodeBlockStateD3 G himp h3 a b c x.1) _ hq q
      (mem_minimalBlockOf G himp q)).2 hchoice.symm
    rw [decode_encodeBlockStateD3 G himp h3 a b c x.1] at htrue
    exact htrue

/-- Cardinality of the concrete singleton/singleton component. -/
theorem card_DifferentSingletonSingletonProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) (hb : 2 ≤ b) :
    Nat.card (DifferentSingletonSingletonProfileD3 G himp h3 a b c p q) =
      (blockCount G himp - 2).choose a *
      (blockCount G himp - 2 - a).choose (b - 2) * 3 ^ (b - 2) := by
  classical
  calc
    Nat.card (DifferentSingletonSingletonProfileD3 G himp h3 a b c p q) =
        Nat.card (SingletonSingletonState (MinimalBlockIndex G himp)
          (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
          (minimalBlockEndpointEquiv3 G himp h3 _ ⟨p, mem_minimalBlockOf G himp p⟩)
          (minimalBlockEndpointEquiv3 G himp h3 _ ⟨q, mem_minimalBlockOf G himp q⟩)) :=
      Nat.card_congr (differentSingletonSingletonProfileEquiv
        G himp h3 a b c hsplit p q)
    _ = Fintype.card (SingletonSingletonState (MinimalBlockIndex G himp)
          (minimalBlockOf G himp p) (minimalBlockOf G himp q) a b
          (minimalBlockEndpointEquiv3 G himp h3 _ ⟨p, mem_minimalBlockOf G himp p⟩)
          (minimalBlockEndpointEquiv3 G himp h3 _ ⟨q, mem_minimalBlockOf G himp q⟩)) :=
      Nat.card_eq_fintype_card
    _ = _ := by
      rw [card_singletonSingletonState _ _ hdiff _ _ _ _ hb]
      rfl

/-- A singleton/singleton component on two distinct specified blocks is empty
when fewer than two singleton blocks are available. -/
theorem differentSingletonSingletonProfile_isEmpty_of_b_lt_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q)
    (hb : b < 2) :
    IsEmpty (DifferentSingletonSingletonProfileD3 G himp h3 a b c p q) := by
  constructor
  intro x
  obtain ⟨hp, _⟩ := x.2.1
  obtain ⟨hq, _⟩ := x.2.2
  have hcard : 1 < (singletonBlocks
      (encodeBlockStateD3 G himp h3 a b c x.1)).card :=
    Finset.one_lt_card.mpr ⟨_, hp, _, hq, hdiff⟩
  rw [singletonBlocks_card] at hcard
  omega

/-- Boundary-safe cardinality of the singleton/singleton component. -/
theorem card_DifferentSingletonSingletonProfile_guarded
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    Nat.card (DifferentSingletonSingletonProfileD3 G himp h3 a b c p q) =
      if 2 ≤ b then
        (blockCount G himp - 2).choose a *
        (blockCount G himp - 2 - a).choose (b - 2) * 3 ^ (b - 2)
      else 0 := by
  by_cases hb : 2 ≤ b
  · rw [if_pos hb]
    exact card_DifferentSingletonSingletonProfileD3 G himp h3 a b c
      hsplit p q hdiff hb
  · rw [if_neg hb]
    exact Nat.card_eq_zero.mpr
      (Or.inl (differentSingletonSingletonProfile_isEmpty_of_b_lt_two
        G himp h3 a b c p q hdiff (by omega)))

/-- The two concrete orientations are disjoint: a specified block cannot be
both full and singleton in one encoded profile row. -/
theorem differentFullSingleton_orientations_disjoint
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n) :
    Disjoint
      {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} |
        minimalBlockOf G himp p ∈ fullBlocks (encodeBlockStateD3 G himp h3 a b c x) ∧
        ∃ hq : minimalBlockOf G himp q ∈ singletonBlocks
            (encodeBlockStateD3 G himp h3 a b c x),
          (encodeBlockStateD3 G himp h3 a b c x).2.2 ⟨_, hq⟩ =
            minimalBlockEndpointEquiv3 G himp h3 _ ⟨q, mem_minimalBlockOf G himp q⟩}
      {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} |
        minimalBlockOf G himp q ∈ fullBlocks (encodeBlockStateD3 G himp h3 a b c x) ∧
        ∃ hp : minimalBlockOf G himp p ∈ singletonBlocks
            (encodeBlockStateD3 G himp h3 a b c x),
          (encodeBlockStateD3 G himp h3 a b c x).2.2 ⟨_, hp⟩ =
            minimalBlockEndpointEquiv3 G himp h3 _ ⟨p, mem_minimalBlockOf G himp p⟩} := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨hpfull, _⟩ := hx
  obtain ⟨_, hp, _⟩ := hy
  exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks _) hpfull hp

/-! ## Exhaustive assembly of the four different-block components -/

/-- If a coordinate of an actual profile row is true, its encoded block is
either full, or singleton with that coordinate as its selected endpoint. -/
theorem full_or_selectedSingleton_of_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c}) (p : Fin n)
    (hp : x.1 p = true) :
    minimalBlockOf G himp p ∈ fullBlocks (encodeBlockStateD3 G himp h3 a b c x) ∨
      ∃ hS : minimalBlockOf G himp p ∈
          singletonBlocks (encodeBlockStateD3 G himp h3 a b c x),
        (encodeBlockStateD3 G himp h3 a b c x).2.2 ⟨_, hS⟩ =
          minimalBlockEndpointEquiv3 G himp h3 _ ⟨p, mem_minimalBlockOf G himp p⟩ := by
  classical
  let r := encodeBlockStateD3 G himp h3 a b c x
  by_cases hF : minimalBlockOf G himp p ∈ fullBlocks r
  · exact Or.inl hF
  · right
    have hnZ : minimalBlockOf G himp p ∉ fullBlocks r := hF
    have hS : minimalBlockOf G himp p ∈ singletonBlocks r := by
      have hpC : p ∈ (minimalBlockOf G himp p).1 := mem_minimalBlockOf G himp p
      have hpos : 0 < onesInBlock x.1 (minimalBlockOf G himp p).1 := by
        rw [← ncard_trueEndpointsInBlock]
        have hone : ({⟨p, hpC⟩} : Set (minimalBlockOf G himp p).1).ncard = 1 := by simp
        have hcard : 1 ≤ (trueEndpointsInBlock x.1 (minimalBlockOf G himp p).1).ncard := by
          rw [← hone]
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          intro z hz
          have hz' : z = ⟨p, hpC⟩ := by simpa using hz
          subst z
          exact hp
        omega
      have hle := onesInBlock_le_three G himp h3 x.1 (minimalBlockOf G himp p)
      have hne3 : onesInBlock x.1 (minimalBlockOf G himp p).1 ≠ 3 := by
        intro hc
        apply hnZ
        rw [fullBlocks_encodeBlockStateD3]
        simp [hc]
      have hne2 : onesInBlock x.1 (minimalBlockOf G himp p).1 ≠ 2 := by
        intro hc
        have hm : minimalBlockOf G himp p ∈ Finset.univ.filter
            (fun C : MinimalBlockIndex G himp => onesInBlock x.1 C.1 = 2) := by
          simp [hc]
        have hz := x.2.2.2.2
        rw [← card_filter_onesInBlock G himp x.1 2, Finset.card_eq_zero] at hz
        simpa [hz] using hm
      have hc : onesInBlock x.1 (minimalBlockOf G himp p).1 = 1 := by omega
      rw [singletonBlocks_encodeBlockStateD3]
      simp [hc]
    refine ⟨hS, ?_⟩
    have ht := (decodeBlockStateD3_eq_true_iff_of_mem_singletonBlocks G himp h3 r
      (minimalBlockOf G himp p) hS p (mem_minimalBlockOf G himp p)).1 ?_
    · exact ht.symm
    · rw [show decodeBlockStateD3 G himp h3 r = x.1 by
        exact decode_encodeBlockStateD3 G himp h3 a b c x]
      exact hp

/-- The pair-containing rows of a different-block profile are exactly the four
possibilities full/full, full/singleton, singleton/full, and
singleton/singleton.  The nested sum makes disjointness part of the type. -/
noncomputable def differentPairProfileEquivFourComponents
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n) :
    {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
      x.1 p = true ∧ x.1 q = true} ≃
      DifferentFullFullProfileD3 G himp h3 a b c p q ⊕
        (DifferentFullSingletonProfileD3 G himp h3 a b c p q ⊕
          (DifferentFullSingletonProfileD3 G himp h3 a b c q p ⊕
            DifferentSingletonSingletonProfileD3 G himp h3 a b c p q)) := by
  classical
  let toFun : {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
      x.1 p = true ∧ x.1 q = true} →
      DifferentFullFullProfileD3 G himp h3 a b c p q ⊕
        (DifferentFullSingletonProfileD3 G himp h3 a b c p q ⊕
          (DifferentFullSingletonProfileD3 G himp h3 a b c q p ⊕
            DifferentSingletonSingletonProfileD3 G himp h3 a b c p q)) := fun x =>
    if hpF : minimalBlockOf G himp p ∈
        fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1) then
      if hqF : minimalBlockOf G himp q ∈
          fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1) then
        Sum.inl ⟨x.1, hpF, hqF⟩
      else
        Sum.inr (Sum.inl ⟨x.1, hpF,
          (full_or_selectedSingleton_of_true G himp h3 a b c x.1 q x.2.2).resolve_left hqF⟩)
    else
      if hqF : minimalBlockOf G himp q ∈
          fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1) then
        Sum.inr (Sum.inr (Sum.inl ⟨x.1, hqF,
          (full_or_selectedSingleton_of_true G himp h3 a b c x.1 p x.2.1).resolve_left hpF⟩))
      else
        Sum.inr (Sum.inr (Sum.inr ⟨x.1,
          (full_or_selectedSingleton_of_true G himp h3 a b c x.1 p x.2.1).resolve_left hpF,
          (full_or_selectedSingleton_of_true G himp h3 a b c x.1 q x.2.2).resolve_left hqF⟩))
  let invFun : DifferentFullFullProfileD3 G himp h3 a b c p q ⊕
        (DifferentFullSingletonProfileD3 G himp h3 a b c p q ⊕
          (DifferentFullSingletonProfileD3 G himp h3 a b c q p ⊕
            DifferentSingletonSingletonProfileD3 G himp h3 a b c p q)) →
      {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
        x.1 p = true ∧ x.1 q = true}
    | Sum.inl x => ⟨x.1, differentFullFullProfile_pair_true G himp h3 a b c p q x⟩
    | Sum.inr (Sum.inl x) =>
        ⟨x.1, differentFullSingletonProfile_pair_true G himp h3 a b c p q x⟩
    | Sum.inr (Sum.inr (Sum.inl x)) =>
        ⟨x.1, (differentFullSingletonProfile_pair_true
          G himp h3 a b c q p x).symm⟩
    | Sum.inr (Sum.inr (Sum.inr x)) =>
        ⟨x.1, differentSingletonSingletonProfile_pair_true G himp h3 a b c p q x⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro x
    by_cases hpF : minimalBlockOf G himp p ∈
        fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1)
    · by_cases hqF : minimalBlockOf G himp q ∈
          fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1)
      · simp only [toFun, dif_pos hpF, dif_pos hqF, invFun]
      · simp only [toFun, dif_pos hpF, dif_neg hqF, invFun]
    · by_cases hqF : minimalBlockOf G himp q ∈
          fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1)
      · simp only [toFun, dif_neg hpF, dif_pos hqF, invFun]
      · simp only [toFun, dif_neg hpF, dif_neg hqF, invFun]
  · intro y
    rcases y with x | x
    · simp only [invFun, toFun]
      rw [dif_pos x.2.1, dif_pos x.2.2]
      congr 1
    · rcases x with x | x
      · have hnq : minimalBlockOf G himp q ∉
            fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1) := by
          intro hqF
          exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks _) hqF x.2.2.choose
        simp only [invFun, toFun]
        rw [dif_pos x.2.1, dif_neg hnq]
        congr 1
      · rcases x with x | x
        · have hnp : minimalBlockOf G himp p ∉
              fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1) := by
            intro hpF
            exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks _) hpF x.2.2.choose
          simp only [invFun, toFun]
          rw [dif_neg hnp, dif_pos x.2.1]
          congr 1
        · have hnp : minimalBlockOf G himp p ∉
              fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1) := by
            intro hpF
            exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks _) hpF x.2.1.choose
          have hnq : minimalBlockOf G himp q ∉
              fullBlocks (encodeBlockStateD3 G himp h3 a b c x.1) := by
            intro hqF
            exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks _) hqF x.2.2.choose
          simp only [invFun, toFun]
          rw [dif_neg hnp, dif_neg hnq]
          congr 1

/-- Cardinality of the pair-containing profile subtype as the sum of the four
concrete, disjoint components. -/
theorem card_differentPairProfile_eq_fourComponents
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat) (p q : Fin n) :
    Nat.card {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
        x.1 p = true ∧ x.1 q = true} =
      Nat.card (DifferentFullFullProfileD3 G himp h3 a b c p q) +
      Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c p q) +
      Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c q p) +
      Nat.card (DifferentSingletonSingletonProfileD3 G himp h3 a b c p q) := by
  letI : Finite (DifferentFullFullProfileD3 G himp h3 a b c p q) :=
    Finite.of_injective (fun x => x.1.1) (by
      intro x y h
      exact Subtype.ext (Subtype.ext h))
  letI : Finite (DifferentFullSingletonProfileD3 G himp h3 a b c p q) :=
    Finite.of_injective (fun x => x.1.1) (by
      intro x y h
      exact Subtype.ext (Subtype.ext h))
  letI : Finite (DifferentFullSingletonProfileD3 G himp h3 a b c q p) :=
    Finite.of_injective (fun x => x.1.1) (by
      intro x y h
      exact Subtype.ext (Subtype.ext h))
  letI : Finite (DifferentSingletonSingletonProfileD3 G himp h3 a b c p q) :=
    Finite.of_injective (fun x => x.1.1) (by
      intro x y h
      exact Subtype.ext (Subtype.ext h))
  rw [Nat.card_congr (differentPairProfileEquivFourComponents
    G himp h3 a b c p q)]
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum]
  omega

/-- Complete choose-form count for a pair in two distinct minimal blocks. -/
theorem pairIncidenceCount_Profile_differentMinimalBlock_choose
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    pairIncidenceCount (ProfileD3 G himp a b c) p q =
      ((blockCount G himp - 2).choose (a - 2) *
        (blockCount G himp - a).choose b * 3 ^ b) +
      2 * ((blockCount G himp - 2).choose (a - 1) *
        (blockCount G himp - a - 1).choose (b - 1) * 3 ^ (b - 1)) +
      ((blockCount G himp - 2).choose a *
        (blockCount G himp - 2 - a).choose (b - 2) * 3 ^ (b - 2)) := by
  classical
  unfold pairIncidenceCount
  let P := {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
    x.1 p = true ∧ x.1 q = true}
  calc
    Set.ncard {x | x ∈ ProfileD3 G himp a b c ∧ x p = true ∧ x q = true} =
        Nat.card P := by
      rw [← Set.ncard_univ]
      apply Set.ncard_congr (fun x hx => (⟨⟨x, hx.1⟩, hx.2⟩ : P))
      · intro x hx
        exact Set.mem_univ _
      · intro x y hx hy hxy
        exact congrArg (fun z : P => z.1.1) hxy
      · intro y hy
        exact ⟨y.1.1, ⟨y.1.2, y.2⟩, rfl⟩
    _ = Nat.card (DifferentFullFullProfileD3 G himp h3 a b c p q) +
        Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c p q) +
        Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c q p) +
        Nat.card (DifferentSingletonSingletonProfileD3 G himp h3 a b c p q) := by
      exact card_differentPairProfile_eq_fourComponents G himp h3 a b c p q
    _ = _ := by
      rw [card_DifferentFullFullProfileD3 G himp h3 a b c hsplit p q hdiff ha,
        card_DifferentFullSingletonProfileD3 G himp h3 a b c hsplit p q hdiff (by omega) (by omega),
        card_DifferentSingletonFullProfileD3 G himp h3 a b c hsplit p q hdiff (by omega) (by omega),
        card_DifferentSingletonSingletonProfileD3 G himp h3 a b c hsplit p q hdiff hb]
      ring

/-- Complete guarded choose-form count for a pair in two distinct minimal
blocks, including the boundary cases `b = 0, 1`. -/
theorem pairIncidenceCount_Profile_differentMinimalBlock_guarded_choose
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    pairIncidenceCount (ProfileD3 G himp a b c) p q =
      (if 2 ≤ a then
        (blockCount G himp - 2).choose (a - 2) *
          (blockCount G himp - a).choose b * 3 ^ b
      else 0) +
      (if 1 ≤ a ∧ 1 ≤ b then
        2 * ((blockCount G himp - 2).choose (a - 1) *
          (blockCount G himp - a - 1).choose (b - 1) * 3 ^ (b - 1))
      else 0) +
      (if 2 ≤ b then
        (blockCount G himp - 2).choose a *
          (blockCount G himp - 2 - a).choose (b - 2) * 3 ^ (b - 2)
      else 0) := by
  classical
  unfold pairIncidenceCount
  let P := {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
    x.1 p = true ∧ x.1 q = true}
  calc
    Set.ncard {x | x ∈ ProfileD3 G himp a b c ∧ x p = true ∧ x q = true} =
        Nat.card P := by
      rw [← Set.ncard_univ]
      apply Set.ncard_congr (fun x hx => (⟨⟨x, hx.1⟩, hx.2⟩ : P))
      · intro x hx
        exact Set.mem_univ _
      · intro x y hx hy hxy
        exact congrArg (fun z : P => z.1.1) hxy
      · intro y hy
        exact ⟨y.1.1, ⟨y.1.2, y.2⟩, rfl⟩
    _ = Nat.card (DifferentFullFullProfileD3 G himp h3 a b c p q) +
        Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c p q) +
        Nat.card (DifferentFullSingletonProfileD3 G himp h3 a b c q p) +
        Nat.card (DifferentSingletonSingletonProfileD3 G himp h3 a b c p q) := by
      exact card_differentPairProfile_eq_fourComponents G himp h3 a b c p q
    _ = _ := by
      rw [card_DifferentFullFullProfile_guarded G himp h3 a b c hsplit p q hdiff,
        card_DifferentFullSingletonProfile_guarded G himp h3 a b c hsplit p q hdiff,
        card_DifferentFullSingletonProfile_guarded G himp h3 a b c hsplit q p hdiff.symm,
        card_DifferentSingletonSingletonProfile_guarded
          G himp h3 a b c hsplit p q hdiff]
      by_cases hfs : 1 ≤ a ∧ 1 ≤ b
      · simp only [if_pos hfs]
        ring
      · simp only [if_neg hfs, add_zero]

/-! ## Incidence recognition of the actual three-point block system -/

/-- The common incidence value for two distinct points in one three-point block. -/
def samePairChooseCountD3 (N a b : Nat) : Nat :=
  (N - 1).choose (a - 1) * (N - a).choose b * 3 ^ b

/-- The guarded incidence value for points in two different three-point blocks. -/
def differentPairChooseCountD3 (N a b : Nat) : Nat :=
  (if 2 ≤ a then (N - 2).choose (a - 2) * (N - a).choose b * 3 ^ b else 0) +
  (if 1 ≤ a ∧ 1 ≤ b then
    2 * ((N - 2).choose (a - 1) * (N - a - 1).choose (b - 1) * 3 ^ (b - 1))
   else 0) +
  (if 2 ≤ b then (N - 2).choose a * (N - 2 - a).choose (b - 2) * 3 ^ (b - 2)
   else 0)

/-- Exact nondegeneracy condition needed by incidence recognition: a full block
is available, and the computed same- and different-block values differ. -/
def ProfileD3IncidenceNondegenerate (N a b : Nat) : Prop :=
  0 < a ∧ samePairChooseCountD3 N a b ≠ differentPairChooseCountD3 N a b

 theorem pairIncidenceCount_ProfileD3_different_eq_differentPairChooseCountD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp) (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    pairIncidenceCount (ProfileD3 G himp a b c) p q =
      differentPairChooseCountD3 (blockCount G himp) a b := by
  exact pairIncidenceCount_Profile_differentMinimalBlock_guarded_choose
    G himp h3 a b c hsplit p q hdiff

/-- Equality of chosen minimal blocks is exactly the concrete same-block predicate. -/
theorem sameMinimalBlock_iff_minimalBlockOf_eq_D3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (p q : Fin n) :
    sameMinimalBlock G himp p q ↔ minimalBlockOf G himp p = minimalBlockOf G himp q := by
  constructor
  · rintro ⟨C, hC, hp, hq⟩
    exact (minimalBlockOf_eq_of_mem G himp p ⟨C, hC⟩ hp).trans
      (minimalBlockOf_eq_of_mem G himp q ⟨C, hC⟩ hq).symm
  · intro h
    exact ⟨(minimalBlockOf G himp p).1, (minimalBlockOf G himp p).2,
      mem_minimalBlockOf G himp p, h ▸ mem_minimalBlockOf G himp q⟩

/-- Under the exact arithmetic nondegeneracy predicate, incidence recognizes
whether two distinct coordinates lie in the same actual minimal block. -/
theorem pairIncidenceCount_ProfileD3_eq_samePairChooseCountD3_iff_sameMinimalBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (hnon : ProfileD3IncidenceNondegenerate (blockCount G himp) a b)
    (p q : Fin n) (hpq : p ≠ q) :
    pairIncidenceCount (ProfileD3 G himp a b c) p q =
        samePairChooseCountD3 (blockCount G himp) a b ↔
      sameMinimalBlock G himp p q := by
  constructor
  · intro hcount
    by_contra hnot
    have hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q := by
      intro heq
      exact hnot ((sameMinimalBlock_iff_minimalBlockOf_eq_D3 G himp p q).2 heq)
    have hd := pairIncidenceCount_ProfileD3_different_eq_differentPairChooseCountD3
      G himp h3 a b c hsplit p q hdiff
    exact hnon.2 (hcount.symm.trans hd)
  · intro hsame
    exact pairIncidenceCount_ProfileD3_sameMinimalBlock_choose
      G himp h3 a b c hnon.1 hsplit p q hpq hsame

/-- A permutation preserving the same-block predicate sends inverse images of
actual three-point blocks to actual blocks. -/
theorem inv_image_mem_blockOrbit_of_preserves_sameMinimalBlock_D3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ p q, sameMinimalBlock G himp (σ p) (σ q) ↔
      sameMinimalBlock G himp p q)
    (C : Set (Fin n)) (hC : C ∈ blockOrbit G (minimalBlock G himp)) :
    (⇑σ⁻¹) '' C ∈ blockOrbit G (minimalBlock G himp) := by
  classical
  have hC3 : C.ncard = 3 := minimalBlockIndex_ncard_eq3 G himp h3 ⟨C, hC⟩
  have hCne : C.Nonempty := by
    by_contra hn
    have he : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he] at hC3
    simp at hC3
  obtain ⟨p, hp⟩ := hCne
  let D := minimalBlockOf G himp (σ⁻¹ p)
  have heq : (⇑σ⁻¹) '' C = D.1 := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hsame : sameMinimalBlock G himp (σ⁻¹ p) (σ⁻¹ y) := by
        apply (hσ (σ⁻¹ p) (σ⁻¹ y)).mp
        simpa using (⟨C, hC, hp, hy⟩ : sameMinimalBlock G himp p y)
      have hb := (sameMinimalBlock_iff_minimalBlockOf_eq_D3
        G himp (σ⁻¹ p) (σ⁻¹ y)).1 hsame
      have hm := mem_minimalBlockOf G himp (σ⁻¹ y)
      rw [← hb] at hm
      exact hm
    · intro hz
      have hDz : minimalBlockOf G himp z = D :=
        minimalBlockOf_eq_of_mem G himp z D hz
      have hsame0 : sameMinimalBlock G himp (σ⁻¹ p) z :=
        (sameMinimalBlock_iff_minimalBlockOf_eq_D3 G himp _ _).2 hDz.symm
      have hsame : sameMinimalBlock G himp p (σ z) := by
        simpa using (hσ (σ⁻¹ p) z).2 hsame0
      have hb := (sameMinimalBlock_iff_minimalBlockOf_eq_D3 G himp p (σ z)).1 hsame
      have hpblock : minimalBlockOf G himp p = ⟨C, hC⟩ :=
        minimalBlockOf_eq_of_mem G himp p ⟨C, hC⟩ hp
      refine ⟨σ z, ?_, by simp⟩
      have hm := mem_minimalBlockOf G himp (σ z)
      rw [← hb, hpblock] at hm
      exact hm
  rw [heq]
  exact D.2

/-- Preservation of same-block incidence implies membership in the full actual
block-system stabilizer in the three-point case. -/
theorem mem_blockSystemStabilizer_of_preserves_sameMinimalBlock_D3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ p q, sameMinimalBlock G himp (σ p) (σ q) ↔
      sameMinimalBlock G himp p q) :
    σ ∈ blockSystemStabilizer G himp := by
  classical
  change ∀ x : BoolSeq n, x.rightAct σ ∈ blockRelation G himp ↔ x ∈ blockRelation G himp
  intro x
  constructor
  · rintro ⟨C, hC, hx⟩
    have hσinv : ∀ p q, sameMinimalBlock G himp (σ⁻¹ p) (σ⁻¹ q) ↔
        sameMinimalBlock G himp p q := by
      intro p q
      simpa using (hσ (σ⁻¹ p) (σ⁻¹ q)).symm
    have hpost := inv_image_mem_blockOrbit_of_preserves_sameMinimalBlock_D3
      G himp h3 σ⁻¹ hσinv C hC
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
      inv_image_mem_blockOrbit_of_preserves_sameMinimalBlock_D3 G himp h3 σ hσ C hC,
      incidenceRow_rightAct C σ⟩

/-- Every nondegenerate actual D3 profile stabilizer preserves the actual
minimal-block system. -/
theorem relationStabilizer_ProfileD3_le_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (hnon : ProfileD3IncidenceNondegenerate (blockCount G himp) a b) :
    relationStabilizer (ProfileD3 G himp a b c) ≤ blockSystemStabilizer G himp := by
  intro σ hσR
  apply mem_blockSystemStabilizer_of_preserves_sameMinimalBlock_D3 G himp h3 σ
  intro p q
  by_cases hpq : p = q
  · subst q
    simp only [sameMinimalBlock_refl]
  · have hσpq : σ p ≠ σ q := fun h => hpq (σ.injective h)
    rw [← pairIncidenceCount_ProfileD3_eq_samePairChooseCountD3_iff_sameMinimalBlock
      G himp h3 a b c hsplit hnon (σ p) (σ q) hσpq,
      ← pairIncidenceCount_ProfileD3_eq_samePairChooseCountD3_iff_sameMinimalBlock
      G himp h3 a b c hsplit hnon p q hpq]
    rw [pairIncidenceCount_eq_of_mem_relationStabilizer
      (ProfileD3 G himp a b c) σ hσR p q]

end D3Incidence

end BooleanQ2.DanusTransitive

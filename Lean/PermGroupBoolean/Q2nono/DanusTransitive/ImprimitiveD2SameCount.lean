import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2
open PermGroupBoolean
open BooleanQ2.DanusTransitive
open BooleanQ2.DanusTransitive.BlockStateChoice

namespace BooleanQ2.DanusTransitive

noncomputable def extendPuncturedState
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (r : BlockStateChoice {j : I // j ≠ i} a b) : BlockStateChoice I a b := by
  classical
  let emb : {j : I // j ≠ i} ↪ I := Function.Embedding.subtype _
  let Z : Finset I := r.1.1.map emb
  have hZcard : Z.card = a := by
    dsimp only [Z]
    rw [Finset.card_map]
    exact zeroBlocks_card r
  let Z' : (Finset.univ : Finset I).powersetCard a :=
    ⟨Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hZcard⟩⟩
  let S : Finset I := r.2.1.1.map emb
  have hScard : S.card = b := by
    dsimp only [S]
    rw [Finset.card_map]
    exact singletonBlocks_card r
  have hSsub : S ⊆ (Finset.univ : Finset I) \ Z := by
    intro j hj
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [S, Z, Finset.mem_map] at hj ⊢
    obtain ⟨j', hj', rfl⟩ := hj
    intro hz
    obtain ⟨k, hk, heq⟩ := hz
    have : k = j' := Subtype.ext heq
    subst k
    exact Finset.disjoint_left.1
      (zeroBlocks_disjoint_singletonBlocks r) hk hj'
  let S' : ((Finset.univ : Finset I) \ Z').powersetCard b :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨Z', S', ?_⟩
  intro C
  have hne : C.1 ≠ i := by
    intro h
    have hm := C.2
    change C.1 ∈ S at hm
    simp only [S, Finset.mem_map] at hm
    obtain ⟨j, _, hj⟩ := hm
    exact j.2 (hj.trans h)
  let j : {j : I // j ≠ i} := ⟨C.1, hne⟩
  have hjS : j ∈ singletonBlocks r := by
    have hm := C.2
    change C.1 ∈ S at hm
    simp only [S, Finset.mem_map] at hm
    obtain ⟨k, hk, hkeq⟩ := hm
    have : k = j := Subtype.ext hkeq
    simpa [this] using hk
  exact r.2.2 ⟨j, hjS⟩

@[simp] theorem zeroBlocks_extendPuncturedState
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (r : BlockStateChoice {j : I // j ≠ i} a b) :
    zeroBlocks (extendPuncturedState i a b r) =
      (zeroBlocks r).map (Function.Embedding.subtype _) := rfl

@[simp] theorem singletonBlocks_extendPuncturedState
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (r : BlockStateChoice {j : I // j ≠ i} a b) :
    singletonBlocks (extendPuncturedState i a b r) =
      (singletonBlocks r).map (Function.Embedding.subtype _) := rfl

noncomputable def restrictFullState
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (q : BlockStateChoice I a b) (hi : i ∈ fullBlocks q) :
    BlockStateChoice {j : I // j ≠ i} a b := by
  classical
  let p : I → Prop := fun j => j ≠ i
  let Z : Finset {j : I // j ≠ i} := (zeroBlocks q).subtype p
  have hZcard : Z.card = a := by
    dsimp only [Z]
    rw [Finset.card_subtype]
    have hni : i ∉ zeroBlocks q := ((mem_fullBlocks_iff q i).mp hi).1
    have heq : (zeroBlocks q).filter p = zeroBlocks q := by
      ext j
      simp only [Finset.mem_filter, p]
      constructor
      · exact And.left
      · intro hj
        exact ⟨hj, fun h => hni (h ▸ hj)⟩
    rw [heq]
    exact zeroBlocks_card q
  let Z' : (Finset.univ : Finset {j : I // j ≠ i}).powersetCard a :=
    ⟨Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hZcard⟩⟩
  let S : Finset {j : I // j ≠ i} := (singletonBlocks q).subtype p
  have hScard : S.card = b := by
    dsimp only [S]
    rw [Finset.card_subtype]
    have hni : i ∉ singletonBlocks q := ((mem_fullBlocks_iff q i).mp hi).2
    have heq : (singletonBlocks q).filter p = singletonBlocks q := by
      ext j
      simp only [Finset.mem_filter, p]
      constructor
      · exact And.left
      · intro hj
        exact ⟨hj, fun h => hni (h ▸ hj)⟩
    rw [heq]
    exact singletonBlocks_card q
  have hSsub : S ⊆ (Finset.univ : Finset {j : I // j ≠ i}) \ Z := by
    intro j hj
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hz
    have hjS : j.1 ∈ singletonBlocks q := by simpa [S, p] using hj
    have hjZ : j.1 ∈ zeroBlocks q := by simpa [Z, p] using hz
    exact Finset.disjoint_left.1 (zeroBlocks_disjoint_singletonBlocks q) hjZ hjS
  let S' : ((Finset.univ : Finset {j : I // j ≠ i}) \ Z').powersetCard b :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨Z', S', ?_⟩
  intro C
  have hmem : C.1.1 ∈ singletonBlocks q := by
    have hm := C.2
    change C.1 ∈ S at hm
    change C.1 ∈ Finset.subtype p (singletonBlocks q) at hm
    exact Finset.mem_subtype.mp hm
  exact q.2.2 ⟨C.1.1, hmem⟩

theorem restrictFullState_extendPuncturedState
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (r : BlockStateChoice {j : I // j ≠ i} a b) :
    restrictFullState i a b (extendPuncturedState i a b r) (by
      rw [mem_fullBlocks_iff]
      simp) = r := by
  classical
  rcases r with ⟨Z, S, choice⟩
  let lhs := restrictFullState i a b
    (extendPuncturedState i a b ⟨Z, S, choice⟩) (by
      rw [mem_fullBlocks_iff]
      simp)
  have hZ : lhs.1 = Z := by
    apply Subtype.ext
    ext j
    change j ∈ Finset.subtype (fun k : I => k ≠ i)
      (Finset.map (Function.Embedding.subtype _) Z.1) ↔ j ∈ Z.1
    rw [Finset.mem_subtype]
    simpa [j.2]
  apply Sigma.ext hZ
  let r : Sigma fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ Z.1).powersetCard b =>
      (T.1 → Fin 2) := hZ ▸ lhs.2
  have her : HEq lhs.2 r := by
    dsimp only [r]
    exact (eqRec_heq
      (φ := fun Z : (Finset.univ : Finset {j : I // j ≠ i}).powersetCard a =>
        Sigma fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ Z.1).powersetCard b =>
          (T.1 → Fin 2)) hZ lhs.2).symm
  apply her.trans
  apply heq_of_eq
  have hSval : lhs.2.1.1 = S.1 := by
    ext j
    change j ∈ Finset.subtype (fun k : I => k ≠ i)
      (Finset.map (Function.Embedding.subtype _) S.1) ↔ j ∈ S.1
    rw [Finset.mem_subtype]
    simpa [j.2]
  have transport_outer_fst_val
      (Z Z' : (Finset.univ : Finset {j : I // j ≠ i}).powersetCard a)
      (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ Z.1).powersetCard b =>
        (T.1 → Fin 2)) :
      (hz ▸ u).1.1 = u.1.1 := by
    subst Z'
    rfl
  have hS : r.1 = S := by
    apply Subtype.ext
    exact (transport_outer_fst_val lhs.1 Z hZ lhs.2).trans hSval
  apply Sigma.ext hS
  let t : S.1 → Fin 2 := hS ▸ r.2
  have hert : HEq r.2 t := by
    dsimp only [t]
    exact (eqRec_heq
      (φ := fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ Z.1).powersetCard b =>
        (T.1 → Fin 2)) hS r.2).symm
  apply hert.trans
  apply heq_of_eq
  have transport_choice_apply
      (Z Z' : (Finset.univ : Finset {j : I // j ≠ i}).powersetCard a)
      (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ Z.1).powersetCard b =>
        (T.1 → Fin 2))
      (T' : ((Finset.univ : Finset {j : I // j ≠ i}) \ Z'.1).powersetCard b)
      (hs : (hz ▸ u).1 = T') (C : {j : I // j ≠ i})
      (hC : C ∈ u.1.1) (hC' : C ∈ T'.1) :
      Eq.rec (motive := fun T _ => T.1 → Fin 2) (hz ▸ u).2 hs ⟨C, hC'⟩ =
        u.2 ⟨C, hC⟩ := by
    subst Z'
    simp at hs ⊢
    subst T'
    rfl
  funext C
  dsimp only [t, r]
  rw [transport_choice_apply lhs.1 Z hZ lhs.2 S hS C.1
    (by rw [hSval]; exact C.2) C.2]
  simp [lhs, restrictFullState, extendPuncturedState]


theorem extendPuncturedState_restrictFullState
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (q : BlockStateChoice I a b) (hi : i ∈ fullBlocks q) :
    extendPuncturedState i a b (restrictFullState i a b q hi) = q := by
  classical
  rcases q with ⟨Z, S, choice⟩
  let lhs := extendPuncturedState i a b
    (restrictFullState i a b ⟨Z, S, choice⟩ hi)
  have hniZ : i ∉ Z.1 := ((mem_fullBlocks_iff ⟨Z, S, choice⟩ i).mp hi).1
  have hniS : i ∉ S.1 := ((mem_fullBlocks_iff ⟨Z, S, choice⟩ i).mp hi).2
  have hZ : lhs.1 = Z := by
    apply Subtype.ext
    ext j
    change j ∈ Finset.map (Function.Embedding.subtype _)
      (Finset.subtype (fun k : I => k ≠ i) Z.1) ↔ j ∈ Z.1
    rw [Finset.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact Finset.mem_subtype.mp hk
    · intro hj
      refine ⟨⟨j, fun h => hniZ (h ▸ hj)⟩,
        Finset.mem_subtype.mpr hj, rfl⟩
  apply Sigma.ext hZ
  let r : Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
      (T.1 → Fin 2) := hZ ▸ lhs.2
  have her : HEq lhs.2 r := by
    dsimp only [r]
    exact (eqRec_heq
      (φ := fun Z : (Finset.univ : Finset I).powersetCard a =>
        Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
          (T.1 → Fin 2)) hZ lhs.2).symm
  apply her.trans
  apply heq_of_eq
  have hSval : lhs.2.1.1 = S.1 := by
    ext j
    change j ∈ Finset.map (Function.Embedding.subtype _)
      (Finset.subtype (fun k : I => k ≠ i) S.1) ↔ j ∈ S.1
    rw [Finset.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact Finset.mem_subtype.mp hk
    · intro hj
      refine ⟨⟨j, fun h => hniS (h ▸ hj)⟩,
        Finset.mem_subtype.mpr hj, rfl⟩
  have transport_outer_fst_val
      (Z Z' : (Finset.univ : Finset I).powersetCard a) (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
        (T.1 → Fin 2)) : (hz ▸ u).1.1 = u.1.1 := by
    subst Z'
    rfl
  have hS : r.1 = S := by
    apply Subtype.ext
    exact (transport_outer_fst_val lhs.1 Z hZ lhs.2).trans hSval
  apply Sigma.ext hS
  let t : S.1 → Fin 2 := hS ▸ r.2
  have hert : HEq r.2 t := by
    dsimp only [t]
    exact (eqRec_heq
      (φ := fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
        (T.1 → Fin 2)) hS r.2).symm
  apply hert.trans
  apply heq_of_eq
  have transport_choice_apply
      (Z Z' : (Finset.univ : Finset I).powersetCard a) (hz : Z = Z')
      (u : Sigma fun T : ((Finset.univ : Finset I) \ Z.1).powersetCard b =>
        (T.1 → Fin 2))
      (T' : ((Finset.univ : Finset I) \ Z'.1).powersetCard b)
      (hs : (hz ▸ u).1 = T') (C : I)
      (hC : C ∈ u.1.1) (hC' : C ∈ T'.1) :
      Eq.rec (motive := fun T _ => T.1 → Fin 2) (hz ▸ u).2 hs ⟨C, hC'⟩ =
        u.2 ⟨C, hC⟩ := by
    subst Z'
    simp at hs ⊢
    subst T'
    rfl
  funext C
  dsimp only [t, r]
  rw [transport_choice_apply lhs.1 Z hZ lhs.2 S hS C.1
    (by rw [hSval]; exact C.2) C.2]
  simp [lhs, restrictFullState, extendPuncturedState]

noncomputable def fullStateEquivPunctured
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) :
    {q : BlockStateChoice I a b // i ∈ fullBlocks q} ≃
      BlockStateChoice {j : I // j ≠ i} a b where
  toFun q := restrictFullState i a b q.1 q.2
  invFun r := ⟨extendPuncturedState i a b r, by
    rw [mem_fullBlocks_iff]
    simp⟩
  left_inv q := Subtype.ext (extendPuncturedState_restrictFullState i a b q.1 q.2)
  right_inv := restrictFullState_extendPuncturedState i a b

 theorem card_fullBlockStateChoice
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) :
    Fintype.card {q : BlockStateChoice I a b // i ∈ fullBlocks q} =
      (Fintype.card I - 1).choose a *
      (Fintype.card I - 1 - a).choose b * 2 ^ b := by
  classical
  rw [Fintype.card_congr (fullStateEquivPunctured i a b),
    card_BlockStateChoice]
  have hcard : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun j : I => j = i)]
    simp
  rw [hcard]

theorem fullBlock_encodeBlockState_iff_pair_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (p q : Fin n) (hpq : p ≠ q) (hsame : sameMinimalBlock G himp p q)
    (x : {x : BoolSeq n // x ∈ Profile G himp a b c}) :
    minimalBlockOf G himp p ∈ fullBlocks (encodeBlockState G himp h2 a b c x) ↔
      x.1 p = true ∧ x.1 q = true := by
  classical
  obtain ⟨C, hC, hpC, hqC⟩ := hsame
  let C' : MinimalBlockIndex G himp := ⟨C, hC⟩
  have hCp : minimalBlockOf G himp p = C' :=
    minimalBlockOf_eq_of_mem G himp p C' hpC
  have hpC' : p ∈ (minimalBlockOf G himp p).1 := mem_minimalBlockOf G himp p
  have hqC' : q ∈ (minimalBlockOf G himp p).1 := by
    rw [hCp]
    exact hqC
  constructor
  · intro hfull
    have hp := decodeBlockState_eq_true_of_mem_fullBlocks G himp h2
      (encodeBlockState G himp h2 a b c x) _ hfull p hpC'
    have hq := decodeBlockState_eq_true_of_mem_fullBlocks G himp h2
      (encodeBlockState G himp h2 a b c x) _ hfull q hqC'
    rw [decode_encodeBlockState G himp h2 a b c x] at hp hq
    exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩
    rw [mem_fullBlocks_iff]
    constructor
    · intro hZ
      have hcount : onesInBlock x.1 (minimalBlockOf G himp p).1 = 0 := by
        have hm := hZ
        rw [zeroBlocks_encodeBlockState] at hm
        exact (Finset.mem_filter.mp hm).2
      have := eq_false_of_onesInBlock_eq_zero x.1 _ hcount p hpC'
      simp [hp] at this
    · intro hS
      have hcount : onesInBlock x.1 (minimalBlockOf G himp p).1 = 1 := by
        have hm := hS
        rw [singletonBlocks_encodeBlockState] at hm
        exact (Finset.mem_filter.mp hm).2
      have hpEnd := eq_singletonEndpoint_of_true x.1 _ hcount ⟨p, hpC'⟩ hp
      have hqEnd := eq_singletonEndpoint_of_true x.1 _ hcount ⟨q, hqC'⟩ hq
      exact hpq (congrArg Subtype.val (hpEnd.trans hqEnd.symm))

noncomputable def pairProfileEquivFullState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hpq : p ≠ q) (hsame : sameMinimalBlock G himp p q) :
    {x : {x : BoolSeq n // x ∈ Profile G himp a b c} //
      x.1 p = true ∧ x.1 q = true} ≃
    {r : BlockStateChoice (MinimalBlockIndex G himp) a b //
      minimalBlockOf G himp p ∈ fullBlocks r} :=
  Equiv.subtypeEquiv (profileEquivBlockStateChoice G himp h2 a b c hsplit)
    (fun x => (fullBlock_encodeBlockState_iff_pair_true
      G himp h2 a b c p q hpq hsame x).symm)

theorem pairIncidenceCount_Profile_sameMinimalBlock_choose
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hpq : p ≠ q) (hsame : sameMinimalBlock G himp p q) :
    pairIncidenceCount (Profile G himp a b c) p q =
      (blockCount G himp - 1).choose a *
      (blockCount G himp - 1 - a).choose b * 2 ^ b := by
  classical
  unfold pairIncidenceCount
  let e := pairProfileEquivFullState G himp h2 a b c hsplit p q hpq hsame
  calc
    Set.ncard {x | x ∈ Profile G himp a b c ∧ x p = true ∧ x q = true} =
        Set.ncard (Set.univ : Set {r : BlockStateChoice
          (MinimalBlockIndex G himp) a b //
            minimalBlockOf G himp p ∈ fullBlocks r}) := by
      apply Set.ncard_congr (fun x hx => e ⟨⟨x, hx.1⟩, hx.2⟩)
      · intro x hx
        exact Set.mem_univ _
      · intro x y hx hy hxy
        exact congrArg (fun z => z.1.1) (e.injective hxy)
      · intro y hy
        let z := e.symm y
        refine ⟨z.1.1, ⟨z.1.2, z.2⟩, ?_⟩
        simpa [z] using e.apply_symm_apply y
    _ = Fintype.card {r : BlockStateChoice (MinimalBlockIndex G himp) a b //
          minimalBlockOf G himp p ∈ fullBlocks r} := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = (blockCount G himp - 1).choose a *
        (blockCount G himp - 1 - a).choose b * 2 ^ b := by
      rw [card_fullBlockStateChoice]
      rfl

end BooleanQ2.DanusTransitive

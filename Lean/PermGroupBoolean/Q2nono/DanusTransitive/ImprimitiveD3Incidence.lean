import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3
import Mathlib.Tactic

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BlockStateChoiceD3

variable {n : Nat}

/-! ## Puncturing a three-point state at a selected full block -/

noncomputable def extendFullPuncturedStateD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a)
    (r : BlockStateChoiceD3 {j : I // j ≠ i} (a - 1) b) :
    BlockStateChoiceD3 I a b := by
  classical
  let emb : {j : I // j ≠ i} ↪ I := Function.Embedding.subtype _
  let F : Finset I := insert i (r.1.1.map emb)
  have hni : i ∉ r.1.1.map emb := by
    rw [Finset.mem_map]
    rintro ⟨j, _, hj⟩
    exact j.2 hj
  have hFcard : F.card = a := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem hni, Finset.card_map]
    have hr : r.1.1.card = a - 1 := fullBlocks_card r
    rw [hr]
    omega
  let F' : (Finset.univ : Finset I).powersetCard a :=
    ⟨F, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hFcard⟩⟩
  let S : Finset I := r.2.1.1.map emb
  have hScard : S.card = b := by
    dsimp only [S]
    rw [Finset.card_map]
    exact singletonBlocks_card r
  have hSsub : S ⊆ (Finset.univ : Finset I) \ F := by
    intro j hj
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [S, F, Finset.mem_map] at hj ⊢
    obtain ⟨j', hj', heq⟩ := hj
    rw [Finset.mem_insert]
    rintro (hji | hF)
    · exact j'.2 (heq.trans hji)
    rw [Finset.mem_map] at hF
    obtain ⟨k, hk, hkeq⟩ := hF
    have : k = j' := Subtype.ext (hkeq.trans heq.symm)
    subst k
    exact Finset.disjoint_left.1
      (fullBlocks_disjoint_singletonBlocks r) hk hj'
  let S' : ((Finset.univ : Finset I) \ F').powersetCard b :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨F', S', ?_⟩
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

@[simp] theorem fullBlocks_extendFullPuncturedStateD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a)
    (r : BlockStateChoiceD3 {j : I // j ≠ i} (a - 1) b) :
    fullBlocks (extendFullPuncturedStateD3 i a b ha r) =
      insert i ((fullBlocks r).map (Function.Embedding.subtype _)) := rfl

@[simp] theorem singletonBlocks_extendFullPuncturedStateD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a)
    (r : BlockStateChoiceD3 {j : I // j ≠ i} (a - 1) b) :
    singletonBlocks (extendFullPuncturedStateD3 i a b ha r) =
      (singletonBlocks r).map (Function.Embedding.subtype _) := rfl

noncomputable def restrictFullStateD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat)
    (q : BlockStateChoiceD3 I a b) (hi : i ∈ fullBlocks q) :
    BlockStateChoiceD3 {j : I // j ≠ i} (a - 1) b := by
  classical
  let p : I → Prop := fun j => j ≠ i
  let F : Finset {j : I // j ≠ i} := (fullBlocks q).subtype p
  have hFcard : F.card = a - 1 := by
    dsimp only [F]
    rw [Finset.card_subtype]
    have heq : (fullBlocks q).filter p = (fullBlocks q).erase i := by
      ext j
      simp [p, and_comm]
    rw [heq, Finset.card_erase_of_mem hi, fullBlocks_card]
  let F' : (Finset.univ : Finset {j : I // j ≠ i}).powersetCard (a - 1) :=
    ⟨F, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hFcard⟩⟩
  let S : Finset {j : I // j ≠ i} := (singletonBlocks q).subtype p
  have hScard : S.card = b := by
    dsimp only [S]
    rw [Finset.card_subtype]
    have hni : i ∉ singletonBlocks q := by
      intro his
      exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks q) hi his
    have heq : (singletonBlocks q).filter p = singletonBlocks q := by
      ext j
      simp only [Finset.mem_filter, p]
      constructor
      · exact And.left
      · intro hj
        exact ⟨hj, fun h => hni (h ▸ hj)⟩
    rw [heq]
    exact singletonBlocks_card q
  have hSsub : S ⊆ (Finset.univ : Finset {j : I // j ≠ i}) \ F := by
    intro j hj
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hf
    have hjS : j.1 ∈ singletonBlocks q := by simpa [S, p] using hj
    have hjF : j.1 ∈ fullBlocks q := by simpa [F, p] using hf
    exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks q) hjF hjS
  let S' : ((Finset.univ : Finset {j : I // j ≠ i}) \ F').powersetCard b :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  refine ⟨F', S', ?_⟩
  intro C
  have hmem : C.1.1 ∈ singletonBlocks q := by
    have hm := C.2
    change C.1 ∈ S at hm
    change C.1 ∈ Finset.subtype p (singletonBlocks q) at hm
    exact Finset.mem_subtype.mp hm
  exact q.2.2 ⟨C.1.1, hmem⟩

private theorem restrict_extendFullStateD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a)
    (r : BlockStateChoiceD3 {j : I // j ≠ i} (a - 1) b) :
    restrictFullStateD3 i a b (extendFullPuncturedStateD3 i a b ha r) (by simp) = r := by
  classical
  rcases r with ⟨F, S, choice⟩
  let lhs := restrictFullStateD3 i a b
    (extendFullPuncturedStateD3 i a b ha ⟨F, S, choice⟩) (by simp)
  have hF : lhs.1 = F := by
    apply Subtype.ext
    ext j
    change j ∈ Finset.subtype (fun k : I => k ≠ i)
      (insert i (Finset.map (Function.Embedding.subtype _) F.1)) ↔ j ∈ F.1
    rw [Finset.mem_subtype]
    simp [j.2]
  apply Sigma.ext hF
  let r' : Sigma fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ F.1).powersetCard b =>
      (T.1 → Fin 3) := hF ▸ lhs.2
  have her : HEq lhs.2 r' := by
    dsimp only [r']
    exact (eqRec_heq
      (φ := fun F : (Finset.univ : Finset {j : I // j ≠ i}).powersetCard (a - 1) =>
        Sigma fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ F.1).powersetCard b =>
          (T.1 → Fin 3)) hF lhs.2).symm
  apply her.trans
  apply heq_of_eq
  have hSval : lhs.2.1.1 = S.1 := by
    ext j
    change j ∈ Finset.subtype (fun k : I => k ≠ i)
      (Finset.map (Function.Embedding.subtype _) S.1) ↔ j ∈ S.1
    rw [Finset.mem_subtype]
    simpa [j.2]
  have transport_outer_fst_val
      (F F' : (Finset.univ : Finset {j : I // j ≠ i}).powersetCard (a - 1))
      (hf : F = F')
      (u : Sigma fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ F.1).powersetCard b =>
        (T.1 → Fin 3)) : (hf ▸ u).1.1 = u.1.1 := by subst F'; rfl
  have hS : r'.1 = S := by
    apply Subtype.ext
    exact (transport_outer_fst_val lhs.1 F hF lhs.2).trans hSval
  apply Sigma.ext hS
  let t : S.1 → Fin 3 := hS ▸ r'.2
  have hert : HEq r'.2 t := by
    dsimp only [t]
    exact (eqRec_heq
      (φ := fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ F.1).powersetCard b =>
        (T.1 → Fin 3)) hS r'.2).symm
  apply hert.trans
  apply heq_of_eq
  have transport_choice_apply
      (F F' : (Finset.univ : Finset {j : I // j ≠ i}).powersetCard (a - 1))
      (hf : F = F')
      (u : Sigma fun T : ((Finset.univ : Finset {j : I // j ≠ i}) \ F.1).powersetCard b =>
        (T.1 → Fin 3))
      (T' : ((Finset.univ : Finset {j : I // j ≠ i}) \ F'.1).powersetCard b)
      (hs : (hf ▸ u).1 = T') (C : {j : I // j ≠ i})
      (hC : C ∈ u.1.1) (hC' : C ∈ T'.1) :
      Eq.rec (motive := fun T _ => T.1 → Fin 3) (hf ▸ u).2 hs ⟨C, hC'⟩ =
        u.2 ⟨C, hC⟩ := by
    subst F'; simp at hs ⊢; subst T'; rfl
  funext C
  dsimp only [t, r']
  rw [transport_choice_apply lhs.1 F hF lhs.2 S hS C.1
    (by rw [hSval]; exact C.2) C.2]
  simp [lhs, restrictFullStateD3, extendFullPuncturedStateD3]

private theorem extend_restrictFullStateD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a)
    (q : BlockStateChoiceD3 I a b) (hi : i ∈ fullBlocks q) :
    extendFullPuncturedStateD3 i a b ha (restrictFullStateD3 i a b q hi) = q := by
  classical
  rcases q with ⟨F, S, choice⟩
  let lhs := extendFullPuncturedStateD3 i a b ha
    (restrictFullStateD3 i a b ⟨F, S, choice⟩ hi)
  have hniS : i ∉ S.1 := by
    intro his
    exact Finset.disjoint_left.1 (fullBlocks_disjoint_singletonBlocks ⟨F,S,choice⟩) hi his
  have hF : lhs.1 = F := by
    apply Subtype.ext
    ext j
    change j ∈ insert i (Finset.map (Function.Embedding.subtype _)
      (Finset.subtype (fun k : I => k ≠ i) F.1)) ↔ j ∈ F.1
    rw [Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact hi
      · exact Finset.mem_subtype.mp hk
    · intro hj
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr ⟨⟨j, hji⟩, Finset.mem_subtype.mpr hj, rfl⟩
  apply Sigma.ext hF
  let r' : Sigma fun T : ((Finset.univ : Finset I) \ F.1).powersetCard b =>
      (T.1 → Fin 3) := hF ▸ lhs.2
  have her : HEq lhs.2 r' := by
    dsimp only [r']
    exact (eqRec_heq
      (φ := fun F : (Finset.univ : Finset I).powersetCard a =>
        Sigma fun T : ((Finset.univ : Finset I) \ F.1).powersetCard b =>
          (T.1 → Fin 3)) hF lhs.2).symm
  apply her.trans
  apply heq_of_eq
  have hSval : lhs.2.1.1 = S.1 := by
    ext j
    change j ∈ Finset.map (Function.Embedding.subtype _)
      (Finset.subtype (fun k : I => k ≠ i) S.1) ↔ j ∈ S.1
    rw [Finset.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact Finset.mem_subtype.mp hk
    · intro hj
      exact ⟨⟨j, fun h => hniS (h ▸ hj)⟩, Finset.mem_subtype.mpr hj, rfl⟩
  have transport_outer_fst_val
      (F F' : (Finset.univ : Finset I).powersetCard a) (hf : F = F')
      (u : Sigma fun T : ((Finset.univ : Finset I) \ F.1).powersetCard b =>
        (T.1 → Fin 3)) : (hf ▸ u).1.1 = u.1.1 := by subst F'; rfl
  have hS : r'.1 = S := by
    apply Subtype.ext
    exact (transport_outer_fst_val lhs.1 F hF lhs.2).trans hSval
  apply Sigma.ext hS
  let t : S.1 → Fin 3 := hS ▸ r'.2
  have hert : HEq r'.2 t := by
    dsimp only [t]
    exact (eqRec_heq
      (φ := fun T : ((Finset.univ : Finset I) \ F.1).powersetCard b => (T.1 → Fin 3))
      hS r'.2).symm
  apply hert.trans
  apply heq_of_eq
  have transport_choice_apply
      (F F' : (Finset.univ : Finset I).powersetCard a) (hf : F = F')
      (u : Sigma fun T : ((Finset.univ : Finset I) \ F.1).powersetCard b =>
        (T.1 → Fin 3))
      (T' : ((Finset.univ : Finset I) \ F'.1).powersetCard b)
      (hs : (hf ▸ u).1 = T') (C : I)
      (hC : C ∈ u.1.1) (hC' : C ∈ T'.1) :
      Eq.rec (motive := fun T _ => T.1 → Fin 3) (hf ▸ u).2 hs ⟨C, hC'⟩ =
        u.2 ⟨C, hC⟩ := by
    subst F'; simp at hs ⊢; subst T'; rfl
  funext C
  dsimp only [t, r']
  rw [transport_choice_apply lhs.1 F hF lhs.2 S hS C.1
    (by rw [hSval]; exact C.2) C.2]
  simp [lhs, restrictFullStateD3, extendFullPuncturedStateD3]

noncomputable def fullStateD3EquivPunctured
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a) :
    {q : BlockStateChoiceD3 I a b // i ∈ fullBlocks q} ≃
      BlockStateChoiceD3 {j : I // j ≠ i} (a - 1) b where
  toFun q := restrictFullStateD3 i a b q.1 q.2
  invFun r := ⟨extendFullPuncturedStateD3 i a b ha r, by simp⟩
  left_inv q := Subtype.ext (extend_restrictFullStateD3 i a b ha q.1 q.2)
  right_inv := restrict_extendFullStateD3 i a b ha

theorem card_fullBlockStateChoiceD3
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (a b : Nat) (ha : 0 < a) :
    Fintype.card {q : BlockStateChoiceD3 I a b // i ∈ fullBlocks q} =
      (Fintype.card I - 1).choose (a - 1) *
      (Fintype.card I - a).choose b * 3 ^ b := by
  classical
  rw [Fintype.card_congr (fullStateD3EquivPunctured i a b ha),
    card_BlockStateChoiceD3]
  have hcard : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun j : I => j = i)]
    simp
  rw [hcard]
  have hsub : Fintype.card I - 1 - (a - 1) = Fintype.card I - a := by omega
  rw [hsub]

/-! ## Transport to actual profile rows -/

theorem fullBlock_encodeBlockStateD3_iff_pair_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (p q : Fin n) (hpq : p ≠ q) (hsame : sameMinimalBlock G himp p q)
    (x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c}) :
    minimalBlockOf G himp p ∈ fullBlocks (encodeBlockStateD3 G himp h3 a b c x) ↔
      x.1 p = true ∧ x.1 q = true := by
  classical
  obtain ⟨C, hC, hpC, hqC⟩ := hsame
  let C' : MinimalBlockIndex G himp := ⟨C, hC⟩
  have hCp : minimalBlockOf G himp p = C' :=
    minimalBlockOf_eq_of_mem G himp p C' hpC
  have hpC' : p ∈ (minimalBlockOf G himp p).1 := mem_minimalBlockOf G himp p
  have hqC' : q ∈ (minimalBlockOf G himp p).1 := by rw [hCp]; exact hqC
  constructor
  · intro hfull
    have hp := decodeBlockStateD3_eq_true_of_mem_fullBlocks G himp h3
      (encodeBlockStateD3 G himp h3 a b c x) _ hfull p hpC'
    have hq := decodeBlockStateD3_eq_true_of_mem_fullBlocks G himp h3
      (encodeBlockStateD3 G himp h3 a b c x) _ hfull q hqC'
    rw [decode_encodeBlockStateD3 G himp h3 a b c x] at hp hq
    exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩
    rw [fullBlocks_encodeBlockStateD3]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := onesInBlock_le_three G himp h3 x.1 (minimalBlockOf G himp p)
    by_contra hne
    have hcount : onesInBlock x.1 (minimalBlockOf G himp p).1 < 3 := Nat.lt_of_le_of_ne hle hne
    have hcard : (trueEndpointsInBlock x.1 (minimalBlockOf G himp p).1).ncard < 3 := by
      rw [ncard_trueEndpointsInBlock]
      exact hcount
    have hpMem : (⟨p, hpC'⟩ : (minimalBlockOf G himp p).1) ∈
        trueEndpointsInBlock x.1 (minimalBlockOf G himp p).1 := hp
    have hqMem : (⟨q, hqC'⟩ : (minimalBlockOf G himp p).1) ∈
        trueEndpointsInBlock x.1 (minimalBlockOf G himp p).1 := hq
    have htwo : 2 ≤ (trueEndpointsInBlock x.1 (minimalBlockOf G himp p).1).ncard := by
      have hnepq : (⟨p, hpC'⟩ : (minimalBlockOf G himp p).1) ≠ ⟨q, hqC'⟩ :=
        fun h => hpq (congrArg Subtype.val h)
      rw [← Set.ncard_pair hnepq]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro z hz
      rcases hz with (rfl | rfl)
      · exact hpMem
      · exact hqMem
    have hcount2 : onesInBlock x.1 (minimalBlockOf G himp p).1 = 2 := by
      rw [← ncard_trueEndpointsInBlock]
      omega
    have hmem : minimalBlockOf G himp p ∈ Finset.univ.filter
        (fun D : MinimalBlockIndex G himp => onesInBlock x.1 D.1 = 2) := by simp [hcount2]
    have hzero : (Finset.univ.filter
        (fun D : MinimalBlockIndex G himp => onesInBlock x.1 D.1 = 2)).card = 0 := by
      rw [card_filter_onesInBlock G himp x.1 2]
      exact x.2.2.2.2
    rw [Finset.card_eq_zero] at hzero
    simp [hzero] at hmem

noncomputable def pairProfileD3EquivFullState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hpq : p ≠ q) (hsame : sameMinimalBlock G himp p q) :
    {x : {x : BoolSeq n // x ∈ ProfileD3 G himp a b c} //
      x.1 p = true ∧ x.1 q = true} ≃
    {r : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b //
      minimalBlockOf G himp p ∈ fullBlocks r} :=
  Equiv.subtypeEquiv (profileD3EquivBlockStateChoiceD3 G himp h3 a b c hsplit)
    (fun x => (fullBlock_encodeBlockStateD3_iff_pair_true
      G himp h3 a b c p q hpq hsame x).symm)

theorem pairIncidenceCount_ProfileD3_sameMinimalBlock_choose
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (ha : 0 < a) (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hpq : p ≠ q) (hsame : sameMinimalBlock G himp p q) :
    pairIncidenceCount (ProfileD3 G himp a b c) p q =
      (blockCount G himp - 1).choose (a - 1) *
      (blockCount G himp - a).choose b * 3 ^ b := by
  classical
  unfold pairIncidenceCount
  let e := pairProfileD3EquivFullState G himp h3 a b c hsplit p q hpq hsame
  calc
    Set.ncard {x | x ∈ ProfileD3 G himp a b c ∧ x p = true ∧ x q = true} =
        Set.ncard (Set.univ : Set {r : BlockStateChoiceD3
          (MinimalBlockIndex G himp) a b //
            minimalBlockOf G himp p ∈ fullBlocks r}) := by
      apply Set.ncard_congr (fun x hx => e ⟨⟨x, hx.1⟩, hx.2⟩)
      · intro x hx; exact Set.mem_univ _
      · intro x y hx hy hxy
        exact congrArg (fun z => z.1.1) (e.injective hxy)
      · intro y hy
        let z := e.symm y
        refine ⟨z.1.1, ⟨z.1.2, z.2⟩, ?_⟩
        simpa [z] using e.apply_symm_apply y
    _ = Fintype.card {r : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b //
          minimalBlockOf G himp p ∈ fullBlocks r} := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = (blockCount G himp - 1).choose (a - 1) *
        (blockCount G himp - a).choose b * 3 ^ b := by
      rw [card_fullBlockStateChoiceD3 _ _ _ ha]
      rfl

end BooleanQ2.DanusTransitive

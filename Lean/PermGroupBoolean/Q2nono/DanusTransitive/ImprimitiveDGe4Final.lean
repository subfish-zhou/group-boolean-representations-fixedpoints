import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4TaggedMoments
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4Channels
import PermGroupBoolean.Q2.Q2

/-! # Good tagged actual profiles and final `d ≥ 4` no-no assembly -/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive

open BoolSeq
open BooleanQ2.DanusIntransitive

variable {n d : Nat}

/-- The tagged parameters whose actual rank distribution is moment-nondegenerate. -/
def DGe4GoodTaggedIndex (d s : Nat) :=
  {t : DGe4TaggedIndex d s //
    DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t)}

noncomputable instance (d s : Nat) : Fintype (DGe4GoodTaggedIndex d s) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

private def DGe4BadTaggedIndex (d s : Nat) :=
  {t : DGe4TaggedIndex d s //
    ¬ DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t)}

noncomputable instance (d s : Nat) : Fintype (DGe4BadTaggedIndex d s) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

private noncomputable instance (d : Nat) : Fintype (DGe4AnchorShape d) := by
  unfold DGe4AnchorShape
  infer_instance

private theorem card_dGe4AnchorShape (d : Nat) :
    Fintype.card (DGe4AnchorShape d) = (d - 1) + (d - 1).choose 2 := by
  simp [DGe4AnchorShape, card_DGe4InteriorPair]

private theorem badTagged_forget_injective {d s : Nat} (hd : 4 ≤ d) (hs : 2 ≤ s) :
    Function.Injective (fun t : DGe4BadTaggedIndex d s => (t.1.1, t.1.2.1)) := by
  intro u v h
  apply Subtype.ext
  rcases u with ⟨⟨us, ush, ub⟩, hu⟩
  rcases v with ⟨⟨vs, vsh, vb⟩, hv⟩
  simp only at h
  have hsides : us = vs := congrArg Prod.fst h
  have hshapes : ush = vsh := congrArg Prod.snd h
  subst vs
  subst vsh
  have hub := dGe4TaggedDistribution_fixed_tag_shape_scale_unique
    hd hs us ush ub vb hu hv
  subst vb
  rfl

/-- If both endpoint tags at the first adjacent shape are always good, the
usual bad-tag injection misses two distinct values. -/
private theorem card_badTagged_add_two_le_of_firstAdjacent_good
    {d s : Nat} (hd : 4 ≤ d) (hs : 2 ≤ s)
    (shape0 : DGe4AnchorShape d)
    (hgood : ∀ (side : Bool) (b : Fin (dGe4AnchorScaleCount s shape0)),
      DGe4RankMomentNondegenerate d s
        (dGe4TaggedDistribution d s ⟨side, shape0, b⟩)) :
    Fintype.card (DGe4BadTaggedIndex d s) + 2 ≤
      Fintype.card (Bool × DGe4AnchorShape d) := by
  classical
  let a : Bool × DGe4AnchorShape d := (false, shape0)
  let z : Bool × DGe4AnchorShape d := (true, shape0)
  let U := (Finset.univ.erase a).erase z
  let f : DGe4BadTaggedIndex d s → {x : Bool × DGe4AnchorShape d // x ∈ U} :=
    fun t => ⟨(t.1.1, t.1.2.1), by
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro heq
        rcases t with ⟨⟨side, shape, b⟩, ht⟩
        simp only [z] at heq
        have hside : side = true := congrArg Prod.fst heq
        have hshape : shape = shape0 := congrArg Prod.snd heq
        subst side
        subst shape
        exact ht (hgood true b)
      · intro heq
        rcases t with ⟨⟨side, shape, b⟩, ht⟩
        simp only [a] at heq
        have hside : side = false := congrArg Prod.fst heq
        have hshape : shape = shape0 := congrArg Prod.snd heq
        subst side
        subst shape
        exact ht (hgood false b)⟩
  have hf : Function.Injective f := fun u v huv =>
    badTagged_forget_injective hd hs (congrArg Subtype.val huv)
  have hle : Fintype.card (DGe4BadTaggedIndex d s) ≤ Fintype.card {x // x ∈ U} :=
    Fintype.card_le_of_injective f hf
  have haz : a ≠ z := by simp [a, z]
  have hzmem : z ∈ Finset.univ.erase a := by simp [haz.symm]
  have hcardU : Fintype.card {x // x ∈ U} + 2 =
      Fintype.card (Bool × DGe4AnchorShape d) := by
    rw [Fintype.card_coe]
    simp only [U, Finset.card_erase_of_mem hzmem, Finset.card_erase_of_mem
      (Finset.mem_univ a), Finset.card_univ]
    have htwo : 2 ≤ Fintype.card (Bool × DGe4AnchorShape d) := by
      rw [Fintype.card_prod, Fintype.card_bool, card_dGe4AnchorShape]
      omega
    omega
  omega

/-- Good and bad tags partition the complete tagged index type. -/
private theorem card_badTagged_add_card_good (d s : Nat) :
    Fintype.card (DGe4BadTaggedIndex d s) +
        Fintype.card (DGe4GoodTaggedIndex d s) =
      Fintype.card (DGe4TaggedIndex d s) := by
  classical
  have hcomp0 := Fintype.card_subtype_compl (fun t : DGe4TaggedIndex d s =>
    DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t))
  have hbadcard : Fintype.card (DGe4BadTaggedIndex d s) =
      @Fintype.card {t : DGe4TaggedIndex d s //
        ¬ DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t)}
        (Subtype.fintype _) := Fintype.card_congr (Equiv.refl _)
  have hgoodcard : Fintype.card (DGe4GoodTaggedIndex d s) =
      @Fintype.card {t : DGe4TaggedIndex d s //
        DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t)}
        (Subtype.fintype _) := Fintype.card_congr (Equiv.refl _)
  rw [hbadcard, hgoodcard, hcomp0]
  exact Nat.sub_add_cancel (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

/-- The protected endpoint tags supply the exact two-profile surplus at the
remaining isolated hole `(d,s) = (4,20)`.  The former `(7,8)` hole is already
covered by the all-interior-pairs lower bound. -/
theorem two_mul_d_mul_s_sub_three_lt_card_DGe4GoodTaggedIndex_of_hole
    {d s : Nat} (hhole : d = 4 ∧ s = 20) :
    2 * d * s - 3 < Fintype.card (DGe4GoodTaggedIndex d s) := by
  rcases hhole with ⟨rfl, rfl⟩
  have hbad := card_badTagged_add_two_le_of_firstAdjacent_good
      (d := 4) (s := 20) (by omega) (by omega)
      (Sum.inr dGe4FirstAdjacentPair4)
      dGe4TaggedDistribution_firstAdjacent_nondegenerate_4_20
  have hpart := card_badTagged_add_card_good 4 20
  rw [Fintype.card_prod, Fintype.card_bool, card_dGe4AnchorShape] at hbad
  rw [card_DGe4TaggedIndex] at hpart
  norm_num at hbad hpart ⊢
  omega

/-- Deleting the (at most one) exceptional scale for each endpoint/shape tag
leaves at least the advertised good tagged bank. -/
theorem dGe4TaggedGoodLowerBound_le_card_good
    {d s : Nat} (hd : 4 ≤ d) (hrange : DGe4AllPairsParameterRange d s) :
    dGe4TaggedGoodLowerBound d s ≤ Fintype.card (DGe4GoodTaggedIndex d s) := by
  classical
  have hs : 5 ≤ s := five_le_of_DGe4AllPairsParameterRange hrange
  have hbad : Fintype.card (DGe4BadTaggedIndex d s) ≤
      Fintype.card (Bool × DGe4AnchorShape d) :=
    Fintype.card_le_of_injective _ (badTagged_forget_injective hd (by omega))
  have hcomp0 := Fintype.card_subtype_compl (fun t : DGe4TaggedIndex d s =>
    DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t))
  have hbadcard : Fintype.card (DGe4BadTaggedIndex d s) =
      @Fintype.card {t : DGe4TaggedIndex d s //
        ¬ DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t)}
        (Subtype.fintype _) := Fintype.card_congr (Equiv.refl _)
  have hgoodcard : Fintype.card (DGe4GoodTaggedIndex d s) =
      @Fintype.card {t : DGe4TaggedIndex d s //
        DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t)}
        (Subtype.fintype _) := Fintype.card_congr (Equiv.refl _)
  have hcomp : Fintype.card (DGe4BadTaggedIndex d s) =
      Fintype.card (DGe4TaggedIndex d s) -
        Fintype.card (DGe4GoodTaggedIndex d s) := by
    calc
      Fintype.card (DGe4BadTaggedIndex d s) =
          @Fintype.card {t : DGe4TaggedIndex d s //
            ¬ DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t)}
            (Subtype.fintype _) := hbadcard
      _ = Fintype.card (DGe4TaggedIndex d s) -
          @Fintype.card {t : DGe4TaggedIndex d s //
            DGe4RankMomentNondegenerate d s (dGe4TaggedDistribution d s t)}
            (Subtype.fintype _) := hcomp0
      _ = Fintype.card (DGe4TaggedIndex d s) -
          Fintype.card (DGe4GoodTaggedIndex d s) := by rw [hgoodcard]
  have hgoodle : Fintype.card (DGe4GoodTaggedIndex d s) ≤
      Fintype.card (DGe4TaggedIndex d s) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hpart : Fintype.card (DGe4BadTaggedIndex d s) +
      Fintype.card (DGe4GoodTaggedIndex d s) =
      Fintype.card (DGe4TaggedIndex d s) := by
    omega
  have hlraw : dGe4TaggedGoodLowerBound d s +
      Fintype.card (Bool × DGe4AnchorShape d) ≤
      Fintype.card (DGe4TaggedIndex d s) := by
    rw [card_DGe4TaggedIndex, Fintype.card_prod, Fintype.card_bool,
      card_dGe4AnchorShape]
    have hsstep : s - 2 + 1 = s - 1 := by omega
    have hqstep : (s - 1) / 2 - 1 + 1 = (s - 1) / 2 := by omega
    unfold dGe4TaggedGoodLowerBound
    calc
      2 * ((d - 1) * (s - 2) +
          (d - 1).choose 2 * ((s - 1) / 2 - 1)) +
          2 * (d - 1 + (d - 1).choose 2) =
        2 * ((d - 1) * (s - 2 + 1) +
          (d - 1).choose 2 * ((s - 1) / 2 - 1 + 1)) := by ring
      _ = 2 * ((d - 1) * (s - 1) +
          (d - 1).choose 2 * ((s - 1) / 2)) := by rw [hsstep, hqstep]
      _ ≤ _ := le_rfl
  have hlbad : dGe4TaggedGoodLowerBound d s +
      Fintype.card (DGe4BadTaggedIndex d s) ≤
      Fintype.card (DGe4TaggedIndex d s) :=
    (Nat.add_le_add_left hbad _).trans hlraw
  omega

/-- In the structural range, the actual good tagged bank strictly exceeds the
honest greedy channel budget. -/
theorem two_mul_d_mul_s_sub_three_lt_card_DGe4GoodTaggedIndex
    {d s : Nat} (hd : 4 ≤ d) (hrange : DGe4AllPairsParameterRange d s) :
    2 * d * s - 3 < Fintype.card (DGe4GoodTaggedIndex d s) := by
  by_cases hhole : d = 4 ∧ s = 20
  · exact two_mul_d_mul_s_sub_three_lt_card_DGe4GoodTaggedIndex_of_hole hhole
  · exact (two_mul_d_mul_s_sub_three_lt_dGe4TaggedGoodLowerBound hrange hhole).trans_le
      (dGe4TaggedGoodLowerBound_le_card_good hd hrange)

private theorem final_sum_ite_val_eq {d r : Nat} (hr : r < d + 1)
    (f : Fin (d + 1) → Nat) :
    (∑ k : Fin (d + 1), if k.1 = r then f k else 0) = f ⟨r, hr⟩ := by
  classical
  let a : Fin (d + 1) := ⟨r, hr⟩
  have hsum := Finset.sum_eq_single_of_mem (s := Finset.univ)
    (f := fun k => if k.1 = r then f k else 0) a (by simp)
    (fun k _ hne => by
      by_cases hk : k.1 = r
      · exact (hne (Fin.ext hk)).elim
      · simp [hk])
  simpa [a] using hsum

private theorem final_endpointSingle_point_decomposition
    {d s b p : Nat} {side : Bool} (hp0 : 0 < p) (hpd : p < d)
    (k : Fin (d + 1)) :
    dGe4EndpointSingleDistribution d s b p side k =
      (if k.1 = (if side then d else 0) then s - b else 0) +
      (if k.1 = p then b else 0) := by
  cases side <;> simp only [dGe4EndpointSingleDistribution, Bool.false_eq_true,
    Bool.true_eq_false, false_and, true_and, ↓reduceIte] <;>
    split_ifs <;> simp_all <;> omega

private theorem final_endpointPair_point_decomposition
    {d s b p q : Nat} {side : Bool}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d) (hqd : q < d) (hpq : p ≠ q)
    (k : Fin (d + 1)) :
    dGe4EndpointPairDistribution d s b p q side k =
      (if k.1 = (if side then d else 0) then s - 2*b else 0) +
      (if k.1 = p then b else 0) + (if k.1 = q then b else 0) := by
  cases side <;> simp only [dGe4EndpointPairDistribution, Bool.false_eq_true,
    Bool.true_eq_false, false_and, true_and, ↓reduceIte]
  · split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega

private theorem sum_dGe4EndpointSingleDistribution
    {d s b p : Nat} (hp0 : 0 < p) (hpd : p < d) (hb : b ≤ s) (side : Bool) :
    ∑ k, dGe4EndpointSingleDistribution d s b p side k = s := by
  classical
  simp_rw [final_endpointSingle_point_decomposition hp0 hpd,
    Finset.sum_add_distrib]
  rw [final_sum_ite_val_eq (show (if side then d else 0) < d + 1 by
      split <;> omega), final_sum_ite_val_eq (by omega : p < d + 1)]
  omega

private theorem sum_dGe4EndpointPairDistribution
    {d s b p q : Nat} (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d)
    (hqd : q < d) (hpq : p ≠ q) (h2b : 2 * b ≤ s) (side : Bool) :
    ∑ k, dGe4EndpointPairDistribution d s b p q side k = s := by
  classical
  simp_rw [final_endpointPair_point_decomposition hp0 hq0 hpd hqd hpq,
    Finset.sum_add_distrib]
  rw [final_sum_ite_val_eq (show (if side then d else 0) < d + 1 by
      split <;> omega), final_sum_ite_val_eq (by omega : p < d + 1),
    final_sum_ite_val_eq (by omega : q < d + 1)]
  omega

/-- Every tagged distribution has exactly the advertised total block count. -/
theorem sum_dGe4TaggedDistribution
    {d s : Nat} (hd : 4 ≤ d) (hs : 2 ≤ s) (t : DGe4TaggedIndex d s) :
    ∑ r, dGe4TaggedDistribution d s t r = s := by
  rcases t with ⟨side, shape, b⟩
  rcases shape with r | P
  · rw [show dGe4TaggedDistribution d s ⟨side, ⟨Sum.inl r, b⟩⟩ =
        dGe4EndpointSingleDistribution d s (b.1 + 1) (r.1 + 1) side by
      exact dGe4TaggedDistribution_single_eq_endpointSingle side r b]
    have hb : b.1 < s - 1 := by
      simpa [dGe4AnchorScaleCount] using b.isLt
    apply sum_dGe4EndpointSingleDistribution <;> omega
  · rcases Finset.card_eq_two.mp P.2 with ⟨p, q, hpq, hP⟩
    have hPeq : P = ⟨{p,q}, by simp [hpq]⟩ := Subtype.ext hP
    subst P
    rw [show dGe4TaggedDistribution d s
          ⟨side, ⟨Sum.inr ⟨{p,q}, by simp [hpq]⟩, b⟩⟩ =
        dGe4EndpointPairDistribution d s (b.1 + 1) (p.1 + 1) (q.1 + 1) side by
      exact dGe4TaggedDistribution_pair_eq_endpointPair side p q hpq b]
    have hb : b.1 < (s - 1) / 2 := by
      simpa [dGe4AnchorScaleCount] using b.isLt
    apply sum_dGe4EndpointPairDistribution <;> try omega

private theorem dGe4TaggedDistribution_le
    {d s : Nat} (hd : 4 ≤ d) (hs : 2 ≤ s) (t : DGe4TaggedIndex d s)
    (r : Fin (d + 1)) : dGe4TaggedDistribution d s t r ≤ s := by
  calc
    dGe4TaggedDistribution d s t r ≤ ∑ k, dGe4TaggedDistribution d s t k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    _ = s := sum_dGe4TaggedDistribution hd hs t

/-- Turn a tagged arithmetic distribution into the bounded index of its actual
full-rank profile. -/
noncomputable def dGe4GoodTaggedProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : 4 ≤ d) (hs : 2 ≤ blockCount G himp)
    (t : DGe4GoodTaggedIndex d (blockCount G himp)) : DGe4ProfileIndex G himp d :=
  fun r => ⟨dGe4TaggedDistribution d (blockCount G himp) t.1 r,
    Nat.lt_succ_iff.mpr (dGe4TaggedDistribution_le hd hs t.1 r)⟩

@[simp] theorem dGe4ProfileIndexValues_goodTaggedProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : 4 ≤ d) (hs : 2 ≤ blockCount G himp)
    (t : DGe4GoodTaggedIndex d (blockCount G himp)) :
    dGe4ProfileIndexValues G himp d (dGe4GoodTaggedProfileIndex G himp hd hs t) =
      dGe4TaggedDistribution d (blockCount G himp) t.1 := rfl

/-- Distinct good tags give distinct actual bounded profile indices. -/
theorem dGe4GoodTaggedProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : 4 ≤ d) (hs : 2 ≤ blockCount G himp) :
    Function.Injective (dGe4GoodTaggedProfileIndex G himp hd hs) := by
  intro u v h
  apply Subtype.ext
  apply dGe4TaggedDistribution_injective hd hs
  funext r
  exact congrArg Fin.val (congrFun h r)

noncomputable def dGe4StateOfDistribution
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (m : Fin (d + 1) → Nat) (hm : ∑ r, m r = blockCount G himp) :
    DGe4RankDistributionState G himp d m := by
  classical
  let A := Σ r : Fin (d + 1), Fin (m r)
  have hcardA : Fintype.card A = blockCount G himp := by
    simp [A, Fintype.card_sigma, hm]
  have hcardB : Fintype.card (MinimalBlockIndex G himp) = blockCount G himp := rfl
  let e : MinimalBlockIndex G himp ≃ A :=
    Fintype.equivOfCardEq (hcardB.trans hcardA.symm)
  let rank : MinimalBlockIndex G himp → Fin (d + 1) := fun C => (e C).1
  have hrank : ∀ r, (Finset.univ.filter fun C => rank C = r).card = m r := by
    intro r
    let er : {C : MinimalBlockIndex G himp //
        C ∈ Finset.univ.filter fun C => rank C = r} ≃ Fin (m r) :=
      { toFun := fun C =>
          Fin.cast (congrArg m (Finset.mem_filter.mp C.2).2) (e C.1).2
        invFun := fun j => ⟨e.symm ⟨r, j⟩, by simp [rank]⟩
        left_inv := by
          rintro ⟨C, hC⟩
          apply Subtype.ext
          apply e.injective
          rw [e.apply_symm_apply]
          have hCrank := (Finset.mem_filter.mp hC).2
          dsimp [rank] at hCrank
          cases hCrank
          rfl
        right_inv := by
          intro j
          apply Fin.ext
          have he := e.apply_symm_apply ⟨r, j⟩
          exact congrArg (fun z : A => z.2.1) he }
    rw [← Fintype.card_coe, Fintype.card_congr er, Fintype.card_fin]
  let assignment : DGe4RankAssignment G himp d m := ⟨rank, hrank⟩
  let endpoints : MinimalBlockIndex G himp → Finset (Fin d) := fun C =>
    let emb : {j // j ∈ Finset.range (assignment.1 C).1} ↪ Fin d :=
      ⟨fun j => ⟨j.1, by
          have hj : j.1 < (assignment.1 C).1 := Finset.mem_range.mp j.2
          exact lt_of_lt_of_le hj (Nat.le_of_lt_succ (assignment.1 C).isLt)⟩,
        fun u v huv => Subtype.ext (congrArg Fin.val huv)⟩
    (Finset.range (assignment.1 C).1).attach.map emb
  refine
    { rank := assignment.1
      rank_fiber_card := assignment.2
      endpoints := endpoints
      endpoints_card := ?_ }
  intro C
  simp [endpoints, Finset.card_range]

/-- Every good tagged arithmetic distribution is realized by an actual state. -/
noncomputable def dGe4GoodTagged_state
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs : 2 ≤ blockCount G himp)
    (t : DGe4GoodTaggedIndex d (blockCount G himp)) :
    DGe4RankDistributionState G himp d
      (dGe4TaggedDistribution d (blockCount G himp) t.1) :=
  dGe4StateOfDistribution G himp hd _ (sum_dGe4TaggedDistribution hd4 hs t.1)

/-- The actual profile attached to every good tag is inhabited. -/
theorem indexedDGe4Profile_goodTagged_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs : 2 ≤ blockCount G himp)
    (t : DGe4GoodTaggedIndex d (blockCount G himp)) :
    (indexedDGe4Profile G himp d
      (dGe4GoodTaggedProfileIndex G himp hd4 hs t)).Nonempty := by
  let q := dGe4GoodTagged_state G himp hd hd4 hs t
  exact ⟨decodeDGe4RankDistribution G himp hd q,
    decodeDGe4RankDistribution_mem G himp hd q⟩

/-- Every row of a good tagged actual profile takes both Boolean values. -/
theorem indexedDGe4Profile_goodTagged_nonconstant
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs : 2 ≤ blockCount G himp)
    (t : DGe4GoodTaggedIndex d (blockCount G himp)) (x : BoolSeq n)
    (hx : x ∈ indexedDGe4Profile G himp d
      (dGe4GoodTaggedProfileIndex G himp hd4 hs t)) :
    (∃ i, x i = false) ∧ ∃ j, x j = true := by
  classical
  rcases t with ⟨⟨side, shape, b⟩, ht⟩
  have hsupp : (dGe4ShapeSupport shape).Nonempty := by
    rcases shape with r | P
    · simp [dGe4ShapeSupport]
    · apply Finset.card_pos.mp
      simpa [dGe4ShapeSupport, P.2]
  obtain ⟨r, hr⟩ := hsupp
  let k : Fin (d + 1) := ⟨r.1 + 1, by have := r.isLt; omega⟩
  have hkd : k.1 ≠ d := by dsimp [k]; have := r.isLt; omega
  have hk0 : k.1 ≠ 0 := by dsimp [k]; omega
  have hk : 0 < dGe4TaggedDistribution d (blockCount G himp)
      ⟨side, shape, b⟩ k := by
    rw [dGe4TaggedDistribution]
    simp only [hk0, hkd, and_false, ↓reduceIte]
    rw [dGe4TaggedInteriorMultiplicity, if_pos]
    · simp [dGe4TaggedScale]
    · exact ⟨r, hr, rfl⟩
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = k.1).card := by rw [hx k]; exact hk
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard = d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j ∈ C.1, x j = true := by
    by_contra h
    push_neg at h
    have hz : onesInBlock x C.1 = 0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    dsimp [k] at hCrank
    omega
  have hzero : ∃ i ∈ C.1, x i = false := by
    by_contra h
    push_neg at h
    have hall : ∀ i ∈ C.1, x i = true := by
      intro i hi
      cases hxi : x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1 = d := by
      unfold onesInBlock
      rw [show {i | i ∈ C.1 ∧ x i = true} = C.1 by
        ext i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi, hall i hi⟩]
      exact hCd
    dsimp [k] at hCrank
    omega
  exact ⟨⟨hzero.choose, hzero.choose_spec.2⟩,
    hone.choose, hone.choose_spec.2⟩

/-- Every row in a good tagged actual profile is moved by a nonidentity element
of the transitive group. -/
theorem indexedDGe4Profile_goodTagged_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs : 2 ≤ blockCount G himp)
    (t : DGe4GoodTaggedIndex d (blockCount G himp)) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4GoodTaggedProfileIndex G himp hd4 hs t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := indexedDGe4Profile_goodTagged_nonconstant
    G himp hd hd4 hs t x hx
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x hx0 hx1

/-- Moment recognition puts the actual profile stabilizer inside `W`. -/
theorem indexedDGe4Profile_goodTagged_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs : 2 ≤ blockCount G himp)
    (t : DGe4GoodTaggedIndex d (blockCount G himp)) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4GoodTaggedProfileIndex G himp hd4 hs t)) ≤
      blockSystemStabilizer G himp := by
  change relationStabilizer (DGe4RankDistributionProfile G himp d
    (dGe4TaggedDistribution d (blockCount G himp) t.1)) ≤ _
  exact relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd hd4 _ (dGe4GoodTagged_state G himp hd hd4 hs t) t.2

/-- Any greedy family within budget omits an actual good tagged profile. -/
theorem exists_goodTaggedProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : 4 ≤ d) (hrange : DGe4AllPairsParameterRange d (blockCount G himp))
    (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card ≤ 2 * d * blockCount G himp - 3) :
    ∃ t : DGe4GoodTaggedIndex d (blockCount G himp),
      dGe4GoodTaggedProfileIndex G himp hd4
        (by have hs := five_le_of_DGe4AllPairsParameterRange hrange; omega) t ∉ S := by
  classical
  have hs : 2 ≤ blockCount G himp := by
    have := five_le_of_DGe4AllPairsParameterRange hrange
    omega
  by_contra h
  push_neg at h
  let f : DGe4GoodTaggedIndex d (blockCount G himp) → S := fun t =>
    ⟨dGe4GoodTaggedProfileIndex G himp hd4 hs t, h t⟩
  have hle' : Fintype.card (DGe4GoodTaggedIndex d (blockCount G himp)) ≤
      Fintype.card S :=
    Fintype.card_le_of_injective f (fun u v huv =>
      dGe4GoodTaggedProfileIndex_injective G himp hd4 hs
        (congrArg Subtype.val huv))
  have hle : Fintype.card (DGe4GoodTaggedIndex d (blockCount G himp)) ≤ S.card := by
    simpa only [Fintype.card_coe] using hle'
  exact (Nat.not_lt_of_ge (hle.trans hS))
    (two_mul_d_mul_s_sub_three_lt_card_DGe4GoodTaggedIndex hd4 hrange)

/-- Greedy channel selection together with an omitted, inhabited, moving,
moment-recognizable actual full-rank profile. -/
theorem exists_selected_dGe4Channels_and_omitted_goodTagged_profile
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hrange : DGe4AllPairsParameterRange d (blockCount G himp))
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card ≤ 2 * d * blockCount G himp - 3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base u)) → τ ∈ G) ∧
      ∃ t : DGe4GoodTaggedIndex d (blockCount G himp),
        dGe4GoodTaggedProfileIndex G himp hd4
          (by have hs := five_le_of_DGe4AllPairsParameterRange hrange; omega) t ∉ S ∧
        (indexedDGe4Profile G himp d
          (dGe4GoodTaggedProfileIndex G himp hd4
            (by have hs := five_le_of_DGe4AllPairsParameterRange hrange; omega) t)).Nonempty ∧
        (∀ x ∈ indexedDGe4Profile G himp d
          (dGe4GoodTaggedProfileIndex G himp hd4
            (by have hs := five_le_of_DGe4AllPairsParameterRange hrange; omega) t),
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedDGe4Profile G himp d
          (dGe4GoodTaggedProfileIndex G himp hd4
            (by have hs := five_le_of_DGe4AllPairsParameterRange hrange; omega) t)) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S, hS, hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd hd4 base hexact
  have hs : 5 ≤ blockCount G himp := five_le_of_DGe4AllPairsParameterRange hrange
  obtain ⟨t, htS⟩ := exists_goodTaggedProfileIndex_not_mem G himp hd4 hrange S hS
  exact ⟨S, hS, hrecover, t, htS,
    indexedDGe4Profile_goodTagged_nonempty G himp hd hd4 (by omega) t,
    indexedDGe4Profile_goodTagged_every_row_moved G himp hd hd4 (by omega) t,
    indexedDGe4Profile_goodTagged_stabilizer_le G himp hd hd4 (by omega) t⟩

/-- Explicit exact-FPF-base assembly in the actual all-pairs structural range. -/
theorem imprimitive_dGe4_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hrange : DGe4AllPairsParameterRange d (blockCount G himp))
    (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσG
    exact (show σ ∈ Sym base by simpa [hexact] using hσG)
  obtain ⟨S, _hScard, hrecover, t, htS, htNonempty, htMoved, htStab⟩ :=
    exists_selected_dGe4Channels_and_omitted_goodTagged_profile
      HB G himp hd hd4 hrange base hexact
  have hs : 5 ≤ blockCount G himp := five_le_of_DGe4AllPairsParameterRange hrange
  let u := dGe4GoodTaggedProfileIndex G himp hd4 (by omega) t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hqG : IsGMap G q := dGe4ProfileIdentityInsertion_isGMap G himp base hbase u
  have hfix (x : BoolSeq n) : q x = x ↔ x ∈ indexedDGe4Profile G himp d u :=
    dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf u x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply htS
      simpa [u, heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  exact (IdentityInsertionNoNoCert.mk q (indexedDGe4Profile G himp d u)
    hSym hfix htNonempty htMoved).compile

/-- Representable wrapper, using the closed Q2 dichotomy only to obtain either
the exact FPF base consumed above or an already finished no-no witness. -/
theorem imprimitive_dGe4_noNo_of_allPairsParameterRange_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hrange : DGe4AllPairsParameterRange d (blockCount G himp))
    (_hne : G ≠ ⊥) (hrep : Representable G) :
    NoNoRepresentable G := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G := G) hrep with hFPF | hNoNo
  · obtain ⟨base, hexact, hfpf⟩ := hFPF
    exact imprimitive_dGe4_noNo_of_exact_fpf_base
      HB G himp hd hd4 hrange base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive

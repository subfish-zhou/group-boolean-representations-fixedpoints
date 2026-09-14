import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.PartialBlockRelationFPF
import PermGroupBoolean.Q2fpf.NormalOvergroupMarkerDescent

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

private def targetCount (b : Bool) (m : ℕ) : ℕ :=
  cond b m 1

private def BlockwiseConstant
    (r : Setoid (Fin n)) (A : BoolSeq n) : Prop :=
  ∀ i j : Fin n, r.r i j → A i = A j

private def oneHotProfileFamily
    (r : Setoid (Fin n)) (m : ℕ) (A : BoolSeq n) : Set (BoolSeq n) :=
  {x | ∀ i : Fin n, blockProfile r x i = targetCount (A i) m}

private theorem exists_true_of_ne_zero
    {A : BoolSeq n} (hA0 : A ≠ BoolSeq.zero) :
    ∃ i : Fin n, A i = true := by
  classical
  by_contra hNo
  apply hA0
  funext i
  cases hAi : A i <;> simp [BoolSeq.zero]
  exact False.elim (hNo ⟨i, hAi⟩)

private theorem exists_false_of_ne_one
    {A : BoolSeq n} (hA1 : A ≠ BoolSeq.one) :
    ∃ i : Fin n, A i = false := by
  classical
  by_contra hNo
  apply hA1
  funext i
  cases hAi : A i <;> simp [BoolSeq.one]
  exact False.elim (hNo ⟨i, hAi⟩)

private theorem blockwiseConstant_of_not_genuinePartial
    {r : Setoid (Fin n)} {A : BoolSeq n}
    (hNot : ¬ GenuinePartialBlockPattern r A) :
    BlockwiseConstant r A := by
  intro i j hij
  cases hAi : A i <;> cases hAj : A j <;> simp
  · exact False.elim (hNot ⟨j, i, r.symm hij, hAj, hAi⟩)
  · exact False.elim (hNot ⟨i, j, hij, hAi, hAj⟩)

private theorem genuinePartialBlockPattern_complement
    {r : Setoid (Fin n)} {A : BoolSeq n}
    (hA : GenuinePartialBlockPattern r A) :
    GenuinePartialBlockPattern r A.complement := by
  rcases hA with ⟨i, j, hij, hi, hj⟩
  refine ⟨j, i, r.symm hij, ?_, ?_⟩
  · simp [BoolSeq.complement, hj]
  · simp [BoolSeq.complement, hi]

private theorem markerPointStabilizer_complement_eq
    (A : BoolSeq n) :
    markerPointStabilizer A.complement = markerPointStabilizer A := by
  ext σ
  rw [mem_markerPointStabilizer, mem_markerPointStabilizer]
  constructor <;> intro hσ
  · have hσ' := congrArg BoolSeq.complement hσ
    simpa [complement_rightAct] using hσ'
  · have hσ' := congrArg BoolSeq.complement hσ
    simpa [complement_rightAct] using hσ'

private theorem markerPointStabilizer_zero_eq_top :
    markerPointStabilizer (BoolSeq.zero : BoolSeq n) = ⊤ := by
  ext σ
  rw [mem_markerPointStabilizer]
  simp

private theorem markerPointStabilizer_one_eq_top :
    markerPointStabilizer (BoolSeq.one : BoolSeq n) = ⊤ := by
  ext σ
  rw [mem_markerPointStabilizer]
  simp

private theorem relationStabilizer_empty_eq_top :
    relationStabilizer (∅ : Set (BoolSeq n)) = ⊤ := by
  ext σ
  simp [relationStabilizer]

private theorem targetCount_eq_targetCount
    {m : ℕ} (hmTwo : 2 ≤ m) {a b : Bool}
    (h : targetCount a m = targetCount b m) :
    a = b := by
  cases a <;> cases b <;> simp [targetCount] at h ⊢
  all_goals omega

private noncomputable def blockRepresentative
    (r : Setoid (Fin n)) (i : Fin n) : Fin n :=
  by
    classical
    exact (blockFinset r i).min' ⟨i, (mem_blockFinset r i i).2 (r.refl i)⟩

private theorem blockRepresentative_mem
    (r : Setoid (Fin n)) (i : Fin n) :
    r.r i (blockRepresentative r i) := by
  classical
  exact (mem_blockFinset r i (blockRepresentative r i)).1
    (by
      show blockRepresentative r i ∈ blockFinset r i
      exact Finset.min'_mem (blockFinset r i) _)

private theorem blockRepresentative_eq_of_rel
    {r : Setoid (Fin n)} {i j : Fin n}
    (hij : r.r i j) :
    blockRepresentative r i = blockRepresentative r j := by
  have hEq : blockFinset r i = blockFinset r j := by
    ext k
    constructor
    · intro hk
      have hik : r.r i k := (mem_blockFinset r i k).1 hk
      exact (mem_blockFinset r j k).2 (r.trans (r.symm hij) hik)
    · intro hk
      have hjk : r.r j k := (mem_blockFinset r j k).1 hk
      exact (mem_blockFinset r i k).2 (r.trans hij hjk)
  simp [blockRepresentative, hEq]

private noncomputable def blockwiseProfileWitness
    (r : Setoid (Fin n)) (A : BoolSeq n) : BoolSeq n :=
  fun i =>
    match A i with
    | true => true
    | false => decide (i = blockRepresentative r i)

private theorem blockProfile_blockwiseProfileWitness_of_true
    {r : Setoid (Fin n)} {A : BoolSeq n} {m : ℕ}
    (hConst : BlockwiseConstant r A)
    (hUniform : UniformBlockSize r m)
    {i : Fin n} (hAi : A i = true) :
    blockProfile r (blockwiseProfileWitness r A) i = m := by
  classical
  unfold blockProfile blockTrueCount
  have hEq :
      (blockFinset r i).filter
          (fun j => blockwiseProfileWitness r A j = true) =
        blockFinset r i := by
    ext j
    constructor
    · intro hj
      exact (Finset.mem_filter.mp hj).1
    · intro hj
      refine Finset.mem_filter.mpr ⟨hj, ?_⟩
      have hij : r.r i j := (mem_blockFinset r i j).1 hj
      have hAj : A j = true := by simpa [hAi] using hConst i j hij
      simp [blockwiseProfileWitness, hAj]
  simpa [blockClassCard, hEq] using hUniform i

private theorem blockProfile_blockwiseProfileWitness_of_false
    {r : Setoid (Fin n)} {A : BoolSeq n}
    (hConst : BlockwiseConstant r A)
    {i : Fin n} (hAi : A i = false) :
    blockProfile r (blockwiseProfileWitness r A) i = 1 := by
  classical
  unfold blockProfile blockTrueCount
  let rep := blockRepresentative r i
  have hRepRel : r.r i rep := blockRepresentative_mem r i
  have hARep : A rep = false := by
    simpa [hAi] using hConst i rep hRepRel
  have hRepEq : blockRepresentative r rep = rep := by
    simpa [rep] using (blockRepresentative_eq_of_rel (r := r) hRepRel).symm
  have hRepMem :
      rep ∈
        (blockFinset r i).filter
          (fun j => blockwiseProfileWitness r A j = true) := by
    refine Finset.mem_filter.mpr ?_
    refine ⟨(mem_blockFinset r i rep).2 hRepRel, ?_⟩
    simp [blockwiseProfileWitness, hARep, hRepEq, rep]
  have hEq :
      (blockFinset r i).filter
          (fun j => blockwiseProfileWitness r A j = true) =
        {rep} := by
    ext j
    constructor
    · intro hj
      have hij : r.r i j := (Finset.mem_filter.mp hj).1 |> (mem_blockFinset r i j).1
      have hAj : A j = false := by simpa [hAi] using hConst i j hij
      have hjTrue : blockwiseProfileWitness r A j = true :=
        (Finset.mem_filter.mp hj).2
      have hjRepLocal : j = blockRepresentative r j := by
        simpa [blockwiseProfileWitness, hAj] using hjTrue
      have hjRep : blockRepresentative r j = rep := by
        simpa [rep] using (blockRepresentative_eq_of_rel (r := r) hij).symm
      simp [rep, hjRepLocal.trans hjRep]
    · intro hj
      have hj' : j = rep := by simpa using hj
      simpa [hj'] using hRepMem
  simp [hEq]

private theorem blockwiseProfileWitness_mem_oneHotProfileFamily
    {r : Setoid (Fin n)} {A : BoolSeq n} {m : ℕ}
    (hConst : BlockwiseConstant r A)
    (hUniform : UniformBlockSize r m) :
    blockwiseProfileWitness r A ∈ oneHotProfileFamily r m A := by
  intro i
  cases hAi : A i
  · simpa [oneHotProfileFamily, targetCount, hAi] using
      blockProfile_blockwiseProfileWitness_of_false
        (r := r) (A := A) hConst hAi
  · simpa [oneHotProfileFamily, targetCount, hAi] using
      blockProfile_blockwiseProfileWitness_of_true
        (r := r) (A := A) (m := m) hConst hUniform hAi

private theorem blockProfile_singletonHeader_of_rel
    (r : Setoid (Fin n)) {i j : Fin n} (hij : r.r i j) :
    blockProfile r (singletonHeader j) i = 1 := by
  classical
  unfold blockProfile blockTrueCount
  have hEq :
      (blockFinset r i).filter (fun k => singletonHeader j k = true) = {j} := by
    ext k
    constructor
    · intro hk
      have hkTrue : singletonHeader j k = true := (Finset.mem_filter.mp hk).2
      have hkj : k = j := by
        simpa [singletonHeader] using hkTrue
      simp [hkj]
    · intro hk
      have hkj : k = j := by simpa using hk
      subst k
      refine Finset.mem_filter.mpr ?_
      simp [singletonHeader, hij]
  rw [hEq]
  simp

private theorem blockProfile_singletonHeader_of_not_rel
    (r : Setoid (Fin n)) {i j : Fin n} (hij : ¬ r.r i j) :
    blockProfile r (singletonHeader j) i = 0 := by
  classical
  unfold blockProfile blockTrueCount
  have hEq :
      (blockFinset r i).filter (fun k => singletonHeader j k = true) = ∅ := by
    ext k
    constructor
    · intro hk
      have hkBlock : r.r i k := (mem_blockFinset r i k).1 ((Finset.mem_filter.mp hk).1)
      have hkTrue : singletonHeader j k = true := (Finset.mem_filter.mp hk).2
      have hkj : k = j := by
        simpa [singletonHeader] using hkTrue
      exact False.elim (hij (hkj ▸ hkBlock))
    · intro hk
      simp at hk
  rw [hEq]
  simp

private theorem exists_outside_block
    {r : Setoid (Fin n)} (hTwoBlocks : ∃ i j : Fin n, ¬ r.r i j)
    (i : Fin n) :
    ∃ j : Fin n, ¬ r.r i j := by
  by_contra hNo
  have hAll : ∀ j : Fin n, r.r i j := by
    intro j
    by_contra hij
    exact hNo ⟨j, hij⟩
  rcases hTwoBlocks with ⟨a, b, hab⟩
  exact hab (r.trans (r.symm (hAll a)) (hAll b))

private theorem exists_distinct_in_block_of_uniform_two
    {r : Setoid (Fin n)} {m : ℕ}
    (hUniform : UniformBlockSize r m)
    (hmTwo : 2 ≤ m)
    (i : Fin n) :
    ∃ j : Fin n, r.r i j ∧ j ≠ i := by
  by_contra hNo
  have hOnly : ∀ j : Fin n, r.r i j → j = i := by
    intro j hij
    by_cases hji : j = i
    · exact hji
    · exact False.elim (hNo ⟨j, hij, hji⟩)
  have hEq : blockFinset r i = {i} := by
    ext j
    constructor
    · intro hj
      have hij : r.r i j := (mem_blockFinset r i j).1 hj
      simp [hOnly j hij]
    · intro hj
      have hji : j = i := by simpa using hj
      simpa [hji] using (mem_blockFinset r i i).2 (r.refl i)
  have hCard : blockClassCard r i = 1 := by
    simp [blockClassCard, hEq]
  have hCardUniform : blockClassCard r i = m := hUniform i
  omega

private theorem complement_singletonHeader_ne_singletonHeader
    {r : Setoid (Fin n)} {m : ℕ}
    (hUniform : UniformBlockSize r m)
    (hmTwo : 2 ≤ m)
    (hTwoBlocks : ∃ i j : Fin n, ¬ r.r i j)
    (i j : Fin n) :
    (singletonHeader i).complement ≠ singletonHeader j := by
  intro hEq
  rcases exists_distinct_in_block_of_uniform_two
      (r := r) (m := m) hUniform hmTwo i with ⟨k, hik, hki⟩
  rcases exists_outside_block (r := r) hTwoBlocks i with ⟨b, hib⟩
  have hkb : k ≠ b := by
    intro hkb
    exact hib (hkb ▸ hik)
  have hkTrue : (singletonHeader i).complement k = true := by
    simp [BoolSeq.complement, singletonHeader, hki]
  have hbTrue : (singletonHeader i).complement b = true := by
    have hbi : b ≠ i := by
      intro hbi
      exact hib (hbi ▸ r.refl i)
    simp [BoolSeq.complement, singletonHeader, hbi]
  have hkTrue' : singletonHeader j k = true := by simpa [hEq] using hkTrue
  have hbTrue' : singletonHeader j b = true := by simpa [hEq] using hbTrue
  have hkj : k = j := by simpa [singletonHeader] using hkTrue'
  have hbj : b = j := by simpa [singletonHeader] using hbTrue'
  exact hkb (hkj.trans hbj.symm)

/-- The relation family used to partialize a singleton marker relative to an
imprimitive block relation.

* endpoints `0` and `1` use the empty family;
* genuinely partial non-header markers use the singleton family;
* a singleton header uses the singleton family of its complement;
* blockwise-constant non-endpoints use the equal-profile family whose `0`-blocks
  carry exactly one `true` and whose `1`-blocks stay full. -/
noncomputable def singletonMarkerPartialFamily
    (r : Setoid (Fin n)) (m : ℕ) (A : BoolSeq n) : Set (BoolSeq n) := by
  classical
  by_cases hA0 : A = BoolSeq.zero
  · exact ∅
  by_cases hA1 : A = BoolSeq.one
  · exact ∅
  by_cases hPart : GenuinePartialBlockPattern r A
  · by_cases hHeader : ∃ i : Fin n, A = singletonHeader i
    · exact ({A.complement} : Set (BoolSeq n))
    · exact ({A} : Set (BoolSeq n))
  · exact oneHotProfileFamily r m A

theorem singletonMarkerPartialFamily_headerAvoiding
    {r : Setoid (Fin n)} {m : ℕ} {A : BoolSeq n}
    (hUniform : UniformBlockSize r m)
    (hmTwo : 2 ≤ m)
    (hTwoBlocks : ∃ i j : Fin n, ¬ r.r i j) :
    HeaderAvoiding (singletonMarkerPartialFamily r m A) := by
  classical
  by_cases hA0 : A = BoolSeq.zero
  · intro i hi
    simp [singletonMarkerPartialFamily, hA0] at hi
  by_cases hA1 : A = BoolSeq.one
  · intro i hi
    simp [singletonMarkerPartialFamily, hA1] at hi
  by_cases hPart : GenuinePartialBlockPattern r A
  · by_cases hHeader : ∃ k : Fin n, A = singletonHeader k
    · rcases hHeader with ⟨k, rfl⟩
      have hk0 : singletonHeader k ≠ BoolSeq.zero := hA0
      have hk1 : singletonHeader k ≠ BoolSeq.one := hA1
      have hHeader' : ∃ i : Fin n, singletonHeader k = singletonHeader i := ⟨k, rfl⟩
      intro i hi
      have : singletonHeader i = (singletonHeader k).complement := by
        simpa [singletonMarkerPartialFamily, hk0, hk1, hPart, hHeader'] using hi
      exact complement_singletonHeader_ne_singletonHeader
        (r := r) (m := m) hUniform hmTwo hTwoBlocks k i this.symm
    · intro i hi
      have : singletonHeader i = A := by
        simpa [singletonMarkerPartialFamily, hA0, hA1, hPart, hHeader] using hi
      exact hHeader ⟨i, this.symm⟩
  · intro i hi
    rcases exists_true_of_ne_zero (A := A) hA0 with ⟨t, ht⟩
    have hProfile :
        blockProfile r (singletonHeader i) t = targetCount (A t) m := by
      have hi' :
          singletonHeader i ∈ oneHotProfileFamily r m A := by
        simpa [singletonMarkerPartialFamily, hA0, hA1, hPart] using hi
      exact hi' t
    rw [ht, targetCount] at hProfile
    by_cases hij : r.r t i
    · rw [blockProfile_singletonHeader_of_rel r hij] at hProfile
      have hmNeOne : m ≠ 1 := by omega
      exact hmNeOne hProfile.symm
    · rw [blockProfile_singletonHeader_of_not_rel r hij] at hProfile
      have hmNeZero : m ≠ 0 := by omega
      exact hmNeZero hProfile.symm

theorem singletonMarkerPartialFamily_genuinePartial
    {r : Setoid (Fin n)} {m : ℕ} {A : BoolSeq n}
    (hUniform : UniformBlockSize r m)
    (hmTwo : 2 ≤ m) :
    GenuinePartialBlockFamily r (singletonMarkerPartialFamily r m A) := by
  classical
  by_cases hA0 : A = BoolSeq.zero
  · intro x hx
    simp [singletonMarkerPartialFamily, hA0] at hx
  by_cases hA1 : A = BoolSeq.one
  · intro x hx
    simp [singletonMarkerPartialFamily, hA1] at hx
  by_cases hPart : GenuinePartialBlockPattern r A
  · by_cases hHeader : ∃ k : Fin n, A = singletonHeader k
    · intro x hx
      have hx' : x = A.complement := by
        simpa [singletonMarkerPartialFamily, hA0, hA1, hPart, hHeader] using hx
      subst x
      exact genuinePartialBlockPattern_complement hPart
    · intro x hx
      have hx' : x = A := by
        simpa [singletonMarkerPartialFamily, hA0, hA1, hPart, hHeader] using hx
      subst x
      exact hPart
  · have hConst : BlockwiseConstant r A :=
      blockwiseConstant_of_not_genuinePartial (r := r) hPart
    rcases exists_false_of_ne_one (A := A) hA1 with ⟨i0, hi0⟩
    intro x hx
    have hx' : x ∈ oneHotProfileFamily r m A := by
      simpa [singletonMarkerPartialFamily, hA0, hA1, hPart] using hx
    have hCountTrue : blockTrueCount r x i0 = 1 := by
      simpa [blockProfile, targetCount, hi0] using hx' i0
    have hCountFalse :
        blockTrueCount r x.complement i0 = m - 1 := by
      rw [blockTrueCount_complement_eq_blockClassCard_sub r x i0, hUniform i0, hCountTrue]
    have hPosFalse : 0 < blockTrueCount r x.complement i0 := by
      omega
    have hPosTrue :
        0 < ((blockFinset r i0).filter (fun j => x j = true)).card := by
      have hCountTrue' :
          ((blockFinset r i0).filter (fun j => x j = true)).card = 1 := by
        simpa [blockTrueCount] using hCountTrue
      omega
    have hPosComp :
        0 < ((blockFinset r i0).filter (fun j => x.complement j = true)).card := by
      simpa [blockTrueCount] using hPosFalse
    rcases Finset.card_pos.mp hPosTrue with ⟨j, hj⟩
    rcases Finset.card_pos.mp hPosComp with ⟨k, hk⟩
    refine ⟨j, k, ?_, (Finset.mem_filter.mp hj).2, ?_⟩
    · have hij : r.r i0 j := (mem_blockFinset r i0 j).1 ((Finset.mem_filter.mp hj).1)
      have hik : r.r i0 k := (mem_blockFinset r i0 k).1 ((Finset.mem_filter.mp hk).1)
      exact r.trans (r.symm hij) hik
    · have hkTrue : x.complement k = true := (Finset.mem_filter.mp hk).2
      simpa [BoolSeq.complement] using hkTrue

private theorem oneHotProfileFamily_exact
    {r : Setoid (Fin n)} {m : ℕ} {A : BoolSeq n}
    (hUniform : UniformBlockSize r m)
    (hmTwo : 2 ≤ m)
    (hNotPartial : ¬ GenuinePartialBlockPattern r A) :
    blockStabilizer r ⊓ relationStabilizer (oneHotProfileFamily r m A) =
      blockStabilizer r ⊓ markerPointStabilizer A := by
  classical
  let w := blockwiseProfileWitness r A
  have hConst : BlockwiseConstant r A :=
    blockwiseConstant_of_not_genuinePartial (r := r) hNotPartial
  have hw : w ∈ oneHotProfileFamily r m A :=
    blockwiseProfileWitness_mem_oneHotProfileFamily
      (r := r) (A := A) (m := m) hConst hUniform
  apply le_antisymm
  · intro σ hσ
    refine ⟨hσ.1, ?_⟩
    change σ ∈ markerPointStabilizer A
    rw [mem_markerPointStabilizer]
    have hwσ : w.rightAct σ ∈ oneHotProfileFamily r m A := (hσ.2 w).1 hw
    funext i
    have hEqCounts :
        targetCount (A i) m = targetCount (A (σ i)) m := by
      calc
        targetCount (A i) m
            = blockProfile r (w.rightAct σ) i := by simpa using (hwσ i).symm
        _ = blockProfile r w (σ i) := blockProfile_transport r hσ.1 w i
        _ = targetCount (A (σ i)) m := hw (σ i)
    exact (targetCount_eq_targetCount hmTwo hEqCounts).symm
  · intro σ hσ
    refine ⟨hσ.1, ?_⟩
    intro x
    constructor
    · intro hx i
      have hFix := congrFun ((mem_markerPointStabilizer).1 hσ.2) i
      calc
        blockProfile r (x.rightAct σ) i
            = blockProfile r x (σ i) := blockProfile_transport r hσ.1 x i
        _ = targetCount (A (σ i)) m := hx (σ i)
        _ = targetCount (A i) m := by
              simpa [BoolSeq.rightAct] using congrArg (fun b => targetCount b m) hFix
    · intro hxσ
      have hσinv : σ⁻¹ ∈ blockStabilizer r ⊓ markerPointStabilizer A :=
        (blockStabilizer r ⊓ markerPointStabilizer A).inv_mem hσ
      have hBack :
          (x.rightAct σ).rightAct σ⁻¹ ∈ oneHotProfileFamily r m A := by
        intro i
        have hFix := congrFun ((mem_markerPointStabilizer).1 hσinv.2) i
        calc
          blockProfile r ((x.rightAct σ).rightAct σ⁻¹) i
              = blockProfile r (x.rightAct σ) (σ⁻¹ i) := by
                  exact blockProfile_transport r hσinv.1 (x.rightAct σ) i
          _ = targetCount (A (σ⁻¹ i)) m := hxσ (σ⁻¹ i)
          _ = targetCount (A i) m := by
                simpa [BoolSeq.rightAct] using congrArg (fun b => targetCount b m) hFix
      simpa [← BoolSeq.rightAct_mul] using hBack

theorem blockStabilizer_inf_relationStabilizer_singletonMarkerPartialFamily_eq
    {r : Setoid (Fin n)} {m : ℕ} {A : BoolSeq n}
    (hUniform : UniformBlockSize r m)
    (hmTwo : 2 ≤ m) :
    blockStabilizer r ⊓ relationStabilizer (singletonMarkerPartialFamily r m A) =
      blockStabilizer r ⊓ markerPointStabilizer A := by
  classical
  by_cases hA0 : A = BoolSeq.zero
  · subst A
    rw [singletonMarkerPartialFamily, dif_pos rfl,
      relationStabilizer_empty_eq_top, markerPointStabilizer_zero_eq_top, inf_top_eq]
  by_cases hA1 : A = BoolSeq.one
  · subst A
    rw [singletonMarkerPartialFamily, dif_neg hA0, dif_pos rfl,
      relationStabilizer_empty_eq_top, markerPointStabilizer_one_eq_top, inf_top_eq]
  by_cases hPart : GenuinePartialBlockPattern r A
  · by_cases hHeader : ∃ i : Fin n, A = singletonHeader i
    · rw [singletonMarkerPartialFamily, dif_neg hA0, dif_neg hA1, dif_pos hPart, dif_pos hHeader,
        relationStabilizer_singleton_eq_markerPointStabilizer,
        markerPointStabilizer_complement_eq]
    · rw [singletonMarkerPartialFamily, dif_neg hA0, dif_neg hA1, dif_pos hPart, dif_neg hHeader,
        relationStabilizer_singleton_eq_markerPointStabilizer]
  · rw [singletonMarkerPartialFamily, dif_neg hA0, dif_neg hA1, dif_neg hPart]
    exact oneHotProfileFamily_exact (r := r) (m := m) (A := A) hUniform hmTwo hPart

theorem fpfRepresentable_blockStabilizer_inf_markerPointStabilizer_of_uniformBlockSize
    [NeZero n]
    {r : Setoid (Fin n)} {m : ℕ} (A : BoolSeq n)
    (hUniform : UniformBlockSize r m)
    (hmTwo : 2 ≤ m)
    (hTwoBlocks : ∃ i j : Fin n, ¬ r.r i j) :
    FPFRepresentable (blockStabilizer r ⊓ markerPointStabilizer A) := by
  exact
    FPFRepresentable_of_blockStabilizer_inf_relationStabilizer_eq
      (r := r)
      (M := singletonMarkerPartialFamily r m A)
      (G := blockStabilizer r ⊓ markerPointStabilizer A)
      (singletonMarkerPartialFamily_headerAvoiding
        (r := r) (m := m) (A := A) hUniform hmTwo hTwoBlocks)
      (singletonMarkerPartialFamily_genuinePartial
        (r := r) (m := m) (A := A) hUniform hmTwo)
      (blockStabilizer_inf_relationStabilizer_singletonMarkerPartialFamily_eq
        (r := r) (m := m) (A := A) hUniform hmTwo)

private theorem blockSize_pos_of_uniformBlockSize
    [NeZero n] {r : Setoid (Fin n)} {m : ℕ}
    (hUniform : UniformBlockSize r m) :
    0 < m := by
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hiPos : 0 < blockClassCard r i := by
    unfold blockClassCard
    exact Finset.card_pos.mpr ⟨i, (mem_blockFinset r i i).2 (r.refl i)⟩
  simpa [hUniform i] using hiPos

theorem rel_iff_eq_of_uniformBlockSize_one
    {r : Setoid (Fin n)}
    (hUniform : UniformBlockSize r 1) (i j : Fin n) :
    r.r i j ↔ i = j := by
  constructor
  · intro hij
    have hCard : blockClassCard r i = 1 := hUniform i
    rcases Finset.card_eq_one.mp (by simpa [blockClassCard] using hCard) with ⟨a, ha⟩
    have hiMem : i ∈ blockFinset r i := (mem_blockFinset r i i).2 (r.refl i)
    have hjMem : j ∈ blockFinset r i := (mem_blockFinset r i j).2 hij
    have hiEq : i = a := by simpa [ha] using hiMem
    have hjEq : j = a := by simpa [ha] using hjMem
    exact hiEq.trans hjEq.symm
  · intro hij
    subst j
    exact r.refl i

theorem blockStabilizer_eq_top_of_uniformBlockSize_one
    {r : Setoid (Fin n)}
    (hUniform : UniformBlockSize r 1) :
    blockStabilizer r = ⊤ := by
  ext σ
  constructor
  · intro _
    simp
  · intro _ i j
    rw [rel_iff_eq_of_uniformBlockSize_one hUniform i j,
      rel_iff_eq_of_uniformBlockSize_one hUniform (σ i) (σ j)]
    exact ⟨fun hij => by simp [hij], fun hij => σ.injective hij⟩

theorem fpfRepresentable_blockStabilizer_inf_markerPointStabilizer_of_uniformBlockSize_total
    [NeZero n]
    {r : Setoid (Fin n)} {m : ℕ} (A : BoolSeq n)
    (hUniform : UniformBlockSize r m)
    (hTwoBlocks : ∃ i j : Fin n, ¬ r.r i j) :
    FPFRepresentable (blockStabilizer r ⊓ markerPointStabilizer A) := by
  by_cases hmOne : m = 1
  · have hTop : blockStabilizer r = ⊤ := by
      exact blockStabilizer_eq_top_of_uniformBlockSize_one (r := r) (hmOne ▸ hUniform)
    simpa [hTop, top_inf_eq] using
      (FPFRepresentable_of_relationStabilizer_eq
        (G := markerPointStabilizer A)
        (R := ({A} : Set (BoolSeq n)))
        (relationStabilizer_singleton_eq_markerPointStabilizer A))
  · have hmPos : 0 < m := blockSize_pos_of_uniformBlockSize (n := n) hUniform
    have hmTwo : 2 ≤ m := by omega
    exact
      fpfRepresentable_blockStabilizer_inf_markerPointStabilizer_of_uniformBlockSize
        (r := r) (m := m) A hUniform hmTwo hTwoBlocks

end PermGroupBoolean.Q2fpf

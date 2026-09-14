import PermGroupBoolean.Next.FreshCardinality
import PermGroupBoolean.Q2fpf.CommonPunctureTransform
import PermGroupBoolean.Q2fpf.PartialBlockRelationFPF

open PermGroupBoolean
open PermGroupBoolean.Q2fpf

namespace SingletonRepair

variable {n : ℕ}

def SingletonSource (A : BoolSeq n) : Prop :=
  ∃ i : Fin n, A = singletonHeader i

def CoSingletonSource (A : BoolSeq n) : Prop :=
  ∃ i : Fin n, A = (singletonHeader i).complement

@[simp] theorem singletonHeader_lambda (i : Fin n) :
    (singletonHeader i).lambda = {i} := by
  ext j
  simp [BoolSeq.lambda, singletonHeader]

theorem singletonSource_iff_card (A : BoolSeq n) :
    SingletonSource A ↔ A.lambda.card = 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    simp
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    exact ⟨i, BoolSeq.ext_lambda (hi.trans (singletonHeader_lambda i).symm)⟩

@[simp] theorem singletonSource_rightAct_iff
    (A : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    SingletonSource (A.rightAct σ) ↔ SingletonSource A := by
  simp [singletonSource_iff_card, BoolSeq.lambda_rightAct]

@[simp] theorem singletonSource_complement_iff (A : BoolSeq n) :
    SingletonSource A.complement ↔ CoSingletonSource A := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by simpa using congrArg BoolSeq.complement hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp⟩

def singletonOutputCard (t : BoolSeq n → BoolSeq n) (i : Fin n) : ℕ :=
  (t (singletonHeader i)).lambda.card

def thresholdMarker (t : BoolSeq n → BoolSeq n) (d : ℕ) : BoolSeq n :=
  fun i => decide (singletonOutputCard t i < d)

@[simp] theorem thresholdMarker_lambda (t : BoolSeq n → BoolSeq n) (d : ℕ) :
    (thresholdMarker t d).lambda =
      Finset.univ.filter (fun i => singletonOutputCard t i < d) := by
  ext i
  simp [BoolSeq.lambda, thresholdMarker]

theorem singletonOutputCard_perm (t : BoolSeq n → BoolSeq n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym t) (i : Fin n) :
    singletonOutputCard t (σ i) = singletonOutputCard t i := by
  have h := congrArg (fun A : BoolSeq n => A.lambda.card)
    (hσ (singletonHeader (σ i)))
  simpa [singletonOutputCard, BoolSeq.lambda_rightAct] using h.symm

theorem thresholdMarker_rightAct (t : BoolSeq n → BoolSeq n) (d : ℕ)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym t) :
    (thresholdMarker t d).rightAct σ = thresholdMarker t d := by
  funext i
  simp only [BoolSeq.rightAct_apply, thresholdMarker,
    singletonOutputCard_perm t hσ i]

theorem exists_thresholdMarker (t : BoolSeq n → BoolSeq n)
    (hz : ∃ i : Fin n, t (singletonHeader i) = BoolSeq.zero) :
    ∃ d : ℕ, 0 < d ∧ (thresholdMarker t d).lambda.card = d ∧
      (∀ i, singletonOutputCard t i ≠ d) ∧
      ∀ σ ∈ Sym t, (thresholdMarker t d).rightAct σ = thresholdMarker t d := by
  have hc : ∃ i, singletonOutputCard t i = 0 := by
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, by simp [singletonOutputCard, hi]⟩
  obtain ⟨d, hd, hcard, hfresh⟩ :=
    FreshCardinality.exists_fresh_threshold (singletonOutputCard t) hc
  exact ⟨d, hd, by simpa using hcard, hfresh,
    fun _ hσ => thresholdMarker_rightAct t d hσ⟩

noncomputable def fillSingletonZeros (t : BoolSeq n → BoolSeq n)
    (S : BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  exact fun A => if SingletonSource A ∧ t A = BoolSeq.zero then S else t A

theorem fillSingletonZeros_of_outside (t : BoolSeq n → BoolSeq n)
    (S A : BoolSeq n) (hA : ¬ SingletonSource A) :
    fillSingletonZeros t S A = t A := by
  simp [fillSingletonZeros, hA]

theorem fillSingletonZeros_of_nonzero (t : BoolSeq n → BoolSeq n)
    (S A : BoolSeq n) (hA : t A ≠ BoolSeq.zero) :
    fillSingletonZeros t S A = t A := by
  simp [fillSingletonZeros, hA]

theorem fillSingletonZeros_singleton_ne_zero (t : BoolSeq n → BoolSeq n)
    (S : BoolSeq n) (hS : S ≠ BoolSeq.zero) (i : Fin n) :
    fillSingletonZeros t S (singletonHeader i) ≠ BoolSeq.zero := by
  have hi : SingletonSource (singletonHeader i) := ⟨i, rfl⟩
  by_cases hz : t (singletonHeader i) = BoolSeq.zero
  · simpa [fillSingletonZeros, hi, hz] using hS
  · simp [fillSingletonZeros, hz]

theorem sym_le_fillSingletonZeros (t : BoolSeq n → BoolSeq n)
    (S : BoolSeq n) (hS : ∀ σ ∈ Sym t, S.rightAct σ = S) :
    Sym t ≤ Sym (fillSingletonZeros t S) := by
  intro σ hσ A
  have hz : t (A.rightAct σ) = BoolSeq.zero ↔ t A = BoolSeq.zero := by
    rw [hσ A]
    exact rightAct_eq_zero_iff (t A) σ
  have htag : (SingletonSource (A.rightAct σ) ∧ t (A.rightAct σ) = BoolSeq.zero) ↔
      (SingletonSource A ∧ t A = BoolSeq.zero) :=
    and_congr (singletonSource_rightAct_iff A σ) hz
  change fillSingletonZeros t S (A.rightAct σ) = (fillSingletonZeros t S A).rightAct σ
  by_cases hA : SingletonSource A ∧ t A = BoolSeq.zero
  · have hAσ := htag.mpr hA
    simp only [fillSingletonZeros, if_pos hAσ, if_pos hA]
    exact (hS σ hσ).symm
  · have hAσ := (not_congr htag).mpr hA
    simp only [fillSingletonZeros, if_neg hAσ, if_neg hA]
    exact hσ A

/-- The source-layer condition is essential: other ranks may use weight `d`. -/
theorem fillSingletonZeros_tag_iff (t : BoolSeq n → BoolSeq n)
    (S : BoolSeq n) (d : ℕ) (hcard : S.lambda.card = d)
    (hfresh : ∀ i, singletonOutputCard t i ≠ d) (A : BoolSeq n) :
    (SingletonSource A ∧ (fillSingletonZeros t S A).lambda.card = d) ↔
      (SingletonSource A ∧ t A = BoolSeq.zero) := by
  classical
  by_cases hA : SingletonSource A
  · by_cases hz : t A = BoolSeq.zero
    · simp [fillSingletonZeros, hA, hz, hcard]
    · obtain ⟨i, rfl⟩ := hA
      have hf := hfresh i
      simp only [singletonOutputCard] at hf
      simp [fillSingletonZeros, hz, hf]
  · simp [hA]

noncomputable def singletonDecoder (d : ℕ) (v : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun A => if SingletonSource A ∧ (v A).lambda.card = d
    then BoolSeq.zero else v A

theorem singletonDecoder_rightAct (d : ℕ) (v : BoolSeq n → BoolSeq n)
    (A : BoolSeq n) (σ : Equiv.Perm (Fin n))
    (hv : v (A.rightAct σ) = (v A).rightAct σ) :
    singletonDecoder d v (A.rightAct σ) =
      (singletonDecoder d v A).rightAct σ := by
  classical
  have hcard : (v (A.rightAct σ)).lambda.card = (v A).lambda.card := by
    rw [hv, BoolSeq.lambda_rightAct, Finset.card_map]
  by_cases hA : SingletonSource A ∧ (v A).lambda.card = d
  · simp only [singletonDecoder, singletonSource_rightAct_iff, hcard, if_pos hA]
    exact (zero_rightAct σ).symm
  · simp only [singletonDecoder, singletonSource_rightAct_iff, hcard, if_neg hA]
    exact hv

theorem sym_le_singletonDecoder (d : ℕ) (v : BoolSeq n → BoolSeq n) :
    Sym v ≤ Sym (singletonDecoder d v) := by
  intro σ hσ A
  exact singletonDecoder_rightAct d v A σ (hσ A)

theorem singletonDecoder_fillSingletonZeros (t : BoolSeq n → BoolSeq n)
    (S : BoolSeq n) (d : ℕ) (hcard : S.lambda.card = d)
    (hfresh : ∀ i, singletonOutputCard t i ≠ d) :
    singletonDecoder d (fillSingletonZeros t S) = t := by
  classical
  funext A
  have htag := fillSingletonZeros_tag_iff t S d hcard hfresh A
  change (if SingletonSource A ∧ (fillSingletonZeros t S A).lambda.card = d
    then BoolSeq.zero else fillSingletonZeros t S A) = t A
  by_cases hA : SingletonSource A ∧ t A = BoolSeq.zero
  · rw [if_pos (htag.mpr hA)]
    exact hA.2.symm
  · rw [if_neg ((not_congr htag).mpr hA)]
    exact if_neg hA

theorem sym_fillSingletonZeros (t : BoolSeq n → BoolSeq n)
    (S : BoolSeq n) (d : ℕ) (hcard : S.lambda.card = d)
    (hfresh : ∀ i, singletonOutputCard t i ≠ d)
    (hS : ∀ σ ∈ Sym t, S.rightAct σ = S) :
    Sym (fillSingletonZeros t S) = Sym t := by
  apply le_antisymm
  · have h := sym_le_singletonDecoder d (fillSingletonZeros t S)
    rwa [singletonDecoder_fillSingletonZeros t S d hcard hfresh] at h
  · exact sym_le_fillSingletonZeros t S hS

theorem exists_singleton_cleanup (t : BoolSeq n → BoolSeq n) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧
      (∀ i : Fin n, u (singletonHeader i) ≠ BoolSeq.zero) ∧
      (∀ A, ¬ SingletonSource A → u A = t A) ∧
      (∀ A, t A ≠ BoolSeq.zero → u A = t A) := by
  classical
  by_cases hz : ∃ i : Fin n, t (singletonHeader i) = BoolSeq.zero
  · obtain ⟨d, hd, hcard, hfresh, hfixed⟩ := exists_thresholdMarker t hz
    have hnonzero : thresholdMarker t d ≠ BoolSeq.zero := by
      intro h
      rw [h, BoolSeq.lambda_zero, Finset.card_empty] at hcard
      omega
    exact ⟨fillSingletonZeros t (thresholdMarker t d),
      sym_fillSingletonZeros t _ d hcard hfresh hfixed,
      fillSingletonZeros_singleton_ne_zero t _ hnonzero,
      fillSingletonZeros_of_outside t _,
      fillSingletonZeros_of_nonzero t _⟩
  · exact ⟨t, rfl, fun i hi => hz ⟨i, hi⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable def singletonCleanup (t : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  Classical.choose (exists_singleton_cleanup t)

theorem singletonCleanup_spec (t : BoolSeq n → BoolSeq n) :
    Sym (singletonCleanup t) = Sym t ∧
      (∀ i : Fin n, singletonCleanup t (singletonHeader i) ≠ BoolSeq.zero) ∧
      (∀ A, ¬ SingletonSource A → singletonCleanup t A = t A) ∧
      (∀ A, t A ≠ BoolSeq.zero → singletonCleanup t A = t A) :=
  Classical.choose_spec (exists_singleton_cleanup t)

theorem singletonCleanup_eq_self (t : BoolSeq n → BoolSeq n)
    (hz : ∀ i : Fin n, t (singletonHeader i) ≠ BoolSeq.zero) :
    singletonCleanup t = t := by
  funext A
  by_cases hA : SingletonSource A
  · obtain ⟨i, rfl⟩ := hA
    exact (singletonCleanup_spec t).2.2.2 _ (hz i)
  · exact (singletonCleanup_spec t).2.2.1 A hA

def sourceComplement (t : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun A => t A.complement

@[simp] theorem sourceComplement_involutive (t : BoolSeq n → BoolSeq n) :
    sourceComplement (sourceComplement t) = t := by
  funext A
  simp [sourceComplement]

theorem sym_le_sourceComplement (t : BoolSeq n → BoolSeq n) :
    Sym t ≤ Sym (sourceComplement t) := by
  intro σ hσ A
  simpa only [sourceComplement, complement_rightAct] using hσ A.complement

theorem sym_sourceComplement (t : BoolSeq n → BoolSeq n) :
    Sym (sourceComplement t) = Sym t := by
  apply le_antisymm
  · simpa only [sourceComplement_involutive] using
      sym_le_sourceComplement (sourceComplement t)
  · exact sym_le_sourceComplement t

noncomputable def coSingletonCleanup (t : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  sourceComplement (singletonCleanup (sourceComplement t))

theorem coSingletonCleanup_spec (t : BoolSeq n → BoolSeq n) :
    Sym (coSingletonCleanup t) = Sym t ∧
      (∀ i : Fin n, coSingletonCleanup t (singletonHeader i).complement ≠
        BoolSeq.zero) ∧
      (∀ A, ¬ CoSingletonSource A → coSingletonCleanup t A = t A) ∧
      (∀ A, t A ≠ BoolSeq.zero → coSingletonCleanup t A = t A) := by
  obtain ⟨hsym, hsingle, hout, hkeep⟩ := singletonCleanup_spec (sourceComplement t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coSingletonCleanup, sym_sourceComplement, hsym, sym_sourceComplement]
  · intro i
    simpa [coSingletonCleanup, sourceComplement] using hsingle i
  · intro A hA
    have hAc : ¬ SingletonSource A.complement := by
      simpa using hA
    simpa [coSingletonCleanup, sourceComplement] using hout A.complement hAc
  · intro A hA
    have ht : sourceComplement t A.complement ≠ BoolSeq.zero := by
      simpa [sourceComplement] using hA
    simpa [coSingletonCleanup, sourceComplement] using hkeep A.complement ht

theorem exists_coSingleton_cleanup (t : BoolSeq n → BoolSeq n) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧
      (∀ i : Fin n, u (singletonHeader i).complement ≠ BoolSeq.zero) ∧
      (∀ A, ¬ CoSingletonSource A → u A = t A) ∧
      (∀ A, t A ≠ BoolSeq.zero → u A = t A) :=
  ⟨coSingletonCleanup t, coSingletonCleanup_spec t⟩

theorem coSingletonCleanup_eq_self (t : BoolSeq n → BoolSeq n)
    (hz : ∀ i : Fin n, t (singletonHeader i).complement ≠ BoolSeq.zero) :
    coSingletonCleanup t = t := by
  have hs : ∀ i : Fin n, sourceComplement t (singletonHeader i) ≠ BoolSeq.zero := hz
  rw [coSingletonCleanup, singletonCleanup_eq_self _ hs, sourceComplement_involutive]

noncomputable def twoLayerCleanup (t : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  coSingletonCleanup (singletonCleanup t)

theorem twoLayerCleanup_spec (t : BoolSeq n → BoolSeq n) :
    Sym (twoLayerCleanup t) = Sym t ∧
      (∀ A, SingletonSource A ∨ CoSingletonSource A →
        twoLayerCleanup t A ≠ BoolSeq.zero) ∧
      (∀ A, ¬ (SingletonSource A ∨ CoSingletonSource A) →
        twoLayerCleanup t A = t A) ∧
      (∀ A, t A ≠ BoolSeq.zero → twoLayerCleanup t A = t A) := by
  obtain ⟨hs, hn, hout, hkeep⟩ := singletonCleanup_spec t
  obtain ⟨hcs, hcn, hcout, hckeep⟩ := coSingletonCleanup_spec (singletonCleanup t)
  refine ⟨hcs.trans hs, ?_, ?_, ?_⟩
  · intro A hA
    rcases hA with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change coSingletonCleanup (singletonCleanup t) (singletonHeader i) ≠ BoolSeq.zero
      rw [hckeep _ (hn i)]
      exact hn i
    · exact hcn i
  · intro A hA
    have hsA : ¬ SingletonSource A := fun h => hA (Or.inl h)
    have hcA : ¬ CoSingletonSource A := fun h => hA (Or.inr h)
    exact (hcout A hcA).trans (hout A hsA)
  · intro A hA
    have hval := hkeep A hA
    have hnA : singletonCleanup t A ≠ BoolSeq.zero := by rwa [hval]
    exact (hckeep A hnA).trans hval

theorem twoLayerCleanup_nowhereZero (t : BoolSeq n → BoolSeq n)
    (hz : ∀ A, t A = BoolSeq.zero → SingletonSource A ∨ CoSingletonSource A) :
    ∀ A, twoLayerCleanup t A ≠ BoolSeq.zero := by
  intro A
  by_cases hA : t A = BoolSeq.zero
  · exact (twoLayerCleanup_spec t).2.1 A (hz A hA)
  · rw [(twoLayerCleanup_spec t).2.2.2 A hA]
    exact hA

theorem exists_nowhereZero_cleanup (t : BoolSeq n → BoolSeq n)
    (hz : ∀ A, t A = BoolSeq.zero → SingletonSource A ∨ CoSingletonSource A) :
    ∃ u : BoolSeq n → BoolSeq n,
      Sym u = Sym t ∧ (∀ A, u A ≠ BoolSeq.zero) ∧
      (∀ A, t A ≠ BoolSeq.zero → u A = t A) ∧
      (∀ A, ¬ (SingletonSource A ∨ CoSingletonSource A) → u A = t A) :=
  ⟨twoLayerCleanup t, (twoLayerCleanup_spec t).1,
    twoLayerCleanup_nowhereZero t hz,
    (twoLayerCleanup_spec t).2.2.2, (twoLayerCleanup_spec t).2.2.1⟩

noncomputable def singletonCoSingletonFPF (t : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  commonPunctureTransform (twoLayerCleanup t)

theorem singletonCoSingletonFPF_spec (t : BoolSeq n → BoolSeq n)
    (hz : ∀ A, t A = BoolSeq.zero → SingletonSource A ∨ CoSingletonSource A) :
    Sym (singletonCoSingletonFPF t) = Sym t ∧
      BooleanQ2.FixedPointFree (singletonCoSingletonFPF t) := by
  constructor
  · exact (Sym_commonPunctureTransform (twoLayerCleanup t)).trans
      (twoLayerCleanup_spec t).1
  · exact (fixedPointFree_commonPunctureTransform_iff (twoLayerCleanup t)).2
      (twoLayerCleanup_nowhereZero t hz)

theorem exists_exact_fixedPointFree (t : BoolSeq n → BoolSeq n)
    (hz : ∀ A, t A = BoolSeq.zero → SingletonSource A ∨ CoSingletonSource A) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym t ∧ BooleanQ2.FixedPointFree h :=
  ⟨singletonCoSingletonFPF t, singletonCoSingletonFPF_spec t hz⟩

#print axioms exists_thresholdMarker
#print axioms thresholdMarker_rightAct
#print axioms fillSingletonZeros_tag_iff
#print axioms singletonDecoder_rightAct
#print axioms singletonDecoder_fillSingletonZeros
#print axioms sym_fillSingletonZeros
#print axioms exists_singleton_cleanup
#print axioms singletonCleanup_eq_self
#print axioms sym_sourceComplement
#print axioms exists_coSingleton_cleanup
#print axioms coSingletonCleanup_eq_self
#print axioms twoLayerCleanup_spec
#print axioms exists_nowhereZero_cleanup
#print axioms singletonCoSingletonFPF
#print axioms singletonCoSingletonFPF_spec
#print axioms exists_exact_fixedPointFree

#check @exists_singleton_cleanup
#check @exists_coSingleton_cleanup
#check @twoLayerCleanup_spec
#check @exists_nowhereZero_cleanup
#check @singletonCoSingletonFPF_spec
#check @exists_exact_fixedPointFree

end SingletonRepair

import PermGroupBoolean.Next.RefinedLocalSkeleton

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open CoabelianFPF (Perm LocalAt localAt_act_iff act_injective act_eq_zero_iff
  arrowStabilizer)

namespace RefinedCoabelianFPF

variable {n : ℕ}

noncomputable def binaryWrite (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) (A : BoolSeq n) : BoolSeq n := by
  classical
  exact if A ∈ writable g then if A ∈ U then BoolSeq.zero else BoolSeq.one else g A

theorem binaryWrite_outside (g : BoolSeq n → BoolSeq n) (U : Set (BoolSeq n))
    {A : BoolSeq n} (hA : A ∉ writable g) : binaryWrite g U A = g A := by
  simp only [binaryWrite, if_neg hA]

theorem binaryWrite_outside_saturated (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) {A : BoolSeq n} (hA : A ∉ saturatedSources g) :
    binaryWrite g U A = g A :=
  binaryWrite_outside g U (fun h => hA h.1)

theorem binaryWrite_zero (g : BoolSeq n → BoolSeq n) (U : Set (BoolSeq n))
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) :
    binaryWrite g U BoolSeq.zero = g BoolSeq.zero :=
  binaryWrite_outside_saturated g U (zero_not_mem_saturatedSources g h0)

theorem binaryWrite_one (g : BoolSeq n → BoolSeq n) (U : Set (BoolSeq n))
    (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    binaryWrite g U BoolSeq.one = g BoolSeq.one :=
  binaryWrite_outside_saturated g U (one_not_mem_saturatedSources g h1)

theorem endpointEnvelope_binaryWrite (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n))
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    endpointEnvelope (binaryWrite g U) = endpointEnvelope g := by
  simp only [endpointEnvelope, binaryWrite_zero g U h0, binaryWrite_one g U h1]

theorem binaryWrite_sym_le_endpointEnvelope (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n))
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (binaryWrite g U) ≤ endpointEnvelope g := by
  rw [← endpointEnvelope_binaryWrite g U h0 h1]
  exact sym_le_endpointEnvelope _

/-- E preserves D, so the unchanged rows outside D recover membership in B. -/
theorem binaryWrite_sym_le_frozenGroup (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n))
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (binaryWrite g U) ≤ frozenGroup g := by
  intro σ hσ
  have hE := binaryWrite_sym_le_endpointEnvelope g U h0 h1 hσ
  refine ⟨hE, ?_⟩
  intro A hA
  have hAσ := mt (saturatedSources_invariant hE A).mp hA
  rw [← binaryWrite_outside_saturated g U hAσ, hσ A,
    binaryWrite_outside_saturated g U hA]

theorem binaryWrite_local_iff (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) (A : BoolSeq n) :
    LocalAt (frozenGroup g) A (binaryWrite g U A) ↔ Local g A := by
  classical
  by_cases hA : A ∈ writable g
  · have hl : LocalAt (frozenGroup g) A (binaryWrite g U A) := by
      intro σ _ _
      by_cases hU : A ∈ U <;> simp [binaryWrite, hA, hU]
    exact iff_of_true hl hA.2
  · rw [binaryWrite_outside g U hA]
    rfl

/-- Decode with the new output and the original, already recovered B and D. -/
def decodedSkeleton (g h : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∈ saturatedSources g ∧
    ¬ LocalAt (frozenGroup g) p.1 (h p.1) ∧ p.2 = h p.1}

theorem binaryWrite_nonlocal_graph (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) (A b : BoolSeq n) :
    (A, b) ∈ skeleton g ↔
      A ∈ saturatedSources g ∧
        ¬ LocalAt (frozenGroup g) A (binaryWrite g U A) ∧
        b = binaryWrite g U A := by
  rw [binaryWrite_local_iff]
  change (_ ∈ saturatedSources g ∧ ¬ Local g A ∧ b = g A) ↔ _
  by_cases hA : Local g A
  · simp only [hA, not_true_eq_false, false_and, and_false]
  · rw [binaryWrite_outside g U (fun h => hA h.2)]

theorem decodedSkeleton_binaryWrite (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) :
    decodedSkeleton g (binaryWrite g U) = skeleton g := by
  ext p
  rcases p with ⟨A, b⟩
  exact (binaryWrite_nonlocal_graph g U A b).symm

theorem decodedSkeleton_invariant {g h : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hB : σ ∈ frozenGroup g) (hσ : σ ∈ Sym h) (A b : BoolSeq n) :
    (A.rightAct σ, b.rightAct σ) ∈ decodedSkeleton g h ↔
      (A, b) ∈ decodedSkeleton g h := by
  change (_ ∈ saturatedSources g ∧ ¬ LocalAt (frozenGroup g) _ _ ∧ _ = _) ↔
    (_ ∈ saturatedSources g ∧ ¬ LocalAt (frozenGroup g) _ _ ∧ _ = _)
  rw [saturatedSources_invariant hB.1, hσ A, localAt_act_iff hB,
    (act_injective σ).eq_iff]

theorem binaryWrite_sym_le_envelope (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n))
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (binaryWrite g U) ≤ envelope g := by
  intro σ hσ
  have hB := binaryWrite_sym_le_frozenGroup g U h0 h1 hσ
  refine ⟨hB, ?_⟩
  intro A b
  rw [← decodedSkeleton_binaryWrite g U]
  exact decodedSkeleton_invariant hB hσ A b

theorem binaryWrite_fpf (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (U : Set (BoolSeq n)) : FixedPointFree (binaryWrite g U) := by
  classical
  intro A hfix
  by_cases hA : A ∈ writable g
  · have hp := writable_proper g h0 h1 hA
    by_cases hU : A ∈ U
    · exact hp.1 (by simpa [binaryWrite, hA, hU] using hfix.symm)
    · exact hp.2 (by simpa [binaryWrite, hA, hU] using hfix.symm)
  · rw [binaryWrite_outside g U hA] at hfix
    exact hA (loops_writable hfix)

theorem sym_le_binaryWrite (g : BoolSeq n → BoolSeq n) (U : Set (BoolSeq n))
    (hU : ∀ σ ∈ Sym g, ∀ A, A.rightAct σ ∈ U ↔ A ∈ U) :
    Sym g ≤ Sym (binaryWrite g U) := by
  classical
  intro σ hσ A
  have hP := writable_invariant (sym_le_envelope g hσ) A
  by_cases hA : A ∈ writable g
  · by_cases hAU : A ∈ U
    · simp [binaryWrite, hA, hP.mpr hA, hAU, (hU σ hσ A).mpr hAU]
    · simp [binaryWrite, hA, hP.mpr hA, hAU, mt (hU σ hσ A).mp hAU]
  · simpa only [binaryWrite, if_neg hA, if_neg (mt hP.mp hA)] using hσ A

theorem binaryWrite_zero_iff [NeZero n] (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) {A : BoolSeq n} (hA : A ∈ writable g) :
    binaryWrite g U A = BoolSeq.zero ↔ A ∈ U := by
  classical
  by_cases hU : A ∈ U
  · simp [binaryWrite, hA, hU]
  · simp [binaryWrite, hA, hU, boolSeq_zero_ne_one.symm]

theorem binaryWrite_zero_fibre [NeZero n] (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) (hUP : U ⊆ writable g) :
    {A | A ∈ writable g ∧ binaryWrite g U A = BoolSeq.zero} = U := by
  ext A
  constructor
  · rintro ⟨hA, hz⟩
    exact (binaryWrite_zero_iff g U hA).mp hz
  · intro hU
    exact ⟨hUP hU, (binaryWrite_zero_iff g U (hUP hU)).mpr hU⟩

theorem binaryWrite_sym_preserves [NeZero n] (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n))
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hUP : U ⊆ writable g) {σ : Perm n}
    (hσ : σ ∈ Sym (binaryWrite g U)) :
    ∀ A, A.rightAct σ ∈ U ↔ A ∈ U := by
  intro A
  have hP := writable_invariant (binaryWrite_sym_le_envelope g U h0 h1 hσ) A
  by_cases hA : A ∈ writable g
  · rw [← binaryWrite_zero_iff g U (hP.mpr hA), ← binaryWrite_zero_iff g U hA,
      hσ A, act_eq_zero_iff]
  · exact iff_of_false (fun h => hA (hP.mp (hUP h))) (fun h => hA (hUP h))

end RefinedCoabelianFPF

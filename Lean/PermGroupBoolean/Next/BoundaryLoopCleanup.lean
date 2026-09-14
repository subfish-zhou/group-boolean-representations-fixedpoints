import PermGroupBoolean.Next.SingletonRepair
import PermGroupBoolean.Q2fpf.EndpointNormalization
import PermGroupBoolean.Q2fpf.ProtectedRelationSealOverlay

open PermGroupBoolean PermGroupBoolean.Q2fpf SingletonRepair BooleanQ2

namespace BoundaryLoopCleanup
variable {n : ℕ}

def Boundary (A : BoolSeq n) : Prop :=
  A = BoolSeq.zero ∨ A = BoolSeq.one ∨ SingletonSource A ∨ CoSingletonSource A

noncomputable def cleanup (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  commonPunctureTransform
    (twoLayerCleanup (commonPunctureTransform (endpointSwapNormalize f)))

theorem sym_cleanup [NeZero n] (f : BoolSeq n → BoolSeq n) :
    Sym (cleanup f) = Sym f := by
  rw [cleanup, Sym_commonPunctureTransform, (twoLayerCleanup_spec _).1,
    Sym_commonPunctureTransform, Sym_endpointSwapNormalize_unrestricted]

private theorem puncture_ne_self (u : BoolSeq n → BoolSeq n) (A : BoolSeq n)
    (hu : u A ≠ BoolSeq.zero) : commonPunctureTransform u A ≠ A := by
  have h := commonPunctureTransform_ne_zero_iff (commonPunctureTransform u) A
  rw [commonPunctureTransform_involutive] at h
  exact h.mp hu

private theorem endpoint_keep_nonfixed [NeZero n]
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) (hA : f A ≠ A) :
    endpointSwapNormalize f A = f A := by
  by_cases h0 : A = BoolSeq.zero
  · subst A
    simp [endpointSwapNormalize_zero, hA]
  by_cases h1 : A = BoolSeq.one
  · subst A
    simp [endpointSwapNormalize_one, hA]
  exact endpointSwapNormalize_other f h0 h1

theorem cleanup_ne_self_on_boundary [NeZero n]
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) (hA : Boundary A) :
    cleanup f A ≠ A := by
  let g := endpointSwapNormalize f
  let t := commonPunctureTransform g
  apply puncture_ne_self (twoLayerCleanup t) A
  rcases hA with rfl | rfl | hs | hc
  · have h : t BoolSeq.zero ≠ BoolSeq.zero :=
      (commonPunctureTransform_ne_zero_iff g _).mpr
        (endpointSwapNormalize_no_fixed_endpoints f).1
    rw [(twoLayerCleanup_spec t).2.2.2 _ h]
    exact h
  · have h : t BoolSeq.one ≠ BoolSeq.zero :=
      (commonPunctureTransform_ne_zero_iff g _).mpr
        (endpointSwapNormalize_no_fixed_endpoints f).2
    rw [(twoLayerCleanup_spec t).2.2.2 _ h]
    exact h
  · exact (twoLayerCleanup_spec t).2.1 A (Or.inl hs)
  · exact (twoLayerCleanup_spec t).2.1 A (Or.inr hc)

theorem cleanup_keep_nonfixed [NeZero n]
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) (hA : f A ≠ A) :
    cleanup f A = f A := by
  have he := endpoint_keep_nonfixed f A hA
  have ht : commonPunctureTransform (endpointSwapNormalize f) A ≠ BoolSeq.zero := by
    rw [commonPunctureTransform_ne_zero_iff, he]
    exact hA
  have hv := (twoLayerCleanup_spec
    (commonPunctureTransform (endpointSwapNormalize f))).2.2.2 A ht
  change BoolSeq.xor A _ = f A
  rw [hv]
  change commonPunctureTransform (commonPunctureTransform (endpointSwapNormalize f)) A = f A
  rw [commonPunctureTransform_involutive, he]

theorem cleanup_outside [NeZero n]
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) (hA : ¬ Boundary A) :
    cleanup f A = f A := by
  have h0 : A ≠ BoolSeq.zero := fun h => hA (Or.inl h)
  have h1 : A ≠ BoolSeq.one := fun h => hA (Or.inr (Or.inl h))
  have hl : ¬ (SingletonSource A ∨ CoSingletonSource A) :=
    fun h => hA (Or.inr (Or.inr h))
  have hv := (twoLayerCleanup_spec
    (commonPunctureTransform (endpointSwapNormalize f))).2.2.1 A hl
  change BoolSeq.xor A _ = f A
  rw [hv]
  change commonPunctureTransform (commonPunctureTransform (endpointSwapNormalize f)) A = f A
  rw [commonPunctureTransform_involutive]
  exact endpointSwapNormalize_other f h0 h1

theorem cleanup_fixed_iff [NeZero n] (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    cleanup f A = A ↔ f A = A ∧ ¬ Boundary A := by
  constructor
  · intro h
    have hb : ¬ Boundary A := fun hb => cleanup_ne_self_on_boundary f A hb h
    exact ⟨(cleanup_outside f A hb).symm.trans h, hb⟩
  · rintro ⟨hf, hb⟩
    rw [cleanup_outside f A hb, hf]

private theorem zero_of_card_zero (A : BoolSeq n) (h : A.lambda.card = 0) :
    A = BoolSeq.zero := by
  apply BoolSeq.ext_lambda
  rw [Finset.card_eq_zero.mp h, BoolSeq.lambda_zero]

theorem not_boundary_iff (A : BoolSeq n) :
    ¬ Boundary A ↔ 2 ≤ A.lambda.card ∧ 2 ≤ A.complement.lambda.card := by
  constructor
  · intro h
    have hz : A.lambda.card ≠ 0 := fun hc => h (Or.inl (zero_of_card_zero A hc))
    have ho : A.lambda.card ≠ 1 := fun hc =>
      h (Or.inr (Or.inr (Or.inl ((singletonSource_iff_card A).mpr hc))))
    have hcz : A.complement.lambda.card ≠ 0 := by
      intro hc
      have he := congrArg BoolSeq.complement (zero_of_card_zero A.complement hc)
      have hA : A = BoolSeq.one := by simpa using he
      exact h (Or.inr (Or.inl hA))
    have hco : A.complement.lambda.card ≠ 1 := by
      intro hc
      have hs := (singletonSource_iff_card A.complement).mpr hc
      exact h (Or.inr (Or.inr (Or.inr ((singletonSource_complement_iff A).mp hs))))
    omega
  · rintro ⟨ha, hc⟩ (h | h | h | h)
    · subst A
      simp at ha
    · subst A
      simp at hc
    · have he := (singletonSource_iff_card A).mp h
      omega
    · have he := (singletonSource_iff_card A.complement).mp
        ((singletonSource_complement_iff A).mpr h)
      omega

/-- An unconditional exact normalization of every positive-degree witness:
    only loops with at least two inside and two outside coordinates remain. -/
theorem cleanup_fixed_iff_interior [NeZero n]
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    cleanup f A = A ↔ f A = A ∧ 2 ≤ A.lambda.card ∧ 2 ≤ A.complement.lambda.card := by
  rw [cleanup_fixed_iff, not_boundary_iff]

theorem exact_fpf_of_boundary_loops [NeZero n] (f : BoolSeq n → BoolSeq n)
    (hf : ∀ A, f A = A → Boundary A) :
    Sym (cleanup f) = Sym f ∧ FixedPointFree (cleanup f) := by
  refine ⟨sym_cleanup f, ?_⟩
  intro A hA
  obtain ⟨h, hn⟩ := (cleanup_fixed_iff f A).mp hA
  exact hn (hf A h)

theorem fpfRepresentable_of_degree_le_three [NeZero n]
    (hn : n ≤ 3) {G : Subgroup (Equiv.Perm (Fin n))} (hG : Representable G) :
    FPFRepresentable G := by
  obtain ⟨f, hf⟩ := hG
  refine ⟨cleanup f, (sym_cleanup f).trans hf, ?_⟩
  intro A hA
  obtain ⟨_, hi, ho⟩ := (cleanup_fixed_iff_interior f A).mp hA
  rw [lambda_card_complement] at ho
  have hle : A.lambda.card ≤ n := by simpa using Finset.card_le_univ A.lambda
  omega

#print axioms sym_cleanup
#print axioms cleanup_keep_nonfixed
#print axioms cleanup_fixed_iff_interior
#print axioms exact_fpf_of_boundary_loops
#print axioms fpfRepresentable_of_degree_le_three
end BoundaryLoopCleanup

import PermGroupBoolean.Q2fpf.EndpointNormalization
import Mathlib.GroupTheory.Commutator.Basic

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

namespace CoabelianFPF

variable {n : ℕ}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

theorem act_injective (σ : Perm n) :
    Function.Injective (fun A : BoolSeq n => A.rightAct σ) := by
  intro A B h
  funext i
  simpa [BoolSeq.rightAct] using congrFun h (σ.symm i)

@[simp] theorem act_cancel (A : BoolSeq n) (σ : Perm n) :
    (A.rightAct σ).rightAct σ⁻¹ = A := by
  rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]

@[simp] theorem act_inv_cancel (A : BoolSeq n) (σ : Perm n) :
    (A.rightAct σ⁻¹).rightAct σ = A := by
  rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]

def endpointEnvelope (g : BoolSeq n → BoolSeq n) : Subgroup (Perm n) :=
  MulAction.stabilizer (Perm n) (g BoolSeq.zero) ⊓
    MulAction.stabilizer (Perm n) (g BoolSeq.one)

theorem mem_endpointEnvelope (g : BoolSeq n → BoolSeq n) (σ : Perm n) :
    σ ∈ endpointEnvelope g ↔
      (g BoolSeq.zero).rightAct σ = g BoolSeq.zero ∧
      (g BoolSeq.one).rightAct σ = g BoolSeq.one := by
  exact and_congr (BoolSeq.mem_stabilizer_iff_rightAct _ _)
    (BoolSeq.mem_stabilizer_iff_rightAct _ _)

def LocalAt (E : Subgroup (Perm n)) (A B : BoolSeq n) : Prop :=
  ∀ σ ∈ E, A.rightAct σ = A → B.rightAct σ = B

theorem localAt_act {E : Subgroup (Perm n)} {A B : BoolSeq n}
    {σ : Perm n} (hσ : σ ∈ E) (h : LocalAt E A B) :
    LocalAt E (A.rightAct σ) (B.rightAct σ) := by
  intro τ hτ hA
  have hfix : A.rightAct (σ * τ * σ⁻¹) = A := by
    rw [BoolSeq.rightAct_mul, BoolSeq.rightAct_mul, hA, act_cancel]
  have hB := h (σ * τ * σ⁻¹) (E.mul_mem (E.mul_mem hσ hτ) (E.inv_mem hσ)) hfix
  have hh := congrArg (fun X : BoolSeq n => X.rightAct σ) hB
  simpa only [BoolSeq.rightAct_mul, act_inv_cancel] using hh

theorem localAt_act_iff {E : Subgroup (Perm n)} {A B : BoolSeq n}
    {σ : Perm n} (hσ : σ ∈ E) :
    LocalAt E (A.rightAct σ) (B.rightAct σ) ↔ LocalAt E A B := by
  constructor
  · intro h
    simpa only [act_cancel] using localAt_act (E.inv_mem hσ) h
  · exact localAt_act hσ

def Local (g : BoolSeq n → BoolSeq n) (A : BoolSeq n) : Prop :=
  LocalAt (endpointEnvelope g) A (g A)

def skeleton (g : BoolSeq n → BoolSeq n) : Set (BoolSeq n × BoolSeq n) :=
  {p | ¬ Local g p.1 ∧ p.2 = g p.1}

/-- The setwise stabilizer for the diagonal right action on arrows. -/
def arrowStabilizer (T : Set (BoolSeq n × BoolSeq n)) : Subgroup (Perm n) where
  carrier := {σ | ∀ A B, (A.rightAct σ, B.rightAct σ) ∈ T ↔ (A, B) ∈ T}
  one_mem' := by intro A B; simp
  mul_mem' := by
    intro σ τ hσ hτ A B
    simp only [BoolSeq.rightAct_mul]
    exact (hτ _ _).trans (hσ _ _)
  inv_mem' := by
    intro σ hσ A B
    simpa only [act_inv_cancel] using (hσ (A.rightAct σ⁻¹) (B.rightAct σ⁻¹)).symm

def envelope (g : BoolSeq n → BoolSeq n) : Subgroup (Perm n) :=
  endpointEnvelope g ⊓ arrowStabilizer (skeleton g)

theorem envelope_le_endpointEnvelope (g : BoolSeq n → BoolSeq n) :
    envelope g ≤ endpointEnvelope g := inf_le_left

def writable (g : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {A | A ≠ BoolSeq.zero ∧ A ≠ BoolSeq.one ∧ Local g A}

theorem sym_le_endpointEnvelope (g : BoolSeq n → BoolSeq n) :
    Sym g ≤ endpointEnvelope g := by
  intro σ hσ
  apply (mem_endpointEnvelope g σ).mpr
  constructor
  · simpa only [BoolSeq.rightAct_zero] using (hσ BoolSeq.zero).symm
  · simpa only [BoolSeq.rightAct_one] using (hσ BoolSeq.one).symm

theorem local_zero (g : BoolSeq n → BoolSeq n) : Local g BoolSeq.zero := by
  intro σ hσ _
  exact ((mem_endpointEnvelope g σ).mp hσ).1

theorem local_one (g : BoolSeq n → BoolSeq n) : Local g BoolSeq.one := by
  intro σ hσ _
  exact ((mem_endpointEnvelope g σ).mp hσ).2

theorem local_loop {g : BoolSeq n → BoolSeq n} {A : BoolSeq n}
    (hA : g A = A) : Local g A := by
  intro σ _ h
  simpa only [hA] using h

theorem sym_le_envelope (g : BoolSeq n → BoolSeq n) : Sym g ≤ envelope g := by
  intro σ hσ
  have hE := sym_le_endpointEnvelope g hσ
  refine ⟨hE, ?_⟩
  intro A B
  have hL : Local g (A.rightAct σ) ↔ Local g A := by
    unfold Local
    rw [hσ A]
    exact localAt_act_iff hE
  change (¬ Local g (A.rightAct σ) ∧ B.rightAct σ = g (A.rightAct σ)) ↔
    (¬ Local g A ∧ B = g A)
  rw [hL, hσ A, (act_injective σ).eq_iff]

theorem nonlocal_transport {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g) {A : BoolSeq n} (hA : ¬ Local g A) :
    ¬ Local g (A.rightAct σ) ∧ g (A.rightAct σ) = (g A).rightAct σ := by
  have h := (hσ.2 A (g A)).mpr ⟨hA, rfl⟩
  exact ⟨h.1, h.2.symm⟩

theorem local_envelope_iff {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g) (A : BoolSeq n) :
    Local g (A.rightAct σ) ↔ Local g A := by
  constructor
  · intro h
    by_contra hA
    exact (nonlocal_transport hσ hA).1 h
  · intro h
    by_contra hA
    have hh := (nonlocal_transport ((envelope g).inv_mem hσ) hA).1
    exact hh (by simpa only [act_cancel] using h)

@[simp] theorem act_eq_zero_iff (A : BoolSeq n) (σ : Perm n) :
    A.rightAct σ = BoolSeq.zero ↔ A = BoolSeq.zero := by
  simpa only [BoolSeq.rightAct_zero] using
    (act_injective σ).eq_iff (a := A) (b := BoolSeq.zero)

@[simp] theorem act_eq_one_iff (A : BoolSeq n) (σ : Perm n) :
    A.rightAct σ = BoolSeq.one ↔ A = BoolSeq.one := by
  simpa only [BoolSeq.rightAct_one] using
    (act_injective σ).eq_iff (a := A) (b := BoolSeq.one)

theorem writable_invariant {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g) (A : BoolSeq n) :
    A.rightAct σ ∈ writable g ↔ A ∈ writable g := by
  change (_ ≠ _ ∧ _ ≠ _ ∧ _) ↔ (_ ≠ _ ∧ _ ≠ _ ∧ _)
  rw [ne_eq, act_eq_zero_iff, ne_eq, act_eq_one_iff, local_envelope_iff hσ]

theorem loops_writable {g : BoolSeq n → BoolSeq n}
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    {A : BoolSeq n} (hA : g A = A) : A ∈ writable g := by
  refine ⟨?_, ?_, local_loop hA⟩
  · rintro rfl
    exact h0 hA
  · rintro rfl
    exact h1 hA

theorem equivariant_outside {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g) {A : BoolSeq n} (hA : A ∉ writable g) :
    g (A.rightAct σ) = (g A).rightAct σ := by
  by_cases h0 : A = BoolSeq.zero
  · subst A
    simpa only [BoolSeq.rightAct_zero] using
      ((mem_endpointEnvelope g σ).mp hσ.1).1.symm
  by_cases h1 : A = BoolSeq.one
  · subst A
    simpa only [BoolSeq.rightAct_one] using
      ((mem_endpointEnvelope g σ).mp hσ.1).2.symm
  exact (nonlocal_transport hσ (fun hL => hA ⟨h0, h1, hL⟩)).2

/-- Exactness on the actual local source rows detects the orbit-action kernel. -/
theorem orbit_kernel {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g)
    (hker : ∀ A ∈ writable g, ∃ τ ∈ Sym g, A.rightAct σ = A.rightAct τ) :
    σ ∈ Sym g := by
  intro A
  by_cases hA : A ∈ writable g
  · obtain ⟨τ, hτ, hEq⟩ := hker A hA
    have hfix : A.rightAct (σ * τ⁻¹) = A := by
      rw [BoolSeq.rightAct_mul, hEq, act_cancel]
    have hB := hA.2.2 (σ * τ⁻¹)
      ((endpointEnvelope g).mul_mem hσ.1
        ((endpointEnvelope g).inv_mem (sym_le_endpointEnvelope g hτ))) hfix
    have hB' := congrArg (fun X : BoolSeq n => X.rightAct τ) hB
    simp only [BoolSeq.rightAct_mul, act_inv_cancel] at hB'
    rw [hEq, hτ A, hB']
  · exact equivariant_outside hσ hA

noncomputable def binaryWrite (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) (A : BoolSeq n) : BoolSeq n := by
  classical
  exact if A ∈ writable g then if A ∈ U then BoolSeq.zero else BoolSeq.one else g A

@[simp] theorem binaryWrite_zero (g : BoolSeq n → BoolSeq n) (U : Set (BoolSeq n)) :
    binaryWrite g U BoolSeq.zero = g BoolSeq.zero := by
  simp [binaryWrite, writable]

@[simp] theorem binaryWrite_one (g : BoolSeq n → BoolSeq n) (U : Set (BoolSeq n)) :
    binaryWrite g U BoolSeq.one = g BoolSeq.one := by
  simp [binaryWrite, writable]

theorem endpointEnvelope_binaryWrite (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) :
    endpointEnvelope (binaryWrite g U) = endpointEnvelope g := by
  simp only [endpointEnvelope, binaryWrite_zero, binaryWrite_one]

theorem binaryWrite_outside (g : BoolSeq n → BoolSeq n) (U : Set (BoolSeq n))
    {A : BoolSeq n} (hA : A ∉ writable g) : binaryWrite g U A = g A := by
  simp only [binaryWrite, if_neg hA]

theorem binaryWrite_local_iff (g : BoolSeq n → BoolSeq n) (U : Set (BoolSeq n))
    (A : BoolSeq n) :
    LocalAt (endpointEnvelope g) A (binaryWrite g U A) ↔ Local g A := by
  classical
  by_cases hA : A ∈ writable g
  · have hl : LocalAt (endpointEnvelope g) A (binaryWrite g U A) := by
      intro σ _ _
      by_cases hU : A ∈ U <;>
        simp [binaryWrite, hA, hU]
    exact iff_of_true hl hA.2.2
  · rw [binaryWrite_outside g U hA]
    rfl

theorem binaryWrite_nonlocal_graph (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) (A B : BoolSeq n) :
    (A, B) ∈ skeleton g ↔
      ¬ LocalAt (endpointEnvelope g) A (binaryWrite g U A) ∧
        B = binaryWrite g U A := by
  rw [binaryWrite_local_iff]
  change (¬ Local g A ∧ B = g A) ↔ _
  by_cases hA : Local g A
  · simp only [hA, not_true_eq_false, false_and]
  · rw [binaryWrite_outside g U (fun h => hA h.2.2)]

theorem skeleton_binaryWrite (g : BoolSeq n → BoolSeq n) (U : Set (BoolSeq n)) :
    skeleton (binaryWrite g U) = skeleton g := by
  ext p
  rcases p with ⟨A, B⟩
  change (¬ LocalAt (endpointEnvelope (binaryWrite g U)) A (binaryWrite g U A) ∧
    B = binaryWrite g U A) ↔ _
  rw [endpointEnvelope_binaryWrite]
  exact (binaryWrite_nonlocal_graph g U A B).symm

/-- The final table itself recovers the complete original nonlocal skeleton. -/
theorem binaryWrite_sym_le_envelope (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) : Sym (binaryWrite g U) ≤ envelope g := by
  intro σ hσ
  have hE : σ ∈ endpointEnvelope g := by
    apply (mem_endpointEnvelope g σ).mpr
    constructor
    · simpa only [BoolSeq.rightAct_zero, binaryWrite_zero] using
        (hσ BoolSeq.zero).symm
    · simpa only [BoolSeq.rightAct_one, binaryWrite_one] using
        (hσ BoolSeq.one).symm
  refine ⟨hE, ?_⟩
  intro A B
  rw [binaryWrite_nonlocal_graph, binaryWrite_nonlocal_graph, hσ A,
    localAt_act_iff hE, (act_injective σ).eq_iff]

theorem binaryWrite_fpf (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (U : Set (BoolSeq n)) : FixedPointFree (binaryWrite g U) := by
  classical
  intro A hfix
  by_cases hA : A ∈ writable g
  · by_cases hU : A ∈ U
    · exact hA.1 (by simpa [binaryWrite, hA, hU] using hfix.symm)
    · exact hA.2.1 (by simpa [binaryWrite, hA, hU] using hfix.symm)
  · rw [binaryWrite_outside g U hA] at hfix
    exact hA (loops_writable h0 h1 hfix)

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

theorem binaryWrite_sym_preserves [NeZero n] (g : BoolSeq n → BoolSeq n)
    (U : Set (BoolSeq n)) (hUP : U ⊆ writable g) {σ : Perm n}
    (hσ : σ ∈ Sym (binaryWrite g U)) :
    ∀ A, A.rightAct σ ∈ U ↔ A ∈ U := by
  intro A
  have hP := writable_invariant (binaryWrite_sym_le_envelope g U hσ) A
  by_cases hA : A ∈ writable g
  · rw [← binaryWrite_zero_iff g U (hP.mpr hA), ← binaryWrite_zero_iff g U hA,
      hσ A, act_eq_zero_iff]
  · exact iff_of_false (fun h => hA (hP.mp (hUP h))) (fun h => hA (hUP h))

end CoabelianFPF

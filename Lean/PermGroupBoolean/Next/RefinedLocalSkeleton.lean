import PermGroupBoolean.Next.LocalSkeleton

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open CoabelianFPF (Perm act_injective act_cancel act_inv_cancel
  LocalAt localAt_act localAt_act_iff arrowStabilizer
  act_eq_zero_iff act_eq_one_iff)

namespace RefinedCoabelianFPF

variable {n : ℕ}

def endpointEnvelope (g : BoolSeq n → BoolSeq n) : Subgroup (Perm n) :=
  MulAction.stabilizer (Perm n) (g BoolSeq.zero) ⊓
    MulAction.stabilizer (Perm n) (g BoolSeq.one)

theorem mem_endpointEnvelope (g : BoolSeq n → BoolSeq n) (σ : Perm n) :
    σ ∈ endpointEnvelope g ↔
      (g BoolSeq.zero).rightAct σ = g BoolSeq.zero ∧
      (g BoolSeq.one).rightAct σ = g BoolSeq.one :=
  and_congr (BoolSeq.mem_stabilizer_iff_rightAct _ _)
    (BoolSeq.mem_stabilizer_iff_rightAct _ _)

theorem sym_le_endpointEnvelope (g : BoolSeq n → BoolSeq n) :
    Sym g ≤ endpointEnvelope g := by
  intro σ hσ
  apply (mem_endpointEnvelope g σ).mpr
  constructor
  · simpa only [BoolSeq.rightAct_zero] using (hσ BoolSeq.zero).symm
  · simpa only [BoolSeq.rightAct_one] using (hσ BoolSeq.one).symm

def loopSources (g : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {A | g A = A}

def saturatedSources (g : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {A | ∃ C ∈ loopSources g, ∃ σ ∈ endpointEnvelope g, C.rightAct σ = A}

theorem loops_subset_saturatedSources (g : BoolSeq n → BoolSeq n) :
    loopSources g ⊆ saturatedSources g := by
  intro A hA
  exact ⟨A, hA, 1, (endpointEnvelope g).one_mem, BoolSeq.rightAct_one_perm A⟩

theorem saturatedSources_act {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ endpointEnvelope g) {A : BoolSeq n}
    (hA : A ∈ saturatedSources g) : A.rightAct σ ∈ saturatedSources g := by
  obtain ⟨C, hC, τ, hτ, rfl⟩ := hA
  exact ⟨C, hC, τ * σ, (endpointEnvelope g).mul_mem hτ hσ,
    BoolSeq.rightAct_mul C τ σ⟩

theorem saturatedSources_invariant {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ endpointEnvelope g) (A : BoolSeq n) :
    A.rightAct σ ∈ saturatedSources g ↔ A ∈ saturatedSources g := by
  constructor
  · intro h
    simpa only [act_cancel] using
      saturatedSources_act ((endpointEnvelope g).inv_mem hσ) h
  · exact saturatedSources_act hσ

theorem saturatedSources_proper (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    {A : BoolSeq n} (hA : A ∈ saturatedSources g) :
    A ≠ BoolSeq.zero ∧ A ≠ BoolSeq.one := by
  obtain ⟨C, hC, σ, _, rfl⟩ := hA
  constructor
  · intro hz
    have hC0 := (act_eq_zero_iff C σ).mp hz
    exact h0 (by simpa only [hC0] using hC)
  · intro ho
    have hC1 := (act_eq_one_iff C σ).mp ho
    exact h1 (by simpa only [hC1] using hC)

theorem zero_not_mem_saturatedSources (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) :
    BoolSeq.zero ∉ saturatedSources g := by
  rintro ⟨C, hC, σ, _, hEq⟩
  have hC0 := (act_eq_zero_iff C σ).mp hEq
  exact h0 (by simpa only [hC0] using hC)

theorem one_not_mem_saturatedSources (g : BoolSeq n → BoolSeq n)
    (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    BoolSeq.one ∉ saturatedSources g := by
  rintro ⟨C, hC, σ, _, hEq⟩
  have hC1 := (act_eq_one_iff C σ).mp hEq
  exact h1 (by simpa only [hC1] using hC)

/-- The subgroup is defined by the actual original rows outside the E-saturation. -/
def frozenGroup (g : BoolSeq n → BoolSeq n) : Subgroup (Perm n) where
  carrier := {σ | σ ∈ endpointEnvelope g ∧
    ∀ A, A ∉ saturatedSources g → g (A.rightAct σ) = (g A).rightAct σ}
  one_mem' := by
    refine ⟨(endpointEnvelope g).one_mem, ?_⟩
    intro A _
    simp
  mul_mem' := by
    intro σ τ hσ hτ
    refine ⟨(endpointEnvelope g).mul_mem hσ.1 hτ.1, ?_⟩
    intro A hA
    have hAσ := mt (saturatedSources_invariant hσ.1 A).mp hA
    rw [BoolSeq.rightAct_mul, hτ.2 _ hAσ, hσ.2 A hA, BoolSeq.rightAct_mul]
  inv_mem' := by
    intro σ hσ
    refine ⟨(endpointEnvelope g).inv_mem hσ.1, ?_⟩
    intro A hA
    have hAi := mt (saturatedSources_invariant
      ((endpointEnvelope g).inv_mem hσ.1) A).mp hA
    have h := congrArg (fun X : BoolSeq n => X.rightAct σ⁻¹)
      (hσ.2 _ hAi)
    simpa only [act_inv_cancel, act_cancel] using h.symm

theorem mem_frozenGroup (g : BoolSeq n → BoolSeq n) (σ : Perm n) :
    σ ∈ frozenGroup g ↔ σ ∈ endpointEnvelope g ∧
      ∀ A, A ∉ saturatedSources g → g (A.rightAct σ) = (g A).rightAct σ :=
  Iff.rfl

theorem frozenGroup_le_endpointEnvelope (g : BoolSeq n → BoolSeq n) :
    frozenGroup g ≤ endpointEnvelope g := fun _ h => h.1

theorem sym_le_frozenGroup (g : BoolSeq n → BoolSeq n) :
    Sym g ≤ frozenGroup g := by
  intro σ hσ
  exact ⟨sym_le_endpointEnvelope g hσ, fun A _ => hσ A⟩

def Local (g : BoolSeq n → BoolSeq n) (A : BoolSeq n) : Prop :=
  LocalAt (frozenGroup g) A (g A)

theorem localAt_frozenGroup_act_iff {g : BoolSeq n → BoolSeq n}
    {A b : BoolSeq n} {σ : Perm n} (hσ : σ ∈ frozenGroup g) :
    LocalAt (frozenGroup g) (A.rightAct σ) (b.rightAct σ) ↔
      LocalAt (frozenGroup g) A b :=
  localAt_act_iff hσ

def skeleton (g : BoolSeq n → BoolSeq n) : Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∈ saturatedSources g ∧ ¬ Local g p.1 ∧ p.2 = g p.1}

def envelope (g : BoolSeq n → BoolSeq n) : Subgroup (Perm n) :=
  frozenGroup g ⊓ arrowStabilizer (skeleton g)

def writable (g : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {A | A ∈ saturatedSources g ∧ Local g A}

theorem envelope_le_frozenGroup (g : BoolSeq n → BoolSeq n) :
    envelope g ≤ frozenGroup g := inf_le_left

theorem envelope_le_endpointEnvelope (g : BoolSeq n → BoolSeq n) :
    envelope g ≤ endpointEnvelope g :=
  le_trans (envelope_le_frozenGroup g) (frozenGroup_le_endpointEnvelope g)

theorem writable_subset_saturatedSources (g : BoolSeq n → BoolSeq n) :
    writable g ⊆ saturatedSources g := fun _ h => h.1

theorem local_sym_iff {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ Sym g) (A : BoolSeq n) :
    Local g (A.rightAct σ) ↔ Local g A := by
  unfold Local
  rw [hσ A]
  exact localAt_act_iff (sym_le_frozenGroup g hσ)

theorem skeleton_sym_invariant {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ Sym g) (A b : BoolSeq n) :
    (A.rightAct σ, b.rightAct σ) ∈ skeleton g ↔ (A, b) ∈ skeleton g := by
  change (_ ∈ saturatedSources g ∧ ¬ Local g _ ∧ _ = _) ↔
    (_ ∈ saturatedSources g ∧ ¬ Local g _ ∧ _ = _)
  rw [saturatedSources_invariant (sym_le_endpointEnvelope g hσ),
    local_sym_iff hσ, hσ A, (act_injective σ).eq_iff]

theorem sym_le_envelope (g : BoolSeq n → BoolSeq n) :
    Sym g ≤ envelope g := by
  intro σ hσ
  exact ⟨sym_le_frozenGroup g hσ, skeleton_sym_invariant hσ⟩

theorem skeleton_invariant {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g) (A b : BoolSeq n) :
    (A.rightAct σ, b.rightAct σ) ∈ skeleton g ↔ (A, b) ∈ skeleton g :=
  hσ.2 A b

theorem nonlocal_transport {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g) {A : BoolSeq n}
    (hD : A ∈ saturatedSources g) (hA : ¬ Local g A) :
    ¬ Local g (A.rightAct σ) ∧ g (A.rightAct σ) = (g A).rightAct σ := by
  have h := (hσ.2 A (g A)).mpr ⟨hD, hA, rfl⟩
  exact ⟨h.2.1, h.2.2.symm⟩

theorem local_envelope_iff {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g) {A : BoolSeq n} (hD : A ∈ saturatedSources g) :
    Local g (A.rightAct σ) ↔ Local g A := by
  constructor
  · intro h
    by_contra hA
    exact (nonlocal_transport hσ hD hA).1 h
  · intro h
    by_contra hA
    have hh := (nonlocal_transport ((envelope g).inv_mem hσ)
      (saturatedSources_act hσ.1.1 hD) hA).1
    exact hh (by simpa only [act_cancel] using h)

theorem writable_invariant {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g) (A : BoolSeq n) :
    A.rightAct σ ∈ writable g ↔ A ∈ writable g := by
  change (_ ∈ saturatedSources g ∧ Local g _) ↔
    (_ ∈ saturatedSources g ∧ Local g _)
  rw [saturatedSources_invariant hσ.1.1]
  exact and_congr_right (fun hD => local_envelope_iff hσ hD)

theorem local_loop {g : BoolSeq n → BoolSeq n} {A : BoolSeq n}
    (hA : g A = A) : Local g A := by
  intro σ _ hfix
  simpa only [hA] using hfix

theorem loops_writable {g : BoolSeq n → BoolSeq n} {A : BoolSeq n}
    (hA : g A = A) : A ∈ writable g :=
  ⟨loops_subset_saturatedSources g hA, local_loop hA⟩

theorem writable_proper (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    {A : BoolSeq n} (hA : A ∈ writable g) :
    A ≠ BoolSeq.zero ∧ A ≠ BoolSeq.one :=
  saturatedSources_proper g h0 h1 hA.1

theorem equivariant_outside {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g) {A : BoolSeq n} (hA : A ∉ writable g) :
    g (A.rightAct σ) = (g A).rightAct σ := by
  by_cases hD : A ∈ saturatedSources g
  · exact (nonlocal_transport hσ hD (fun hL => hA ⟨hD, hL⟩)).2
  · exact hσ.1.2 A hD

/-- With a right action the fixed-source difference is sigma * tau inverse. -/
theorem orbit_kernel {g : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ envelope g)
    (hker : ∀ A ∈ writable g, ∃ τ ∈ Sym g, A.rightAct σ = A.rightAct τ) :
    σ ∈ Sym g := by
  intro A
  by_cases hA : A ∈ writable g
  · obtain ⟨τ, hτ, hEq⟩ := hker A hA
    have hfix : A.rightAct (σ * τ⁻¹) = A := by
      rw [BoolSeq.rightAct_mul, hEq, act_cancel]
    have hB := hA.2 (σ * τ⁻¹)
      ((frozenGroup g).mul_mem hσ.1
        ((frozenGroup g).inv_mem (sym_le_frozenGroup g hτ))) hfix
    have hB' := congrArg (fun X : BoolSeq n => X.rightAct τ) hB
    simp only [BoolSeq.rightAct_mul, act_inv_cancel] at hB'
    rw [hEq, hτ A, hB']
  · exact equivariant_outside hσ hA

end RefinedCoabelianFPF

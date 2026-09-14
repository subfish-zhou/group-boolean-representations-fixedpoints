import PermGroupBoolean.Next.RefinedBinaryWrite
import PermGroupBoolean.Next.OrbitSelector

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open CoabelianFPF (Perm SameOrbit sourceSelector sourceSelector_subset
  sourceSelector_invariant sourceSelector_stabilizer_kernel)

namespace RefinedCoabelianFPF

variable {n : ℕ}

theorem actual_normal (g : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) :
    ((Sym g).subgroupOf (envelope g)).Normal :=
  CoabelianFPF.normal_of_commutator_le (sym_le_envelope g) hcomm

theorem actual_quotient_commutative (g : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) :
    letI := actual_normal g hcomm
    Std.Commutative
      (fun a b : (envelope g) ⧸ (Sym g).subgroupOf (envelope g) => a * b) :=
  CoabelianFPF.quotient_commutative (sym_le_envelope g) hcomm

theorem actual_orbit_kernel_iff (g : BoolSeq n → BoolSeq n) {σ : Perm n}
    (hσ : σ ∈ envelope g) :
    (∀ A ∈ writable g, SameOrbit (Sym g) A (A.rightAct σ)) ↔ σ ∈ Sym g := by
  constructor
  · intro h
    apply orbit_kernel hσ
    intro A hA
    obtain ⟨τ, hτ, hEq⟩ := h A hA
    exact ⟨τ, hτ, hEq.symm⟩
  · intro h A _
    exact ⟨σ, h, rfl⟩

/-- One G-source orbit in every actual H-source orbit contained in P. -/
noncomputable def selectedSources (g : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  sourceSelector (Sym g) (envelope g) (writable g)

theorem selectedSources_subset (g : BoolSeq n → BoolSeq n) :
    selectedSources g ⊆ writable g :=
  sourceSelector_subset _ _ _

theorem selectedSources_invariant (g : BoolSeq n → BoolSeq n) {σ : Perm n}
    (hσ : σ ∈ Sym g) (A : BoolSeq n) :
    A.rightAct σ ∈ selectedSources g ↔ A ∈ selectedSources g :=
  sourceSelector_invariant (sym_le_envelope g)
    (fun _ hτ => writable_invariant hτ) hσ A

theorem selectedSources_stabilizer_kernel (g : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) {σ : Perm n}
    (hσ : σ ∈ envelope g)
    (hU : ∀ A, A.rightAct σ ∈ selectedSources g ↔ A ∈ selectedSources g) :
    ∀ A ∈ writable g, SameOrbit (Sym g) A (A.rightAct σ) :=
  sourceSelector_stabilizer_kernel (sym_le_envelope g) hcomm
    (fun _ hτ => writable_invariant hτ) hσ hU

theorem selectedSources_stabilizer_iff (g : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) {σ : Perm n}
    (hσ : σ ∈ envelope g) :
    (∀ A, A.rightAct σ ∈ selectedSources g ↔ A ∈ selectedSources g) ↔
      σ ∈ Sym g := by
  constructor
  · intro hU
    exact (actual_orbit_kernel_iff g hσ).mp
      (selectedSources_stabilizer_kernel g hcomm hσ hU)
  · exact selectedSources_invariant g

noncomputable def compiledMap (g : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  binaryWrite g (selectedSources g)

theorem compiledMap_eq_original (g : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A ∉ writable g) : compiledMap g A = g A :=
  binaryWrite_outside g _ hA

theorem compiledMap_eq_original_outside_saturated (g : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A ∉ saturatedSources g) : compiledMap g A = g A :=
  binaryWrite_outside_saturated g _ hA

theorem compiledMap_on_selected (g : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A ∈ selectedSources g) :
    compiledMap g A = BoolSeq.zero := by
  simp [compiledMap, binaryWrite, selectedSources_subset g hA, hA]

theorem compiledMap_on_unselected (g : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A ∈ writable g) (hU : A ∉ selectedSources g) :
    compiledMap g A = BoolSeq.one := by
  simp [compiledMap, binaryWrite, hA, hU]

theorem compiledMap_binary (g : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A ∈ writable g) :
    compiledMap g A = BoolSeq.zero ∨ compiledMap g A = BoolSeq.one := by
  classical
  by_cases hU : A ∈ selectedSources g
  · exact Or.inl (compiledMap_on_selected g hU)
  · exact Or.inr (compiledMap_on_unselected g hA hU)

theorem compiledMap_decode (g : BoolSeq n → BoolSeq n) :
    decodedSkeleton g (compiledMap g) = skeleton g :=
  decodedSkeleton_binaryWrite g _

theorem compiledMap_zero_fibre [NeZero n] (g : BoolSeq n → BoolSeq n) :
    {A | A ∈ writable g ∧ compiledMap g A = BoolSeq.zero} = selectedSources g :=
  binaryWrite_zero_fibre g _ (selectedSources_subset g)

theorem compiledMap_endpoints (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    compiledMap g BoolSeq.zero = g BoolSeq.zero ∧
      compiledMap g BoolSeq.one = g BoolSeq.one :=
  ⟨binaryWrite_zero g _ h0, binaryWrite_one g _ h1⟩

theorem compiledMap_fpf (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    FixedPointFree (compiledMap g) :=
  binaryWrite_fpf g h0 h1 _

theorem neZero_of_no_fixed_zero (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) : NeZero n := by
  constructor
  intro hn
  subst n
  exact h0 (Subsingleton.elim _ _)

theorem sym_compiledMap (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) :
    Sym (compiledMap g) = Sym g := by
  letI := neZero_of_no_fixed_zero g h0
  apply le_antisymm
  · intro σ hσ
    exact (selectedSources_stabilizer_iff g hcomm
      (binaryWrite_sym_le_envelope g _ h0 h1 hσ)).mp
      (binaryWrite_sym_preserves g _ h0 h1 (selectedSources_subset g) hσ)
  · exact sym_le_binaryWrite g _ (fun _ hσ => selectedSources_invariant g hσ)

theorem exists_exact_fpf (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym g ∧ FixedPointFree h :=
  ⟨compiledMap g, sym_compiledMap g h0 h1 hcomm, compiledMap_fpf g h0 h1⟩

/-- All groups and sets in the hypothesis and conclusion are produced from g. -/
theorem exists_exact_fpf_preserving (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym g ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable g → h A = g A) ∧
      (∀ A, A ∉ saturatedSources g → h A = g A) ∧
      (∀ A, A ∈ writable g → h A = BoolSeq.zero ∨ h A = BoolSeq.one) ∧
      decodedSkeleton g h = skeleton g :=
  ⟨compiledMap g, sym_compiledMap g h0 h1 hcomm, compiledMap_fpf g h0 h1,
    fun _ hA => compiledMap_eq_original g hA,
    fun _ hA => compiledMap_eq_original_outside_saturated g hA,
    fun _ hA => compiledMap_binary g hA, compiledMap_decode g⟩

noncomputable def normalizedCompiledMap (f : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  compiledMap (endpointSwapNormalize f)

theorem normalizedCompiledMap_fpf [NeZero n] (f : BoolSeq n → BoolSeq n) :
    FixedPointFree (normalizedCompiledMap f) :=
  compiledMap_fpf _ (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2

theorem sym_normalizedCompiledMap [NeZero n] (f : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope (endpointSwapNormalize f), envelope (endpointSwapNormalize f)⁆
      ≤ Sym f) :
    Sym (normalizedCompiledMap f) = Sym f := by
  have hnorm : Sym (endpointSwapNormalize f) = Sym f :=
    Sym_endpointSwapNormalize_unrestricted
  exact (sym_compiledMap _ (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2 (hnorm ▸ hcomm)).trans hnorm

theorem normalizedCompiledMap_eq_normalized (f : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A ∉ writable (endpointSwapNormalize f)) :
    normalizedCompiledMap f A = endpointSwapNormalize f A :=
  compiledMap_eq_original _ hA

theorem normalizedCompiledMap_eq_normalized_outside_saturated
    (f : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A ∉ saturatedSources (endpointSwapNormalize f)) :
    normalizedCompiledMap f A = endpointSwapNormalize f A :=
  compiledMap_eq_original_outside_saturated _ hA

theorem exists_exact_fpf_of_normalized_commutator [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope (endpointSwapNormalize f), envelope (endpointSwapNormalize f)⁆
      ≤ Sym f) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym f ∧ FixedPointFree h :=
  ⟨normalizedCompiledMap f, sym_normalizedCompiledMap f hcomm,
    normalizedCompiledMap_fpf f⟩

theorem exists_exact_fpf_preserving_of_normalized_commutator [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope (endpointSwapNormalize f), envelope (endpointSwapNormalize f)⁆
      ≤ Sym f) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym f ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) →
        h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        h A = endpointSwapNormalize f A) ∧
      decodedSkeleton (endpointSwapNormalize f) h = skeleton (endpointSwapNormalize f) :=
  ⟨normalizedCompiledMap f, sym_normalizedCompiledMap f hcomm,
    normalizedCompiledMap_fpf f,
    fun _ hA => normalizedCompiledMap_eq_normalized f hA,
    fun _ hA => normalizedCompiledMap_eq_normalized_outside_saturated f hA,
    compiledMap_decode _⟩

theorem fpfRepresentable_of_normalized_commutator [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope (endpointSwapNormalize f), envelope (endpointSwapNormalize f)⁆
      ≤ Sym f) : FPFRepresentable (Sym f) :=
  exists_exact_fpf_of_normalized_commutator f hcomm

end RefinedCoabelianFPF

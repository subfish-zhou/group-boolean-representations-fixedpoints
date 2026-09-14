import PermGroupBoolean.Next.OrbitSelector

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

namespace CoabelianFPF

variable {n : ℕ}

/-- The actual G-invariant family pulled back from an H-orbit transversal. -/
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

/-- Original exactness identifies the kernel on genuine G-orbits in P. -/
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

/-- No selector or faithfulness assumption: the actual family has stabilizer G in H. -/
theorem selectedSources_stabilizer_iff (g : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) {σ : Perm n}
    (hσ : σ ∈ envelope g) :
    (∀ A, A.rightAct σ ∈ selectedSources g ↔ A ∈ selectedSources g) ↔
      σ ∈ Sym g := by
  constructor
  · intro hU
    apply (actual_orbit_kernel_iff g hσ).mp
    exact sourceSelector_stabilizer_kernel (sym_le_envelope g) hcomm
      (fun _ hτ => writable_invariant hτ) hσ hU
  · intro h
    exact selectedSources_invariant g h

/-- A single Boolean table on the original ground; all non-writable rows are retained. -/
noncomputable def compiledMap (g : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  binaryWrite g (selectedSources g)

theorem compiledMap_eq_original (g : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A ∉ writable g) : compiledMap g A = g A :=
  binaryWrite_outside g _ hA

theorem compiledMap_binary (g : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A ∈ writable g) :
    compiledMap g A = BoolSeq.zero ∨ compiledMap g A = BoolSeq.one := by
  classical
  by_cases hU : A ∈ selectedSources g
  · exact Or.inl (by simp [compiledMap, binaryWrite, hA, hU])
  · exact Or.inr (by simp [compiledMap, binaryWrite, hA, hU])

theorem compiledMap_fpf (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    FixedPointFree (compiledMap g) :=
  binaryWrite_fpf g h0 h1 _

theorem sym_compiledMap [NeZero n] (g : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) :
    Sym (compiledMap g) = Sym g := by
  apply le_antisymm
  · intro σ hσ
    exact (selectedSources_stabilizer_iff g hcomm
      (binaryWrite_sym_le_envelope g _ hσ)).mp
      (binaryWrite_sym_preserves g _ (selectedSources_subset g) hσ)
  · exact sym_le_binaryWrite g _ (fun _ hσ => selectedSources_invariant g hσ)

/-- Complete endpoint theorem for the actual nonlocal-arrow skeleton. -/
theorem exists_exact_fpf [NeZero n] (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym g ∧ FixedPointFree h :=
  ⟨compiledMap g, sym_compiledMap g hcomm, compiledMap_fpf g h0 h1⟩

/-- The stronger delivery includes row preservation and the two-symbol palette. -/
theorem exists_exact_fpf_preserving [NeZero n] (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym g ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable g → h A = g A) ∧
      (∀ A, A ∈ writable g → h A = BoolSeq.zero ∨ h A = BoolSeq.one) :=
  ⟨compiledMap g, sym_compiledMap g hcomm, compiledMap_fpf g h0 h1,
    fun _ hA => compiledMap_eq_original g hA, fun _ hA => compiledMap_binary g hA⟩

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
  exact (sym_compiledMap _ (hnorm ▸ hcomm)).trans hnorm

/-- General input wrapper: normalization is proved to retain its full symmetry group. -/
theorem exists_exact_fpf_of_normalized_commutator [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope (endpointSwapNormalize f), envelope (endpointSwapNormalize f)⁆
      ≤ Sym f) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym f ∧ FixedPointFree h :=
  ⟨normalizedCompiledMap f, sym_normalizedCompiledMap f hcomm, normalizedCompiledMap_fpf f⟩

theorem fpfRepresentable_of_normalized_commutator [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope (endpointSwapNormalize f), envelope (endpointSwapNormalize f)⁆
      ≤ Sym f) : FPFRepresentable (Sym f) :=
  exists_exact_fpf_of_normalized_commutator f hcomm

end CoabelianFPF

import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Replace every loop row of `f` by the canonical complement row. -/
def loopToComplement (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => if f x = x then x.complement else f x

/-- The loop fibre of a Boolean transition map. -/
def loopFibre (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | f x = x}

/-- The fibre on which a Boolean transition map has the canonical complement value. -/
def complementFibre (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | f x = x.complement}

@[simp] theorem loopToComplement_apply
    (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    loopToComplement f x = if f x = x then x.complement else f x :=
  rfl

@[simp] theorem loopToComplement_of_loop
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} (hx : f x = x) :
    loopToComplement f x = x.complement := by
  simp [loopToComplement, hx]

@[simp] theorem loopToComplement_of_not_loop
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} (hx : f x ≠ x) :
    loopToComplement f x = f x := by
  simp [loopToComplement, hx]

@[simp] theorem mem_loopFibre
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ loopFibre f ↔ f x = x :=
  Iff.rfl

@[simp] theorem mem_complementFibre
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ complementFibre f ↔ f x = x.complement :=
  Iff.rfl

/-- The compiler removes all fixed points. The nonempty-coordinate assumption is
necessary: in dimension zero the unique Boolean sequence equals its complement. -/
theorem loopToComplement_fixedPointFree [NeZero n]
    (f : BoolSeq n → BoolSeq n) :
    FixedPointFree (loopToComplement f) := by
  intro x
  by_cases hx : f x = x
  · rw [loopToComplement_of_loop hx]
    exact complement_ne_self x
  · rw [loopToComplement_of_not_loop hx]
    exact hx

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  have h := congrArg (fun z => z.rightAct σ⁻¹) hxy
  simpa [← BoolSeq.rightAct_mul] using h

private theorem loop_iff_rightAct_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (x : BoolSeq n) :
    f x = x ↔ f (x.rightAct σ) = x.rightAct σ := by
  rw [hf σ hσ x]
  exact (rightAct_injective σ).eq_iff.symm

/-- Loop replacement preserves every symmetry already present in `f`. -/
theorem loopToComplement_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f) :
    IsGMap G (loopToComplement f) := by
  intro σ hσ x
  by_cases hx : f x = x
  · have hxσ : f (x.rightAct σ) = x.rightAct σ :=
      (loop_iff_rightAct_of_isGMap hf hσ x).1 hx
    rw [loopToComplement_of_loop hxσ, loopToComplement_of_loop hx]
    exact complement_rightAct x σ
  · have hxσ : f (x.rightAct σ) ≠ x.rightAct σ :=
      mt (loop_iff_rightAct_of_isGMap hf hσ x).2 hx
    rw [loopToComplement_of_not_loop hxσ, loopToComplement_of_not_loop hx]
    exact hf σ hσ x

/-- The compiler merges precisely the old loop and complement fibres. -/
theorem complementFibre_loopToComplement
    (f : BoolSeq n → BoolSeq n) :
    complementFibre (loopToComplement f) =
      loopFibre f ∪ complementFibre f := by
  ext x
  by_cases hx : f x = x
  · simp [hx]
  · simp [hx]

/-- Every row in the merged fibre has the canonical complement image. -/
theorem loopToComplement_of_mem_mergedFibre
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ loopFibre f ∪ complementFibre f) :
    loopToComplement f x = x.complement := by
  rcases hx with hx | hx
  · exact loopToComplement_of_loop hx
  · by_cases hloop : f x = x
    · exact loopToComplement_of_loop hloop
    · rw [loopToComplement_of_not_loop hloop]
      exact hx

/-- Outside the merged fibre the compiler leaves the original row unchanged. -/
theorem loopToComplement_of_not_mem_mergedFibre
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∉ loopFibre f ∪ complementFibre f) :
    loopToComplement f x = f x := by
  apply loopToComplement_of_not_loop
  intro hloop
  exact hx (Or.inl hloop)

/-- Exact, non-circular data describing when `σ` is a symmetry after compilation:
`σ` preserves the merged fibre setwise, and the original rows are equivariant
only outside that fibre. No condition is imposed on the old complement rows
inside the merged fibre. -/
def LoopToComplementSymmetryCondition
    (f : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ x, x ∈ loopFibre f ∪ complementFibre f ↔
      x.rightAct σ ∈ loopFibre f ∪ complementFibre f) ∧
  (∀ x, x ∉ loopFibre f ∪ complementFibre f →
      f (x.rightAct σ) = (f x).rightAct σ)

private theorem complementFibre_mem_iff_rightAct_of_mem_Sym
    {u : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u) (x : BoolSeq n) :
    x ∈ complementFibre u ↔ x.rightAct σ ∈ complementFibre u := by
  simp only [mem_complementFibre]
  rw [hσ x, complement_rightAct]
  exact (rightAct_injective σ).eq_iff.symm

/-- Exact iff characterization of every symmetry of the compiled map. -/
theorem mem_Sym_loopToComplement_iff
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)} :
    σ ∈ Sym (loopToComplement f) ↔
      LoopToComplementSymmetryCondition f σ := by
  constructor
  · intro hσ
    constructor
    · intro x
      rw [← complementFibre_loopToComplement]
      exact complementFibre_mem_iff_rightAct_of_mem_Sym hσ x
    · intro x hx
      have hxσ : x.rightAct σ ∉ loopFibre f ∪ complementFibre f := by
        intro hxσ
        exact hx ((hσ_condition hσ x).2 hxσ)
      rw [← loopToComplement_of_not_mem_mergedFibre hxσ,
        ← loopToComplement_of_not_mem_mergedFibre hx]
      exact hσ x
  · rintro ⟨hMerged, hOutside⟩ x
    by_cases hx : x ∈ loopFibre f ∪ complementFibre f
    · have hxσ := (hMerged x).1 hx
      rw [loopToComplement_of_mem_mergedFibre hxσ,
        loopToComplement_of_mem_mergedFibre hx]
      exact complement_rightAct x σ
    · have hxσ : x.rightAct σ ∉ loopFibre f ∪ complementFibre f :=
        mt (hMerged x).2 hx
      rw [loopToComplement_of_not_mem_mergedFibre hxσ,
        loopToComplement_of_not_mem_mergedFibre hx]
      exact hOutside x hx
where
  hσ_condition
      {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
      (hσ : σ ∈ Sym (loopToComplement f)) (x : BoolSeq n) :
      x ∈ loopFibre f ∪ complementFibre f ↔
        x.rightAct σ ∈ loopFibre f ∪ complementFibre f := by
    rw [← complementFibre_loopToComplement]
    exact complementFibre_mem_iff_rightAct_of_mem_Sym hσ x

/-- Compilation can only enlarge the symmetry group. -/
theorem Sym_le_Sym_loopToComplement (f : BoolSeq n → BoolSeq n) :
    Sym f ≤ Sym (loopToComplement f) :=
  (loopToComplement_isGMap (isGMap_Sym f)).le_Sym

/-- A reverse-containment criterion stated directly in terms of the exact
characterization data. -/
theorem Sym_loopToComplement_le
    {f : BoolSeq n → BoolSeq n}
    (hReverse : ∀ σ, LoopToComplementSymmetryCondition f σ → σ ∈ Sym f) :
    Sym (loopToComplement f) ≤ Sym f := by
  intro σ hσ
  exact hReverse σ (mem_Sym_loopToComplement_iff.mp hσ)

/-- If every permutation satisfying the exact characterization was already a
symmetry of `f`, compilation preserves the symmetry group exactly. -/
theorem Sym_loopToComplement_eq
    {f : BoolSeq n → BoolSeq n}
    (hReverse : ∀ σ, LoopToComplementSymmetryCondition f σ → σ ∈ Sym f) :
    Sym (loopToComplement f) = Sym f :=
  le_antisymm (Sym_loopToComplement_le hReverse) (Sym_le_Sym_loopToComplement f)

/-- Direct endpoint when exact symmetry preservation has already been proved. -/
theorem fpfRepresentable_Sym_of_loopToComplement_sym_eq [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hSym : Sym (loopToComplement f) = Sym f) :
    FPFRepresentable (Sym f) :=
  ⟨loopToComplement f, hSym, loopToComplement_fixedPointFree f⟩

/-- Group-valued version of the exact-symmetry endpoint. -/
theorem fpfRepresentable_of_loopToComplement_sym_eq [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : Sym f = G)
    (hSym : Sym (loopToComplement f) = Sym f) :
    FPFRepresentable G :=
  ⟨loopToComplement f, hSym.trans hf, loopToComplement_fixedPointFree f⟩

/-- A representative whose exact characterization introduces no new
permutations compiles to an FPF representative of the same group. -/
theorem fpfRepresentable_of_loopToComplement_reverse [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : Sym f = G)
    (hReverse : ∀ σ, LoopToComplementSymmetryCondition f σ → σ ∈ Sym f) :
    FPFRepresentable G :=
  fpfRepresentable_of_loopToComplement_sym_eq hf
    (Sym_loopToComplement_eq hReverse)

end PermGroupBoolean.Q2fpf

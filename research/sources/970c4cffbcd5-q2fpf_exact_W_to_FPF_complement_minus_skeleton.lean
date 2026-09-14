import PermGroupBoolean.Q2.Q2

open PermGroupBoolean
open PermGroupBoolean.BoolSeq

namespace PermGroupBoolean.Q2fpf.ExactWComplementMinus

variable {n : ℕ}
variable {Z : BoolSeq n → Fin n → Prop}
variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- `Z` is supported on ordinary `W`: nonempty proper sources and markers
outside the source. -/
def WSupported (Z : BoolSeq n → Fin n → Prop) : Prop :=
  ∀ A i, Z A i →
    A ≠ (zero : BoolSeq n) ∧ A ≠ (one : BoolSeq n) ∧ A i = false

/-- Repository-right-action convention: `(A^σ)(i) = A(σ i)`.
Hence the marker on the right is `σ i`, not `σ⁻¹ i`. -/
def PreservesW (Z : BoolSeq n → Fin n → Prop)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ A i, Z (A.rightAct σ) i ↔ Z A (σ i)

/-- Global exactness, without an `outsideStab` gate. -/
def GlobalExactW (G : Subgroup (Equiv.Perm (Fin n)))
    (Z : BoolSeq n → Fin n → Prop) : Prop :=
  WSupported Z ∧ ∀ σ, σ ∈ G ↔ PreservesW Z σ

/-- Characteristic Boolean row of `Z_A`. -/
noncomputable def zRow (Z : BoolSeq n → Fin n → Prop)
    (A : BoolSeq n) : BoolSeq n :=
  fun i => @decide (Z A i) (Classical.propDecidable _)

/-- Boolean version of set difference `X \ Y`. -/
def seqDiff (X Y : BoolSeq n) : BoolSeq n :=
  fun i => X i && !(Y i)

/-- The complement-minus compiler.  The explicit zero branch records the paper
formula `f(∅)=M`; support implies that it agrees with the uniform formula
`Aᶜ \ Z_A` even at zero. -/
noncomputable def exactWMap (Z : BoolSeq n → Fin n → Prop) :
    BoolSeq n → BoolSeq n :=
  fun A => if A = (zero : BoolSeq n) then one
           else seqDiff A.complement (zRow Z A)

@[simp] theorem zRow_apply (Z : BoolSeq n → Fin n → Prop)
    (A : BoolSeq n) (i : Fin n) :
    zRow Z A i = true ↔ Z A i := by
  classical
  simp [zRow]

/-- Support makes the zero row empty, so the piecewise definition has the
uniform complement-minus normal form on every source, including both bounds. -/
theorem exactWMap_eq_complement_diff
    (hSupp : WSupported Z) (A : BoolSeq n) :
    exactWMap Z A = seqDiff A.complement (zRow Z A) := by
  classical
  by_cases hA : A = (zero : BoolSeq n)
  · subst A
    funext i
    have hn : ¬ Z (zero : BoolSeq n) i := by
      intro hZi
      exact (hSupp _ _ hZi).1 rfl
    simp [exactWMap, seqDiff, complement, zero, one, zRow, hn]
  · simp [exactWMap, hA]

/-- Lossless recovery: `Z_A = Aᶜ \ f_Z(A)`, pointwise.
The two boundary rows are included; there is no hidden proper-source premise. -/
theorem recover_zRow
    (hSupp : WSupported Z) (A : BoolSeq n) (i : Fin n) :
    zRow Z A i =
      seqDiff A.complement (exactWMap Z A) i := by
  classical
  rw [exactWMap_eq_complement_diff hSupp]
  unfold seqDiff complement
  by_cases hAi : A i = true
  · have hnotZ : ¬ Z A i := by
      intro hZi
      have := (hSupp A i hZi).2.2
      simp [hAi] at this
    simp [zRow, hAi, hnotZ]
  · have hAif : A i = false := Bool.eq_false_of_not_eq_true hAi
    simp [zRow, hAif]

/-- Fixed-point-free.  At zero use `[NeZero n]` to separate `zero` and `one`;
at every nonzero source choose a true coordinate, where the output is false. -/
theorem exactWMap_fixedPointFree [NeZero n]
    (hSupp : WSupported Z) :
    BooleanQ2.FixedPointFree (exactWMap Z) := by
  classical
  intro A
  by_cases hA0 : A = (zero : BoolSeq n)
  · subst A
    simp only [exactWMap]
    intro h
    have hi := congrFun h (0 : Fin n)
    simp [one, zero] at hi
  · have hex : ∃ i, A i = true := by
      by_contra h
      push_neg at h
      apply hA0
      funext i
      simpa [zero] using Bool.eq_false_of_not_eq_true (h i)
    obtain ⟨i, hi⟩ := hex
    intro hfix
    have hiFix := congrFun hfix i
    rw [exactWMap_eq_complement_diff hSupp] at hiFix
    simp [seqDiff, complement, hi] at hiFix

/-- Core symmetry equivalence.  The intended proof has two one-line algebraic
halves after the following helper facts are supplied:

* complement commutes with `rightAct`;
* `seqDiff` commutes with `rightAct`;
* from `PreservesW`, `zRow Z (A^σ) = (zRow Z A)^σ`;
* conversely use `recover_zRow` and symmetry to recover that row equation.

All coordinates follow the covariant marker formula `σ i`. -/
theorem mem_sym_exactWMap_iff
    (hSupp : WSupported Z) (σ : Equiv.Perm (Fin n)) :
    σ ∈ Sym (exactWMap Z) ↔ PreservesW Z σ := by
  classical
  constructor
  · intro hσ A i
    -- Recover both rows:
    -- Z_{A^σ} = (A^σ)ᶜ \ f(A^σ)
    --          = (Aᶜ)^σ \ f(A)^σ
    --          = (Aᶜ \ f(A))^σ = (Z_A)^σ.
    -- Evaluating at i gives `Z (A^σ) i ↔ Z A (σ i)`.
    sorry
  · intro hZ A
    -- First obtain `Z_{A^σ} = (Z_A)^σ` pointwise from `hZ`.
    -- Then:
    -- f(A^σ) = (A^σ)ᶜ \ Z_{A^σ}
    --         = (Aᶜ)^σ \ (Z_A)^σ
    --         = (Aᶜ \ Z_A)^σ = f(A)^σ.
    sorry

/-- Exact symmetry follows by subgroup extensionality and global exactness. -/
theorem sym_exactWMap_eq
    (hExact : GlobalExactW G Z) :
    Sym (exactWMap Z) = G := by
  ext σ
  rw [mem_sym_exactWMap_iff hExact.1 σ]
  exact (hExact.2 σ).symm

/-- Global exact-W directly yields a `00`/FPF representative.
No Recoverable record, active labels, fullyFixed/outsideStab, reservoir, or
header occurs in the statement or construction. -/
theorem fpfRepresentable_of_globalExactW [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Z : BoolSeq n → Fin n → Prop}
    (hExact : GlobalExactW G Z) :
    BooleanQ2.FPFRepresentable G := by
  refine ⟨exactWMap Z, sym_exactWMap_eq hExact, ?_⟩
  exact exactWMap_fixedPointFree (n := n) hExact.1

end PermGroupBoolean.Q2fpf.ExactWComplementMinus

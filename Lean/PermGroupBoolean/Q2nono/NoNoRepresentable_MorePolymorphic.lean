import PermGroupBoolean.Q2nono.NoNoRepresentable_PolymorphicWreath
import PermGroupBoolean.Q2nono.NoNoRepresentable_SemidirectQuotient
import PermGroupBoolean.Q2nono.NotRepresentable_HigherDegree3
import Mathlib.Tactic

/-!
# More polymorphic no-no constructions

This file adds structural polymorphic closures that are not finite table
certificates.  The central-quotient statements are deliberately phrased with an
explicit block realization; a bare quotient hypothesis is not enough to build an
exact Boolean representative in the current API.
-/

open PermGroupBoolean

namespace BooleanQ2

open BoolSeq
open StructuralProduct
open StructuralPadding

namespace MorePolymorphic

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

/-! ## Diagonal doubling -/

/-- Diagonal block-duplicate homomorphism `σ ↦ σ ⊕ σ`. -/
def diagonalDoubleHom (n : ℕ) : Perm n →* Perm (n + n) where
  toFun σ := blockDiagPerm σ σ
  map_one' := by
    exact blockDiagPerm_one_one
  map_mul' σ τ := by
    change blockDiagHom n n (σ * τ, σ * τ) =
      blockDiagHom n n (σ, σ) * blockDiagHom n n (τ, τ)
    simpa using (blockDiagHom n n).map_mul (σ, σ) (τ, τ)

/-- The diagonal copy of `G` on two identical coordinate blocks. -/
def diagonalDoubleSubgroup {n : ℕ} (G : Subgroup (Perm n)) :
    Subgroup (Perm (n + n)) :=
  G.map (diagonalDoubleHom n)

theorem mem_diagonalDoubleSubgroup_iff {G : Subgroup (Perm n)}
    (ρ : Perm (n + n)) :
    ρ ∈ diagonalDoubleSubgroup G ↔
      ∃ σ : Perm n, σ ∈ G ∧ ρ = blockDiagPerm σ σ := by
  constructor
  · intro hρ
    rcases hρ with ⟨σ, hσ, hσρ⟩
    exact ⟨σ, hσ, hσρ.symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, rfl⟩

/-- A doubled transition function.  Away from the all-zero marker it sends
`(l, r)` to `(f l, l)`, so any symmetry must act by the same permutation on
both coordinate blocks. -/
def doubleFunction {n : ℕ} (f : BoolSeq n → BoolSeq n) :
    BoolSeq (n + n) → BoolSeq (n + n) := fun x =>
  if x = BoolSeq.zero then
    leftBlockIndicator n n
  else
    joinSeq (f (leftPart x)) (leftPart x)

@[simp] theorem doubleFunction_zero {n : ℕ}
    (f : BoolSeq n → BoolSeq n) :
    doubleFunction f (BoolSeq.zero : BoolSeq (n + n)) =
      leftBlockIndicator n n := by
  simp [doubleFunction]

theorem doubleFunction_of_ne_zero {n : ℕ}
    (f : BoolSeq n → BoolSeq n) {x : BoolSeq (n + n)}
    (hx : x ≠ BoolSeq.zero) :
    doubleFunction f x = joinSeq (f (leftPart x)) (leftPart x) := by
  simp [doubleFunction, hx]

theorem perm_eq_of_forall_boolSeq_rightAct_eq {n : ℕ}
    {σ τ : Perm n}
    (h : ∀ x : BoolSeq n, x.rightAct σ = x.rightAct τ) :
    σ = τ := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  by_contra hneVal
  have hne : τ i ≠ σ i := by
    intro hEq
    apply hneVal
    exact congrArg Fin.val hEq.symm
  let x : BoolSeq n := padSingleton (σ i)
  have hx := congrFun (h x) i
  have hleft : x.rightAct σ i = true := by
    simp [x, padSingleton, BoolSeq.rightAct]
  have hright : x.rightAct τ i = false := by
    simp [x, padSingleton, BoolSeq.rightAct, hne]
  rw [hleft, hright] at hx
  cases hx

theorem blockDiagPerm_diag_mem_Sym_doubleFunction {n : ℕ}
    {f : BoolSeq n → BoolSeq n} {σ : Perm n}
    (hσ : σ ∈ Sym f) :
    blockDiagPerm σ σ ∈ Sym (doubleFunction f) := by
  intro x
  by_cases hx : x = BoolSeq.zero
  · subst x
    simp [doubleFunction]
  · have hxρ : x.rightAct (blockDiagPerm σ σ) ≠ BoolSeq.zero := by
      intro hzero
      exact hx ((rightAct_eq_zero_iff x (blockDiagPerm σ σ)).mp hzero)
    rw [doubleFunction_of_ne_zero f hxρ, doubleFunction_of_ne_zero f hx]
    simp [hσ (leftPart x)]

theorem Sym_doubleFunction_eq_diagonalDoubleSubgroup {n : ℕ}
    {f : BoolSeq n → BoolSeq n} (G : Subgroup (Perm n))
    (hSym : Sym f = G) (hf : NoNoType f) :
    Sym (doubleFunction f) = diagonalDoubleSubgroup G := by
  ext ρ
  constructor
  · intro hρ
    have hmarker : (leftBlockIndicator n n).rightAct ρ = leftBlockIndicator n n := by
      have hcomm := hρ BoolSeq.zero
      simpa [doubleFunction] using hcomm.symm
    rcases exists_blockDiagPerm_of_leftBlockIndicator_fixed hmarker with
      ⟨σ, τ, hρbd⟩
    have hρbdSym : blockDiagPerm σ τ ∈ Sym (doubleFunction f) := by
      simpa [hρbd] using hρ
    rcases exists_nonzero_fixed_of_NoNoType hf with ⟨r, _hrfix, hr0⟩
    have hσSym : σ ∈ Sym f := by
      intro l
      let y : BoolSeq (n + n) := joinSeq l r
      have hy0 : y ≠ BoolSeq.zero :=
        joinSeq_ne_zero_of_right_ne_zero (m := n) (hxR := hr0)
      have hyρ0 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
        intro hzero
        exact hy0 ((rightAct_eq_zero_iff y (blockDiagPerm σ τ)).mp hzero)
      have hcomm := hρbdSym y
      rw [doubleFunction_of_ne_zero f hyρ0,
        doubleFunction_of_ne_zero f hy0] at hcomm
      have hleft := congrArg leftPart hcomm
      simpa [y] using hleft
    have hστ : σ = τ := by
      apply perm_eq_of_forall_boolSeq_rightAct_eq
      intro l
      let y : BoolSeq (n + n) := joinSeq l r
      have hy0 : y ≠ BoolSeq.zero :=
        joinSeq_ne_zero_of_right_ne_zero (m := n) (hxR := hr0)
      have hyρ0 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
        intro hzero
        exact hy0 ((rightAct_eq_zero_iff y (blockDiagPerm σ τ)).mp hzero)
      have hcomm := hρbdSym y
      rw [doubleFunction_of_ne_zero f hyρ0,
        doubleFunction_of_ne_zero f hy0] at hcomm
      have hright := congrArg rightPart hcomm
      simpa [y] using hright
    rw [mem_diagonalDoubleSubgroup_iff]
    refine ⟨σ, by simpa [← hSym] using hσSym, ?_⟩
    subst τ
    exact hρbd
  · intro hρ
    rw [mem_diagonalDoubleSubgroup_iff] at hρ
    rcases hρ with ⟨σ, hσG, rfl⟩
    exact blockDiagPerm_diag_mem_Sym_doubleFunction
      (by simpa [hSym] using hσG)

theorem doubleFunction_noNoType {n : ℕ}
    {f : BoolSeq n → BoolSeq n} (hf : NoNoType f) :
    NoNoType (doubleFunction f) := by
  rcases exists_nonzero_fixed_of_NoNoType hf with ⟨x0, hx0fix, hx0ne⟩
  have hmarker_ne_zero : leftBlockIndicator n n ≠ BoolSeq.zero :=
    leftBlockIndicator_ne_zero_of_nonzero_left (n := n) hx0ne
  constructor
  · refine ⟨joinSeq x0 x0, ?_⟩
    have hjoin0 : joinSeq x0 x0 ≠ BoolSeq.zero :=
      joinSeq_ne_zero_of_left_ne_zero (n := n) hx0ne
    rw [doubleFunction_of_ne_zero f hjoin0]
    simp [hx0fix]
  · intro y hy
    have hy0 : y ≠ BoolSeq.zero := by
      intro hzero
      subst y
      exact hmarker_ne_zero (by simpa using hy)
    have hprod := hy
    rw [doubleFunction_of_ne_zero f hy0] at hprod
    have hleftFix : f (leftPart y) = leftPart y := by
      have hleft := congrArg leftPart hprod
      simpa using hleft
    rcases hf.2 (leftPart y) hleftFix with
      ⟨σ, hσSym, hσne, hσmove⟩
    refine ⟨blockDiagPerm σ σ, ?_, ?_, ?_⟩
    · exact blockDiagPerm_diag_mem_Sym_doubleFunction hσSym
    · intro hbd
      apply hσne
      ext i
      have hi := congrArg (fun ρ : Perm (n + n) => ρ (Fin.castAdd n i)) hbd
      have hiCast : Fin.castAdd n (σ i) = Fin.castAdd n i := by
        simpa using hi
      change (Fin.castAdd n (σ i)).val = (Fin.castAdd n i).val
      exact congrArg Fin.val hiCast
    · intro hymove
      apply hσmove
      have hleft := congrArg leftPart hymove
      simpa using hleft

/-- Priority A: a no-no group remains no-no under diagonal duplication on two
coordinate copies. -/
theorem NoNoRepresentable_double {n : ℕ}
    (G : Subgroup (Perm n)) (hG : NoNoRepresentable G) :
    NoNoRepresentable (diagonalDoubleSubgroup G) := by
  rcases hG with ⟨f, hSym, hf⟩
  exact ⟨doubleFunction f,
    Sym_doubleFunction_eq_diagonalDoubleSubgroup G hSym hf,
    doubleFunction_noNoType hf⟩

/-- Priority A: adjoining an independent `C₂` block to the diagonal duplicate
preserves no-no representability, giving a structural `2n+2` construction. -/
theorem NoNoRepresentable_swap_double_C_2 {n : ℕ}
    (G : Subgroup (Perm n)) (hG : NoNoRepresentable G) :
    NoNoRepresentable ((diagonalDoubleSubgroup G).blockDiag C_2_subgroup) :=
  NoNoRepresentable_product (diagonalDoubleSubgroup G) C_2_subgroup
    (NoNoRepresentable_double G hG) NoNoRepresentable_C_2

/-! ## Central-quotient-shaped block realizations -/

/-- Sound representability bridge for a center-quotient-shaped block
realization.  `Q` is the represented quotient block and the trailing center
block acts trivially. -/
theorem Representable_of_center_quotient {q z : ℕ}
    (G : Subgroup (Perm (q + z))) (Q : Subgroup (Perm q))
    (hRealize : G = Q.blockDiag (⊥ : Subgroup (Perm z)))
    (hQ : Representable Q) (hq : 0 < q) (hz : 0 < z) :
    Representable G := by
  rw [hRealize]
  have hZ : Representable (⊥ : Subgroup (Perm z)) :=
    ⟨rigidPadFunction, Sym_rigidPadFunction_eq_bot z⟩
  exact SemidirectQuotient.Representable_blockDiag_of_pos
    Q (⊥ : Subgroup (Perm z)) hQ hZ hq hz

/-- Sound no-no bridge for a center-quotient-shaped block realization with a
trivial center block. -/
theorem NoNoRepresentable_of_center_quotient {q z : ℕ}
    (G : Subgroup (Perm (q + z))) (Q : Subgroup (Perm q))
    (hRealize : G = Q.blockDiag (⊥ : Subgroup (Perm z)))
    (hQ : NoNoRepresentable Q) :
    NoNoRepresentable G := by
  rw [hRealize]
  exact NoNoRepresentable_pad Q hQ

/-! ## Additional wrappers and obstruction surfaces -/

/-- Direct-product wrapper for generalized-dihedral-style inputs already
realized as no-no permutation groups. -/
theorem NoNoRepresentable_generalized_dihedral_times_C_2 {n : ℕ}
    (D : Subgroup (Perm n)) (hD : NoNoRepresentable D) :
    NoNoRepresentable (D.blockDiag C_2_subgroup) :=
  NoNoRepresentable_product D C_2_subgroup hD NoNoRepresentable_C_2

/-- Natural alternating groups in degree at least five are not representable;
therefore a `C_k wr A_m` construction cannot use the natural `A_m` block as a
no-no exact-symmetry factor. -/
theorem not_Representable_A_m_natural_for_C_k_wr_A_m
    (k m : ℕ) (_hk : 2 ≤ k) (hm : 5 ≤ m) :
    ¬ Representable
      (PermGroupBoolean.Q2nono.A_n_natural_subgroup :
        Subgroup (Perm m)) :=
  PermGroupBoolean.Q2nono.not_representable_A_n_natural_of_ge_four m
    (by omega)

end MorePolymorphic

end BooleanQ2

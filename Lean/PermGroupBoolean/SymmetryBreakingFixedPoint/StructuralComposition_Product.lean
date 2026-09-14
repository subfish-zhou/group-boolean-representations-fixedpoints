import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization
import PermGroupBoolean.Q2nono.StructuralComposition_Product
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Product composition for symmetry-breaking fixed-point representatives

If `G ≤ Sym(Fin m)` and `H ≤ Sym(Fin n)` are symmetry-breaking fixed-point representable, then their
block-diagonal direct product on `Fin (m + n)` is symmetry-breaking fixed-point representable.

The representative below is componentwise away from the all-zero Boolean string.
At the all-zero string it outputs the indicator of the left block.  That marker
forces every symmetry to preserve the two coordinate blocks, ruling out block
swaps when the two factors happen to be isomorphic or represented by identical
transition functions.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

open BoolSeq

namespace StructuralProduct

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

variable {m n : ℕ}

/-- The block-diagonal permutation homomorphism
`Perm(Fin m) × Perm(Fin n) → Perm(Fin (m+n))`. -/
def blockDiagHom (m n : ℕ) :
    Perm m × Perm n →* Perm (m + n) :=
  (finSumFinEquiv (m := m) (n := n)).permCongrHom.toMonoidHom.comp
    (Equiv.Perm.sumCongrHom (Fin m) (Fin n))

/-- The block-diagonal permutation associated to a pair of permutations. -/
def blockDiagPerm {m n : ℕ} (σ : Perm m) (τ : Perm n) : Perm (m + n) :=
  blockDiagHom m n (σ, τ)

end StructuralProduct

end BooleanFixedPointSymmetry

/- Subgroup.blockDiag has one canonical owner in Q2nono.StructuralComposition_Product. -/

namespace BooleanFixedPointSymmetry

namespace StructuralProduct

@[simp] theorem blockDiagPerm_apply_castAdd
    (σ : Perm m) (τ : Perm n) (i : Fin m) :
    blockDiagPerm σ τ (Fin.castAdd n i) = Fin.castAdd n (σ i) := by
  simp [blockDiagPerm, blockDiagHom]

@[simp] theorem blockDiagPerm_apply_natAdd
    (σ : Perm m) (τ : Perm n) (j : Fin n) :
    blockDiagPerm σ τ (Fin.natAdd m j) = Fin.natAdd m (τ j) := by
  simp [blockDiagPerm, blockDiagHom]

@[simp] theorem blockDiagPerm_one_one :
    blockDiagPerm (m := m) (n := n) 1 1 = 1 := by
  apply Equiv.ext
  intro k
  refine Fin.addCases
    (motive := fun k => blockDiagPerm (m := m) (n := n) 1 1 k = (1 : Perm (m + n)) k)
    (fun i => by simp)
    (fun j => by simp)
    k

theorem blockDiagPerm_ext {ρ : Perm (m + n)} {σ : Perm m} {τ : Perm n}
    (hL : ∀ i : Fin m, ρ (Fin.castAdd n i) = Fin.castAdd n (σ i))
    (hR : ∀ j : Fin n, ρ (Fin.natAdd m j) = Fin.natAdd m (τ j)) :
    ρ = blockDiagPerm σ τ := by
  apply Equiv.ext
  intro k
  refine Fin.addCases (motive := fun k => ρ k = blockDiagPerm σ τ k)
    (fun i => by simp [hL i])
    (fun j => by simp [hR j])
    k

/-- Split a Boolean string on `Fin (m+n)` into its left and right blocks. -/
def leftPart (x : BoolSeq (m + n)) : BoolSeq m :=
  fun i => x (Fin.castAdd n i)

/-- Split a Boolean string on `Fin (m+n)` into its right block. -/
def rightPart (x : BoolSeq (m + n)) : BoolSeq n :=
  fun j => x (Fin.natAdd m j)

/-- Join two Boolean strings into one string on the disjoint union of coordinates. -/
def joinSeq (xL : BoolSeq m) (xR : BoolSeq n) : BoolSeq (m + n) :=
  Fin.addCases xL xR

@[simp] theorem joinSeq_castAdd (xL : BoolSeq m) (xR : BoolSeq n) (i : Fin m) :
    joinSeq xL xR (Fin.castAdd n i) = xL i := by
  simp [joinSeq]

@[simp] theorem joinSeq_natAdd (xL : BoolSeq m) (xR : BoolSeq n) (j : Fin n) :
    joinSeq xL xR (Fin.natAdd m j) = xR j := by
  simp [joinSeq]

@[simp] theorem leftPart_joinSeq (xL : BoolSeq m) (xR : BoolSeq n) :
    leftPart (joinSeq xL xR) = xL := by
  funext i
  simp [leftPart]

@[simp] theorem rightPart_joinSeq (xL : BoolSeq m) (xR : BoolSeq n) :
    rightPart (joinSeq xL xR) = xR := by
  funext j
  simp [rightPart]

@[simp] theorem joinSeq_leftPart_rightPart (x : BoolSeq (m + n)) :
    joinSeq (leftPart x) (rightPart x) = x := by
  funext k
  refine Fin.addCases (motive := fun k => joinSeq (leftPart x) (rightPart x) k = x k)
    (fun i => by simp [joinSeq, leftPart])
    (fun j => by simp [joinSeq, rightPart])
    k

@[simp] theorem leftPart_rightAct_blockDiag
    (x : BoolSeq (m + n)) (σ : Perm m) (τ : Perm n) :
    leftPart (x.rightAct (blockDiagPerm σ τ)) = (leftPart x).rightAct σ := by
  funext i
  simp [leftPart, BoolSeq.rightAct]

@[simp] theorem rightPart_rightAct_blockDiag
    (x : BoolSeq (m + n)) (σ : Perm m) (τ : Perm n) :
    rightPart (x.rightAct (blockDiagPerm σ τ)) = (rightPart x).rightAct τ := by
  funext j
  simp [rightPart, BoolSeq.rightAct]

@[simp] theorem joinSeq_rightAct_blockDiag
    (xL : BoolSeq m) (xR : BoolSeq n) (σ : Perm m) (τ : Perm n) :
    (joinSeq xL xR).rightAct (blockDiagPerm σ τ) =
      joinSeq (xL.rightAct σ) (xR.rightAct τ) := by
  funext k
  refine Fin.addCases
    (motive := fun k =>
      (joinSeq xL xR).rightAct (blockDiagPerm σ τ) k =
        joinSeq (xL.rightAct σ) (xR.rightAct τ) k)
    (fun i => by simp [BoolSeq.rightAct])
    (fun j => by simp [BoolSeq.rightAct])
    k

/-- The Boolean marker whose support is exactly the left coordinate block. -/
def leftBlockIndicator (m n : ℕ) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n) BoolSeq.one BoolSeq.zero

@[simp] theorem leftBlockIndicator_castAdd (i : Fin m) :
    leftBlockIndicator m n (Fin.castAdd n i) = true := by
  simp [leftBlockIndicator, BoolSeq.one]

@[simp] theorem leftBlockIndicator_natAdd (j : Fin n) :
    leftBlockIndicator m n (Fin.natAdd m j) = false := by
  simp [leftBlockIndicator, BoolSeq.zero]

@[simp] theorem leftBlockIndicator_rightAct_blockDiag
    (σ : Perm m) (τ : Perm n) :
    (leftBlockIndicator m n).rightAct (blockDiagPerm σ τ) =
      leftBlockIndicator m n := by
  funext k
  refine Fin.addCases
    (motive := fun k =>
      (leftBlockIndicator m n).rightAct (blockDiagPerm σ τ) k =
        leftBlockIndicator m n k)
    (fun i => by simp [BoolSeq.rightAct])
    (fun j => by simp [BoolSeq.rightAct])
    k

theorem leftBlockIndicator_eq_true_iff (k : Fin (m + n)) :
    leftBlockIndicator m n k = true ↔ ∃ i : Fin m, Fin.castAdd n i = k := by
  refine Fin.addCases
    (motive := fun k =>
      leftBlockIndicator m n k = true ↔ ∃ i : Fin m, Fin.castAdd n i = k)
    (fun i => by
      constructor
      · intro _; exact ⟨i, rfl⟩
      · intro _; simp)
    (fun j => by
      constructor
      · intro h
        simp [leftBlockIndicator, BoolSeq.zero] at h
      · rintro ⟨i, hi⟩
        have hval : (Fin.castAdd n i : Fin (m + n)).val = (Fin.natAdd m j).val :=
          congrArg Fin.val hi
        simp [Fin.natAdd] at hval
        omega)
    k

@[simp] theorem rightAct_zero_perm (σ : Perm m) :
    (BoolSeq.zero : BoolSeq m).rightAct σ = BoolSeq.zero := by
  funext i
  simp [BoolSeq.rightAct, BoolSeq.zero]

theorem rightAct_eq_zero_iff (x : BoolSeq m) (σ : Perm m) :
    x.rightAct σ = BoolSeq.zero ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa [BoolSeq.rightAct, BoolSeq.zero] using hi
  · intro h
    subst h
    funext i
    simp [BoolSeq.rightAct, BoolSeq.zero]

theorem joinSeq_ne_zero_of_left_ne_zero {xL : BoolSeq m} {xR : BoolSeq n}
    (hxL : xL ≠ BoolSeq.zero) : joinSeq xL xR ≠ BoolSeq.zero := by
  intro h
  apply hxL
  funext i
  have hi := congrFun h (Fin.castAdd n i)
  simpa [joinSeq, BoolSeq.zero] using hi

theorem joinSeq_ne_zero_of_right_ne_zero {xL : BoolSeq m} {xR : BoolSeq n}
    (hxR : xR ≠ BoolSeq.zero) : joinSeq xL xR ≠ BoolSeq.zero := by
  intro h
  apply hxR
  funext j
  have hj := congrFun h (Fin.natAdd m j)
  simpa [joinSeq, BoolSeq.zero] using hj

theorem exists_true_of_ne_zero {x : BoolSeq m} (hx : x ≠ BoolSeq.zero) :
    ∃ i : Fin m, x i = true := by
  by_contra h
  apply hx
  funext i
  cases hxi : x i
  · simp [BoolSeq.zero]
  · exact False.elim (h ⟨i, hxi⟩)

theorem leftBlockIndicator_ne_zero_of_nonzero_left {x : BoolSeq m}
    (hx : x ≠ BoolSeq.zero) :
    leftBlockIndicator m n ≠ BoolSeq.zero := by
  rcases exists_true_of_ne_zero hx with ⟨i, _hi⟩
  intro h
  have hi := congrFun h (Fin.castAdd n i)
  simp [leftBlockIndicator, BoolSeq.one, BoolSeq.zero] at hi

/-- Componentwise product, with the all-zero input reserved as a block marker. -/
def productFunction
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n) :
    BoolSeq (m + n) → BoolSeq (m + n) := fun x =>
  if x = BoolSeq.zero then
    leftBlockIndicator m n
  else
    joinSeq (fG (leftPart x)) (fH (rightPart x))

@[simp] theorem productFunction_zero
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n) :
    productFunction fG fH BoolSeq.zero = leftBlockIndicator m n := by
  simp [productFunction]

theorem productFunction_of_ne_zero
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n)
    {x : BoolSeq (m + n)} (hx : x ≠ BoolSeq.zero) :
    productFunction fG fH x = joinSeq (fG (leftPart x)) (fH (rightPart x)) := by
  simp [productFunction, hx]

theorem fixed_point_ne_zero_of_SymmetryBreakingFixedPointType {f : BoolSeq m → BoolSeq m}
    (hf : SymmetryBreakingFixedPointType f) {x : BoolSeq m} (hx : f x = x) :
    x ≠ BoolSeq.zero := by
  rcases hf.2 x hx with ⟨σ, _hσ, _hne, hmove⟩
  intro hx0
  apply hmove
  subst hx0
  funext i
  simp [BoolSeq.rightAct, BoolSeq.zero]

theorem exists_nonzero_fixed_of_SymmetryBreakingFixedPointType {f : BoolSeq m → BoolSeq m}
    (hf : SymmetryBreakingFixedPointType f) :
    ∃ x : BoolSeq m, f x = x ∧ x ≠ BoolSeq.zero := by
  rcases hf.1 with ⟨x, hx⟩
  exact ⟨x, hx, fixed_point_ne_zero_of_SymmetryBreakingFixedPointType hf hx⟩

theorem blockDiagPerm_mem_Sym_productFunction
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    {σ : Perm m} {τ : Perm n}
    (hσ : σ ∈ Sym fG) (hτ : τ ∈ Sym fH) :
    blockDiagPerm σ τ ∈ Sym (productFunction fG fH) := by
  intro x
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simp [productFunction]
  · have hxρ0 : x.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
      intro hzero
      exact hx0 ((rightAct_eq_zero_iff x (blockDiagPerm σ τ)).mp hzero)
    rw [productFunction_of_ne_zero fG fH hxρ0,
      productFunction_of_ne_zero fG fH hx0]
    rw [leftPart_rightAct_blockDiag, rightPart_rightAct_blockDiag]
    rw [hσ (leftPart x), hτ (rightPart x), joinSeq_rightAct_blockDiag]

theorem left_mem_Sym_of_blockDiag_mem_Sym_productFunction
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    {σ : Perm m} {τ : Perm n} {r : BoolSeq n}
    (hρ : blockDiagPerm σ τ ∈ Sym (productFunction fG fH))
    (hr : r ≠ BoolSeq.zero) :
    σ ∈ Sym fG := by
  intro xL
  let y : BoolSeq (m + n) := joinSeq xL r
  have hy0 : y ≠ BoolSeq.zero := joinSeq_ne_zero_of_right_ne_zero (m := m) (hxR := hr)
  have hyρ0 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
    intro hzero
    exact hy0 ((rightAct_eq_zero_iff y (blockDiagPerm σ τ)).mp hzero)
  have hcomm := hρ y
  rw [productFunction_of_ne_zero fG fH hyρ0,
    productFunction_of_ne_zero fG fH hy0] at hcomm
  have hleft := congrArg leftPart hcomm
  simpa [y] using hleft

theorem right_mem_Sym_of_blockDiag_mem_Sym_productFunction
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    {σ : Perm m} {τ : Perm n} {l : BoolSeq m}
    (hρ : blockDiagPerm σ τ ∈ Sym (productFunction fG fH))
    (hl : l ≠ BoolSeq.zero) :
    τ ∈ Sym fH := by
  intro xR
  let y : BoolSeq (m + n) := joinSeq l xR
  have hy0 : y ≠ BoolSeq.zero := joinSeq_ne_zero_of_left_ne_zero (n := n) (hxL := hl)
  have hyρ0 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
    intro hzero
    exact hy0 ((rightAct_eq_zero_iff y (blockDiagPerm σ τ)).mp hzero)
  have hcomm := hρ y
  rw [productFunction_of_ne_zero fG fH hyρ0,
    productFunction_of_ne_zero fG fH hy0] at hcomm
  have hright := congrArg rightPart hcomm
  simpa [y] using hright

theorem exists_blockDiagPerm_of_leftBlockIndicator_fixed
    {ρ : Perm (m + n)}
    (hρ : (leftBlockIndicator m n).rightAct ρ = leftBlockIndicator m n) :
    ∃ σ : Perm m, ∃ τ : Perm n, ρ = blockDiagPerm σ τ := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv (m := m) (n := n)
  let ρs : Equiv.Perm (Fin m ⊕ Fin n) := e.permCongrHom.symm ρ
  have hmaps : Set.MapsTo ρs (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have htrue : leftBlockIndicator m n (ρ (Fin.castAdd n i)) = true := by
      have hi := congrFun hρ (Fin.castAdd n i)
      simpa [BoolSeq.rightAct] using hi.symm
    rcases (leftBlockIndicator_eq_true_iff (m := m) (n := n)
      (ρ (Fin.castAdd n i))).mp htrue with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change Sum.inl j = e.symm (ρ (e (Sum.inl i)))
    rw [show e (Sum.inl i) = Fin.castAdd n i by simp [e]]
    rw [← hj]
    simp [e]
  have hrange : ρs ∈ (Equiv.Perm.sumCongrHom (Fin m) (Fin n)).range :=
    Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
  rcases hrange with ⟨p, hp⟩
  refine ⟨p.1, p.2, ?_⟩
  change ρ = e.permCongrHom (Equiv.Perm.sumCongr p.1 p.2)
  have hpSum : Equiv.Perm.sumCongr p.1 p.2 = ρs := by
    simpa using hp
  calc
    ρ = e.permCongrHom ρs := by
      exact (e.permCongrHom.apply_symm_apply ρ).symm
    _ = e.permCongrHom (Equiv.Perm.sumCongr p.1 p.2) := by
      rw [hpSum]

theorem mem_blockDiag_iff
    (G : Subgroup (Perm m)) (H : Subgroup (Perm n)) (ρ : Perm (m + n)) :
    ρ ∈ (G.blockDiag H) ↔
      ∃ σ : Perm m, σ ∈ G ∧ ∃ τ : Perm n, τ ∈ H ∧ ρ = blockDiagPerm σ τ := by
  constructor
  · intro hρ
    rcases hρ with ⟨p, hp, hpρ⟩
    exact ⟨p.1, hp.1, p.2, hp.2, hpρ.symm⟩
  · rintro ⟨σ, hσ, τ, hτ, rfl⟩
    exact ⟨(σ, τ), ⟨hσ, hτ⟩, rfl⟩

/-! The two compilation lemmas below are deliberately stated with only the
data used by the terminal `Sym`/`SymmetryBreakingFixedPointType` arguments.  In particular, exact
symmetry needs nonzero test strings in the two blocks, not a `SymmetryBreakingFixedPointType`
structure on either transition function.  This is also the common compiler
used by padding. -/

/-- Exact symmetry of `productFunction`, assuming only that each block has a
nonzero Boolean test string. -/
theorem productFunction_Sym_eq_blockDiag_of_nonzero_blocks
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (G : Subgroup (Perm m)) (H : Subgroup (Perm n))
    (hSymG : Sym fG = G) (hSymH : Sym fH = H)
    (hLeft : ∃ l : BoolSeq m, l ≠ BoolSeq.zero)
    (hRight : ∃ r : BoolSeq n, r ≠ BoolSeq.zero) :
    Sym (productFunction fG fH) = G.blockDiag H := by
  ext ρ
  constructor
  · intro hρ
    have hmarker : (leftBlockIndicator m n).rightAct ρ = leftBlockIndicator m n := by
      have hcomm := hρ BoolSeq.zero
      simpa [productFunction] using hcomm.symm
    rcases exists_blockDiagPerm_of_leftBlockIndicator_fixed hmarker with ⟨σ, τ, hρbd⟩
    have hρbdSym : blockDiagPerm σ τ ∈ Sym (productFunction fG fH) := by
      simpa [hρbd] using hρ
    rcases hRight with ⟨r, hr0⟩
    rcases hLeft with ⟨l, hl0⟩
    have hσSym : σ ∈ Sym fG :=
      left_mem_Sym_of_blockDiag_mem_Sym_productFunction hρbdSym hr0
    have hτSym : τ ∈ Sym fH :=
      right_mem_Sym_of_blockDiag_mem_Sym_productFunction hρbdSym hl0
    rw [mem_blockDiag_iff]
    exact ⟨σ, by simpa [← hSymG] using hσSym,
      τ, by simpa [← hSymH] using hτSym, hρbd⟩
  · intro hρ
    rw [mem_blockDiag_iff] at hρ
    rcases hρ with ⟨σ, hσG, τ, hτH, rfl⟩
    exact blockDiagPerm_mem_Sym_productFunction
      (by simpa [hSymG] using hσG)
      (by simpa [hSymH] using hτH)

/-- The original product exact-symmetry API, now a thin specialization of the
minimal common terminal compiler. -/
theorem productFunction_Sym_eq_blockDiag
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (G : Subgroup (Perm m)) (H : Subgroup (Perm n))
    (hSymG : Sym fG = G) (hSymH : Sym fH = H)
    (hSymmetryBreakingFixedPointG : SymmetryBreakingFixedPointType fG) (hSymmetryBreakingFixedPointH : SymmetryBreakingFixedPointType fH) :
    Sym (productFunction fG fH) = G.blockDiag H := by
  exact productFunction_Sym_eq_blockDiag_of_nonzero_blocks G H hSymG hSymH
    (by
      rcases exists_nonzero_fixed_of_SymmetryBreakingFixedPointType hSymmetryBreakingFixedPointG with ⟨l, _hlfix, hl0⟩
      exact ⟨l, hl0⟩)
    (by
      rcases exists_nonzero_fixed_of_SymmetryBreakingFixedPointType hSymmetryBreakingFixedPointH with ⟨r, _hrfix, hr0⟩
      exact ⟨r, hr0⟩)

/-- Compile the symmetry-breaking fixed-point condition for a product whose left transition is symmetry-breaking fixed-point
and whose right transition merely has a fixed point. -/
theorem productFunction_symmetryBreakingFixedPointType_of_left_symmetryBreakingFixedPoint_right_fixed
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hSymmetryBreakingFixedPointG : SymmetryBreakingFixedPointType fG) (hFixH : ∃ x : BoolSeq n, fH x = x) :
    SymmetryBreakingFixedPointType (productFunction fG fH) := by
  rcases exists_nonzero_fixed_of_SymmetryBreakingFixedPointType hSymmetryBreakingFixedPointG with ⟨xG, hxGfix, hxG0⟩
  rcases hFixH with ⟨xH, hxHfix⟩
  constructor
  · refine ⟨joinSeq xG xH, ?_⟩
    have hjoin0 : joinSeq xG xH ≠ BoolSeq.zero :=
      joinSeq_ne_zero_of_left_ne_zero (n := n) hxG0
    rw [productFunction_of_ne_zero fG fH hjoin0]
    simp [hxGfix, hxHfix]
  · intro x hx
    have hmarker_ne_zero : leftBlockIndicator m n ≠ BoolSeq.zero :=
      leftBlockIndicator_ne_zero_of_nonzero_left (n := n) hxG0
    have hx0 : x ≠ BoolSeq.zero := by
      intro hxzero
      subst hxzero
      exact hmarker_ne_zero (by simpa [productFunction_zero] using hx)
    have hprod := hx
    rw [productFunction_of_ne_zero fG fH hx0] at hprod
    have hxG : fG (leftPart x) = leftPart x := by
      funext i
      have hi := congrFun hprod (Fin.castAdd n i)
      simpa [joinSeq, leftPart] using hi
    rcases hSymmetryBreakingFixedPointG.2 (leftPart x) hxG with ⟨σ, hσSym, hσne, hσmove⟩
    refine ⟨blockDiagPerm σ (1 : Perm n), ?_, ?_, ?_⟩
    · exact blockDiagPerm_mem_Sym_productFunction hσSym (Subgroup.one_mem (Sym fH))
    · intro hbd
      apply hσne
      ext i
      have hi := congrArg (fun ρ : Perm (m + n) => ρ (Fin.castAdd n i)) hbd
      have hiCast : Fin.castAdd n (σ i) = Fin.castAdd n i := by
        simpa using hi
      change (Fin.castAdd n (σ i)).val = (Fin.castAdd n i).val
      exact congrArg Fin.val hiCast
    · intro hxmove
      apply hσmove
      have hleft := congrArg leftPart hxmove
      simpa using hleft

/-- The original product symmetry-breaking fixed-point API, now a thin specialization of the common
terminal compiler. -/
theorem productFunction_symmetryBreakingFixedPointType
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hSymmetryBreakingFixedPointG : SymmetryBreakingFixedPointType fG) (hSymmetryBreakingFixedPointH : SymmetryBreakingFixedPointType fH) :
    SymmetryBreakingFixedPointType (productFunction fG fH) := by
  exact productFunction_symmetryBreakingFixedPointType_of_left_symmetryBreakingFixedPoint_right_fixed hSymmetryBreakingFixedPointG hSymmetryBreakingFixedPointH.1

end StructuralProduct

open StructuralProduct

/-- Given `G ≤ Sym(Fin m)` and `H ≤ Sym(Fin n)`, the block-diagonal product
`G × H ≤ Sym(Fin (m + n))` is symmetry-breaking fixed-point representable. -/
theorem SymmetryBreakingFixedPointRepresentable_product {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin m)))
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hG : SymmetryBreakingFixedPointRepresentable G)
    (hH : SymmetryBreakingFixedPointRepresentable H) :
    SymmetryBreakingFixedPointRepresentable (G.blockDiag H) := by
  rcases hG with ⟨fG, hSymG, hSymmetryBreakingFixedPointG⟩
  rcases hH with ⟨fH, hSymH, hSymmetryBreakingFixedPointH⟩
  refine ⟨productFunction fG fH, ?_, ?_⟩
  · exact productFunction_Sym_eq_blockDiag G H hSymG hSymH hSymmetryBreakingFixedPointG hSymmetryBreakingFixedPointH
  · exact productFunction_symmetryBreakingFixedPointType hSymmetryBreakingFixedPointG hSymmetryBreakingFixedPointH

end BooleanFixedPointSymmetry

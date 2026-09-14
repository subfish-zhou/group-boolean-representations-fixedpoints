import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic

namespace PermGroupBoolean.Q2fpf
namespace S3xS3ParityPhase

abbrev Perm3 := Equiv.Perm (Fin 3)
abbrev Perm6 := Equiv.Perm (Fin 6)
abbrev Edge3 := Fin 3 × Fin 3

/-- Explicit coordinate model: `Fin 6 ≃ Fin 2 × Fin 3`. -/
def blockCoordEquiv : Fin 2 × Fin 3 ≃ Fin 6 :=
  finProdFinEquiv (m := 2) (n := 3)

/-- Constructor for literal block coordinates in `Fin 6`. -/
def mkCoord (b : Fin 2) (i : Fin 3) : Fin 6 :=
  blockCoordEquiv (b, i)

/-- Inverse decoder from `Fin 6` to literal block coordinates. -/
def coordOfFin (x : Fin 6) : Fin 2 × Fin 3 :=
  blockCoordEquiv.symm x

/-- Block index (`0` or `1`) in the `Fin 6 = Fin 2 × Fin 3` model. -/
def blockOf (x : Fin 6) : Fin 2 :=
  (coordOfFin x).1

/-- Local `Fin 3` index inside a block. -/
def localOf (x : Fin 6) : Fin 3 :=
  (coordOfFin x).2

@[simp] theorem blockOf_mkCoord (b : Fin 2) (i : Fin 3) :
    blockOf (mkCoord b i) = b := by
  simp [blockOf, coordOfFin, mkCoord, blockCoordEquiv]

@[simp] theorem localOf_mkCoord (b : Fin 2) (i : Fin 3) :
    localOf (mkCoord b i) = i := by
  simp [localOf, coordOfFin, mkCoord, blockCoordEquiv]

@[simp] theorem mkCoord_blockOf_localOf (x : Fin 6) :
    mkCoord (blockOf x) (localOf x) = x := by
  simp [mkCoord, blockOf, localOf, coordOfFin]

/-- Product-side permutation: preserve the block label and apply the chosen
`S3` component inside each block. -/
def prodBlockPerm (g : Perm3 × Perm3) : Equiv.Perm (Fin 2 × Fin 3) where
  toFun p :=
    match p.1 with
    | 0 => (0, g.1 p.2)
    | 1 => (1, g.2 p.2)
  invFun p :=
    match p.1 with
    | 0 => (0, g.1⁻¹ p.2)
    | 1 => (1, g.2⁻¹ p.2)
  left_inv := by
    rintro ⟨b, i⟩
    fin_cases b <;> simp
  right_inv := by
    rintro ⟨b, i⟩
    fin_cases b <;> simp

/-- Literal blockwise `S3 × S3` action as a permutation of `Fin 6`. -/
def blockwisePerm (g : Perm3 × Perm3) : Perm6 :=
  (blockCoordEquiv.symm.trans (prodBlockPerm g)).trans blockCoordEquiv

@[simp] theorem blockwisePerm_apply_mkCoord_zero
    (g : Perm3 × Perm3) (i : Fin 3) :
    blockwisePerm g (mkCoord 0 i) = mkCoord 0 (g.1 i) := by
  simp [blockwisePerm, mkCoord, prodBlockPerm]

@[simp] theorem blockwisePerm_apply_mkCoord_one
    (g : Perm3 × Perm3) (i : Fin 3) :
    blockwisePerm g (mkCoord 1 i) = mkCoord 1 (g.2 i) := by
  simp [blockwisePerm, mkCoord, prodBlockPerm]

/-- Directed positive cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def cycle123 : Perm3 :=
  Equiv.swap 0 1 * Equiv.swap 1 2

/-- Directed negative cycle relation is the opposite orientation. -/
def posEdge3 (i j : Fin 3) : Prop :=
  j = cycle123 i

def negEdge3 (i j : Fin 3) : Prop :=
  posEdge3 j i

def preservesPosEdge3 (τ : Perm3) : Prop :=
  ∀ i j : Fin 3, posEdge3 i j ↔ posEdge3 (τ i) (τ j)

@[simp] theorem sign_cycle123 : Equiv.Perm.sign cycle123 = 1 := by
  simp [cycle123, Equiv.Perm.sign_mul]

@[simp] theorem sign_cycle123_inv : Equiv.Perm.sign (cycle123⁻¹) = 1 := by
  simpa [sign_cycle123] using (Equiv.Perm.sign_inv cycle123)

theorem one_ne_negOne_unit_int : (1 : ℤˣ) ≠ -1 := by
  intro h
  have hval : ((1 : ℤˣ) : ℤ) = ((-1 : ℤˣ) : ℤ) := congrArg (fun u : ℤˣ => (u : ℤ)) h
  norm_num at hval

theorem perm3_ext_of_apply_zero_one {τ υ : Perm3}
    (h0 : τ 0 = υ 0) (h1 : τ 1 = υ 1) :
    τ = υ := by
  have hυ2_0 : υ 2 ≠ υ 0 := υ.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hυ2_1 : υ 2 ≠ υ 1 := υ.injective.ne (by decide : (2 : Fin 3) ≠ 1)
  have h2 : τ 2 = υ 2 := by
    rcases τ.surjective (υ 2) with ⟨k, hk⟩
    fin_cases k
    · have : υ 2 = υ 0 := by simpa [h0] using hk.symm
      exact False.elim (hυ2_0 this)
    · have : υ 2 = υ 1 := by simpa [h1] using hk.symm
      exact False.elim (hυ2_1 this)
    · simpa using hk
  ext i
  fin_cases i
  · simpa using congrArg Fin.val h0
  · simpa using congrArg Fin.val h1
  · simpa using congrArg Fin.val h2

theorem fin3_eq_zero_or_one_or_two (x : Fin 3) :
    x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

theorem eq_one_or_cycle_or_cycleInv_of_sign_eq_one
    (τ : Perm3) (hsign : Equiv.Perm.sign τ = 1) :
    τ = 1 ∨ τ = cycle123 ∨ τ = cycle123⁻¹ := by
  have h0cases : τ 0 = 0 ∨ τ 0 = 1 ∨ τ 0 = 2 := fin3_eq_zero_or_one_or_two (τ 0)
  rcases h0cases with h0 | h0 | h0
  · have h1cases : τ 1 = 0 ∨ τ 1 = 1 ∨ τ 1 = 2 := by
      exact fin3_eq_zero_or_one_or_two (τ 1)
    rcases h1cases with h1 | h1 | h1
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) (τ.injective (h0.trans h1.symm)))
    · left
      apply perm3_ext_of_apply_zero_one
      · simpa using h0
      · simpa using h1
    · have hτ : τ = Equiv.swap 1 2 := by
        apply perm3_ext_of_apply_zero_one
        · simpa [Equiv.swap_apply_def] using h0
        · simpa [Equiv.swap_apply_def] using h1
      have hneg : Equiv.Perm.sign τ = -1 := by
        simpa [hτ] using Equiv.Perm.sign_swap (1 : Fin 3) (2 : Fin 3)
      exact False.elim (one_ne_negOne_unit_int (by simpa [hsign] using hneg))
  · have h1cases : τ 1 = 0 ∨ τ 1 = 1 ∨ τ 1 = 2 := by
      exact fin3_eq_zero_or_one_or_two (τ 1)
    rcases h1cases with h1 | h1 | h1
    · have hτ : τ = Equiv.swap 0 1 := by
        apply perm3_ext_of_apply_zero_one
        · simpa [Equiv.swap_apply_def] using h0
        · simpa [Equiv.swap_apply_def] using h1
      have hneg : Equiv.Perm.sign τ = -1 := by
        simpa [hτ] using Equiv.Perm.sign_swap (0 : Fin 3) (1 : Fin 3)
      exact False.elim (one_ne_negOne_unit_int (by simpa [hsign] using hneg))
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) (τ.injective (h0.trans h1.symm)))
    · right
      left
      apply perm3_ext_of_apply_zero_one
      · simpa [cycle123, Equiv.swap_apply_def] using h0
      · simpa [cycle123, Equiv.swap_apply_def] using h1
  · have h1cases : τ 1 = 0 ∨ τ 1 = 1 ∨ τ 1 = 2 := by
      exact fin3_eq_zero_or_one_or_two (τ 1)
    rcases h1cases with h1 | h1 | h1
    · right
      right
      apply perm3_ext_of_apply_zero_one
      · simpa [cycle123, Equiv.swap_apply_def] using h0
      · simpa [cycle123, Equiv.swap_apply_def] using h1
    · have hτ : τ = Equiv.swap 0 2 := by
        apply perm3_ext_of_apply_zero_one
        · simpa [Equiv.swap_apply_def] using h0
        · simpa [Equiv.swap_apply_def] using h1
      have hneg : Equiv.Perm.sign τ = -1 := by
        simpa [hτ] using Equiv.Perm.sign_swap (0 : Fin 3) (2 : Fin 3)
      exact False.elim (one_ne_negOne_unit_int (by simpa [hsign] using hneg))
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) (τ.injective (h0.trans h1.symm)))

theorem preservesPosEdge3_one : preservesPosEdge3 (1 : Perm3) := by
  intro i j
  simp [posEdge3]

theorem preservesPosEdge3_cycle123 : preservesPosEdge3 cycle123 := by
  intro i j
  constructor
  · intro h
    rcases h with rfl
    simp [posEdge3]
  · intro h
    have h' : cycle123 j = cycle123 (cycle123 i) := by
      simpa [posEdge3] using h
    have : j = cycle123 i := cycle123.injective h'
    simpa [posEdge3, this]

theorem preservesPosEdge3_cycle123Inv : preservesPosEdge3 (cycle123⁻¹) := by
  intro i j
  constructor
  · intro h
    rcases h with rfl
    simp [posEdge3]
  · intro h
    have h' : cycle123⁻¹ j = cycle123⁻¹ (cycle123 i) := by
      simpa [posEdge3] using h
    have : j = cycle123 i := (cycle123⁻¹).injective h'
    simpa [posEdge3, this]

theorem sign_eq_one_of_preservesPosEdge3
    (τ : Perm3) (hPres : preservesPosEdge3 τ) :
    Equiv.Perm.sign τ = 1 := by
  have h01 : posEdge3 (τ 0) (τ 1) := (hPres 0 1).1 (by
    simp [posEdge3, cycle123, Equiv.swap_apply_def])
  have h0cases : τ 0 = 0 ∨ τ 0 = 1 ∨ τ 0 = 2 := fin3_eq_zero_or_one_or_two (τ 0)
  rcases h0cases with h0 | h0 | h0
  · have h1 : τ 1 = 1 := by
      simpa [posEdge3, h0, cycle123, Equiv.swap_apply_def] using h01
    have hτ : τ = (1 : Perm3) := by
      apply perm3_ext_of_apply_zero_one
      · simpa using h0
      · simpa using h1
    simpa [hτ]
  · have h1 : τ 1 = 2 := by
      simpa [posEdge3, h0, cycle123, Equiv.swap_apply_def] using h01
    have hτ : τ = cycle123 := by
      apply perm3_ext_of_apply_zero_one
      · simpa [cycle123, Equiv.swap_apply_def] using h0
      · simpa [cycle123, Equiv.swap_apply_def] using h1
    simpa [hτ]
  · have h1 : τ 1 = 0 := by
      simpa [posEdge3, h0, cycle123, Equiv.swap_apply_def] using h01
    have hτ : τ = cycle123⁻¹ := by
      apply perm3_ext_of_apply_zero_one
      · simpa [cycle123, Equiv.swap_apply_def] using h0
      · simpa [cycle123, Equiv.swap_apply_def] using h1
    simpa [hτ]

theorem preservesPosEdge3_of_sign_eq_one
    (τ : Perm3) (hsign : Equiv.Perm.sign τ = 1) :
    preservesPosEdge3 τ := by
  rcases eq_one_or_cycle_or_cycleInv_of_sign_eq_one τ hsign with hτ | hτ | hτ
  · simpa [hτ] using preservesPosEdge3_one
  · simpa [hτ] using preservesPosEdge3_cycle123
  · simpa [hτ] using preservesPosEdge3_cycle123Inv

theorem preservesPosEdge3_iff_sign_eq_one (τ : Perm3) :
    preservesPosEdge3 τ ↔ Equiv.Perm.sign τ = 1 := by
  constructor
  · exact sign_eq_one_of_preservesPosEdge3 τ
  · exact preservesPosEdge3_of_sign_eq_one τ

/-- The alternating subgroup on `Fin 3`, presented concretely via sign. -/
def A3 : Subgroup Perm3 where
  carrier := {τ | Equiv.Perm.sign τ = 1}
  one_mem' := by simp
  mul_mem' := by
    intro τ υ hτ hυ
    change Equiv.Perm.sign (τ * υ) = 1
    simpa [Equiv.Perm.sign_mul] using congrArg₂ (· * ·) hτ hυ
  inv_mem' := by
    intro τ hτ
    change Equiv.Perm.sign τ⁻¹ = 1
    simpa [Equiv.Perm.sign_inv] using congrArg Inv.inv hτ

@[simp] theorem mem_A3_iff_sign_eq_one (τ : Perm3) :
    τ ∈ A3 ↔ Equiv.Perm.sign τ = 1 :=
  Iff.rfl

theorem preservesPosEdge3_iff_mem_A3 (τ : Perm3) :
    preservesPosEdge3 τ ↔ τ ∈ A3 := by
  simpa [mem_A3_iff_sign_eq_one] using preservesPosEdge3_iff_sign_eq_one τ

theorem preservesPosEdge3_iff_eq_id_or_cycle_or_cycleInv (τ : Perm3) :
    preservesPosEdge3 τ ↔ τ = 1 ∨ τ = cycle123 ∨ τ = cycle123⁻¹ := by
  constructor
  · intro hPres
    exact eq_one_or_cycle_or_cycleInv_of_sign_eq_one τ
      ((preservesPosEdge3_iff_sign_eq_one τ).1 hPres)
  · rintro (rfl | rfl | rfl)
    · exact preservesPosEdge3_one
    · exact preservesPosEdge3_cycle123
    · exact preservesPosEdge3_cycle123Inv

theorem posEdge3_not_negEdge3 (i j : Fin 3) :
    posEdge3 i j → ¬ negEdge3 i j := by
  intro hPos hNeg
  fin_cases i <;> fin_cases j <;>
    simp [posEdge3, negEdge3, cycle123, Equiv.swap_apply_def] at hPos hNeg

theorem negEdge3_not_posEdge3 (i j : Fin 3) :
    negEdge3 i j → ¬ posEdge3 i j := by
  intro hNeg hPos
  exact (posEdge3_not_negEdge3 i j hPos) hNeg

theorem swap01_reverses_posEdge3 :
    ∀ i j : Fin 3, posEdge3 i j ↔ negEdge3 ((Equiv.swap 0 1) i) ((Equiv.swap 0 1) j) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [posEdge3, negEdge3, cycle123, Equiv.swap_apply_def]

theorem posEdge3_iff_negEdge3_image_of_sign_eq_negOne
    (τ : Perm3) (hsign : Equiv.Perm.sign τ = -1) :
    ∀ i j : Fin 3, posEdge3 i j ↔ negEdge3 (τ i) (τ j) := by
  let s : Perm3 := Equiv.swap 0 1
  let η : Perm3 := s⁻¹ * τ
  have hs : Equiv.Perm.sign s = -1 := by
    simpa [s] using Equiv.Perm.sign_swap (0 : Fin 3) (1 : Fin 3)
  have hηsign : Equiv.Perm.sign η = 1 := by
    calc
      Equiv.Perm.sign η = Equiv.Perm.sign s⁻¹ * Equiv.Perm.sign τ := by
        simp [η, Equiv.Perm.sign_mul]
      _ = (-1) * (-1) := by simp [hs, hsign]
      _ = 1 := by decide
  have hηpres : preservesPosEdge3 η := (preservesPosEdge3_iff_sign_eq_one η).2 hηsign
  have hτ : τ = s * η := by
    simp [η, s]
  intro i j
  calc
    posEdge3 i j ↔ posEdge3 (η i) (η j) := hηpres i j
    _ ↔ negEdge3 (s (η i)) (s (η j)) := swap01_reverses_posEdge3 (η i) (η j)
    _ ↔ negEdge3 (τ i) (τ j) := by
      simpa [hτ, Equiv.Perm.mul_apply]

/-- Block-edge action induced by the literal `Fin 6` permutation `blockwisePerm g`. -/
def blockEdgeAction (b : Fin 2) (g : Perm3 × Perm3) (e : Edge3) : Edge3 :=
  (localOf (blockwisePerm g (mkCoord b e.1)),
    localOf (blockwisePerm g (mkCoord b e.2)))

@[simp] theorem blockEdgeAction_zero (g : Perm3 × Perm3) (e : Edge3) :
    blockEdgeAction 0 g e = (g.1 e.1, g.1 e.2) := by
  rcases e with ⟨i, j⟩
  simp [blockEdgeAction]

@[simp] theorem blockEdgeAction_one (g : Perm3 × Perm3) (e : Edge3) :
    blockEdgeAction 1 g e = (g.2 e.1, g.2 e.2) := by
  rcases e with ⟨i, j⟩
  simp [blockEdgeAction]

/-- Positive directed-cycle preservation on one literal block. -/
def preservesPosOnBlock (b : Fin 2) (g : Perm3 × Perm3) : Prop :=
  ∀ i j : Fin 3,
    posEdge3 i j ↔ posEdge3 (blockEdgeAction b g (i, j)).1 (blockEdgeAction b g (i, j)).2

theorem preservesPosOnBlock_iff_sign_eq_one
    (b : Fin 2) (g : Perm3 × Perm3) :
    preservesPosOnBlock b g ↔
      Equiv.Perm.sign (match b with | 0 => g.1 | 1 => g.2) = 1 := by
  fin_cases b
  · constructor
    · intro h
      exact (preservesPosEdge3_iff_sign_eq_one g.1).1 (by
        intro i j
        simpa [preservesPosOnBlock] using h i j)
    · intro hs
      intro i j
      simpa [preservesPosOnBlock] using ((preservesPosEdge3_iff_sign_eq_one g.1).2 hs i j)
  · constructor
    · intro h
      exact (preservesPosEdge3_iff_sign_eq_one g.2).1 (by
        intro i j
        simpa [preservesPosOnBlock] using h i j)
    · intro hs
      intro i j
      simpa [preservesPosOnBlock] using ((preservesPosEdge3_iff_sign_eq_one g.2).2 hs i j)

theorem preservesPosOnBlock_iff_mem_alternating
    (b : Fin 2) (g : Perm3 × Perm3) :
    preservesPosOnBlock b g ↔
      (match b with | 0 => g.1 | 1 => g.2) ∈ A3 := by
  rw [preservesPosOnBlock_iff_sign_eq_one]
  cases b <;> simp [A3]

/-- Coupled literal phase relation:
same orientation (positive-positive or negative-negative) across the two blocks. -/
def coupledPhaseRel (e0 e1 : Edge3) : Prop :=
  (posEdge3 e0.1 e0.2 ∧ posEdge3 e1.1 e1.2) ∨
    (negEdge3 e0.1 e0.2 ∧ negEdge3 e1.1 e1.2)

/-- Relation preservation under the blockwise `S3 × S3` action induced from
the literal `Fin 6` permutation. -/
def preservesCoupledPhase (g : Perm3 × Perm3) : Prop :=
  ∀ e0 e1 : Edge3,
    coupledPhaseRel e0 e1 ↔
      coupledPhaseRel (blockEdgeAction 0 g e0) (blockEdgeAction 1 g e1)

theorem preservesCoupledPhase_of_sign_eq
    (g : Perm3 × Perm3)
    (hSignEq : Equiv.Perm.sign g.1 = Equiv.Perm.sign g.2) :
    preservesCoupledPhase g := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with hs0 | hs0
  · have hs1 : Equiv.Perm.sign g.2 = 1 := by simpa [hs0] using hSignEq.symm
    have hPos0 : ∀ i j : Fin 3, posEdge3 i j ↔ posEdge3 (g.1 i) (g.1 j) :=
      (preservesPosEdge3_iff_sign_eq_one g.1).2 hs0
    have hPos1 : ∀ i j : Fin 3, posEdge3 i j ↔ posEdge3 (g.2 i) (g.2 j) :=
      (preservesPosEdge3_iff_sign_eq_one g.2).2 hs1
    have hNeg0 : ∀ i j : Fin 3, negEdge3 i j ↔ negEdge3 (g.1 i) (g.1 j) := by
      intro i j
      simpa [negEdge3] using hPos0 j i
    have hNeg1 : ∀ i j : Fin 3, negEdge3 i j ↔ negEdge3 (g.2 i) (g.2 j) := by
      intro i j
      simpa [negEdge3] using hPos1 j i
    rintro ⟨i0, j0⟩ ⟨i1, j1⟩
    constructor
    · intro h
      rcases h with hPP | hNN
      · have h' : coupledPhaseRel (g.1 i0, g.1 j0) (g.2 i1, g.2 j1) :=
          Or.inl ⟨(hPos0 i0 j0).1 hPP.1, (hPos1 i1 j1).1 hPP.2⟩
        simpa [blockEdgeAction] using h'
      · have h' : coupledPhaseRel (g.1 i0, g.1 j0) (g.2 i1, g.2 j1) :=
          Or.inr ⟨(hNeg0 i0 j0).1 hNN.1, (hNeg1 i1 j1).1 hNN.2⟩
        simpa [blockEdgeAction] using h'
    · intro h
      have h' : coupledPhaseRel (g.1 i0, g.1 j0) (g.2 i1, g.2 j1) := by
        simpa [blockEdgeAction] using h
      rcases h' with hPP | hNN
      · left
        exact ⟨(hPos0 i0 j0).2 hPP.1, (hPos1 i1 j1).2 hPP.2⟩
      · right
        exact ⟨(hNeg0 i0 j0).2 hNN.1, (hNeg1 i1 j1).2 hNN.2⟩
  · have hs1 : Equiv.Perm.sign g.2 = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g.2) with hs1 | hs1
      · have : (-1 : ℤˣ) = 1 := by simpa [hs0, hs1] using hSignEq
        exact False.elim (one_ne_negOne_unit_int this.symm)
      · exact hs1
    have hRev0 : ∀ i j : Fin 3, posEdge3 i j ↔ negEdge3 (g.1 i) (g.1 j) :=
      posEdge3_iff_negEdge3_image_of_sign_eq_negOne g.1 hs0
    have hRev1 : ∀ i j : Fin 3, posEdge3 i j ↔ negEdge3 (g.2 i) (g.2 j) :=
      posEdge3_iff_negEdge3_image_of_sign_eq_negOne g.2 hs1
    have hRev0' : ∀ i j : Fin 3, negEdge3 i j ↔ posEdge3 (g.1 i) (g.1 j) := by
      intro i j
      simpa [negEdge3] using hRev0 j i
    have hRev1' : ∀ i j : Fin 3, negEdge3 i j ↔ posEdge3 (g.2 i) (g.2 j) := by
      intro i j
      simpa [negEdge3] using hRev1 j i
    rintro ⟨i0, j0⟩ ⟨i1, j1⟩
    constructor
    · intro h
      rcases h with hPP | hNN
      · have h' : coupledPhaseRel (g.1 i0, g.1 j0) (g.2 i1, g.2 j1) :=
          Or.inr ⟨(hRev0 i0 j0).1 hPP.1, (hRev1 i1 j1).1 hPP.2⟩
        simpa [blockEdgeAction] using h'
      · have h' : coupledPhaseRel (g.1 i0, g.1 j0) (g.2 i1, g.2 j1) :=
          Or.inl ⟨(hRev0' i0 j0).1 hNN.1, (hRev1' i1 j1).1 hNN.2⟩
        simpa [blockEdgeAction] using h'
    · intro h
      have h' : coupledPhaseRel (g.1 i0, g.1 j0) (g.2 i1, g.2 j1) := by
        simpa [blockEdgeAction] using h
      rcases h' with hPP | hNN
      · right
        exact ⟨(hRev0' i0 j0).2 hPP.1, (hRev1' i1 j1).2 hPP.2⟩
      · left
        exact ⟨(hRev0 i0 j0).2 hNN.1, (hRev1 i1 j1).2 hNN.2⟩

theorem not_preservesCoupledPhase_of_sign_ne
    (g : Perm3 × Perm3)
    (hSignNe : Equiv.Perm.sign g.1 ≠ Equiv.Perm.sign g.2) :
    ¬ preservesCoupledPhase g := by
  intro hPres
  let ePos : Edge3 := (0, 1)
  have hStart : coupledPhaseRel ePos ePos := by
    left
    constructor <;> simp [ePos, posEdge3, cycle123, Equiv.swap_apply_def]
  have hMoved :
      coupledPhaseRel (blockEdgeAction 0 g ePos) (blockEdgeAction 1 g ePos) :=
    (hPres ePos ePos).1 hStart
  rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with hs0 | hs0
  · have hs1 : Equiv.Perm.sign g.2 = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g.2) with hs1 | hs1
      · exact False.elim (hSignNe (by simpa [hs0, hs1]))
      · exact hs1
    have hPos0 :
        posEdge3 (g.1 (0 : Fin 3)) (g.1 (1 : Fin 3)) := by
      exact ((preservesPosEdge3_iff_sign_eq_one g.1).2 hs0 0 1).1
        (by simp [posEdge3, cycle123, Equiv.swap_apply_def])
    have hNeg1 :
        negEdge3 (g.2 (0 : Fin 3)) (g.2 (1 : Fin 3)) := by
      exact (posEdge3_iff_negEdge3_image_of_sign_eq_negOne g.2 hs1 0 1).1
        (by simp [posEdge3, cycle123, Equiv.swap_apply_def])
    have hMoved' :
        coupledPhaseRel (g.1 0, g.1 1) (g.2 0, g.2 1) := by
      simpa [ePos, blockEdgeAction] using hMoved
    rcases hMoved' with hPP | hNN
    · have hPP2 : posEdge3 (g.2 0) (g.2 1) := by simpa using hPP.2
      exact (negEdge3_not_posEdge3 (g.2 0) (g.2 1) hNeg1) hPP2
    · have hNN1 : negEdge3 (g.1 0) (g.1 1) := by simpa using hNN.1
      exact (posEdge3_not_negEdge3 (g.1 0) (g.1 1) hPos0) hNN1
  · have hs1 : Equiv.Perm.sign g.2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g.2) with hs1 | hs1
      · exact hs1
      · exact False.elim (hSignNe (by simpa [hs0, hs1]))
    have hNeg0 :
        negEdge3 (g.1 (0 : Fin 3)) (g.1 (1 : Fin 3)) := by
      exact (posEdge3_iff_negEdge3_image_of_sign_eq_negOne g.1 hs0 0 1).1
        (by simp [posEdge3, cycle123, Equiv.swap_apply_def])
    have hPos1 :
        posEdge3 (g.2 (0 : Fin 3)) (g.2 (1 : Fin 3)) := by
      exact ((preservesPosEdge3_iff_sign_eq_one g.2).2 hs1 0 1).1
        (by simp [posEdge3, cycle123, Equiv.swap_apply_def])
    have hMoved' :
        coupledPhaseRel (g.1 0, g.1 1) (g.2 0, g.2 1) := by
      simpa [ePos, blockEdgeAction] using hMoved
    rcases hMoved' with hPP | hNN
    · have hPP1 : posEdge3 (g.1 0) (g.1 1) := by simpa using hPP.1
      exact (negEdge3_not_posEdge3 (g.1 0) (g.1 1) hNeg0) hPP1
    · have hNN2 : negEdge3 (g.2 0) (g.2 1) := by simpa using hNN.2
      exact (posEdge3_not_negEdge3 (g.2 0) (g.2 1) hPos1) hNN2

theorem preservesCoupledPhase_iff_sign_eq
    (g : Perm3 × Perm3) :
    preservesCoupledPhase g ↔ Equiv.Perm.sign g.1 = Equiv.Perm.sign g.2 := by
  constructor
  · intro hPres
    by_contra hNe
    exact not_preservesCoupledPhase_of_sign_ne g hNe hPres
  · exact preservesCoupledPhase_of_sign_eq g

/-- Stabilizer set of the literal coupled phase relation. -/
def coupledPhaseStabilizer : Set (Perm3 × Perm3) :=
  {g | preservesCoupledPhase g}

theorem coupledPhaseStabilizer_eq_equalSign :
    coupledPhaseStabilizer =
      {g : Perm3 × Perm3 | Equiv.Perm.sign g.1 = Equiv.Perm.sign g.2} := by
  ext g
  simp [coupledPhaseStabilizer, preservesCoupledPhase_iff_sign_eq]

end S3xS3ParityPhase
end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2.Q2
import PermGroupBoolean.Q2nono.StructuralComposition_Product
import Mathlib.GroupTheory.GroupAction.Transitive

open PermGroupBoolean
open BoolSeq

namespace BooleanQ2
namespace ProductDirectFPF

open StructuralProduct

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

variable {m n : ℕ}

@[simp] theorem rightAct_one_seq (σ : Perm m) :
    (BoolSeq.one : BoolSeq m).rightAct σ = BoolSeq.one := by
  funext i
  simp [BoolSeq.rightAct, BoolSeq.one]

@[simp] theorem complement_rightAct (x : BoolSeq m) (σ : Perm m) :
    (x.rightAct σ).complement = (x.complement).rightAct σ := by
  funext i
  simp [BoolSeq.rightAct, BoolSeq.complement]

theorem one_ne_zero [NeZero m] : (BoolSeq.one : BoolSeq m) ≠ BoolSeq.zero := by
  intro h
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hi := congrFun h i0
  simp [BoolSeq.one, BoolSeq.zero] at hi

theorem complement_ne_self [NeZero m] (x : BoolSeq m) : x.complement ≠ x := by
  intro h
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hi := congrFun h i0
  cases hxi : x i0 <;> simp [BoolSeq.complement, hxi] at hi

theorem complement_eq_zero_iff (x : BoolSeq m) :
    x.complement = BoolSeq.zero ↔ x = BoolSeq.one := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases hxi : x i <;> simp [BoolSeq.complement, BoolSeq.zero, BoolSeq.one, hxi] at hi ⊢
  · intro h
    subst h
    funext i
    simp [BoolSeq.complement, BoolSeq.zero, BoolSeq.one]

/-- If `Sym f` is transitive on coordinates, then `f 0^n` is a constant string:
either `0^n` or `1^n`. -/
theorem image_zero_eq_zero_or_one
    (f : BoolSeq m → BoolSeq m)
    [NeZero m]
    [MulAction.IsPretransitive (Sym f) (Fin m)] :
    f BoolSeq.zero = BoolSeq.zero ∨ f BoolSeq.zero = BoolSeq.one := by
  let z : BoolSeq m := f BoolSeq.zero
  have hz_fixed : ∀ g : Sym f, z = z.rightAct (g : Perm m) := by
    intro g
    have hg := g.property BoolSeq.zero
    simpa [z, BoolSeq.rightAct, BoolSeq.zero] using hg
  have hconst : ∀ i j : Fin m, z i = z j := by
    intro i j
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (M := Sym f) i j
    have hi : z i = z ((g : Perm m) i) := congrFun (hz_fixed g) i
    have hgj : ((g : Perm m) i) = j := by simpa using hg
    calc
      z i = z ((g : Perm m) i) := hi
      _ = z j := by rw [hgj]
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  cases hz0 : z i0 with
  | false =>
      left
      funext i
      have hi : z i = z i0 := hconst i i0
      rw [hz0] at hi
      simpa [z, BoolSeq.zero] using hi
  | true =>
      right
      funext i
      have hi : z i = z i0 := hconst i i0
      rw [hz0] at hi
      simpa [z, BoolSeq.one] using hi

/-- Two-block direct-FPF compiler map.

Mechanisms:
1. `x = 0` goes to a dedicated left-block marker (`leftBlockIndicator`) as a
   prefix zero-fibre guard.
2. One-active-block leaf rows:
   * `rightPart x = 0` (and `x ≠ 0`): apply `fG` on the active left block.
   * `leftPart x = 0` (and `rightPart x ≠ 0`): apply `fH` on the active right block.
3. Otherwise use complement background on the right block. -/
def productDirectFPF
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n) :
    BoolSeq (m + n) → BoolSeq (m + n) := fun x =>
  if x = BoolSeq.zero then
    leftBlockIndicator m n
  else if rightPart x = BoolSeq.zero then
    joinSeq (fG (leftPart x)) BoolSeq.one
  else if leftPart x = BoolSeq.zero then
    joinSeq BoolSeq.zero (fH (rightPart x))
  else
    joinSeq (fG (leftPart x)) ((rightPart x).complement)

@[simp] theorem productDirectFPF_zero
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n) :
    productDirectFPF fG fH BoolSeq.zero = leftBlockIndicator m n := by
  simp [productDirectFPF]

theorem productDirectFPF_of_right_zero
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n)
    {x : BoolSeq (m + n)} (hx0 : x ≠ BoolSeq.zero)
    (hR0 : rightPart x = BoolSeq.zero) :
    productDirectFPF fG fH x = joinSeq (fG (leftPart x)) BoolSeq.one := by
  simp [productDirectFPF, hx0, hR0]

theorem productDirectFPF_of_left_zero
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n)
    {x : BoolSeq (m + n)} (hx0 : x ≠ BoolSeq.zero)
    (hR0 : rightPart x ≠ BoolSeq.zero)
    (hL0 : leftPart x = BoolSeq.zero) :
    productDirectFPF fG fH x = joinSeq BoolSeq.zero (fH (rightPart x)) := by
  simp [productDirectFPF, hx0, hR0, hL0]

theorem productDirectFPF_of_background
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n)
    {x : BoolSeq (m + n)} (hx0 : x ≠ BoolSeq.zero)
    (hR0 : rightPart x ≠ BoolSeq.zero)
    (hL0 : leftPart x ≠ BoolSeq.zero) :
    productDirectFPF fG fH x = joinSeq (fG (leftPart x)) ((rightPart x).complement) := by
  simp [productDirectFPF, hx0, hR0, hL0]

theorem fixedPointFree_productDirectFPF
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (_hfpfG : FixedPointFree fG) (hfpfH : FixedPointFree fH) :
    FixedPointFree (productDirectFPF fG fH) := by
  intro x hx
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    have hmarker_ne_zero : leftBlockIndicator m n ≠ BoolSeq.zero :=
      leftBlockIndicator_ne_zero_of_nonzero_left (m := m) (n := n) (one_ne_zero (m := m))
    exact hmarker_ne_zero (by simpa [productDirectFPF] using hx)
  · by_cases hR0 : rightPart x = BoolSeq.zero
    · have hright := congrArg rightPart hx
      have hone : (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
        simpa [productDirectFPF, hx0, hR0] using hright
      exact one_ne_zero (m := n) hone
    · by_cases hL0 : leftPart x = BoolSeq.zero
      · have hright := congrArg rightPart hx
        have hfixR : fH (rightPart x) = rightPart x := by
          simpa [productDirectFPF, hx0, hR0, hL0] using hright
        exact (hfpfH (rightPart x)) hfixR
      · have hright := congrArg rightPart hx
        have hcomp : (rightPart x).complement = rightPart x := by
          simpa [productDirectFPF, hx0, hR0, hL0] using hright
        exact complement_ne_self (m := n) (rightPart x) hcomp

theorem blockDiagPerm_mem_Sym_productDirectFPF
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    {σ : Perm m} {τ : Perm n}
    (hσ : σ ∈ Sym fG) (hτ : τ ∈ Sym fH) :
    blockDiagPerm σ τ ∈ Sym (productDirectFPF fG fH) := by
  intro x
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simp [productDirectFPF, leftBlockIndicator_rightAct_blockDiag]
  · by_cases hR0 : rightPart x = BoolSeq.zero
    · have hxρ0 : x.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
        intro hzero
        exact hx0 ((rightAct_eq_zero_iff x (blockDiagPerm σ τ)).mp hzero)
      have hRρ0 : rightPart (x.rightAct (blockDiagPerm σ τ)) = BoolSeq.zero := by
        simpa [rightPart_rightAct_blockDiag, hR0, rightAct_zero_perm]
      rw [productDirectFPF_of_right_zero fG fH hxρ0 hRρ0,
        productDirectFPF_of_right_zero fG fH hx0 hR0]
      rw [leftPart_rightAct_blockDiag, hσ (leftPart x), joinSeq_rightAct_blockDiag,
        rightAct_one_seq]
    · by_cases hL0 : leftPart x = BoolSeq.zero
      · have hxρ0 : x.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
          intro hzero
          exact hx0 ((rightAct_eq_zero_iff x (blockDiagPerm σ τ)).mp hzero)
        have hRρ0 : rightPart (x.rightAct (blockDiagPerm σ τ)) ≠ BoolSeq.zero := by
          intro hzero
          apply hR0
          exact (rightAct_eq_zero_iff (rightPart x) τ).mp
            (by simpa [rightPart_rightAct_blockDiag] using hzero)
        have hLρ0 : leftPart (x.rightAct (blockDiagPerm σ τ)) = BoolSeq.zero := by
          simpa [leftPart_rightAct_blockDiag, hL0, rightAct_zero_perm]
        rw [productDirectFPF_of_left_zero fG fH hxρ0 hRρ0 hLρ0,
          productDirectFPF_of_left_zero fG fH hx0 hR0 hL0]
        rw [rightPart_rightAct_blockDiag, hτ (rightPart x), joinSeq_rightAct_blockDiag,
          rightAct_zero_perm]
      · have hxρ0 : x.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
          intro hzero
          exact hx0 ((rightAct_eq_zero_iff x (blockDiagPerm σ τ)).mp hzero)
        have hRρ0 : rightPart (x.rightAct (blockDiagPerm σ τ)) ≠ BoolSeq.zero := by
          intro hzero
          apply hR0
          exact (rightAct_eq_zero_iff (rightPart x) τ).mp
            (by simpa [rightPart_rightAct_blockDiag] using hzero)
        have hLρ0 : leftPart (x.rightAct (blockDiagPerm σ τ)) ≠ BoolSeq.zero := by
          intro hzero
          apply hL0
          exact (rightAct_eq_zero_iff (leftPart x) σ).mp
            (by simpa [leftPart_rightAct_blockDiag] using hzero)
        rw [productDirectFPF_of_background fG fH hxρ0 hRρ0 hLρ0,
          productDirectFPF_of_background fG fH hx0 hR0 hL0]
        rw [leftPart_rightAct_blockDiag, rightPart_rightAct_blockDiag, hσ (leftPart x),
          joinSeq_rightAct_blockDiag, complement_rightAct]

theorem blockDiag_le_Sym_productDirectFPF
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n} :
    (Sym fG).blockDiag (Sym fH) ≤ Sym (productDirectFPF fG fH) := by
  intro ρ hρ
  rw [mem_blockDiag_iff (G := Sym fG) (H := Sym fH)] at hρ
  rcases hρ with ⟨σ, hσ, τ, hτ, rfl⟩
  exact blockDiagPerm_mem_Sym_productDirectFPF hσ hτ

theorem left_mem_Sym_of_blockDiag_mem_Sym_productDirectFPF
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    [NeZero m] [MulAction.IsPretransitive (Sym fG) (Fin m)]
    {σ : Perm m} {τ : Perm n}
    (hρ : blockDiagPerm σ τ ∈ Sym (productDirectFPF fG fH)) :
    σ ∈ Sym fG := by
  intro xL
  by_cases hxL0 : xL = BoolSeq.zero
  · subst hxL0
    rcases image_zero_eq_zero_or_one (f := fG) with h0 | h1
    · simp [BoolSeq.rightAct, BoolSeq.zero, h0]
    · simp [BoolSeq.rightAct, BoolSeq.zero, h1, rightAct_one_seq]
  · let y : BoolSeq (m + n) := joinSeq xL BoolSeq.zero
    have hy0 : y ≠ BoolSeq.zero := by
      exact joinSeq_ne_zero_of_left_ne_zero (n := n) hxL0
    have hyR0 : rightPart y = BoolSeq.zero := by simp [y]
    have hyρ0 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
      intro hzero
      exact hy0 ((rightAct_eq_zero_iff y (blockDiagPerm σ τ)).mp hzero)
    have hyρR0 : rightPart (y.rightAct (blockDiagPerm σ τ)) = BoolSeq.zero := by
      simpa [y, rightPart_rightAct_blockDiag, rightAct_zero_perm]
    have hcomm := hρ y
    rw [productDirectFPF_of_right_zero fG fH hyρ0 hyρR0,
      productDirectFPF_of_right_zero fG fH hy0 hyR0] at hcomm
    have hleft := congrArg leftPart hcomm
    simpa [y, leftPart_rightAct_blockDiag] using hleft

theorem right_mem_Sym_of_blockDiag_mem_Sym_productDirectFPF
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    [NeZero n] [MulAction.IsPretransitive (Sym fH) (Fin n)]
    {σ : Perm m} {τ : Perm n}
    (hρ : blockDiagPerm σ τ ∈ Sym (productDirectFPF fG fH)) :
    τ ∈ Sym fH := by
  intro xR
  by_cases hxR0 : xR = BoolSeq.zero
  · subst hxR0
    rcases image_zero_eq_zero_or_one (f := fH) with h0 | h1
    · simp [BoolSeq.rightAct, BoolSeq.zero, h0]
    · simp [BoolSeq.rightAct, BoolSeq.zero, h1, rightAct_one_seq]
  · let y : BoolSeq (m + n) := joinSeq BoolSeq.zero xR
    have hy0 : y ≠ BoolSeq.zero := by
      exact joinSeq_ne_zero_of_right_ne_zero (m := m) hxR0
    have hyR0 : rightPart y ≠ BoolSeq.zero := by simpa [y] using hxR0
    have hyL0 : leftPart y = BoolSeq.zero := by simp [y]
    have hyρ0 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
      intro hzero
      exact hy0 ((rightAct_eq_zero_iff y (blockDiagPerm σ τ)).mp hzero)
    have hyρR0 : rightPart (y.rightAct (blockDiagPerm σ τ)) ≠ BoolSeq.zero := by
      intro hzero
      apply hyR0
      exact (rightAct_eq_zero_iff (rightPart y) τ).mp
        (by simpa [rightPart_rightAct_blockDiag] using hzero)
    have hyρL0 : leftPart (y.rightAct (blockDiagPerm σ τ)) = BoolSeq.zero := by
      simpa [y, leftPart_rightAct_blockDiag, rightAct_zero_perm]
    have hcomm := hρ y
    rw [productDirectFPF_of_left_zero fG fH hyρ0 hyρR0 hyρL0,
      productDirectFPF_of_left_zero fG fH hy0 hyR0 hyL0] at hcomm
    have hright := congrArg rightPart hcomm
    simpa [y, rightPart_rightAct_blockDiag] using hright

theorem Sym_le_blockDiag_productDirectFPF
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    [NeZero m] [NeZero n]
    [MulAction.IsPretransitive (Sym fG) (Fin m)]
    [MulAction.IsPretransitive (Sym fH) (Fin n)] :
    Sym (productDirectFPF fG fH) ≤ (Sym fG).blockDiag (Sym fH) := by
  intro ρ hρ
  have hmarker : (leftBlockIndicator m n).rightAct ρ = leftBlockIndicator m n := by
    have hzero := hρ BoolSeq.zero
    simpa [productDirectFPF] using hzero.symm
  rcases exists_blockDiagPerm_of_leftBlockIndicator_fixed
      (m := m) (n := n) hmarker with ⟨σ, τ, hρbd⟩
  have hρbdSym : blockDiagPerm σ τ ∈ Sym (productDirectFPF fG fH) := by
    simpa [hρbd] using hρ
  have hσSym : σ ∈ Sym fG :=
    left_mem_Sym_of_blockDiag_mem_Sym_productDirectFPF
      (fG := fG) (fH := fH) hρbdSym
  have hτSym : τ ∈ Sym fH :=
    right_mem_Sym_of_blockDiag_mem_Sym_productDirectFPF
      (fG := fG) (fH := fH) hρbdSym
  rw [mem_blockDiag_iff (G := Sym fG) (H := Sym fH)]
  exact ⟨σ, hσSym, τ, hτSym, hρbd⟩

theorem Sym_productDirectFPF_eq_blockDiag
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    [NeZero m] [NeZero n]
    [MulAction.IsPretransitive (Sym fG) (Fin m)]
    [MulAction.IsPretransitive (Sym fH) (Fin n)] :
    Sym (productDirectFPF fG fH) = (Sym fG).blockDiag (Sym fH) := by
  apply le_antisymm
  · exact Sym_le_blockDiag_productDirectFPF (fG := fG) (fH := fH)
  · exact blockDiag_le_Sym_productDirectFPF (fG := fG) (fH := fH)

/-- Final two-block direct-FPF compiler theorem. -/
theorem twoBlock_productDirectFPF_spec
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hTransG : MulAction.IsPretransitive (Sym fG) (Fin m))
    (hTransH : MulAction.IsPretransitive (Sym fH) (Fin n))
    (hfpfG : FixedPointFree fG)
    (hfpfH : FixedPointFree fH) :
    FixedPointFree (productDirectFPF fG fH) ∧
      Sym (productDirectFPF fG fH) = (Sym fG).blockDiag (Sym fH) := by
  letI := hTransG
  letI := hTransH
  exact ⟨
    fixedPointFree_productDirectFPF (fG := fG) (fH := fH) hfpfG hfpfH,
    Sym_productDirectFPF_eq_blockDiag (fG := fG) (fH := fH)
  ⟩

/-- Existential compiler packaging. -/
theorem twoBlock_productDirectFPF_compiler
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hTransG : MulAction.IsPretransitive (Sym fG) (Fin m))
    (hTransH : MulAction.IsPretransitive (Sym fH) (Fin n))
    (hfpfG : FixedPointFree fG)
    (hfpfH : FixedPointFree fH) :
    ∃ F : BoolSeq (m + n) → BoolSeq (m + n),
      FixedPointFree F ∧
      Sym F = (Sym fG).blockDiag (Sym fH) := by
  refine ⟨productDirectFPF fG fH, ?_⟩
  exact twoBlock_productDirectFPF_spec
    (fG := fG) (fH := fH) hTransG hTransH hfpfG hfpfH

/-- Explicit endpoint-swap hypothesis for direct-FPF compilers. -/
def EndpointSwap (f : BoolSeq m → BoolSeq m) : Prop :=
  f BoolSeq.zero = BoolSeq.one ∧ f BoolSeq.one = BoolSeq.zero

theorem rightAct_eq_one_iff (x : BoolSeq m) (σ : Perm m) :
    x.rightAct σ = BoolSeq.one ↔ x = BoolSeq.one := by
  constructor
  · intro h
    ext i
    have hi := congrFun h (σ⁻¹ i)
    simpa [BoolSeq.rightAct, BoolSeq.one] using hi
  · intro h
    subst h
    exact rightAct_one_seq σ

/-- Endpoint-preserving wrapper around `productDirectFPF`.

It swaps `0^n` and `1^n` explicitly, then delegates all other rows to the
original exact-product compiler. -/
def productDirectFPFEndpointSwap
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n) :
    BoolSeq (m + n) → BoolSeq (m + n) := fun x =>
  if x = BoolSeq.zero then
    BoolSeq.one
  else if x = BoolSeq.one then
    BoolSeq.zero
  else
    productDirectFPF fG fH x

@[simp] theorem productDirectFPFEndpointSwap_zero
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n) :
    productDirectFPFEndpointSwap fG fH BoolSeq.zero = BoolSeq.one := by
  simp [productDirectFPFEndpointSwap]

@[simp] theorem productDirectFPFEndpointSwap_one
    [NeZero m]
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n) :
    productDirectFPFEndpointSwap fG fH BoolSeq.one = BoolSeq.zero := by
  have h10 : (BoolSeq.one : BoolSeq (m + n)) ≠ BoolSeq.zero := by
    exact one_ne_zero (m := m + n)
  simp [productDirectFPFEndpointSwap, h10]

theorem productDirectFPFEndpointSwap_of_nonendpoint
    (fG : BoolSeq m → BoolSeq m) (fH : BoolSeq n → BoolSeq n)
    {x : BoolSeq (m + n)}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    productDirectFPFEndpointSwap fG fH x = productDirectFPF fG fH x := by
  simp [productDirectFPFEndpointSwap, hx0, hx1]

def rightBlockIndicator (m n : ℕ) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n) BoolSeq.zero BoolSeq.one

@[simp] theorem rightBlockIndicator_castAdd (i : Fin m) :
    rightBlockIndicator m n (Fin.castAdd n i) = false := by
  simp [rightBlockIndicator, BoolSeq.zero]

@[simp] theorem rightBlockIndicator_natAdd (j : Fin n) :
    rightBlockIndicator m n (Fin.natAdd m j) = true := by
  simp [rightBlockIndicator, BoolSeq.one]

@[simp] theorem rightBlockIndicator_rightAct_blockDiag
    {σ : Perm m} {τ : Perm n} :
    (rightBlockIndicator m n).rightAct (blockDiagPerm σ τ) =
      rightBlockIndicator m n := by
  rw [rightBlockIndicator, joinSeq_rightAct_blockDiag, rightAct_zero_perm, rightAct_one_seq]

theorem rightBlockIndicator_ne_zero [NeZero n] :
    rightBlockIndicator m n ≠ BoolSeq.zero := by
  exact joinSeq_ne_zero_of_right_ne_zero (m := m) (hxR := one_ne_zero (m := n))

theorem rightBlockIndicator_ne_one [NeZero m] :
    rightBlockIndicator m n ≠ BoolSeq.one := by
  intro h
  have hleft := congrArg leftPart h
  exact one_ne_zero (m := m) (by simpa [rightBlockIndicator] using hleft.symm)

theorem exists_blockDiagPerm_of_leftPart_rightBlockIndicator_rightAct_eq_zero
    {ρ : Perm (m + n)}
    (hρ : leftPart ((rightBlockIndicator m n).rightAct ρ) = BoolSeq.zero) :
    ∃ σ : Perm m, ∃ τ : Perm n, ρ = blockDiagPerm σ τ := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv (m := m) (n := n)
  let ρs : Equiv.Perm (Fin m ⊕ Fin n) := e.permCongrHom.symm ρ
  have hmaps : Set.MapsTo ρs (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have hfalse : rightBlockIndicator m n (ρ (Fin.castAdd n i)) = false := by
      have hi := congrFun hρ i
      simpa [rightBlockIndicator, BoolSeq.rightAct, leftPart] using hi
    cases hs : e.symm (ρ (Fin.castAdd n i)) with
    | inl j =>
        refine ⟨j, ?_⟩
        change Sum.inl j = e.symm (ρ (e (Sum.inl i)))
        rw [show e (Sum.inl i) = Fin.castAdd n i by simp [e]]
        simpa [hs]
    | inr j =>
        have hcoord : ρ (Fin.castAdd n i) = Fin.natAdd m j := by
          simpa [e] using congrArg e hs
        rw [hcoord] at hfalse
        have hbad : (true : Bool) = false := by
          simpa [rightBlockIndicator, BoolSeq.one] using hfalse
        cases hbad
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

theorem exists_blockDiagPerm_of_rightPart_rightBlockIndicator_rightAct_eq_one
    {ρ : Perm (m + n)}
    (hρ : rightPart ((rightBlockIndicator m n).rightAct ρ) = BoolSeq.one) :
    ∃ σ : Perm m, ∃ τ : Perm n, ρ = blockDiagPerm σ τ := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv (m := m) (n := n)
  let ρs : Equiv.Perm (Fin m ⊕ Fin n) := e.permCongrHom.symm ρ
  have hmapsInr : Set.MapsTo ρs (Set.range Sum.inr) (Set.range Sum.inr) := by
    rintro _ ⟨j, rfl⟩
    have htrue : rightBlockIndicator m n (ρ (Fin.natAdd m j)) = true := by
      have hj := congrFun hρ j
      simpa [rightBlockIndicator, BoolSeq.rightAct, rightPart] using hj
    cases hs : e.symm (ρ (Fin.natAdd m j)) with
    | inl i =>
        have hcoord : ρ (Fin.natAdd m j) = Fin.castAdd n i := by
          simpa [e] using congrArg e hs
        rw [hcoord] at htrue
        have hbad : false = (true : Bool) := by
          simpa [rightBlockIndicator, BoolSeq.zero] using htrue
        cases hbad
    | inr j' =>
        refine ⟨j', ?_⟩
        change Sum.inr j' = e.symm (ρ (e (Sum.inr j)))
        rw [show e (Sum.inr j) = Fin.natAdd m j by simp [e]]
        simpa [hs]
  have hmapsInl : Set.MapsTo ρs (Set.range Sum.inl) (Set.range Sum.inl) := by
    exact (Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr ρs).mpr hmapsInr
  have hrange : ρs ∈ (Equiv.Perm.sumCongrHom (Fin m) (Fin n)).range :=
    Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmapsInl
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

theorem endpointSwap_productDirectFPFEndpointSwap
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n} :
    EndpointSwap (productDirectFPFEndpointSwap fG fH) := by
  refine ⟨productDirectFPFEndpointSwap_zero fG fH,
    productDirectFPFEndpointSwap_one (m := m) (n := n) fG fH⟩

theorem fixedPointFree_productDirectFPFEndpointSwap
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hfpfG : FixedPointFree fG) (hfpfH : FixedPointFree fH) :
    FixedPointFree (productDirectFPFEndpointSwap fG fH) := by
  intro x hx
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    exact one_ne_zero (m := m + n) (by simpa [productDirectFPFEndpointSwap] using hx)
  · by_cases hx1 : x = BoolSeq.one
    · subst hx1
      exact one_ne_zero (m := m + n) (by simpa [productDirectFPFEndpointSwap] using hx.symm)
    · have hOld : productDirectFPF fG fH x = x := by
        simpa [productDirectFPFEndpointSwap, hx0, hx1] using hx
      exact fixedPointFree_productDirectFPF (fG := fG) (fH := fH) hfpfG hfpfH x hOld

theorem blockDiagPerm_mem_Sym_productDirectFPFEndpointSwap
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    {σ : Perm m} {τ : Perm n}
    (hσ : σ ∈ Sym fG) (hτ : τ ∈ Sym fH) :
    blockDiagPerm σ τ ∈ Sym (productDirectFPFEndpointSwap fG fH) := by
  intro x
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simp [productDirectFPFEndpointSwap]
  · by_cases hx1 : x = BoolSeq.one
    · subst hx1
      simp [productDirectFPFEndpointSwap, one_ne_zero (m := m + n)]
    · have hxρ0 : x.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
        intro hzero
        exact hx0 ((rightAct_eq_zero_iff x (blockDiagPerm σ τ)).mp hzero)
      have hxρ1 : x.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.one := by
        intro hone
        exact hx1 ((rightAct_eq_one_iff x (blockDiagPerm σ τ)).mp hone)
      have hOld := blockDiagPerm_mem_Sym_productDirectFPF
        (fG := fG) (fH := fH) hσ hτ x
      simpa [productDirectFPFEndpointSwap, hx0, hx1, hxρ0, hxρ1] using hOld

theorem blockDiag_le_Sym_productDirectFPFEndpointSwap
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n} :
    (Sym fG).blockDiag (Sym fH) ≤ Sym (productDirectFPFEndpointSwap fG fH) := by
  intro ρ hρ
  rw [mem_blockDiag_iff (G := Sym fG) (H := Sym fH)] at hρ
  rcases hρ with ⟨σ, hσ, τ, hτ, rfl⟩
  exact blockDiagPerm_mem_Sym_productDirectFPFEndpointSwap hσ hτ

theorem productDirectFPFEndpointSwap_rightBlockIndicator
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hH1 : fH BoolSeq.one = BoolSeq.zero) :
    productDirectFPFEndpointSwap fG fH (rightBlockIndicator m n) = BoolSeq.zero := by
  have hR0 : rightPart (rightBlockIndicator m n) ≠ BoolSeq.zero := by
    simpa [rightBlockIndicator] using (one_ne_zero (m := n))
  have h0 : rightBlockIndicator m n ≠ BoolSeq.zero := rightBlockIndicator_ne_zero (m := m) (n := n)
  have h1 : rightBlockIndicator m n ≠ BoolSeq.one := rightBlockIndicator_ne_one (m := m) (n := n)
  rw [productDirectFPFEndpointSwap_of_nonendpoint fG fH h0 h1]
  rw [productDirectFPF_of_left_zero fG fH h0 hR0 (by simp [rightBlockIndicator])]
  ext i
  cases i using Fin.addCases <;> simp [rightBlockIndicator, joinSeq, BoolSeq.zero, hH1]

theorem left_mem_Sym_of_blockDiag_mem_Sym_productDirectFPFEndpointSwap
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    [NeZero n]
    {σ : Perm m} {τ : Perm n}
    (hG0 : fG BoolSeq.zero = BoolSeq.one)
    (hρ : blockDiagPerm σ τ ∈ Sym (productDirectFPFEndpointSwap fG fH)) :
    σ ∈ Sym fG := by
  intro xL
  by_cases hxL0 : xL = BoolSeq.zero
  · subst hxL0
    simp [hG0, BoolSeq.rightAct, BoolSeq.zero, rightAct_one_seq]
  · let y : BoolSeq (m + n) := joinSeq xL BoolSeq.zero
    have hy0 : y ≠ BoolSeq.zero := by
      exact joinSeq_ne_zero_of_left_ne_zero (n := n) hxL0
    have hy1 : y ≠ BoolSeq.one := by
      intro hy1
      have hright := congrArg rightPart hy1
      exact one_ne_zero (m := n) (by simpa [y] using hright.symm)
    have hyR0 : rightPart y = BoolSeq.zero := by simp [y]
    have hyρ0 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
      intro hzero
      exact hy0 ((rightAct_eq_zero_iff y (blockDiagPerm σ τ)).mp hzero)
    have hyρ1 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.one := by
      intro hone
      exact hy1 ((rightAct_eq_one_iff y (blockDiagPerm σ τ)).mp hone)
    have hyρR0 : rightPart (y.rightAct (blockDiagPerm σ τ)) = BoolSeq.zero := by
      simpa [y, rightPart_rightAct_blockDiag, rightAct_zero_perm]
    have hcomm := hρ y
    rw [productDirectFPFEndpointSwap_of_nonendpoint fG fH hyρ0 hyρ1,
      productDirectFPFEndpointSwap_of_nonendpoint fG fH hy0 hy1] at hcomm
    rw [productDirectFPF_of_right_zero fG fH hyρ0 hyρR0,
      productDirectFPF_of_right_zero fG fH hy0 hyR0] at hcomm
    have hleft := congrArg leftPart hcomm
    simpa [y, leftPart_rightAct_blockDiag] using hleft

theorem right_mem_Sym_of_blockDiag_mem_Sym_productDirectFPFEndpointSwap
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    [NeZero m]
    {σ : Perm m} {τ : Perm n}
    (hH0 : fH BoolSeq.zero = BoolSeq.one)
    (hH1 : fH BoolSeq.one = BoolSeq.zero)
    (hρ : blockDiagPerm σ τ ∈ Sym (productDirectFPFEndpointSwap fG fH)) :
    τ ∈ Sym fH := by
  intro xR
  by_cases hxR0 : xR = BoolSeq.zero
  · subst hxR0
    simp [hH0, BoolSeq.rightAct, BoolSeq.zero, rightAct_one_seq]
  · by_cases hxR1 : xR = BoolSeq.one
    · subst hxR1
      simp [hH1, BoolSeq.rightAct, BoolSeq.zero, rightAct_one_seq]
    · let y : BoolSeq (m + n) := joinSeq BoolSeq.zero xR
      have hy0 : y ≠ BoolSeq.zero := by
        exact joinSeq_ne_zero_of_right_ne_zero (m := m) hxR0
      have hy1 : y ≠ BoolSeq.one := by
        intro hy1
        have hleft := congrArg leftPart hy1
        exact one_ne_zero (m := m) (by simpa [y] using hleft.symm)
      have hyR0 : rightPart y ≠ BoolSeq.zero := by simpa [y] using hxR0
      have hyL0 : leftPart y = BoolSeq.zero := by simp [y]
      have hyρ0 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.zero := by
        intro hzero
        exact hy0 ((rightAct_eq_zero_iff y (blockDiagPerm σ τ)).mp hzero)
      have hyρ1 : y.rightAct (blockDiagPerm σ τ) ≠ BoolSeq.one := by
        intro hone
        exact hy1 ((rightAct_eq_one_iff y (blockDiagPerm σ τ)).mp hone)
      have hyρR0 : rightPart (y.rightAct (blockDiagPerm σ τ)) ≠ BoolSeq.zero := by
        intro hzero
        apply hyR0
        exact (rightAct_eq_zero_iff (rightPart y) τ).mp
          (by simpa [rightPart_rightAct_blockDiag] using hzero)
      have hyρL0 : leftPart (y.rightAct (blockDiagPerm σ τ)) = BoolSeq.zero := by
        simpa [y, leftPart_rightAct_blockDiag, rightAct_zero_perm]
      have hcomm := hρ y
      rw [productDirectFPFEndpointSwap_of_nonendpoint fG fH hyρ0 hyρ1,
        productDirectFPFEndpointSwap_of_nonendpoint fG fH hy0 hy1] at hcomm
      rw [productDirectFPF_of_left_zero fG fH hyρ0 hyρR0 hyρL0,
        productDirectFPF_of_left_zero fG fH hy0 hyR0 hyL0] at hcomm
      have hright := congrArg rightPart hcomm
      simpa [y, rightPart_rightAct_blockDiag] using hright

theorem Sym_le_blockDiag_productDirectFPFEndpointSwap
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    [NeZero m] [NeZero n]
    (hSwapG : EndpointSwap fG)
    (hSwapH : EndpointSwap fH) :
    Sym (productDirectFPFEndpointSwap fG fH) ≤ (Sym fG).blockDiag (Sym fH) := by
  intro ρ hρ
  have hRightZero :
      productDirectFPFEndpointSwap fG fH ((rightBlockIndicator m n).rightAct ρ) =
        BoolSeq.zero := by
    have hcomm := hρ (rightBlockIndicator m n)
    simpa [productDirectFPFEndpointSwap_rightBlockIndicator
      (m := m) (n := n) (fG := fG) (fH := fH) hSwapH.2, BoolSeq.rightAct, BoolSeq.zero] using hcomm
  by_cases hLeftZero : leftPart ((rightBlockIndicator m n).rightAct ρ) = BoolSeq.zero
  · rcases exists_blockDiagPerm_of_leftPart_rightBlockIndicator_rightAct_eq_zero
      (m := m) (n := n) hLeftZero with ⟨σ, τ, hρbd⟩
    have hρbdSym : blockDiagPerm σ τ ∈ Sym (productDirectFPFEndpointSwap fG fH) := by
      simpa [hρbd] using hρ
    have hσSym : σ ∈ Sym fG :=
      left_mem_Sym_of_blockDiag_mem_Sym_productDirectFPFEndpointSwap
        (fG := fG) (fH := fH) hSwapG.1 hρbdSym
    have hτSym : τ ∈ Sym fH :=
      right_mem_Sym_of_blockDiag_mem_Sym_productDirectFPFEndpointSwap
        (fG := fG) (fH := fH) hSwapH.1 hSwapH.2 hρbdSym
    rw [mem_blockDiag_iff (G := Sym fG) (H := Sym fH)]
    exact ⟨σ, hσSym, τ, hτSym, hρbd⟩
  · have hRightPartNonzero :
        rightPart ((rightBlockIndicator m n).rightAct ρ) ≠ BoolSeq.zero := by
      intro hR0
      have hOrbit0 : ((rightBlockIndicator m n).rightAct ρ) ≠ BoolSeq.zero := by
        intro hzero
        exact rightBlockIndicator_ne_zero (m := m) (n := n)
          ((rightAct_eq_zero_iff (rightBlockIndicator m n) ρ).mp hzero)
      have hOrbit1 : ((rightBlockIndicator m n).rightAct ρ) ≠ BoolSeq.one := by
        intro hone
        exact rightBlockIndicator_ne_one (m := m) (n := n)
          ((rightAct_eq_one_iff (rightBlockIndicator m n) ρ).mp hone)
      rw [productDirectFPFEndpointSwap_of_nonendpoint fG fH hOrbit0 hOrbit1,
        productDirectFPF_of_right_zero fG fH hOrbit0 hR0] at hRightZero
      have hright := congrArg rightPart hRightZero
      exact one_ne_zero (m := n) (by simpa using hright)
    have hRightPartOne :
        rightPart ((rightBlockIndicator m n).rightAct ρ) = BoolSeq.one := by
      have hOrbit0 : ((rightBlockIndicator m n).rightAct ρ) ≠ BoolSeq.zero := by
        intro hzero
        exact rightBlockIndicator_ne_zero (m := m) (n := n)
          ((rightAct_eq_zero_iff (rightBlockIndicator m n) ρ).mp hzero)
      have hOrbit1 : ((rightBlockIndicator m n).rightAct ρ) ≠ BoolSeq.one := by
        intro hone
        exact rightBlockIndicator_ne_one (m := m) (n := n)
          ((rightAct_eq_one_iff (rightBlockIndicator m n) ρ).mp hone)
      rw [productDirectFPFEndpointSwap_of_nonendpoint fG fH hOrbit0 hOrbit1] at hRightZero
      have hBg :
          productDirectFPF fG fH ((rightBlockIndicator m n).rightAct ρ) = BoolSeq.zero := hRightZero
      have hBgLeftNonzero :
          leftPart ((rightBlockIndicator m n).rightAct ρ) ≠ BoolSeq.zero := hLeftZero
      rw [productDirectFPF_of_background fG fH hOrbit0 hRightPartNonzero hBgLeftNonzero] at hBg
      have hright := congrArg rightPart hBg
      exact (complement_eq_zero_iff (rightPart ((rightBlockIndicator m n).rightAct ρ))).mp
        (by simpa using hright)
    rcases exists_blockDiagPerm_of_rightPart_rightBlockIndicator_rightAct_eq_one
      (m := m) (n := n) hRightPartOne with ⟨σ, τ, hρbd⟩
    have hρbdSym : blockDiagPerm σ τ ∈ Sym (productDirectFPFEndpointSwap fG fH) := by
      simpa [hρbd] using hρ
    have hσSym : σ ∈ Sym fG :=
      left_mem_Sym_of_blockDiag_mem_Sym_productDirectFPFEndpointSwap
        (fG := fG) (fH := fH) hSwapG.1 hρbdSym
    have hτSym : τ ∈ Sym fH :=
      right_mem_Sym_of_blockDiag_mem_Sym_productDirectFPFEndpointSwap
        (fG := fG) (fH := fH) hSwapH.1 hSwapH.2 hρbdSym
    rw [mem_blockDiag_iff (G := Sym fG) (H := Sym fH)]
    exact ⟨σ, hσSym, τ, hτSym, hρbd⟩

theorem Sym_productDirectFPFEndpointSwap_eq_blockDiag
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    [NeZero m] [NeZero n]
    (hSwapG : EndpointSwap fG)
    (hSwapH : EndpointSwap fH) :
    Sym (productDirectFPFEndpointSwap fG fH) = (Sym fG).blockDiag (Sym fH) := by
  apply le_antisymm
  · exact Sym_le_blockDiag_productDirectFPFEndpointSwap
      (fG := fG) (fH := fH) hSwapG hSwapH
  · exact blockDiag_le_Sym_productDirectFPFEndpointSwap (fG := fG) (fH := fH)

theorem twoBlock_productDirectFPFEndpointSwap_spec
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hSwapG : EndpointSwap fG)
    (hSwapH : EndpointSwap fH)
    (hfpfG : FixedPointFree fG)
    (hfpfH : FixedPointFree fH) :
    EndpointSwap (productDirectFPFEndpointSwap fG fH) ∧
      FixedPointFree (productDirectFPFEndpointSwap fG fH) ∧
      Sym (productDirectFPFEndpointSwap fG fH) = (Sym fG).blockDiag (Sym fH) := by
  exact ⟨
    endpointSwap_productDirectFPFEndpointSwap (fG := fG) (fH := fH),
    fixedPointFree_productDirectFPFEndpointSwap (fG := fG) (fH := fH) hfpfG hfpfH,
    Sym_productDirectFPFEndpointSwap_eq_blockDiag (fG := fG) (fH := fH) hSwapG hSwapH
  ⟩

theorem twoBlock_productDirectFPFEndpointSwap_compiler
    [NeZero m] [NeZero n]
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hSwapG : EndpointSwap fG)
    (hSwapH : EndpointSwap fH)
    (hfpfG : FixedPointFree fG)
    (hfpfH : FixedPointFree fH) :
    ∃ F : BoolSeq (m + n) → BoolSeq (m + n),
      EndpointSwap F ∧
      FixedPointFree F ∧
      Sym F = (Sym fG).blockDiag (Sym fH) := by
  refine ⟨productDirectFPFEndpointSwap fG fH, ?_⟩
  exact twoBlock_productDirectFPFEndpointSwap_spec
    (fG := fG) (fH := fH) hSwapG hSwapH hfpfG hfpfH

theorem threeBlock_productDirectFPFEndpointSwap_spec
    {k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {fA : BoolSeq m → BoolSeq m}
    {fB : BoolSeq n → BoolSeq n}
    {fC : BoolSeq k → BoolSeq k}
    (hSwapA : EndpointSwap fA)
    (hSwapB : EndpointSwap fB)
    (hSwapC : EndpointSwap fC)
    (hfpfA : FixedPointFree fA)
    (hfpfB : FixedPointFree fB)
    (hfpfC : FixedPointFree fC) :
    EndpointSwap (productDirectFPFEndpointSwap
      (productDirectFPFEndpointSwap fA fB) fC) ∧
      FixedPointFree (productDirectFPFEndpointSwap
        (productDirectFPFEndpointSwap fA fB) fC) ∧
      Sym (productDirectFPFEndpointSwap
        (productDirectFPFEndpointSwap fA fB) fC) =
        (Sym (productDirectFPFEndpointSwap fA fB)).blockDiag (Sym fC) ∧
      Sym (productDirectFPFEndpointSwap
        (productDirectFPFEndpointSwap fA fB) fC) =
        ((Sym fA).blockDiag (Sym fB)).blockDiag (Sym fC) := by
  have hAB := twoBlock_productDirectFPFEndpointSwap_spec
    (m := m) (n := n) (fG := fA) (fH := fB) hSwapA hSwapB hfpfA hfpfB
  have hABC := twoBlock_productDirectFPFEndpointSwap_spec
    (m := m + n) (n := k)
    (fG := productDirectFPFEndpointSwap fA fB) (fH := fC)
    hAB.1 hSwapC hAB.2.1 hfpfC
  refine ⟨hABC.1, hABC.2.1, hABC.2.2, ?_⟩
  rw [hABC.2.2, hAB.2.2]

structure IteratedProductDirectFPFDatum where
  arity : ℕ
  map : BoolSeq arity → BoolSeq arity
  endpointSwap : EndpointSwap map
  fixedPointFree : FixedPointFree map
  symGroup : Subgroup (Perm arity)
  sym_eq : Sym map = symGroup

theorem IteratedProductDirectFPFDatum.toFPFRepresentable
    (d : IteratedProductDirectFPFDatum) :
    FPFRepresentable d.symGroup := by
  exact ⟨d.map, d.sym_eq, d.fixedPointFree⟩

theorem neZero_of_fixedPointFree
    {f : BoolSeq m → BoolSeq m}
    (hfpf : FixedPointFree f) : NeZero m := by
  by_cases hm0 : m = 0
  · subst hm0
    have hfix : f BoolSeq.zero = BoolSeq.zero := by
      funext i
      exact Fin.elim0 i
    exact (hfpf BoolSeq.zero hfix).elim
  · exact ⟨hm0⟩

def IteratedProductDirectFPFDatum.prod
    (A B : IteratedProductDirectFPFDatum) :
    IteratedProductDirectFPFDatum := by
  classical
  letI : NeZero A.arity := neZero_of_fixedPointFree A.fixedPointFree
  letI : NeZero B.arity := neZero_of_fixedPointFree B.fixedPointFree
  have hProd := twoBlock_productDirectFPFEndpointSwap_spec
    (m := A.arity) (n := B.arity)
    (fG := A.map) (fH := B.map)
    A.endpointSwap B.endpointSwap A.fixedPointFree B.fixedPointFree
  refine
    { arity := A.arity + B.arity
      map := productDirectFPFEndpointSwap A.map B.map
      endpointSwap := ?_
      fixedPointFree := ?_
      symGroup := A.symGroup.blockDiag B.symGroup
      sym_eq := ?_ }
  · exact hProd.1
  · exact hProd.2.1
  · rw [hProd.2.2, A.sym_eq, B.sym_eq]

def iteratedProductDirectFPFList
    (head : IteratedProductDirectFPFDatum) :
    List IteratedProductDirectFPFDatum → IteratedProductDirectFPFDatum
  | [] => head
  | x :: xs => iteratedProductDirectFPFList (head.prod x) xs

@[simp] theorem iteratedProductDirectFPFList_nil
    (head : IteratedProductDirectFPFDatum) :
    iteratedProductDirectFPFList head [] = head := rfl

@[simp] theorem iteratedProductDirectFPFList_cons
    (head x : IteratedProductDirectFPFDatum) (xs : List IteratedProductDirectFPFDatum) :
    iteratedProductDirectFPFList head (x :: xs) =
      iteratedProductDirectFPFList (head.prod x) xs := rfl

theorem iteratedProductDirectFPFList_endpointSwap
    (head : IteratedProductDirectFPFDatum) (tail : List IteratedProductDirectFPFDatum) :
    EndpointSwap (iteratedProductDirectFPFList head tail).map :=
  (iteratedProductDirectFPFList head tail).endpointSwap

theorem iteratedProductDirectFPFList_fixedPointFree
    (head : IteratedProductDirectFPFDatum) (tail : List IteratedProductDirectFPFDatum) :
    FixedPointFree (iteratedProductDirectFPFList head tail).map :=
  (iteratedProductDirectFPFList head tail).fixedPointFree

theorem iteratedProductDirectFPFList_sym_eq
    (head : IteratedProductDirectFPFDatum) (tail : List IteratedProductDirectFPFDatum) :
    Sym (iteratedProductDirectFPFList head tail).map =
      (iteratedProductDirectFPFList head tail).symGroup :=
  (iteratedProductDirectFPFList head tail).sym_eq

theorem iteratedProductDirectFPFList_toFPFRepresentable
    (head : IteratedProductDirectFPFDatum) (tail : List IteratedProductDirectFPFDatum) :
    FPFRepresentable (iteratedProductDirectFPFList head tail).symGroup :=
  (iteratedProductDirectFPFList head tail).toFPFRepresentable

end ProductDirectFPF
end BooleanQ2

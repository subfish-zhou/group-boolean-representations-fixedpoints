/-
# Q2fpf/FiniteCerts/C2_3.lean — Layer 4: `C₂³` FiniteStabilizerCert (W15-W17)

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W15+ (per noi audit `2026-07-02-noi-audit-yachiyo-q2fpf-W14-q8.md`
§4-§5: C2^3 first multi-pair FiniteStabilizerCert).

## Enumeration convention

`C₂³` = `{0, 1, ..., 7}` under bitwise xor (`Fin 8` via `Nat.xor` reinterpretation).

## Repaired certificate (noi §4)

Two pairs:

- `(X1, Y1) = ({0}, {1, 2, 4})`
- `(X2, Y2) = ({0, 1, 2}, {1, 4})`

Audited: union stab = 8 = `|C₂³|`, so `graphStab = C₂³`.
**Old** bad pair: `X = {0}, Y = {1,2,4}` alone → union stab = 16 (contains
additional linear symmetries). The 2nd pair breaks these.

## W15 architecture

- Section G: `xor8 : Fin 8 → Fin 8 → Fin 8` + `c23Right` + `C23` subgroup
- Section CL: classification `mem_C23_iff_exists_c23Right`
- Section BS: `subset8` finite-set-to-BoolSeq helper + concrete `X1, Y1, X2, Y2`
- Section RA: `rightAct_subset8` lemma
- Section D: `pairSourcesDisjoint` verification (X1 singleton vs X2 triple)
- Section WD/FPF/AC: cert field discharges (per-pair)
- Section GE: graphStab_exact upper + lower bound
- Section PK: `C23_finiteStabCert` + `C23_recoverable`

## Discipline

Same as C5/Q8: `fin_cases <;> decide` on Fin 8 tables; explicit `xor8` def
avoiding Nat.xor's bounds handling; anti-hom watching for xor commutativity.

Note: xor is commutative so `c23Right` is actually a *homomorphism* (not
anti-hom): `c23Right a * c23Right b = c23Right (xor8 b a) = c23Right (xor8 a b)`.
-/

import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.FiniteStabDischarge
import Mathlib.GroupTheory.Perm.Fin

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-! ## Section G — xor8 table + c23Right permutations -/

/-- Bitwise xor on `Fin 8` via 3-bit table. -/
def xor8 : Fin 8 → Fin 8 → Fin 8
  | 0, x => x
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 1, 4 => 5
  | 1, 5 => 4
  | 1, 6 => 7
  | 1, 7 => 6
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 2, 4 => 6
  | 2, 5 => 7
  | 2, 6 => 4
  | 2, 7 => 5
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 1
  | 3, 3 => 0
  | 3, 4 => 7
  | 3, 5 => 6
  | 3, 6 => 5
  | 3, 7 => 4
  | 4, 0 => 4
  | 4, 1 => 5
  | 4, 2 => 6
  | 4, 3 => 7
  | 4, 4 => 0
  | 4, 5 => 1
  | 4, 6 => 2
  | 4, 7 => 3
  | 5, 0 => 5
  | 5, 1 => 4
  | 5, 2 => 7
  | 5, 3 => 6
  | 5, 4 => 1
  | 5, 5 => 0
  | 5, 6 => 3
  | 5, 7 => 2
  | 6, 0 => 6
  | 6, 1 => 7
  | 6, 2 => 4
  | 6, 3 => 5
  | 6, 4 => 2
  | 6, 5 => 3
  | 6, 6 => 0
  | 6, 7 => 1
  | 7, 0 => 7
  | 7, 1 => 6
  | 7, 2 => 5
  | 7, 3 => 4
  | 7, 4 => 3
  | 7, 5 => 2
  | 7, 6 => 1
  | 7, 7 => 0

/-- xor is self-inverse: `xor8 a a = 0`. -/
theorem xor8_self (a : Fin 8) : xor8 a a = 0 := by
  fin_cases a <;> decide

/-- xor is commutative. -/
theorem xor8_comm (a b : Fin 8) : xor8 a b = xor8 b a := by
  fin_cases a <;> fin_cases b <;> decide

/-- xor associativity. -/
theorem xor8_assoc (a b c : Fin 8) : xor8 (xor8 a b) c = xor8 a (xor8 b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Right xor translation as `Equiv.Perm (Fin 8)`. Since xor self-inverse,
inverse = same map. -/
def c23Right (a : Fin 8) : Equiv.Perm (Fin 8) where
  toFun x := xor8 x a
  invFun x := xor8 x a
  left_inv x := by
    -- (x xor a) xor a = x
    fin_cases a <;> fin_cases x <;> decide
  right_inv x := by
    fin_cases a <;> fin_cases x <;> decide

@[simp] theorem c23Right_apply (a x : Fin 8) : c23Right a x = xor8 x a := rfl

@[simp] theorem c23Right_symm_apply (a x : Fin 8) :
    (c23Right a).symm x = xor8 x a := rfl

@[simp] theorem c23Right_inv_apply (a x : Fin 8) :
    (c23Right a)⁻¹ x = xor8 x a := rfl

/-- `c23Right 0 = 1` (identity translation). -/
theorem c23Right_zero_eq_one : c23Right 0 = 1 := by
  apply Equiv.Perm.ext
  intro x
  simp only [c23Right_apply]
  fin_cases x <;> rfl

/-- **`C23`** = `Subgroup.closure {c23Right 1, c23Right 2, c23Right 4}`
(basis generators). -/
def C23 : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure {c23Right 1, c23Right 2, c23Right 4}

/-- Basis generator `1`. -/
theorem c23Right_one_mem_C23 : c23Right 1 ∈ C23 :=
  Subgroup.subset_closure (by simp)

/-- Basis generator `2`. -/
theorem c23Right_two_mem_C23 : c23Right 2 ∈ C23 :=
  Subgroup.subset_closure (by simp : c23Right 2 ∈ ({c23Right 1, c23Right 2, c23Right 4} : Set _))

/-- Basis generator `4`. -/
theorem c23Right_four_mem_C23 : c23Right 4 ∈ C23 :=
  Subgroup.subset_closure (by simp : c23Right 4 ∈ ({c23Right 1, c23Right 2, c23Right 4} : Set _))

/-! ## Section RC — c23Right composition matches xor -/

/-- **c23Right composition**: `c23Right a * c23Right b = c23Right (xor8 b a)`.

Same convention as Q8: `(f * g) x = f (g x)`, so
`(c23Right a * c23Right b) x = c23Right a (c23Right b x) = (x xor b) xor a
= x xor (b xor a) = c23Right (xor8 b a) x`. Since xor is commutative,
= `c23Right (xor8 a b) x` also. -/
theorem c23Right_mul (a b : Fin 8) :
    c23Right a * c23Right b = c23Right (xor8 b a) := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply, c23Right_apply]
  exact xor8_assoc x b a

/-! ## Section CL — Classification: C23 = all c23Right's -/

/-- The set of all c23Right permutations. -/
def C23RightSet : Set (Equiv.Perm (Fin 8)) := {σ | ∃ a : Fin 8, σ = c23Right a}

/-- `C23RightSet` as a subgroup. -/
def C23RightSubgroup : Subgroup (Equiv.Perm (Fin 8)) where
  carrier := C23RightSet
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨xor8 b a, c23Right_mul a b⟩
  one_mem' := ⟨0, c23Right_zero_eq_one.symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    -- (c23Right a)⁻¹ = c23Right a (self-inverse).
    apply Equiv.Perm.ext
    intro x
    simp only [c23Right_inv_apply, c23Right_apply]

theorem c23Right_mem_C23RightSubgroup (a : Fin 8) :
    c23Right a ∈ C23RightSubgroup :=
  ⟨a, rfl⟩

/-- `C23 ≤ C23RightSubgroup`: closure minimality. -/
theorem C23_le_C23RightSubgroup : C23 ≤ C23RightSubgroup := by
  apply Subgroup.closure_le _ |>.mpr
  intro σ hσ
  rcases hσ with hσ | hσ
  · rw [hσ]; exact c23Right_mem_C23RightSubgroup 1
  · rcases hσ with hσ | hσ
    · rw [hσ]; exact c23Right_mem_C23RightSubgroup 2
    · simp only [Set.mem_singleton_iff] at hσ
      rw [hσ]; exact c23Right_mem_C23RightSubgroup 4

/-- Compose two basis generators via xor. Used to prove `c23Right a ∈ C23` for
all `a`. -/
theorem c23Right_mem_C23 (a : Fin 8) : c23Right a ∈ C23 := by
  fin_cases a
  · show c23Right 0 ∈ C23
    rw [c23Right_zero_eq_one]; exact C23.one_mem
  · show c23Right 1 ∈ C23; exact c23Right_one_mem_C23
  · show c23Right 2 ∈ C23; exact c23Right_two_mem_C23
  · show c23Right 3 ∈ C23
    have h : c23Right 1 * c23Right 2 = c23Right 3 := by rw [c23Right_mul]; rfl
    rw [← h]; exact C23.mul_mem c23Right_one_mem_C23 c23Right_two_mem_C23
  · show c23Right 4 ∈ C23; exact c23Right_four_mem_C23
  · show c23Right 5 ∈ C23
    have h : c23Right 1 * c23Right 4 = c23Right 5 := by rw [c23Right_mul]; rfl
    rw [← h]; exact C23.mul_mem c23Right_one_mem_C23 c23Right_four_mem_C23
  · show c23Right 6 ∈ C23
    have h : c23Right 2 * c23Right 4 = c23Right 6 := by rw [c23Right_mul]; rfl
    rw [← h]; exact C23.mul_mem c23Right_two_mem_C23 c23Right_four_mem_C23
  · show c23Right 7 ∈ C23
    have h : c23Right 3 * c23Right 4 = c23Right 7 := by rw [c23Right_mul]; rfl
    rw [← h]
    have h3 : c23Right 3 ∈ C23 := by
      have h' : c23Right 1 * c23Right 2 = c23Right 3 := by rw [c23Right_mul]; rfl
      rw [← h']; exact C23.mul_mem c23Right_one_mem_C23 c23Right_two_mem_C23
    exact C23.mul_mem h3 c23Right_four_mem_C23

/-- **Classification lemma**: `g ∈ C23 ↔ ∃ a : Fin 8, g = c23Right a`. -/
theorem mem_C23_iff_exists_c23Right (g : Equiv.Perm (Fin 8)) :
    g ∈ C23 ↔ ∃ a : Fin 8, g = c23Right a := by
  constructor
  · intro hg; exact C23_le_C23RightSubgroup hg
  · rintro ⟨a, rfl⟩; exact c23Right_mem_C23 a

/-- **Forward extraction**. -/
theorem C23_exists_c23Right (g : C23) :
    ∃ a : Fin 8, (g : Equiv.Perm (Fin 8)) = c23Right a :=
  (mem_C23_iff_exists_c23Right (g : Equiv.Perm (Fin 8))).mp g.property

/-! ## Section SB — subset8 helper -/

/-- Boolean subset via explicit predicate. -/
def bset8 (p : Fin 8 → Bool) : BoolSeq 8 := p

/-- The concrete sources/targets for the repaired C2^3 cert. -/
def X1_c23 : BoolSeq 8 := fun i => decide (i = 0)
def Y1_c23 : BoolSeq 8 := fun i => decide (i = 1) || decide (i = 2) || decide (i = 4)
def X2_c23 : BoolSeq 8 := fun i => decide (i = 0) || decide (i = 1) || decide (i = 2)
def Y2_c23 : BoolSeq 8 := fun i => decide (i = 1) || decide (i = 4)

/-! ## Section RA — rightAct on X_c23, Y_c23 subsets -/

/-- Right action on `X1_c23 = {0}`: `X1_c23.rightAct σ` = characteristic
function of `{σ⁻¹ 0}`. -/
theorem rightAct_X1 (σ : Equiv.Perm (Fin 8)) :
    X1_c23.rightAct σ = fun i => decide (i = σ⁻¹ 0) := by
  funext j
  simp only [BoolSeq.rightAct_apply, X1_c23]
  congr 1
  apply propext
  exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
         fun h => by rw [h]; exact σ.apply_symm_apply _⟩

/-- Right action on `Y1_c23 = {1, 2, 4}`. -/
theorem rightAct_Y1 (σ : Equiv.Perm (Fin 8)) :
    Y1_c23.rightAct σ =
      fun i => decide (i = σ⁻¹ 1) || decide (i = σ⁻¹ 2) || decide (i = σ⁻¹ 4) := by
  funext j
  simp only [BoolSeq.rightAct_apply, Y1_c23]
  have h1 : decide (σ j = 1) = decide (j = σ⁻¹ 1) := by
    congr 1; apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
           fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h2 : decide (σ j = 2) = decide (j = σ⁻¹ 2) := by
    congr 1; apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
           fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h4 : decide (σ j = 4) = decide (j = σ⁻¹ 4) := by
    congr 1; apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
           fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  rw [h1, h2, h4]

/-- Right action on `X2_c23 = {0, 1, 2}`. -/
theorem rightAct_X2 (σ : Equiv.Perm (Fin 8)) :
    X2_c23.rightAct σ =
      fun i => decide (i = σ⁻¹ 0) || decide (i = σ⁻¹ 1) || decide (i = σ⁻¹ 2) := by
  funext j
  simp only [BoolSeq.rightAct_apply, X2_c23]
  have h0 : decide (σ j = 0) = decide (j = σ⁻¹ 0) := by
    congr 1; apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
           fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h1 : decide (σ j = 1) = decide (j = σ⁻¹ 1) := by
    congr 1; apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
           fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h2 : decide (σ j = 2) = decide (j = σ⁻¹ 2) := by
    congr 1; apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
           fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  rw [h0, h1, h2]

/-- Right action on `Y2_c23 = {1, 4}`. -/
theorem rightAct_Y2 (σ : Equiv.Perm (Fin 8)) :
    Y2_c23.rightAct σ = fun i => decide (i = σ⁻¹ 1) || decide (i = σ⁻¹ 4) := by
  funext j
  simp only [BoolSeq.rightAct_apply, Y2_c23]
  have h1 : decide (σ j = 1) = decide (j = σ⁻¹ 1) := by
    congr 1; apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
           fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h4 : decide (σ j = 4) = decide (j = σ⁻¹ 4) := by
    congr 1; apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
           fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  rw [h1, h4]

/-! ## Section INV — (c23Right a)⁻¹ = c23Right a on any point -/

/-- `(c23Right a)⁻¹ x = xor8 x a`. -/
theorem c23Right_inv_apply' (a x : Fin 8) : (c23Right a)⁻¹ x = xor8 x a := rfl

/-- `xor8 0 a = a`. -/
theorem xor8_zero_left (a : Fin 8) : xor8 0 a = a := by
  fin_cases a <;> rfl

/-- `xor8 a 0 = a`. -/
theorem xor8_zero_right (a : Fin 8) : xor8 a 0 = a := by
  fin_cases a <;> rfl

/-- `(c23Right a)⁻¹ 0 = a`. -/
theorem c23Right_inv_zero (a : Fin 8) : (c23Right a)⁻¹ 0 = a := by
  show xor8 0 a = a; exact xor8_zero_left a

/-- **Injectivity of a ↦ c23Right a**: if `c23Right a` and `c23Right b`
give equal action on singleton `{0}`, then `a = b`. -/
theorem c23Right_source_inj_X1 {a b : Fin 8}
    (h : X1_c23.rightAct (c23Right a) = X1_c23.rightAct (c23Right b)) :
    a = b := by
  rw [rightAct_X1, rightAct_X1] at h
  -- Apply at index a: LHS a = decide (a = (c23Right a)⁻¹ 0) = decide (a = a) = true.
  -- RHS a = decide (a = (c23Right b)⁻¹ 0) = decide (a = b). Need decide (a = b) = true → a = b.
  have := congrFun h a
  rw [c23Right_inv_zero, c23Right_inv_zero] at this
  -- this : decide (a = a) = decide (a = b)
  have hLHS : decide ((a : Fin 8) = a) = true := decide_eq_true rfl
  rw [hLHS] at this
  exact (decide_eq_true_iff).mp this.symm

/-! ## Section WD — wellDefined for both pairs -/

/-- **Pair 1 wellDefined**: X1 = {0} uniquely determines translate a → Y1
translate matches. -/
theorem C23_wellDefined_pair1 :
    ∀ g h : C23, X1_c23.rightAct (g : Equiv.Perm (Fin 8))
              = X1_c23.rightAct (h : Equiv.Perm (Fin 8))
              → Y1_c23.rightAct (g : Equiv.Perm (Fin 8))
              = Y1_c23.rightAct (h : Equiv.Perm (Fin 8)) := by
  intro g h heq
  obtain ⟨a, ha⟩ := C23_exists_c23Right g
  obtain ⟨b, hb⟩ := C23_exists_c23Right h
  rw [ha, hb] at heq ⊢
  have hab : a = b := c23Right_source_inj_X1 heq
  rw [hab]

/-- **Injectivity of a ↦ c23Right a from X2**: X2 = {0, 1, 2} translates
uniquely determine translate a. -/
theorem c23Right_source_inj_X2 {a b : Fin 8}
    (h : X2_c23.rightAct (c23Right a) = X2_c23.rightAct (c23Right b)) :
    a = b := by
  rw [rightAct_X2, rightAct_X2] at h
  -- Full 64-case table via funext at all 8 indices simultaneously.
  fin_cases a <;> fin_cases b <;>
    (first | rfl | (
      exfalso
      revert h
      simp only [funext_iff, c23Right_inv_apply, xor8]
      intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      have h4 := h 4
      have h5 := h 5
      have h6 := h 6
      have h7 := h 7
      revert h0 h1 h2 h3 h4 h5 h6 h7
      decide))

/-- **Pair 2 wellDefined**: X2 uniquely determines translate a → Y2 matches. -/
theorem C23_wellDefined_pair2 :
    ∀ g h : C23, X2_c23.rightAct (g : Equiv.Perm (Fin 8))
              = X2_c23.rightAct (h : Equiv.Perm (Fin 8))
              → Y2_c23.rightAct (g : Equiv.Perm (Fin 8))
              = Y2_c23.rightAct (h : Equiv.Perm (Fin 8)) := by
  intro g h heq
  obtain ⟨a, ha⟩ := C23_exists_c23Right g
  obtain ⟨b, hb⟩ := C23_exists_c23Right h
  rw [ha, hb] at heq ⊢
  have hab : a = b := c23Right_source_inj_X2 heq
  rw [hab]

/-! ## Section FPF — fpf for both pairs -/

/-- **Pair 1 fpf**: X1^g ≠ Y1^g. X1 = {0} size 1; Y1 = {1,2,4} size 3. -/
theorem C23_fpf_pair1 :
    ∀ g : C23, X1_c23.rightAct (g : Equiv.Perm (Fin 8))
            ≠ Y1_c23.rightAct (g : Equiv.Perm (Fin 8)) := by
  intro g heq
  obtain ⟨a, ha⟩ := C23_exists_c23Right g
  rw [ha] at heq
  rw [rightAct_X1, rightAct_Y1] at heq
  -- LHS at some j: decide (j = a). RHS: decide (j = xor 1 a) || decide (j = xor 2 a) || decide (j = xor 4 a).
  -- Take j = xor 1 a. LHS = decide (xor 1 a = a) = false (since xor 1 x ≠ x always).
  -- RHS at that j: decide (xor 1 a = xor 1 a) = true. Contradiction.
  have := congrFun heq (xor8 1 a)
  simp only [c23Right_inv_apply, xor8] at this
  revert this
  fin_cases a <;> decide

/-- **Pair 2 fpf**: X2 = {0,1,2} size 3; Y2 = {1,4} size 2. -/
theorem C23_fpf_pair2 :
    ∀ g : C23, X2_c23.rightAct (g : Equiv.Perm (Fin 8))
            ≠ Y2_c23.rightAct (g : Equiv.Perm (Fin 8)) := by
  intro g heq
  obtain ⟨a, ha⟩ := C23_exists_c23Right g
  rw [ha] at heq
  rw [rightAct_X2, rightAct_Y2] at heq
  -- LHS at 0: decide (0 = a) || decide (0 = xor 1 a) || decide (0 = xor 2 a).
  -- Take j = a (= X2 shifted 0-point): LHS = true, RHS = decide (a = xor 1 a) || decide (a = xor 4 a) = false.
  have := congrFun heq a
  simp only [c23Right_inv_apply, xor8] at this
  revert this
  fin_cases a <;> decide

/-! ## Section AC — active for both pairs -/

/-- Helper: `Y1_c23 ∉ fullyFixed C23` (base check). -/
theorem Y1_c23_not_fullyFixed : Y1_c23 ∉ fullyFixed C23 := by
  intro hFix
  have h := hFix (c23Right 1) c23Right_one_mem_C23
  -- h : Y1.rightAct (c23Right 1) = Y1
  rw [rightAct_Y1] at h
  simp only [c23Right_inv_apply, xor8] at h
  -- Test at index 0: LHS 0 = ... , RHS 0 = false. But xor 1 1 = 0, so LHS 0 = true from j = xor 1 1.
  have := congrFun h 0
  revert this
  decide

/-- **Pair 1 active**: for every translate g ∈ C23, Y1^g ∉ fullyFixed C23. -/
theorem C23_active_pair1 :
    ∀ g : C23, Y1_c23.rightAct (g : Equiv.Perm (Fin 8)) ∉ fullyFixed C23 := by
  intro g hFix
  apply Y1_c23_not_fullyFixed
  intro g' hg'
  -- Y1 = (Y1.rightAct g).rightAct g⁻¹.
  have hInv : (g : Equiv.Perm (Fin 8))⁻¹ ∈ C23 := C23.inv_mem g.property
  set g_val : Equiv.Perm (Fin 8) := (g : Equiv.Perm (Fin 8))
  set g'_val : Equiv.Perm (Fin 8) := g'
  have hConj : g_val⁻¹ * g'_val * g_val ∈ C23 :=
    C23.mul_mem (C23.mul_mem hInv hg') g.property
  have hStep := hFix (g_val⁻¹ * g'_val * g_val) hConj
  rw [← BoolSeq.rightAct_mul] at hStep
  have hSimp : g_val * (g_val⁻¹ * g'_val * g_val) = g'_val * g_val := by group
  rw [hSimp] at hStep
  have := congrArg (fun x : BoolSeq 8 => x.rightAct g_val⁻¹) hStep
  simp only [← BoolSeq.rightAct_mul] at this
  rw [mul_assoc, mul_inv_cancel, mul_one] at this
  simp only [mul_inv_cancel, BoolSeq.rightAct_one_perm] at this
  exact this

/-- Helper: `Y2_c23 ∉ fullyFixed C23`. -/
theorem Y2_c23_not_fullyFixed : Y2_c23 ∉ fullyFixed C23 := by
  intro hFix
  have h := hFix (c23Right 1) c23Right_one_mem_C23
  rw [rightAct_Y2] at h
  simp only [c23Right_inv_apply, xor8] at h
  have := congrFun h 0
  revert this
  decide

/-- **Pair 2 active**. -/
theorem C23_active_pair2 :
    ∀ g : C23, Y2_c23.rightAct (g : Equiv.Perm (Fin 8)) ∉ fullyFixed C23 := by
  intro g hFix
  apply Y2_c23_not_fullyFixed
  intro g' hg'
  have hInv : (g : Equiv.Perm (Fin 8))⁻¹ ∈ C23 := C23.inv_mem g.property
  set g_val : Equiv.Perm (Fin 8) := (g : Equiv.Perm (Fin 8))
  set g'_val : Equiv.Perm (Fin 8) := g'
  have hConj : g_val⁻¹ * g'_val * g_val ∈ C23 :=
    C23.mul_mem (C23.mul_mem hInv hg') g.property
  have hStep := hFix (g_val⁻¹ * g'_val * g_val) hConj
  rw [← BoolSeq.rightAct_mul] at hStep
  have hSimp : g_val * (g_val⁻¹ * g'_val * g_val) = g'_val * g_val := by group
  rw [hSimp] at hStep
  have := congrArg (fun x : BoolSeq 8 => x.rightAct g_val⁻¹) hStep
  simp only [← BoolSeq.rightAct_mul] at this
  rw [mul_assoc, mul_inv_cancel, mul_one] at this
  simp only [mul_inv_cancel, BoolSeq.rightAct_one_perm] at this
  exact this

/-! ## Section DIS — source pairwise disjoint -/

/-- **Source pairwise disjoint**: X1 orbit consists of singletons, X2 orbit of
3-element sets, so orbits are disjoint. -/
theorem C23_pairs_disjoint :
    pairSourcesDisjoint C23 [(X1_c23, Y1_c23), (X2_c23, Y2_c23)] := by
  unfold pairSourcesDisjoint
  intro p hp q hq hpq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with hp | hp
  · -- p = (X1, Y1)
    rcases hq with hq | hq
    · -- q = (X1, Y1) → same, contradiction
      exact absurd (hp.trans hq.symm) hpq
    · -- q = (X2, Y2)
      subst hp; subst hq
      rw [Set.disjoint_left]
      rintro x ⟨g1, hx1⟩ ⟨g2, hx2⟩
      obtain ⟨a, ha⟩ := C23_exists_c23Right g1
      obtain ⟨b, hb⟩ := C23_exists_c23Right g2
      rw [ha] at hx1; rw [hb] at hx2
      rw [hx2] at hx1
      rw [rightAct_X1, rightAct_X2] at hx1
      have h0 := congrFun hx1 0
      have h1 := congrFun hx1 1
      have h2 := congrFun hx1 2
      have h3 := congrFun hx1 3
      have h4 := congrFun hx1 4
      have h5 := congrFun hx1 5
      have h6 := congrFun hx1 6
      have h7 := congrFun hx1 7
      simp only [c23Right_inv_apply, xor8] at h0 h1 h2 h3 h4 h5 h6 h7
      revert h0 h1 h2 h3 h4 h5 h6 h7
      fin_cases a <;> fin_cases b <;> decide
  · rcases hq with hq | hq
    · -- p = (X2, Y2), q = (X1, Y1) → symmetric
      subst hp; subst hq
      rw [Set.disjoint_left]
      rintro x ⟨g1, hx1⟩ ⟨g2, hx2⟩
      obtain ⟨a, ha⟩ := C23_exists_c23Right g1
      obtain ⟨b, hb⟩ := C23_exists_c23Right g2
      rw [ha] at hx1; rw [hb] at hx2
      rw [hx2] at hx1
      rw [rightAct_X2, rightAct_X1] at hx1
      have h0 := congrFun hx1 0
      have h1 := congrFun hx1 1
      have h2 := congrFun hx1 2
      have h3 := congrFun hx1 3
      have h4 := congrFun hx1 4
      have h5 := congrFun hx1 5
      have h6 := congrFun hx1 6
      have h7 := congrFun hx1 7
      simp only [c23Right_inv_apply, xor8] at h0 h1 h2 h3 h4 h5 h6 h7
      revert h0 h1 h2 h3 h4 h5 h6 h7
      fin_cases a <;> fin_cases b <;> decide
    · -- both (X2, Y2)
      exact absurd (hp.trans hq.symm) hpq

/-! ## Section GE — graphStab_exact -/

/-- The union graph of pair 1 and pair 2. -/
abbrev C23_unionGraph : Set (BoolSeq 8 × BoolSeq 8) :=
  orbitalUnionGraph C23 [(X1_c23, Y1_c23), (X2_c23, Y2_c23)]

/-- **Lower bound**: `C23 ≤ graphStabIn (outsideStab C23) C23_unionGraph`. -/
theorem C23_le_graphStabIn :
    C23 ≤ graphStabIn (outsideStab C23) C23_unionGraph := by
  intro g hg
  refine ⟨le_outsideStab C23 hg, ?_, ?_⟩
  · -- σ = g preserves union graph.
    intro p hp
    -- p ∈ union → ∃ q ∈ pairs, p ∈ orbitPairGraph.
    obtain ⟨q, hq, hpq⟩ := hp
    refine ⟨q, hq, ?_⟩
    -- p ∈ orbitPairGraph C23 q.1 q.2 → (p.1.rightAct g, p.2.rightAct g) ∈ orbitPairGraph.
    obtain ⟨g', hg'p⟩ := hpq
    refine ⟨g' * ⟨g, hg⟩, ?_⟩
    rw [hg'p]
    apply Prod.ext
    · show (q.1.rightAct (g' : Equiv.Perm (Fin 8))).rightAct g =
           q.1.rightAct ((g' * ⟨g, hg⟩ : C23) : Equiv.Perm (Fin 8))
      rw [← BoolSeq.rightAct_mul]; rfl
    · show (q.2.rightAct (g' : Equiv.Perm (Fin 8))).rightAct g =
           q.2.rightAct ((g' * ⟨g, hg⟩ : C23) : Equiv.Perm (Fin 8))
      rw [← BoolSeq.rightAct_mul]; rfl
  · intro p hp
    have hginv : g⁻¹ ∈ C23 := C23.inv_mem hg
    obtain ⟨q, hq, hpq⟩ := hp
    refine ⟨q, hq, ?_⟩
    obtain ⟨g', hg'p⟩ := hpq
    refine ⟨g' * ⟨g⁻¹, hginv⟩, ?_⟩
    rw [hg'p]
    apply Prod.ext
    · show (q.1.rightAct (g' : Equiv.Perm (Fin 8))).rightAct g⁻¹ =
           q.1.rightAct ((g' * ⟨g⁻¹, hginv⟩ : C23) : Equiv.Perm (Fin 8))
      rw [← BoolSeq.rightAct_mul]; rfl
    · show (q.2.rightAct (g' : Equiv.Perm (Fin 8))).rightAct g⁻¹ =
           q.2.rightAct ((g' * ⟨g⁻¹, hginv⟩ : C23) : Equiv.Perm (Fin 8))
      rw [← BoolSeq.rightAct_mul]; rfl

/-! ## Section UB — Upper bound (W17) -/

/-- Base edge (X1, Y1) is in the union graph. -/
theorem base_edge_pair1_mem_union : (X1_c23, Y1_c23) ∈ C23_unionGraph := by
  refine ⟨(X1_c23, Y1_c23), by simp, ?_⟩
  refine ⟨⟨1, C23.one_mem⟩, ?_⟩
  simp [BoolSeq.rightAct_one_perm]

/-- Base edge (X2, Y2) is in the union graph. -/
theorem base_edge_pair2_mem_union : (X2_c23, Y2_c23) ∈ C23_unionGraph := by
  refine ⟨(X2_c23, Y2_c23), by simp, ?_⟩
  refine ⟨⟨1, C23.one_mem⟩, ?_⟩
  simp [BoolSeq.rightAct_one_perm]

/-- **σ maps base pair-1 edge to pair-1 orbit**: from source-orbit disjointness,
if σ preserves union and (X1, Y1) is edge of pair 1, then σ·(X1,Y1) must be in
pair 1's orbital graph (can't be in pair 2's because X1 orbit ⊥ X2 orbit). -/
theorem sigma_maps_pair1_to_pair1
    (σ : Equiv.Perm (Fin 8))
    (hσ : preservesPairwise C23_unionGraph σ) :
    ∃ a : Fin 8,
      X1_c23.rightAct σ = X1_c23.rightAct (c23Right a) ∧
      Y1_c23.rightAct σ = Y1_c23.rightAct (c23Right a) := by
  have h := hσ (X1_c23, Y1_c23) base_edge_pair1_mem_union
  obtain ⟨q, hq, hqorbit⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq
  · -- q = (X1, Y1) — good case.
    subst hq
    obtain ⟨g, hg⟩ := hqorbit
    obtain ⟨a, ha⟩ := C23_exists_c23Right g
    refine ⟨a, ?_, ?_⟩
    · rw [← ha]; exact (Prod.mk.injEq _ _ _ _).mp hg |>.1
    · rw [← ha]; exact (Prod.mk.injEq _ _ _ _).mp hg |>.2
  · -- q = (X2, Y2) — impossible by source disjointness.
    subst hq
    exfalso
    obtain ⟨g, hg⟩ := hqorbit
    -- hg : (X1.rightAct σ, Y1.rightAct σ) = (X2.rightAct g, Y2.rightAct g)
    have hSrc : X1_c23.rightAct σ = X2_c23.rightAct (g : Equiv.Perm (Fin 8)) :=
      (Prod.mk.injEq _ _ _ _).mp hg |>.1
    -- X1.rightAct σ is a singleton, X2.rightAct g is a triple. Cardinality mismatch.
    obtain ⟨b, hb⟩ := C23_exists_c23Right g
    rw [hb] at hSrc
    -- Test 8 indices, X1 side has exactly one true, X2 side exactly three.
    rw [rightAct_X1, rightAct_X2] at hSrc
    have h0 := congrFun hSrc 0
    have h1 := congrFun hSrc 1
    have h2 := congrFun hSrc 2
    have h3 := congrFun hSrc 3
    have h4 := congrFun hSrc 4
    have h5 := congrFun hSrc 5
    have h6 := congrFun hSrc 6
    have h7 := congrFun hSrc 7
    simp only [c23Right_inv_apply, xor8] at h0 h1 h2 h3 h4 h5 h6 h7
    -- Introduce σ⁻¹ 0 as unknown k for fin_cases.
    generalize hk : σ⁻¹ 0 = k at h0 h1 h2 h3 h4 h5 h6 h7
    revert h0 h1 h2 h3 h4 h5 h6 h7
    fin_cases k <;> fin_cases b <;> decide

/-- **σ maps base pair-2 edge to pair-2 orbit**: analogous to pair-1 case. -/
theorem sigma_maps_pair2_to_pair2
    (σ : Equiv.Perm (Fin 8))
    (hσ : preservesPairwise C23_unionGraph σ) :
    ∃ c : Fin 8,
      X2_c23.rightAct σ = X2_c23.rightAct (c23Right c) ∧
      Y2_c23.rightAct σ = Y2_c23.rightAct (c23Right c) := by
  have h := hσ (X2_c23, Y2_c23) base_edge_pair2_mem_union
  obtain ⟨q, hq, hqorbit⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq
  · -- q = (X1, Y1) — impossible.
    subst hq
    exfalso
    obtain ⟨g, hg⟩ := hqorbit
    have hSrc : X2_c23.rightAct σ = X1_c23.rightAct (g : Equiv.Perm (Fin 8)) :=
      (Prod.mk.injEq _ _ _ _).mp hg |>.1
    obtain ⟨b, hb⟩ := C23_exists_c23Right g
    rw [hb] at hSrc
    rw [rightAct_X2, rightAct_X1] at hSrc
    -- Simpler cardinality argument: test at σ⁻¹ 0 and σ⁻¹ 1.
    have h_at_inv0 := congrFun hSrc (σ⁻¹ 0)
    have h_at_inv1 := congrFun hSrc (σ⁻¹ 1)
    simp [c23Right_inv_apply, xor8_zero_left] at h_at_inv0 h_at_inv1
    have h : σ⁻¹ 0 = σ⁻¹ 1 := h_at_inv0.trans h_at_inv1.symm
    exact absurd (σ⁻¹.injective h) (by decide)
  · -- q = (X2, Y2) — good case.
    subst hq
    obtain ⟨g, hg⟩ := hqorbit
    obtain ⟨c, hc⟩ := C23_exists_c23Right g
    refine ⟨c, ?_, ?_⟩
    · rw [← hc]; exact (Prod.mk.injEq _ _ _ _).mp hg |>.1
    · rw [← hc]; exact (Prod.mk.injEq _ _ _ _).mp hg |>.2

/-! ## Section BP — Six basis permutations of the 3-cube -/

/-- Identity permutation. -/
def lin_id : Equiv.Perm (Fin 8) := 1

/-- Basis swap 1 ↔ 2 (bit-position 0 ↔ 1). -/
def lin_swap12 : Equiv.Perm (Fin 8) where
  toFun x := match x with
    | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
    | 4 => 4 | 5 => 6 | 6 => 5 | 7 => 7
  invFun x := match x with
    | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
    | 4 => 4 | 5 => 6 | 6 => 5 | 7 => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Basis swap 1 ↔ 4 (bit-position 0 ↔ 2). -/
def lin_swap14 : Equiv.Perm (Fin 8) where
  toFun x := match x with
    | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 6
    | 4 => 1 | 5 => 5 | 6 => 3 | 7 => 7
  invFun x := match x with
    | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 6
    | 4 => 1 | 5 => 5 | 6 => 3 | 7 => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Basis swap 2 ↔ 4 (bit-position 1 ↔ 2). -/
def lin_swap24 : Equiv.Perm (Fin 8) where
  toFun x := match x with
    | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5
    | 4 => 2 | 5 => 3 | 6 => 6 | 7 => 7
  invFun x := match x with
    | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5
    | 4 => 2 | 5 => 3 | 6 => 6 | 7 => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Basis cycle 1 → 2 → 4 → 1. -/
def lin_cycle124 : Equiv.Perm (Fin 8) where
  toFun x := match x with
    | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6
    | 4 => 1 | 5 => 3 | 6 => 5 | 7 => 7
  invFun x := match x with
    | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 5
    | 4 => 2 | 5 => 6 | 6 => 3 | 7 => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Basis cycle 1 → 4 → 2 → 1. -/
def lin_cycle142 : Equiv.Perm (Fin 8) where
  toFun x := match x with
    | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 5
    | 4 => 2 | 5 => 6 | 6 => 3 | 7 => 7
  invFun x := match x with
    | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6
    | 4 => 1 | 5 => 3 | 6 => 5 | 7 => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-! ## Section BS — Cube-neighbor-set preservation from pair 1 -/

/-- Given τ preserves the union graph and `τ⁻¹ 0 = 0`, `Y1.rightAct τ = Y1`. -/
theorem tau_preserves_base_pair1_target
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (hτ0 : τ⁻¹ 0 = 0) :
    Y1_c23.rightAct τ = Y1_c23 := by
  obtain ⟨a, hXa, hYa⟩ := sigma_maps_pair1_to_pair1 τ hτ
  have ha0 : a = 0 := by
    have hX := hXa
    rw [rightAct_X1, rightAct_X1] at hX
    have := congrFun hX a
    rw [c23Right_inv_zero, hτ0] at this
    have hR : decide ((a : Fin 8) = a) = true := decide_eq_true rfl
    rw [hR] at this
    exact (decide_eq_true_iff).mp this
  rw [hYa, ha0]
  have h : (c23Right 0 : Equiv.Perm (Fin 8)) = 1 := c23Right_zero_eq_one
  rw [h, BoolSeq.rightAct_one_perm]

/-- τ⁻¹ 1, τ⁻¹ 2, τ⁻¹ 4 ∈ Y1_c23 = {1, 2, 4}. -/
theorem tau_inv_basis_in_basis
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (hτ0 : τ⁻¹ 0 = 0) :
    Y1_c23 (τ⁻¹ 1) = true ∧ Y1_c23 (τ⁻¹ 2) = true ∧ Y1_c23 (τ⁻¹ 4) = true := by
  have hY := tau_preserves_base_pair1_target τ hτ hτ0
  rw [rightAct_Y1] at hY
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun hY (τ⁻¹ 1); rw [← this]; simp [Bool.or_eq_true]
  · have := congrFun hY (τ⁻¹ 2); rw [← this]; simp [Bool.or_eq_true]
  · have := congrFun hY (τ⁻¹ 4); rw [← this]; simp [Bool.or_eq_true]

/-- τ preserves base pair-2 edge to itself (c = 0). -/
theorem tau_preserves_base_pair2_source_target
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (hτ0 : τ⁻¹ 0 = 0) :
    X2_c23.rightAct τ = X2_c23 ∧ Y2_c23.rightAct τ = Y2_c23 := by
  obtain ⟨c, hXc, hYc⟩ := sigma_maps_pair2_to_pair2 τ hτ
  have hc_eq : c = 0 := by
    obtain ⟨h1_in, _, _⟩ := tau_inv_basis_in_basis τ hτ hτ0
    have hX_at_0 : X2_c23.rightAct τ 0 = X2_c23.rightAct (c23Right c) 0 := congrFun hXc 0
    rw [rightAct_X2, rightAct_X2] at hX_at_0
    simp only at hX_at_0  -- beta reduce
    have hLHS_0 : (decide ((0 : Fin 8) = τ⁻¹ 0) ||
                    decide ((0 : Fin 8) = τ⁻¹ 1) ||
                    decide ((0 : Fin 8) = τ⁻¹ 2)) = true := by
      simp [hτ0, decide_eq_true rfl]
    rw [hLHS_0] at hX_at_0
    simp only [c23Right_inv_apply, xor8_zero_left] at hX_at_0
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by
      have := hX_at_0.symm
      revert this
      fin_cases c <;> decide
    rcases hc_cases with hc | hc | hc
    · exact hc
    · subst hc; exfalso
      have hY_at_0 : Y2_c23.rightAct τ 0 = Y2_c23.rightAct (c23Right 1) 0 := congrFun hYc 0
      rw [rightAct_Y2, rightAct_Y2] at hY_at_0
      simp only [c23Right_inv_apply, hτ0] at hY_at_0
      have hSimp : ((decide ((0 : Fin 8) = xor8 1 1)) ||
                     (decide ((0 : Fin 8) = xor8 4 1))) = true := by decide
      rw [hSimp] at hY_at_0
      simp only [Bool.or_eq_true, decide_eq_true_iff] at hY_at_0
      rcases hY_at_0 with h | h
      · have hi : τ⁻¹ 1 = τ⁻¹ 0 := h.symm.trans hτ0.symm
        exact absurd (τ⁻¹.injective hi) (by decide)
      · have hi : τ⁻¹ 4 = τ⁻¹ 0 := h.symm.trans hτ0.symm
        exact absurd (τ⁻¹.injective hi) (by decide)
    · subst hc; exfalso
      obtain ⟨h1_in', _, h4_in'⟩ := tau_inv_basis_in_basis τ hτ hτ0
      have hY_at_3 : Y2_c23.rightAct τ 3 = Y2_c23.rightAct (c23Right 2) 3 := congrFun hYc 3
      rw [rightAct_Y2, rightAct_Y2] at hY_at_3
      simp only [c23Right_inv_apply] at hY_at_3
      have hRHS : (decide ((3 : Fin 8) = xor8 1 2) ||
          decide ((3 : Fin 8) = xor8 4 2)) = true := by decide
      rw [hRHS] at hY_at_3
      simp only [Bool.or_eq_true, decide_eq_true_iff] at hY_at_3
      rcases hY_at_3 with h_eq | h_eq
      · have := h1_in'; rw [← h_eq] at this; revert this; decide
      · have := h4_in'; rw [← h_eq] at this; revert this; decide
  subst hc_eq
  rw [hXc, hYc]
  have h0 : (c23Right 0 : Equiv.Perm (Fin 8)) = 1 := c23Right_zero_eq_one
  rw [h0, BoolSeq.rightAct_one_perm, BoolSeq.rightAct_one_perm]
  exact ⟨rfl, rfl⟩

/-- Combining pair-1 and pair-2 preservation forces τ⁻¹ to fix {0, 1, 2, 4}. -/
theorem tau_fixes_hub_of_preserves
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (hτ0 : τ⁻¹ 0 = 0) :
    τ⁻¹ 1 = 1 ∧ τ⁻¹ 2 = 2 ∧ τ⁻¹ 4 = 4 := by
  obtain ⟨hX2, hY2⟩ := tau_preserves_base_pair2_source_target τ hτ hτ0
  obtain ⟨h1_in, h2_in, h4_in⟩ := tau_inv_basis_in_basis τ hτ hτ0
  have h1_mem : τ⁻¹ 1 = 1 ∨ τ⁻¹ 1 = 2 ∨ τ⁻¹ 1 = 4 := by
    simp only [Y1_c23, Bool.or_eq_true, decide_eq_true_iff] at h1_in
    tauto
  have h4_mem : τ⁻¹ 4 = 1 ∨ τ⁻¹ 4 = 2 ∨ τ⁻¹ 4 = 4 := by
    simp only [Y1_c23, Bool.or_eq_true, decide_eq_true_iff] at h4_in
    tauto
  have hY_2 : Y2_c23.rightAct τ 2 = Y2_c23 2 := congrFun hY2 2
  rw [rightAct_Y2] at hY_2
  have h_inj := τ⁻¹.injective
  have h_14 : τ⁻¹ 1 ≠ τ⁻¹ 4 := fun h => absurd (h_inj h) (by decide)
  rcases h1_mem with h1 | h1 | h1
  · rcases h4_mem with h4 | h4 | h4
    · exact absurd (h1.trans h4.symm) h_14
    · exfalso; rw [h4] at hY_2; revert hY_2; simp [Y2_c23]
    · refine ⟨h1, ?_, h4⟩
      have hX_2 : X2_c23.rightAct τ 2 = X2_c23 2 := congrFun hX2 2
      rw [rightAct_X2] at hX_2
      rw [hτ0, h1] at hX_2
      simp only [X2_c23] at hX_2
      have : (decide ((2 : Fin 8) = 0) || decide ((2 : Fin 8) = 1) ||
                decide ((2 : Fin 8) = τ⁻¹ 2)) = true := by rw [hX_2]; decide
      simp only [Bool.or_eq_true, decide_eq_true_iff] at this
      rcases this with (h | h) | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h.symm
  · exfalso; rw [h1] at hY_2; revert hY_2; simp [Y2_c23]
  · rcases h4_mem with h4 | h4 | h4
    · exfalso
      have hX_4 : X2_c23.rightAct τ 4 = X2_c23 4 := congrFun hX2 4
      rw [rightAct_X2] at hX_4
      rw [hτ0, h1] at hX_4
      have hLHS : (fun i : Fin 8 => decide (i = (0 : Fin 8)) ||
                                       decide (i = (4 : Fin 8)) ||
                                       decide (i = τ⁻¹ 2)) 4 = true := by
        show decide ((4 : Fin 8) = 0) || decide ((4 : Fin 8) = 4) ||
             decide ((4 : Fin 8) = τ⁻¹ 2) = true
        simp [decide_eq_true rfl]
      rw [hLHS] at hX_4
      have hRHS : X2_c23 (4 : Fin 8) = false := by decide
      rw [hRHS] at hX_4
      exact Bool.noConfusion hX_4
    · exfalso; rw [h4] at hY_2; revert hY_2; simp [Y2_c23]
    · exact absurd (h1.trans h4.symm) h_14

/-! ## Section EX — Extension via shifted pair-1 edges (k=1, 2, 4) -/

/-- Pair-1 shifted edge at translation `k`: `(X1.rightAct (c23Right k), Y1.rightAct (c23Right k))` ∈ union graph. -/
theorem pair1_edge_mem_union (k : Fin 8) :
    (X1_c23.rightAct (c23Right k), Y1_c23.rightAct (c23Right k)) ∈ C23_unionGraph := by
  refine ⟨(X1_c23, Y1_c23), by simp, ?_⟩
  refine ⟨⟨c23Right k, c23Right_mem_C23 k⟩, ?_⟩
  rfl

/-- `X1.rightAct (c23Right k)` is a singleton at k: at index i, it's `decide (i = k)`. -/
theorem rightAct_X1_c23Right (k : Fin 8) :
    X1_c23.rightAct (c23Right k) = fun i => decide (i = k) := by
  rw [rightAct_X1, c23Right_inv_zero]

/-- Given τ preserves union + `τ⁻¹ k = k`, τ preserves shifted pair-1 edge at k. -/
theorem tau_preserves_shifted_pair1
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (k : Fin 8) (hτk : τ⁻¹ k = k) :
    Y1_c23.rightAct (c23Right k * τ) = Y1_c23.rightAct (c23Right k) := by
  have h := hτ _ (pair1_edge_mem_union k)
  obtain ⟨q, hq, hqorbit⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq
  · -- q = (X1, Y1). Pair-1 orbit. ∃ g s.t. edge_transformed = orbit at g.
    subst hq
    obtain ⟨g, hg⟩ := hqorbit
    obtain ⟨d, hd⟩ := C23_exists_c23Right g
    rw [hd] at hg
    -- hg.1 : (X1.rightAct (c23Right k)).rightAct τ = X1.rightAct (c23Right d)
    -- hg.2 : (Y1.rightAct (c23Right k)).rightAct τ = Y1.rightAct (c23Right d)
    have hSrc : X1_c23.rightAct (c23Right k * τ) = X1_c23.rightAct (c23Right d) := by
      rw [BoolSeq.rightAct_mul]; exact (Prod.mk.injEq _ _ _ _).mp hg |>.1
    have hTgt : Y1_c23.rightAct (c23Right k * τ) = Y1_c23.rightAct (c23Right d) := by
      rw [BoolSeq.rightAct_mul]; exact (Prod.mk.injEq _ _ _ _).mp hg |>.2
    -- Force d = k from hSrc.
    -- Both sides are `fun i => decide (i = ??)` singletons.
    -- LHS: X1.rightAct (c23Right k * τ) i = decide (i = (c23Right k * τ)⁻¹ 0).
    --   (c23Right k * τ)⁻¹ 0 = τ⁻¹ ((c23Right k)⁻¹ 0) = τ⁻¹ k = k (by hτk).
    -- RHS: X1.rightAct (c23Right d) i = decide (i = d).
    -- Testing at k: LHS at k = decide (k = k) = true. RHS at k = decide (k = d).
    -- So decide (k = d) = true → k = d, i.e., d = k.
    have hd_eq : d = k := by
      rw [rightAct_X1, rightAct_X1] at hSrc
      have hAt := congrFun hSrc k
      have hLHS_val : (c23Right k * τ)⁻¹ 0 = k := by
        rw [mul_inv_rev, Equiv.Perm.mul_apply]
        show τ⁻¹ (xor8 0 k) = k
        rw [xor8_zero_left]; exact hτk
      rw [hLHS_val, c23Right_inv_zero] at hAt
      have hL : decide ((k : Fin 8) = k) = true := decide_eq_true rfl
      rw [hL] at hAt
      exact ((decide_eq_true_iff).mp hAt.symm).symm
    rw [hd_eq] at hTgt
    exact hTgt
  · -- q = (X2, Y2). Impossible by source cardinality.
    subst hq
    exfalso
    obtain ⟨g, hg⟩ := hqorbit
    have hSrc := (Prod.mk.injEq _ _ _ _).mp hg |>.1
    obtain ⟨b, hb⟩ := C23_exists_c23Right g
    rw [hb] at hSrc
    simp only [] at hSrc  -- reduce (a, b).1 → a
    rw [← BoolSeq.rightAct_mul] at hSrc
    -- hSrc : X1_c23.rightAct (c23Right k * τ) = X2_c23.rightAct (c23Right b)
    -- LHS at i = decide (i = (c1_k * τ)⁻¹ 0) = decide (i = τ⁻¹ k) = decide (i = k) (by hτk).
    -- RHS at i = decide (i = b) || decide (i = xor 1 b) || decide (i = xor 2 b).
    -- Test at k+1 xor k = 1 xor k, i.e., k xor 1:
    -- We already have τ⁻¹ 0 = 0 in ambient, but we need it here.
    -- Actually, we have hτk : τ⁻¹ k = k. To simplify LHS at k:
    rw [rightAct_X1, rightAct_X2] at hSrc
    have hLHS_val : (c23Right k * τ)⁻¹ 0 = k := by
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
      show τ⁻¹ (xor8 0 k) = k
      rw [xor8_zero_left]; exact hτk
    -- Now hSrc : fun i => decide (i = k) = fun i => decide (i = (c1_b)⁻¹ 0) || decide (i = (c1_b)⁻¹ 1) || decide (i = (c1_b)⁻¹ 2).
    -- Simplify RHS: (c23Right b)⁻¹ i = xor8 i b.
    -- Test at two distinct values where LHS is true (only at k) but RHS could be true at up to 3 values.
    -- At k: LHS = true. At k+1 (using xor): LHS at (xor8 k 1) = decide (xor8 k 1 = k) = false (xor 1 ≠ 0).
    -- If (xor8 k 1) is in RHS's triple, then hSrc gives true = false or false = true. But we need it to be true = false.
    -- Actually simpler: LHS has exactly 1 true position (at k), RHS has exactly 3 true positions (b, xor 1 b, xor 2 b).
    -- Test at k (LHS = true, so RHS at k = true) AND at some other value where LHS = false.
    -- Just test at 2 values, both k+1 and k: at k get RHS ∋ k, at k+1 get RHS ∌ k+1 (from LHS false).
    -- Then similarly for k+2... Actually easiest: RHS triple has 3 true positions, LHS singleton has 1.
    -- So exists i where LHS false and RHS true. Testing at all 8 indices with generalize on b and doing decide.
    -- Simpler: Test at (xor8 k 1):
    have h_at_k1 := congrFun hSrc (xor8 k 1)
    simp only at h_at_k1
    rw [hLHS_val] at h_at_k1
    -- h_at_k1 : decide (xor8 k 1 = k) = decide (xor8 k 1 = (c1_b)⁻¹ 0) || ...
    -- LHS = decide (xor8 k 1 = k). This is false (xor8 k 1 ≠ k always because xor8 1 = flip bit 0).
    have hLHS_false : decide (xor8 k 1 = k) = false := by
      fin_cases k <;> decide
    -- Simplify RHS: (c1_b)⁻¹ i = xor8 i b.
    simp only [c23Right_inv_apply] at h_at_k1
    rw [hLHS_false] at h_at_k1
    -- h_at_k1 : false = decide (xor8 k 1 = xor8 0 b) || decide (xor8 k 1 = xor8 1 b) || decide (xor8 k 1 = xor8 2 b)
    -- Also test at (xor8 k 2):
    have h_at_k2 := congrFun hSrc (xor8 k 2)
    simp only at h_at_k2
    rw [hLHS_val] at h_at_k2
    have hLHS2_false : decide (xor8 k 2 = k) = false := by
      fin_cases k <;> decide
    simp only [c23Right_inv_apply] at h_at_k2
    rw [hLHS2_false] at h_at_k2
    -- h_at_k2 : false = decide (xor8 k 2 = xor8 0 b) || decide (xor8 k 2 = xor8 1 b) || decide (xor8 k 2 = xor8 2 b)
    -- Similarly at (xor8 k 4):
    have h_at_k4 := congrFun hSrc (xor8 k 4)
    simp only at h_at_k4
    rw [hLHS_val] at h_at_k4
    have hLHS4_false : decide (xor8 k 4 = k) = false := by
      fin_cases k <;> decide
    simp only [c23Right_inv_apply] at h_at_k4
    rw [hLHS4_false] at h_at_k4
    -- Now we have 3 constraints h_at_k1, h_at_k2, h_at_k4: each says some xor8-triple has all-false.
    -- Meanwhile the RHS's triple {b, xor 1 b, xor 2 b} contains 3 distinct values.
    -- We need to derive False.
    -- Combine: for each of 3 test-indices (xor8 k 1), (xor8 k 2), (xor8 k 4), the RHS is false.
    -- So xor8 k 1 ∉ {b, xor 1 b, xor 2 b}, similarly for xor8 k 2 and xor8 k 4.
    -- But at index k: LHS = true, so RHS at k must be true → k ∈ {b, xor 1 b, xor 2 b}.
    -- So k, xor8 k 1, xor8 k 2, xor8 k 4 partition Fin 8 into 4 pairs (with 8/4 = 2), meaning
    -- actually k xor {0,1,2,4} = {k, k+1, k+2, k+4} covers 4 elements.
    -- Since RHS has only 3 true values, RHS misses at least one of {k+1, k+2, k+4}.
    -- But we said k is in RHS. So RHS's triple must have k plus 2 others, avoiding 1 of {k+1, k+2, k+4}.
    -- We showed all three of {k+1, k+2, k+4} are avoided, i.e., RHS ⊆ {k} ∪ (complement of {k, k+1, k+2, k+4}).
    -- The complement has 4 elements: {k+3, k+5, k+6, k+7} (all xor of k with elements of {3, 5, 6, 7}).
    -- Adding k, RHS ⊆ {k, k+3, k+5, k+6, k+7}. That's a 5-element set.
    -- Any b ∈ Fin 8: {b, xor 1 b, xor 2 b} is 3-element. Does there exist b such that this triple ⊆ {k, k+3, k+5, k+6, k+7}?
    -- Actually we also need k ∈ triple. So b ∈ {k, k+1, k+2} (from k being one of the triple).
    -- If b = k: triple = {k, k+1, k+2}. But k+1 must NOT be in RHS (h_at_k1). Contradiction.
    -- If b = k+1: triple = {k+1, k, k+3}. But k+1 ∈ triple contradicts h_at_k1.
    -- If b = k+2: triple = {k+2, k+3, k}. But k+2 ∈ triple contradicts h_at_k2.
    -- All 3 sub-cases give contradiction.
    -- Test at k to force k ∈ RHS:
    have h_at_k := congrFun hSrc k
    simp only at h_at_k
    rw [hLHS_val] at h_at_k
    simp only [c23Right_inv_apply] at h_at_k
    -- After simp only, `decide (k = k)` gets normalized to `decide True` (Lean's simp behavior on x = x).
    -- Rewrite h_at_k to remove decide True: h_at_k has form `decide True = ...`.
    -- Just use it directly with fin_cases; `decide` should handle `decide True`.
    revert h_at_k h_at_k1 h_at_k2 h_at_k4
    fin_cases k <;> fin_cases b <;> decide

/-! ## Section IX — Individual point-fix lemmas via shifted pair-1 -/

/-- From shifted pair-1 preservation at k=1 with τ⁻¹ 0 = 0 and τ⁻¹ 1 = 1: force `τ⁻¹ 3 ∈ {3,5}`. -/
theorem tau_inv_3_mem_35_of_shift1
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (hτ0 : τ⁻¹ 0 = 0) (hτ1 : τ⁻¹ 1 = 1) :
    τ⁻¹ 3 = 3 ∨ τ⁻¹ 3 = 5 := by
  have hShift := tau_preserves_shifted_pair1 τ hτ 1 hτ1
  have h_at := congrFun hShift (τ⁻¹ 3)
  rw [rightAct_Y1, rightAct_Y1] at h_at
  simp only at h_at
  have h_c1τ_1 : (c23Right 1 * τ)⁻¹ 1 = 0 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; show τ⁻¹ (xor8 1 1) = 0
    exact hτ0
  have h_c1τ_2 : (c23Right 1 * τ)⁻¹ 2 = τ⁻¹ 3 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
  have h_c1τ_4 : (c23Right 1 * τ)⁻¹ 4 = τ⁻¹ 5 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
  have h_c1_1 : (c23Right 1)⁻¹ 1 = 0 := rfl
  have h_c1_2 : (c23Right 1)⁻¹ 2 = 3 := rfl
  have h_c1_4 : (c23Right 1)⁻¹ 4 = 5 := rfl
  rw [h_c1τ_1, h_c1τ_2, h_c1τ_4, h_c1_1, h_c1_2, h_c1_4] at h_at
  have hLHS :
      (decide (τ⁻¹ 3 = (0 : Fin 8)) || decide (τ⁻¹ 3 = τ⁻¹ 3) ||
          decide (τ⁻¹ 3 = τ⁻¹ 5)) = true := by
    simp
  rw [hLHS] at h_at
  have hRHS :
      (decide (τ⁻¹ 3 = (0 : Fin 8)) || decide (τ⁻¹ 3 = (3 : Fin 8)) ||
          decide (τ⁻¹ 3 = (5 : Fin 8))) = true := h_at.symm
  have hτ0_apply : τ 0 = 0 := by
    have h0 := congrArg τ hτ0
    simpa using h0.symm
  have hnot0 : τ⁻¹ 3 ≠ (0 : Fin 8) := by
    intro h
    have hc := congrArg τ h
    have h30 : (3 : Fin 8) = 0 := by
      simpa [hτ0_apply] using hc
    exact (by decide : (3 : Fin 8) ≠ 0) h30
  have hzero : decide (τ⁻¹ 3 = (0 : Fin 8)) = false := by
    by_cases h : (Equiv.symm τ) 3 = (0 : Fin 8)
    · exact False.elim (hnot0 h)
    · simp [h]
  rw [hzero] at hRHS
  simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_iff] at hRHS
  exact hRHS

/-- From shifted pair-1 at k=2 with τ⁻¹ 0 = 0 and τ⁻¹ 2 = 2: force `τ⁻¹ 3 ∈ {3, 6}`. -/
theorem tau_inv_3_mem_36_of_shift2
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (hτ0 : τ⁻¹ 0 = 0) (hτ2 : τ⁻¹ 2 = 2) :
    τ⁻¹ 3 = 3 ∨ τ⁻¹ 3 = 6 := by
  have hShift := tau_preserves_shifted_pair1 τ hτ 2 hτ2
  have h_at := congrFun hShift (τ⁻¹ 3)
  rw [rightAct_Y1, rightAct_Y1] at h_at
  simp only at h_at
  have h_c2τ_1 : (c23Right 2 * τ)⁻¹ 1 = τ⁻¹ 3 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
  have h_c2τ_2 : (c23Right 2 * τ)⁻¹ 2 = 0 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; show τ⁻¹ (xor8 2 2) = 0
    exact hτ0
  have h_c2τ_4 : (c23Right 2 * τ)⁻¹ 4 = τ⁻¹ 6 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
  have h_c2_1 : (c23Right 2)⁻¹ 1 = 3 := rfl
  have h_c2_2 : (c23Right 2)⁻¹ 2 = 0 := rfl
  have h_c2_4 : (c23Right 2)⁻¹ 4 = 6 := rfl
  rw [h_c2τ_1, h_c2τ_2, h_c2τ_4, h_c2_1, h_c2_2, h_c2_4] at h_at
  have hLHS :
      (decide (τ⁻¹ 3 = τ⁻¹ 3) || decide (τ⁻¹ 3 = (0 : Fin 8)) ||
          decide (τ⁻¹ 3 = τ⁻¹ 6)) = true := by
    simp
  rw [hLHS] at h_at
  have hRHS :
      (decide (τ⁻¹ 3 = (3 : Fin 8)) || decide (τ⁻¹ 3 = (0 : Fin 8)) ||
          decide (τ⁻¹ 3 = (6 : Fin 8))) = true := h_at.symm
  have hτ0_apply : τ 0 = 0 := by
    have h0 := congrArg τ hτ0
    simpa using h0.symm
  have hnot0 : τ⁻¹ 3 ≠ (0 : Fin 8) := by
    intro h
    have hc := congrArg τ h
    have h30 : (3 : Fin 8) = 0 := by
      simpa [hτ0_apply] using hc
    exact (by decide : (3 : Fin 8) ≠ 0) h30
  have hzero : decide (τ⁻¹ 3 = (0 : Fin 8)) = false := by
    by_cases h : (Equiv.symm τ) 3 = (0 : Fin 8)
    · exact False.elim (hnot0 h)
    · simp [h]
  rw [hzero] at hRHS
  simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_iff] at hRHS
  exact hRHS

/-- Combine shift1 + shift2 to force τ⁻¹ 3 = 3. -/
theorem tau_inv_3_eq_3
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (hτ0 : τ⁻¹ 0 = 0) (hτ1 : τ⁻¹ 1 = 1) (hτ2 : τ⁻¹ 2 = 2) :
    τ⁻¹ 3 = 3 := by
  have h35 := tau_inv_3_mem_35_of_shift1 τ hτ hτ0 hτ1
  have h36 := tau_inv_3_mem_36_of_shift2 τ hτ hτ0 hτ2
  rcases h35 with h | h5
  · exact h
  · rcases h36 with h | h6
    · exact h
    · exfalso
      exact absurd (h5.symm.trans h6) (by decide)

/-- From shift1 with τ⁻¹ 3 = 3: `τ⁻¹ 5 ∈ {5, 3}` reducing to `τ⁻¹ 5 = 5` via inj. -/
theorem tau_inv_5_eq_5
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (hτ0 : τ⁻¹ 0 = 0) (hτ1 : τ⁻¹ 1 = 1) (hτ3 : τ⁻¹ 3 = 3) :
    τ⁻¹ 5 = 5 := by
  have hShift := tau_preserves_shifted_pair1 τ hτ 1 hτ1
  -- Same as tau_inv_3_mem_35 but test at τ⁻¹ 5 to get τ⁻¹ 5 ∈ {0, 3, 5}.
  have h_at_τinv5 := congrFun hShift (τ⁻¹ 5)
  rw [rightAct_Y1, rightAct_Y1] at h_at_τinv5
  have h_c1τ_1 : (c23Right 1 * τ)⁻¹ 1 = 0 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; show τ⁻¹ (xor8 1 1) = 0; exact hτ0
  have h_c1τ_2 : (c23Right 1 * τ)⁻¹ 2 = τ⁻¹ 3 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
  have h_c1τ_4 : (c23Right 1 * τ)⁻¹ 4 = τ⁻¹ 5 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
  have h_c1_1 : (c23Right 1)⁻¹ 1 = 0 := rfl
  have h_c1_2 : (c23Right 1)⁻¹ 2 = 3 := rfl
  have h_c1_4 : (c23Right 1)⁻¹ 4 = 5 := rfl
  rw [h_c1τ_1, h_c1τ_2, h_c1τ_4, h_c1_1, h_c1_2, h_c1_4] at h_at_τinv5
  change (decide ((τ⁻¹ 5 : Fin 8) = 0) || decide ((τ⁻¹ 5 : Fin 8) = τ⁻¹ 3) ||
           decide ((τ⁻¹ 5 : Fin 8) = τ⁻¹ 5))
       = (decide ((τ⁻¹ 5 : Fin 8) = 0) || decide ((τ⁻¹ 5 : Fin 8) = 3) ||
           decide ((τ⁻¹ 5 : Fin 8) = 5)) at h_at_τinv5
  have hLHS_true : (decide ((τ⁻¹ 5 : Fin 8) = 0) || decide ((τ⁻¹ 5 : Fin 8) = τ⁻¹ 3) ||
                     decide ((τ⁻¹ 5 : Fin 8) = τ⁻¹ 5)) = true := by
    have h_last : decide ((τ⁻¹ 5 : Fin 8) = τ⁻¹ 5) = true := decide_eq_true rfl
    rw [h_last, Bool.or_true]
  rw [hLHS_true] at h_at_τinv5
  have h_at_τinv5' : (decide ((τ⁻¹ 5 : Fin 8) = 0) || decide ((τ⁻¹ 5 : Fin 8) = 3) ||
                      decide ((τ⁻¹ 5 : Fin 8) = 5)) = true := h_at_τinv5.symm
  simp only [Bool.or_eq_true, decide_eq_true_iff] at h_at_τinv5'
  rcases h_at_τinv5' with (h | h) | h
  · exfalso
    have : τ⁻¹ 5 = τ⁻¹ 0 := h.trans hτ0.symm
    exact absurd (τ⁻¹.injective this) (by decide)
  · -- τ⁻¹ 5 = 3 contradicts hτ3 : τ⁻¹ 3 = 3 via inj.
    exfalso
    have : τ⁻¹ 5 = τ⁻¹ 3 := h.trans hτ3.symm
    exact absurd (τ⁻¹.injective this) (by decide)
  · exact h

/-- From shift2 with τ⁻¹ 3 = 3: `τ⁻¹ 6 = 6`. -/
theorem tau_inv_6_eq_6
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise C23_unionGraph τ)
    (hτ0 : τ⁻¹ 0 = 0) (hτ2 : τ⁻¹ 2 = 2) (hτ3 : τ⁻¹ 3 = 3) :
    τ⁻¹ 6 = 6 := by
  have hShift := tau_preserves_shifted_pair1 τ hτ 2 hτ2
  have h_at_τinv6 := congrFun hShift (τ⁻¹ 6)
  rw [rightAct_Y1, rightAct_Y1] at h_at_τinv6
  have h_c2τ_1 : (c23Right 2 * τ)⁻¹ 1 = τ⁻¹ 3 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
  have h_c2τ_2 : (c23Right 2 * τ)⁻¹ 2 = 0 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; show τ⁻¹ (xor8 2 2) = 0; exact hτ0
  have h_c2τ_4 : (c23Right 2 * τ)⁻¹ 4 = τ⁻¹ 6 := by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
  have h_c2_1 : (c23Right 2)⁻¹ 1 = 3 := rfl
  have h_c2_2 : (c23Right 2)⁻¹ 2 = 0 := rfl
  have h_c2_4 : (c23Right 2)⁻¹ 4 = 6 := rfl
  rw [h_c2τ_1, h_c2τ_2, h_c2τ_4, h_c2_1, h_c2_2, h_c2_4] at h_at_τinv6
  change (decide ((τ⁻¹ 6 : Fin 8) = τ⁻¹ 3) || decide ((τ⁻¹ 6 : Fin 8) = 0) ||
           decide ((τ⁻¹ 6 : Fin 8) = τ⁻¹ 6))
       = (decide ((τ⁻¹ 6 : Fin 8) = 3) || decide ((τ⁻¹ 6 : Fin 8) = 0) ||
           decide ((τ⁻¹ 6 : Fin 8) = 6)) at h_at_τinv6
  have hLHS_true : (decide ((τ⁻¹ 6 : Fin 8) = τ⁻¹ 3) || decide ((τ⁻¹ 6 : Fin 8) = 0) ||
                     decide ((τ⁻¹ 6 : Fin 8) = τ⁻¹ 6)) = true := by
    have h_last : decide ((τ⁻¹ 6 : Fin 8) = τ⁻¹ 6) = true := decide_eq_true rfl
    rw [h_last, Bool.or_true]
  rw [hLHS_true] at h_at_τinv6
  have h_at_τinv6' : (decide ((τ⁻¹ 6 : Fin 8) = 3) || decide ((τ⁻¹ 6 : Fin 8) = 0) ||
                      decide ((τ⁻¹ 6 : Fin 8) = 6)) = true := h_at_τinv6.symm
  simp only [Bool.or_eq_true, decide_eq_true_iff] at h_at_τinv6'
  rcases h_at_τinv6' with (h | h) | h
  · exfalso
    have : τ⁻¹ 6 = τ⁻¹ 3 := h.trans hτ3.symm
    exact absurd (τ⁻¹.injective this) (by decide)
  · exfalso
    have : τ⁻¹ 6 = τ⁻¹ 0 := h.trans hτ0.symm
    exact absurd (τ⁻¹.injective this) (by decide)
  · exact h

/-- τ⁻¹ 7 = 7 by exhaustive image of Fin 8 minus 7. -/
theorem tau_inv_7_eq_7
    (τ : Equiv.Perm (Fin 8))
    (hτ0 : τ⁻¹ 0 = 0) (hτ1 : τ⁻¹ 1 = 1) (hτ2 : τ⁻¹ 2 = 2) (hτ3 : τ⁻¹ 3 = 3)
    (hτ4 : τ⁻¹ 4 = 4) (hτ5 : τ⁻¹ 5 = 5) (hτ6 : τ⁻¹ 6 = 6) :
    τ⁻¹ 7 = 7 := by
  have h_inj := τ⁻¹.injective
  generalize hk : τ⁻¹ 7 = k
  fin_cases k
  · exfalso; have : τ⁻¹ 7 = τ⁻¹ 0 := by rw [hk, hτ0]; rfl
    exact absurd (h_inj this) (by decide)
  · exfalso; have : τ⁻¹ 7 = τ⁻¹ 1 := by rw [hk, hτ1]; rfl
    exact absurd (h_inj this) (by decide)
  · exfalso; have : τ⁻¹ 7 = τ⁻¹ 2 := by rw [hk, hτ2]; rfl
    exact absurd (h_inj this) (by decide)
  · exfalso; have : τ⁻¹ 7 = τ⁻¹ 3 := by rw [hk, hτ3]; rfl
    exact absurd (h_inj this) (by decide)
  · exfalso; have : τ⁻¹ 7 = τ⁻¹ 4 := by rw [hk, hτ4]; rfl
    exact absurd (h_inj this) (by decide)
  · exfalso; have : τ⁻¹ 7 = τ⁻¹ 5 := by rw [hk, hτ5]; rfl
    exact absurd (h_inj this) (by decide)
  · exfalso; have : τ⁻¹ 7 = τ⁻¹ 6 := by rw [hk, hτ6]; rfl
    exact absurd (h_inj this) (by decide)
  · -- k = 7 case: goal became (fun i ↦ i) ⟨7 % 8, _⟩ = 7 due to fin_cases substitution.
    decide

/-! ## Section AS — Assemble: sigma_mem_C23_of_preserves + C23_graphStab_exact -/

/-- **Main upper bound**: σ ∈ outsideStab C23 ∩ Stab(union graph) → σ ∈ C23. -/
theorem sigma_mem_C23_of_preserves
    (σ : Equiv.Perm (Fin 8))
    (hσ_stab : σ ∈ graphStabIn (outsideStab C23) C23_unionGraph) :
    σ ∈ C23 := by
  obtain ⟨_, hPres, _⟩ := hσ_stab
  -- Extract a from base pair-1 preservation: σ⁻¹ 0 = a.
  obtain ⟨a, hXa, _⟩ := sigma_maps_pair1_to_pair1 σ hPres
  -- σ⁻¹ 0 = a via testing hXa at a.
  have hσ0 : σ⁻¹ 0 = a := by
    rw [rightAct_X1, rightAct_X1] at hXa
    have := congrFun hXa a
    rw [c23Right_inv_zero] at this
    have hR : decide ((a : Fin 8) = a) = true := decide_eq_true rfl
    rw [hR] at this
    -- this : decide (a = σ⁻¹ 0) = true. So a = σ⁻¹ 0.
    have h_a_eq : a = σ⁻¹ 0 := (decide_eq_true_iff).mp this
    exact h_a_eq.symm
  -- Define τ = σ * (c23Right a)⁻¹. τ preserves union graph (composition).
  set τ := σ * (c23Right a)⁻¹ with hτ_def
  -- τ⁻¹ 0 = 0.
  have hτ0 : τ⁻¹ 0 = 0 := by
    show (σ * (c23Right a)⁻¹)⁻¹ 0 = 0
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    show c23Right a (σ⁻¹ 0) = 0
    rw [hσ0]
    -- c23Right a a = xor8 a a = 0.
    change xor8 a a = 0
    fin_cases a <;> decide
  -- τ preserves union graph, using preservesPairwise_mul.
  have h_ca_mem : c23Right a ∈ C23 := c23Right_mem_C23 a
  have h_ca_inv_mem : (c23Right a)⁻¹ ∈ C23 := C23.inv_mem h_ca_mem
  have h_ca_inv_stab := C23_le_graphStabIn h_ca_inv_mem
  have hτPres : preservesPairwise C23_unionGraph τ := by
    show preservesPairwise _ (σ * (c23Right a)⁻¹)
    exact preservesPairwise_mul hPres h_ca_inv_stab.2.1
  -- Combine hub-fixing + shifted extensions to show τ⁻¹ = 1.
  have hτ1 := (tau_fixes_hub_of_preserves τ hτPres hτ0).1
  have hτ2 := (tau_fixes_hub_of_preserves τ hτPres hτ0).2.1
  have hτ4 := (tau_fixes_hub_of_preserves τ hτPres hτ0).2.2
  have hτ3 := tau_inv_3_eq_3 τ hτPres hτ0 hτ1 hτ2
  have hτ5 := tau_inv_5_eq_5 τ hτPres hτ0 hτ1 hτ3
  have hτ6 := tau_inv_6_eq_6 τ hτPres hτ0 hτ2 hτ3
  have hτ7 := tau_inv_7_eq_7 τ hτ0 hτ1 hτ2 hτ3 hτ4 hτ5 hτ6
  -- τ⁻¹ = 1 → τ = 1.
  have hτ_id : τ = 1 := by
    have hτinv_id : τ⁻¹ = 1 := by
      apply Equiv.Perm.ext
      intro i
      fin_cases i
      · exact hτ0
      · exact hτ1
      · exact hτ2
      · exact hτ3
      · exact hτ4
      · exact hτ5
      · exact hτ6
      · exact hτ7
    have := congr_arg (·⁻¹) hτinv_id
    simp only [inv_inv, inv_one] at this
    exact this
  -- Now σ = τ * c23Right a = 1 * c23Right a = c23Right a ∈ C23.
  have hσ_eq : σ = c23Right a := by
    have h_id : σ * (c23Right a)⁻¹ = 1 := hτ_id
    have : σ = c23Right a := by
      have h2 : σ * (c23Right a)⁻¹ * c23Right a = 1 * c23Right a := by rw [h_id]
      rw [mul_assoc, inv_mul_cancel, mul_one, one_mul] at h2
      exact h2
    exact this
  rw [hσ_eq]
  exact c23Right_mem_C23 a

/-- **C23 graph stabilizer is exactly C23**: le_antisymm of lower bound + sigma_mem. -/
theorem C23_graphStab_exact :
    graphStabIn (outsideStab C23) C23_unionGraph = C23 := by
  apply le_antisymm
  · intro σ hσ; exact sigma_mem_C23_of_preserves σ hσ
  · exact C23_le_graphStabIn

/-- **Assemble the `FiniteStabilizerCert` for C23.** -/
def C23_finiteStabCert : FiniteStabilizerCert C23 where
  pairs := [(X1_c23, Y1_c23), (X2_c23, Y2_c23)]
  nonempty_pairs := by decide
  pair_wellDefined := by
    intro q hq g h hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq
    · subst hq; exact C23_wellDefined_pair1 g h hEq
    · subst hq; exact C23_wellDefined_pair2 g h hEq
  pair_fpf := by
    intro q hq g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq
    · subst hq; exact C23_fpf_pair1 g
    · subst hq; exact C23_fpf_pair2 g
  pair_active := by
    intro q hq g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq
    · subst hq; exact C23_active_pair1 g
    · subst hq; exact C23_active_pair2 g
  sourcePairwiseDisjoint_pairs := C23_pairs_disjoint
  graphStab_exact := C23_graphStab_exact

/-- **C23 is recoverable**: package finiteStabCert into RecoverableActiveBaseSelection. -/
theorem C23_recoverable : RecoverableActiveBaseSelection C23 :=
  finiteStab_to_recoverable_from_finiteStab C23_finiteStabCert

end PermGroupBoolean.Q2fpf.FiniteCerts

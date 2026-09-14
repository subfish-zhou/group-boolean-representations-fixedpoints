/-
# Q2fpf/FiniteCerts/C5.lean — Layer 4: `C5` HomPairCert witness (W11 table-driven)

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W11 (per noi 方案 A: table-driven, no ring/abel, no
general rot5^m theorem, no group switching, no sorry).

## Strategy per noi retry-plan

Every proof factors to `fin_cases <;> decide` after all variables are
eliminated. No Fin algebra beyond what `decide` closes.

## W11 architecture

- W10 setup preserved (rot5, C5, singleton, rightAct_singleton).
- Add `C5_inv_maps_succ` via `rot5 ∘ (rot5^n)⁻¹ = (rot5^n)⁻¹ ∘ rot5`
  commutativity + rot5 0 = 1 (decide).
- wellDefined / fpf / active follow from succ + injectivity + inv-no-fix.
- graphStab_exact upper bound (σ preserves ⇒ σ ∈ C5) via
  concrete-witness table on σ⁻¹ 0's 5 values.
-/

import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.HomPairDischarge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-! ## Section G — C5 as `Subgroup (Equiv.Perm (Fin 5))` -/

/-- Rotation permutation on `Fin 5`. -/
def rot5 : Equiv.Perm (Fin 5) := finRotate 5

/-- The cyclic group `C_5 ≤ Sym(Fin 5)`. -/
def C5 : Subgroup (Equiv.Perm (Fin 5)) := Subgroup.zpowers rot5

/-! ## Section BS — Boolean singletons -/

def singleton (i : Fin 5) : BoolSeq 5 := fun j => decide (j = i)

@[simp] theorem singleton_apply (i j : Fin 5) :
    singleton i j = decide (j = i) := rfl

@[simp] theorem singleton_apply_self (i : Fin 5) :
    singleton i i = true := by simp [singleton]

theorem singleton_injective : Function.Injective singleton := by
  intro i j h
  have := congrFun h i
  simp only [singleton_apply_self, singleton_apply] at this
  have hij : decide (i = j) = true := this.symm
  exact (decide_eq_true_iff).mp hij

/-! ## Section RA — rightAct on singletons -/

theorem rightAct_singleton (i : Fin 5) (σ : Equiv.Perm (Fin 5)) :
    (singleton i).rightAct σ = singleton (σ⁻¹ i) := by
  funext j
  simp only [BoolSeq.rightAct_apply, singleton_apply]
  congr 1
  apply propext
  exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
         fun h => by rw [h]; exact σ.apply_symm_apply i⟩

/-! ## Section R5 — rot5 elementary facts -/

theorem rot5_apply (i : Fin 5) : rot5 i = i + 1 := by
  unfold rot5; exact finRotate_succ_apply i

theorem rot5_no_fixed_point (i : Fin 5) : rot5 i ≠ i := by
  fin_cases i <;> decide

theorem rot5_inv_no_fixed_point (i : Fin 5) : rot5⁻¹ i ≠ i := by
  intro h
  apply rot5_no_fixed_point i
  -- Apply rot5 to both sides: rot5 (rot5⁻¹ i) = rot5 i, so i = rot5 i, contradicting no_fixed.
  have hi : rot5 (rot5⁻¹ i) = i := Equiv.Perm.apply_inv_self rot5 i
  have := congrArg rot5 h
  rw [hi] at this
  exact this.symm

theorem rot5_mem_C5 : rot5 ∈ C5 := Subgroup.mem_zpowers rot5

/-! ## Section CS — target-is-successor-of-source (noi §3) -/

/-- For every `g ∈ C5`, `g⁻¹ 1 = g⁻¹ 0 + 1`. Proved via commutation of
`rot5` with any power of itself. -/
theorem C5_inv_maps_succ (g : C5) :
    (g : Equiv.Perm (Fin 5))⁻¹ 1 = (g : Equiv.Perm (Fin 5))⁻¹ 0 + 1 := by
  obtain ⟨n, hn⟩ := g.property
  -- (rot5^n)⁻¹ = g⁻¹ (via hn.symm from Subgroup.mem_zpowers spec).
  have hg_inv : (g : Equiv.Perm (Fin 5))⁻¹ = (rot5 ^ n)⁻¹ := by rw [← hn]
  rw [hg_inv]
  -- Key: (rot5^n)⁻¹ ∘ rot5 = rot5 ∘ (rot5^n)⁻¹ (commutativity).
  have h_comm : rot5 * (rot5 ^ n)⁻¹ = (rot5 ^ n)⁻¹ * rot5 :=
    ((Commute.self_zpow rot5 n).inv_right).eq
  -- (rot5^n)⁻¹ 1 = (rot5^n)⁻¹ (rot5 0) = rot5 ((rot5^n)⁻¹ 0) = (rot5^n)⁻¹ 0 + 1.
  have h_rot0 : rot5 (0 : Fin 5) = 1 := by decide
  have step2 : (rot5 ^ n)⁻¹ (rot5 0) = rot5 ((rot5 ^ n)⁻¹ 0) := by
    have := congrArg (fun p : Equiv.Perm (Fin 5) => p 0) h_comm.symm
    simp only [Equiv.Perm.mul_apply] at this
    exact this
  calc (rot5 ^ n)⁻¹ 1
      = (rot5 ^ n)⁻¹ (rot5 0) := by rw [h_rot0]
    _ = rot5 ((rot5 ^ n)⁻¹ 0) := step2
    _ = (rot5 ^ n)⁻¹ 0 + 1 := rot5_apply _

/-! ## Section WD — C5 wellDefined -/

theorem C5_wellDefined :
    ∀ g h : C5, (singleton 0).rightAct (g : Equiv.Perm (Fin 5))
              = (singleton 0).rightAct (h : Equiv.Perm (Fin 5))
              → (singleton 1).rightAct (g : Equiv.Perm (Fin 5))
              = (singleton 1).rightAct (h : Equiv.Perm (Fin 5)) := by
  intro g h heq
  rw [rightAct_singleton, rightAct_singleton] at heq
  have heq_idx : (g : Equiv.Perm (Fin 5))⁻¹ 0 = (h : Equiv.Perm (Fin 5))⁻¹ 0 :=
    singleton_injective heq
  rw [rightAct_singleton, rightAct_singleton]
  congr 1
  rw [C5_inv_maps_succ g, C5_inv_maps_succ h, heq_idx]

/-! ## Section FPF — C5 fpf -/

theorem C5_fpf :
    ∀ g : C5, (singleton 0).rightAct (g : Equiv.Perm (Fin 5))
            ≠ (singleton 1).rightAct (g : Equiv.Perm (Fin 5)) := by
  intro g heq
  rw [rightAct_singleton, rightAct_singleton] at heq
  have hidx : (g : Equiv.Perm (Fin 5))⁻¹ 0 = (g : Equiv.Perm (Fin 5))⁻¹ 1 :=
    singleton_injective heq
  have : (0 : Fin 5) = 1 := (g : Equiv.Perm (Fin 5))⁻¹.injective hidx
  exact absurd this (by decide)

/-! ## Section AC — C5 active -/

theorem C5_active :
    ∀ g : C5, (singleton 1).rightAct (g : Equiv.Perm (Fin 5)) ∉ fullyFixed C5 := by
  intro g hFix
  have h := hFix rot5 rot5_mem_C5
  rw [← BoolSeq.rightAct_mul] at h
  rw [rightAct_singleton, rightAct_singleton] at h
  have hidx : ((g : Equiv.Perm (Fin 5)) * rot5)⁻¹ 1 = (g : Equiv.Perm (Fin 5))⁻¹ 1 :=
    singleton_injective h
  rw [mul_inv_rev, Equiv.Perm.mul_apply] at hidx
  exact rot5_inv_no_fixed_point _ hidx

/-! ## Section MT — W12 membership table lemmas -/

theorem one_mem_C5 : (1 : Equiv.Perm (Fin 5)) ∈ C5 :=
  ⟨(0 : ℤ), by simp⟩

theorem rot5_pow2_mem_C5 : rot5 ^ 2 ∈ C5 := ⟨(2 : ℤ), by norm_cast⟩
theorem rot5_pow3_mem_C5 : rot5 ^ 3 ∈ C5 := ⟨(3 : ℤ), by norm_cast⟩
theorem rot5_pow4_mem_C5 : rot5 ^ 4 ∈ C5 := ⟨(4 : ℤ), by norm_cast⟩

/-! ## Section IV — inv value propagation (noi §3.2) -/

theorem inv_succ_values (σ : Equiv.Perm (Fin 5))
    (h : ∀ i : Fin 5, σ⁻¹ (i + 1) = σ⁻¹ i + 1) :
    σ⁻¹ 1 = σ⁻¹ 0 + 1 ∧
    σ⁻¹ 2 = σ⁻¹ 0 + 2 ∧
    σ⁻¹ 3 = σ⁻¹ 0 + 3 ∧
    σ⁻¹ 4 = σ⁻¹ 0 + 4 := by
  have h_zeroAdd : (0 : Fin 5) + 1 = 1 := by decide
  have h_oneAdd  : (1 : Fin 5) + 1 = 2 := by decide
  have h_twoAdd  : (2 : Fin 5) + 1 = 3 := by decide
  have h_threeAdd : (3 : Fin 5) + 1 = 4 := by decide
  have h1 : σ⁻¹ 1 = σ⁻¹ 0 + 1 := by
    have := h 0
    rw [h_zeroAdd] at this
    exact this
  -- For h2, need `σ⁻¹ 0 + 1 + 1 = σ⁻¹ 0 + 2` in Fin 5. Case on σ⁻¹ 0's value.
  -- We use generalize + fin_cases to avoid free-var issues.
  have h2 : σ⁻¹ 2 = σ⁻¹ 0 + 2 := by
    have := h 1
    rw [h_oneAdd, h1] at this
    rw [this]
    -- Goal: σ⁻¹ 0 + 1 + 1 = σ⁻¹ 0 + 2. Introduce a fresh name for σ⁻¹ 0.
    generalize σ⁻¹ 0 = k0
    fin_cases k0 <;> decide
  have h3 : σ⁻¹ 3 = σ⁻¹ 0 + 3 := by
    have := h 2
    rw [h_twoAdd, h2] at this
    rw [this]
    generalize σ⁻¹ 0 = k0
    fin_cases k0 <;> decide
  have h4 : σ⁻¹ 4 = σ⁻¹ 0 + 4 := by
    have := h 3
    rw [h_threeAdd, h3] at this
    rw [this]
    generalize σ⁻¹ 0 = k0
    fin_cases k0 <;> decide
  exact ⟨h1, h2, h3, h4⟩

/-! ## Section PC — perm_inv_commutes_succ_mem_C5 (noi §3.3, 5-case) -/

theorem perm_inv_commutes_succ_mem_C5 (σ : Equiv.Perm (Fin 5))
    (h : ∀ i : Fin 5, σ⁻¹ (i + 1) = σ⁻¹ i + 1) :
    σ ∈ C5 := by
  obtain ⟨h1, h2, h3, h4⟩ := inv_succ_values σ h
  suffices hσinv : σ⁻¹ ∈ C5 by
    have : σ = σ⁻¹⁻¹ := (inv_inv σ).symm
    rw [this]
    exact C5.inv_mem hσinv
  -- Now: 5-case on σ⁻¹ 0. Use generalize to avoid `set` complications with fin_cases.
  -- Create a hypothesis hk0 : σ⁻¹ 0 = k0 for each concrete k0.
  -- Strategy: rcases (σ⁻¹ 0) with rw-chain.
  have hk0_iff : σ⁻¹ 0 = 0 ∨ σ⁻¹ 0 = 1 ∨ σ⁻¹ 0 = 2 ∨ σ⁻¹ 0 = 3 ∨ σ⁻¹ 0 = 4 := by
    generalize σ⁻¹ 0 = k0
    fin_cases k0 <;> tauto
  rcases hk0_iff with hk | hk | hk | hk | hk
  · -- σ⁻¹ 0 = 0 → σ⁻¹ = 1
    have hInv : σ⁻¹ = (1 : Equiv.Perm (Fin 5)) := by
      apply Equiv.Perm.ext; intro i; fin_cases i
      · show σ⁻¹ 0 = (1 : Equiv.Perm (Fin 5)) 0
        rw [hk]; decide
      · show σ⁻¹ 1 = (1 : Equiv.Perm (Fin 5)) 1
        rw [h1, hk]; decide
      · show σ⁻¹ 2 = (1 : Equiv.Perm (Fin 5)) 2
        rw [h2, hk]; decide
      · show σ⁻¹ 3 = (1 : Equiv.Perm (Fin 5)) 3
        rw [h3, hk]; decide
      · show σ⁻¹ 4 = (1 : Equiv.Perm (Fin 5)) 4
        rw [h4, hk]; decide
    rw [hInv]; exact one_mem_C5
  · -- σ⁻¹ 0 = 1 → σ⁻¹ = rot5
    have hInv : σ⁻¹ = rot5 := by
      apply Equiv.Perm.ext; intro i; fin_cases i
      · show σ⁻¹ 0 = rot5 0
        rw [hk]; decide
      · show σ⁻¹ 1 = rot5 1
        rw [h1, hk]; decide
      · show σ⁻¹ 2 = rot5 2
        rw [h2, hk]; decide
      · show σ⁻¹ 3 = rot5 3
        rw [h3, hk]; decide
      · show σ⁻¹ 4 = rot5 4
        rw [h4, hk]; decide
    rw [hInv]; exact rot5_mem_C5
  · -- σ⁻¹ 0 = 2 → σ⁻¹ = rot5^2
    have hInv : σ⁻¹ = rot5 ^ 2 := by
      apply Equiv.Perm.ext; intro i; fin_cases i
      · show σ⁻¹ 0 = (rot5 ^ 2) 0
        rw [hk]; decide
      · show σ⁻¹ 1 = (rot5 ^ 2) 1
        rw [h1, hk]; decide
      · show σ⁻¹ 2 = (rot5 ^ 2) 2
        rw [h2, hk]; decide
      · show σ⁻¹ 3 = (rot5 ^ 2) 3
        rw [h3, hk]; decide
      · show σ⁻¹ 4 = (rot5 ^ 2) 4
        rw [h4, hk]; decide
    rw [hInv]; exact rot5_pow2_mem_C5
  · -- σ⁻¹ 0 = 3 → σ⁻¹ = rot5^3
    have hInv : σ⁻¹ = rot5 ^ 3 := by
      apply Equiv.Perm.ext; intro i; fin_cases i
      · show σ⁻¹ 0 = (rot5 ^ 3) 0
        rw [hk]; decide
      · show σ⁻¹ 1 = (rot5 ^ 3) 1
        rw [h1, hk]; decide
      · show σ⁻¹ 2 = (rot5 ^ 3) 2
        rw [h2, hk]; decide
      · show σ⁻¹ 3 = (rot5 ^ 3) 3
        rw [h3, hk]; decide
      · show σ⁻¹ 4 = (rot5 ^ 3) 4
        rw [h4, hk]; decide
    rw [hInv]; exact rot5_pow3_mem_C5
  · -- σ⁻¹ 0 = 4 → σ⁻¹ = rot5^4
    have hInv : σ⁻¹ = rot5 ^ 4 := by
      apply Equiv.Perm.ext; intro i; fin_cases i
      · show σ⁻¹ 0 = (rot5 ^ 4) 0
        rw [hk]; decide
      · show σ⁻¹ 1 = (rot5 ^ 4) 1
        rw [h1, hk]; decide
      · show σ⁻¹ 2 = (rot5 ^ 4) 2
        rw [h2, hk]; decide
      · show σ⁻¹ 3 = (rot5 ^ 4) 3
        rw [h3, hk]; decide
      · show σ⁻¹ 4 = (rot5 ^ 4) 4
        rw [h4, hk]; decide
    rw [hInv]; exact rot5_pow4_mem_C5

/-! ## Section GS — graphStab → succ-commute (noi §3.1) -/

/-- For every `i : Fin 5`, exhibit `g ∈ C5` with `g⁻¹ 0 = i`. -/
theorem C5_witness_of_index (i : Fin 5) :
    ∃ g : C5, (g : Equiv.Perm (Fin 5))⁻¹ 0 = i := by
  fin_cases i
  · -- i = 0: g = 1
    refine ⟨⟨1, one_mem_C5⟩, ?_⟩
    show (1 : Equiv.Perm (Fin 5))⁻¹ 0 = ⟨0, by decide⟩
    decide
  · -- i = 1: g = rot5⁻¹, g⁻¹ = rot5, rot5 0 = 1
    refine ⟨⟨rot5⁻¹, C5.inv_mem rot5_mem_C5⟩, ?_⟩
    show (rot5⁻¹)⁻¹ 0 = ⟨1, by decide⟩
    rw [inv_inv]
    decide
  · -- i = 2: g⁻¹ = rot5^2
    refine ⟨⟨(rot5⁻¹) ^ 2, C5.pow_mem (C5.inv_mem rot5_mem_C5) 2⟩, ?_⟩
    show ((rot5⁻¹) ^ 2)⁻¹ 0 = ⟨2, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot5⁻¹) ^ 3, C5.pow_mem (C5.inv_mem rot5_mem_C5) 3⟩, ?_⟩
    show ((rot5⁻¹) ^ 3)⁻¹ 0 = ⟨3, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot5⁻¹) ^ 4, C5.pow_mem (C5.inv_mem rot5_mem_C5) 4⟩, ?_⟩
    show ((rot5⁻¹) ^ 4)⁻¹ 0 = ⟨4, by decide⟩
    rw [inv_pow, inv_inv]
    decide

/-- Any σ preserving `orbitPairGraph C5 A B` has σ⁻¹ commuting with successor. -/
theorem C5_graphStab_gives_inv_succ (σ : Equiv.Perm (Fin 5))
    (hσPres : preservesPairwise
              (orbitPairGraph C5 (singleton 0) (singleton 1)) σ) :
    ∀ i : Fin 5, σ⁻¹ (i + 1) = σ⁻¹ i + 1 := by
  intro i
  -- Get g ∈ C5 with g⁻¹ 0 = i.
  obtain ⟨g, hg0⟩ := C5_witness_of_index i
  -- Then g⁻¹ 1 = i + 1 via C5_inv_maps_succ.
  have hg1 : (g : Equiv.Perm (Fin 5))⁻¹ 1 = i + 1 := by
    rw [C5_inv_maps_succ g, hg0]
  -- Edge (singleton i, singleton (i+1)) ∈ orbitPairGraph.
  have hEdge : (singleton i, singleton (i + 1))
               ∈ orbitPairGraph C5 (singleton 0) (singleton 1) := by
    refine ⟨g, ?_⟩
    apply Prod.ext
    · show singleton i = (singleton 0).rightAct (g : Equiv.Perm (Fin 5))
      rw [rightAct_singleton, hg0]
    · show singleton (i + 1) = (singleton 1).rightAct (g : Equiv.Perm (Fin 5))
      rw [rightAct_singleton, hg1]
  -- σ preserves this edge.
  have hEdgeσ := hσPres _ hEdge
  rw [rightAct_singleton, rightAct_singleton] at hEdgeσ
  obtain ⟨h, hh⟩ := hEdgeσ
  rw [rightAct_singleton, rightAct_singleton] at hh
  simp only [Prod.mk.injEq] at hh
  have hh_0 : σ⁻¹ i = (h : Equiv.Perm (Fin 5))⁻¹ 0 := singleton_injective hh.1
  have hh_1 : σ⁻¹ (i + 1) = (h : Equiv.Perm (Fin 5))⁻¹ 1 := singleton_injective hh.2
  rw [hh_1, C5_inv_maps_succ h, ← hh_0]

/-! ## Section GE — assemble C5_graphStab_exact -/

theorem C5_graphStab_exact :
    graphStabIn (outsideStab C5)
      (orbitPairGraph C5 (singleton 0) (singleton 1)) = C5 := by
  apply le_antisymm
  · -- graphStabIn ≤ C5
    intro σ ⟨_hσU, hσPres, _hσInvPres⟩
    exact perm_inv_commutes_succ_mem_C5 σ (C5_graphStab_gives_inv_succ σ hσPres)
  · -- C5 ≤ graphStabIn
    intro g hg
    refine ⟨le_outsideStab C5 hg, ?_, ?_⟩
    · intro p ⟨g', hg'p⟩
      refine ⟨g' * ⟨g, hg⟩, ?_⟩
      rw [hg'p]
      apply Prod.ext
      · show ((singleton 0).rightAct (g' : Equiv.Perm (Fin 5))).rightAct g =
             (singleton 0).rightAct ((g' * ⟨g, hg⟩ : C5) : Equiv.Perm (Fin 5))
        rw [← BoolSeq.rightAct_mul]
        rfl
      · show ((singleton 1).rightAct (g' : Equiv.Perm (Fin 5))).rightAct g =
             (singleton 1).rightAct ((g' * ⟨g, hg⟩ : C5) : Equiv.Perm (Fin 5))
        rw [← BoolSeq.rightAct_mul]
        rfl
    · intro p ⟨g', hg'p⟩
      have hginv : g⁻¹ ∈ C5 := C5.inv_mem hg
      refine ⟨g' * ⟨g⁻¹, hginv⟩, ?_⟩
      rw [hg'p]
      apply Prod.ext
      · show ((singleton 0).rightAct (g' : Equiv.Perm (Fin 5))).rightAct g⁻¹ =
             (singleton 0).rightAct ((g' * ⟨g⁻¹, hginv⟩ : C5) : Equiv.Perm (Fin 5))
        rw [← BoolSeq.rightAct_mul]
        rfl
      · show ((singleton 1).rightAct (g' : Equiv.Perm (Fin 5))).rightAct g⁻¹ =
             (singleton 1).rightAct ((g' * ⟨g⁻¹, hginv⟩ : C5) : Equiv.Perm (Fin 5))
        rw [← BoolSeq.rightAct_mul]
        rfl

/-! ## Section PK — packaged `C5_homPairCert` and `C5_recoverable` -/

/-- **`C5_homPairCert`** — Layer 4 concrete certificate for `C5`. -/
def C5_homPairCert : HomPairCert C5 where
  A := singleton 0
  B := singleton 1
  wellDefined := C5_wellDefined
  fpf := C5_fpf
  active := C5_active
  graphStab_exact := C5_graphStab_exact

/-- **`C5_recoverable`** — Layer 4 concrete `RecoverableActiveBaseSelection C5`. -/
theorem C5_recoverable : RecoverableActiveBaseSelection C5 :=
  homPair_to_recoverable_from_homPair C5_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts

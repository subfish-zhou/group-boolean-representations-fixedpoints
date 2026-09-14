import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.HomPairDischarge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-!
# Q2fpf/FiniteCerts/C7.lean

Exact finite recoverability certificate for the regular cyclic group of order
seven on `Fin 7`.

The certificate is the directed cycle orbital pair `({0}, {1})`.
-/

/-- Rotation permutation on `Fin 7`. -/
def rot7 : Equiv.Perm (Fin 7) := finRotate 7

/-- The regular cyclic group `C_7 ≤ Sym(Fin 7)`. -/
def C7 : Subgroup (Equiv.Perm (Fin 7)) := Subgroup.zpowers rot7

def singleton_c7 (i : Fin 7) : BoolSeq 7 := fun j => decide (j = i)

@[simp] theorem singleton_c7_apply (i j : Fin 7) :
    singleton_c7 i j = decide (j = i) := rfl

@[simp] theorem singleton_c7_apply_self (i : Fin 7) :
    singleton_c7 i i = true := by simp [singleton_c7]

theorem singleton_c7_injective : Function.Injective singleton_c7 := by
  intro i j h
  have := congrFun h i
  simp only [singleton_c7_apply_self, singleton_c7_apply] at this
  have hij : decide (i = j) = true := this.symm
  exact (decide_eq_true_iff).mp hij

theorem rightAct_singleton_c7 (i : Fin 7) (σ : Equiv.Perm (Fin 7)) :
    (singleton_c7 i).rightAct σ = singleton_c7 (σ⁻¹ i) := by
  funext j
  simp only [BoolSeq.rightAct_apply, singleton_c7_apply]
  congr 1
  apply propext
  exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
         fun h => by rw [h]; exact σ.apply_symm_apply i⟩

theorem rot7_apply (i : Fin 7) : rot7 i = i + 1 := by
  unfold rot7
  exact finRotate_succ_apply i

theorem rot7_no_fixed_point (i : Fin 7) : rot7 i ≠ i := by
  fin_cases i <;> decide

theorem rot7_inv_no_fixed_point (i : Fin 7) : rot7⁻¹ i ≠ i := by
  intro h
  apply rot7_no_fixed_point i
  have hi : rot7 (rot7⁻¹ i) = i := Equiv.apply_symm_apply rot7 i
  have := congrArg rot7 h
  rw [hi] at this
  exact this.symm

theorem rot7_mem_C7 : rot7 ∈ C7 := Subgroup.mem_zpowers rot7

theorem C7_inv_maps_succ (g : C7) :
    (g : Equiv.Perm (Fin 7))⁻¹ 1 = (g : Equiv.Perm (Fin 7))⁻¹ 0 + 1 := by
  obtain ⟨n, hn⟩ := g.property
  have hg_inv : (g : Equiv.Perm (Fin 7))⁻¹ = (rot7 ^ n)⁻¹ := by rw [← hn]
  rw [hg_inv]
  have h_comm : rot7 * (rot7 ^ n)⁻¹ = (rot7 ^ n)⁻¹ * rot7 :=
    ((Commute.self_zpow rot7 n).inv_right).eq
  have h_rot0 : rot7 (0 : Fin 7) = 1 := by decide
  have step2 : (rot7 ^ n)⁻¹ (rot7 0) = rot7 ((rot7 ^ n)⁻¹ 0) := by
    have := congrArg (fun p : Equiv.Perm (Fin 7) => p 0) h_comm.symm
    simp only [Equiv.Perm.mul_apply] at this
    exact this
  calc (rot7 ^ n)⁻¹ 1
      = (rot7 ^ n)⁻¹ (rot7 0) := by rw [h_rot0]
    _ = rot7 ((rot7 ^ n)⁻¹ 0) := step2
    _ = (rot7 ^ n)⁻¹ 0 + 1 := rot7_apply _

theorem C7_wellDefined :
    ∀ g h : C7, (singleton_c7 0).rightAct (g : Equiv.Perm (Fin 7))
              = (singleton_c7 0).rightAct (h : Equiv.Perm (Fin 7))
              → (singleton_c7 1).rightAct (g : Equiv.Perm (Fin 7))
              = (singleton_c7 1).rightAct (h : Equiv.Perm (Fin 7)) := by
  intro g h heq
  rw [rightAct_singleton_c7, rightAct_singleton_c7] at heq
  have heq_idx : (g : Equiv.Perm (Fin 7))⁻¹ 0 = (h : Equiv.Perm (Fin 7))⁻¹ 0 :=
    singleton_c7_injective heq
  rw [rightAct_singleton_c7, rightAct_singleton_c7]
  congr 1
  rw [C7_inv_maps_succ g, C7_inv_maps_succ h, heq_idx]

theorem C7_fpf :
    ∀ g : C7, (singleton_c7 0).rightAct (g : Equiv.Perm (Fin 7))
            ≠ (singleton_c7 1).rightAct (g : Equiv.Perm (Fin 7)) := by
  intro g heq
  rw [rightAct_singleton_c7, rightAct_singleton_c7] at heq
  have hidx : (g : Equiv.Perm (Fin 7))⁻¹ 0 = (g : Equiv.Perm (Fin 7))⁻¹ 1 :=
    singleton_c7_injective heq
  have : (0 : Fin 7) = 1 := (g : Equiv.Perm (Fin 7))⁻¹.injective hidx
  exact absurd this (by decide)

theorem C7_active :
    ∀ g : C7, (singleton_c7 1).rightAct (g : Equiv.Perm (Fin 7)) ∉ fullyFixed C7 := by
  intro g hFix
  have h := hFix rot7 rot7_mem_C7
  rw [← BoolSeq.rightAct_mul] at h
  rw [rightAct_singleton_c7, rightAct_singleton_c7] at h
  have hidx : ((g : Equiv.Perm (Fin 7)) * rot7)⁻¹ 1 = (g : Equiv.Perm (Fin 7))⁻¹ 1 :=
    singleton_c7_injective h
  rw [mul_inv_rev, Equiv.Perm.mul_apply] at hidx
  exact rot7_inv_no_fixed_point _ hidx

theorem one_mem_C7 : (1 : Equiv.Perm (Fin 7)) ∈ C7 :=
  ⟨(0 : ℤ), by simp⟩

theorem inv_succ_values_c7 (σ : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, σ⁻¹ (i + 1) = σ⁻¹ i + 1) :
    σ⁻¹ 1 = σ⁻¹ 0 + 1 ∧
    σ⁻¹ 2 = σ⁻¹ 0 + 2 ∧
    σ⁻¹ 3 = σ⁻¹ 0 + 3 ∧
    σ⁻¹ 4 = σ⁻¹ 0 + 4 ∧
    σ⁻¹ 5 = σ⁻¹ 0 + 5 ∧
    σ⁻¹ 6 = σ⁻¹ 0 + 6 := by
  have h_zeroAdd : (0 : Fin 7) + 1 = 1 := by decide
  have h_oneAdd : (1 : Fin 7) + 1 = 2 := by decide
  have h_twoAdd : (2 : Fin 7) + 1 = 3 := by decide
  have h_threeAdd : (3 : Fin 7) + 1 = 4 := by decide
  have h_fourAdd : (4 : Fin 7) + 1 = 5 := by decide
  have h_fiveAdd : (5 : Fin 7) + 1 = 6 := by decide
  have h1 : σ⁻¹ 1 = σ⁻¹ 0 + 1 := by
    have := h 0
    rw [h_zeroAdd] at this
    exact this
  have h2 : σ⁻¹ 2 = σ⁻¹ 0 + 2 := by
    have := h 1
    rw [h_oneAdd, h1] at this
    rw [this]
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
  have h5 : σ⁻¹ 5 = σ⁻¹ 0 + 5 := by
    have := h 4
    rw [h_fourAdd, h4] at this
    rw [this]
    generalize σ⁻¹ 0 = k0
    fin_cases k0 <;> decide
  have h6 : σ⁻¹ 6 = σ⁻¹ 0 + 6 := by
    have := h 5
    rw [h_fiveAdd, h5] at this
    rw [this]
    generalize σ⁻¹ 0 = k0
    fin_cases k0 <;> decide
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem perm_inv_commutes_succ_mem_C7 (σ : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, σ⁻¹ (i + 1) = σ⁻¹ i + 1) :
    σ ∈ C7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inv_succ_values_c7 σ h
  suffices hσinv : σ⁻¹ ∈ C7 by
    have : σ = σ⁻¹⁻¹ := (inv_inv σ).symm
    rw [this]
    exact C7.inv_mem hσinv
  have hInv : σ⁻¹ = rot7 ^ (σ⁻¹ 0).val := by
    apply Equiv.Perm.ext
    intro i
    fin_cases i
    · show σ⁻¹ 0 = (rot7 ^ (σ⁻¹ 0).val) 0
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 1 = (rot7 ^ (σ⁻¹ 0).val) 1
      rw [h1]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 2 = (rot7 ^ (σ⁻¹ 0).val) 2
      rw [h2]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 3 = (rot7 ^ (σ⁻¹ 0).val) 3
      rw [h3]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 4 = (rot7 ^ (σ⁻¹ 0).val) 4
      rw [h4]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 5 = (rot7 ^ (σ⁻¹ 0).val) 5
      rw [h5]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 6 = (rot7 ^ (σ⁻¹ 0).val) 6
      rw [h6]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
  rw [hInv]
  exact C7.pow_mem rot7_mem_C7 (σ⁻¹ 0).val

theorem C7_witness_of_index (i : Fin 7) :
    ∃ g : C7, (g : Equiv.Perm (Fin 7))⁻¹ 0 = i := by
  fin_cases i
  · refine ⟨⟨1, one_mem_C7⟩, ?_⟩
    show (1 : Equiv.Perm (Fin 7))⁻¹ 0 = ⟨0, by decide⟩
    decide
  · refine ⟨⟨rot7⁻¹, C7.inv_mem rot7_mem_C7⟩, ?_⟩
    show (rot7⁻¹)⁻¹ 0 = ⟨1, by decide⟩
    rw [inv_inv]
    decide
  · refine ⟨⟨(rot7⁻¹) ^ 2, C7.pow_mem (C7.inv_mem rot7_mem_C7) 2⟩, ?_⟩
    show ((rot7⁻¹) ^ 2)⁻¹ 0 = ⟨2, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot7⁻¹) ^ 3, C7.pow_mem (C7.inv_mem rot7_mem_C7) 3⟩, ?_⟩
    show ((rot7⁻¹) ^ 3)⁻¹ 0 = ⟨3, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot7⁻¹) ^ 4, C7.pow_mem (C7.inv_mem rot7_mem_C7) 4⟩, ?_⟩
    show ((rot7⁻¹) ^ 4)⁻¹ 0 = ⟨4, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot7⁻¹) ^ 5, C7.pow_mem (C7.inv_mem rot7_mem_C7) 5⟩, ?_⟩
    show ((rot7⁻¹) ^ 5)⁻¹ 0 = ⟨5, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot7⁻¹) ^ 6, C7.pow_mem (C7.inv_mem rot7_mem_C7) 6⟩, ?_⟩
    show ((rot7⁻¹) ^ 6)⁻¹ 0 = ⟨6, by decide⟩
    rw [inv_pow, inv_inv]
    decide

theorem C7_graphStab_gives_inv_succ (σ : Equiv.Perm (Fin 7))
    (hσPres : preservesPairwise
              (orbitPairGraph C7 (singleton_c7 0) (singleton_c7 1)) σ) :
    ∀ i : Fin 7, σ⁻¹ (i + 1) = σ⁻¹ i + 1 := by
  intro i
  obtain ⟨g, hg0⟩ := C7_witness_of_index i
  have hg1 : (g : Equiv.Perm (Fin 7))⁻¹ 1 = i + 1 := by
    rw [C7_inv_maps_succ g, hg0]
  have hEdge : (singleton_c7 i, singleton_c7 (i + 1))
               ∈ orbitPairGraph C7 (singleton_c7 0) (singleton_c7 1) := by
    refine ⟨g, ?_⟩
    apply Prod.ext
    · show singleton_c7 i = (singleton_c7 0).rightAct (g : Equiv.Perm (Fin 7))
      rw [rightAct_singleton_c7, hg0]
    · show singleton_c7 (i + 1) = (singleton_c7 1).rightAct (g : Equiv.Perm (Fin 7))
      rw [rightAct_singleton_c7, hg1]
  have hEdgeσ := hσPres _ hEdge
  rw [rightAct_singleton_c7, rightAct_singleton_c7] at hEdgeσ
  obtain ⟨h, hh⟩ := hEdgeσ
  rw [rightAct_singleton_c7, rightAct_singleton_c7] at hh
  simp only [Prod.mk.injEq] at hh
  have hh_0 : σ⁻¹ i = (h : Equiv.Perm (Fin 7))⁻¹ 0 := singleton_c7_injective hh.1
  have hh_1 : σ⁻¹ (i + 1) = (h : Equiv.Perm (Fin 7))⁻¹ 1 := singleton_c7_injective hh.2
  rw [hh_1, C7_inv_maps_succ h, ← hh_0]

theorem C7_graphStab_exact :
    graphStabIn (outsideStab C7)
      (orbitPairGraph C7 (singleton_c7 0) (singleton_c7 1)) = C7 := by
  apply le_antisymm
  · intro σ ⟨_hσU, hσPres, _hσInvPres⟩
    exact perm_inv_commutes_succ_mem_C7 σ (C7_graphStab_gives_inv_succ σ hσPres)
  · intro g hg
    refine ⟨le_outsideStab C7 hg, ?_, ?_⟩
    · intro p ⟨g', hg'p⟩
      refine ⟨g' * ⟨g, hg⟩, ?_⟩
      rw [hg'p]
      apply Prod.ext
      · rw [← BoolSeq.rightAct_mul]
        rfl
      · rw [← BoolSeq.rightAct_mul]
        rfl
    · intro p ⟨g', hg'p⟩
      have hginv : g⁻¹ ∈ C7 := C7.inv_mem hg
      refine ⟨g' * ⟨g⁻¹, hginv⟩, ?_⟩
      rw [hg'p]
      apply Prod.ext
      · rw [← BoolSeq.rightAct_mul]
        rfl
      · rw [← BoolSeq.rightAct_mul]
        rfl

def C7_homPairCert : HomPairCert C7 where
  A := singleton_c7 0
  B := singleton_c7 1
  wellDefined := C7_wellDefined
  fpf := C7_fpf
  active := C7_active
  graphStab_exact := C7_graphStab_exact

theorem C7_recoverable : RecoverableActiveBaseSelection C7 :=
  homPair_to_recoverable_from_homPair C7_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts

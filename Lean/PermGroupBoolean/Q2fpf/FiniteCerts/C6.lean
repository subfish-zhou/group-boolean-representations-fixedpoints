import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.HomPairDischarge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-!
# Q2fpf/FiniteCerts/C6.lean

Exact finite recoverability certificate for the regular cyclic group of order
six on `Fin 6`.

The certificate is the directed cycle orbital pair `({0}, {1})`.
-/

/-- Rotation permutation on `Fin 6`. -/
def rot6 : Equiv.Perm (Fin 6) := finRotate 6

/-- The regular cyclic group `C_6 ≤ Sym(Fin 6)`. -/
def C6 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.zpowers rot6

def singleton_c6 (i : Fin 6) : BoolSeq 6 := fun j => decide (j = i)

@[simp] theorem singleton_c6_apply (i j : Fin 6) :
    singleton_c6 i j = decide (j = i) := rfl

@[simp] theorem singleton_c6_apply_self (i : Fin 6) :
    singleton_c6 i i = true := by simp [singleton_c6]

theorem singleton_c6_injective : Function.Injective singleton_c6 := by
  intro i j h
  have := congrFun h i
  simp only [singleton_c6_apply_self, singleton_c6_apply] at this
  have hij : decide (i = j) = true := this.symm
  exact (decide_eq_true_iff).mp hij

theorem rightAct_singleton_c6 (i : Fin 6) (σ : Equiv.Perm (Fin 6)) :
    (singleton_c6 i).rightAct σ = singleton_c6 (σ⁻¹ i) := by
  funext j
  simp only [BoolSeq.rightAct_apply, singleton_c6_apply]
  congr 1
  apply propext
  exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
         fun h => by rw [h]; exact σ.apply_symm_apply i⟩

theorem rot6_apply (i : Fin 6) : rot6 i = i + 1 := by
  unfold rot6
  exact finRotate_succ_apply i

theorem rot6_no_fixed_point (i : Fin 6) : rot6 i ≠ i := by
  fin_cases i <;> decide

theorem rot6_inv_no_fixed_point (i : Fin 6) : rot6⁻¹ i ≠ i := by
  intro h
  apply rot6_no_fixed_point i
  have hi : rot6 (rot6⁻¹ i) = i := Equiv.apply_symm_apply rot6 i
  have := congrArg rot6 h
  rw [hi] at this
  exact this.symm

theorem rot6_mem_C6 : rot6 ∈ C6 := Subgroup.mem_zpowers rot6

theorem C6_inv_maps_succ (g : C6) :
    (g : Equiv.Perm (Fin 6))⁻¹ 1 = (g : Equiv.Perm (Fin 6))⁻¹ 0 + 1 := by
  obtain ⟨n, hn⟩ := g.property
  have hg_inv : (g : Equiv.Perm (Fin 6))⁻¹ = (rot6 ^ n)⁻¹ := by rw [← hn]
  rw [hg_inv]
  have h_comm : rot6 * (rot6 ^ n)⁻¹ = (rot6 ^ n)⁻¹ * rot6 :=
    ((Commute.self_zpow rot6 n).inv_right).eq
  have h_rot0 : rot6 (0 : Fin 6) = 1 := by decide
  have step2 : (rot6 ^ n)⁻¹ (rot6 0) = rot6 ((rot6 ^ n)⁻¹ 0) := by
    have := congrArg (fun p : Equiv.Perm (Fin 6) => p 0) h_comm.symm
    simp only [Equiv.Perm.mul_apply] at this
    exact this
  calc (rot6 ^ n)⁻¹ 1
      = (rot6 ^ n)⁻¹ (rot6 0) := by rw [h_rot0]
    _ = rot6 ((rot6 ^ n)⁻¹ 0) := step2
    _ = (rot6 ^ n)⁻¹ 0 + 1 := rot6_apply _

theorem C6_wellDefined :
    ∀ g h : C6, (singleton_c6 0).rightAct (g : Equiv.Perm (Fin 6))
              = (singleton_c6 0).rightAct (h : Equiv.Perm (Fin 6))
              → (singleton_c6 1).rightAct (g : Equiv.Perm (Fin 6))
              = (singleton_c6 1).rightAct (h : Equiv.Perm (Fin 6)) := by
  intro g h heq
  rw [rightAct_singleton_c6, rightAct_singleton_c6] at heq
  have heq_idx : (g : Equiv.Perm (Fin 6))⁻¹ 0 = (h : Equiv.Perm (Fin 6))⁻¹ 0 :=
    singleton_c6_injective heq
  rw [rightAct_singleton_c6, rightAct_singleton_c6]
  congr 1
  rw [C6_inv_maps_succ g, C6_inv_maps_succ h, heq_idx]

theorem C6_fpf :
    ∀ g : C6, (singleton_c6 0).rightAct (g : Equiv.Perm (Fin 6))
            ≠ (singleton_c6 1).rightAct (g : Equiv.Perm (Fin 6)) := by
  intro g heq
  rw [rightAct_singleton_c6, rightAct_singleton_c6] at heq
  have hidx : (g : Equiv.Perm (Fin 6))⁻¹ 0 = (g : Equiv.Perm (Fin 6))⁻¹ 1 :=
    singleton_c6_injective heq
  have : (0 : Fin 6) = 1 := (g : Equiv.Perm (Fin 6))⁻¹.injective hidx
  exact absurd this (by decide)

theorem C6_active :
    ∀ g : C6, (singleton_c6 1).rightAct (g : Equiv.Perm (Fin 6)) ∉ fullyFixed C6 := by
  intro g hFix
  have h := hFix rot6 rot6_mem_C6
  rw [← BoolSeq.rightAct_mul] at h
  rw [rightAct_singleton_c6, rightAct_singleton_c6] at h
  have hidx : ((g : Equiv.Perm (Fin 6)) * rot6)⁻¹ 1 = (g : Equiv.Perm (Fin 6))⁻¹ 1 :=
    singleton_c6_injective h
  rw [mul_inv_rev, Equiv.Perm.mul_apply] at hidx
  exact rot6_inv_no_fixed_point _ hidx

theorem one_mem_C6 : (1 : Equiv.Perm (Fin 6)) ∈ C6 :=
  ⟨(0 : ℤ), by simp⟩

theorem inv_succ_values_c6 (σ : Equiv.Perm (Fin 6))
    (h : ∀ i : Fin 6, σ⁻¹ (i + 1) = σ⁻¹ i + 1) :
    σ⁻¹ 1 = σ⁻¹ 0 + 1 ∧
    σ⁻¹ 2 = σ⁻¹ 0 + 2 ∧
    σ⁻¹ 3 = σ⁻¹ 0 + 3 ∧
    σ⁻¹ 4 = σ⁻¹ 0 + 4 ∧
    σ⁻¹ 5 = σ⁻¹ 0 + 5 := by
  have h_zeroAdd : (0 : Fin 6) + 1 = 1 := by decide
  have h_oneAdd : (1 : Fin 6) + 1 = 2 := by decide
  have h_twoAdd : (2 : Fin 6) + 1 = 3 := by decide
  have h_threeAdd : (3 : Fin 6) + 1 = 4 := by decide
  have h_fourAdd : (4 : Fin 6) + 1 = 5 := by decide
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
  exact ⟨h1, h2, h3, h4, h5⟩

theorem perm_inv_commutes_succ_mem_C6 (σ : Equiv.Perm (Fin 6))
    (h : ∀ i : Fin 6, σ⁻¹ (i + 1) = σ⁻¹ i + 1) :
    σ ∈ C6 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_succ_values_c6 σ h
  suffices hσinv : σ⁻¹ ∈ C6 by
    have : σ = σ⁻¹⁻¹ := (inv_inv σ).symm
    rw [this]
    exact C6.inv_mem hσinv
  have hInv : σ⁻¹ = rot6 ^ (σ⁻¹ 0).val := by
    apply Equiv.Perm.ext
    intro i
    fin_cases i
    · show σ⁻¹ 0 = (rot6 ^ (σ⁻¹ 0).val) 0
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 1 = (rot6 ^ (σ⁻¹ 0).val) 1
      rw [h1]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 2 = (rot6 ^ (σ⁻¹ 0).val) 2
      rw [h2]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 3 = (rot6 ^ (σ⁻¹ 0).val) 3
      rw [h3]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 4 = (rot6 ^ (σ⁻¹ 0).val) 4
      rw [h4]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
    · show σ⁻¹ 5 = (rot6 ^ (σ⁻¹ 0).val) 5
      rw [h5]
      generalize σ⁻¹ 0 = k0
      fin_cases k0 <;> decide
  rw [hInv]
  exact C6.pow_mem rot6_mem_C6 (σ⁻¹ 0).val

theorem C6_witness_of_index (i : Fin 6) :
    ∃ g : C6, (g : Equiv.Perm (Fin 6))⁻¹ 0 = i := by
  fin_cases i
  · refine ⟨⟨1, one_mem_C6⟩, ?_⟩
    show (1 : Equiv.Perm (Fin 6))⁻¹ 0 = ⟨0, by decide⟩
    decide
  · refine ⟨⟨rot6⁻¹, C6.inv_mem rot6_mem_C6⟩, ?_⟩
    show (rot6⁻¹)⁻¹ 0 = ⟨1, by decide⟩
    rw [inv_inv]
    decide
  · refine ⟨⟨(rot6⁻¹) ^ 2, C6.pow_mem (C6.inv_mem rot6_mem_C6) 2⟩, ?_⟩
    show ((rot6⁻¹) ^ 2)⁻¹ 0 = ⟨2, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot6⁻¹) ^ 3, C6.pow_mem (C6.inv_mem rot6_mem_C6) 3⟩, ?_⟩
    show ((rot6⁻¹) ^ 3)⁻¹ 0 = ⟨3, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot6⁻¹) ^ 4, C6.pow_mem (C6.inv_mem rot6_mem_C6) 4⟩, ?_⟩
    show ((rot6⁻¹) ^ 4)⁻¹ 0 = ⟨4, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot6⁻¹) ^ 5, C6.pow_mem (C6.inv_mem rot6_mem_C6) 5⟩, ?_⟩
    show ((rot6⁻¹) ^ 5)⁻¹ 0 = ⟨5, by decide⟩
    rw [inv_pow, inv_inv]
    decide

theorem C6_graphStab_gives_inv_succ (σ : Equiv.Perm (Fin 6))
    (hσPres : preservesPairwise
              (orbitPairGraph C6 (singleton_c6 0) (singleton_c6 1)) σ) :
    ∀ i : Fin 6, σ⁻¹ (i + 1) = σ⁻¹ i + 1 := by
  intro i
  obtain ⟨g, hg0⟩ := C6_witness_of_index i
  have hg1 : (g : Equiv.Perm (Fin 6))⁻¹ 1 = i + 1 := by
    rw [C6_inv_maps_succ g, hg0]
  have hEdge : (singleton_c6 i, singleton_c6 (i + 1))
               ∈ orbitPairGraph C6 (singleton_c6 0) (singleton_c6 1) := by
    refine ⟨g, ?_⟩
    apply Prod.ext
    · show singleton_c6 i = (singleton_c6 0).rightAct (g : Equiv.Perm (Fin 6))
      rw [rightAct_singleton_c6, hg0]
    · show singleton_c6 (i + 1) = (singleton_c6 1).rightAct (g : Equiv.Perm (Fin 6))
      rw [rightAct_singleton_c6, hg1]
  have hEdgeσ := hσPres _ hEdge
  rw [rightAct_singleton_c6, rightAct_singleton_c6] at hEdgeσ
  obtain ⟨h, hh⟩ := hEdgeσ
  rw [rightAct_singleton_c6, rightAct_singleton_c6] at hh
  simp only [Prod.mk.injEq] at hh
  have hh_0 : σ⁻¹ i = (h : Equiv.Perm (Fin 6))⁻¹ 0 := singleton_c6_injective hh.1
  have hh_1 : σ⁻¹ (i + 1) = (h : Equiv.Perm (Fin 6))⁻¹ 1 := singleton_c6_injective hh.2
  rw [hh_1, C6_inv_maps_succ h, ← hh_0]

theorem C6_graphStab_exact :
    graphStabIn (outsideStab C6)
      (orbitPairGraph C6 (singleton_c6 0) (singleton_c6 1)) = C6 := by
  apply le_antisymm
  · intro σ ⟨_hσU, hσPres, _hσInvPres⟩
    exact perm_inv_commutes_succ_mem_C6 σ (C6_graphStab_gives_inv_succ σ hσPres)
  · intro g hg
    refine ⟨le_outsideStab C6 hg, ?_, ?_⟩
    · intro p ⟨g', hg'p⟩
      refine ⟨g' * ⟨g, hg⟩, ?_⟩
      rw [hg'p]
      apply Prod.ext
      · rw [← BoolSeq.rightAct_mul]
        rfl
      · rw [← BoolSeq.rightAct_mul]
        rfl
    · intro p ⟨g', hg'p⟩
      have hginv : g⁻¹ ∈ C6 := C6.inv_mem hg
      refine ⟨g' * ⟨g⁻¹, hginv⟩, ?_⟩
      rw [hg'p]
      apply Prod.ext
      · rw [← BoolSeq.rightAct_mul]
        rfl
      · rw [← BoolSeq.rightAct_mul]
        rfl

def C6_homPairCert : HomPairCert C6 where
  A := singleton_c6 0
  B := singleton_c6 1
  wellDefined := C6_wellDefined
  fpf := C6_fpf
  active := C6_active
  graphStab_exact := C6_graphStab_exact

theorem C6_recoverable : RecoverableActiveBaseSelection C6 :=
  homPair_to_recoverable_from_homPair C6_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts

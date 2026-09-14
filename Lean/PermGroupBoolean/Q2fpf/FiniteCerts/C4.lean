import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.HomPairDischarge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-!
# Q2fpf/FiniteCerts/C4.lean

Exact finite recoverability certificate for the regular cyclic group of order
four on `Fin 4`.

The certificate is the directed cycle orbital pair `({0}, {1})`.
-/

/-- Rotation permutation on `Fin 4`. -/
def rot4 : Equiv.Perm (Fin 4) := finRotate 4

/-- The regular cyclic group `C_4 ≤ Sym(Fin 4)`. -/
def C4 : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers rot4

def singleton_c4 (i : Fin 4) : BoolSeq 4 := fun j => decide (j = i)

@[simp] theorem singleton_c4_apply (i j : Fin 4) :
    singleton_c4 i j = decide (j = i) := rfl

@[simp] theorem singleton_c4_apply_self (i : Fin 4) :
    singleton_c4 i i = true := by simp [singleton_c4]

theorem singleton_c4_injective : Function.Injective singleton_c4 := by
  intro i j h
  have := congrFun h i
  simp only [singleton_c4_apply_self, singleton_c4_apply] at this
  have hij : decide (i = j) = true := this.symm
  exact (decide_eq_true_iff).mp hij

theorem rightAct_singleton_c4 (i : Fin 4) (σ : Equiv.Perm (Fin 4)) :
    (singleton_c4 i).rightAct σ = singleton_c4 (σ⁻¹ i) := by
  funext j
  simp only [BoolSeq.rightAct_apply, singleton_c4_apply]
  congr 1
  apply propext
  exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
         fun h => by rw [h]; exact σ.apply_symm_apply i⟩

theorem rot4_apply (i : Fin 4) : rot4 i = i + 1 := by
  unfold rot4
  exact finRotate_succ_apply i

theorem rot4_no_fixed_point (i : Fin 4) : rot4 i ≠ i := by
  fin_cases i <;> decide

theorem rot4_inv_no_fixed_point (i : Fin 4) : rot4⁻¹ i ≠ i := by
  intro h
  apply rot4_no_fixed_point i
  have hi : rot4 (rot4⁻¹ i) = i := Equiv.apply_symm_apply rot4 i
  have := congrArg rot4 h
  rw [hi] at this
  exact this.symm

theorem rot4_mem_C4 : rot4 ∈ C4 := Subgroup.mem_zpowers rot4

theorem C4_inv_maps_succ (g : C4) :
    (g : Equiv.Perm (Fin 4))⁻¹ 1 = (g : Equiv.Perm (Fin 4))⁻¹ 0 + 1 := by
  obtain ⟨n, hn⟩ := g.property
  have hg_inv : (g : Equiv.Perm (Fin 4))⁻¹ = (rot4 ^ n)⁻¹ := by rw [← hn]
  rw [hg_inv]
  have h_comm : rot4 * (rot4 ^ n)⁻¹ = (rot4 ^ n)⁻¹ * rot4 :=
    ((Commute.self_zpow rot4 n).inv_right).eq
  have h_rot0 : rot4 (0 : Fin 4) = 1 := by decide
  have step2 : (rot4 ^ n)⁻¹ (rot4 0) = rot4 ((rot4 ^ n)⁻¹ 0) := by
    have := congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h_comm.symm
    simp only [Equiv.Perm.mul_apply] at this
    exact this
  calc (rot4 ^ n)⁻¹ 1
      = (rot4 ^ n)⁻¹ (rot4 0) := by rw [h_rot0]
    _ = rot4 ((rot4 ^ n)⁻¹ 0) := step2
    _ = (rot4 ^ n)⁻¹ 0 + 1 := rot4_apply _

theorem C4_wellDefined :
    ∀ g h : C4, (singleton_c4 0).rightAct (g : Equiv.Perm (Fin 4))
              = (singleton_c4 0).rightAct (h : Equiv.Perm (Fin 4))
              → (singleton_c4 1).rightAct (g : Equiv.Perm (Fin 4))
              = (singleton_c4 1).rightAct (h : Equiv.Perm (Fin 4)) := by
  intro g h heq
  rw [rightAct_singleton_c4, rightAct_singleton_c4] at heq
  have heq_idx : (g : Equiv.Perm (Fin 4))⁻¹ 0 = (h : Equiv.Perm (Fin 4))⁻¹ 0 :=
    singleton_c4_injective heq
  rw [rightAct_singleton_c4, rightAct_singleton_c4]
  congr 1
  rw [C4_inv_maps_succ g, C4_inv_maps_succ h, heq_idx]

theorem C4_fpf :
    ∀ g : C4, (singleton_c4 0).rightAct (g : Equiv.Perm (Fin 4))
            ≠ (singleton_c4 1).rightAct (g : Equiv.Perm (Fin 4)) := by
  intro g heq
  rw [rightAct_singleton_c4, rightAct_singleton_c4] at heq
  have hidx : (g : Equiv.Perm (Fin 4))⁻¹ 0 = (g : Equiv.Perm (Fin 4))⁻¹ 1 :=
    singleton_c4_injective heq
  have : (0 : Fin 4) = 1 := (g : Equiv.Perm (Fin 4))⁻¹.injective hidx
  exact absurd this (by decide)

theorem C4_active :
    ∀ g : C4, (singleton_c4 1).rightAct (g : Equiv.Perm (Fin 4)) ∉ fullyFixed C4 := by
  intro g hFix
  have h := hFix rot4 rot4_mem_C4
  rw [← BoolSeq.rightAct_mul] at h
  rw [rightAct_singleton_c4, rightAct_singleton_c4] at h
  have hidx : ((g : Equiv.Perm (Fin 4)) * rot4)⁻¹ 1 = (g : Equiv.Perm (Fin 4))⁻¹ 1 :=
    singleton_c4_injective h
  rw [mul_inv_rev, Equiv.Perm.mul_apply] at hidx
  exact rot4_inv_no_fixed_point _ hidx

theorem one_mem_C4 : (1 : Equiv.Perm (Fin 4)) ∈ C4 :=
  ⟨(0 : ℤ), by simp⟩

theorem rot4_pow2_mem_C4 : rot4 ^ 2 ∈ C4 := ⟨(2 : ℤ), by norm_cast⟩
theorem rot4_pow3_mem_C4 : rot4 ^ 3 ∈ C4 := ⟨(3 : ℤ), by norm_cast⟩

theorem inv_succ_values_c4 (σ : Equiv.Perm (Fin 4))
    (h : ∀ i : Fin 4, σ⁻¹ (i + 1) = σ⁻¹ i + 1) :
    σ⁻¹ 1 = σ⁻¹ 0 + 1 ∧
    σ⁻¹ 2 = σ⁻¹ 0 + 2 ∧
    σ⁻¹ 3 = σ⁻¹ 0 + 3 := by
  have h_zeroAdd : (0 : Fin 4) + 1 = 1 := by decide
  have h_oneAdd : (1 : Fin 4) + 1 = 2 := by decide
  have h_twoAdd : (2 : Fin 4) + 1 = 3 := by decide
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
  exact ⟨h1, h2, h3⟩

theorem perm_inv_commutes_succ_mem_C4 (σ : Equiv.Perm (Fin 4))
    (h : ∀ i : Fin 4, σ⁻¹ (i + 1) = σ⁻¹ i + 1) :
    σ ∈ C4 := by
  obtain ⟨h1, h2, h3⟩ := inv_succ_values_c4 σ h
  suffices hσinv : σ⁻¹ ∈ C4 by
    have : σ = σ⁻¹⁻¹ := (inv_inv σ).symm
    rw [this]
    exact C4.inv_mem hσinv
  have hk0_iff : σ⁻¹ 0 = 0 ∨ σ⁻¹ 0 = 1 ∨ σ⁻¹ 0 = 2 ∨ σ⁻¹ 0 = 3 := by
    generalize σ⁻¹ 0 = k0
    fin_cases k0 <;> tauto
  rcases hk0_iff with hk | hk | hk | hk
  · have hInv : σ⁻¹ = (1 : Equiv.Perm (Fin 4)) := by
      apply Equiv.Perm.ext
      intro i
      fin_cases i
      · show σ⁻¹ 0 = (1 : Equiv.Perm (Fin 4)) 0
        rw [hk]; decide
      · show σ⁻¹ 1 = (1 : Equiv.Perm (Fin 4)) 1
        rw [h1, hk]; decide
      · show σ⁻¹ 2 = (1 : Equiv.Perm (Fin 4)) 2
        rw [h2, hk]; decide
      · show σ⁻¹ 3 = (1 : Equiv.Perm (Fin 4)) 3
        rw [h3, hk]; decide
    rw [hInv]
    exact one_mem_C4
  · have hInv : σ⁻¹ = rot4 := by
      apply Equiv.Perm.ext
      intro i
      fin_cases i
      · show σ⁻¹ 0 = rot4 0
        rw [hk]; decide
      · show σ⁻¹ 1 = rot4 1
        rw [h1, hk]; decide
      · show σ⁻¹ 2 = rot4 2
        rw [h2, hk]; decide
      · show σ⁻¹ 3 = rot4 3
        rw [h3, hk]; decide
    rw [hInv]
    exact rot4_mem_C4
  · have hInv : σ⁻¹ = rot4 ^ 2 := by
      apply Equiv.Perm.ext
      intro i
      fin_cases i
      · show σ⁻¹ 0 = (rot4 ^ 2) 0
        rw [hk]; decide
      · show σ⁻¹ 1 = (rot4 ^ 2) 1
        rw [h1, hk]; decide
      · show σ⁻¹ 2 = (rot4 ^ 2) 2
        rw [h2, hk]; decide
      · show σ⁻¹ 3 = (rot4 ^ 2) 3
        rw [h3, hk]; decide
    rw [hInv]
    exact rot4_pow2_mem_C4
  · have hInv : σ⁻¹ = rot4 ^ 3 := by
      apply Equiv.Perm.ext
      intro i
      fin_cases i
      · show σ⁻¹ 0 = (rot4 ^ 3) 0
        rw [hk]; decide
      · show σ⁻¹ 1 = (rot4 ^ 3) 1
        rw [h1, hk]; decide
      · show σ⁻¹ 2 = (rot4 ^ 3) 2
        rw [h2, hk]; decide
      · show σ⁻¹ 3 = (rot4 ^ 3) 3
        rw [h3, hk]; decide
    rw [hInv]
    exact rot4_pow3_mem_C4

theorem C4_witness_of_index (i : Fin 4) :
    ∃ g : C4, (g : Equiv.Perm (Fin 4))⁻¹ 0 = i := by
  fin_cases i
  · refine ⟨⟨1, one_mem_C4⟩, ?_⟩
    show (1 : Equiv.Perm (Fin 4))⁻¹ 0 = ⟨0, by decide⟩
    decide
  · refine ⟨⟨rot4⁻¹, C4.inv_mem rot4_mem_C4⟩, ?_⟩
    show (rot4⁻¹)⁻¹ 0 = ⟨1, by decide⟩
    rw [inv_inv]
    decide
  · refine ⟨⟨(rot4⁻¹) ^ 2, C4.pow_mem (C4.inv_mem rot4_mem_C4) 2⟩, ?_⟩
    show ((rot4⁻¹) ^ 2)⁻¹ 0 = ⟨2, by decide⟩
    rw [inv_pow, inv_inv]
    decide
  · refine ⟨⟨(rot4⁻¹) ^ 3, C4.pow_mem (C4.inv_mem rot4_mem_C4) 3⟩, ?_⟩
    show ((rot4⁻¹) ^ 3)⁻¹ 0 = ⟨3, by decide⟩
    rw [inv_pow, inv_inv]
    decide

theorem C4_graphStab_gives_inv_succ (σ : Equiv.Perm (Fin 4))
    (hσPres : preservesPairwise
              (orbitPairGraph C4 (singleton_c4 0) (singleton_c4 1)) σ) :
    ∀ i : Fin 4, σ⁻¹ (i + 1) = σ⁻¹ i + 1 := by
  intro i
  obtain ⟨g, hg0⟩ := C4_witness_of_index i
  have hg1 : (g : Equiv.Perm (Fin 4))⁻¹ 1 = i + 1 := by
    rw [C4_inv_maps_succ g, hg0]
  have hEdge : (singleton_c4 i, singleton_c4 (i + 1))
               ∈ orbitPairGraph C4 (singleton_c4 0) (singleton_c4 1) := by
    refine ⟨g, ?_⟩
    apply Prod.ext
    · show singleton_c4 i = (singleton_c4 0).rightAct (g : Equiv.Perm (Fin 4))
      rw [rightAct_singleton_c4, hg0]
    · show singleton_c4 (i + 1) = (singleton_c4 1).rightAct (g : Equiv.Perm (Fin 4))
      rw [rightAct_singleton_c4, hg1]
  have hEdgeσ := hσPres _ hEdge
  rw [rightAct_singleton_c4, rightAct_singleton_c4] at hEdgeσ
  obtain ⟨h, hh⟩ := hEdgeσ
  rw [rightAct_singleton_c4, rightAct_singleton_c4] at hh
  simp only [Prod.mk.injEq] at hh
  have hh_0 : σ⁻¹ i = (h : Equiv.Perm (Fin 4))⁻¹ 0 := singleton_c4_injective hh.1
  have hh_1 : σ⁻¹ (i + 1) = (h : Equiv.Perm (Fin 4))⁻¹ 1 := singleton_c4_injective hh.2
  rw [hh_1, C4_inv_maps_succ h, ← hh_0]

theorem C4_graphStab_exact :
    graphStabIn (outsideStab C4)
      (orbitPairGraph C4 (singleton_c4 0) (singleton_c4 1)) = C4 := by
  apply le_antisymm
  · intro σ ⟨_hσU, hσPres, _hσInvPres⟩
    exact perm_inv_commutes_succ_mem_C4 σ (C4_graphStab_gives_inv_succ σ hσPres)
  · intro g hg
    refine ⟨le_outsideStab C4 hg, ?_, ?_⟩
    · intro p ⟨g', hg'p⟩
      refine ⟨g' * ⟨g, hg⟩, ?_⟩
      rw [hg'p]
      apply Prod.ext
      · rw [← BoolSeq.rightAct_mul]
        rfl
      · rw [← BoolSeq.rightAct_mul]
        rfl
    · intro p ⟨g', hg'p⟩
      have hginv : g⁻¹ ∈ C4 := C4.inv_mem hg
      refine ⟨g' * ⟨g⁻¹, hginv⟩, ?_⟩
      rw [hg'p]
      apply Prod.ext
      · rw [← BoolSeq.rightAct_mul]
        rfl
      · rw [← BoolSeq.rightAct_mul]
        rfl

def C4_homPairCert : HomPairCert C4 where
  A := singleton_c4 0
  B := singleton_c4 1
  wellDefined := C4_wellDefined
  fpf := C4_fpf
  active := C4_active
  graphStab_exact := C4_graphStab_exact

theorem C4_recoverable : RecoverableActiveBaseSelection C4 :=
  homPair_to_recoverable_from_homPair C4_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts

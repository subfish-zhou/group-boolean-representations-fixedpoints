/-
Q2 · Adapted from the 6.2astra NONO solution (19 October 2026).
Original problem by Ziyu Zhou. Apache 2.0, see lakefile.lean.
Reorganized imports and proofs for the prescribed-orbit theorem.
-/
import NONO.Basic

open scoped Pointwise
open MulAction

namespace BooleanFixedPointSymmetry
namespace Stabilizers

variable {Γ V : Type*} [Group Γ] [MulAction Γ V]

theorem smul_eq_of_stabilizer_le {x y : V}
    (hxy : stabilizer Γ x ≤ stabilizer Γ y) {g h : Γ}
    (heq : g • x = h • x) : g • y = h • y := by
  have hmem : h⁻¹ * g ∈ stabilizer Γ x := by
    rw [mem_stabilizer_iff, mul_smul, heq, inv_smul_smul]
  have hy := hxy hmem
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hy
  exact hy

theorem stab_compl (s : Set V) : stabilizer Γ sᶜ = stabilizer Γ s := by
  ext g
  simp only [mem_stabilizer_iff, Set.smul_set_compl, compl_inj_iff]

theorem stab_smul_normalizer {K : Subgroup Γ} {s : V}
    (hs : stabilizer Γ s = K) {g : Γ} (hg : g ∈ Subgroup.normalizer K) :
    stabilizer Γ (g • s) = K := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, hs]
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mp hg

theorem normalizer_of_stab_smul {K : Subgroup Γ} {s : V}
    (hs : stabilizer Γ s = K) {g : Γ} (hg : stabilizer Γ (g • s) = K) :
    g ∈ Subgroup.normalizer K := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, hs] at hg
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr hg

theorem le_stab_orbit (K : Subgroup Γ) (v : V) :
    K ≤ stabilizer Γ (orbit K v) := by
  intro g hg
  exact smul_orbit (⟨g, hg⟩ : K) v

theorem orbit_subset_of_mem {K : Subgroup Γ} {s : Set V}
    (hs : K ≤ stabilizer Γ s) {v : V} (hv : v ∈ s) : orbit K v ⊆ s := by
  rintro _ ⟨g, rfl⟩
  have hg : (g : Γ) • s = s := hs g.property
  rw [← hg]
  exact Set.smul_mem_smul_set hv

theorem normalizer_smul_orbit (K : Subgroup Γ) {g : Γ}
    (hg : g ∈ Subgroup.normalizer K) (v : V) : g • orbit K v = orbit K (g • v) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hconj : g * (k : Γ) * g⁻¹ ∈ K :=
      (Subgroup.mem_normalizer_iff.mp hg _).mp k.property
    refine ⟨⟨g * (k : Γ) * g⁻¹, hconj⟩, ?_⟩
    change (g * (k : Γ) * g⁻¹) • (g • v) = g • ((k : Γ) • v)
    simp [mul_smul]
  · rintro _ ⟨k, rfl⟩
    have hginv : g⁻¹ ∈ Subgroup.normalizer (K : Set Γ) :=
      (Subgroup.normalizer (K : Set Γ)).inv_mem hg
    have hconj : g⁻¹ * (k : Γ) * g ∈ K := by
      simpa only [inv_inv] using
        (Subgroup.mem_normalizer_iff.mp hginv (k : Γ)).mp k.property
    refine ⟨(g⁻¹ * (k : Γ) * g) • v, ⟨⟨_, hconj⟩, rfl⟩, ?_⟩
    simp [mul_smul, subgroup_smul_def]

structure MaximalData (Γ V : Type*) [Group Γ] [MulAction Γ V] where
  group : Subgroup Γ
  root : Set V
  root_stab : stabilizer Γ root = group
  proper : group ≠ ⊤
  maximal : ∀ s : Set V, group ≤ stabilizer Γ s → stabilizer Γ s ≠ ⊤ →
    stabilizer Γ s = group

theorem exists_maximal [Finite Γ] [Fintype V]
    (hex : ∃ s : Set V, stabilizer Γ s ≠ ⊤) : Nonempty (MaximalData Γ V) := by
  classical
  let candidates := (Finset.univ : Finset (Set V)).filter (fun s => stabilizer Γ s ≠ ⊤)
  have hnonempty : candidates.Nonempty := by
    obtain ⟨s, hs⟩ := hex
    exact ⟨s, by simp [candidates, hs]⟩
  obtain ⟨root, hroot, hmax⟩ := candidates.exists_max_image
    (fun s => Nat.card (stabilizer Γ s)) hnonempty
  refine ⟨⟨stabilizer Γ root, root, rfl, ?_, ?_⟩⟩
  · simpa [candidates] using hroot
  · intro s hle hproper
    exact (Subgroup.eq_of_le_of_card_ge hle (hmax s (by simp [candidates, hproper]))).symm

namespace MaximalData

variable (data : MaximalData Γ V)

theorem fixed_or_stab (s : Set V) (hs : data.group ≤ stabilizer Γ s) :
    stabilizer Γ s = ⊤ ∨ stabilizer Γ s = data.group := by
  by_cases htop : stabilizer Γ s = ⊤
  · exact Or.inl htop
  · exact Or.inr (data.maximal s hs htop)

theorem exists_atom : ∃ v : V, stabilizer Γ (orbit data.group v) = data.group := by
  classical
  by_contra! hnone
  have hfull (v : V) : stabilizer Γ (orbit data.group v) = ⊤ :=
    (data.fixed_or_stab _ (le_stab_orbit _ v)).resolve_right (hnone v)
  have hsubset (g : Γ) : g • data.root ⊆ data.root := by
    rintro _ ⟨v, hv, rfl⟩
    have hfix : g • orbit data.group v = orbit data.group v := by
      exact (show g ∈ stabilizer Γ (orbit data.group v) by rw [hfull]; trivial)
    apply orbit_subset_of_mem (le_of_eq data.root_stab.symm) hv
    rw [← hfix]
    exact Set.smul_mem_smul_set (mem_orbit_self v)
  apply data.proper
  rw [← data.root_stab]
  apply top_unique
  intro g _
  apply Set.Subset.antisymm (hsubset g)
  intro v hv
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact hsubset g⁻¹ (Set.smul_mem_smul_set hv)

theorem cyclic_normalizer :
    ∃ q : Subgroup.normalizer (data.group : Set Γ),
      ∀ g : Subgroup.normalizer (data.group : Set Γ), ∃ exponent : ℤ,
        ∀ s : Set V, stabilizer Γ s = data.group → g • s = (q ^ exponent) • s := by
  classical
  let K := data.group
  let N := Subgroup.normalizer (K : Set Γ)
  by_cases htrivial : N ≤ K
  · refine ⟨1, fun g => ⟨0, fun s hs => ?_⟩⟩
    simpa only [pow_zero, zpow_zero, one_smul, subgroup_smul_def] using (show (g : Γ) • s = s from
      (show (g : Γ) ∈ stabilizer Γ s by rw [hs]; exact htrivial g.property))
  · obtain ⟨q, hqN, hqK⟩ : ∃ q : Γ, q ∈ N ∧ q ∉ K := Set.not_subset.mp htrivial
    let qN : N := ⟨q, hqN⟩
    let H : Subgroup N := K.subgroupOf N
    let L : Subgroup N := Subgroup.zpowers qN ⊔ H
    obtain ⟨v, hv⟩ := data.exists_atom
    let a : Set V := orbit K v
    let b : Set V := orbit L v
    have hKb : K ≤ stabilizer Γ b := by
      intro k hk
      let kN : N := ⟨k, K.le_normalizer hk⟩
      exact smul_orbit (⟨kN, (le_sup_right : H ≤ L) hk⟩ : L) v
    have hqb : q ∈ stabilizer Γ b :=
      smul_orbit (⟨qN, (le_sup_left : Subgroup.zpowers qN ≤ L)
        (Subgroup.mem_zpowers qN)⟩ : L) v
    have hb : stabilizer Γ b = ⊤ := by
      rcases data.fixed_or_stab b hKb with htop | heq
      · exact htop
      · exfalso
        apply hqK
        change q ∈ data.group
        rwa [← heq]
    refine ⟨qN, fun g => ?_⟩
    have hgb : (g : Γ) • b = b :=
      (show (g : Γ) ∈ stabilizer Γ b by rw [hb]; trivial)
    have hgv : g • v ∈ b := by
      rw [← hgb]
      exact Set.smul_mem_smul_set (mem_orbit_self v)
    obtain ⟨element, helement⟩ := hgv
    change ((element : N) : Γ) • v = (g : Γ) • v at helement
    obtain ⟨power, hpower, kernel, hkernel, hproduct⟩ :=
      Subgroup.mem_sup_of_normal_right.mp element.property
    obtain ⟨exponent, hexponent⟩ := Subgroup.mem_zpowers_iff.mp hpower
    have hatom : g • a = (qN ^ exponent) • a := by
      calc
        g • a = (element : N) • a := by
          change (g : Γ) • orbit K v = ((element : N) : Γ) • orbit K v
          rw [normalizer_smul_orbit K g.property,
            normalizer_smul_orbit K (element : N).property]
          rw [helement]
        _ = (power * kernel) • a := by rw [hproduct]
        _ = power • a := by
          rw [mul_smul]
          have hfix : kernel • a = a := le_stab_orbit K v hkernel
          rw [hfix]
        _ = (qN ^ exponent) • a := by rw [hexponent]
    refine ⟨exponent, fun s hs => ?_⟩
    exact smul_eq_of_stabilizer_le (Γ := Γ) (by rw [hv, hs]) hatom

end MaximalData
end Stabilizers
end BooleanFixedPointSymmetry

/-
Q2 · Adapted from the 6.2astra NONO solution (19 October 2026).
Original problem by Ziyu Zhou. Apache 2.0, see lakefile.lean.
Reorganized imports and proofs for the prescribed-orbit theorem.
-/
import NONO.OrbitCycle
import Mathlib.Tactic.Tauto

open scoped Pointwise
open MulAction
namespace BooleanFixedPointSymmetry
namespace SetModel
open Stabilizers OrbitCycle

variable {V : Type*} {G : Subgroup (Equiv.Perm V)}

/-- Even when a is a union of many K-orbits, if a and its complement
are conjugate, every K-fixed state is determined by a and the G-fixed states. -/
theorem selfDual_determines [Nonempty V] (d : MaximalData G V) (hc : d.rootᶜ ∈ orbit G d.root)
    {σ : Equiv.Perm V} (hσ : σ • d.root = d.root)
    (hfull : ∀ y ∈ Full G, σ • y = y)
    (x : Set V) (hx : d.group ≤ stabilizer G x) : σ • x = x := by
  obtain ⟨q, hq⟩ := hc
  change q • d.root = d.rootᶜ at hq
  have hqK : q ∉ d.group := by
    rw [← d.root_stab, mem_stabilizer_iff, hq]
    exact compl_ne_self
  have hpiece (a : Set V) (ha : stabilizer G a = d.group) (hqa : q • a = aᶜ)
      (hsa : σ • a = a) : σ • (x ∩ a) = x ∩ a := by
    let y := x ∩ a
    have hy : d.group ≤ stabilizer G y := by
      intro k hk
      change k • (x ∩ a) = x ∩ a
      rw [Set.smul_set_inter, show k • x = x from hx hk,
        show k • a = a from (show k ∈ stabilizer G a by rwa [ha])]
    have hqnorm := normalizer_of_stab_smul ha (g := q) (by rw [hqa, stab_compl, ha])
    have hqy : d.group ≤ stabilizer G (q • y) := by
      rw [stabilizer_smul_eq_stabilizer_map_conj]
      exact (Subgroup.mem_normalizer_iff_map_conj_eq.mp hqnorm).ge.trans
        (Subgroup.map_mono hy)
    have hq2 : q * q ∈ d.group := by
      rw [← ha, mem_stabilizer_iff, mul_smul, hqa, Set.smul_set_compl, hqa, compl_compl]
    have hu : y ∪ q • y ∈ Full G := by
      apply full_iff_stabilizer.mpr
      apply Or.resolve_right (d.fixed_or_stab _ ?_)
      · intro he
        apply hqK
        rw [← he, mem_stabilizer_iff, Set.smul_set_union, ← mul_smul,
          show (q * q) • y = y from hy hq2, Set.union_comm]
      · intro k hk
        rw [mem_stabilizer_iff, Set.smul_set_union,
          show k • y = y from hy hk, show k • q • y = q • y from hqy hk]
    have cut : (y ∪ q • y) ∩ a = x ∩ a := by
      dsimp only [y]
      rw [Set.smul_set_inter, hqa]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [← cut, Set.smul_set_inter, hfull _ hu, hsa]
  have h1 := hpiece d.root d.root_stab hq hσ
  have h2 := hpiece d.rootᶜ ((stab_compl d.root).trans d.root_stab)
    (by rw [Set.smul_set_compl, hq]) (by rw [Set.smul_set_compl, hσ])
  have split : x ∩ d.root ∪ x ∩ d.rootᶜ = x := by
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  calc
    σ • x = σ • (x ∩ d.root ∪ x ∩ d.rootᶜ) := congrArg _ split.symm
    _ = x := by rw [Set.smul_set_union, h1, h2, split]

theorem region_not_full {G : Subgroup (Equiv.Perm V)} {root x : Set V}
    (hroot : stabilizer G root ≠ ⊤) (hx : x ∈ Region (Γ := G) root) : x ∉ Full G := by
  rintro hfull
  obtain ⟨y, hy, g, hgy⟩ := hx
  change g • y = x at hgy
  have heq : y = x := by
    have hfix : g • x = x := hfull g g.property
    exact MulAction.injective g (hgy.trans hfix.symm)
  apply hroot
  rw [← hy, heq]
  exact full_iff_stabilizer.mp hfull

variable [Fintype V] [Nonempty V]

/-- Recover K-fixed states from the iterates of the prescribed root and the
fully fixed layer. Only the orbit of the root has to be overwritten when
the root and its complement are conjugate. -/
theorem detector (data : MaximalData G V) :
    ∃ p : Set V → Set V,
      (∀ (g : G) (x : Set V), p (g • x) = g • p x) ∧ p data.root = data.rootᶜ ∧
      (∀ k : ℕ, stabilizer G (p^[k] data.root) = data.group) ∧
      (∀ k : ℕ, p (p^[k] data.root) ≠ p^[k] data.root) ∧
      (∀ σ : Equiv.Perm V, (∀ y ∈ Full G, σ • y = y) →
        (∀ k : ℕ, σ • p^[k] data.root = p^[k] data.root) →
        ∀ x : Set V, data.group ≤ stabilizer G x → σ • x = x) := by
  classical
  let root := data.root
  have hv : stabilizer G root = data.group := data.root_stab
  by_cases hcomp : rootᶜ ∈ orbit G root
  · refine ⟨compl, (fun _ _ => Set.smul_set_compl.symm), rfl, ?_, fun _ => compl_ne_self, ?_⟩
    · intro k
      induction k with
      | zero => exact hv
      | succ k ih => rw [Function.iterate_succ_apply', stab_compl, ih]
    · intro σ hfull hfix
      exact selfDual_determines data hcomp (hfix 0) hfull
  · obtain ⟨generator, hgenerator⟩ := data.cyclic_normalizer
    let q : G := generator
    have hq : stabilizer G (q • root) = stabilizer G root := by
      rw [hv]
      exact stab_smul_normalizer hv generator.property
    have hgen (g : G) (hg : stabilizer G (g • root) = stabilizer G root) :
        ∃ count : ℕ, g • root = (q ^ count) • root := by
      have hgN : g ∈ Subgroup.normalizer (data.group : Set G) :=
        normalizer_of_stab_smul hv (hg.trans hv)
      obtain ⟨exponent, hexponent⟩ := hgenerator ⟨g, hgN⟩
      have hpow : generator ^ exponent ∈ Submonoid.powers generator :=
        mem_powers_iff_mem_zpowers.mpr (Subgroup.zpow_mem_zpowers generator exponent)
      obtain ⟨count, hcount⟩ := hpow
      refine ⟨count, ?_⟩
      have hroot := hexponent root hv
      rw [← hcount] at hroot
      simpa only [subgroup_smul_def, Subgroup.coe_pow] using hroot
    obtain ⟨next, hequiv, -, hmaps, hnofix, hreach, hhead⟩ :=
      OrbitCycle.exists_cycle_map root rootᶜ (stab_compl root) hcomp q hq hgen
    have hu (k : ℕ) : next^[k] root ∈ Region (Γ := G) root :=
      (hmaps.iterate k) (orbit_subset_region root (mem_orbit_self root))
    refine ⟨next, hequiv, hhead, ?_, fun k => hnofix _ (hu k), ?_⟩
    · intro k
      have hle : data.group ≤ stabilizer G (next^[k] root) := by
        intro g hg
        rw [mem_stabilizer_iff, ← equivariant_iterate hequiv,
          show g • root = root from (show g ∈ stabilizer G root by rwa [hv])]
      have hproper : stabilizer G root ≠ ⊤ := by rw [hv]; exact data.proper
      exact data.maximal _ hle (fun h => region_not_full hproper (hu k)
        (full_iff_stabilizer.mpr h))
    · intro σ hfull hfix x hx
      rcases data.fixed_or_stab x hx with htop | heq
      · exact hfull x (full_iff_stabilizer.mpr htop)
      · obtain ⟨k, hk⟩ := hreach x (heq.trans hv.symm)
        rw [← hk, hfix]

end SetModel
end BooleanFixedPointSymmetry

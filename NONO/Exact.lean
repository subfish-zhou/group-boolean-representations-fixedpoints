/-
Q2 · Adapted from the 6.2astra NONO solution (19 October 2026).
Original problem by Ziyu Zhou. Apache 2.0, see lakefile.lean.
Reorganized imports and proofs for the prescribed-orbit theorem.
-/
import NONO.Detector

open scoped Pointwise
open MulAction

namespace BooleanFixedPointSymmetry
namespace SetModel

open OrbitCycle Stabilizers

variable {V : Type*}

theorem fixed_smul_iff {f : Set V → Set V} {σ : Equiv.Perm V}
    (hσ : σ ∈ Aut f) (x : Set V) : f (σ • x) = σ • x ↔ f x = x := by
  rw [hσ x]
  exact (MulAction.injective σ).eq_iff

noncomputable def restore (f : Set V → Set V) (x : Set V) : Set V := by
  classical
  exact if f x = x then xᶜ else f x

theorem aut_restore {f : Set V → Set V} {σ : Equiv.Perm V}
    (hσ : σ ∈ Aut f) : σ ∈ Aut (restore f) := by
  classical
  intro x
  by_cases hx : f x = x
  · have hsx := (fixed_smul_iff hσ x).mpr hx
    simp only [restore, ite_eq_left hx, ite_eq_left hsx]
    exact Set.smul_set_compl.symm
  · have hsx := (fixed_smul_iff hσ x).not.mpr hx
    simp only [restore, ite_eq_right hx, ite_eq_right hsx]
    exact hσ x

variable [Fintype V] [Nonempty V]

/-- Install precisely the orbit prescribed by data.root. The untouched
marker is enough to recognize the fully fixed states. -/
theorem install {G : Subgroup (Equiv.Perm V)}
    {old : Set V → Set V} (hold : Aut old = G) (hnofix : ∀ x, old x ≠ x)
    (hmarker : ∀ next : Set V → Set V, (∀ x ∈ Full G, next x = old x) →
      ∀ σ ∈ Aut next, ∀ x ∈ Full G, σ • x = x)
    (data : MaximalData G V) :
    ∃ next : Set V → Set V, Aut next = G ∧
      ∀ x, next x = x ↔ x ∈ orbit G data.root := by
  classical
  obtain ⟨cycle, hequiv, hhead, hstab, hfree, hdetect⟩ := detector data
  let root := data.root
  let U : Set (Set V) := {x | ∃ k : ℕ, x ∈ orbit G (cycle^[k] root)}
  let F := orbit G root
  let next : Set V → Set V := fun x => if x ∈ F then x else if x ∈ U then cycle x else old x
  have hFU : F ⊆ U := fun _ hx => ⟨0, hx⟩
  have hcyclefree (x : Set V) (hx : x ∈ U) : cycle x ≠ x := by
    obtain ⟨k, g, rfl⟩ := hx
    rw [hequiv]
    exact (MulAction.injective g).ne (hfree k)
  have hdisjoint (x : Set V) (hx : x ∈ U) : x ∉ Full G := by
    obtain ⟨k, hx⟩ := hx
    have hproper : stabilizer G root ≠ ⊤ := by rw [data.root_stab]; exact data.proper
    exact region_not_full hproper ⟨_, (hstab k).trans data.root_stab.symm, hx⟩
  have hfixed (x : Set V) : next x = x ↔ x ∈ F := by
    dsimp only [next]
    split_ifs with hxF hxU
    · simp only [hxF]
    · exact iff_of_false (hcyclefree x hxU) hxF
    · exact iff_of_false (hnofix x) hxF
  have houtside (x : Set V) (hx : x ∉ U) : next x = old x := by
    have hxF : x ∉ F := fun h => hx (hFU h)
    simp only [next, ite_eq_right hxF, ite_eq_right hx]
  have holdG : G ≤ Aut old := by rw [hold]
  have holdEquiv (g : G) (x : Set V) : old (g • x) = g • old x := holdG g.property x
  have hnextG : G ≤ Aut next := by
    intro σ hσ x
    let g : G := ⟨σ, hσ⟩
    change next (g • x) = g • next x
    have hF : g • x ∈ F ↔ x ∈ F := orbit_mem_smul_iff root x g
    have hU : g • x ∈ U ↔ x ∈ U := by
      simp only [U, Set.mem_ofPred_eq, orbit_mem_smul_iff]
    have hcomm : old (g • x) = g • old x := holdG hσ x
    simp only [next, hF, hU, hequiv g x, hcomm]
    split_ifs <;> rfl
  have hagree (x : Set V) (hx : x ∈ Full G) : next x = old x :=
    houtside x (fun h => hdisjoint x h hx)
  have hfull (σ : Equiv.Perm V) (hσ : σ ∈ Aut next) (x : Set V) (hx : x ∈ Full G) :
      σ • x = x := hmarker next hagree σ hσ x hx
  let restored := restore next
  have hrestore (x : Set V) (hx : x ∈ U) : restored x = cycle x := by
    change restore next x = cycle x
    simp only [restore, hfixed]
    by_cases hxF : x ∈ F
    · rw [ite_eq_left hxF]
      obtain ⟨g, rfl⟩ := hxF
      change (g • root)ᶜ = cycle (g • root)
      rw [hequiv, hhead, Set.smul_set_compl]
    · rw [ite_eq_right hxF]
      simp only [next, ite_eq_right hxF, ite_eq_left hx]
  have hpath (k : ℕ) : restored^[k] root = cycle^[k] root := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hrestore _ ⟨k, mem_orbit_self _⟩,
        Function.iterate_succ_apply']
  have hpreserve (σ : Equiv.Perm V) (hσ : σ ∈ Aut next) : Set.MapsTo (σ • ·) U U := by
    rintro _ ⟨k, g, rfl⟩
    obtain ⟨t, ht⟩ := (hfixed _).mp ((fixed_smul_iff hσ _).mpr
      ((hfixed _).mpr (mem_orbit root g)))
    refine ⟨k, t, ?_⟩
    change (t : Equiv.Perm V) • root = σ • ((g : Equiv.Perm V) • root) at ht
    change (t : Equiv.Perm V) • cycle^[k] root = σ • ((g : Equiv.Perm V) • cycle^[k] root)
    rw [← hpath, ← aut_iterate (aut_restore (hnextG t.property)),
      ← aut_iterate (aut_restore (hnextG g.property)), ← aut_iterate (aut_restore hσ), ht]
  have hpreserve_iff (σ : Equiv.Perm V) (hσ : σ ∈ Aut next) (x : Set V) :
      σ • x ∈ U ↔ x ∈ U := by
    constructor
    · intro hx
      simpa only [inv_smul_smul] using hpreserve σ⁻¹ ((Aut next).inv_mem hσ) hx
    · intro hx
      exact hpreserve σ hσ hx
  have hdetermines (σ : Equiv.Perm V) (hσ : σ ∈ Aut next) (hfixroot : σ • root = root)
      (x : Set V) (hx : data.group ≤ stabilizer G x) : σ • x = x := by
    apply hdetect σ (hfull σ hσ) _ x hx
    intro k
    rw [← hpath, ← aut_iterate (aut_restore hσ), hfixroot]
  have hexact : Aut next = G := by
    apply le_antisymm _ hnextG
    intro σ hσ
    rw [← hold]
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨k, g, hgy⟩ := hx
      let y := cycle^[k] root
      have hy : stabilizer G y = data.group := hstab k
      change g • y = x at hgy
      have hstartfix : next (σ • (g • root)) = σ • (g • root) := by
        rw [hσ, (hfixed _).mpr (mem_orbit root g)]
      obtain ⟨h, hh⟩ := (hfixed _).mp hstartfix
      change (h : Equiv.Perm V) • root = σ • ((g : Equiv.Perm V) • root) at hh
      let τ : Equiv.Perm V := (h : Equiv.Perm V)⁻¹ * σ * (g : Equiv.Perm V)
      have hτ : τ ∈ Aut next :=
        (Aut next).mul_mem ((Aut next).mul_mem ((Aut next).inv_mem (hnextG h.property)) hσ)
          (hnextG g.property)
      have hτroot : τ • root = root := by
        dsimp only [τ]
        rw [mul_smul, mul_smul, ← hh, inv_smul_smul]
      have hτy := hdetermines τ hτ hτroot y (by rw [hy])
      have hτout := hdetermines τ hτ hτroot (old y)
        ((by rw [hy] : data.group ≤ stabilizer G y).trans (stabilizer_le_image holdG y))
      have hmove : σ • (g • y) = h • y := by
        dsimp only [τ] at hτy
        rw [mul_smul, mul_smul] at hτy
        simpa only [subgroup_smul_def] using inv_smul_eq_iff.mp hτy
      have hmoveout : σ • (g • old y) = h • old y := by
        dsimp only [τ] at hτout
        rw [mul_smul, mul_smul] at hτout
        simpa only [subgroup_smul_def] using inv_smul_eq_iff.mp hτout
      rw [← hgy, hmove, holdEquiv h, holdEquiv g, hmoveout]
    · have hsx := (hpreserve_iff σ hσ x).not.mpr hx
      simpa only [houtside x hx, houtside (σ • x) hsx] using hσ x
  exact ⟨next, hexact, hfixed⟩

/-- The strong NONO transformation starts from an exact FPF map.
It realizes every orbit with a maximal proper state stabilizer. -/
theorem prescribed_orbit {G : Subgroup (Equiv.Perm V)} (data : MaximalData G V)
    (h : ∃ f : Set V → Set V, Aut f = G ∧ ∀ x, f x ≠ x) :
    ∃ next : Set V → Set V, Aut next = G ∧
      ∀ x, next x = x ↔ x ∈ orbit G data.root := by
  obtain ⟨f, hf, hfree⟩ := h
  obtain ⟨old, hold, hmarkfree, hmarker, hout⟩ := normalize hf
  refine install hold ?_ hmarker data
  intro x
  by_cases hfull : x ∈ Full G
  · exact hmarkfree _ hfull
  · rw [hout _ hfull]
    exact hfree x

omit [Nonempty V] in
theorem moved_state {G : Subgroup (Equiv.Perm V)} (hG : G ≠ ⊥) :
    ∃ x : Set V, stabilizer G x ≠ ⊤ := by
  classical
  obtain ⟨g, hgne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hG
  have hpermne : (g : Equiv.Perm V) ≠ 1 := fun heq => hgne (Subtype.ext heq)
  obtain ⟨v, hv⟩ : ∃ v : V, (g : Equiv.Perm V) v ≠ v := by
    by_contra! heq
    exact hpermne (Equiv.ext heq)
  refine ⟨{v}, fun htop => ?_⟩
  have hfix : g • ({v} : Set V) = {v} :=
    (show g ∈ stabilizer G ({v} : Set V) by rw [htop]; trivial)
  rw [Set.smul_set_singleton] at hfix
  exact hv (Set.singleton_injective hfix)

theorem representable_fixed {G : Subgroup (Equiv.Perm V)} (hG : G ≠ ⊥)
    (hrep : ∃ old : Set V → Set V, Aut old = G) :
    ∃ next : Set V → Set V, Aut next = G ∧
      (∃ x, next x = x) ∧ ∀ x, next x = x → x ∉ Full G := by
  classical
  obtain ⟨old, hold⟩ := hrep
  obtain ⟨normalized, hnormalized, hnofull, hmarker, -⟩ := normalize hold
  by_cases hfixed : ∃ x, normalized x = x
  · exact ⟨normalized, hnormalized, hfixed, fun x hx hfull => hnofull x hfull hx⟩
  · obtain ⟨d⟩ := Stabilizers.exists_maximal (moved_state hG)
    obtain ⟨next, heq, hfix⟩ :=
      install hnormalized (fun x hx => hfixed ⟨x, hx⟩) hmarker d
    refine ⟨next, heq, ⟨d.root, (hfix _).mpr (mem_orbit_self _)⟩, ?_⟩
    intro x hx
    have hp : stabilizer G d.root ≠ ⊤ := by rw [d.root_stab]; exact d.proper
    exact region_not_full hp (orbit_subset_region d.root ((hfix _).mp hx))

end SetModel
end BooleanFixedPointSymmetry

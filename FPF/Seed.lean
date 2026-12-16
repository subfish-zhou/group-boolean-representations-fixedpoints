import FPF.Words

/-!
# From a single distinguished orbit to a binary coloring

An automorphism of the orbit can be composed with a group element so
that it fixes the seed. It then has to pass a short list of extra tests.
The following proof does not require enumerating the full orbit.
-/

open scoped Pointwise
open Equiv

namespace FPF.Cert

variable {V : Type*} {G : Subgroup (Perm V)} {n : ℕ} {e : V ≃ Fin n}
  {gs : List ℕ} {σ τ : Perm V} {w p : ℕ}

noncomputable def flag (A : Set V) (x y : V) : ℕ := by
  classical
  exact if y = x then 3 else if y ∈ A then 1 else 0

theorem flag_smul (σ : Perm V) (A : Set V) (x y : V) :
    flag (σ • A) (σ x) (σ y) = flag A x y := by
  have h : σ y ∈ σ • A ↔ y ∈ A := Set.smul_mem_smul_set_iff
  by_cases h₁ : y = x
  · simp [flag,h₁]
  have hn : σ y ≠ σ x := σ.injective.ne h₁
  by_cases h₂ : y ∈ A
  · simp [flag,h₁,h₂,hn,h.mpr h₂]
  · simp [flag,h₁,h₂,hn,h.not.mpr h₂]

theorem flag_eq_smul (σ : Perm V) (A : Set V) (x y : V) :
    flag (σ • A) (σ x) y = flag A x (σ⁻¹ y) := by
  simpa only [Perm.inv_def,apply_symm_apply] using flag_smul σ A x (σ⁻¹ y)

def seedColor (G : Subgroup (Perm V)) (u : V → ℕ) (A : Set V) (x : V) : Prop :=
  ∃ g ∈ G, ∀ y, flag A x y = u (g y)

/-- A sufficient condition using the stabilizer of one flag. -/
theorem seed_exact (u : V → ℕ) (seed : ∃ A : Set V, ∃ x ∉ A, flag A x = u)
    (test : ∀ σ : Perm V, (∀ y, u (σ y) = u y) →
      (∀ g ∈ G, ∃ k ∈ G, ∀ y, u (g (σ y)) = u (k y)) → σ ∈ G) :
    ∀ σ, KeepsBinary (seedColor G u) σ ↔ σ ∈ G := by
  let c (A : Set V) (x : V) := ∃ g ∈ G, ∀ y, flag A x y = u (g y)
  have forward (g : Perm V) (hg : g ∈ G) (A : Set V) (x : V) (h : c A x) :
      c (g • A) (g x) := by
    obtain ⟨k,hk,he⟩ := h
    exact ⟨k*g⁻¹,G.mul_mem hk (G.inv_mem hg),fun y => (flag_eq_smul g A x y).trans (he _)⟩
  refine fun σ => ⟨fun hs => ?_,fun hg A x _ => ⟨fun h => ?_,forward σ hg A x⟩⟩
  · obtain ⟨A,x,hx,rfl⟩ := seed
    have pullback (g : Perm V) (hg : g ∈ G) :
        ∃ k ∈ G, ∀ y, flag A x (g (σ y)) = flag A x (k y) := by
      let r := (g*σ)⁻¹
      have hy : r x ∉ r • A := Set.smul_mem_smul_set_iff.not.mpr hx
      have h : c (σ • r • A) (σ (r x)) := by
        have hs' : σ*r = g⁻¹ := by simp [r]
        rw [← mul_smul, ← Perm.mul_apply, hs']
        exact forward _ (G.inv_mem hg) _ _ ⟨1,G.one_mem,fun _ => rfl⟩
      obtain ⟨k,hk,he⟩ := (hs _ _ hy).mp h
      refine ⟨k,hk,fun y => ?_⟩
      have he' := (flag_eq_smul r A x y).symm.trans (he y)
      simpa only [r,inv_inv,Perm.mul_apply] using he'
    obtain ⟨t,ht,he⟩ := pullback 1 G.one_mem
    have m : σ*t⁻¹ ∈ G := by
      apply test
      · intro y
        simpa only [Perm.one_apply,Perm.mul_apply,Perm.inv_def,apply_symm_apply] using he (t⁻¹ y)
      intro g hg
      obtain ⟨k,hk,h⟩ := pullback g hg
      exact ⟨k*t⁻¹,G.mul_mem hk (G.inv_mem ht),fun y => h (t⁻¹ y)⟩
    simpa using G.mul_mem m ht
  · have he := forward σ⁻¹ (G.inv_mem hg) _ _ h
    rw [inv_smul_smul,Perm.inv_def,symm_apply_apply] at he
    exact he

/-- In the listed seeds the mark is at coordinate zero. -/
def pointed (n w : ℕ) : Bool :=
  decide (0 < n) && digit w 0 == 3 &&
  (List.range n).all fun i => i == 0 || digit w i == 0 || digit w i == 1

theorem pointed_seed (e : V ≃ Fin n) (hp : pointed n w) :
    ∃ A : Set V, ∃ x ∉ A, flag A x = fun y => digit w (e y).val := by
  simp only [pointed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq] at hp
  let a : Fin n := ⟨0,hp.1.1⟩
  let A := {y : V | digit w (e y).val = 1}
  refine ⟨A,e.symm a,by simp [A,a,hp.1.2],?_⟩
  funext y
  by_cases h : y = e.symm a
  · simp [flag,h,a,hp.1.2]
  have hy : (e y).val ≠ 0 := fun he => h (e.eq_symm_apply.mpr (Fin.ext he))
  rcases hp.2 _ (e y).isLt with (h₀|h₀)|h₁
  · exact (hy h₀).elim
  · simp [flag,h,A,h₀]
  · simp [flag,h,A,h₁]

end FPF.Cert

import PermGroupBoolean.Q2nono.FPFBridge
import Mathlib.GroupTheory.Perm.Sign

/-!
# Uniform no-no families from the full-symmetric construction

Round 26c adds reusable wrappers around the round 25b `topNoNoMap`
construction.  The exact-symmetry requirement in `NoNoRepresentable` means the
uniform swap template applies directly to hypotheses that force `G = ⊤`.
-/

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

namespace FPFBridge

open BoolSeq

variable {n : ℕ}

private theorem top_ne_bot_of_two_le (hn : 2 ≤ n) :
    (⊤ : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥ := by
  classical
  intro htop
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [i, j] at hval
  have hswap_mem_bot : (Equiv.swap i j : Equiv.Perm (Fin n)) ∈
      (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
    rw [← htop]
    trivial
  have hswap_one : (Equiv.swap i j : Equiv.Perm (Fin n)) = 1 := by
    simpa using hswap_mem_bot
  have hval := congrArg (fun σ : Equiv.Perm (Fin n) => σ i) hswap_one
  simp at hval
  exact hij hval.symm

/-- Target 3: natural full symmetric group in every degree `n ≥ 2`. -/
theorem NoNoRepresentable_S_n_natural (n : ℕ) (hn : 2 ≤ n) :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin n))) := by
  haveI : NeZero n := ⟨by omega⟩
  exact NoNoRepresentable_top_of_nontrivial (n := n) (top_ne_bot_of_two_le hn)

private theorem eq_top_of_all_swaps (G : Subgroup (Equiv.Perm (Fin n)))
    (hswap : ∀ i j : Fin n, Equiv.swap i j ∈ G) : G = ⊤ := by
  classical
  apply le_antisymm le_top
  rw [← Equiv.Perm.closure_isSwap (α := Fin n)]
  rw [Subgroup.closure_le]
  intro σ hσ
  obtain ⟨i, j, _hij, rfl⟩ := hσ
  exact hswap i j

/-- Target 2, exact full-swap form: a subgroup containing every transposition is
the full symmetric group, hence inherits the round 25b no-no representative. -/
theorem NoNoRepresentable_of_contains_full_swap
    (G : Subgroup (Equiv.Perm (Fin n))) (hn : 2 ≤ n)
    (hswap : ∀ i j : Fin n, Equiv.swap i j ∈ G) :
    NoNoRepresentable G := by
  rw [eq_top_of_all_swaps G hswap]
  exact NoNoRepresentable_S_n_natural n hn

/-- Target 1: the stated transitivity/all-swap hypothesis.  The transitivity
assumption is redundant once all swaps are supplied, but it is kept in the API
shape requested downstream. -/
theorem NoNoRepresentable_of_transitive
    (G : Subgroup (Equiv.Perm (Fin n)))
    (_htrans : ∀ i j : Fin n, ∃ σ ∈ G, σ i = j)
    (hswap : ∀ i j : Fin n, ∃ σ ∈ G, σ = Equiv.swap i j)
    (hn : 2 ≤ n) :
    NoNoRepresentable G := by
  refine NoNoRepresentable_of_contains_full_swap G hn ?_
  intro i j
  obtain ⟨σ, hσG, hσ⟩ := hswap i j
  simpa [← hσ] using hσG

private theorem eq_top_fin_two_of_swap01
    (G : Subgroup (Equiv.Perm (Fin 2)))
    (hswap : Equiv.swap (0 : Fin 2) 1 ∈ G) : G = ⊤ := by
  classical
  apply le_antisymm le_top
  intro σ _hσ
  fin_cases σ <;> simp [hswap]

/-- A sound degree-2 version of the `swap01` specialization.  The arbitrary
degree statement with only one transposition does not force exact symmetry
`Sym f = G`; in degree two it does force `G = ⊤`. -/
theorem NoNoRepresentable_of_containsSwap01_fin2
    (G : Subgroup (Equiv.Perm (Fin 2)))
    (hswap : Equiv.swap (0 : Fin 2) 1 ∈ G) :
    NoNoRepresentable G := by
  rw [eq_top_fin_two_of_swap01 G hswap]
  exact NoNoRepresentable_S_n_natural 2 (by decide)

end FPFBridge

end PermGroupBoolean.Q2nono

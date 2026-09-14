import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu
import PermGroupBoolean.Q2nono.NotRepresentable_HigherDegree3

/-!
# Mathieu M_11/M_12 no-no/nonrepresentability proof reductions

Round 37b attempted both requested directions for the natural Mathieu actions.

The positive route reduces cleanly to an exact finite reserve certificate: if a
Boolean reserve has setwise stabilizer exactly the Mathieu subgroup and every
reserve point is moved by a nonidentity Mathieu element, the standard
`reserveComplementMap` is a no-no representative.

The negative route reaches the expected odd-swap obstruction setup.  Both
Mathieu generator closures are contained in the alternating subgroup, so the
embedded `(0 1)` swap is not in them.  A nonrepresentability proof would still
need the missing forcing theorem saying every Mathieu-equivariant Boolean map
commutes with that swap.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-! ## Exact-reserve positive reduction -/

theorem reserveComplementMap_noNoType_of_moved_reserve {n : Nat}
    (hn : 0 < n) (A : Finset (BoolSeq n))
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hA : ∀ σ : Equiv.Perm (Fin n), rightActImage σ A = A ↔ σ ∈ G)
    (hne : ∃ x : BoolSeq n, x ∈ A)
    (hmoved : ∀ x : BoolSeq n, x ∈ A →
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) :
    NoNoType (reserveComplementMap A) := by
  constructor
  · rcases hne with ⟨x, hxA⟩
    exact ⟨x, by simp [reserveComplementMap, hxA]⟩
  · intro x hx
    have hxA : x ∈ A := by
      by_contra hnot
      have hfx : reserveComplementMap A x = x.complement := by
        simp [reserveComplementMap, hnot]
      rw [hfx] at hx
      exact boolSeq_complement_ne_self hn x hx
    rcases hmoved x hxA with ⟨σ, hσG, hσne, hmove⟩
    refine ⟨σ, ?_, hσne, hmove⟩
    rw [Sym_reserveComplementMap_eq_of_rightAct_stab hn A G hA]
    exact hσG

theorem NoNoRepresentable_of_exact_moved_reserve {n : Nat}
    (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))
    (A : Finset (BoolSeq n))
    (hA : ∀ σ : Equiv.Perm (Fin n), rightActImage σ A = A ↔ σ ∈ G)
    (hne : ∃ x : BoolSeq n, x ∈ A)
    (hmoved : ∀ x : BoolSeq n, x ∈ A →
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) :
    NoNoRepresentable G := by
  refine ⟨reserveComplementMap A, ?_, ?_⟩
  · exact Sym_reserveComplementMap_eq_of_rightAct_stab hn A G hA
  · exact reserveComplementMap_noNoType_of_moved_reserve hn A G hA hne hmoved

theorem NoNoRepresentable_Mathieu_M11_of_exact_moved_reserve
    (A : Finset (BoolSeq 11))
    (hA : ∀ σ : Equiv.Perm (Fin 11),
      rightActImage σ A = A ↔ σ ∈ Mathieu_M11_subgroup)
    (hne : ∃ x : BoolSeq 11, x ∈ A)
    (hmoved : ∀ x : BoolSeq 11, x ∈ A →
      ∃ σ : Equiv.Perm (Fin 11),
        σ ∈ Mathieu_M11_subgroup ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) :
    NoNoRepresentable Mathieu_M11_subgroup :=
  NoNoRepresentable_of_exact_moved_reserve
    (by decide : 0 < 11) Mathieu_M11_subgroup A hA hne hmoved

theorem NoNoRepresentable_Mathieu_M12_of_exact_moved_reserve
    (A : Finset (BoolSeq 12))
    (hA : ∀ σ : Equiv.Perm (Fin 12),
      rightActImage σ A = A ↔ σ ∈ Mathieu_M12_subgroup)
    (hne : ∃ x : BoolSeq 12, x ∈ A)
    (hmoved : ∀ x : BoolSeq 12, x ∈ A →
      ∃ σ : Equiv.Perm (Fin 12),
        σ ∈ Mathieu_M12_subgroup ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) :
    NoNoRepresentable Mathieu_M12_subgroup :=
  NoNoRepresentable_of_exact_moved_reserve
    (by decide : 0 < 12) Mathieu_M12_subgroup A hA hne hmoved

/-! ## Odd-swap negative reduction -/

theorem Mathieu_M11_le_A11_natural :
    Mathieu_M11_subgroup ≤ A11_natural_subgroup := by
  rw [Mathieu_M11_subgroup, Subgroup.closure_le]
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl
  · change M11_gen_cycle ∈ alternatingSet 11
    simp only [alternatingSet, Finset.mem_filter, Finset.mem_univ, true_and]
    native_decide
  · change M11_gen_fourcycles ∈ alternatingSet 11
    simp only [alternatingSet, Finset.mem_filter, Finset.mem_univ, true_and]
    native_decide

theorem Mathieu_M12_le_A12_natural :
    Mathieu_M12_subgroup ≤ A12_natural_subgroup := by
  rw [Mathieu_M12_subgroup, Subgroup.closure_le]
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | hσ
  · change M12_gen_cycle ∈ alternatingSet 12
    simp only [alternatingSet, Finset.mem_filter, Finset.mem_univ, true_and]
    native_decide
  · rcases hσ with rfl | rfl
    · change M12_gen_fourcycles ∈ alternatingSet 12
      simp only [alternatingSet, Finset.mem_filter, Finset.mem_univ, true_and]
      native_decide
    · change M12_gen_involution ∈ alternatingSet 12
      simp only [alternatingSet, Finset.mem_filter, Finset.mem_univ, true_and]
      native_decide

theorem S11_swap01_not_mem_Mathieu_M11 :
    S11_swap01_alt ∉ Mathieu_M11_subgroup := by
  intro h
  exact S11_swap01_not_mem_A11_natural (Mathieu_M11_le_A11_natural h)

theorem S12_swap01_not_mem_Mathieu_M12 :
    S12_swap01_alt ∉ Mathieu_M12_subgroup := by
  intro h
  exact S12_swap01_not_mem_A12_natural (Mathieu_M12_le_A12_natural h)

theorem not_representable_Mathieu_M11_of_forced_swap01
    (hforce : ∀ {f : BoolSeq 11 → BoolSeq 11},
      IsGMap Mathieu_M11_subgroup f → S11_swap01_alt ∈ Sym f) :
    ¬ Representable Mathieu_M11_subgroup :=
  not_representable_of_forced_swap
    (G := Mathieu_M11_subgroup) (τ := S11_swap01_alt)
    (fun hf => hforce hf)
    S11_swap01_not_mem_Mathieu_M11

theorem not_representable_Mathieu_M12_of_forced_swap01
    (hforce : ∀ {f : BoolSeq 12 → BoolSeq 12},
      IsGMap Mathieu_M12_subgroup f → S12_swap01_alt ∈ Sym f) :
    ¬ Representable Mathieu_M12_subgroup :=
  not_representable_of_forced_swap
    (G := Mathieu_M12_subgroup) (τ := S12_swap01_alt)
    (fun hf => hforce hf)
    S12_swap01_not_mem_Mathieu_M12

/-! ## Candidate Witt-block masks found by the round-37b computation

The M_11 orbit of `maskSeq 527`, i.e. `{0,1,2,3,9}`, has the expected 66
five-blocks.  The M_12 orbit of `maskSeq 95`, i.e. `{0,1,2,3,4,6}`, has the
expected 132 six-blocks.  Certifying that these block orbits have setwise
stabilizer exactly `Mathieu_M11_subgroup` and `Mathieu_M12_subgroup` is the
remaining missing proof input for the positive theorems above.
-/

def M11_Witt_candidate_base : BoolSeq 11 :=
  maskSeq (n := 11) 527

def M12_Witt_candidate_base : BoolSeq 12 :=
  maskSeq (n := 12) 95

end PermGroupBoolean.Q2nono

import PermGroupBoolean.Next.SupersolvableSeriesExtension
import Mathlib.GroupTheory.Nilpotent

universe u

namespace FiniteSupersolvable

variable {A : Type u} [Group A]

/-- If the center were bottom, every term of the upper central series would
remain bottom, contradicting nilpotence of a nontrivial group. -/
theorem center_ne_bot_of_nilpotent (A : Type u) [Group A] [Nontrivial A]
    [Group.IsNilpotent A] : Subgroup.center A ≠ ⊥ := by
  intro hc
  have hterms : ∀ n, upperCentralSeries A n = ⊥ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        upperCentralSeries A (n + 1) = upperCentralSeries A 1 := by
          ext x
          simp only [mem_upperCentralSeries_succ_iff, ih, upperCentralSeries_zero]
        _ = ⊥ := (upperCentralSeries_one A).trans hc
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent A
  exact top_ne_bot (hn.symm.trans (hterms n))

theorem normal_of_le_center (N : Subgroup A) (hN : N ≤ Subgroup.center A) :
    N.Normal where
  conj_mem x hx g := by
    rw [Subgroup.mem_center_iff.mp (hN hx) g, mul_inv_cancel_right]
    exact hx

theorem exists_central_cyclic_normal (A : Type u) [Group A] [Nontrivial A]
    [Group.IsNilpotent A] :
    ∃ N : Subgroup A, N ≠ ⊥ ∧ N.Normal ∧ IsCyclic N ∧ N ≤ Subgroup.center A := by
  obtain ⟨z, hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (center_ne_bot_of_nilpotent A)
  have hzval : (z : A) ≠ 1 := fun h => hz (Subtype.ext h)
  have hcentral : Subgroup.zpowers (z : A) ≤ Subgroup.center A :=
    Subgroup.zpowers_le.mpr z.property
  exact ⟨Subgroup.zpowers (z : A), fun h => hzval (Subgroup.zpowers_eq_bot.mp h),
    normal_of_le_center _ hcentral, inferInstance, hcentral⟩

theorem card_quotient_lt (N : Subgroup A) [Finite A] (hN : N ≠ ⊥) :
    Nat.card (A ⧸ N) < Nat.card A := by
  conv_rhs => rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  exact lt_mul_of_one_lt_right (Nat.card_pos)
    ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN)

theorem of_nilpotent (A : Type u) [Group A] [Finite A] [Group.IsNilpotent A] :
    IsSupersolvable A := by
  have aux : ∀ n, ∀ (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G],
      Nat.card G = n → IsSupersolvable G := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G _ _ _ hn
      rcases subsingleton_or_nontrivial G with hG | hG
      · letI := hG
        exact of_subsingleton G
      · letI := hG
        obtain ⟨N, hN, hnormal, hcyclic, _⟩ := exists_central_cyclic_normal G
        letI := hnormal
        letI := hcyclic
        have hcard : Nat.card (G ⧸ N) < n := by
          rw [← hn]
          exact card_quotient_lt N hN
        letI : IsSupersolvable (G ⧸ N) := ih _ hcard (G ⧸ N) rfl
        exact of_cyclic_normal_quotient N
  exact aux _ A rfl

end FiniteSupersolvable

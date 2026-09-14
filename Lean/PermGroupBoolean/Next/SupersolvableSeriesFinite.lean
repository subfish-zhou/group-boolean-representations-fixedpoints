import PermGroupBoolean.Next.SupersolvableSeriesBasic

universe u

namespace FiniteSupersolvable

/-- The natural-number presentation is exactly the usual finite, monotone,
globally normal series with cyclic adjacent quotients. -/
theorem isSupersolvable_iff_finite_series (A : Type u) [Group A] :
    IsSupersolvable A ↔
      ∃ m : ℕ, ∃ N : Fin (m + 1) → Subgroup A,
        N 0 = ⊥ ∧ N (Fin.last m) = ⊤ ∧ Monotone N ∧
        ∃ hnormal : ∀ i, (N i).Normal,
          ∀ i : Fin m,
            letI := hnormal i.castSucc
            IsCyclic (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) := by
  constructor
  · rintro ⟨⟨s⟩⟩
    refine ⟨s.length, fun i => s.term i, s.first, s.last, ?_,
      fun i => s.normal i, fun i => s.cyclic i i.isLt⟩
    exact Fin.monotone_iff_le_succ.mpr (fun i => s.ascending i i.isLt)
  · rintro ⟨m, N, hfirst, hlast, hmono, hnormal, hcyclic⟩
    refine ⟨⟨{
      length := m
      term := fun i => N ⟨min i m, Nat.lt_succ_of_le (Nat.min_le_right i m)⟩
      first := by simpa using hfirst
      last := by simpa using hlast
      ascending := ?_
      normal := fun i => hnormal _
      cyclic := ?_
    }⟩⟩
    · intro i _
      exact hmono (show (⟨min i m, _⟩ : Fin (m + 1)) ≤ ⟨min (i + 1) m, _⟩ from
        min_le_min_right m (Nat.le_succ i))
    · intro i hi
      let factor (j k : Fin (m + 1)) : Prop :=
        letI := hnormal j
        IsCyclic (N k ⧸ (N j).subgroupOf (N k))
      change factor ⟨min i m, _⟩ ⟨min (i + 1) m, _⟩
      have hleft :
          (⟨min i m, Nat.lt_succ_of_le (Nat.min_le_right i m)⟩ : Fin (m + 1)) =
            (⟨i, hi⟩ : Fin m).castSucc :=
        Fin.ext (Nat.min_eq_left (Nat.le_of_lt hi))
      have hright :
          (⟨min (i + 1) m, Nat.lt_succ_of_le (Nat.min_le_right (i + 1) m)⟩ :
            Fin (m + 1)) = (⟨i, hi⟩ : Fin m).succ :=
        Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt hi))
      rw [hleft, hright]
      exact hcyclic ⟨i, hi⟩

end FiniteSupersolvable

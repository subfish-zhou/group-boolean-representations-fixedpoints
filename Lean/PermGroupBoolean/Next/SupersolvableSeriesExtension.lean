import PermGroupBoolean.Next.SupersolvableSeriesClosure

universe u

namespace FiniteSupersolvable

variable {A : Type u} [Group A]

theorem cyclic_bot_factor (U : Subgroup A) [IsCyclic U] :
    IsCyclic (U ⧸ (⊥ : Subgroup A).subgroupOf U) :=
  isCyclic_of_surjective (QuotientGroup.mk' _) QuotientGroup.mk_surjective

/-- Pull back a quotient series and prepend the bottom term. The first new
factor is the cyclic kernel; all later factors inject into quotient factors. -/
def NormalCyclicSeries.liftQuotient (N : Subgroup A) [N.Normal] [IsCyclic N]
    (s : NormalCyclicSeries (A ⧸ N)) : NormalCyclicSeries A where
  length := s.length + 1
  term
    | 0 => ⊥
    | i + 1 => (s.term i).comap (QuotientGroup.mk' N)
  first := rfl
  last := by simp [s.last]
  ascending i hi := by
    cases i with
    | zero => exact bot_le
    | succ i => exact Subgroup.comap_mono (s.ascending i (by omega))
  normal i := by
    cases i with
    | zero => infer_instance
    | succ i =>
      letI := s.normal i
      exact Subgroup.normal_comap _
  cyclic i hi := by
    cases i with
    | zero =>
      dsimp
      have hfirst : (s.term 0).comap (QuotientGroup.mk' N) = N := by
        rw [s.first, MonoidHom.comap_bot, QuotientGroup.ker_mk']
      haveI : IsCyclic ((s.term 0).comap (QuotientGroup.mk' N)) :=
        (MulEquiv.subgroupCongr hfirst).isCyclic.mpr inferInstance
      exact cyclic_bot_factor _
    | succ i =>
      letI := s.normal i
      letI := s.cyclic i (by omega)
      exact cyclic_comap_factor (QuotientGroup.mk' N) (s.term i) (s.term (i + 1))

theorem of_cyclic_normal_quotient (N : Subgroup A) [N.Normal] [IsCyclic N]
    [IsSupersolvable (A ⧸ N)] : IsSupersolvable A := by
  obtain ⟨s⟩ := IsSupersolvable.exists_series (A := A ⧸ N)
  exact ⟨⟨s.liftQuotient N⟩⟩

end FiniteSupersolvable

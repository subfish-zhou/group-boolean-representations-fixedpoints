import PermGroupBoolean.Next.SupersolvableSeriesBasic

universe u v

namespace FiniteSupersolvable

variable {A : Type u} {B : Type v} [Group A] [Group B]

theorem of_subsingleton (A : Type u) [Group A] [Subsingleton A] :
    IsSupersolvable A := by
  refine ⟨⟨{
    length := 0
    term := fun _ => ⊥
    first := rfl
    last := ?_
    ascending := by omega
    normal := fun _ => inferInstance
    cyclic := by omega
  }⟩⟩
  exact Subsingleton.elim _ _

def NormalCyclicSeries.subgroup (s : NormalCyclicSeries A) (S : Subgroup A) :
    NormalCyclicSeries S where
  length := s.length
  term i := (s.term i).comap S.subtype
  first := by simp [s.first]
  last := by simp [s.last]
  ascending i hi := Subgroup.comap_mono (s.ascending i hi)
  normal i := by
    letI := s.normal i
    infer_instance
  cyclic i hi := by
    letI := s.normal i
    letI := s.cyclic i hi
    exact cyclic_comap_factor S.subtype (s.term i) (s.term (i + 1))

theorem subgroup (A : Type u) [Group A] [IsSupersolvable A] (S : Subgroup A) :
    IsSupersolvable S := by
  obtain ⟨s⟩ := IsSupersolvable.exists_series (A := A)
  exact ⟨⟨s.subgroup S⟩⟩

def NormalCyclicSeries.map (s : NormalCyclicSeries A) (f : A →* B)
    (hf : Function.Surjective f) : NormalCyclicSeries B where
  length := s.length
  term i := (s.term i).map f
  first := by simp [s.first]
  last := by simp [s.last, Subgroup.map_top_of_surjective f hf]
  ascending i hi := Subgroup.map_mono (s.ascending i hi)
  normal i := (s.normal i).map f hf
  cyclic i hi := by
    letI := s.normal i
    letI := s.cyclic i hi
    exact cyclic_map_factor f hf (s.term i) (s.term (i + 1))

theorem of_surjective [IsSupersolvable A] (f : A →* B)
    (hf : Function.Surjective f) : IsSupersolvable B := by
  obtain ⟨s⟩ := IsSupersolvable.exists_series (A := A)
  exact ⟨⟨s.map f hf⟩⟩

theorem range [IsSupersolvable A] (f : A →* B) : IsSupersolvable f.range :=
  of_surjective f.rangeRestrict f.rangeRestrict_surjective

theorem of_mulEquiv [IsSupersolvable A] (e : A ≃* B) : IsSupersolvable B :=
  of_surjective e.toMonoidHom e.surjective

theorem quotient [IsSupersolvable A] (N : Subgroup A) [N.Normal] :
    IsSupersolvable (A ⧸ N) :=
  of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective

/-- The first non-bottom term has a bottom predecessor, so is itself cyclic. -/
theorem exists_nontrivial_cyclic_normal (A : Type u) [Group A] [Finite A]
    [Nontrivial A] [IsSupersolvable A] :
    ∃ N : Subgroup A, N ≠ ⊥ ∧ N.Normal ∧ IsCyclic N := by
  classical
  obtain ⟨s⟩ := IsSupersolvable.exists_series (A := A)
  have hex : ∃ i, s.term i ≠ ⊥ := ⟨s.length, by rw [s.last]; exact top_ne_bot⟩
  have hj : Nat.find hex ≤ s.length :=
    Nat.find_min' hex (by rw [s.last]; exact top_ne_bot)
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, s.first] at this
    exact this rfl
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hiprev : s.term i = ⊥ := by
    by_contra h
    exact Nat.find_min hex (by omega) h
  have hilength : i < s.length := by omega
  letI := s.normal i
  letI := s.cyclic i hilength
  have hbottom : (s.term i).subgroupOf (s.term (i + 1)) = ⊥ := by
    rw [hiprev, Subgroup.bot_subgroupOf]
  refine ⟨s.term (i + 1), ?_, s.normal (i + 1), ?_⟩
  · simpa only [hi, Nat.succ_eq_add_one] using Nat.find_spec hex
  · exact ((QuotientGroup.quotientMulEquivOfEq hbottom).trans
      QuotientGroup.quotientBot).isCyclic.mp inferInstance

end FiniteSupersolvable

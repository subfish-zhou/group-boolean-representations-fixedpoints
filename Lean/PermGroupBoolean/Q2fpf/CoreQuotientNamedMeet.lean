import PermGroupBoolean.GroupTheory.QuotientMeet
import PermGroupBoolean.Q2fpf.ActiveLabelMeet

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

section QuotientNamedMeet

variable {G N : Subgroup (Equiv.Perm (Fin n))} [N.Normal]

/-- `namedMeetRecovers`, but with every subgroup pushed forward along the
quotient map by a normal subgroup contained in `G`. The labels themselves still
live over the original `G`; only the subgroup meet data is quotiented. -/
def quotientNamedMeetRecovers
    (G : Subgroup (Equiv.Perm (Fin n)))
    (N : Subgroup (Equiv.Perm (Fin n))) [N.Normal]
    (S : Finset (ActiveFPFLabel G)) : Prop :=
  ∀ τ : (Equiv.Perm (Fin n)) ⧸ N, τ ∈ (outsideStab G).map (QuotientGroup.mk' N) →
    (∀ α ∈ S, τ ∈ (activeLabelStab α).map (QuotientGroup.mk' N)) →
    τ ∈ G.map (QuotientGroup.mk' N)

omit [N.Normal] in
theorem le_outsideStab_of_le (hNG : N ≤ G) :
    N ≤ outsideStab G :=
  hNG.trans (le_outsideStab G)

omit [N.Normal] in
theorem le_activeLabelStab_of_le (hNG : N ≤ G) (α : ActiveFPFLabel G) :
    N ≤ activeLabelStab α :=
  hNG.trans (le_activeLabelStab α)

/-- Finite active-label meets commute with quotienting by any normal subgroup
contained in `G`. -/
theorem map_iInf_activeLabelStab_subtype (hNG : N ≤ G)
    (S : Finset (ActiveFPFLabel G)) :
    (⨅ α : {α // α ∈ S}, activeLabelStab α.1).map (QuotientGroup.mk' N) =
      ⨅ α : {α // α ∈ S}, (activeLabelStab α.1).map (QuotientGroup.mk' N) := by
  simpa using map_iInf_subtype_mk' (N := N) (s := S)
    (K := fun α : ActiveFPFLabel G => activeLabelStab α)
    (fun α => le_activeLabelStab_of_le (G := G) (N := N) hNG α)

/-- `namedMeetRecovers` is invariant under quotienting by any normal subgroup
already contained in `G`, provided we only quotient the subgroup data. -/
theorem namedMeetRecovers_iff_quotientNamedMeetRecovers (hNG : N ≤ G)
    (S : Finset (ActiveFPFLabel G)) :
    namedMeetRecovers G S ↔ quotientNamedMeetRecovers G N S := by
  constructor
  · intro hRec τ hτU hτLabels
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective N τ
    have hσU : σ ∈ outsideStab G :=
      (mk'_mem_map_iff (N := N) (K := outsideStab G)
        (le_outsideStab_of_le (G := G) (N := N) hNG)).mp hτU
    have hσLabels : ∀ α ∈ S, σ ∈ activeLabelStab α := by
      intro α hα
      exact (mk'_mem_map_iff (N := N) (K := activeLabelStab α)
        (le_activeLabelStab_of_le (G := G) (N := N) hNG α)).mp (hτLabels α hα)
    exact Subgroup.mem_map_of_mem (QuotientGroup.mk' N) (hRec σ hσU hσLabels)
  · intro hRec σ hσU hσLabels
    have hqG : QuotientGroup.mk' N σ ∈ G.map (QuotientGroup.mk' N) := by
      apply hRec (QuotientGroup.mk' N σ)
      · exact Subgroup.mem_map_of_mem (QuotientGroup.mk' N) hσU
      · intro α hα
        exact Subgroup.mem_map_of_mem (QuotientGroup.mk' N) (hσLabels α hα)
    exact (mk'_mem_map_iff (N := N) (K := G) hNG).mp hqG

/-- Private outsider witnesses remain private after passing to the quotient by
any normal subgroup already contained in `G`. -/
theorem privateOutsiders_map_of_privateOutsiders
    {S : Finset (ActiveFPFLabel G)}
    (hNG : N ≤ G)
    (hPrivate :
      ∀ α ∈ S, ∃ σ : Equiv.Perm (Fin n),
        σ ∈ outsideStab G ∧
        σ ∉ G ∧
        σ ∉ activeLabelStab α ∧
        ∀ β ∈ S, β ≠ α → σ ∈ activeLabelStab β) :
    ∀ α ∈ S, ∃ τ : (Equiv.Perm (Fin n)) ⧸ N,
      τ ∈ (outsideStab G).map (QuotientGroup.mk' N) ∧
      τ ∉ G.map (QuotientGroup.mk' N) ∧
      τ ∉ (activeLabelStab α).map (QuotientGroup.mk' N) ∧
      ∀ β ∈ S, β ≠ α → τ ∈ (activeLabelStab β).map (QuotientGroup.mk' N) := by
  intro α hα
  obtain ⟨σ, hσU, hσnotG, hσnotα, hσOthers⟩ := hPrivate α hα
  refine ⟨QuotientGroup.mk' N σ, Subgroup.mem_map_of_mem (QuotientGroup.mk' N) hσU, ?_, ?_, ?_⟩
  · intro hqG
    exact hσnotG <| (mk'_mem_map_iff (N := N) (K := G) hNG).mp hqG
  · intro hqα
    exact hσnotα <| (mk'_mem_map_iff (N := N) (K := activeLabelStab α)
      (le_activeLabelStab_of_le (G := G) (N := N) hNG α)).mp hqα
  · intro β hβ hβα
    exact Subgroup.mem_map_of_mem (QuotientGroup.mk' N) (hσOthers β hβ hβα)

/-- The minimal/private outsider witness theorem from `ActiveLabelMeet` descends
through quotienting by any normal subgroup contained in `G`. -/
theorem exists_finite_activeLabel_meet_recovers_with_private_outsiders_quotient
    {G : Subgroup (Equiv.Perm (Fin n))} (hK : KActExact G)
    {N : Subgroup (Equiv.Perm (Fin n))} [N.Normal] (hNG : N ≤ G) :
    ∃ S : Finset (ActiveFPFLabel G),
      quotientNamedMeetRecovers G N S ∧
      (∀ α ∈ S, ∃ τ : (Equiv.Perm (Fin n)) ⧸ N,
        τ ∈ (outsideStab G).map (QuotientGroup.mk' N) ∧
        τ ∉ G.map (QuotientGroup.mk' N) ∧
        τ ∉ (activeLabelStab α).map (QuotientGroup.mk' N) ∧
        ∀ β ∈ S, β ≠ α → τ ∈ (activeLabelStab β).map (QuotientGroup.mk' N)) := by
  obtain ⟨S, hSRec, hSPrivate⟩ :=
    exists_finite_activeLabel_meet_recovers_with_private_outsiders hK
  refine ⟨S, ?_, ?_⟩
  · exact (namedMeetRecovers_iff_quotientNamedMeetRecovers (G := G) (N := N) hNG S).mp hSRec
  · exact privateOutsiders_map_of_privateOutsiders (G := G) (N := N) (S := S) hNG hSPrivate

/-- The "nonnormal core quotient" specialization: quotienting by the normal core
preserves the same named-meet recoverability predicate. -/
theorem namedMeetRecovers_iff_quotientNamedMeetRecovers_normalCore
    (G : Subgroup (Equiv.Perm (Fin n)))
    (S : Finset (ActiveFPFLabel G)) :
    namedMeetRecovers G S ↔ quotientNamedMeetRecovers G G.normalCore S :=
  namedMeetRecovers_iff_quotientNamedMeetRecovers (G := G) (N := G.normalCore)
    G.normalCore_le S

/-- The private-outsider witness theorem pushed all the way down to the quotient
by `G.normalCore`. -/
theorem exists_finite_activeLabel_meet_recovers_with_private_outsiders_normalCore
    {G : Subgroup (Equiv.Perm (Fin n))} (hK : KActExact G) :
    ∃ S : Finset (ActiveFPFLabel G),
      quotientNamedMeetRecovers G G.normalCore S ∧
      (∀ α ∈ S, ∃ τ : (Equiv.Perm (Fin n)) ⧸ G.normalCore,
        τ ∈ (outsideStab G).map (QuotientGroup.mk' G.normalCore) ∧
        τ ∉ G.map (QuotientGroup.mk' G.normalCore) ∧
        τ ∉ (activeLabelStab α).map (QuotientGroup.mk' G.normalCore) ∧
        ∀ β ∈ S, β ≠ α →
          τ ∈ (activeLabelStab β).map (QuotientGroup.mk' G.normalCore)) := by
  simpa using
    exists_finite_activeLabel_meet_recovers_with_private_outsiders_quotient
      (G := G) (N := G.normalCore) hK G.normalCore_le

end QuotientNamedMeet

end PermGroupBoolean.Q2fpf

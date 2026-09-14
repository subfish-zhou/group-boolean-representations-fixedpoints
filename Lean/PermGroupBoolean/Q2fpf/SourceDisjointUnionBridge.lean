import PermGroupBoolean.Q2fpf.SameSourceLabelCompression

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

noncomputable section

/-- List-indexed named meet for a finite family of active-label stabilizers. -/
def listNamedMeet {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) : Subgroup (Equiv.Perm (Fin n)) :=
  ⨅ (α : {x // x ∈ labels}), activeLabelStab α.1

/-- Pairwise right action on a graph edge. -/
def pairRightAct (p : BoolSeq n × BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    BoolSeq n × BoolSeq n :=
  (p.1.rightAct σ, p.2.rightAct σ)

/-- The saturation of a component under a subgroup `U`. -/
def pairSaturation (U : Subgroup (Equiv.Perm (Fin n)))
    (Γ : Set (BoolSeq n × BoolSeq n)) : Set (BoolSeq n × BoolSeq n) :=
  {q | ∃ p ∈ Γ, ∃ σ ∈ U, q = pairRightAct p σ}

/-- The named graph family of the packed labels. The extra zero-background
component is added only when this family is forgotten to an uncoloured union. -/
def packedGraphFamily {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) :
    {α // α ∈ labels} → Set (BoolSeq n × BoolSeq n) :=
  fun α => labelGraph α.1

/-- The uncoloured union of the selected graphs together with the zero background. -/
def uncolouredUnion {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) : Set (BoolSeq n × BoolSeq n) :=
  (⋃ α ∈ {x | x ∈ labels}, labelGraph α) ∪ zeroBackground labels

theorem uncolouredUnion_eq_residualGraphOf
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) :
    uncolouredUnion labels = residualGraphOf labels := by
  ext p
  simp [uncolouredUnion, residualGraphOf, selectedGraph]

/-- A separation property for a union graph with respect to `outsideStab G`. -/
def UnionGraphSeparation {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) : Prop :=
  (∀ α ∈ labels,
      residualGraphOf labels ∩
        pairSaturation (outsideStab G) (labelGraph α) = labelGraph α) ∧
  (residualGraphOf labels ∩
      pairSaturation (outsideStab G) (zeroBackground labels) =
    zeroBackground labels)

lemma unionGraphSeparation_subset_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hSep : UnionGraphSeparation labels) :
    graphStabIn (outsideStab G) (residualGraphOf labels) ≤
      listNamedMeet labels := by
  intro σ hσ
  rw [listNamedMeet, Subgroup.mem_iInf]
  intro α
  have hσU : σ ∈ outsideStab G := hσ.1
  have hPres : preservesPairwise (residualGraphOf labels) σ := hσ.2.1
  have hPresInv : preservesPairwise (residualGraphOf labels) σ⁻¹ := hσ.2.2
  have hSepα :
      residualGraphOf labels ∩
        pairSaturation (outsideStab G) (labelGraph α.1) = labelGraph α.1 :=
    hSep.1 α.1 α.2
  have hσα : σ ∈ activeLabelStab α.1 := by
    constructor
    · exact hσU
    · constructor
      · intro p hp
        have hSat :
            pairRightAct p σ ∈
              pairSaturation (outsideStab G) (labelGraph α.1) := by
          exact ⟨p, hp, σ, hσU, rfl⟩
        have hRes : pairRightAct p σ ∈ residualGraphOf labels := by
          have hpRes : p ∈ residualGraphOf labels := by
            have hsub : labelGraph α.1 ⊆ residualGraphOf labels := by
              rw [← hSepα]
              exact Set.inter_subset_left
            exact hsub hp
          exact hPres p hpRes
        have hBoth :
            pairRightAct p σ ∈
              residualGraphOf labels ∩
                pairSaturation (outsideStab G) (labelGraph α.1) :=
          ⟨hRes, hSat⟩
        rw [hSepα] at hBoth
        exact hBoth
      · intro p hp
        have hσinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
        have hSat :
            pairRightAct p σ⁻¹ ∈
              pairSaturation (outsideStab G) (labelGraph α.1) := by
          exact ⟨p, hp, σ⁻¹, hσinvU, rfl⟩
        have hRes : pairRightAct p σ⁻¹ ∈ residualGraphOf labels := by
          have hpRes : p ∈ residualGraphOf labels := by
            have hsub : labelGraph α.1 ⊆ residualGraphOf labels := by
              rw [← hSepα]
              exact Set.inter_subset_left
            exact hsub hp
          exact hPresInv p hpRes
        have hBoth :
            pairRightAct p σ⁻¹ ∈
              residualGraphOf labels ∩
                pairSaturation (outsideStab G) (labelGraph α.1) :=
          ⟨hRes, hSat⟩
        rw [hSepα] at hBoth
        exact hBoth
  exact hσα

lemma zeroBackground_preserves_of_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (σ : Equiv.Perm (Fin n))
    (hσU : σ ∈ outsideStab G)
    (hσ : ∀ α ∈ labels, σ ∈ activeLabelStab α) :
    preservesPairwise (zeroBackground labels) σ := by
  intro p hp
  rcases hp with ⟨hpFixed, hpSel, hpZero⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hIn
    have hFixedInv : ∀ x ∈ fullyFixed G, x.rightAct σ⁻¹ = x :=
      (outsideStab G).inv_mem hσU
    have hp1Eq : p.1 = (p.1.rightAct σ).rightAct σ⁻¹ := by
      calc
        p.1 = p.1.rightAct (σ * σ⁻¹) := by
          rw [mul_inv_cancel]
          exact (BoolSeq.rightAct_one_perm p.1).symm
        _ = (p.1.rightAct σ).rightAct σ⁻¹ := BoolSeq.rightAct_mul p.1 σ σ⁻¹
    have hFixedContra : p.1 ∈ fullyFixed G := by
      rw [hp1Eq]
      have h1 :
          (p.1.rightAct σ).rightAct σ⁻¹ = p.1.rightAct σ :=
        hFixedInv (p.1.rightAct σ) hIn
      rw [h1]
      exact hIn
    exact hpFixed hFixedContra
  · intro hIn
    rcases hIn with ⟨α, hα, hpαSource⟩
    have hAct : σ⁻¹ ∈ activeLabelStab α :=
      (activeLabelStab α).inv_mem (hσ α hα)
    have hpAlpha : p.1 ∈ α.source := by
      have hPresRaw := hAct.2.1
      have hPoint : (p.1.rightAct σ, α.label (p.1.rightAct σ)) ∈ labelGraph α := by
        exact ⟨hpαSource, rfl⟩
      have hPres :
          ((p.1.rightAct σ).rightAct σ⁻¹,
            (α.label (p.1.rightAct σ)).rightAct σ⁻¹) ∈ labelGraph α :=
        hPresRaw (p.1.rightAct σ, α.label (p.1.rightAct σ)) hPoint
      have hp1 :
          (p.1.rightAct σ).rightAct σ⁻¹ = p.1 := by
        calc
          (p.1.rightAct σ).rightAct σ⁻¹ = p.1.rightAct (σ * σ⁻¹) :=
            (BoolSeq.rightAct_mul p.1 σ σ⁻¹).symm
          _ = p.1.rightAct 1 := by rw [mul_inv_cancel]
          _ = p.1 := BoolSeq.rightAct_one_perm p.1
      rw [hp1] at hPres
      exact hPres.1
    exact hpSel ⟨α, hα, hpAlpha⟩
  · rw [hpZero]
    funext i
    rfl

lemma listNamedMeet_subset_unionGraphSeparation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hNonempty : labels ≠ []) :
    listNamedMeet labels ≤
      graphStabIn (outsideStab G) (residualGraphOf labels) := by
  intro σ hσ
  have hσAll : ∀ α ∈ labels, σ ∈ activeLabelStab α := by
    intro α hα
    have h1 : σ ∈ listNamedMeet labels := hσ
    rw [listNamedMeet, Subgroup.mem_iInf] at h1
    exact h1 ⟨α, hα⟩
  have hσU : σ ∈ outsideStab G := by
    cases h : labels with
    | nil => contradiction
    | cons head tail =>
        have hHead : head ∈ labels := by
          rw [h]
          simp
        exact (hσAll head hHead).1
  constructor
  · exact hσU
  · constructor
    · intro p hp
      cases hp with
      | inl hpSel =>
          rcases hpSel with ⟨α, hα, hpα⟩
          have hAct := hσAll α hα
          have hPres := hAct.2.1
          have hpRes : (p.1.rightAct σ, p.2.rightAct σ) ∈ labelGraph α :=
            hPres p hpα
          exact Or.inl ⟨α, hα, hpRes⟩
      | inr hpZero =>
          exact Or.inr
            (zeroBackground_preserves_of_outsideStab labels σ hσU hσAll p hpZero)
    · intro p hp
      cases hp with
      | inl hpSel =>
          rcases hpSel with ⟨α, hα, hpα⟩
          have hAct := hσAll α hα
          have hPresInv := hAct.2.2
          have hpRes : (p.1.rightAct σ⁻¹, p.2.rightAct σ⁻¹) ∈ labelGraph α :=
            hPresInv p hpα
          exact Or.inl ⟨α, hα, hpRes⟩
      | inr hpZero =>
          have hσinvAll : ∀ α ∈ labels, σ⁻¹ ∈ activeLabelStab α := by
            intro α hα
            exact (activeLabelStab α).inv_mem (hσAll α hα)
          have hσinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
          exact Or.inr
            (zeroBackground_preserves_of_outsideStab
              labels σ⁻¹ hσinvU hσinvAll p hpZero)

theorem graphStabIn_residualGraphOf_eq_listNamedMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hNonempty : labels ≠ [])
    (hSep : UnionGraphSeparation labels) :
    graphStabIn (outsideStab G) (residualGraphOf labels) =
      listNamedMeet labels := by
  apply le_antisymm
  · exact unionGraphSeparation_subset_activeLabelStab labels hSep
  · exact listNamedMeet_subset_unionGraphSeparation labels hNonempty

theorem recoverable_of_unionGraphSeparation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hNonempty : labels ≠ [])
    (hDisj : sourcePairwiseDisjoint labels)
    (hSep : UnionGraphSeparation labels)
    (hExact : listNamedMeet labels = G) :
    RecoverableActiveBaseSelection G := by
  refine ⟨labels, hNonempty, hDisj, ?_⟩
  rw [graphStabIn_residualGraphOf_eq_listNamedMeet labels hNonempty hSep]
  exact hExact

lemma listNamedMeet_singleton_packedLabel_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hα₀ : α₀ ∈ S)
    (hsource : ∀ α ∈ S, α.source = α₀.source)
    (E : SameSourceEncoding (G := G) S α₀) :
    listNamedMeet [E.packedLabel hsource] =
      sameSourceStabIntersection (G := G) S := by
  have h1 :
      listNamedMeet [E.packedLabel hsource] =
        activeLabelStab (E.packedLabel hsource) := by
    dsimp [listNamedMeet]
    apply le_antisymm
    · intro σ hσ
      rw [Subgroup.mem_iInf] at hσ
      exact hσ ⟨E.packedLabel hsource, by simp⟩
    · intro σ hσ
      rw [Subgroup.mem_iInf]
      rintro ⟨α, hα⟩
      have hEq : α = E.packedLabel hsource := by simpa using hα
      subst α
      exact hσ
  rw [h1]
  exact SameSourceEncoding.activeLabelStab_packedLabel_eq_sameSourceStabIntersection
    (G := G) hα₀ hsource E

theorem recoverable_of_sameSource_packedLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hα₀ : α₀ ∈ S)
    (hsource : ∀ α ∈ S, α.source = α₀.source)
    (E : SameSourceEncoding (G := G) S α₀)
    (hSep : UnionGraphSeparation [E.packedLabel hsource])
    (hExact : sameSourceStabIntersection (G := G) S = G) :
    RecoverableActiveBaseSelection G := by
  apply recoverable_of_unionGraphSeparation [E.packedLabel hsource]
  · simp
  · intro α hα β hβ hneq
    have hαEq : α = E.packedLabel hsource := by simpa using hα
    have hβEq : β = E.packedLabel hsource := by simpa using hβ
    subst α
    subst β
    exact (hneq rfl).elim
  · exact hSep
  · rw [listNamedMeet_singleton_packedLabel_eq (G := G) hα₀ hsource E]
    exact hExact

end

end PermGroupBoolean.Q2fpf

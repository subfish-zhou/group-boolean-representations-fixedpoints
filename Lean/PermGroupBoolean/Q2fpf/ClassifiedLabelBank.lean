import PermGroupBoolean.Q2fpf.SourceDisjointUnionBridge
import PermGroupBoolean.Q2fpf.Bridge2Helpers

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {κ : Type*}

noncomputable section

/-- The classifier image of one literal component. -/
def classifierImage {G : Subgroup (Equiv.Perm (Fin n))}
    (classifier : BoolSeq n × BoolSeq n → κ)
    (α : ActiveFPFLabel G) : Set κ :=
  classifier '' labelGraph α

/-- Selected-graph-only separation: literal components do not splice under
outside saturation. This is the zero-background-free analogue of
`SourceDisjointUnionBridge.UnionGraphSeparation`. -/
def LiteralUnionSeparation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) : Prop :=
  ∀ α ∈ labels,
    selectedGraph labels ∩
      pairSaturation (outsideStab G) (labelGraph α) = labelGraph α

lemma graphStabIn_selectedGraph_le_listNamedMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hSep : LiteralUnionSeparation labels) :
    graphStabIn (outsideStab G) (selectedGraph labels) ≤
      listNamedMeet labels := by
  intro σ hσ
  rw [listNamedMeet, Subgroup.mem_iInf]
  intro α
  have hσU : σ ∈ outsideStab G := hσ.1
  have hPres : preservesPairwise (selectedGraph labels) σ := hσ.2.1
  have hPresInv : preservesPairwise (selectedGraph labels) σ⁻¹ := hσ.2.2
  have hSepα :
      selectedGraph labels ∩
        pairSaturation (outsideStab G) (labelGraph α.1) = labelGraph α.1 :=
    hSep α.1 α.2
  refine ⟨hσU, ?_, ?_⟩
  · intro p hp
    have hpSel : p ∈ selectedGraph labels := ⟨α.1, α.2, hp⟩
    have hSat :
        pairRightAct p σ ∈
          pairSaturation (outsideStab G) (labelGraph α.1) := by
      exact ⟨p, hp, σ, hσU, rfl⟩
    have hSel :
        pairRightAct p σ ∈ selectedGraph labels :=
      hPres p hpSel
    have hBoth :
        pairRightAct p σ ∈
          selectedGraph labels ∩
            pairSaturation (outsideStab G) (labelGraph α.1) :=
      ⟨hSel, hSat⟩
    rw [hSepα] at hBoth
    exact hBoth
  · intro p hp
    have hpSel : p ∈ selectedGraph labels := ⟨α.1, α.2, hp⟩
    have hσinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
    have hSat :
        pairRightAct p σ⁻¹ ∈
          pairSaturation (outsideStab G) (labelGraph α.1) := by
      exact ⟨p, hp, σ⁻¹, hσinvU, rfl⟩
    have hSel :
        pairRightAct p σ⁻¹ ∈ selectedGraph labels :=
      hPresInv p hpSel
    have hBoth :
        pairRightAct p σ⁻¹ ∈
          selectedGraph labels ∩
            pairSaturation (outsideStab G) (labelGraph α.1) :=
      ⟨hSel, hSat⟩
    rw [hSepα] at hBoth
    exact hBoth

lemma listNamedMeet_le_graphStabIn_selectedGraph
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hNonempty : labels ≠ []) :
    listNamedMeet labels ≤
      graphStabIn (outsideStab G) (selectedGraph labels) := by
  intro σ hσ
  have hσAll : ∀ α ∈ labels, σ ∈ activeLabelStab α := by
    intro α hα
    have h1 : σ ∈ listNamedMeet labels := hσ
    rw [listNamedMeet, Subgroup.mem_iInf] at h1
    exact h1 ⟨α, hα⟩
  have hσU : σ ∈ outsideStab G := by
    cases hlabels : labels with
    | nil =>
        contradiction
    | cons head tail =>
        have hHead : head ∈ labels := by
          rw [hlabels]
          simp
        exact (hσAll head hHead).1
  refine ⟨hσU, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨α, hα, hpα⟩
    exact ⟨α, hα, (hσAll α hα).2.1 p hpα⟩
  · intro p hp
    rcases hp with ⟨α, hα, hpα⟩
    exact ⟨α, hα, (hσAll α hα).2.2 p hpα⟩

theorem graphStabIn_selectedGraph_eq_listNamedMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hNonempty : labels ≠ [])
    (hSep : LiteralUnionSeparation labels) :
    graphStabIn (outsideStab G) (selectedGraph labels) =
      listNamedMeet labels := by
  apply le_antisymm
  · exact graphStabIn_selectedGraph_le_listNamedMeet labels hSep
  · exact listNamedMeet_le_graphStabIn_selectedGraph labels hNonempty

/-- A reusable no-splicing package for arbitrary intrinsic classifiers on
literal graph pairs. The classifier assumptions are exactly:

1. invariance under `pairRightAct` by the relevant outside stabilizer;
2. explicit pairwise separation of classifier images across distinct
   components in the chosen finite label list. -/
structure ClassifiedLabelBank
    (G : Subgroup (Equiv.Perm (Fin n))) (κ : Type*) where
  labels : List (ActiveFPFLabel G)
  classifier : BoolSeq n × BoolSeq n → κ
  classifier_pairRightAct_invariant :
    ∀ ⦃σ : Equiv.Perm (Fin n)⦄, σ ∈ outsideStab G → ∀ p,
      classifier (pairRightAct p σ) = classifier p
  component_classifier_images_separated :
    ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β →
      Disjoint (classifierImage classifier α) (classifierImage classifier β)

namespace ClassifiedLabelBank

variable {G : Subgroup (Equiv.Perm (Fin n))}

theorem mem_classifierImage_of_mem_pairSaturation
    (B : ClassifiedLabelBank (n := n) G κ)
    {α : ActiveFPFLabel G}
    {q : BoolSeq n × BoolSeq n}
    (hq : q ∈ pairSaturation (outsideStab G) (labelGraph α)) :
    B.classifier q ∈ classifierImage B.classifier α := by
  rcases hq with ⟨p, hp, σ, hσU, rfl⟩
  refine ⟨p, hp, ?_⟩
  symm
  exact B.classifier_pairRightAct_invariant (σ := σ) hσU p

theorem literalUnionSeparation
    (B : ClassifiedLabelBank (n := n) G κ) :
    LiteralUnionSeparation B.labels := by
  intro α hα
  ext q
  constructor
  · rintro ⟨hqUnion, hqSat⟩
    rcases hqUnion with ⟨β, hβ, hqβ⟩
    by_cases hβα : β = α
    · simpa [hβα] using hqβ
    · have hDisj :=
        B.component_classifier_images_separated β hβ α hα hβα
      have hqβImg : B.classifier q ∈ classifierImage B.classifier β :=
        ⟨q, hqβ, rfl⟩
      have hqαImg : B.classifier q ∈ classifierImage B.classifier α :=
        B.mem_classifierImage_of_mem_pairSaturation hqSat
      exact False.elim ((Set.disjoint_left.mp hDisj) hqβImg hqαImg)
  · intro hq
    refine ⟨?_, ?_⟩
    · exact ⟨α, hα, hq⟩
    · exact ⟨q, hq, 1, (outsideStab G).one_mem, by
        simp [pairRightAct, BoolSeq.rightAct_one_perm]⟩

theorem selectedGraph_stabilizer_eq_listNamedMeet
    (B : ClassifiedLabelBank (n := n) G κ)
    (hNonempty : B.labels ≠ []) :
    graphStabIn (outsideStab G) (selectedGraph B.labels) =
      listNamedMeet B.labels := by
  exact
    graphStabIn_selectedGraph_eq_listNamedMeet
      (G := G) B.labels hNonempty B.literalUnionSeparation

theorem recoverable
    (B : ClassifiedLabelBank (n := n) G κ)
    (hNonempty : B.labels ≠ [])
    (hDisj : sourcePairwiseDisjoint B.labels)
    (hMeet : listNamedMeet B.labels = G) :
    RecoverableActiveBaseSelection G := by
  have hSelExact :
      graphStabIn (outsideStab G) (selectedGraph B.labels) = G := by
    rw [B.selectedGraph_stabilizer_eq_listNamedMeet hNonempty]
    exact hMeet
  have hRes :
      graphStabIn (outsideStab G) (residualGraphOf B.labels) = G :=
    graphStab_residual_eq_G_of_selected_le
      B.labels
      (by rw [hSelExact])
  exact ⟨B.labels, hNonempty, hDisj, hRes⟩

end ClassifiedLabelBank

end

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.SourceDisjointUnionBridge
import PermGroupBoolean.Q2fpf.Bridge2Helpers

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Transparent interval-maximal predicate: `G` is proper in `U` and there is
no strict intermediate subgroup between them. -/
def IsMaximalOver
    (G U : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  G < U ∧ ∀ K, G ≤ K → K ≤ U → K = G ∨ K = U

/-- Membership in `activeLabelStab α` always implies membership in `outsideStab G`. -/
theorem activeLabelStab_le_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    activeLabelStab α ≤ outsideStab G := by
  intro σ hσ
  exact hσ.1

/-- For `σ ∈ outsideStab G`, outside points remain outside after right action by `σ`. -/
theorem outside_rightAct_not_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G)
    {y : BoolSeq n}
    (hyC : y ∉ fullyFixed G) :
    y.rightAct σ ∉ fullyFixed G := by
  intro hyσF
  apply hyC
  have hσinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
  have hFixInv : (y.rightAct σ).rightAct σ⁻¹ = y.rightAct σ :=
    hσinvU (y.rightAct σ) hyσF
  have hUndo : (y.rightAct σ).rightAct σ⁻¹ = y := by
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  have hyEq : y = y.rightAct σ := hUndo.symm.trans hFixInv
  rw [hyEq]
  exact hyσF

/-- Outside saturation of one active label never lands in `fullyFixed G` on the target side. -/
theorem pairSaturation_labelGraph_target_outside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {q : BoolSeq n × BoolSeq n}
    (hq : q ∈ pairSaturation (outsideStab G) (labelGraph α)) :
    q.2 ∉ fullyFixed G := by
  rcases hq with ⟨p, hp, σ, hσU, rfl⟩
  change p.2.rightAct σ ∉ fullyFixed G
  have hpOut : p.2 ∉ fullyFixed G := by
    rw [hp.2]
    exact activeFPFLabel_target_outside α hp.1
  exact outside_rightAct_not_fullyFixed hσU hpOut

/-- Every `σ ∈ outsideStab G` fixes `BoolSeq.zero` pointwise. -/
theorem zero_rightAct_eq_zero_of_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G) :
    (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero :=
  hσU BoolSeq.zero (zero_in_fullyFixed G)

/-- Outside saturation of singleton zero-background always has zero target. -/
theorem pairSaturation_zeroBackground_target_zero_singleton
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {q : BoolSeq n × BoolSeq n}
    (hq : q ∈ pairSaturation (outsideStab G) (zeroBackground [α])) :
    q.2 = BoolSeq.zero := by
  rcases hq with ⟨p, hp, σ, hσU, rfl⟩
  change p.2.rightAct σ = BoolSeq.zero
  rw [hp.2.2, zero_rightAct_eq_zero_of_mem_outsideStab hσU]

/-- Singleton named meet is exactly the corresponding active label stabilizer. -/
theorem listNamedMeet_singleton_eq_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    listNamedMeet [α] = activeLabelStab α := by
  dsimp [listNamedMeet]
  apply le_antisymm
  · intro σ hσ
    rw [Subgroup.mem_iInf] at hσ
    exact hσ ⟨α, by simp⟩
  · intro σ hσ
    rw [Subgroup.mem_iInf]
    intro i
    rcases i with ⟨β, hβ⟩
    have hβα : β = α := by simpa using hβ
    simpa [hβα] using hσ

/-- Label-component separation for singleton residual graph. -/
theorem singleton_label_component_separation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    residualGraphOf [α] ∩ pairSaturation (outsideStab G) (labelGraph α) = labelGraph α := by
  ext q
  constructor
  · rintro ⟨hqRes, hqSat⟩
    have hqOut : q.2 ∉ fullyFixed G :=
      pairSaturation_labelGraph_target_outside α hqSat
    rcases hqRes with hqSel | hqZero
    · rw [selectedGraph_singleton_eq_labelGraph α] at hqSel
      exact hqSel
    · have hqF : q.2 ∈ fullyFixed G := by
        rw [hqZero.2.2]
        exact zero_in_fullyFixed G
      exact False.elim (hqOut hqF)
  · intro hq
    refine ⟨Or.inl ?_, ?_⟩
    · rw [selectedGraph_singleton_eq_labelGraph α]
      exact hq
    · refine ⟨q, hq, 1, (outsideStab G).one_mem, ?_⟩
      simp [pairRightAct, BoolSeq.rightAct_one_perm]

/-- Zero-component separation for singleton residual graph. -/
theorem singleton_zero_component_separation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    residualGraphOf [α] ∩ pairSaturation (outsideStab G) (zeroBackground [α]) = zeroBackground [α] := by
  ext q
  constructor
  · rintro ⟨hqRes, hqSat⟩
    have hqZero : q.2 = BoolSeq.zero :=
      pairSaturation_zeroBackground_target_zero_singleton α hqSat
    rcases hqRes with hqSel | hqZeroBg
    · have hqOut : q.2 ∉ fullyFixed G :=
        selected_targets_outside_F (labels := [α]) hqSel
      have hqF : q.2 ∈ fullyFixed G := by
        rw [hqZero]
        exact zero_in_fullyFixed G
      exact False.elim (hqOut hqF)
    · exact hqZeroBg
  · intro hqZeroBg
    refine ⟨Or.inr hqZeroBg, ?_⟩
    refine ⟨q, hqZeroBg, 1, (outsideStab G).one_mem, ?_⟩
    simp [pairRightAct, BoolSeq.rightAct_one_perm]

/-- Singleton active/zero firewall packaged as `UnionGraphSeparation`. -/
theorem singleton_unionGraphSeparation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    UnionGraphSeparation [α] := by
  refine ⟨?_, singleton_zero_component_separation α⟩
  intro β hβ
  have hβα : β = α := by simpa using hβ
  simpa [hβα] using singleton_label_component_separation (G := G) α

/-- Under proper interval maximality and `KActExact`, extract one active label
whose stabilizer is exactly `G`. -/
theorem exists_singleton_activeLabelStab_eq_of_kActExact_of_maximalOutside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hProper : G < outsideStab G)
    (hMax : ∀ K, G ≤ K → K ≤ outsideStab G → K = G ∨ K = outsideStab G)
    (hK : KActExact G) :
    ∃ α : ActiveFPFLabel G, activeLabelStab α = G := by
  classical
  have hOutsideNotLe : ¬ outsideStab G ≤ G := not_le_of_gt hProper
  have hOutsideWitness : ∃ σ, σ ∈ outsideStab G ∧ σ ∉ G := by
    by_contra hNo
    apply hOutsideNotLe
    intro σ hσU
    by_contra hσG
    exact hNo ⟨σ, hσU, hσG⟩
  rcases hOutsideWitness with ⟨σ, hσU, hσNotG⟩
  have hNotAllPres : ¬ ∀ α : ActiveFPFLabel G, preservesLabel α σ := by
    intro hAll
    exact hσNotG (hK σ hσU hAll)
  have hBadLabel : ∃ α : ActiveFPFLabel G, ¬ preservesLabel α σ := by
    by_contra hNo
    apply hNotAllPres
    intro α
    by_contra hNotPres
    exact hNo ⟨α, hNotPres⟩
  rcases hBadLabel with ⟨α, hαBad⟩
  have hGLe : G ≤ activeLabelStab α := le_activeLabelStab α
  have hLeU : activeLabelStab α ≤ outsideStab G := activeLabelStab_le_outsideStab α
  rcases hMax (activeLabelStab α) hGLe hLeU with hEq | hEq
  · exact ⟨α, hEq⟩
  · have hσActive : σ ∈ activeLabelStab α := by
      simpa [hEq] using hσU
    have hPres : preservesLabel α σ :=
      preservesLabel_of_mem_activeLabelStab α hσActive
    exact False.elim (hαBad hPres)

/-- Maximal-outside recoverability theorem (separate properness + interval maximality). -/
theorem recoverable_of_kActExact_of_maximalOutside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hProper : G < outsideStab G)
    (hMax : ∀ K, G ≤ K → K ≤ outsideStab G → K = G ∨ K = outsideStab G)
    (hK : KActExact G) :
    RecoverableActiveBaseSelection G := by
  obtain ⟨α, hExact⟩ :=
    exists_singleton_activeLabelStab_eq_of_kActExact_of_maximalOutside
      hProper hMax hK
  have hMeet : listNamedMeet [α] = G := by
    rw [listNamedMeet_singleton_eq_activeLabelStab α, hExact]
  exact recoverable_of_unionGraphSeparation
    [α]
    (by simp)
    (singleton_sourcePairwiseDisjoint α)
    (singleton_unionGraphSeparation α)
    hMeet

/-- Bundled transparent wrapper using `IsMaximalOver` at `outsideStab G`. -/
theorem recoverable_of_kActExact_of_isMaximalOverOutside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hMaxOver : IsMaximalOver G (outsideStab G))
    (hK : KActExact G) :
    RecoverableActiveBaseSelection G :=
  recoverable_of_kActExact_of_maximalOutside
    hMaxOver.1
    (by
      intro K hGK hKU
      exact hMaxOver.2 K hGK hKU)
    hK

end PermGroupBoolean.Q2fpf


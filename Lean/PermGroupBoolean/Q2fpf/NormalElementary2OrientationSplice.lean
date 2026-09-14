import PermGroupBoolean.Q2fpf.HighDimRouterCore
import PermGroupBoolean.Q2fpf.SourceDisjointUnionBridge
import PermGroupBoolean.Q2fpf.MaximalOutsideRecoverability

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

section CoordinateKernels

variable {κ : Type*}

/-- The `i`-th coordinate quotient hyperplane in the explicit elementary-2
outside quotient `Multiplicative (κ → ZMod 2)`. -/
def orientationCoordKernel [DecidableEq κ] (i : κ) :
    Subgroup (Multiplicative (κ → ZMod 2)) :=
  { carrier := {v | Multiplicative.toAdd v i = 0}
    one_mem' := by
      rfl
    mul_mem' := by
      intro a b ha hb
      change (Multiplicative.toAdd a i + Multiplicative.toAdd b i) = 0
      rw [ha, hb]
      norm_num
    inv_mem' := by
      intro a ha
      change -Multiplicative.toAdd a i = 0
      rw [ha]
      norm_num }

@[simp] theorem mem_orientationCoordKernel_iff [DecidableEq κ]
    (i : κ) (v : Multiplicative (κ → ZMod 2)) :
    v ∈ orientationCoordKernel i ↔ Multiplicative.toAdd v i = 0 :=
  Iff.rfl

end CoordinateKernels

section LabelGraphOrbitDedup

variable {G : Subgroup (Equiv.Perm (Fin n))}

theorem pairRightAct_mul
    (p : BoolSeq n × BoolSeq n) (σ τ : Equiv.Perm (Fin n)) :
    pairRightAct (pairRightAct p σ) τ = pairRightAct p (σ * τ) := by
  ext <;> simp [pairRightAct, BoolSeq.rightAct_mul]

instance : MulAction (Equiv.Perm (Fin n)) (Set (BoolSeq n × BoolSeq n)) where
  smul σ Γ := {p | pairRightAct p σ ∈ Γ}
  one_smul Γ := by
    ext p
    change pairRightAct p (1 : Equiv.Perm (Fin n)) ∈ Γ ↔ p ∈ Γ
    simp [pairRightAct]
  mul_smul σ τ Γ := by
    ext p
    change pairRightAct p (σ * τ) ∈ Γ ↔ pairRightAct (pairRightAct p σ) τ ∈ Γ
    simp [pairRightAct_mul]

theorem mem_smul_set_iff_pairRightAct_mem
    (u : outsideStab G) (Γ : Set (BoolSeq n × BoolSeq n))
    (p : BoolSeq n × BoolSeq n) :
    p ∈ u • Γ ↔ pairRightAct p (u : Equiv.Perm (Fin n)) ∈ Γ :=
  Iff.rfl

/-- Viewing one label graph as a set acted on by `outsideStab G`, its
setwise stabilizer is exactly the ambient-relative subgroup carried by
`activeLabelStab`. -/
theorem graphStabilizer_labelGraph_eq_activeLabelStab_subgroupOf
    (α : ActiveFPFLabel G) :
    graphStabilizer (G := G) (labelGraph α) =
      (activeLabelStab α).subgroupOf (outsideStab G) := by
  ext u
  constructor
  · intro hu
    change (u : Equiv.Perm (Fin n)) ∈ activeLabelStab α
    have huSet : u • labelGraph α = labelGraph α :=
      MulAction.mem_stabilizer_iff.mp hu
    have huInvSet : u⁻¹ • labelGraph α = labelGraph α :=
      MulAction.mem_stabilizer_iff.mp
        ((graphStabilizer (G := G) (labelGraph α)).inv_mem hu)
    refine ⟨u.property, ?_, ?_⟩
    · intro p hp
      change p ∈ u • labelGraph α
      rwa [huSet]
    · intro p hp
      change p ∈ u⁻¹ • labelGraph α
      rwa [huInvSet]
  · intro hu
    rw [MulAction.mem_stabilizer_iff]
    ext p
    constructor
    · intro hp
      change pairRightAct p (u : Equiv.Perm (Fin n)) ∈ labelGraph α at hp
      have hBack := hu.2.2 _ hp
      have hBack' :
          pairRightAct (pairRightAct p (u : Equiv.Perm (Fin n)))
            ((u : Equiv.Perm (Fin n))⁻¹) ∈ labelGraph α := by
        simpa [pairRightAct] using hBack
      rcases hBack' with ⟨hpSource, hpLabel⟩
      have hUndo1 :
          (p.1.rightAct (u : Equiv.Perm (Fin n))).rightAct
            ((u : Equiv.Perm (Fin n))⁻¹) = p.1 := by
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
      have hUndo2 :
          (p.2.rightAct (u : Equiv.Perm (Fin n))).rightAct
            ((u : Equiv.Perm (Fin n))⁻¹) = p.2 := by
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
      refine ⟨?_, ?_⟩
      · simpa [pairRightAct, hUndo1] using hpSource
      · simpa [pairRightAct, hUndo1, hUndo2] using hpLabel
    · intro hp
      change pairRightAct p (u : Equiv.Perm (Fin n)) ∈ labelGraph α
      exact hu.2.1 _ hp

theorem listNamedMeet_subgroupOf_eq_iInf_graphStabilizer
    (labels : List (ActiveFPFLabel G)) :
    (listNamedMeet labels).subgroupOf (outsideStab G) =
      ⨅ α : {x // x ∈ labels}, graphStabilizer (G := G) (labelGraph α.1) := by
  ext u
  constructor
  · intro hu
    change (u : Equiv.Perm (Fin n)) ∈ listNamedMeet labels at hu
    rw [listNamedMeet, Subgroup.mem_iInf] at hu
    rw [Subgroup.mem_iInf]
    intro α
    have huα : (u : Equiv.Perm (Fin n)) ∈ activeLabelStab α.1 := hu α
    simpa [graphStabilizer_labelGraph_eq_activeLabelStab_subgroupOf
      (G := G) α.1] using huα
  · intro hu
    change (u : Equiv.Perm (Fin n)) ∈ listNamedMeet labels
    rw [listNamedMeet, Subgroup.mem_iInf]
    intro α
    rw [Subgroup.mem_iInf] at hu
    have huα : u ∈ graphStabilizer (G := G) (labelGraph α.1) := hu α
    simpa [graphStabilizer_labelGraph_eq_activeLabelStab_subgroupOf
      (G := G) α.1] using huα

theorem listNamedMeet_le_outsideStab_of_ne_nil
    (labels : List (ActiveFPFLabel G)) (hNonempty : labels ≠ []) :
    listNamedMeet labels ≤ outsideStab G := by
  cases hlabels : labels with
  | nil =>
      contradiction
  | cons α tail =>
      intro σ hσ
      have hσα : σ ∈ activeLabelStab α := by
        change σ ∈ listNamedMeet (α :: tail) at hσ
        rw [listNamedMeet, Subgroup.mem_iInf] at hσ
        exact hσ ⟨α, by simp⟩
      exact activeLabelStab_le_outsideStab α hσα

theorem subgroup_eq_of_subgroupOf_eq
    {H : Subgroup (Equiv.Perm (Fin n))}
    (hHU : H ≤ outsideStab G)
    (hEq : H.subgroupOf (outsideStab G) = G.subgroupOf (outsideStab G)) :
    H = G := by
  ext σ
  constructor
  · intro hσ
    have hσ' : (⟨σ, hHU hσ⟩ : outsideStab G) ∈ H.subgroupOf (outsideStab G) := hσ
    have : (⟨σ, hHU hσ⟩ : outsideStab G) ∈ G.subgroupOf (outsideStab G) := by
      simpa [hEq] using hσ'
    exact this
  · intro hσ
    have hσU : σ ∈ outsideStab G := le_outsideStab G hσ
    have hσ' : (⟨σ, hσU⟩ : outsideStab G) ∈ G.subgroupOf (outsideStab G) := hσ
    have : (⟨σ, hσU⟩ : outsideStab G) ∈ H.subgroupOf (outsideStab G) := by
      simpa [hEq] using hσ'
    exact this

end LabelGraphOrbitDedup

section NormalElementary2Splice

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {κ : Type*} [DecidableEq κ]

theorem iInf_comap_orientationCoordKernel_eq_ker
    (χ : OutsideSignMap (G := G) (V := κ → ZMod 2))
    {ι : Type*} [DecidableEq ι]
    (reps : Finset ι) (coord : ι → κ)
    (hcoordCover : ∀ k : κ, ∃ r ∈ reps, coord r = k) :
    (⨅ r ∈ reps, Subgroup.comap χ (orientationCoordKernel (coord r))) = χ.ker := by
  ext u
  constructor
  · intro hu
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    funext k
    obtain ⟨r, hr, hcoord⟩ := hcoordCover k
    have hur : u ∈ Subgroup.comap χ (orientationCoordKernel (coord r)) := by
      exact (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hu r) hr)
    change χ u ∈ orientationCoordKernel (coord r) at hur
    simpa [mem_orientationCoordKernel_iff, hcoord] using hur
  · intro hu
    rw [MonoidHom.mem_ker] at hu
    rw [Subgroup.mem_iInf]
    intro r
    rw [Subgroup.mem_iInf]
    intro hr
    change χ u ∈ orientationCoordKernel (coord r)
    simp [hu]

/-- Exact named-meet splice for the normal elementary-2 outside quotient:
deduplicate actual label graphs by orbit representatives, identify each
representative stabilizer with a coordinate hyperplane in
`outsideStab G / G`, and recover `G` as the full stabilizer meet. -/
theorem listNamedMeet_eq_of_normalElementary2QuotientOrientationSplice
    (labels : List (ActiveFPFLabel G))
    (hNonempty : labels ≠ [])
    (reps : Finset {α // α ∈ labels})
    (hgraphCover :
      ∀ i : {α // α ∈ labels},
        ∃ r ∈ reps,
          labelGraph i.1 ∈
            MulAction.orbit (outsideStab G) (labelGraph r.1))
    (coord : {α // α ∈ labels} → κ)
    (hcoordCover : ∀ k : κ, ∃ r ∈ reps, coord r = k)
    (χ : OutsideSignMap (G := G) (V := κ → ZMod 2))
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    (hsplice :
      ∀ r ∈ reps,
        (activeLabelStab r.1).subgroupOf (outsideStab G) =
          Subgroup.comap χ (orientationCoordKernel (coord r))) :
    listNamedMeet labels = G := by
  classical
  have hDedup :
      (⨅ i : {α // α ∈ labels}, graphStabilizer (G := G) (labelGraph i.1)) =
        ⨅ r ∈ reps, graphStabilizer (G := G) (labelGraph r.1) := by
    simpa using
      graphOrbitDedup_iInf_eq
        (G := G)
        (A := Multiplicative (κ → ZMod 2))
        (Γ := fun i : {α // α ∈ labels} => labelGraph i.1)
        (s := Finset.univ)
        (reps := reps)
        (hreps := by
          intro r hr
          simp)
        (hcover := by
          intro i hi
          simpa using hgraphCover i)
        (χ := χ)
        (hχker := hχker)
        (hker := by
          intro i hi u hu
          have hu' : (u : Equiv.Perm (Fin n)) ∈ activeLabelStab i.1 :=
            le_activeLabelStab i.1 hu
          simpa [graphStabilizer_labelGraph_eq_activeLabelStab_subgroupOf
            (G := G) i.1] using hu')
  have hRepEq :
      (⨅ r ∈ reps, graphStabilizer (G := G) (labelGraph r.1)) =
        ⨅ r ∈ reps, Subgroup.comap χ (orientationCoordKernel (coord r)) := by
    ext u
    constructor
    · intro hu
      rw [Subgroup.mem_iInf]
      intro r
      rw [Subgroup.mem_iInf]
      intro hr
      have hur :
          u ∈ graphStabilizer (G := G) (labelGraph r.1) :=
        (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hu r) hr)
      have hEq :
          graphStabilizer (G := G) (labelGraph r.1) =
            Subgroup.comap χ (orientationCoordKernel (coord r)) := by
        calc
          graphStabilizer (G := G) (labelGraph r.1) =
              (activeLabelStab r.1).subgroupOf (outsideStab G) :=
            graphStabilizer_labelGraph_eq_activeLabelStab_subgroupOf
              (G := G) r.1
          _ = Subgroup.comap χ (orientationCoordKernel (coord r)) :=
            hsplice r hr
      simpa [hEq] using hur
    · intro hu
      rw [Subgroup.mem_iInf]
      intro r
      rw [Subgroup.mem_iInf]
      intro hr
      have hur :
          u ∈ Subgroup.comap χ (orientationCoordKernel (coord r)) :=
        (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hu r) hr)
      have hEq :
          graphStabilizer (G := G) (labelGraph r.1) =
            Subgroup.comap χ (orientationCoordKernel (coord r)) := by
        calc
          graphStabilizer (G := G) (labelGraph r.1) =
              (activeLabelStab r.1).subgroupOf (outsideStab G) :=
            graphStabilizer_labelGraph_eq_activeLabelStab_subgroupOf
              (G := G) r.1
          _ = Subgroup.comap χ (orientationCoordKernel (coord r)) :=
            hsplice r hr
      simpa [hEq] using hur
  have hMeetSubgroupOf :
      (listNamedMeet labels).subgroupOf (outsideStab G) =
        G.subgroupOf (outsideStab G) := by
    calc
      (listNamedMeet labels).subgroupOf (outsideStab G) =
          (⨅ i : {α // α ∈ labels}, graphStabilizer (G := G) (labelGraph i.1)) :=
        listNamedMeet_subgroupOf_eq_iInf_graphStabilizer (G := G) labels
      _ = ⨅ r ∈ reps, graphStabilizer (G := G) (labelGraph r.1) :=
        hDedup
      _ = ⨅ r ∈ reps, Subgroup.comap χ (orientationCoordKernel (coord r)) :=
        hRepEq
      _ = χ.ker :=
        iInf_comap_orientationCoordKernel_eq_ker
          (G := G) χ reps coord hcoordCover
      _ = G.subgroupOf (outsideStab G) :=
        hχker
  exact
    subgroup_eq_of_subgroupOf_eq
      (G := G)
      (listNamedMeet_le_outsideStab_of_ne_nil (G := G) labels hNonempty)
      hMeetSubgroupOf

/-- End-to-end recoverability splice for the normal elementary-2 quotient
branch. The caller supplies the geometric separation data for the chosen label
family, together with the coordinatewise quotient-hyperplane description of the
representative label stabilizers. -/
theorem recoverable_of_normalElementary2QuotientOrientationSplice
    (labels : List (ActiveFPFLabel G))
    (hNonempty : labels ≠ [])
    (hDisj : sourcePairwiseDisjoint labels)
    (hSep : UnionGraphSeparation labels)
    (reps : Finset {α // α ∈ labels})
    (hgraphCover :
      ∀ i : {α // α ∈ labels},
        ∃ r ∈ reps,
          labelGraph i.1 ∈
            MulAction.orbit (outsideStab G) (labelGraph r.1))
    (coord : {α // α ∈ labels} → κ)
    (hcoordCover : ∀ k : κ, ∃ r ∈ reps, coord r = k)
    (χ : OutsideSignMap (G := G) (V := κ → ZMod 2))
    (hχker : χ.ker = G.subgroupOf (outsideStab G))
    (hsplice :
      ∀ r ∈ reps,
        (activeLabelStab r.1).subgroupOf (outsideStab G) =
          Subgroup.comap χ (orientationCoordKernel (coord r))) :
    RecoverableActiveBaseSelection G := by
  have hMeet :
      listNamedMeet labels = G :=
    listNamedMeet_eq_of_normalElementary2QuotientOrientationSplice
      (G := G) (κ := κ) labels hNonempty reps hgraphCover coord hcoordCover χ hχker hsplice
  exact
    recoverable_of_unionGraphSeparation labels hNonempty hDisj hSep hMeet

end NormalElementary2Splice

end PermGroupBoolean.Q2fpf

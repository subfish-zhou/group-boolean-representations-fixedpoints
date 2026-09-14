import PermGroupBoolean.Q2fpf.HookedOutsideStabSeal
import PermGroupBoolean.Q2fpf.SourceDisjointCutPacketsFunctionalOrbitGraphFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

namespace HookedOutsideStabSealData

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- The hooked ordinary relation used as an exact zero seal for `outsideStab G`.
-/
def hookedRelation
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m) :
    Set (BoolSeq n) :=
  Set.range (d.hookedCode hm)

@[simp] theorem mem_hookedRelation
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m)
    {x : BoolSeq n} :
    x ∈ d.hookedRelation hm ↔ ∃ b : Fin d.m, d.hookedCode hm b = x := by
  rfl

@[simp] theorem hookedCode_mem_hookedRelation
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m)
    (b : Fin d.m) :
    d.hookedCode hm b ∈ d.hookedRelation hm :=
  ⟨b, rfl⟩

theorem relationStabilizer_hookedRelation_eq
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m) :
    relationStabilizer (d.hookedRelation hm) = outsideStab G := by
  ext σ
  constructor
  · intro hσ
    have hCov : d.HookedCodeCovariant hm σ := by
      intro b
      have hb : d.hookedCode hm b ∈ d.hookedRelation hm :=
        d.hookedCode_mem_hookedRelation hm b
      rcases (hσ (d.hookedCode hm b)).1 hb with ⟨c, hc⟩
      exact ⟨c, hc⟩
    exact d.blockPreserving_mem_outsideStab σ (d.hookedChainRigidity hm hCov)
  · intro hσ
    intro x
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨b, ?_⟩
      exact (d.hookedCode_rightAct_of_mem_outsideStab hm hσ b).symm
    · intro hxσ
      have hσinv : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσ
      rcases hxσ with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      calc
        d.hookedCode hm b
            = (d.hookedCode hm b).rightAct σ⁻¹ :=
              (d.hookedCode_rightAct_of_mem_outsideStab hm hσinv b).symm
        _ = (x.rightAct σ).rightAct σ⁻¹ := by rw [← hb]
        _ = x := by simpa using (BoolSeq.rightAct_mul x σ σ⁻¹).symm

theorem hookedCode_ne_zero
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m)
    (b : Fin d.m) :
    d.hookedCode hm b ≠ BoolSeq.zero := by
  by_cases hb0 : b = d.zeroBlock hm
  · let i : Fin n := d.rep (d.oneBlock hm)
    intro hZero
    have hTrue : d.hookedCode hm b i = true := by
      have hEq : d.blockIndex i = d.oneBlock hm := by
        simpa [i] using d.blockIndex_rep (d.oneBlock hm)
      simp [hb0, d.hookedCode_zero_apply hm i, hEq]
    have hFalse : d.hookedCode hm b i = false := by
      simp [hZero, BoolSeq.zero]
    rw [hFalse] at hTrue
    cases hTrue
  · let i : Fin n := d.rep b
    intro hZero
    have hTrue : d.hookedCode hm b i = true := by
      have hLe : d.blockIndex i ≤ b := by
        simpa [i] using (d.blockIndex_rep b).le
      simpa [d.hookedCode_apply_of_ne_zero hm hb0 i] using decide_eq_true hLe
    have hFalse : d.hookedCode hm b i = false := by
      simp [hZero, BoolSeq.zero]
    rw [hFalse] at hTrue
    cases hTrue

theorem zero_not_mem_hookedRelation
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m) :
    (BoolSeq.zero : BoolSeq n) ∉ d.hookedRelation hm := by
  rintro ⟨b, hb⟩
  exact d.hookedCode_ne_zero hm b hb

theorem hookedCode_last_eq_one
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m) :
    let b : Fin d.m := ⟨d.m - 1, by omega⟩
    d.hookedCode hm b = BoolSeq.one := by
  classical
  let b : Fin d.m := ⟨d.m - 1, by omega⟩
  have hb0 : b ≠ d.zeroBlock hm := by
    intro hb0
    have hVal : d.m - 1 = 0 := by
      simpa [b, HookedOutsideStabSealData.zeroBlock] using congrArg Fin.val hb0
    omega
  funext j
  have hLe : d.blockIndex j ≤ b := by
    change (d.blockIndex j).val ≤ d.m - 1
    omega
  simpa [b, BoolSeq.one, d.hookedCode_apply_of_ne_zero hm hb0 j] using decide_eq_true hLe

theorem one_mem_hookedRelation
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m) :
    (BoolSeq.one : BoolSeq n) ∈ d.hookedRelation hm := by
  classical
  refine ⟨⟨d.m - 1, by omega⟩, ?_⟩
  simpa using d.hookedCode_last_eq_one hm

theorem hookedRelation_disjoint_payload
    (d : HookedOutsideStabSealData (n := n) G) (hm : 2 ≤ d.m)
    (P : Set (BoolSeq n))
    (havoid : ∀ b : Fin d.m, d.hookedCode hm b ∉ P) :
    Disjoint (d.hookedRelation hm) P := by
  refine Set.disjoint_left.2 ?_
  intro x hxR hxP
  rcases hxR with ⟨b, rfl⟩
  exact havoid b hxP

end HookedOutsideStabSealData

/-- Thin adapter: reuse the hooked ordinary relation as the exact zero seal for
the source-disjoint cut-packets compiler, while keeping a literal avoidance
witness explicit. -/
def sourceDisjointCutPacketsFunctionalOrbitGraphFPFData_of_hookedOutsideStabZeroSeal
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hDisj : sourcePairwiseDisjoint labels)
    (hTargetNonzero :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.zero)
    (hTargetNonone :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.one)
    (hTargetNonloop :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1)
    (hTargetNoncomplement :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1.complement)
    (hExact :
      graphStabIn (outsideStab G) (selectedGraph labels) = G)
    (d : HookedOutsideStabSealData (n := n) G)
    (hm : 2 ≤ d.m)
    (hAvoid :
      ∀ b : Fin d.m, d.hookedCode hm b ∉ selectedSource labels) :
    FunctionalOrbitGraphFPFData (n := n) G :=
  sourceDisjointCutPacketsFunctionalOrbitGraphFPFData
    (n := n) (G := G) labels hDisj
    hTargetNonzero hTargetNonone hTargetNonloop hTargetNoncomplement
    hExact
    (d.hookedRelation hm)
    (d.relationStabilizer_hookedRelation_eq hm)
    (d.hookedRelation_disjoint_payload hm (selectedSource labels) hAvoid)
    (d.zero_not_mem_hookedRelation hm)
    (d.one_mem_hookedRelation hm)

/-- FPF endpoint routed through the hooked exact zero-seal adapter. -/
theorem sourceDisjointCutPackets_fpfRepresentable_of_hookedOutsideStabZeroSeal
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    (labels : List (ActiveFPFLabel G))
    (hDisj : sourcePairwiseDisjoint labels)
    (hTargetNonzero :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.zero)
    (hTargetNonone :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.one)
    (hTargetNonloop :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1)
    (hTargetNoncomplement :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1.complement)
    (hExact :
      graphStabIn (outsideStab G) (selectedGraph labels) = G)
    (d : HookedOutsideStabSealData (n := n) G)
    (hm : 2 ≤ d.m)
    (hAvoid :
      ∀ b : Fin d.m, d.hookedCode hm b ∉ selectedSource labels) :
    FPFRepresentable G := by
  exact
    (sourceDisjointCutPacketsFunctionalOrbitGraphFPFData_of_hookedOutsideStabZeroSeal
      (n := n) (G := G) labels hDisj
      hTargetNonzero hTargetNonone hTargetNonloop hTargetNoncomplement
      hExact d hm hAvoid).toFPFRepresentable

end

end PermGroupBoolean.Q2fpf

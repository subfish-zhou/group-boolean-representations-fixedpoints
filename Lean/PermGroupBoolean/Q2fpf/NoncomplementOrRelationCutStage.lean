import PermGroupBoolean.Q2fpf.KActExactCutChain
import PermGroupBoolean.Q2fpf.SourceOrbitRelationCut
import PermGroupBoolean.Q2fpf.Consumer

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The label is pointwise the complement map on its source packet. -/
def PureComplementPacket
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G) : Prop :=
  ∀ y ∈ α.source, α.label y = y.complement

/-- The label is nowhere the complement map on its source packet. -/
def NoncomplementPacket
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G) : Prop :=
  ∀ y ∈ α.source, α.label y ≠ y.complement

theorem source_eq_sourceOrbit_of_mem
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G)
    {x : BoolSeq n} (hx : x ∈ α.source) :
    α.source = sourceOrbit G x := by
  ext y
  constructor
  · intro hy
    rcases α.source_transitive x hx y hy with ⟨σ, hσ⟩
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    rw [hσ]
    exact α.source_invariant x hx σ σ.property

theorem pureComplementPacket_of_exists_eq_complement
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G)
    {x : BoolSeq n} (hx : x ∈ α.source)
    (hComp : α.label x = x.complement) :
    PureComplementPacket α := by
  intro y hy
  rcases α.source_transitive x hx y hy with ⟨σ, hσ⟩
  calc
    α.label y = α.label (x.rightAct (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ = (α.label x).rightAct (σ : Equiv.Perm (Fin n)) :=
      α.equivariant (σ : Equiv.Perm (Fin n)) σ.property x hx
    _ = x.complement.rightAct (σ : Equiv.Perm (Fin n)) := by rw [hComp]
    _ = (x.rightAct (σ : Equiv.Perm (Fin n))).complement := by
      rw [← complement_rightAct x (σ : Equiv.Perm (Fin n))]
    _ = y.complement := by rw [hσ]

theorem noncomplementPacket_of_not_pureComplement
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G)
    (hNotPure : ¬ PureComplementPacket α) :
    NoncomplementPacket α := by
  intro y hy hEq
  apply hNotPure
  exact pureComplementPacket_of_exists_eq_complement α hy hEq

theorem activeLabelStab_eq_inf_sourceOrbitRelationStabilizer_of_pureComplement
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G)
    {x : BoolSeq n} (hx : x ∈ α.source)
    (hPure : PureComplementPacket α) :
    activeLabelStab α =
      outsideStab G ⊓ sourceOrbitRelationStabilizer G x := by
  ext σ
  have hSource : α.source = sourceOrbit G x :=
    source_eq_sourceOrbit_of_mem α hx
  constructor
  · intro hσ
    refine ⟨hσ.1, ?_⟩
    have hForward := hσ.2.1
    have hBackward := hσ.2.2
    exact (mem_sourceOrbitRelationStabilizer_iff (G := G) (x := x) (σ := σ)).2 <| by
      intro A
      constructor
      · intro hA
        have hASource : A ∈ α.source := by simpa [hSource] using hA
        have hPair : (A, α.label A) ∈ labelGraph α := ⟨hASource, rfl⟩
        have hPairσ := hForward (A, α.label A) hPair
        simpa [hSource] using hPairσ.1
      · intro hAσ
        have hAσSource : A.rightAct σ ∈ α.source := by
          simpa [hSource] using hAσ
        have hPairσ : (A.rightAct σ, α.label (A.rightAct σ)) ∈ labelGraph α :=
          ⟨hAσSource, rfl⟩
        have hPair := hBackward (A.rightAct σ, α.label (A.rightAct σ)) hPairσ
        have hASource : A ∈ α.source := by
          simpa [← BoolSeq.rightAct_mul] using hPair.1
        simpa [hSource] using hASource
  · rintro ⟨hσU, hσRel⟩
    refine ⟨hσU, ?_, ?_⟩
    · have hσRel' :=
          (mem_sourceOrbitRelationStabilizer_iff (G := G) (x := x) (σ := σ)).1 hσRel
      intro p hp
      rcases hp with ⟨hpSource, hpLabel⟩
      have hpOrbit : p.1 ∈ sourceOrbit G x := by simpa [hSource] using hpSource
      have hpOrbitσ : p.1.rightAct σ ∈ sourceOrbit G x := (hσRel' p.1).1 hpOrbit
      have hpSourceσ : p.1.rightAct σ ∈ α.source := by
        simpa [hSource] using hpOrbitσ
      exact ⟨hpSourceσ, by
        rw [hpLabel, hPure p.1 hpSource, ← complement_rightAct p.1 σ,
          hPure (p.1.rightAct σ) hpSourceσ]⟩
    · have hσRelInv :
          σ⁻¹ ∈ sourceOrbitRelationStabilizer G x :=
        (sourceOrbitRelationStabilizer G x).inv_mem hσRel
      have hσRelInv' :=
          (mem_sourceOrbitRelationStabilizer_iff (G := G) (x := x) (σ := σ⁻¹)).1 hσRelInv
      intro p hp
      rcases hp with ⟨hpSource, hpLabel⟩
      have hpOrbit : p.1 ∈ sourceOrbit G x := by simpa [hSource] using hpSource
      have hpOrbitσ : p.1.rightAct σ⁻¹ ∈ sourceOrbit G x := (hσRelInv' p.1).1 hpOrbit
      have hpSourceσ : p.1.rightAct σ⁻¹ ∈ α.source := by
        simpa [hSource] using hpOrbitσ
      exact ⟨hpSourceσ, by
        rw [hpLabel, hPure p.1 hpSource, ← complement_rightAct p.1 σ⁻¹,
          hPure (p.1.rightAct σ⁻¹) hpSourceσ]⟩

theorem inf_activeLabelStab_eq_inf_sourceOrbitRelationStabilizer_of_pureComplement
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : H ≤ outsideStab G)
    {x : BoolSeq n} (hx : x ∈ α.source)
    (hPure : PureComplementPacket α) :
    H ⊓ activeLabelStab α =
      H ⊓ sourceOrbitRelationStabilizer G x := by
  calc
    H ⊓ activeLabelStab α
        = H ⊓ (outsideStab G ⊓ sourceOrbitRelationStabilizer G x) := by
            rw [activeLabelStab_eq_inf_sourceOrbitRelationStabilizer_of_pureComplement
              α hx hPure]
    _ = (H ⊓ outsideStab G) ⊓ sourceOrbitRelationStabilizer G x := by
      rw [inf_assoc]
    _ = H ⊓ sourceOrbitRelationStabilizer G x := by
      rw [inf_eq_left.mpr hH]

theorem strictCut_relationCut_or_noncomplementPacket
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : H ≤ outsideStab G)
    {x : BoolSeq n} (hx : x ∈ α.source)
    (hCut : H ⊓ activeLabelStab α < H) :
    H ⊓ sourceOrbitRelationStabilizer G x < H ∨
      NoncomplementPacket α := by
  by_cases hRel : H ⊓ sourceOrbitRelationStabilizer G x < H
  · exact Or.inl hRel
  · right
    apply noncomplementPacket_of_not_pureComplement
    intro hPure
    have hEqRel : H ⊓ sourceOrbitRelationStabilizer G x = H := by
      apply le_antisymm inf_le_left
      by_contra hNotLe
      have hNe : H ⊓ sourceOrbitRelationStabilizer G x ≠ H := by
        intro hEq
        exact hNotLe (by simp [hEq])
      exact hRel (lt_of_le_of_ne inf_le_left hNe)
    have hEqActive :
        H ⊓ activeLabelStab α = H := by
      rw [inf_activeLabelStab_eq_inf_sourceOrbitRelationStabilizer_of_pureComplement
        α H hH hx hPure, hEqRel]
    exact hCut.2 (by simp [hEqActive])

theorem strictCut_sourceOrbitRelationStabilizer_of_pureComplement
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : H ≤ outsideStab G)
    {x : BoolSeq n} (hx : x ∈ α.source)
    (hPure : PureComplementPacket α)
    (hCut : H ⊓ activeLabelStab α < H) :
    H ⊓ sourceOrbitRelationStabilizer G x < H := by
  rw [← inf_activeLabelStab_eq_inf_sourceOrbitRelationStabilizer_of_pureComplement
    α H hH hx hPure]
  exact hCut

namespace KActExactCutChain

theorem currentStage_le_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))} (chain : KActExactCutChain G)
    (i : Fin chain.m) :
    chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ≤ outsideStab G := by
  by_cases hzero : i.1 = 0
  · have hEq : (⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ : Fin (chain.m + 1)) = 0 := by
      ext
      simp [hzero]
    rw [hEq, chain.start]
  · rcases Nat.exists_eq_succ_of_ne_zero hzero with ⟨k, hk⟩
    let j : Fin chain.m := ⟨k, Nat.lt_of_succ_lt (hk ▸ i.isLt)⟩
    have hEq : (⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ : Fin (chain.m + 1)) = j.succ := by
      ext
      simp [j, hk]
    rw [hEq, chain.step j]
    intro σ hσ
    exact hσ.2.1

theorem relationCut_or_noncomplementPacket
    {G : Subgroup (Equiv.Perm (Fin n))} (chain : KActExactCutChain G)
    (i : Fin chain.m) :
    ∃ x ∈ (chain.label i).source,
      chain.H i.succ =
        chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ⊓
          activeLabelStab (chain.label i) ∧
      chain.H i.succ < chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ∧
      (chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ⊓
          sourceOrbitRelationStabilizer G x <
            chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ∨
        NoncomplementPacket (chain.label i)) := by
  rcases (chain.label i).active with ⟨x, hx, _⟩
  refine ⟨x, hx, chain.step i, chain.strict i, ?_⟩
  exact strictCut_relationCut_or_noncomplementPacket
    (chain.label i) (chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
    (chain.currentStage_le_outsideStab i) hx (by
      simpa [chain.step i] using chain.strict i)

theorem pureComplement_next_eq_current_inf_sourceOrbitRelationStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))} (chain : KActExactCutChain G)
    (i : Fin chain.m)
    (hPure : PureComplementPacket (chain.label i)) :
    ∃ x ∈ (chain.label i).source,
      chain.H i.succ =
        chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ⊓
          sourceOrbitRelationStabilizer G x ∧
      chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ⊓
          sourceOrbitRelationStabilizer G x <
        chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ := by
  rcases (chain.label i).active with ⟨x, hx, _⟩
  refine ⟨x, hx, ?_, ?_⟩
  · calc
      chain.H i.succ
          = chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ⊓ activeLabelStab (chain.label i) :=
              chain.step i
      _ = chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ⊓
            sourceOrbitRelationStabilizer G x :=
          inf_activeLabelStab_eq_inf_sourceOrbitRelationStabilizer_of_pureComplement
            (chain.label i) (chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
            (chain.currentStage_le_outsideStab i) hx hPure
  · have hCut :
        chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ⊓ activeLabelStab (chain.label i) <
          chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ := by
        simpa [chain.step i] using chain.strict i
    exact strictCut_sourceOrbitRelationStabilizer_of_pureComplement
      (chain.label i) (chain.H ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      (chain.currentStage_le_outsideStab i) hx hPure hCut

end KActExactCutChain

end PermGroupBoolean.Q2fpf

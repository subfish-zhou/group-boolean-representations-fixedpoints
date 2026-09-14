import PermGroupBoolean.Q2fpf.FiniteActiveHittingFamily
import PermGroupBoolean.Q2fpf.RankwiseComplementSwitch

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BoolSeq
open BooleanQ2

variable {n : ℕ}

/-- Complement-relocated source set for an active label:
`{x | x.complement ∈ α.source}`. -/
def complementRelocateActiveLabelSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) : Set (BoolSeq n) :=
  {x | x.complement ∈ α.source}

@[simp] theorem mem_complementRelocateActiveLabelSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (x : BoolSeq n) :
    x ∈ complementRelocateActiveLabelSource α ↔ x.complement ∈ α.source :=
  Iff.rfl

@[simp] theorem complement_mem_complementRelocateActiveLabelSource_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (x : BoolSeq n) :
    x.complement ∈ complementRelocateActiveLabelSource α ↔ x ∈ α.source := by
  simp [complementRelocateActiveLabelSource]

theorem mem_fullyFixed_complement_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {x : BoolSeq n} :
    x.complement ∈ fullyFixed G ↔ x ∈ fullyFixed G := by
  constructor
  · intro hx σ hσ
    have hFixed := hx σ hσ
    have hComp := congrArg BoolSeq.complement hFixed
    simpa [complement_rightAct] using hComp
  · intro hx σ hσ
    have hFixed := hx σ hσ
    have hComp := congrArg BoolSeq.complement hFixed
    simpa [complement_rightAct] using hComp

/-- Relocate an active label by complementing both source and target:
`sourceC = {x | x.complement ∈ α.source}`,
`labelC x = (α.label x.complement).complement`. -/
def complementRelocateActiveLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) : ActiveFPFLabel G where
  source := complementRelocateActiveLabelSource α
  label := fun x => (α.label x.complement).complement
  source_outside := by
    intro x hx hxFixed
    exact α.source_outside hx ((mem_fullyFixed_complement_iff (G := G)).2 hxFixed)
  source_invariant := by
    intro x hx σ hσ
    have hMoved : x.complement.rightAct σ ∈ α.source :=
      α.source_invariant x.complement hx σ hσ
    simpa [complement_rightAct] using hMoved
  source_transitive := by
    intro x hx y hy
    obtain ⟨σ, hσEq⟩ :=
      α.source_transitive x.complement hx y.complement hy
    refine ⟨σ, ?_⟩
    calc
      y = y.complement.complement := by simp
      _ = (x.complement.rightAct (σ : Equiv.Perm (Fin n))).complement := by rw [hσEq]
      _ = ((x.rightAct (σ : Equiv.Perm (Fin n))).complement).complement := by
            rw [← complement_rightAct x (σ : Equiv.Perm (Fin n))]
      _ = x.rightAct (σ : Equiv.Perm (Fin n)) := by simp
  equivariant := by
    intro σ hσ x hx
    have hEq := α.equivariant σ hσ x.complement hx
    have hComp := congrArg BoolSeq.complement hEq
    simpa [complement_rightAct] using hComp
  fpf := by
    intro x hx hEq
    have hComp := congrArg BoolSeq.complement hEq
    have hBase : α.label x.complement = x.complement := by
      simpa using hComp
    exact α.fpf x.complement hx hBase
  active := by
    obtain ⟨x, hx, hActive⟩ := α.active
    refine ⟨x.complement, ?_, ?_⟩
    · simpa [complementRelocateActiveLabelSource]
    · have hNotFixed : (α.label x).complement ∉ fullyFixed G := by
        intro hFixed
        exact hActive ((mem_fullyFixed_complement_iff (G := G)).1 hFixed)
      simpa using hNotFixed

/-- Public alias for complement relocation of active labels. -/
abbrev activeLabelComplementRelocation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) : ActiveFPFLabel G :=
  complementRelocateActiveLabel α

@[simp] theorem complementRelocateActiveLabel_source
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    (complementRelocateActiveLabel α).source = complementRelocateActiveLabelSource α := rfl

@[simp] theorem complementRelocateActiveLabel_label_apply
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (x : BoolSeq n) :
    (complementRelocateActiveLabel α).label x = (α.label x.complement).complement := rfl

@[simp] theorem mem_complementRelocateActiveLabel_source_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (x : BoolSeq n) :
    x ∈ (complementRelocateActiveLabel α).source ↔ x.complement ∈ α.source :=
  Iff.rfl

@[simp] theorem complement_mem_complementRelocateActiveLabel_source_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (x : BoolSeq n) :
    x.complement ∈ (complementRelocateActiveLabel α).source ↔ x ∈ α.source := by
  simp [complementRelocateActiveLabelSource]

theorem preservesLabel_complementRelocateActiveLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (σ : Equiv.Perm (Fin n)) :
    preservesLabel (complementRelocateActiveLabel α) σ ↔ preservesLabel α σ := by
  constructor
  · intro hRel
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxRel : x.complement ∈ (complementRelocateActiveLabel α).source := by
        simpa using hx
      have hxMoved :
          x.complement.rightAct σ ∈ (complementRelocateActiveLabel α).source :=
        hRel.1 x.complement hxRel
      simpa [complement_rightAct] using hxMoved
    · intro x hx
      have hxRel : x.complement ∈ (complementRelocateActiveLabel α).source := by
        simpa using hx
      have hEq :=
        hRel.2 x.complement hxRel
      have hComp := congrArg BoolSeq.complement hEq
      simpa [complement_rightAct] using hComp
  · intro hBase
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxBase : x.complement ∈ α.source := by
        simpa using hx
      have hxMoved : x.complement.rightAct σ ∈ α.source :=
        hBase.1 x.complement hxBase
      simpa [complement_rightAct] using hxMoved
    · intro x hx
      have hxBase : x.complement ∈ α.source := by
        simpa using hx
      have hEq :=
        hBase.2 x.complement hxBase
      have hComp := congrArg BoolSeq.complement hEq
      simpa [complement_rightAct] using hComp

@[simp] theorem preservesLabel_activeLabelComplementRelocation_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (σ : Equiv.Perm (Fin n)) :
    preservesLabel (activeLabelComplementRelocation α) σ ↔ preservesLabel α σ :=
  preservesLabel_complementRelocateActiveLabel_iff α σ

private theorem activeFPFLabel_ext_source_label
    {G : Subgroup (Equiv.Perm (Fin n))}
    {α β : ActiveFPFLabel G}
    (hSource : α.source = β.source)
    (hLabel : α.label = β.label) :
    α = β := by
  cases α
  cases β
  simp only at hSource hLabel
  cases hSource
  cases hLabel
  rfl

theorem complementRelocateActiveLabel_involutive_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    complementRelocateActiveLabel (complementRelocateActiveLabel α) = α := by
  apply activeFPFLabel_ext_source_label
  · ext x
    simp [complementRelocateActiveLabelSource]
  · funext x
    simp [complementRelocateActiveLabel]

theorem complementRelocateActiveLabel_involutive
    {G : Subgroup (Equiv.Perm (Fin n))} :
    Function.Involutive (complementRelocateActiveLabel (G := G)) := by
  intro α
  exact complementRelocateActiveLabel_involutive_eq α

@[simp] theorem activeLabelComplementRelocation_involutive_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    activeLabelComplementRelocation (activeLabelComplementRelocation α) = α :=
  complementRelocateActiveLabel_involutive_eq α

/-- Relocate every selected active label in a finite active hitting family by
source+target complement transport. -/
def activeLabelComplementRelocationFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    (family : FiniteActiveHittingFamily (G := G)) :
    FiniteActiveHittingFamily (G := G) where
  selectedLabel := fun ι => activeLabelComplementRelocation (family.selectedLabel ι)
  hits := by
    intro ι hPres
    exact family.hits ι
      ((preservesLabel_activeLabelComplementRelocation_iff
        (family.selectedLabel ι) ι.1).1 hPres)
  recovers := by
    intro σ hσU hPres
    apply family.recovers hσU
    intro ι
    exact
      (preservesLabel_activeLabelComplementRelocation_iff
        (family.selectedLabel ι) σ).1 (hPres ι)

@[simp] theorem activeLabelComplementRelocationFamily_selectedLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    (family : FiniteActiveHittingFamily (G := G))
    (ι : OutsiderIndex (G := G)) :
    (activeLabelComplementRelocationFamily family).selectedLabel ι =
      activeLabelComplementRelocation (family.selectedLabel ι) := rfl

theorem activeLabelComplementRelocationFamily_preservesLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (family : FiniteActiveHittingFamily (G := G))
    (σ : Equiv.Perm (Fin n)) :
    (∀ ι : OutsiderIndex (G := G),
      preservesLabel ((activeLabelComplementRelocationFamily family).selectedLabel ι) σ) ↔
    (∀ ι : OutsiderIndex (G := G),
      preservesLabel (family.selectedLabel ι) σ) := by
  constructor
  · intro h ι
    exact
      (preservesLabel_activeLabelComplementRelocation_iff
        (family.selectedLabel ι) σ).1 (h ι)
  · intro h ι
    exact
      (preservesLabel_activeLabelComplementRelocation_iff
        (family.selectedLabel ι) σ).2 (h ι)

end PermGroupBoolean.Q2fpf

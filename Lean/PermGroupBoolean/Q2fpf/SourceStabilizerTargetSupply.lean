import PermGroupBoolean.Q2fpf.GroundOrbitBlocks
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-! ## Source stabilizer and fixed targets -/

/-- The source stabilizer `G_x`: permutations in `G` fixing the Boolean source
`x` under the paper right action. -/
def sourceStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | σ ∈ G ∧ x.rightAct σ = x}
  one_mem' := by
    exact ⟨G.one_mem, BoolSeq.rightAct_one_perm x⟩
  mul_mem' := by
    intro σ τ hσ hτ
    exact ⟨G.mul_mem hσ.1 hτ.1, by
      rw [BoolSeq.rightAct_mul, hσ.2, hτ.2]⟩
  inv_mem' := by
    intro σ hσ
    refine ⟨G.inv_mem hσ.1, ?_⟩
    have h :=
      congrArg (fun y : BoolSeq n => y.rightAct σ⁻¹) hσ.2
    change (x.rightAct σ).rightAct σ⁻¹ = x.rightAct σ⁻¹ at h
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm] at h
    exact h.symm

@[simp] theorem mem_sourceStabilizer_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ sourceStabilizer G x ↔ σ ∈ G ∧ x.rightAct σ = x :=
  Iff.rfl

/-- `G_x`-fixed Boolean targets as a bundled finite subtype. -/
def FixedTargets
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :=
  {t : BoolSeq n // ∀ σ ∈ sourceStabilizer G x, t.rightAct σ = t}

/-- The source orbit `Gx = {x^σ | σ ∈ G}`. -/
def sourceOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Set (BoolSeq n) :=
  {y | ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n))}

@[simp] theorem mem_sourceOrbit_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n} :
    y ∈ sourceOrbit G x ↔ ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)) :=
  Iff.rfl

theorem self_mem_sourceOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    x ∈ sourceOrbit G x := by
  exact ⟨1, BoolSeq.rightAct_one_perm x ▸ rfl⟩

/-- Predicate for `G`-equivariant labels on the source orbit `Gx`. -/
def IsSourceOrbitEquivariant
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (label : BoolSeq n → BoolSeq n) : Prop :=
  ∀ σ ∈ G, ∀ y ∈ sourceOrbit G x,
    label (y.rightAct σ) = (label y).rightAct σ

/-- Bundled `G`-equivariant labels on the source orbit `Gx`. -/
structure SourceOrbitLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) where
  label : BoolSeq n → BoolSeq n
  equivariant : IsSourceOrbitEquivariant G x label

/-- Bundled source-orbit labels that are fixed-point-free on the orbit. -/
structure SourceOrbitFPFLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) where
  toSourceOrbitLabel : SourceOrbitLabel G x
  fpf : ∀ y ∈ sourceOrbit G x, toSourceOrbitLabel.label y ≠ y

@[coe] def SourceOrbitFPFLabel.toSourceOrbitLabelCoee
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (L : SourceOrbitFPFLabel G x) : SourceOrbitLabel G x :=
  L.toSourceOrbitLabel

instance
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n} :
    Coe (SourceOrbitFPFLabel G x) (SourceOrbitLabel G x) where
  coe := SourceOrbitFPFLabel.toSourceOrbitLabelCoee

/-- `fullyFixed G` is preserved by the right action of any element of `G`. -/
theorem fullyFixed_rightAct_mem_of_mem_group
    {G : Subgroup (Equiv.Perm (Fin n))}
    {y : BoolSeq n} (hy : y ∈ fullyFixed G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    y.rightAct σ ∈ fullyFixed G := by
  intro τ hτ
  have hστ : σ * τ ∈ G := G.mul_mem hσ hτ
  have hyσ : y.rightAct σ = y := hy σ hσ
  have hyστ : y.rightAct (σ * τ) = y := hy (σ * τ) hστ
  rw [← BoolSeq.rightAct_mul, hyστ, hyσ]

theorem sourceStabilizer_zero_in_fullyFixed (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.zero : BoolSeq n) ∈ fullyFixed G := by
  intro σ hσ
  funext i
  simp [BoolSeq.zero, BoolSeq.rightAct]

theorem sourceStabilizer_one_in_fullyFixed (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.one : BoolSeq n) ∈ fullyFixed G := by
  intro σ hσ
  funext i
  simp [BoolSeq.one, BoolSeq.rightAct]

theorem sourceStabilizer_complement_not_fullyFixed_of_not_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hx : x ∉ fullyFixed G) :
    x.complement ∉ fullyFixed G := by
  intro hxComp
  apply hx
  intro σ hσ
  have hcomp : x.complement.rightAct σ = x.complement := hxComp σ hσ
  have hswap : (x.rightAct σ).complement = x.complement := by
    rw [complement_rightAct, hcomp]
  have h := congrArg BoolSeq.complement hswap
  simpa using h

theorem sourceOrbit_outside
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hx : x ∉ fullyFixed G) :
    sourceOrbit G x ⊆ (fullyFixed G)ᶜ := by
  intro y hy hyFixed
  rcases hy with ⟨σ, rfl⟩
  apply hx
  have hBack :
      (x.rightAct (σ : Equiv.Perm (Fin n))).rightAct
        ((σ : Equiv.Perm (Fin n))⁻¹) ∈ fullyFixed G :=
    fullyFixed_rightAct_mem_of_mem_group (G := G)
      (y := x.rightAct (σ : Equiv.Perm (Fin n))) hyFixed
      (hσ := G.inv_mem σ.property)
  intro τ hτ
  have hfix := hBack τ hτ
  have hLeft :
      ((x.rightAct (σ : Equiv.Perm (Fin n))).rightAct
          ((σ : Equiv.Perm (Fin n))⁻¹)).rightAct τ =
        x.rightAct τ := by
    calc
      ((x.rightAct (σ : Equiv.Perm (Fin n))).rightAct
          ((σ : Equiv.Perm (Fin n))⁻¹)).rightAct τ
          = x.rightAct
              ((σ : Equiv.Perm (Fin n)) *
                (((σ : Equiv.Perm (Fin n))⁻¹) * τ)) := by
                  rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul]
      _ = x.rightAct τ := by
            simp
  have hRight :
      (x.rightAct (σ : Equiv.Perm (Fin n))).rightAct
        ((σ : Equiv.Perm (Fin n))⁻¹) = x := by
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  exact hLeft.symm.trans (hfix.trans hRight)

theorem sourceOrbit_invariant
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n} :
    ∀ y ∈ sourceOrbit G x, ∀ σ ∈ G, y.rightAct σ ∈ sourceOrbit G x := by
  intro y hy σ hσ
  rcases hy with ⟨τ, rfl⟩
  exact ⟨⟨(τ : Equiv.Perm (Fin n)) * σ, G.mul_mem τ.property hσ⟩, by
    rw [BoolSeq.rightAct_mul]⟩

theorem sourceOrbit_transitive
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n} :
    ∀ y ∈ sourceOrbit G x, ∀ z ∈ sourceOrbit G x,
      ∃ σ : G, z = y.rightAct (σ : Equiv.Perm (Fin n)) := by
  intro y hy z hz
  rcases hy with ⟨σ, rfl⟩
  rcases hz with ⟨τ, rfl⟩
  refine ⟨⟨(σ : Equiv.Perm (Fin n))⁻¹ * τ,
      G.mul_mem (G.inv_mem σ.property) τ.property⟩, ?_⟩
  rw [← BoolSeq.rightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun y : BoolSeq n => y.rightAct σ) := by
  intro y z hyz
  have h :=
    congrArg (fun w : BoolSeq n => w.rightAct σ⁻¹) hyz
  change (y.rightAct σ).rightAct σ⁻¹ = (z.rightAct σ).rightAct σ⁻¹ at h
  rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul,
    mul_inv_cancel, BoolSeq.rightAct_one_perm,
    BoolSeq.rightAct_one_perm] at h
  exact h

/-! ## Core source-stabilizer ↔ orbit-label interface -/

theorem SourceOrbitLabel.baseValue_fixedTarget
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (L : SourceOrbitLabel G x) :
    ∀ σ ∈ sourceStabilizer G x, (L.label x).rightAct σ = L.label x := by
  intro σ hσ
  have hxOrbit : x ∈ sourceOrbit G x := self_mem_sourceOrbit G x
  have hEq := L.equivariant σ hσ.1 x hxOrbit
  rw [hσ.2] at hEq
  exact hEq.symm

theorem fixedTarget_transport_eq
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (t : FixedTargets G x) {σ τ : G}
    (hστ :
      x.rightAct (σ : Equiv.Perm (Fin n)) =
        x.rightAct (τ : Equiv.Perm (Fin n))) :
    t.1.rightAct (σ : Equiv.Perm (Fin n)) =
      t.1.rightAct (τ : Equiv.Perm (Fin n)) := by
  let u : sourceStabilizer G x :=
    ⟨(σ : Equiv.Perm (Fin n)) * (τ : Equiv.Perm (Fin n))⁻¹,
      ⟨G.mul_mem σ.property (G.inv_mem τ.property), by
        have h :=
          congrArg
            (fun y : BoolSeq n =>
              y.rightAct ((τ : Equiv.Perm (Fin n))⁻¹)) hστ
        change
          (x.rightAct (σ : Equiv.Perm (Fin n))).rightAct
              ((τ : Equiv.Perm (Fin n))⁻¹) =
            (x.rightAct (τ : Equiv.Perm (Fin n))).rightAct
              ((τ : Equiv.Perm (Fin n))⁻¹) at h
        rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul,
          mul_inv_cancel, BoolSeq.rightAct_one_perm] at h
        exact h⟩⟩
  have hu : t.1.rightAct ((σ : Equiv.Perm (Fin n)) * (τ : Equiv.Perm (Fin n))⁻¹) = t.1 :=
    t.2 _ u.property
  have h :=
    congrArg
      (fun y : BoolSeq n => y.rightAct (τ : Equiv.Perm (Fin n))) hu
  change
    (t.1.rightAct
      ((σ : Equiv.Perm (Fin n)) * (τ : Equiv.Perm (Fin n))⁻¹)).rightAct
        (τ : Equiv.Perm (Fin n)) =
      t.1.rightAct (τ : Equiv.Perm (Fin n)) at h
  rw [← BoolSeq.rightAct_mul, mul_assoc, inv_mul_cancel, mul_one] at h
  exact h

noncomputable def fixedTargetOrbitLabelFn
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (t : FixedTargets G x) (y : BoolSeq n) : BoolSeq n := by
  classical
  exact
    if h : ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)) then
      t.1.rightAct ((Classical.choose h : G) : Equiv.Perm (Fin n))
    else
      BoolSeq.zero

theorem fixedTargetOrbitLabelFn_apply_of_witness
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (t : FixedTargets G x) {σ : G}
    (hy : y = x.rightAct (σ : Equiv.Perm (Fin n))) :
    fixedTargetOrbitLabelFn t y = t.1.rightAct (σ : Equiv.Perm (Fin n)) := by
  classical
  unfold fixedTargetOrbitLabelFn
  have hEx : ∃ τ : G, y = x.rightAct (τ : Equiv.Perm (Fin n)) := ⟨σ, hy⟩
  rw [dif_pos hEx]
  set τ : G := Classical.choose hEx
  have hτ : y = x.rightAct (τ : Equiv.Perm (Fin n)) := Classical.choose_spec hEx
  exact (fixedTarget_transport_eq t (hy.symm.trans hτ)).symm

@[simp] theorem fixedTargetOrbitLabelFn_apply_self
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (t : FixedTargets G x) :
    fixedTargetOrbitLabelFn t x = t.1 := by
  exact fixedTargetOrbitLabelFn_apply_of_witness (t := t)
    (σ := (1 : G)) (y := x)
    (by simp)

theorem fixedTargetOrbitLabelFn_equivariant
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (t : FixedTargets G x) :
    IsSourceOrbitEquivariant G x (fixedTargetOrbitLabelFn t) := by
  intro σ hσ y hy
  rcases hy with ⟨τ, rfl⟩
  rw [fixedTargetOrbitLabelFn_apply_of_witness (t := t)
      (σ := ⟨(τ : Equiv.Perm (Fin n)) * σ, G.mul_mem τ.property hσ⟩)]
  · rw [fixedTargetOrbitLabelFn_apply_of_witness (t := t) (σ := τ)]
    · rw [BoolSeq.rightAct_mul]
    · rfl
  · rw [BoolSeq.rightAct_mul]

/-- Construct the unique orbit label induced by a `G_x`-fixed target. -/
noncomputable def sourceOrbitLabelOfFixedTarget
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (t : FixedTargets G x) : SourceOrbitLabel G x where
  label := fixedTargetOrbitLabelFn t
  equivariant := fixedTargetOrbitLabelFn_equivariant t

@[simp] theorem sourceOrbitLabelOfFixedTarget_apply_self
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (t : FixedTargets G x) :
    (sourceOrbitLabelOfFixedTarget t).label x = t.1 :=
  fixedTargetOrbitLabelFn_apply_self t

theorem sourceOrbitLabelOfFixedTarget_apply_of_witness
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (t : FixedTargets G x) {σ : G}
    (hy : y = x.rightAct (σ : Equiv.Perm (Fin n))) :
    (sourceOrbitLabelOfFixedTarget t).label y =
      t.1.rightAct (σ : Equiv.Perm (Fin n)) :=
  fixedTargetOrbitLabelFn_apply_of_witness t hy

theorem sourceOrbitLabelOfFixedTarget_baseValue
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (t : FixedTargets G x) :
    (sourceOrbitLabelOfFixedTarget t).label x = t.1 := by
  simp

noncomputable def sourceOrbitFPFLabelOfFixedTarget
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (t : FixedTargets G x) (htx : t.1 ≠ x) :
    SourceOrbitFPFLabel G x where
  toSourceOrbitLabel := sourceOrbitLabelOfFixedTarget t
  fpf := by
    intro y hy
    rcases hy with ⟨σ, rfl⟩
    rw [sourceOrbitLabelOfFixedTarget_apply_of_witness (t := t) (σ := σ) rfl]
    intro hEq
    apply htx
    exact rightAct_injective (σ : Equiv.Perm (Fin n)) hEq

@[simp] theorem sourceOrbitFPFLabelOfFixedTarget_toSourceOrbitLabel
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (t : FixedTargets G x) (htx : t.1 ≠ x) :
    (sourceOrbitFPFLabelOfFixedTarget t htx).toSourceOrbitLabel =
      sourceOrbitLabelOfFixedTarget t :=
  rfl

/-- Lift a source-orbit FPF label to the existing `ActiveFPFLabel` interface
once the source orbit is outside `fullyFixed G` and one orbit value is outside. -/
noncomputable def SourceOrbitFPFLabel.toActiveFPFLabel
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (L : SourceOrbitFPFLabel G x)
    (hx : x ∉ fullyFixed G)
    (hActive : ∃ y ∈ sourceOrbit G x, L.toSourceOrbitLabel.label y ∉ fullyFixed G) :
    ActiveFPFLabel G where
  source := sourceOrbit G x
  label := L.toSourceOrbitLabel.label
  source_outside := sourceOrbit_outside hx
  source_invariant := sourceOrbit_invariant
  source_transitive := sourceOrbit_transitive
  equivariant := L.toSourceOrbitLabel.equivariant
  fpf := L.fpf
  active := hActive

/-! ## Canonical fixed targets and canonical orbit FPF labels -/

def zeroFixedTarget
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    FixedTargets G x :=
  ⟨BoolSeq.zero, by
    intro σ hσ
    exact zero_rightAct σ⟩

def oneFixedTarget
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    FixedTargets G x :=
  ⟨BoolSeq.one, by
    intro σ hσ
    exact one_rightAct σ⟩

def complementFixedTarget
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    FixedTargets G x :=
  ⟨x.complement, by
    intro σ hσ
    rw [← complement_rightAct, hσ.2]⟩

theorem zero_fixed_by_sourceStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    (zeroFixedTarget G x).1 = BoolSeq.zero := rfl

theorem one_fixed_by_sourceStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    (oneFixedTarget G x).1 = BoolSeq.one := rfl

theorem complement_fixed_by_sourceStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    (complementFixedTarget G x).1 = x.complement := rfl

theorem neZero_of_ne_zero_seq {x : BoolSeq n} (hx : x ≠ BoolSeq.zero) :
    NeZero n := by
  by_cases hn : n = 0
  · subst hn
    exfalso
    apply hx
    funext i
    exact Fin.elim0 i
  · exact ⟨hn⟩

theorem zero_ne_source
    {x : BoolSeq n} (hx : x ≠ BoolSeq.zero) :
    (BoolSeq.zero : BoolSeq n) ≠ x := by
  intro h
  exact hx h.symm

theorem one_ne_source
    {x : BoolSeq n} (hx : x ≠ BoolSeq.one) :
    (BoolSeq.one : BoolSeq n) ≠ x := by
  intro h
  exact hx h.symm

theorem complement_ne_source
    {x : BoolSeq n} (hx : x ≠ BoolSeq.zero) :
    x.complement ≠ x := by
  letI : NeZero n := neZero_of_ne_zero_seq hx
  exact complement_ne_self (n := n) x

theorem complement_ne_zero
    {x : BoolSeq n} (hx : x ≠ BoolSeq.one) :
    x.complement ≠ BoolSeq.zero := by
  intro h
  exact hx ((complement_eq_zero_iff x).1 h)

theorem complement_ne_one
    {x : BoolSeq n} (hx : x ≠ BoolSeq.zero) :
    x.complement ≠ BoolSeq.one := by
  intro h
  have h' : x = BoolSeq.zero := by
    simpa using congrArg BoolSeq.complement h
  exact hx h'

theorem canonicalTargets_ne_source
    {x : BoolSeq n} (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    (BoolSeq.zero : BoolSeq n) ≠ x ∧
      (BoolSeq.one : BoolSeq n) ≠ x ∧
      x.complement ≠ x := by
  exact ⟨zero_ne_source hx0, one_ne_source hx1, complement_ne_source hx0⟩

theorem canonicalTargets_pairwiseDistinct
    {x : BoolSeq n} (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    (BoolSeq.zero : BoolSeq n) ≠ BoolSeq.one ∧
      (BoolSeq.zero : BoolSeq n) ≠ x.complement ∧
      (BoolSeq.one : BoolSeq n) ≠ x.complement := by
  letI : NeZero n := neZero_of_ne_zero_seq hx0
  exact ⟨(one_ne_zero (n := n)).symm,
    fun h => complement_ne_zero hx1 h.symm,
    fun h => complement_ne_one hx0 h.symm⟩

noncomputable def canonicalZeroOrbitFPFLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hx : x ≠ BoolSeq.zero) :
    SourceOrbitFPFLabel G x :=
  sourceOrbitFPFLabelOfFixedTarget (zeroFixedTarget G x) (zero_ne_source hx)

noncomputable def canonicalOneOrbitFPFLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hx : x ≠ BoolSeq.one) :
    SourceOrbitFPFLabel G x :=
  sourceOrbitFPFLabelOfFixedTarget (oneFixedTarget G x) (one_ne_source hx)

noncomputable def canonicalComplementOrbitFPFLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hx : x ≠ BoolSeq.zero) :
    SourceOrbitFPFLabel G x := by
  exact sourceOrbitFPFLabelOfFixedTarget
    (complementFixedTarget G x) (complement_ne_source hx)

@[simp] theorem canonicalZeroOrbitFPFLabel_apply
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hx : x ≠ BoolSeq.zero) (hy : y ∈ sourceOrbit G x) :
    (canonicalZeroOrbitFPFLabel G x hx).toSourceOrbitLabel.label y = BoolSeq.zero := by
  rcases hy with ⟨σ, rfl⟩
  simpa [canonicalZeroOrbitFPFLabel, sourceOrbitFPFLabelOfFixedTarget]
    using (sourceOrbitLabelOfFixedTarget_apply_of_witness
      (t := zeroFixedTarget G x) (σ := σ) rfl)

@[simp] theorem canonicalOneOrbitFPFLabel_apply
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hx : x ≠ BoolSeq.one) (hy : y ∈ sourceOrbit G x) :
    (canonicalOneOrbitFPFLabel G x hx).toSourceOrbitLabel.label y = BoolSeq.one := by
  rcases hy with ⟨σ, rfl⟩
  simpa [canonicalOneOrbitFPFLabel, sourceOrbitFPFLabelOfFixedTarget]
    using (sourceOrbitLabelOfFixedTarget_apply_of_witness
      (t := oneFixedTarget G x) (σ := σ) rfl)

@[simp] theorem canonicalComplementOrbitFPFLabel_apply_self
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hx : x ≠ BoolSeq.zero) :
    (canonicalComplementOrbitFPFLabel G x hx).toSourceOrbitLabel.label x = x.complement := by
  simp [canonicalComplementOrbitFPFLabel, sourceOrbitFPFLabelOfFixedTarget]
  rfl

theorem canonicalZeroOrbitFPFLabel_not_active
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hx : x ≠ BoolSeq.zero) :
    ¬ ∃ y ∈ sourceOrbit G x,
      (canonicalZeroOrbitFPFLabel G x hx).toSourceOrbitLabel.label y ∉ fullyFixed G := by
  rintro ⟨y, hy, hyOut⟩
  rw [canonicalZeroOrbitFPFLabel_apply hx hy] at hyOut
  exact hyOut (sourceStabilizer_zero_in_fullyFixed G)

theorem canonicalOneOrbitFPFLabel_not_active
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hx : x ≠ BoolSeq.one) :
    ¬ ∃ y ∈ sourceOrbit G x,
      (canonicalOneOrbitFPFLabel G x hx).toSourceOrbitLabel.label y ∉ fullyFixed G := by
  rintro ⟨y, hy, hyOut⟩
  rw [canonicalOneOrbitFPFLabel_apply hx hy] at hyOut
  exact hyOut (sourceStabilizer_one_in_fullyFixed G)

noncomputable def canonicalComplementActiveFPFLabel
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hxOutside : x ∉ fullyFixed G) (hx : x ≠ BoolSeq.zero) :
    ActiveFPFLabel G :=
  (canonicalComplementOrbitFPFLabel G x hx).toActiveFPFLabel hxOutside
    ⟨x, self_mem_sourceOrbit G x, by
      rw [canonicalComplementOrbitFPFLabel_apply_self hx]
      exact sourceStabilizer_complement_not_fullyFixed_of_not_fullyFixed hxOutside⟩

/-! ## Source-stabilizer coordinate orbits and fixed-target cardinality -/

/-- The orbit relation on coordinates induced by the source stabilizer `G_x`. -/
def sourceStabilizerGroundOrbitRel
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (i j : Fin n) : Prop :=
  ∃ σ : sourceStabilizer G x, (σ : Equiv.Perm (Fin n)) i = j

theorem sourceStabilizerGroundOrbitRel_refl
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) (i : Fin n) :
    sourceStabilizerGroundOrbitRel G x i i :=
  ⟨1, by simp [sourceStabilizer]⟩

theorem sourceStabilizerGroundOrbitRel_symm
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    {i j : Fin n}
    (h : sourceStabilizerGroundOrbitRel G x i j) :
    sourceStabilizerGroundOrbitRel G x j i := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ⁻¹, ?_⟩
  rw [← hσ]
  exact Equiv.symm_apply_apply _ _

theorem sourceStabilizerGroundOrbitRel_trans
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    {i j k : Fin n}
    (hij : sourceStabilizerGroundOrbitRel G x i j)
    (hjk : sourceStabilizerGroundOrbitRel G x j k) :
    sourceStabilizerGroundOrbitRel G x i k := by
  rcases hij with ⟨σ, hσ⟩
  rcases hjk with ⟨τ, hτ⟩
  refine ⟨τ * σ, ?_⟩
  change (τ : Equiv.Perm (Fin n)) ((σ : Equiv.Perm (Fin n)) i) = k
  rw [hσ, hτ]

/-- Setoid of coordinate orbits under the source stabilizer `G_x`. -/
def sourceStabilizerGroundOrbitSetoid
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Setoid (Fin n) where
  r := sourceStabilizerGroundOrbitRel G x
  iseqv := ⟨sourceStabilizerGroundOrbitRel_refl G x,
    @sourceStabilizerGroundOrbitRel_symm _ G x,
    @sourceStabilizerGroundOrbitRel_trans _ G x⟩

/-- Quotient of coordinates by source-stabilizer orbits. -/
abbrev SourceStabilizerGroundOrbitQuotient
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :=
  Quotient (sourceStabilizerGroundOrbitSetoid G x)

theorem fixedTargets_iff_orbit_constant
    {G : Subgroup (Equiv.Perm (Fin n))} {x t : BoolSeq n} :
    (∀ σ ∈ sourceStabilizer G x, t.rightAct σ = t) ↔
      ∀ {i j : Fin n}, sourceStabilizerGroundOrbitRel G x i j → t i = t j := by
  constructor
  · intro ht i j hij
    rcases hij with ⟨σ, hσ⟩
    have hfix := congrFun (ht σ σ.property) i
    change t ((σ : Equiv.Perm (Fin n)) i) = t i at hfix
    rw [hσ] at hfix
    exact hfix.symm
  · intro hconst σ hσ
    funext i
    change t ((σ : Equiv.Perm (Fin n)) i) = t i
    exact (hconst
      (show sourceStabilizerGroundOrbitRel G x i
          ((σ : Equiv.Perm (Fin n)) i) from ⟨⟨σ, hσ⟩, rfl⟩)).symm

noncomputable def fixedTargetsToOrbitFunctions
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    FixedTargets G x → SourceStabilizerGroundOrbitQuotient G x → Bool :=
  fun t =>
    Quotient.lift
      (fun i : Fin n => t.1 i)
      (by
        intro i j hij
        exact (fixedTargets_iff_orbit_constant (G := G) (x := x) (t := t.1)).1
          t.property hij)

noncomputable def orbitFunctionsToFixedTargets
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    (SourceStabilizerGroundOrbitQuotient G x → Bool) → FixedTargets G x :=
  fun f =>
    ⟨fun i => f ⟦i⟧, by
      intro σ hσ
      funext i
      change f ⟦(σ : Equiv.Perm (Fin n)) i⟧ = f ⟦i⟧
      exact congrArg f
        (Quotient.sound
          (show sourceStabilizerGroundOrbitRel G x i
            ((σ : Equiv.Perm (Fin n)) i) from ⟨⟨σ, hσ⟩, rfl⟩)).symm⟩

noncomputable def fixedTargetsEquivOrbitFunctions
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    FixedTargets G x ≃ (SourceStabilizerGroundOrbitQuotient G x → Bool) where
  toFun := fixedTargetsToOrbitFunctions G x
  invFun := orbitFunctionsToFixedTargets G x
  left_inv := by
    intro t
    apply Subtype.ext
    funext i
    rfl
  right_inv := by
    intro f
    funext q
    refine Quotient.inductionOn q ?_
    intro i
    rfl

noncomputable instance fixedTargetsFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Fintype (FixedTargets G x) := by
  classical
  letI : Finite (FixedTargets G x) :=
    Finite.of_injective (Subtype.val : FixedTargets G x → BoolSeq n)
      Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable instance sourceStabilizerGroundOrbitQuotientFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Fintype (SourceStabilizerGroundOrbitQuotient G x) := by
  classical
  exact Fintype.ofFinite _

theorem card_fixedTargets
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Fintype.card (FixedTargets G x) =
      2 ^ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) := by
  classical
  calc
    Fintype.card (FixedTargets G x)
        = Fintype.card (SourceStabilizerGroundOrbitQuotient G x → Bool) := by
            exact Fintype.card_congr (fixedTargetsEquivOrbitFunctions G x)
    _ = Fintype.card Bool ^ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) := by
          exact Fintype.card_fun
    _ = 2 ^ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) := by
          rw [Fintype.card_bool]

end PermGroupBoolean.Q2fpf

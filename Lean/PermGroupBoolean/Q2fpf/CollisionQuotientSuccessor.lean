import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import PermGroupBoolean.Q2fpf.ComplementPairCollisionCycle

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

section FiniteCopyRotation

/-- Canonical full-cycle permutation on a finite type, obtained by transporting
`finRotate` across `Fintype.equivFin`. -/
noncomputable def finCyclePerm (α : Type*) [Fintype α] : Equiv.Perm α :=
  ((Fintype.equivFin α).trans (finRotate (Fintype.card α))).trans
    (Fintype.equivFin α).symm

theorem finCyclePerm_apply_ne
    {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (x : α) :
    finCyclePerm α x ≠ x := by
  intro hFix
  have hMoved : Fintype.equivFin α x ∈ (finRotate (Fintype.card α)).support := by
    simpa [support_finRotate_of_le hcard] using
      (Finset.mem_univ (Fintype.equivFin α x))
  have hRotNe :
      finRotate (Fintype.card α) (Fintype.equivFin α x) ≠
        Fintype.equivFin α x :=
    Equiv.Perm.mem_support.mp hMoved
  apply hRotNe
  simpa [finCyclePerm] using congrArg (Fintype.equivFin α) hFix

end FiniteCopyRotation

/-- A finite `Γ`-set written as explicit orbit-type / copy / orbit-coordinate
data.  The group acts only on the orbit-coordinate part; the orbit type and copy
index are stationary under the action.  The key quantitative hypothesis is the
explicit lower bound `copies_ge_two`, which is what powers the successor
construction.  The orbit-coordinate term `Point τ` is also required to be
explicitly transitive under `pointAct`. -/
structure OrbitCopyDecomposition (Γ : Type*) [Group Γ] where
  X : Type*
  orbitType : Type*
  Copy : orbitType → Type*
  Point : orbitType → Type*
  x_fintype : Fintype X
  x_decEq : DecidableEq X
  orbitType_fintype : Fintype orbitType
  orbitType_decEq : DecidableEq orbitType
  copy_fintype : ∀ τ, Fintype (Copy τ)
  copy_decEq : ∀ τ, DecidableEq (Copy τ)
  point_fintype : ∀ τ, Fintype (Point τ)
  point_decEq : ∀ τ, DecidableEq (Point τ)
  pointAct : ∀ τ, Point τ → Γ → Point τ
  pointAct_one : ∀ τ p, pointAct τ p 1 = p
  pointAct_mul : ∀ τ p g h, pointAct τ (pointAct τ p g) h = pointAct τ p (g * h)
  pointAct_transitive : ∀ τ p q, ∃ g : Γ, pointAct τ p g = q
  coord : X ≃ Σ τ, Copy τ × Point τ
  copies_ge_two : ∀ τ, 2 ≤ Fintype.card (Copy τ)

attribute [instance] OrbitCopyDecomposition.x_fintype
attribute [instance] OrbitCopyDecomposition.x_decEq
attribute [instance] OrbitCopyDecomposition.orbitType_fintype
attribute [instance] OrbitCopyDecomposition.orbitType_decEq
attribute [instance] OrbitCopyDecomposition.copy_fintype
attribute [instance] OrbitCopyDecomposition.copy_decEq
attribute [instance] OrbitCopyDecomposition.point_fintype
attribute [instance] OrbitCopyDecomposition.point_decEq

namespace OrbitCopyDecomposition

variable {Γ : Type*} [Group Γ]

def act (d : OrbitCopyDecomposition Γ) (x : d.X) (g : Γ) : d.X :=
  d.coord.symm <|
    match d.coord x with
    | ⟨τ, (i, p)⟩ => ⟨τ, (i, d.pointAct τ p g)⟩

def Equivariant (d : OrbitCopyDecomposition Γ) (f : d.X → d.X) : Prop :=
  ∀ x : d.X, ∀ g : Γ, f (d.act x g) = d.act (f x) g

@[simp] theorem coord_act
    (d : OrbitCopyDecomposition Γ) (x : d.X) (g : Γ) :
    d.coord (d.act x g) =
      match d.coord x with
      | ⟨τ, (i, p)⟩ => ⟨τ, (i, d.pointAct τ p g)⟩ := by
  simp [act]

theorem act_one (d : OrbitCopyDecomposition Γ) (x : d.X) :
    d.act x 1 = x := by
  apply d.coord.injective
  cases hcoord : d.coord x with
  | mk τ ip =>
      cases ip with
      | mk i p =>
          simp [act, hcoord, d.pointAct_one]

theorem act_mul (d : OrbitCopyDecomposition Γ) (x : d.X) (g h : Γ) :
    d.act (d.act x g) h = d.act x (g * h) := by
  apply d.coord.injective
  rw [d.coord_act, d.coord_act, d.coord_act]
  cases d.coord x <;> simp [d.pointAct_mul]

/-- Each orbit-coordinate fibre `Point τ` is explicitly transitive under the
declared right action.  This theorem merely exposes the structure field; the
successor construction still derives its fixed-point-free property from
`copies_ge_two`, not from transitivity. -/
theorem point_transitive
    (d : OrbitCopyDecomposition Γ) (τ : d.orbitType) (p q : d.Point τ) :
    ∃ g : Γ, d.pointAct τ p g = q :=
  d.pointAct_transitive τ p q

/-- The canonical cycle on the copy-index set of a given orbit type. -/
noncomputable def copyPerm (d : OrbitCopyDecomposition Γ) (τ : d.orbitType) :
    Equiv.Perm (d.Copy τ) :=
  finCyclePerm (d.Copy τ)

theorem copyPerm_apply_ne
    (d : OrbitCopyDecomposition Γ) (τ : d.orbitType) (i : d.Copy τ) :
    d.copyPerm τ i ≠ i :=
  finCyclePerm_apply_ne (d.copies_ge_two τ) i

/-- Move to the successor copy while preserving orbit type and orbit coordinate. -/
noncomputable def next (d : OrbitCopyDecomposition Γ) : d.X → d.X :=
  fun x =>
    d.coord.symm <|
      match d.coord x with
      | ⟨τ, (i, p)⟩ => ⟨τ, (d.copyPerm τ i, p)⟩

/-- The predecessor copy-index map coming from the inverse cycle. -/
noncomputable def prev (d : OrbitCopyDecomposition Γ) : d.X → d.X :=
  fun x =>
    d.coord.symm <|
      match d.coord x with
      | ⟨τ, (i, p)⟩ => ⟨τ, ((d.copyPerm τ).symm i, p)⟩

@[simp] theorem coord_next
    (d : OrbitCopyDecomposition Γ) (x : d.X) :
    d.coord (d.next x) =
      match d.coord x with
      | ⟨τ, (i, p)⟩ => ⟨τ, (d.copyPerm τ i, p)⟩ := by
  simp [next]

@[simp] theorem coord_prev
    (d : OrbitCopyDecomposition Γ) (x : d.X) :
    d.coord (d.prev x) =
      match d.coord x with
      | ⟨τ, (i, p)⟩ => ⟨τ, (((d.copyPerm τ).symm) i, p)⟩ := by
  simp [prev]

theorem next_equivariant (d : OrbitCopyDecomposition Γ) :
    d.Equivariant d.next := by
  intro x g
  apply d.coord.injective
  rw [d.coord_next, d.coord_act, d.coord_act, d.coord_next]

theorem prev_equivariant (d : OrbitCopyDecomposition Γ) :
    d.Equivariant d.prev := by
  intro x g
  apply d.coord.injective
  rw [d.coord_prev, d.coord_act, d.coord_act, d.coord_prev]

theorem next_ne_self (d : OrbitCopyDecomposition Γ) (x : d.X) :
    d.next x ≠ x := by
  intro hFix
  have hCoordFix := congrArg d.coord hFix
  rw [d.coord_next] at hCoordFix
  cases hcoord : d.coord x with
  | mk τ ip =>
      cases ip with
      | mk i p =>
          have hCopyEq : d.copyPerm τ i = i := by
            rw [hcoord] at hCoordFix
            simp at hCoordFix
            exact hCoordFix
          exact d.copyPerm_apply_ne τ i hCopyEq

theorem prev_next (d : OrbitCopyDecomposition Γ) (x : d.X) :
    d.prev (d.next x) = x := by
  apply d.coord.injective
  rw [d.coord_prev, d.coord_next]
  cases d.coord x <;> simp

theorem next_prev (d : OrbitCopyDecomposition Γ) (x : d.X) :
    d.next (d.prev x) = x := by
  apply d.coord.injective
  rw [d.coord_next, d.coord_prev]
  cases d.coord x <;> simp

theorem next_bijective (d : OrbitCopyDecomposition Γ) :
    Function.Bijective d.next := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have := congrArg d.prev hxy
    simpa [d.prev_next x, d.prev_next y] using this
  · intro y
    exact ⟨d.prev y, d.next_prev y⟩

/-- Honest existential form of the copy-index successor: it is equivariant and
has no fixed points because every orbit type has at least two copies. -/
theorem exists_equivariant_fixedPointFree_successor
    (d : OrbitCopyDecomposition Γ) :
    ∃ next : d.X → d.X,
      d.Equivariant next ∧ ∀ x : d.X, next x ≠ x := by
  exact ⟨d.next, d.next_equivariant, d.next_ne_self⟩

theorem exists_equivariant_bijective_fixedPointFree_successor
    (d : OrbitCopyDecomposition Γ) :
    ∃ next : d.X → d.X,
      d.Equivariant next ∧ Function.Bijective next ∧ ∀ x : d.X, next x ≠ x := by
  exact ⟨d.next, d.next_equivariant, d.next_bijective, d.next_ne_self⟩

end OrbitCopyDecomposition

section ComplementPairAdapter

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n}

private def toggleBit {α : Type*} (q : α × Bool) : α × Bool :=
  (q.1, !q.2)

/-- The cycle-supply facts that the quotient producer genuinely constructs.
It intentionally stops before the final-exactness obligations consumed by
`ComplementPairCollisionCycleData`. -/
structure ComplementPairCycleSupply
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) where
  isGMap_f : IsGMap G f
  core_complement_saturated :
    ∀ x : BoolSeq n, x ∈ collisionCore f ↔ x.complement ∈ collisionCore f
  next : BoolSeq n → BoolSeq n
  next_core_closed :
    ∀ x : BoolSeq n, x ∈ collisionCore f → next x ∈ collisionCore f
  next_complement :
    ∀ x : BoolSeq n, next x.complement = (next x).complement
  next_not_samePair :
    ∀ x : BoolSeq n, x ∈ collisionCore f → ¬ SameComplementPair x (next x)
  next_core_surjective_mod_pair :
    ∀ y : BoolSeq n, y ∈ collisionCore f →
      ∃ x : BoolSeq n, x ∈ collisionCore f ∧ SameComplementPair (next x) y
  next_isGMap : IsGMap G next

/-- Assemble the historical downstream record from honest cycle-supply data and
the remaining obligations that are not produced by the quotient successor
construction itself. -/
def assembleComplementPairCollisionCycleData
    (s : ComplementPairCycleSupply (n := n) G f)
    (core_not_self_complement :
      ∀ x : BoolSeq n, x ∈ collisionCore f → x.complement ≠ x)
    (background_incoherent :
      ∀ x : BoolSeq n, x ∉ collisionCore f →
        ¬ SameComplementPair (f x) (f x.complement))
    (recoveredNext_natural :
      ∀ σ : Equiv.Perm (Fin n), σ ∈ Sym (collisionCycleMap f s.next) →
        ∀ x : BoolSeq n, x ∈ pairCoherenceLocus (collisionCycleMap f s.next) →
          s.next (x.rightAct σ) = (s.next x).rightAct σ) :
    ComplementPairCollisionCycleData (n := n) G f where
  isGMap_f := s.isGMap_f
  core_complement_saturated := s.core_complement_saturated
  next := s.next
  next_core_closed := s.next_core_closed
  next_complement := s.next_complement
  next_not_samePair := s.next_not_samePair
  next_core_surjective_mod_pair := s.next_core_surjective_mod_pair
  next_not_self_complement := by
    intro x hx
    exact core_not_self_complement (s.next x) (s.next_core_closed x hx)
  next_isGMap := s.next_isGMap
  background_incoherent := background_incoherent
  recoveredNext_natural := recoveredNext_natural

/-- Explicit data for transporting the abstract copy-index successor on a
finite orbit-type quotient back to the collision core.  The carrier of
`quotient` is the complement-pair quotient, while `coreEquiv` adds the missing
bit recording which row in the pair is being used. -/
structure ComplementPairQuotientSuccessorData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) where
  isGMap_f : IsGMap G f
  core_complement_saturated :
    ∀ x : BoolSeq n, x ∈ collisionCore f ↔ x.complement ∈ collisionCore f
  quotient : OrbitCopyDecomposition G
  coreEquiv : {x : BoolSeq n // x ∈ collisionCore f} ≃ quotient.X × Bool
  coreEquiv_complement :
    ∀ (x : BoolSeq n) (hx : x ∈ collisionCore f),
      coreEquiv
          ⟨x.complement, (core_complement_saturated x).1 hx⟩ =
        toggleBit (coreEquiv ⟨x, hx⟩)
  coreEquiv_equivariant :
    ∀ (z : {x : BoolSeq n // x ∈ collisionCore f}) (g : G),
      coreEquiv
          ⟨z.1.rightAct (g : Equiv.Perm (Fin n)),
            collisionCore_rightAct_mem_of_isGMap isGMap_f g.2 z.2⟩ =
        (quotient.act (coreEquiv z).1 g, (coreEquiv z).2)
  sameComplementPair_iff :
    ∀ {x y : BoolSeq n} (hx : x ∈ collisionCore f) (hy : y ∈ collisionCore f),
      SameComplementPair x y ↔
        (coreEquiv ⟨x, hx⟩).1 = (coreEquiv ⟨y, hy⟩).1

namespace ComplementPairQuotientSuccessorData

variable (d : ComplementPairQuotientSuccessorData (n := n) G f)

def coreAct (z : {x : BoolSeq n // x ∈ collisionCore f}) (g : G) :
    {x : BoolSeq n // x ∈ collisionCore f} :=
  ⟨z.1.rightAct (g : Equiv.Perm (Fin n)),
    collisionCore_rightAct_mem_of_isGMap d.isGMap_f g.2 z.2⟩

noncomputable def coreNext :
    {x : BoolSeq n // x ∈ collisionCore f} →
      {x : BoolSeq n // x ∈ collisionCore f} :=
  fun z =>
    d.coreEquiv.symm (d.quotient.next (d.coreEquiv z).1, (d.coreEquiv z).2)

@[simp] theorem coreEquiv_coreNext
    (z : {x : BoolSeq n // x ∈ collisionCore f}) :
    d.coreEquiv (d.coreNext z) =
      (d.quotient.next (d.coreEquiv z).1, (d.coreEquiv z).2) := by
  simp [coreNext]

theorem coreNext_equivariant
    (z : {x : BoolSeq n // x ∈ collisionCore f}) (g : G) :
    d.coreNext (d.coreAct z g) = d.coreAct (d.coreNext z) g := by
  have hLeft := d.coreEquiv_equivariant z g
  have hRight := d.coreEquiv_equivariant (d.coreNext z) g
  apply d.coreEquiv.injective
  unfold coreAct
  rw [d.coreEquiv_coreNext]
  rw [hRight, d.coreEquiv_coreNext]
  simpa [hLeft] using
    (Prod.ext (d.quotient.next_equivariant (d.coreEquiv z).1 g) rfl :
      (d.quotient.next (d.quotient.act (d.coreEquiv z).1 g), (d.coreEquiv z).2) =
        (d.quotient.act (d.quotient.next (d.coreEquiv z).1) g, (d.coreEquiv z).2))

noncomputable def next : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact if hx : x ∈ collisionCore f then (d.coreNext ⟨x, hx⟩).1 else x

@[simp] theorem next_of_mem_collisionCore
    {x : BoolSeq n} (hx : x ∈ collisionCore f) :
    d.next x = (d.coreNext ⟨x, hx⟩).1 := by
  simp [next, hx]

@[simp] theorem next_of_not_mem_collisionCore
    {x : BoolSeq n} (hx : x ∉ collisionCore f) :
    d.next x = x := by
  simp [next, hx]

theorem next_core_closed
    (x : BoolSeq n) (hx : x ∈ collisionCore f) :
    d.next x ∈ collisionCore f := by
  simpa [d.next_of_mem_collisionCore hx] using (d.coreNext ⟨x, hx⟩).2

theorem next_complement (x : BoolSeq n) :
    d.next x.complement = (d.next x).complement := by
  by_cases hx : x ∈ collisionCore f
  · have hxComp : x.complement ∈ collisionCore f :=
      (d.core_complement_saturated x).1 hx
    have hNextCore : d.next x ∈ collisionCore f := d.next_core_closed x hx
    have hNextCompCore : (d.next x).complement ∈ collisionCore f :=
      (d.core_complement_saturated (d.next x)).1 hNextCore
    have hNextCompSub :
        (⟨d.next x.complement, d.next_core_closed _ hxComp⟩ :
          {x : BoolSeq n // x ∈ collisionCore f}) =
        d.coreNext (⟨x.complement, hxComp⟩ :
          {x : BoolSeq n // x ∈ collisionCore f}) := by
      apply Subtype.ext
      simp [d.next_of_mem_collisionCore hxComp]
    have hNextSub :
        (⟨d.next x, hNextCore⟩ :
          {x : BoolSeq n // x ∈ collisionCore f}) =
        d.coreNext (⟨x, hx⟩ : {x : BoolSeq n // x ∈ collisionCore f}) := by
      apply Subtype.ext
      simp [d.next_of_mem_collisionCore hx]
    have hSub :
        (⟨d.next x.complement, d.next_core_closed _ hxComp⟩ :
          {x : BoolSeq n // x ∈ collisionCore f}) =
          ⟨(d.next x).complement, hNextCompCore⟩ := by
      apply d.coreEquiv.injective
      rw [hNextCompSub, d.coreEquiv_coreNext,
        d.coreEquiv_complement (x := x) (hx := hx),
        d.coreEquiv_complement (x := d.next x) (hx := hNextCore),
        hNextSub, d.coreEquiv_coreNext]
      simp [hx, hxComp, hNextCore, toggleBit]
    exact congrArg Subtype.val hSub
  · have hxComp : x.complement ∉ collisionCore f := by
      intro hxComp
      exact hx ((d.core_complement_saturated x).2 hxComp)
    simp [d.next_of_not_mem_collisionCore hx, d.next_of_not_mem_collisionCore hxComp]

theorem next_not_samePair
    (x : BoolSeq n) (hx : x ∈ collisionCore f) :
    ¬ SameComplementPair x (d.next x) := by
  intro hSame
  have hNextCore : d.next x ∈ collisionCore f := d.next_core_closed x hx
  have hQuot :
      (d.coreEquiv ⟨x, hx⟩).1 =
        (d.coreEquiv ⟨d.next x, hNextCore⟩).1 :=
    (d.sameComplementPair_iff hx hNextCore).1 hSame
  have hMoved :
      d.quotient.next (d.coreEquiv ⟨x, hx⟩).1 =
        (d.coreEquiv ⟨x, hx⟩).1 := by
    simpa [d.next_of_mem_collisionCore hx, d.coreEquiv_coreNext] using hQuot.symm
  exact d.quotient.next_ne_self (d.coreEquiv ⟨x, hx⟩).1 hMoved

theorem next_core_surjective_mod_pair
    (y : BoolSeq n) (hy : y ∈ collisionCore f) :
    ∃ x : BoolSeq n, x ∈ collisionCore f ∧ SameComplementPair (d.next x) y := by
  let qy := d.coreEquiv ⟨y, hy⟩
  let z : {x : BoolSeq n // x ∈ collisionCore f} :=
    d.coreEquiv.symm (d.quotient.prev qy.1, qy.2)
  refine ⟨z.1, z.2, Or.inl ?_⟩
  have hPrev : d.quotient.next (d.quotient.prev qy.1) = qy.1 :=
    d.quotient.next_prev qy.1
  have hEqCore :
      d.coreEquiv
          (⟨d.next z.1, d.next_core_closed z.1 z.2⟩ :
            {x : BoolSeq n // x ∈ collisionCore f}) =
        d.coreEquiv (⟨y, hy⟩ : {x : BoolSeq n // x ∈ collisionCore f}) := by
    simp [z, qy, d.coreEquiv_coreNext, hPrev]
  have hSub :
      (⟨d.next z.1, d.next_core_closed z.1 z.2⟩ :
        {x : BoolSeq n // x ∈ collisionCore f}) =
        (⟨y, hy⟩ : {x : BoolSeq n // x ∈ collisionCore f}) :=
    d.coreEquiv.injective hEqCore
  exact (congrArg Subtype.val hSub).symm

theorem next_isGMap :
    IsGMap G d.next := by
  intro σ hσ x
  let g : G := ⟨σ, hσ⟩
  have hCoreIff :
      x ∈ collisionCore f ↔ x.rightAct σ ∈ collisionCore f :=
    collisionCore_rightAct_iff_of_isGMap d.isGMap_f hσ x
  by_cases hx : x ∈ collisionCore f
  · have hxσ : x.rightAct σ ∈ collisionCore f := hCoreIff.1 hx
    have hCoreEq :=
      congrArg Subtype.val
        (d.coreNext_equivariant
          (⟨x, hx⟩ : {x : BoolSeq n // x ∈ collisionCore f}) g)
    simpa [coreAct, d.next_of_mem_collisionCore hx,
      d.next_of_mem_collisionCore hxσ] using hCoreEq
  · have hxσ : x.rightAct σ ∉ collisionCore f := by
      intro hxσ
      exact hx (hCoreIff.2 hxσ)
    simp [d.next_of_not_mem_collisionCore hx, d.next_of_not_mem_collisionCore hxσ]

/-- The cycle-supply portion honestly produced from quotient multiplicities.
It does not claim the downstream final-exactness fields. -/
noncomputable def producedCycleSupply :
    ComplementPairCycleSupply (n := n) G f where
  isGMap_f := d.isGMap_f
  core_complement_saturated := d.core_complement_saturated
  next := d.next
  next_core_closed := d.next_core_closed
  next_complement := d.next_complement
  next_not_samePair := d.next_not_samePair
  next_core_surjective_mod_pair := d.next_core_surjective_mod_pair
  next_isGMap := d.next_isGMap

end ComplementPairQuotientSuccessorData

end ComplementPairAdapter

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Fin

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]
variable {n : ℕ}

/-- The actual left regular permutation on `Fin n` induced by the coordinate
equivalence `coord : H ≃ Fin n`. -/
def leftRegularPerm (coord : H ≃ Fin n) (g : H) : Equiv.Perm (Fin n) where
  toFun i := coord (g * coord.symm i)
  invFun i := coord (g⁻¹ * coord.symm i)
  left_inv i := by
    simp [mul_assoc]
  right_inv i := by
    simp [mul_assoc]

/-- The actual right regular permutation on `Fin n` induced by the coordinate
equivalence `coord : H ≃ Fin n`. -/
def rightRegularPerm (coord : H ≃ Fin n) (g : H) : Equiv.Perm (Fin n) where
  toFun i := coord (coord.symm i * g)
  invFun i := coord (coord.symm i * g⁻¹)
  left_inv i := by
    simp [mul_assoc]
  right_inv i := by
    simp [mul_assoc]

@[simp] theorem leftRegularPerm_apply
    (coord : H ≃ Fin n) (g h : H) :
    leftRegularPerm coord g (coord h) = coord (g * h) := by
  simp [leftRegularPerm]

@[simp] theorem rightRegularPerm_apply
    (coord : H ≃ Fin n) (g h : H) :
    rightRegularPerm coord g (coord h) = coord (h * g) := by
  simp [rightRegularPerm]

@[simp] theorem leftRegularPerm_one
    (coord : H ≃ Fin n) :
    leftRegularPerm coord (1 : H) = 1 := by
  ext i
  simp [leftRegularPerm]

@[simp] theorem rightRegularPerm_one
    (coord : H ≃ Fin n) :
    rightRegularPerm coord (1 : H) = 1 := by
  ext i
  simp [rightRegularPerm]

@[simp] theorem leftRegularPerm_mul
    (coord : H ≃ Fin n) (g h : H) :
    leftRegularPerm coord (g * h) =
      leftRegularPerm coord g * leftRegularPerm coord h := by
  ext i
  simp [leftRegularPerm, mul_assoc]

@[simp] theorem rightRegularPerm_mul
    (coord : H ≃ Fin n) (g h : H) :
    rightRegularPerm coord (g * h) =
      rightRegularPerm coord h * rightRegularPerm coord g := by
  ext i
  simp [rightRegularPerm, mul_assoc]

@[simp] theorem leftRegularPerm_inv
    (coord : H ≃ Fin n) (g : H) :
    leftRegularPerm coord g⁻¹ = (leftRegularPerm coord g)⁻¹ := by
  ext i
  simp [leftRegularPerm, mul_assoc]

@[simp] theorem rightRegularPerm_inv
    (coord : H ≃ Fin n) (g : H) :
    rightRegularPerm coord g⁻¹ = (rightRegularPerm coord g)⁻¹ := by
  ext i
  simp [rightRegularPerm, mul_assoc]

/-- The actual regular subgroup coming from the left regular action of `H`
through `coord`. -/
def actualRegularSubgroup (coord : H ≃ Fin n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  MonoidHom.range
    { toFun := leftRegularPerm coord
      map_one' := leftRegularPerm_one coord
      map_mul' := leftRegularPerm_mul coord }

@[simp] theorem mem_actualRegularSubgroup_iff
    (coord : H ≃ Fin n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ actualRegularSubgroup coord ↔ ∃ g : H, leftRegularPerm coord g = σ :=
  Iff.rfl

theorem leftRegular_rightRegular_commute
    (coord : H ≃ Fin n) (g h : H) :
    Commute (leftRegularPerm coord g) (rightRegularPerm coord h) := by
  rw [commute_iff_eq]
  ext i
  simp [leftRegularPerm, rightRegularPerm, mul_assoc]

theorem mem_actualRegularSubgroup_commute_right
    (coord : H ≃ Fin n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ actualRegularSubgroup coord) :
    ∀ h : H, Commute σ (rightRegularPerm coord h) := by
  rcases hσ with ⟨g, rfl⟩
  intro h
  exact leftRegular_rightRegular_commute coord g h

theorem mem_actualRegularSubgroup_of_commutes_all_right
    (coord : H ≃ Fin n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ h : H, Commute σ (rightRegularPerm coord h)) :
    σ ∈ actualRegularSubgroup coord := by
  let g : H := coord.symm (σ (coord 1))
  refine ⟨g, ?_⟩
  apply Equiv.Perm.ext
  intro i
  let a : H := coord.symm i
  have hcomm := (commute_iff_eq σ (rightRegularPerm coord a)).1 (hσ a)
  have happly := congrArg (fun p : Equiv.Perm (Fin n) => p (coord 1)) hcomm
  calc
    leftRegularPerm coord g i = coord (g * a) := by
          simp [leftRegularPerm, a]
    _ = σ (coord a) := by
          simpa [a, g, rightRegularPerm] using happly.symm
    _ = σ i := by simp [a]

theorem commute_right_of_generators_generate
    (coord : H ≃ Fin n)
    {d : ℕ} (gen : Fin d → H)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, Commute σ (rightRegularPerm coord (gen i))) :
    ∀ h : H, Commute σ (rightRegularPerm coord h) := by
  let K : Subgroup H := {
    carrier := { g | Commute σ (rightRegularPerm coord g) }
    one_mem' := by
      change Commute σ (rightRegularPerm coord (1 : H))
      rw [rightRegularPerm_one, commute_iff_eq]
      simp
    mul_mem' := by
      intro a b ha hb
      change Commute σ (rightRegularPerm coord a) at ha
      change Commute σ (rightRegularPerm coord b) at hb
      change Commute σ (rightRegularPerm coord (a * b))
      rw [commute_iff_eq] at ha hb ⊢
      calc
        σ * rightRegularPerm coord (a * b)
            = σ * (rightRegularPerm coord b * rightRegularPerm coord a) := by
                rw [rightRegularPerm_mul]
        _ = (σ * rightRegularPerm coord b) * rightRegularPerm coord a := by
              simp [mul_assoc]
        _ = (rightRegularPerm coord b * σ) * rightRegularPerm coord a := by
              rw [hb]
        _ = rightRegularPerm coord b * (σ * rightRegularPerm coord a) := by
              simp [mul_assoc]
        _ = rightRegularPerm coord b * (rightRegularPerm coord a * σ) := by
              rw [ha]
        _ = rightRegularPerm coord b * rightRegularPerm coord a * σ := by
              simp [mul_assoc]
        _ = rightRegularPerm coord (a * b) * σ := by
              rw [rightRegularPerm_mul]
    inv_mem' := by
      intro a ha
      change Commute σ (rightRegularPerm coord a) at ha
      change Commute σ (rightRegularPerm coord a⁻¹)
      simpa [rightRegularPerm_inv] using ha.inv_right }
  have hclosure_le : Subgroup.closure (Set.range gen) ≤ K := by
    exact (Subgroup.closure_le (K := K)).2 (by
      intro g hg
      rcases hg with ⟨i, rfl⟩
      exact hσ i)
  have htop_le : (⊤ : Subgroup H) ≤ K := by
    rw [← hgen]
    exact hclosure_le
  intro h
  exact htop_le (by simp)

private theorem lambda_card_rightAct
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).lambda.card = x.lambda.card := by
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

/-- Honest conditional caller data for compiling a finite regular action into
an FPF total map. Source lanes may have multiple owners, as happens for the two
owners of an involution edge. The required coherence says only that colliding
source owners also have colliding targets, which is exactly what makes the
choice in `totalMap` well-defined. The endpoint theorems are derived from this
data; they are not caller hypotheses. -/
structure RegularGeneratorLaneData where
  H : Type
  [instGroup : Group H]
  [instFintype : Fintype H]
  [instDecidableEq : DecidableEq H]
  n : ℕ
  coord : H ≃ Fin n
  d : ℕ
  gen : Fin d → H
  gens_generate : Subgroup.closure (Set.range gen) = ⊤
  inversionSeparated : ∀ i j, gen i = (gen j)⁻¹ → i = j
  sourceTemplate : Fin d → BoolSeq n
  targetTemplate : Fin d → BoolSeq n
  sourceWeight : Fin d → ℕ
  targetWeight : Fin d → ℕ
  source_card : ∀ i, (sourceTemplate i).lambda.card = sourceWeight i
  target_card : ∀ i, (targetTemplate i).lambda.card = targetWeight i
  target_weight_injective : Function.Injective targetWeight
  target_ne_complement_source : ∀ i, targetWeight i ≠ n - sourceWeight i
  target_ne_source : ∀ i, targetWeight i ≠ sourceWeight i
  generator_commute_of_lane_preservation :
    ∀ (σ : Equiv.Perm (Fin n)) (i : Fin d),
      (∀ h : H, ∃ k : H,
        (sourceTemplate i).rightAct ((leftRegularPerm coord h)⁻¹ * σ) =
          (sourceTemplate i).rightAct (leftRegularPerm coord k)⁻¹ ∧
        (targetTemplate i).rightAct ((leftRegularPerm coord h)⁻¹ * σ) =
          (targetTemplate i).rightAct (leftRegularPerm coord k)⁻¹) →
      Commute σ (rightRegularPerm coord (gen i))
  source_collision_target_collision :
    ∀ p q : Fin d × H,
      (sourceTemplate p.1).rightAct (leftRegularPerm coord p.2)⁻¹ =
          (sourceTemplate q.1).rightAct (leftRegularPerm coord q.2)⁻¹ →
        (targetTemplate p.1).rightAct (leftRegularPerm coord p.2)⁻¹ =
          (targetTemplate q.1).rightAct (leftRegularPerm coord q.2)⁻¹

/-- Backwards-compatible caller data with the former, stronger source-lane
injectivity requirement. Use `toRegularGeneratorLaneData` to migrate it to the
canonical collision-coherent interface. Source injectivity is often convenient
for non-involution lanes, but it incorrectly excludes the two-owner collision
of an involution edge. -/
structure LegacyRegularGeneratorLaneData where
  H : Type
  [instGroup : Group H]
  [instFintype : Fintype H]
  [instDecidableEq : DecidableEq H]
  n : ℕ
  coord : H ≃ Fin n
  d : ℕ
  gen : Fin d → H
  gens_generate : Subgroup.closure (Set.range gen) = ⊤
  inversionSeparated : ∀ i j, gen i = (gen j)⁻¹ → i = j
  sourceTemplate : Fin d → BoolSeq n
  targetTemplate : Fin d → BoolSeq n
  sourceWeight : Fin d → ℕ
  targetWeight : Fin d → ℕ
  source_card : ∀ i, (sourceTemplate i).lambda.card = sourceWeight i
  target_card : ∀ i, (targetTemplate i).lambda.card = targetWeight i
  target_weight_injective : Function.Injective targetWeight
  target_ne_complement_source : ∀ i, targetWeight i ≠ n - sourceWeight i
  target_ne_source : ∀ i, targetWeight i ≠ sourceWeight i
  generator_commute_of_lane_preservation :
    ∀ (σ : Equiv.Perm (Fin n)) (i : Fin d),
      (∀ h : H, ∃ k : H,
        (sourceTemplate i).rightAct ((leftRegularPerm coord h)⁻¹ * σ) =
          (sourceTemplate i).rightAct (leftRegularPerm coord k)⁻¹ ∧
        (targetTemplate i).rightAct ((leftRegularPerm coord h)⁻¹ * σ) =
          (targetTemplate i).rightAct (leftRegularPerm coord k)⁻¹) →
      Commute σ (rightRegularPerm coord (gen i))
  sourceLane_injective :
    Function.Injective fun p : Fin d × H =>
      (sourceTemplate p.1).rightAct (leftRegularPerm coord p.2)⁻¹

attribute [instance] RegularGeneratorLaneData.instGroup
attribute [instance] RegularGeneratorLaneData.instFintype
attribute [instance] RegularGeneratorLaneData.instDecidableEq
attribute [instance] LegacyRegularGeneratorLaneData.instGroup
attribute [instance] LegacyRegularGeneratorLaneData.instFintype
attribute [instance] LegacyRegularGeneratorLaneData.instDecidableEq

namespace LegacyRegularGeneratorLaneData

variable (D : LegacyRegularGeneratorLaneData)

/-- Adapt legacy injective source lanes to the canonical collision-coherent
interface. Equal source lanes have equal owners by injectivity, so their target
lanes are equal without assuming any endpoint theorem. -/
def toRegularGeneratorLaneData : RegularGeneratorLaneData where
  H := D.H
  instGroup := D.instGroup
  instFintype := D.instFintype
  instDecidableEq := D.instDecidableEq
  n := D.n
  coord := D.coord
  d := D.d
  gen := D.gen
  gens_generate := D.gens_generate
  inversionSeparated := D.inversionSeparated
  sourceTemplate := D.sourceTemplate
  targetTemplate := D.targetTemplate
  sourceWeight := D.sourceWeight
  targetWeight := D.targetWeight
  source_card := D.source_card
  target_card := D.target_card
  target_weight_injective := D.target_weight_injective
  target_ne_complement_source := D.target_ne_complement_source
  target_ne_source := D.target_ne_source
  generator_commute_of_lane_preservation :=
    D.generator_commute_of_lane_preservation
  source_collision_target_collision := by
    intro p q hpq
    have hpq' : p = q := D.sourceLane_injective hpq
    subst q
    rfl

end LegacyRegularGeneratorLaneData

namespace RegularGeneratorLaneData

variable (D : RegularGeneratorLaneData)

/-- The actual regular subgroup attached to `D`. -/
def actualRegularSubgroup :
    Subgroup (Equiv.Perm (Fin D.n)) :=
  PermGroupBoolean.Q2fpf.actualRegularSubgroup D.coord

/-- The `i`-th translated source lane rooted at `h`. -/
def sourceLane (i : Fin D.d) (h : D.H) : BoolSeq D.n :=
  (D.sourceTemplate i).rightAct (leftRegularPerm D.coord h)⁻¹

/-- The `i`-th translated target lane rooted at `h`. -/
def targetLane (i : Fin D.d) (h : D.H) : BoolSeq D.n :=
  (D.targetTemplate i).rightAct (leftRegularPerm D.coord h)⁻¹

/-- Special inputs are exactly the translated generator lanes. -/
def IsSpecial (x : BoolSeq D.n) : Prop :=
  ∃ p : Fin D.d × D.H, x = D.sourceLane p.1 p.2

theorem n_pos : 0 < D.n := by
  have hcard : 0 < Fintype.card D.H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcoord := Fintype.card_congr D.coord
  rw [hcoord] at hcard
  simpa using hcard

instance instNeZeroN : NeZero D.n :=
  ⟨Nat.ne_of_gt D.n_pos⟩

@[simp] theorem sourceLane_card
    (i : Fin D.d) (h : D.H) :
    (D.sourceLane i h).lambda.card = D.sourceWeight i := by
  unfold sourceLane
  rw [lambda_card_rightAct]
  simpa using D.source_card i

@[simp] theorem targetLane_card
    (i : Fin D.d) (h : D.H) :
    (D.targetLane i h).lambda.card = D.targetWeight i := by
  unfold targetLane
  rw [lambda_card_rightAct]
  simpa using D.target_card i

@[simp] theorem sourceLane_rightAct_leftRegular
    (i : Fin D.d) (h g : D.H) :
    (D.sourceLane i h).rightAct (leftRegularPerm D.coord g) =
      D.sourceLane i (g⁻¹ * h) := by
  unfold sourceLane
  rw [← BoolSeq.rightAct_mul]
  congr 1
  ext a
  simp [leftRegularPerm, mul_assoc]

@[simp] theorem targetLane_rightAct_leftRegular
    (i : Fin D.d) (h g : D.H) :
    (D.targetLane i h).rightAct (leftRegularPerm D.coord g) =
      D.targetLane i (g⁻¹ * h) := by
  unfold targetLane
  rw [← BoolSeq.rightAct_mul]
  congr 1
  ext a
  simp [leftRegularPerm, mul_assoc]

theorem isSpecial_rightAct_leftRegular_iff
    (x : BoolSeq D.n) (g : D.H) :
    D.IsSpecial (x.rightAct (leftRegularPerm D.coord g)) ↔ D.IsSpecial x := by
  constructor
  · rintro ⟨⟨i, h⟩, hx⟩
    refine ⟨⟨i, g * h⟩, ?_⟩
    have hEq : x = (D.sourceLane i h).rightAct (leftRegularPerm D.coord g)⁻¹ := by
      have hEq' := congrArg (fun y : BoolSeq D.n =>
        y.rightAct (leftRegularPerm D.coord g)⁻¹) hx
      simpa [← BoolSeq.rightAct_mul] using hEq'
    have hLane :
        (D.sourceLane i h).rightAct (leftRegularPerm D.coord g)⁻¹ =
          D.sourceLane i (g * h) := by
      simpa using D.sourceLane_rightAct_leftRegular i h g⁻¹
    exact hEq.trans hLane
  · rintro ⟨⟨i, h⟩, rfl⟩
    exact ⟨⟨i, g⁻¹ * h⟩, D.sourceLane_rightAct_leftRegular i h g⟩

/-- The compiled total map: translated generator lanes use translated targets;
all other inputs use Boolean complement. -/
noncomputable def totalMap : BoolSeq D.n → BoolSeq D.n := fun x =>
  by
    classical
    exact
      if hs : D.IsSpecial x then
        let p : Fin D.d × D.H := Classical.choose hs
        D.targetLane p.1 p.2
      else
        x.complement

@[simp] theorem totalMap_of_not_special
    {x : BoolSeq D.n} (hx : ¬ D.IsSpecial x) :
    D.totalMap x = x.complement := by
  classical
  unfold totalMap
  simp [hx]

@[simp] theorem totalMap_apply_sourceLane
    (i : Fin D.d) (h : D.H) :
    D.totalMap (D.sourceLane i h) = D.targetLane i h := by
  classical
  have hs : D.IsSpecial (D.sourceLane i h) := ⟨⟨i, h⟩, rfl⟩
  let p : Fin D.d × D.H := Classical.choose hs
  have hp :
      D.sourceLane p.1 p.2 = D.sourceLane i h :=
    (Classical.choose_spec hs).symm
  have hpTarget :
      D.targetLane p.1 p.2 = D.targetLane i h :=
    D.source_collision_target_collision p (i, h) hp
  unfold totalMap
  simp [hs, p, hpTarget]

theorem totalMap_isGMap :
    IsGMap D.actualRegularSubgroup D.totalMap := by
  intro σ hσ x
  rcases (mem_actualRegularSubgroup_iff D.coord σ).1 hσ with ⟨g, rfl⟩
  classical
  by_cases hs : D.IsSpecial x
  · rcases hs with ⟨⟨i, h⟩, rfl⟩
    rw [sourceLane_rightAct_leftRegular,
      totalMap_apply_sourceLane, totalMap_apply_sourceLane,
      targetLane_rightAct_leftRegular]
  · have hs' : ¬ D.IsSpecial (x.rightAct (leftRegularPerm D.coord g)) := by
      simpa [D.isSpecial_rightAct_leftRegular_iff x g] using hs
    rw [D.totalMap_of_not_special hs', D.totalMap_of_not_special hs,
      complement_rightAct]

theorem actualRegularSubgroup_le_Sym_totalMap :
    D.actualRegularSubgroup ≤ Sym D.totalMap :=
  D.totalMap_isGMap.le_Sym

theorem image_sourceLane_same_index
    {σ : Equiv.Perm (Fin D.n)}
    (hσ : σ ∈ Sym D.totalMap)
    (i : Fin D.d) (h : D.H) :
    ∃ k : D.H,
      (D.sourceLane i h).rightAct σ = D.sourceLane i k ∧
      (D.targetLane i h).rightAct σ = D.targetLane i k := by
  let x := D.sourceLane i h
  have hmap :
      D.totalMap (x.rightAct σ) = (D.targetLane i h).rightAct σ := by
    simpa [x, D.totalMap_apply_sourceLane] using hσ x
  have htargetCard :
      (D.totalMap (x.rightAct σ)).lambda.card = D.targetWeight i := by
    rw [hmap, lambda_card_rightAct, D.targetLane_card]
  by_cases hs : D.IsSpecial (x.rightAct σ)
  · rcases hs with ⟨⟨j, k⟩, hjk⟩
    have hjCard :
        (D.totalMap (x.rightAct σ)).lambda.card = D.targetWeight j := by
      rw [hjk, D.totalMap_apply_sourceLane, D.targetLane_card]
    have hij : j = i :=
      D.target_weight_injective (hjCard.symm.trans htargetCard)
    subst j
    refine ⟨k, hjk, ?_⟩
    rw [← hmap]
    simpa [hjk, D.totalMap_apply_sourceLane]
  · have hsourceCard : (x.lambda.card) = D.sourceWeight i := by
      simpa [x] using D.sourceLane_card i h
    have hspecialCard :
        (D.totalMap (x.rightAct σ)).lambda.card = D.n - D.sourceWeight i := by
      calc
        (D.totalMap (x.rightAct σ)).lambda.card
            = ((x.rightAct σ).complement).lambda.card := by
                rw [D.totalMap_of_not_special hs]
        _ = D.n - (x.rightAct σ).lambda.card := by
              rw [BoolSeq.lambda_complement, Finset.card_compl, Fintype.card_fin]
        _ = D.n - x.lambda.card := by
              rw [lambda_card_rightAct]
        _ = D.n - D.sourceWeight i := by
              simp [hsourceCard]
    exact False.elim (D.target_ne_complement_source i (htargetCard.symm.trans hspecialCard))

theorem commute_generator_of_mem_Sym
    {σ : Equiv.Perm (Fin D.n)}
    (hσ : σ ∈ Sym D.totalMap)
    (i : Fin D.d) :
    Commute σ (rightRegularPerm D.coord (D.gen i)) := by
  apply D.generator_commute_of_lane_preservation σ i
  intro h
  simpa [sourceLane, targetLane] using D.image_sourceLane_same_index hσ i h

theorem commute_all_right_of_mem_Sym
    {σ : Equiv.Perm (Fin D.n)}
    (hσ : σ ∈ Sym D.totalMap) :
    ∀ h : D.H, Commute σ (rightRegularPerm D.coord h) := by
  exact commute_right_of_generators_generate D.coord D.gen D.gens_generate
    (fun i => D.commute_generator_of_mem_Sym hσ i)

theorem Sym_totalMap_le_actualRegularSubgroup :
    Sym D.totalMap ≤ D.actualRegularSubgroup := by
  intro σ hσ
  simpa [RegularGeneratorLaneData.actualRegularSubgroup] using
    (mem_actualRegularSubgroup_of_commutes_all_right D.coord σ
      (D.commute_all_right_of_mem_Sym hσ))

theorem totalMap_symmetry_exact :
    Sym D.totalMap = D.actualRegularSubgroup := by
  apply le_antisymm
  · exact D.Sym_totalMap_le_actualRegularSubgroup
  · exact D.actualRegularSubgroup_le_Sym_totalMap

theorem totalMap_fixedPointFree :
    FixedPointFree D.totalMap := by
  intro x
  by_cases hs : D.IsSpecial x
  · rcases hs with ⟨⟨i, h⟩, hx⟩
    intro hfix
    have hfix' : D.totalMap (D.sourceLane i h) = D.sourceLane i h := by
      simpa [hx] using hfix
    have hcard : D.targetWeight i = D.sourceWeight i := by
      simpa [D.totalMap_apply_sourceLane] using
        congrArg (fun z : BoolSeq D.n => z.lambda.card) hfix'
    exact D.target_ne_source i hcard
  · rw [D.totalMap_of_not_special hs]
    exact complement_ne_self x

theorem toFPFRepresentable :
    FPFRepresentable D.actualRegularSubgroup := by
  exact ⟨D.totalMap, D.totalMap_symmetry_exact, D.totalMap_fixedPointFree⟩

theorem q2fpf_actualRegular :
    D.actualRegularSubgroup ≠ ⊥ ∧ Representable D.actualRegularSubgroup →
      FPFRepresentable D.actualRegularSubgroup := by
  intro _
  exact D.toFPFRepresentable

end RegularGeneratorLaneData

end

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.UniversalRegularGeneratorLaneFPF
import Mathlib.Data.Finset.Card

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

variable {n : ℕ}

/-- Boolean indicator of a finite support set. -/
def finsetSeq (s : Finset (Fin n)) : BoolSeq n := fun i => decide (i ∈ s)

@[simp] theorem finsetSeq_lambda (s : Finset (Fin n)) :
    (finsetSeq s).lambda = s := by
  ext i
  simp [finsetSeq, BoolSeq.lambda]

structure RegularGeneratorEdgeLaneTemplateData where
  H : Type
  [instGroup : Group H]
  [instFintype : Fintype H]
  [instDecidableEq : DecidableEq H]
  n : ℕ
  coord : H ≃ Fin n
  d : ℕ
  gen : Fin d → H
  gens_generate : Subgroup.closure (Set.range gen) = ⊤
  generator_ne_one : ∀ i, gen i ≠ 1
  generator_eq_or_inv_imp_same_lane :
    ∀ i j, gen i = gen j ∨ gen i = (gen j)⁻¹ → i = j
  targetTemplate : Fin d → BoolSeq n
  targetWeight : Fin d → ℕ
  target_card : ∀ i, (targetTemplate i).lambda.card = targetWeight i
  target_weight_injective : Function.Injective targetWeight
  target_ne_complement_source :
    ∀ i,
      targetTemplate i ≠
        (finsetSeq ({coord 1, coord (gen i)} : Finset (Fin n))).complement
  target_ne_source :
    ∀ i,
      targetTemplate i ≠
        finsetSeq ({coord 1, coord (gen i)} : Finset (Fin n))
  target_hits_identity :
    ∀ i, gen i ≠ (gen i)⁻¹ → targetTemplate i (coord 1) = true
  target_misses_generator_of_not_involution :
    ∀ i, gen i ≠ (gen i)⁻¹ → targetTemplate i (coord (gen i)) = false
  target_ownerSwap_of_involution :
    ∀ i, gen i = (gen i)⁻¹ →
      (targetTemplate i).rightAct (leftRegularPerm coord (gen i)) = targetTemplate i

attribute [instance] RegularGeneratorEdgeLaneTemplateData.instGroup
attribute [instance] RegularGeneratorEdgeLaneTemplateData.instFintype
attribute [instance] RegularGeneratorEdgeLaneTemplateData.instDecidableEq

namespace RegularGeneratorEdgeLaneTemplateData

variable (D : RegularGeneratorEdgeLaneTemplateData)

/-- The literal two-point source template `{coord 1, coord (gen i)}`. -/
def sourceTemplate (i : Fin D.d) : BoolSeq D.n :=
  finsetSeq ({D.coord 1, D.coord (D.gen i)} : Finset (Fin D.n))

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

/-- Special inputs are exactly the translated literal generator lanes. -/
def IsSpecial (x : BoolSeq D.n) : Prop :=
  ∃ p : Fin D.d × D.H, x = D.sourceLane p.1 p.2

/-- Honest replacement for the false `sourceLane_injective` surface: whenever
two literal source lanes collide, their compiled targets coincide as well. -/
def SourceLaneCollisionCompatible : Prop :=
  ∀ ⦃i j : Fin D.d⦄ ⦃h k : D.H⦄,
    D.sourceLane i h = D.sourceLane j k →
      D.targetLane i h = D.targetLane j k

theorem n_pos : 0 < D.n := by
  have hcard : 0 < Fintype.card D.H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcoord := Fintype.card_congr D.coord
  rw [hcoord] at hcard
  simpa using hcard

instance instNeZeroN : NeZero D.n :=
  ⟨Nat.ne_of_gt D.n_pos⟩

private theorem lambda_card_rightAct
    (x : BoolSeq D.n) (σ : Equiv.Perm (Fin D.n)) :
    (x.rightAct σ).lambda.card = x.lambda.card := by
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

@[simp] theorem sourceTemplate_apply_coord
    (i : Fin D.d) (h : D.H) :
    D.sourceTemplate i (D.coord h) = decide (h = 1 ∨ h = D.gen i) := by
  simp [RegularGeneratorEdgeLaneTemplateData.sourceTemplate, finsetSeq]

@[simp] theorem sourceTemplate_lambda
    (i : Fin D.d) :
    (D.sourceTemplate i).lambda = {D.coord 1, D.coord (D.gen i)} := by
  simp [RegularGeneratorEdgeLaneTemplateData.sourceTemplate, finsetSeq_lambda]

@[simp] theorem sourceLane_apply_coord
    (i : Fin D.d) (h z : D.H) :
    D.sourceLane i h (D.coord z) = decide (z = h ∨ z = h * D.gen i) := by
  unfold sourceLane
  have h1 : h⁻¹ * z = 1 ↔ z = h := by
    constructor
    · intro hz
      calc
        z = h * (h⁻¹ * z) := by simp [mul_assoc]
        _ = h := by simpa [hz]
    · intro hz
      simp [hz, mul_assoc]
  have h2 : h⁻¹ * z = D.gen i ↔ z = h * D.gen i := by
    constructor
    · intro hz
      calc
        z = h * (h⁻¹ * z) := by simp [mul_assoc]
        _ = h * D.gen i := by simpa [hz]
    · intro hz
      simp [hz, mul_assoc]
  simp [RegularGeneratorEdgeLaneTemplateData.sourceTemplate, finsetSeq,
    leftRegularPerm, h1, h2]

@[simp] theorem sourceLane_apply_coord_eq_true_iff
    (i : Fin D.d) (h z : D.H) :
    D.sourceLane i h (D.coord z) = true ↔ z = h ∨ z = h * D.gen i := by
  rw [D.sourceLane_apply_coord]
  simp [Bool.or_eq_true, decide_eq_true_iff]

@[simp] theorem sourceLane_lambda
    (i : Fin D.d) (h : D.H) :
    (D.sourceLane i h).lambda = {D.coord h, D.coord (h * D.gen i)} := by
  ext a
  rcases D.coord.surjective a with ⟨z, rfl⟩
  simp [D.sourceLane_apply_coord]

@[simp] theorem sourceLane_card
    (i : Fin D.d) (h : D.H) :
    (D.sourceLane i h).lambda.card = 2 := by
  rw [D.sourceLane_lambda]
  have hne : D.coord h ≠ D.coord (h * D.gen i) := by
    intro hEq
    apply D.generator_ne_one i
    have hEq' : h = h * D.gen i := D.coord.injective hEq
    have hmul : h * D.gen i = h * 1 := by simpa using hEq'
    exact mul_left_cancel hmul
  simp [hne]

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

@[simp] theorem sourceLane_one (i : Fin D.d) :
    D.sourceLane i 1 = D.sourceTemplate i := by
  unfold sourceLane
  simp

@[simp] theorem targetLane_one (i : Fin D.d) :
    D.targetLane i 1 = D.targetTemplate i := by
  unfold targetLane
  simp

theorem targetTemplate_ne_sourceTemplate
    (i : Fin D.d) :
    D.targetTemplate i ≠ D.sourceTemplate i := by
  simpa [RegularGeneratorEdgeLaneTemplateData.sourceTemplate] using
    D.target_ne_source i

theorem targetTemplate_ne_complement_sourceTemplate
    (i : Fin D.d) :
    D.targetTemplate i ≠ (D.sourceTemplate i).complement := by
  simpa [RegularGeneratorEdgeLaneTemplateData.sourceTemplate] using
    D.target_ne_complement_source i

theorem targetLane_hits_owner_of_not_involution
    (i : Fin D.d) (h : D.H)
    (hni : D.gen i ≠ (D.gen i)⁻¹) :
    D.targetLane i h (D.coord h) = true := by
  unfold targetLane
  simp [leftRegularPerm, D.target_hits_identity i hni]

@[simp] theorem targetLane_apply_neighbor
    (i : Fin D.d) (h : D.H) :
    D.targetLane i h (D.coord (h * D.gen i)) =
      D.targetTemplate i (D.coord (D.gen i)) := by
  unfold targetLane
  simp [leftRegularPerm, mul_assoc]

theorem targetLane_misses_neighbor_of_not_involution
    (i : Fin D.d) (h : D.H)
    (hni : D.gen i ≠ (D.gen i)⁻¹) :
    D.targetLane i h (D.coord (h * D.gen i)) = false := by
  simpa [D.targetLane_apply_neighbor] using
    D.target_misses_generator_of_not_involution i hni

theorem targetLane_ownerSwap_of_involution
    (i : Fin D.d) (h : D.H)
    (hinv : D.gen i = (D.gen i)⁻¹) :
    D.targetLane i (h * D.gen i) = D.targetLane i h := by
  unfold targetLane
  rw [leftRegularPerm_mul, mul_inv_rev, BoolSeq.rightAct_mul]
  have hleft :
      (D.targetTemplate i).rightAct (leftRegularPerm D.coord (D.gen i))⁻¹ =
        D.targetTemplate i := by
    have hperm :
        (leftRegularPerm D.coord (D.gen i))⁻¹ =
          leftRegularPerm D.coord (D.gen i) := by
      calc
        (leftRegularPerm D.coord (D.gen i))⁻¹
            = leftRegularPerm D.coord ((D.gen i)⁻¹) := by
                rw [← leftRegularPerm_inv]
        _ = leftRegularPerm D.coord (D.gen i) := by rw [hinv.symm]
    rw [hperm]
    exact D.target_ownerSwap_of_involution i hinv
  exact congrArg
    (fun x : BoolSeq D.n => x.rightAct (leftRegularPerm D.coord h)⁻¹) hleft

theorem sourceLane_eq_imp_same_lane
    {i j : Fin D.d} {h k : D.H}
    (hEq : D.sourceLane i h = D.sourceLane j k) :
    i = j := by
  have hAtOwner : D.sourceLane j k (D.coord h) = true := by
    calc
      D.sourceLane j k (D.coord h) = D.sourceLane i h (D.coord h) := by
        simpa using (congrArg (fun x : BoolSeq D.n => x (D.coord h)) hEq).symm
      _ = true := by simp [D.sourceLane_apply_coord]
  have hOwnerCases : h = k ∨ h = k * D.gen j := by
    have := hAtOwner
    rw [D.sourceLane_apply_coord] at this
    simpa [Bool.or_eq_true, decide_eq_true_iff] using this
  cases hOwnerCases with
  | inl hk =>
      subst hk
      have hAtNeighbor : D.sourceLane j h (D.coord (h * D.gen i)) = true := by
        calc
          D.sourceLane j h (D.coord (h * D.gen i)) =
              D.sourceLane i h (D.coord (h * D.gen i)) := by
                simpa using
                  (congrArg
                    (fun x : BoolSeq D.n => x (D.coord (h * D.gen i))) hEq).symm
          _ = true := by simp [D.sourceLane_apply_coord]
      have hNeighborCases :
          h * D.gen i = h ∨ h * D.gen i = h * D.gen j := by
        rw [D.sourceLane_apply_coord] at hAtNeighbor
        simpa [Bool.or_eq_true, decide_eq_true_iff] using hAtNeighbor
      cases hNeighborCases with
      | inl hbad =>
          exact False.elim <| D.generator_ne_one i <| by
            have hmul : h * D.gen i = h * 1 := by simpa using hbad
            exact mul_left_cancel hmul
      | inr hgen =>
          exact D.generator_eq_or_inv_imp_same_lane i j <| Or.inl <|
            mul_left_cancel hgen
  | inr hk =>
      have hAtK : D.sourceLane i h (D.coord k) = true := by
        calc
          D.sourceLane i h (D.coord k) = D.sourceLane j k (D.coord k) := by
            simpa using (congrArg (fun x : BoolSeq D.n => x (D.coord k)) hEq)
          _ = true := by simp [D.sourceLane_apply_coord]
      have hKCases : k = h ∨ k = h * D.gen i := by
        rw [D.sourceLane_apply_coord] at hAtK
        simpa [Bool.or_eq_true, decide_eq_true_iff] using hAtK
      cases hKCases with
      | inl hbad =>
          subst hbad
          exact False.elim <| D.generator_ne_one j <| by
            have hmul : k * D.gen j = k * 1 := by simpa using hk.symm
            exact mul_left_cancel hmul
      | inr hk' =>
          subst hk'
          have hmul : D.gen i * D.gen j = 1 := by
            apply mul_left_cancel (a := h)
            simpa [mul_assoc] using hk
          exact D.generator_eq_or_inv_imp_same_lane i j <| Or.inr <| by
            simpa using (eq_inv_iff_mul_eq_one).2 hmul

theorem sourceLane_eq_same_lane_cases
    {i : Fin D.d} {h k : D.H}
    (hEq : D.sourceLane i h = D.sourceLane i k) :
    h = k ∨ (D.gen i = (D.gen i)⁻¹ ∧ h = k * D.gen i) := by
  have hAtOwner : D.sourceLane i k (D.coord h) = true := by
    calc
      D.sourceLane i k (D.coord h) = D.sourceLane i h (D.coord h) := by
        simpa using (congrArg (fun x : BoolSeq D.n => x (D.coord h)) hEq).symm
      _ = true := by simp [D.sourceLane_apply_coord]
  have hOwnerCases : h = k ∨ h = k * D.gen i := by
    rw [D.sourceLane_apply_coord] at hAtOwner
    simpa [Bool.or_eq_true, decide_eq_true_iff] using hAtOwner
  cases hOwnerCases with
  | inl hk =>
      exact Or.inl hk
  | inr hk =>
      have hAtK : D.sourceLane i h (D.coord k) = true := by
        calc
          D.sourceLane i h (D.coord k) = D.sourceLane i k (D.coord k) := by
            simpa using (congrArg (fun x : BoolSeq D.n => x (D.coord k)) hEq)
          _ = true := by simp [D.sourceLane_apply_coord]
      have hKCases : k = h ∨ k = h * D.gen i := by
        rw [D.sourceLane_apply_coord] at hAtK
        simpa [Bool.or_eq_true, decide_eq_true_iff] using hAtK
      cases hKCases with
      | inl hbad =>
          subst hbad
          exact False.elim <| D.generator_ne_one i <| by
            have hmul : k * D.gen i = k * 1 := by simpa using hk.symm
            exact mul_left_cancel hmul
      | inr hk' =>
          subst hk'
          have hmul : D.gen i * D.gen i = 1 := by
            apply mul_left_cancel (a := h)
            simpa [mul_assoc] using hk
          refine Or.inr ⟨?_, ?_⟩
          simpa using (eq_inv_iff_mul_eq_one).2 hmul
          calc
            h = h * 1 := by simp
            _ = h * (D.gen i * D.gen i) := by rw [hmul]
            _ = (h * D.gen i) * D.gen i := by simp [mul_assoc]

theorem sourceLaneCollisionCompatible :
    D.SourceLaneCollisionCompatible := by
  intro i j h k hEq
  have hij : i = j := D.sourceLane_eq_imp_same_lane hEq
  subst hij
  rcases D.sourceLane_eq_same_lane_cases hEq with hk | ⟨hinv, hk⟩
  · subst hk
    rfl
  ·
    rw [hk]
    exact D.targetLane_ownerSwap_of_involution i k hinv

private theorem targetTemplate_eq_sourceTemplate_of_targetLane_eq_sourceLane
    {i : Fin D.d} {h : D.H}
    (hEq : D.targetLane i h = D.sourceLane i h) :
    D.targetTemplate i = D.sourceTemplate i := by
  have hEq' := congrArg
    (fun x : BoolSeq D.n => x.rightAct (leftRegularPerm D.coord h)) hEq
  simpa using hEq'

private theorem
    targetTemplate_eq_complement_sourceTemplate_of_targetLane_eq_complement_sourceLane
    {i : Fin D.d} {h : D.H}
    (hEq : D.targetLane i h = (D.sourceLane i h).complement) :
    D.targetTemplate i = (D.sourceTemplate i).complement := by
  have hEq' := congrArg
    (fun x : BoolSeq D.n => x.rightAct (leftRegularPerm D.coord h)) hEq
  simpa [← complement_rightAct] using hEq'

theorem isSpecial_rightAct_leftRegular_iff
    (x : BoolSeq D.n) (g : D.H) :
    D.IsSpecial (x.rightAct (leftRegularPerm D.coord g)) ↔ D.IsSpecial x := by
  constructor
  · rintro ⟨⟨i, h⟩, hx⟩
    refine ⟨⟨i, g * h⟩, ?_⟩
    have hEq : x = (D.sourceLane i h).rightAct (leftRegularPerm D.coord g)⁻¹ := by
      have hEq' := congrArg
        (fun y : BoolSeq D.n => y.rightAct (leftRegularPerm D.coord g)⁻¹) hx
      simpa [← BoolSeq.rightAct_mul] using hEq'
    have hLane :
        (D.sourceLane i h).rightAct (leftRegularPerm D.coord g)⁻¹ =
          D.sourceLane i (g * h) := by
      simpa using D.sourceLane_rightAct_leftRegular i h g⁻¹
    exact hEq.trans hLane
  · rintro ⟨⟨i, h⟩, rfl⟩
    exact ⟨⟨i, g⁻¹ * h⟩, D.sourceLane_rightAct_leftRegular i h g⟩

/-- The compiled total map: literal generator lanes use translated targets;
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
  have hcompat : D.targetLane p.1 p.2 = D.targetLane i h :=
    D.sourceLaneCollisionCompatible hp
  unfold totalMap
  simp [hs, p, hcompat]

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
  · have hComplementImage :
        ((x.rightAct σ).complement) = (D.targetLane i h).rightAct σ := by
      rw [D.totalMap_of_not_special hs] at hmap
      exact hmap
    have hLaneEq : D.targetLane i h = x.complement := by
      have hComplementImage' := congrArg
        (fun y : BoolSeq D.n => y.rightAct σ⁻¹) hComplementImage
      simpa [complement_rightAct, ← BoolSeq.rightAct_mul] using
        hComplementImage'.symm
    have hTemplateEq :
        D.targetTemplate i = (D.sourceTemplate i).complement := by
      simpa [x] using
        D.targetTemplate_eq_complement_sourceTemplate_of_targetLane_eq_complement_sourceLane
          (i := i) (h := h) hLaneEq
    exact False.elim
      (D.targetTemplate_ne_complement_sourceTemplate i hTemplateEq)

theorem generator_commute_of_lane_preservation
    {σ : Equiv.Perm (Fin D.n)}
    (i : Fin D.d)
    (hσ : ∀ h : D.H, ∃ k : D.H,
      (D.sourceLane i h).rightAct σ = D.sourceLane i k ∧
      (D.targetLane i h).rightAct σ = D.targetLane i k) :
    Commute σ (rightRegularPerm D.coord (D.gen i)) := by
  rw [commute_iff_eq]
  ext a
  rcases D.coord.surjective a with ⟨t, rfl⟩
  let h : D.H := D.coord.symm (σ (D.coord t))
  rcases hσ h with ⟨k, hs, ht⟩
  have hσt : σ (D.coord t) = D.coord h := by
    simp [h]
  have hImageCase :
      ∀ u : D.H, D.sourceLane i h (σ (D.coord u)) = true →
        σ (D.coord u) = D.coord h ∨
          σ (D.coord u) = D.coord (h * D.gen i) := by
    intro u hu
    let z : D.H := D.coord.symm (σ (D.coord u))
    have hzTrue : D.sourceLane i h (D.coord z) = true := by
      simpa [z] using hu
    rcases (D.sourceLane_apply_coord_eq_true_iff i h z).1 hzTrue with hz | hz
    · exact Or.inl (by simpa [z] using congrArg D.coord hz)
    · exact Or.inr (by simpa [z] using congrArg D.coord hz)
  have htMem : D.sourceLane i k (D.coord t) = true := by
    calc
      D.sourceLane i k (D.coord t) = ((D.sourceLane i h).rightAct σ) (D.coord t) := by
        simpa using (congrArg (fun x : BoolSeq D.n => x (D.coord t)) hs).symm
      _ = D.sourceLane i h (σ (D.coord t)) := by rfl
      _ = D.sourceLane i h (D.coord h) := by rw [hσt]
      _ = true := by
        exact (D.sourceLane_apply_coord_eq_true_iff i h h).2 (Or.inl rfl)
  have htCases : t = k ∨ t = k * D.gen i :=
    (D.sourceLane_apply_coord_eq_true_iff i k t).1 htMem
  have hnekg : k ≠ k * D.gen i := by
    intro hEq
    apply D.generator_ne_one i
    have hmul : k * D.gen i = k * 1 := by simpa using hEq
    exact mul_left_cancel hmul
  by_cases hinv : D.gen i = (D.gen i)⁻¹
  · have hRR : ∀ x : Fin D.n,
        rightRegularPerm D.coord (D.gen i)
          (rightRegularPerm D.coord (D.gen i) x) = x := by
      intro x
      rcases D.coord.surjective x with ⟨u, rfl⟩
      have hmul : D.gen i * D.gen i = 1 := by
        simpa using (eq_inv_iff_mul_eq_one).1 hinv
      calc
        rightRegularPerm D.coord (D.gen i)
            (rightRegularPerm D.coord (D.gen i) (D.coord u))
            = D.coord ((u * D.gen i) * D.gen i) := by
                simp [rightRegularPerm_apply, mul_assoc]
        _ = D.coord u := by
              calc
                D.coord ((u * D.gen i) * D.gen i)
                    = D.coord (u * (D.gen i * D.gen i)) := by
                        simp [mul_assoc]
                _ = D.coord (u * 1) := by rw [hmul]
                _ = D.coord u := by simp
    have hAtK : σ (D.coord k) = D.coord h ∨ σ (D.coord k) = D.coord (h * D.gen i) :=
      hImageCase k <| by
        calc
          D.sourceLane i h (σ (D.coord k))
              = ((D.sourceLane i h).rightAct σ) (D.coord k) := by rfl
          _ = D.sourceLane i k (D.coord k) := by
                simpa using congrArg (fun x : BoolSeq D.n => x (D.coord k)) hs
          _ = true := by
                exact (D.sourceLane_apply_coord_eq_true_iff i k k).2 (Or.inl rfl)
    have hAtKG : σ (D.coord (k * D.gen i)) = D.coord h ∨
        σ (D.coord (k * D.gen i)) = D.coord (h * D.gen i) :=
      hImageCase (k * D.gen i) <| by
        calc
          D.sourceLane i h (σ (D.coord (k * D.gen i)))
              = ((D.sourceLane i h).rightAct σ) (D.coord (k * D.gen i)) := by rfl
          _ = D.sourceLane i k (D.coord (k * D.gen i)) := by
                simpa using congrArg
                  (fun x : BoolSeq D.n => x (D.coord (k * D.gen i))) hs
          _ = true := by
                exact (D.sourceLane_apply_coord_eq_true_iff i k (k * D.gen i)).2
                  (Or.inr rfl)
    have hneqImg : σ (D.coord k) ≠ σ (D.coord (k * D.gen i)) := by
      intro hEq
      apply hnekg
      exact D.coord.injective (σ.injective hEq)
    have hpair :
        σ (D.coord (k * D.gen i)) =
          rightRegularPerm D.coord (D.gen i) (σ (D.coord k)) := by
      cases hAtK with
      | inl hk0 =>
          have hkg0 : σ (D.coord (k * D.gen i)) ≠ D.coord h := by
            intro hEq
            exact hneqImg (hk0.trans hEq.symm)
          cases hAtKG with
          | inl hbad =>
              exact False.elim (hkg0 hbad)
          | inr hgood =>
              simpa [hk0, rightRegularPerm_apply, mul_assoc] using hgood
      | inr hk1 =>
          have hk0 : σ (D.coord (k * D.gen i)) = D.coord h := by
            cases hAtKG with
            | inl hgood =>
                exact hgood
            | inr hbad =>
                exact False.elim <| hneqImg (hk1.trans hbad.symm)
          have hsq : D.gen i * D.gen i = 1 := by
            simpa using (eq_inv_iff_mul_eq_one).1 hinv
          calc
            σ (D.coord (k * D.gen i)) = D.coord h := hk0
            _ = D.coord ((h * D.gen i) * D.gen i) := by
                  congr 1
                  calc
                    h = h * 1 := by simp
                    _ = h * (D.gen i * D.gen i) := by rw [hsq]
                    _ = (h * D.gen i) * D.gen i := by simp [mul_assoc]
            _ = rightRegularPerm D.coord (D.gen i) (D.coord (h * D.gen i)) := by
                  rw [rightRegularPerm_apply]
            _ = rightRegularPerm D.coord (D.gen i) (σ (D.coord k)) := by
                  rw [hk1]
    have hrel_t :
        σ (D.coord (t * D.gen i)) =
          rightRegularPerm D.coord (D.gen i) (σ (D.coord t)) := by
      cases htCases with
      | inl htk =>
          subst htk
          exact hpair
      | inr htk =>
          have hkrel :
              σ (D.coord k) =
                rightRegularPerm D.coord (D.gen i) (σ (D.coord (k * D.gen i))) := by
            rw [hpair]
            exact (hRR (σ (D.coord k))).symm
          subst htk
          have hrel' :
              σ (D.coord ((k * D.gen i) * D.gen i)) =
                rightRegularPerm D.coord (D.gen i) (σ (D.coord (k * D.gen i))) := by
            have hmul : (k * D.gen i) * D.gen i = k := by
              have hsq : D.gen i * D.gen i = 1 := by
                simpa using (eq_inv_iff_mul_eq_one).1 hinv
              calc
                (k * D.gen i) * D.gen i = k * (D.gen i * D.gen i) := by
                  simp [mul_assoc]
                _ = k * 1 := by rw [hsq]
                _ = k := by simp
            rw [hmul]
            exact hkrel
          exact hrel'
    have hrel_t' :
        (σ * rightRegularPerm D.coord (D.gen i)) (D.coord t) =
          (rightRegularPerm D.coord (D.gen i) * σ) (D.coord t) := by
      simpa [Equiv.Perm.mul_apply] using hrel_t
    exact congrArg Fin.val hrel_t'
  · have hOwner :
        σ (D.coord k) = D.coord h := by
      have hSourceAtK : D.sourceLane i h (σ (D.coord k)) = true := by
        calc
          D.sourceLane i h (σ (D.coord k))
              = ((D.sourceLane i h).rightAct σ) (D.coord k) := by rfl
          _ = D.sourceLane i k (D.coord k) := by
                simpa using congrArg (fun x : BoolSeq D.n => x (D.coord k)) hs
          _ = true := by
                exact (D.sourceLane_apply_coord_eq_true_iff i k k).2 (Or.inl rfl)
      have hTargetAtK : D.targetLane i h (σ (D.coord k)) = true := by
        calc
          D.targetLane i h (σ (D.coord k))
              = ((D.targetLane i h).rightAct σ) (D.coord k) := by rfl
          _ = D.targetLane i k (D.coord k) := by
                simpa using congrArg (fun x : BoolSeq D.n => x (D.coord k)) ht
          _ = true := D.targetLane_hits_owner_of_not_involution i k hinv
      rcases hImageCase k hSourceAtK with hk0 | hk1
      · exact hk0
      · have : D.targetLane i h (D.coord (h * D.gen i)) = true := by simpa [hk1] using hTargetAtK
        rw [D.targetLane_misses_neighbor_of_not_involution i h hinv] at this
        cases this
    have hNeighbor :
        σ (D.coord (k * D.gen i)) = D.coord (h * D.gen i) := by
      have hSourceAtNeighbor : D.sourceLane i h (σ (D.coord (k * D.gen i))) = true := by
        calc
          D.sourceLane i h (σ (D.coord (k * D.gen i)))
              = ((D.sourceLane i h).rightAct σ) (D.coord (k * D.gen i)) := by rfl
          _ = D.sourceLane i k (D.coord (k * D.gen i)) := by
                simpa using congrArg
                  (fun x : BoolSeq D.n => x (D.coord (k * D.gen i))) hs
          _ = true := by
                exact (D.sourceLane_apply_coord_eq_true_iff i k (k * D.gen i)).2
                  (Or.inr rfl)
      have hCases :
          σ (D.coord (k * D.gen i)) = D.coord h ∨
            σ (D.coord (k * D.gen i)) = D.coord (h * D.gen i) :=
        hImageCase (k * D.gen i) hSourceAtNeighbor
      cases hCases with
      | inl hbad =>
          exfalso
          apply hnekg
          exact D.coord.injective (σ.injective (hOwner.trans hbad.symm))
      | inr hgood =>
          exact hgood
    have htk : t = k := by
      apply D.coord.injective
      exact σ.injective (by simpa [hOwner] using hσt)
    subst htk
    have hrel_t :
        σ (D.coord (t * D.gen i)) =
          rightRegularPerm D.coord (D.gen i) (σ (D.coord t)) := by
      simpa [hOwner, hNeighbor, rightRegularPerm_apply, mul_assoc]
    have hrel_t' :
        (σ * rightRegularPerm D.coord (D.gen i)) (D.coord t) =
          (rightRegularPerm D.coord (D.gen i) * σ) (D.coord t) := by
      simpa [Equiv.Perm.mul_apply] using hrel_t
    exact congrArg Fin.val hrel_t'

theorem commute_generator_of_mem_Sym
    {σ : Equiv.Perm (Fin D.n)}
    (hσ : σ ∈ Sym D.totalMap)
    (i : Fin D.d) :
    Commute σ (rightRegularPerm D.coord (D.gen i)) := by
  apply D.generator_commute_of_lane_preservation i
  intro h
  exact D.image_sourceLane_same_index hσ i h

theorem commute_all_right_of_mem_Sym
    {σ : Equiv.Perm (Fin D.n)}
    (hσ : σ ∈ Sym D.totalMap) :
    ∀ h : D.H, Commute σ (rightRegularPerm D.coord h) := by
  exact commute_right_of_generators_generate D.coord D.gen D.gens_generate
    (fun i => D.commute_generator_of_mem_Sym hσ i)

theorem Sym_totalMap_le_actualRegularSubgroup :
    Sym D.totalMap ≤ D.actualRegularSubgroup := by
  intro σ hσ
  simpa [RegularGeneratorEdgeLaneTemplateData.actualRegularSubgroup] using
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
    have hLaneEq : D.targetLane i h = D.sourceLane i h := by
      simpa [D.totalMap_apply_sourceLane] using hfix'
    have hTemplateEq : D.targetTemplate i = D.sourceTemplate i :=
      D.targetTemplate_eq_sourceTemplate_of_targetLane_eq_sourceLane
        (i := i) (h := h) hLaneEq
    exact D.targetTemplate_ne_sourceTemplate i hTemplateEq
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

end RegularGeneratorEdgeLaneTemplateData

end

end PermGroupBoolean.Q2fpf

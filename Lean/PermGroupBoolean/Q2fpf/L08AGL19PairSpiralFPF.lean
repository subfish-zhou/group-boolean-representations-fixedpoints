import PermGroupBoolean.Q2fpf.LowerShadowStorage
import PermGroupBoolean.Q2fpf.L10PGL29ProjectiveCore
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

open PermGroupBoolean
open scoped BigOperators

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

namespace AGL19PairSpiral

noncomputable section

instance factPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev F9 := L10PGL29.F9

local instance : Fintype F9 := Fintype.ofFinite _
local instance : DecidableEq F9 := Classical.decEq _
local instance : Fintype F9ˣ := Fintype.ofFinite _
local instance : DecidableEq F9ˣ := Classical.decEq _

private theorem card_F9 : Fintype.card F9 = 9 :=
  by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num

abbrev point : Fin 9 ≃ F9 := (Fintype.equivFinOfCardEq card_F9).symm
abbrev coord : F9 ≃ Fin 9 := point.symm

@[simp] theorem point_coord (z : F9) : point (coord z) = z := by
  simp [point, coord]

@[simp] theorem coord_point (i : Fin 9) : coord (point i) = i := by
  simp [point, coord]

private theorem three_eq_zero : (3 : F9) = 0 := CharP.cast_eq_zero F9 3

private theorem one_ne_zero_F9 : (1 : F9) ≠ 0 := by
  simpa using (zero_ne_one : (0 : F9) ≠ (1 : F9))

private theorem two_eq_neg_one : (2 : F9) = -1 := by
  linear_combination three_eq_zero

private theorem four_eq_one : (4 : F9) = 1 := by
  linear_combination three_eq_zero

private theorem two_ne_zero : (2 : F9) ≠ 0 := by
  intro h
  have hzero : (1 : F9) = 0 := by
    linear_combination three_eq_zero - h
  exact one_ne_zero_F9 hzero

private theorem neg_one_ne_one : (-1 : F9) ≠ (1 : F9) := by
  intro h
  have h10 : (1 : F9) = 0 := by
    calc
      (1 : F9) = (-1 : F9) - 1 := by
        rw [← two_eq_neg_one]
        ring
      _ = 0 := by rw [h]; ring
  exact one_ne_zero_F9 h10

/-- The support of a Boolean row, transported to the literal `F9` carrier. -/
def fieldSupport (x : BoolSeq 9) : Finset F9 :=
  x.lambda.map point.toEmbedding

/-- The Boolean row of a literal finite subset of `F9`. -/
def fieldRow (S : Finset F9) : BoolSeq 9 :=
  fun i => decide (point i ∈ S)

@[simp] theorem fieldSupport_row (S : Finset F9) :
    fieldSupport (fieldRow S) = S := by
  ext z
  simp [fieldSupport, fieldRow]

@[simp] theorem fieldRow_support (x : BoolSeq 9) :
    fieldRow (fieldSupport x) = x := by
  funext i
  simp [fieldRow, fieldSupport]

private theorem fieldSupport_injective :
    Function.Injective fieldSupport := by
  intro x y hxy
  rw [← fieldRow_support x, ← fieldRow_support y, hxy]

@[simp] theorem fieldSupport_card (x : BoolSeq 9) :
    (fieldSupport x).card = rank x := by
  simp [fieldSupport, rank]

/-- A Boolean pair on the production carrier `Fin 9`, viewed via the literal
field coordinates. -/
def pairSeq (u v : F9) : BoolSeq 9 :=
  fieldRow {u, v}

@[simp] theorem pairSeq_apply_coord (u v z : F9) :
    pairSeq u v (coord z) = decide (z = u ∨ z = v) := by
  simp [pairSeq, fieldRow]

@[simp] theorem fieldSupport_pairSeq (u v : F9) :
    fieldSupport (pairSeq u v) = {u, v} := by
  simp [pairSeq]

theorem rank_pairSeq_of_ne {u v : F9} (huv : u ≠ v) :
    rank (pairSeq u v) = 2 := by
  have hcard : (fieldSupport (pairSeq u v)).card = 2 := by
    simpa [fieldSupport_pairSeq, huv]
  exact (fieldSupport_card (pairSeq u v)).symm.trans hcard

theorem exists_pairSeq_of_rank_two {x : BoolSeq 9} (hx : rank x = 2) :
    ∃ u v : F9, u ≠ v ∧ x = pairSeq u v := by
  have hx' : (fieldSupport x).card = 2 := by
    simpa [fieldSupport_card] using hx
  rcases Finset.card_eq_two.mp hx' with ⟨u, v, huv, huvs⟩
  refine ⟨u, v, huv, ?_⟩
  apply fieldSupport_injective
  simpa [fieldSupport_pairSeq, huvs]

/-- The canonical midpoint in characteristic three, i.e. division by `2`. -/
def midpoint (u v : F9) : F9 :=
  (2 : F9) * (u + v)

/-- The signed half-difference: `u = midpoint u v + direction u v`. -/
def direction (u v : F9) : F9 :=
  (2 : F9) * (u - v)

@[simp] theorem midpoint_self (u : F9) : midpoint u u = u := by
  calc
    midpoint u u = (4 : F9) * u := by
      simp [midpoint]
      ring
    _ = u := by rw [four_eq_one, one_mul]

theorem two_mul_midpoint (u v : F9) :
    (2 : F9) * midpoint u v = u + v := by
  calc
    (2 : F9) * midpoint u v = (4 : F9) * (u + v) := by
      simp [midpoint]
      ring
    _ = u + v := by rw [four_eq_one, one_mul]

theorem midpoint_add_direction (u v : F9) :
    midpoint u v + direction u v = u := by
  calc
    midpoint u v + direction u v =
        (4 : F9) * u + ((2 : F9) + -(2 : F9)) * v := by
          simp [midpoint, direction, sub_eq_add_neg]
          ring
    _ = u := by rw [four_eq_one]; ring

theorem midpoint_sub_direction (u v : F9) :
    midpoint u v - direction u v = v := by
  calc
    midpoint u v - direction u v =
        ((2 : F9) + -(2 : F9)) * u + (4 : F9) * v := by
          simp [midpoint, direction, sub_eq_add_neg]
          ring
    _ = v := by rw [four_eq_one]; ring

theorem direction_ne_zero_of_ne {u v : F9} (huv : u ≠ v) :
    direction u v ≠ 0 := by
  intro h
  have hprod : (2 : F9) * (u - v) = 0 := by
    simpa [direction] using h
  rcases mul_eq_zero.mp hprod with h2 | huv0
  · exact two_ne_zero h2
  · exact huv (sub_eq_zero.mp huv0)

theorem midpoint_affine (a : F9ˣ) (b u v : F9) :
    midpoint ((a : F9) * u + b) ((a : F9) * v + b) =
      (a : F9) * midpoint u v + b := by
  calc
    midpoint ((a : F9) * u + b) ((a : F9) * v + b) =
        (a : F9) * midpoint u v + (4 : F9) * b := by
          simp [midpoint, mul_add, add_mul, mul_assoc]
          ring
    _ = (a : F9) * midpoint u v + b := by
      rw [four_eq_one, one_mul]

theorem direction_affine (a : F9ˣ) (b u v : F9) :
    direction ((a : F9) * u + b) ((a : F9) * v + b) =
      (a : F9) * direction u v := by
  simp [direction, sub_eq_add_neg, mul_add, add_mul, mul_assoc]
  ring

theorem midpoint_sub_same (x y c : F9) :
    midpoint (x - c) (y - c) = midpoint x y - c := by
  calc
    midpoint (x - c) (y - c) = midpoint x y - (4 : F9) * c := by
      simp [midpoint, sub_eq_add_neg]
      ring
    _ = midpoint x y - c := by
      rw [four_eq_one, one_mul]

def centeredPairSupport (m d : F9) : Finset F9 :=
  {m + d, m - d}

def centeredPairSeq (m d : F9) : BoolSeq 9 :=
  fieldRow (centeredPairSupport m d)

@[simp] theorem fieldSupport_centeredPairSeq (m d : F9) :
    fieldSupport (centeredPairSeq m d) = centeredPairSupport m d := by
  simp [centeredPairSeq]

theorem pairSeq_eq_centeredPairSeq (u v : F9) :
    pairSeq u v = centeredPairSeq (midpoint u v) (direction u v) := by
  apply fieldSupport_injective
  ext z
  simp [fieldSupport_pairSeq, fieldSupport_centeredPairSeq, centeredPairSupport,
    midpoint_add_direction, midpoint_sub_direction, or_left_comm, or_assoc, or_comm]

theorem centeredPairSeq_rank_two {m d : F9} (hd : d ≠ 0) :
    rank (centeredPairSeq m d) = 2 := by
  have hneq : m + d ≠ m - d := by
    intro h
    have htwo : (2 : F9) * d = 0 := by
      have h' : d = -d := by
        apply add_left_cancel (a := m)
        simpa [sub_eq_add_neg] using h
      linear_combination h'
    rcases mul_eq_zero.mp htwo with h2 | hd0
    · exact two_ne_zero h2
    · exact hd hd0
  simpa [centeredPairSeq, centeredPairSupport, hneq] using
    rank_pairSeq_of_ne hneq

private theorem exists_primitiveUnit :
    ∃ c : F9ˣ, ∀ u : F9ˣ, u ∈ Subgroup.zpowers c := by
  simpa using (IsCyclic.exists_generator (α := F9ˣ))

private noncomputable def primitiveUnit : F9ˣ :=
  Classical.choose exists_primitiveUnit

private theorem primitiveUnit_generates (u : F9ˣ) :
    u ∈ Subgroup.zpowers primitiveUnit :=
  Classical.choose_spec exists_primitiveUnit u

private theorem card_F9_units : Fintype.card F9ˣ = 8 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, card_F9]

private theorem primitiveUnit_order : orderOf primitiveUnit = 8 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers primitiveUnit_generates,
    Nat.card_eq_fintype_card, card_F9_units]

/-- The chosen primitive field element used by the pair spiral. -/
noncomputable def primitiveC : F9 :=
  primitiveUnit

private theorem primitiveC_ne_zero : primitiveC ≠ 0 :=
  Units.ne_zero primitiveUnit

private theorem primitiveC_unit_order :
    orderOf (Units.mk0 primitiveC primitiveC_ne_zero) = 8 := by
  change orderOf (Units.mk0 (primitiveUnit : F9) primitiveC_ne_zero) = 8
  simpa using primitiveUnit_order

private theorem primitiveUnit_pow_eight_eq_one : primitiveUnit ^ 8 = 1 := by
  have h := pow_orderOf_eq_one primitiveUnit
  rwa [primitiveUnit_order] at h

private theorem primitiveC_pow_eight : primitiveC ^ 8 = 1 := by
  simpa [primitiveC] using congrArg (fun u : F9ˣ => (u : F9))
    primitiveUnit_pow_eight_eq_one

private theorem primitiveUnit_pow_four_ne_one : primitiveUnit ^ 4 ≠ 1 := by
  intro h
  have hdiv : orderOf primitiveUnit ∣ 4 := orderOf_dvd_of_pow_eq_one h
  rw [primitiveUnit_order] at hdiv
  norm_num at hdiv

private theorem primitiveC_pow_four_eq_neg_one : primitiveC ^ 4 = (-1 : F9) := by
  have hsq : (primitiveC ^ 4) ^ 2 = 1 := by
    calc
      (primitiveC ^ 4) ^ 2 = primitiveC ^ 8 := by rw [← pow_mul]
      _ = 1 := primitiveC_pow_eight
  have hsq' : (primitiveC ^ 4) ^ 2 = (1 : F9) ^ 2 := by
    simpa using hsq
  have hcases := (sq_eq_sq_iff_eq_or_eq_neg).mp hsq'
  rcases hcases with h1 | hneg
  · exfalso
    exact primitiveUnit_pow_four_ne_one (Units.ext h1)
  · simpa using hneg

private theorem primitiveC_ne_one : primitiveC ≠ 1 := by
  intro h
  have hpow : primitiveC ^ 4 = (1 : F9) := by simpa [h]
  have hneg : (-1 : F9) = 1 := by
    calc
      (-1 : F9) = primitiveC ^ 4 := primitiveC_pow_four_eq_neg_one.symm
      _ = 1 := hpow
  exact neg_one_ne_one hneg

private theorem primitiveC_ne_neg_one : primitiveC ≠ (-1 : F9) := by
  intro h
  have hpow : primitiveC ^ 4 = (1 : F9) := by
    calc
      primitiveC ^ 4 = ((-1 : F9) ^ 4) := by simpa [h]
      _ = 1 := by ring
  have hneg : (-1 : F9) = 1 := by
    calc
      (-1 : F9) = primitiveC ^ 4 := primitiveC_pow_four_eq_neg_one.symm
      _ = 1 := hpow
  exact neg_one_ne_one hneg

private theorem primitiveC_pow_five_eq_neg : primitiveC ^ 5 = -primitiveC := by
  calc
    primitiveC ^ 5 = primitiveC ^ 4 * primitiveC := by ring
    _ = (-1 : F9) * primitiveC := by rw [primitiveC_pow_four_eq_neg_one]
    _ = -primitiveC := by ring

private theorem primitiveC_pow_six_eq_neg : primitiveC ^ 6 = -(primitiveC ^ 2) := by
  calc
    primitiveC ^ 6 = primitiveC ^ 4 * primitiveC ^ 2 := by ring
    _ = (-1 : F9) * primitiveC ^ 2 := by rw [primitiveC_pow_four_eq_neg_one]
    _ = -(primitiveC ^ 2) := by ring

private theorem primitiveC_pow_seven_eq_neg : primitiveC ^ 7 = -(primitiveC ^ 3) := by
  calc
    primitiveC ^ 7 = primitiveC ^ 4 * primitiveC ^ 3 := by ring
    _ = (-1 : F9) * primitiveC ^ 3 := by rw [primitiveC_pow_four_eq_neg_one]
    _ = -(primitiveC ^ 3) := by ring

private theorem baseField_frobenius_fixed (a : ZMod 3) :
    (algebraMap (ZMod 3) F9 a) ^ 3 = algebraMap (ZMod 3) F9 a := by
  rw [← map_pow, ZMod.pow_card]

private theorem primitiveC_ne_baseField (a : ZMod 3) :
    primitiveC ≠ algebraMap (ZMod 3) F9 a := by
  intro hbase
  have hfix : primitiveC ^ 3 = primitiveC := by
    simpa [hbase] using baseField_frobenius_fixed a
  let u : F9ˣ := Units.mk0 primitiveC primitiveC_ne_zero
  have hu2 : u ^ 2 = 1 := by
    apply Units.ext
    apply mul_right_cancel₀ primitiveC_ne_zero
    simpa [u, pow_succ, pow_two, mul_assoc] using hfix
  have hdiv : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
  have hle : 8 ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) (primitiveC_unit_order ▸ hdiv)
  omega

private theorem primitiveC_sq_ne_baseField (a : ZMod 3) :
    primitiveC ^ 2 ≠ algebraMap (ZMod 3) F9 a := by
  intro hbase
  have hfix : (primitiveC ^ 2) ^ 3 = primitiveC ^ 2 := by
    simpa [hbase] using baseField_frobenius_fixed a
  let u : F9ˣ := Units.mk0 primitiveC primitiveC_ne_zero
  have hu4 : u ^ 4 = 1 := by
    apply Units.ext
    apply mul_right_cancel₀ (pow_ne_zero 2 primitiveC_ne_zero)
    calc
      primitiveC ^ 4 * primitiveC ^ 2 = primitiveC ^ 6 := by ring
      _ = (primitiveC ^ 2) ^ 3 := by ring
      _ = primitiveC ^ 2 := hfix
      _ = 1 * primitiveC ^ 2 := by ring
  have hdiv : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
  have hle : 8 ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) (primitiveC_unit_order ▸ hdiv)
  omega

/-- Transport a production permutation on `Fin 9` to the literal `F9` carrier. -/
def toF9Perm (σ : Equiv.Perm (Fin 9)) : Equiv.Perm F9 :=
  point.symm.trans (σ.trans point)

@[simp] theorem toF9Perm_apply (σ : Equiv.Perm (Fin 9)) (z : F9) :
    toF9Perm σ z = point (σ (coord z)) := by
  rfl

@[simp] theorem toF9Perm_mul (σ τ : Equiv.Perm (Fin 9)) :
    toF9Perm (σ * τ) = toF9Perm σ * toF9Perm τ := by
  ext z
  simp [toF9Perm]

@[simp] theorem toF9Perm_one :
    toF9Perm (1 : Equiv.Perm (Fin 9)) = 1 := by
  ext z
  simp [toF9Perm]

@[simp] theorem toF9Perm_inv (σ : Equiv.Perm (Fin 9)) :
    toF9Perm σ⁻¹ = (toF9Perm σ)⁻¹ := by
  ext z
  simp [toF9Perm]

@[simp] theorem coord_toF9Perm_inv_apply (σ : Equiv.Perm (Fin 9)) (z : F9) :
    coord (toF9Perm σ⁻¹ z) = σ⁻¹ (coord z) := by
  simp [toF9Perm]

def pullbackPerm (σ : Equiv.Perm (Fin 9)) : Equiv.Perm F9 :=
  toF9Perm σ⁻¹

@[simp] theorem fieldSupport_rightAct (x : BoolSeq 9) (σ : Equiv.Perm (Fin 9)) :
    fieldSupport (x.rightAct σ) =
      (fieldSupport x).map (pullbackPerm σ).toEmbedding := by
  have hEmb :
      σ.symm.toEmbedding.trans point.toEmbedding =
        point.toEmbedding.trans (pullbackPerm σ).toEmbedding := by
    ext i
    simp [pullbackPerm, toF9Perm]
  rw [fieldSupport, BoolSeq.lambda_rightAct, Finset.map_map, fieldSupport, Finset.map_map, hEmb]

theorem pairSeq_rightAct (u v : F9) (σ : Equiv.Perm (Fin 9)) :
    (pairSeq u v).rightAct σ = pairSeq (pullbackPerm σ u) (pullbackPerm σ v) := by
  apply fieldSupport_injective
  simp [fieldSupport_rightAct, pairSeq, centeredPairSupport, pullbackPerm, or_left_comm, or_assoc,
    or_comm]

/-- The canonical affine subgroup on the literal finite-field carrier. -/
def affineSubgroupF9 : Subgroup (Equiv.Perm F9) where
  carrier := {τ | ∃ a : F9ˣ, ∃ b : F9, ∀ z : F9, τ z = (a : F9) * z + b}
  one_mem' := by
    refine ⟨1, 0, ?_⟩
    intro z
    simp
  mul_mem' := by
    intro σ τ hσ hτ
    rcases hσ with ⟨a, b, ha⟩
    rcases hτ with ⟨c, d, hc⟩
    refine ⟨a * c, (a : F9) * d + b, ?_⟩
    intro z
    simp [ha, hc, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
  inv_mem' := by
    intro σ hσ
    rcases hσ with ⟨a, b, ha⟩
    refine ⟨a⁻¹, -((↑a⁻¹ : F9) * b), ?_⟩
    intro z
    have hz := congrArg (fun t => (↑a⁻¹ : F9) * (t - b)) (ha (σ⁻¹ z))
    simp [sub_eq_add_neg, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm] at hz
    simpa using hz.symm

/-- The natural `AGL(1,9)` action transported back to the production
carrier `Fin 9`. -/
def transportAffineSubgroupFin9 : Subgroup (Equiv.Perm (Fin 9)) where
  carrier := {σ | toF9Perm σ ∈ affineSubgroupF9}
  one_mem' := by simpa using affineSubgroupF9.one_mem
  mul_mem' := by
    intro σ τ hσ hτ
    simpa [toF9Perm_mul] using affineSubgroupF9.mul_mem hσ hτ
  inv_mem' := by
    intro σ hσ
    simpa [toF9Perm_inv] using affineSubgroupF9.inv_mem hσ

/-- Public name for the literal finite-field affine subgroup on `Fin 9`. -/
abbrev AGL19Natural : Subgroup (Equiv.Perm (Fin 9)) :=
  transportAffineSubgroupFin9

def pairSupportMidpoint (x : BoolSeq 9) : F9 :=
  (2 : F9) * (fieldSupport x).sum id

def pairSupportProduct (x : BoolSeq 9) : F9 :=
  (fieldSupport x).prod id

def pairSupportRadiusSq (x : BoolSeq 9) : F9 :=
  pairSupportMidpoint x ^ 2 - pairSupportProduct x

theorem pairSupportMidpoint_pairSeq_of_ne {u v : F9} (huv : u ≠ v) :
    pairSupportMidpoint (pairSeq u v) = midpoint u v := by
  rw [pairSupportMidpoint, fieldSupport_pairSeq]
  simp [huv, midpoint, add_comm, add_left_comm, add_assoc]

theorem pairSupportProduct_pairSeq_of_ne {u v : F9} (huv : u ≠ v) :
    pairSupportProduct (pairSeq u v) = u * v := by
  rw [pairSupportProduct, fieldSupport_pairSeq]
  simp [huv, mul_comm, mul_left_comm, mul_assoc]

theorem pairSupportRadiusSq_pairSeq_of_ne {u v : F9} (huv : u ≠ v) :
    pairSupportRadiusSq (pairSeq u v) = direction u v ^ 2 := by
  calc
    pairSupportRadiusSq (pairSeq u v) =
        midpoint u v ^ 2 -
          ((midpoint u v + direction u v) * (midpoint u v - direction u v)) := by
            rw [pairSupportRadiusSq, pairSupportMidpoint_pairSeq_of_ne huv,
              pairSupportProduct_pairSeq_of_ne huv, midpoint_add_direction u v,
              midpoint_sub_direction u v]
    _ = direction u v ^ 2 := by ring

def radiusPairSupport (m r2 : F9) : Finset F9 :=
  Finset.univ.filter fun z => (z - m) ^ 2 = r2

def radiusPairRow (m r2 : F9) : BoolSeq 9 :=
  fieldRow (radiusPairSupport m r2)

@[simp] theorem fieldSupport_radiusPairRow (m r2 : F9) :
    fieldSupport (radiusPairRow m r2) = radiusPairSupport m r2 := by
  simp [radiusPairRow]

theorem radiusPairSupport_sq (m a : F9) :
    radiusPairSupport m (a ^ 2) = centeredPairSupport m a := by
  ext z
  constructor
  · intro hz
    simp [radiusPairSupport] at hz
    have hsq : (z - m) = a ∨ (z - m) = -a := by
      exact (sq_eq_sq_iff_eq_or_eq_neg).mp hz
    rcases hsq with h | h
    · have hz' : z = m + a := by
        linear_combination h
      simp [centeredPairSupport, hz']
    · have hz' : z = m - a := by
        linear_combination h
      simp [centeredPairSupport, hz']
  · intro hz
    simp [centeredPairSupport] at hz
    simp [radiusPairSupport]
    rcases hz with rfl | rfl <;> ring

/-- The total pair spiral: rank-2 sources stay in the pair layer via the
primitive multiplier, every other source is complemented. -/
def pairSpiralMap (x : BoolSeq 9) : BoolSeq 9 :=
  if h : rank x = 2 then
    radiusPairRow (pairSupportMidpoint x) (primitiveC ^ 2 * pairSupportRadiusSq x)
  else
    x.complement

theorem pairSpiralMap_of_pairSeq {u v : F9} (huv : u ≠ v) :
    pairSpiralMap (pairSeq u v) =
      centeredPairSeq (midpoint u v) (primitiveC * direction u v) := by
  have hRank : rank (pairSeq u v) = 2 := rank_pairSeq_of_ne huv
  have hCard : (pairSeq u v).lambda.card = 2 := by
    simpa [rank] using hRank
  have hMap :
      pairSpiralMap (pairSeq u v) =
        radiusPairRow (pairSupportMidpoint (pairSeq u v))
          (primitiveC ^ 2 * pairSupportRadiusSq (pairSeq u v)) := by
    simp [pairSpiralMap, rank, hCard]
  apply fieldSupport_injective
  rw [hMap, fieldSupport_radiusPairRow, fieldSupport_centeredPairSeq,
    pairSupportMidpoint_pairSeq_of_ne huv, pairSupportRadiusSq_pairSeq_of_ne huv]
  have hsq :
      primitiveC ^ 2 * direction u v ^ 2 = (primitiveC * direction u v) ^ 2 := by
    ring
  rw [hsq, radiusPairSupport_sq]

@[simp] theorem midpoint_centered (m d : F9) :
    midpoint (m + d) (m - d) = m := by
  simp [midpoint, sub_eq_add_neg]
  ring_nf
  rw [four_eq_one]
  ring

@[simp] theorem direction_centered (m d : F9) :
    direction (m + d) (m - d) = d := by
  simp [direction, sub_eq_add_neg]
  ring_nf
  rw [four_eq_one]
  ring

theorem pairSpiralMap_centeredPairSeq {m d : F9} (hd : d ≠ 0) :
    pairSpiralMap (centeredPairSeq m d) = centeredPairSeq m (primitiveC * d) := by
  have hneq : m + d ≠ m - d := by
    intro h
    have h' : (2 : F9) * d = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h' with h2 | hd0
    · exact two_ne_zero h2
    · exact hd hd0
  simpa [pairSeq, centeredPairSeq, centeredPairSupport] using
    (pairSpiralMap_of_pairSeq (u := m + d) (v := m - d) hneq)

theorem pairSpiralMap_fixedPointFree :
    FixedPointFree pairSpiralMap := by
  intro x hx
  by_cases hRank : rank x = 2
  · rcases exists_pairSeq_of_rank_two hRank with ⟨u, v, huv, rfl⟩
    have hd : direction u v ≠ 0 := direction_ne_zero_of_ne huv
    have hEval := congrFun hx (coord (midpoint u v + primitiveC * direction u v))
    rw [pairSpiralMap_of_pairSeq huv, pairSeq_apply_coord] at hEval
    simp [centeredPairSeq, fieldRow, centeredPairSupport] at hEval
    rcases hEval with hleft | hright
    · have hu : u = midpoint u v + direction u v := (midpoint_add_direction u v).symm
      have hleft' : midpoint u v + primitiveC * direction u v =
          midpoint u v + direction u v := hleft.trans hu
      have hcd : primitiveC * direction u v = direction u v := by
        exact add_left_cancel hleft'
      have hc : primitiveC = 1 := by
        apply mul_right_cancel₀ hd
        calc
          primitiveC * direction u v = direction u v := hcd
          _ = (1 : F9) * direction u v := by simp
      exact primitiveC_ne_one hc
    · have hv : v = midpoint u v - direction u v := (midpoint_sub_direction u v).symm
      have hright' : midpoint u v + primitiveC * direction u v =
          midpoint u v - direction u v := hright.trans hv
      have hcd : primitiveC * direction u v = -direction u v := by
        apply add_left_cancel (a := midpoint u v)
        simpa [sub_eq_add_neg] using hright'
      have hc : primitiveC = -1 := by
        apply mul_right_cancel₀ hd
        calc
          primitiveC * direction u v = -direction u v := hcd
          _ = (-1 : F9) * direction u v := by ring
      exact primitiveC_ne_neg_one hc
  · have hx' : x.complement = x := by
      have hCard : ¬ x.lambda.card = 2 := by
        simpa [rank] using hRank
      simpa [pairSpiralMap, rank, hCard] using hx
    exact complement_ne_self (n := 9) x hx'

theorem primitiveC_pow_eight_eq_one : primitiveC ^ 8 = 1 :=
  primitiveC_pow_eight

theorem primitiveC_pow_four_eq_neg_one' : primitiveC ^ 4 = (-1 : F9) :=
  primitiveC_pow_four_eq_neg_one

theorem primitiveC_unit_order_eight :
    orderOf (Units.mk0 primitiveC primitiveC_ne_zero) = 8 := by
  exact primitiveC_unit_order

theorem primitiveC_ne_zero' : primitiveC ≠ 0 :=
  primitiveC_ne_zero

theorem primitiveC_ne_one' : primitiveC ≠ 1 :=
  primitiveC_ne_one

theorem primitiveC_ne_neg_one' : primitiveC ≠ (-1 : F9) :=
  primitiveC_ne_neg_one

theorem centeredPairEndpoints_ne {m d : F9} (hd : d ≠ 0) :
    m + d ≠ m - d := by
  intro h
  have h' : (2 : F9) * d = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h' with h2 | hd0
  · exact two_ne_zero h2
  · exact hd hd0

theorem centeredPairSeq_rightAct (m d : F9) (σ : Equiv.Perm (Fin 9)) :
    (centeredPairSeq m d).rightAct σ =
      pairSeq (pullbackPerm σ (m + d)) (pullbackPerm σ (m - d)) := by
  simpa [centeredPairSeq, centeredPairSupport, pairSeq] using
    pairSeq_rightAct (m + d) (m - d) σ

theorem centeredPairSeq_rightAct_affine
    {σ : Equiv.Perm (Fin 9)} (a : F9ˣ) (b m d : F9)
    (ha : ∀ z : F9, pullbackPerm σ z = (a : F9) * z + b) :
    (centeredPairSeq m d).rightAct σ =
      centeredPairSeq ((a : F9) * m + b) ((a : F9) * d) := by
  rw [centeredPairSeq_rightAct, ha, ha]
  apply fieldSupport_injective
  rw [fieldSupport_pairSeq, fieldSupport_centeredPairSeq]
  ext z
  simp [centeredPairSupport]
  ring_nf

theorem transportAffineSubgroupFin9_le_Sym_pairSpiralMap :
    transportAffineSubgroupFin9 ≤ Sym pairSpiralMap := by
  intro σ hσ
  intro x
  by_cases hRank : rank x = 2
  · rcases exists_pairSeq_of_rank_two hRank with ⟨u, v, huv, rfl⟩
    have hσinv : σ⁻¹ ∈ transportAffineSubgroupFin9 :=
      transportAffineSubgroupFin9.inv_mem hσ
    rcases hσinv with ⟨a, b, ha⟩
    have huv' : pullbackPerm σ u ≠ pullbackPerm σ v :=
      (pullbackPerm σ).injective.ne huv
    rw [pairSeq_rightAct, pairSpiralMap_of_pairSeq huv', pairSpiralMap_of_pairSeq huv,
      centeredPairSeq_rightAct_affine a b (midpoint u v) (primitiveC * direction u v) ha]
    apply fieldSupport_injective
    rw [fieldSupport_centeredPairSeq, fieldSupport_centeredPairSeq]
    have huq : pullbackPerm σ u = (a : F9) * u + b := by
      simpa [pullbackPerm] using ha u
    have hvq : pullbackPerm σ v = (a : F9) * v + b := by
      simpa [pullbackPerm] using ha v
    rw [huq, hvq]
    simp [midpoint_affine, direction_affine, centeredPairSupport]
    ring
  · have hRankEq : rank (x.rightAct σ) = rank x := rank_rightAct x σ
    have hRankσ : ¬ rank (x.rightAct σ) = 2 := by
      intro hxσ
      apply hRank
      rw [← hRankEq]
      exact hxσ
    have hCardσ : ¬ (x.rightAct σ).lambda.card = 2 := by
      simpa [rank] using hRankσ
    have hCard : ¬ x.lambda.card = 2 := by
      simpa [rank] using hRank
    simp [pairSpiralMap, rank, hCardσ, hCard, complement_rightAct]

theorem centeredPairSeq_eq_same_midpoint_iff (m a b : F9) :
    centeredPairSeq m a = centeredPairSeq m b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have hsupp : centeredPairSupport m a = centeredPairSupport m b := by
      simpa [fieldSupport_centeredPairSeq] using congrArg fieldSupport h
    have hmem : m + a ∈ centeredPairSupport m b := by
      have : m + a ∈ centeredPairSupport m a := by simp [centeredPairSupport]
      rw [hsupp] at this
      exact this
    simp [centeredPairSupport] at hmem
    rcases hmem with hab | hab
    · left
      exact hab
    · right
      apply add_left_cancel (a := m)
      simpa [sub_eq_add_neg] using hab
  · rintro (rfl | hab)
    · rfl
    · apply fieldSupport_injective
      ext z
      simp [fieldSupport_centeredPairSeq, centeredPairSupport, hab, sub_eq_add_neg, or_comm]

def pairOrbitUnion (m d : F9) : Finset F9 :=
  (Finset.range 4).biUnion fun i => centeredPairSupport m (primitiveC ^ i * d)

def orbitPointSet (m d : F9) : Finset F9 :=
  (Finset.range 8).image fun i => m + primitiveC ^ i * d

private theorem mem_orbitPointSet_of_nat (m d : F9) {n : ℕ} (hn : n < 8) :
    m + primitiveC ^ n * d ∈ orbitPointSet m d := by
  exact Finset.mem_image.mpr ⟨n, by simpa using hn, rfl⟩

private theorem primitiveUnit_powers_eq_univ :
    Finset.image (fun i => primitiveUnit ^ i) (Finset.range 8) =
      (Finset.univ : Finset F9ˣ) := by
  rw [← primitiveUnit_order]
  exact IsCyclic.image_range_orderOf primitiveUnit_generates

private theorem primitiveUnit_mul_powers_eq_univ (dU : F9ˣ) :
    Finset.image (fun i => primitiveUnit ^ i * dU) (Finset.range 8) =
      (Finset.univ : Finset F9ˣ) := by
  ext u
  constructor
  · intro hu
    simp
  · intro _
    have hmem : u * dU⁻¹ ∈ Finset.image (fun i => primitiveUnit ^ i) (Finset.range 8) := by
      simpa [primitiveUnit_powers_eq_univ]
    rcases Finset.mem_image.mp hmem with ⟨i, hi, hiEq⟩
    exact Finset.mem_image.mpr ⟨i, hi, by
      calc
        primitiveUnit ^ i * dU = (u * dU⁻¹) * dU := by rw [hiEq]
        _ = u := by group⟩

private theorem orbitValues_eq_nonzero (d : F9) (hd : d ≠ 0) :
    Finset.image (fun i => primitiveC ^ i * d) (Finset.range 8) =
      Finset.univ.erase 0 := by
  let dU : F9ˣ := Units.mk0 d hd
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, hiEq⟩
    have hx0 : x ≠ 0 := by
      rw [← hiEq]
      exact mul_ne_zero (pow_ne_zero _ primitiveC_ne_zero) hd
    simpa using hx0
  · intro hx
    have hx0 : x ≠ 0 := by simpa using hx
    have hU : Units.mk0 x hx0 ∈ Finset.image (fun i => primitiveUnit ^ i * dU) (Finset.range 8) := by
      simpa [primitiveUnit_mul_powers_eq_univ dU]
    rcases Finset.mem_image.mp hU with ⟨i, hi, hiEq⟩
    exact Finset.mem_image.mpr ⟨i, hi, by
      simpa [primitiveC, dU] using congrArg (fun u : F9ˣ => (u : F9)) hiEq⟩

theorem orbitPointSet_eq_complement (m d : F9) (hd : d ≠ 0) :
    orbitPointSet m d = Finset.univ.erase m := by
  have hvals := orbitValues_eq_nonzero d hd
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, hiEq⟩
    have hdiff : primitiveC ^ i * d = x - m := by
      linear_combination hiEq
    have hmem0 :
        x - m ∈ Finset.image (fun j => primitiveC ^ j * d) (Finset.range 8) := by
      exact Finset.mem_image.mpr ⟨i, hi, hdiff⟩
    have hneq0 : x - m ≠ 0 := by
      have : x - m ∈ Finset.univ.erase 0 := by simpa [hvals] using hmem0
      simpa using this
    have hxm : x ≠ m := by
      intro hxm
      exact hneq0 (by simpa [hxm])
    simpa using hxm
  · intro hx
    have hneq0 : x - m ≠ 0 := by
      intro hsub
      exact (show x ≠ m from by simpa using hx) (sub_eq_zero.mp hsub)
    have hmem0 :
        x - m ∈ Finset.image (fun j => primitiveC ^ j * d) (Finset.range 8) := by
      have : x - m ∈ Finset.univ.erase 0 := by simpa using hneq0
      simpa [hvals] using this
    rcases Finset.mem_image.mp hmem0 with ⟨i, hi, hiEq⟩
    exact Finset.mem_image.mpr ⟨i, hi, by
      have : m + primitiveC ^ i * d = x := by
        linear_combination hiEq
      exact this⟩

private theorem primitiveC_pow_add_four (i : ℕ) :
    primitiveC ^ (i + 4) = -(primitiveC ^ i) := by
  calc
    primitiveC ^ (i + 4) = primitiveC ^ i * primitiveC ^ 4 := by rw [pow_add]
    _ = primitiveC ^ i * (-1 : F9) := by rw [primitiveC_pow_four_eq_neg_one]
    _ = -(primitiveC ^ i) := by ring

theorem pairOrbitUnion_eq_orbitPointSet (m d : F9) :
    pairOrbitUnion m d = orbitPointSet m d := by
  ext x
  constructor
  · intro hx
    rw [pairOrbitUnion, Finset.mem_biUnion] at hx
    rcases hx with ⟨i, hi, hx⟩
    have hi4 : i < 4 := by simpa using hi
    simp [centeredPairSupport] at hx
    rcases hx with rfl | rfl
    · have hi8 : i < 8 := by omega
      exact mem_orbitPointSet_of_nat m d hi8
    · have hi8 : i + 4 < 8 := by omega
      simpa [primitiveC_pow_add_four, sub_eq_add_neg, mul_assoc] using
        (mem_orbitPointSet_of_nat m d (n := i + 4) hi8)
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < 8 := by simpa using hi
    rcases Nat.lt_or_ge i 4 with hi4 | hi4
    · rw [pairOrbitUnion, Finset.mem_biUnion]
      exact ⟨i, by simpa using hi4, by simp [centeredPairSupport]⟩
    · let j := i - 4
      have hj : j < 4 := by
        dsimp [j]
        omega
      have hij : i = j + 4 := by
        dsimp [j]
        omega
      rw [pairOrbitUnion, Finset.mem_biUnion]
      refine ⟨j, by simpa using hj, ?_⟩
      have hxj : m + primitiveC ^ i * d = m - primitiveC ^ j * d := by
        rw [hij, primitiveC_pow_add_four, sub_eq_add_neg]
        ring
      rw [hxj]
      simp [centeredPairSupport]

theorem pairOrbitUnion_eq_complement (m d : F9) (hd : d ≠ 0) :
    pairOrbitUnion m d = Finset.univ.erase m := by
  rw [pairOrbitUnion_eq_orbitPointSet, orbitPointSet_eq_complement m d hd]

theorem map_erase_eq_erase (q : Equiv.Perm F9) (m : F9) :
    (Finset.univ.erase m).map q.toEmbedding = Finset.univ.erase (q m) := by
  ext x
  simp [Finset.mem_map_equiv, eq_comm]

private theorem centeredPairSeq_step_of_mem_Sym
    {σ : Equiv.Perm (Fin 9)} (hσ : σ ∈ Sym pairSpiralMap)
    {m d m' d' : F9} (hd : d ≠ 0)
    (h0 : (centeredPairSeq m d).rightAct σ = centeredPairSeq m' d') :
    (centeredPairSeq m (primitiveC * d)).rightAct σ =
      centeredPairSeq m' (primitiveC * d') := by
  have hRank' : rank (centeredPairSeq m' d') = 2 := by
    calc
      rank (centeredPairSeq m' d') = rank ((centeredPairSeq m d).rightAct σ) := by rw [h0]
      _ = rank (centeredPairSeq m d) := rank_rightAct _ _
      _ = 2 := centeredPairSeq_rank_two hd
  have hd' : d' ≠ 0 := by
    intro hd0
    have hzeroRank : rank (centeredPairSeq m' 0) = 1 := by
      calc
        rank (centeredPairSeq m' 0) = (fieldSupport (centeredPairSeq m' 0)).card := by
          symm
          exact fieldSupport_card _
        _ = 1 := by simp [centeredPairSeq, centeredPairSupport]
    have : rank (centeredPairSeq m' 0) = 2 := by simpa [hd0] using hRank'
    omega
  have hcov := hσ (centeredPairSeq m d)
  rw [h0, pairSpiralMap_centeredPairSeq hd, pairSpiralMap_centeredPairSeq hd'] at hcov
  exact hcov.symm

theorem pullbackPerm_midpoint_centered_of_mem_Sym
    {σ : Equiv.Perm (Fin 9)} (hσ : σ ∈ Sym pairSpiralMap)
    {m d : F9} (hd : d ≠ 0) :
    pullbackPerm σ m =
      midpoint (pullbackPerm σ (m + d)) (pullbackPerm σ (m - d)) := by
  let q := pullbackPerm σ
  let m' : F9 := midpoint (q (m + d)) (q (m - d))
  let d' : F9 := direction (q (m + d)) (q (m - d))
  have h0 : (centeredPairSeq m d).rightAct σ = centeredPairSeq m' d' := by
    calc
      (centeredPairSeq m d).rightAct σ = pairSeq (q (m + d)) (q (m - d)) := by
        simpa [q] using centeredPairSeq_rightAct m d σ
      _ = centeredPairSeq m' d' := pairSeq_eq_centeredPairSeq _ _
  have hneq' : q (m + d) ≠ q (m - d) := q.injective.ne (centeredPairEndpoints_ne hd)
  have hd' : d' ≠ 0 := by
    dsimp [d']
    exact direction_ne_zero_of_ne hneq'
  have hpow :
      ∀ i < 4,
        (centeredPairSeq m (primitiveC ^ i * d)).rightAct σ =
          centeredPairSeq m' (primitiveC ^ i * d') := by
    intro i hi
    induction i with
    | zero =>
        simpa using h0
    | succ i ih =>
        have hi' : i < 4 := Nat.lt_of_succ_lt hi
        have hdi : primitiveC ^ i * d ≠ 0 := mul_ne_zero (pow_ne_zero _ primitiveC_ne_zero) hd
        have hstep := centeredPairSeq_step_of_mem_Sym (σ := σ) hσ
          (m := m) (d := primitiveC ^ i * d) (m' := m') (d' := primitiveC ^ i * d') hdi (ih hi')
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hstep
  have hsPow (i : ℕ) (hi : i < 4) :
      (centeredPairSupport m (primitiveC ^ i * d)).map q.toEmbedding =
        centeredPairSupport m' (primitiveC ^ i * d') := by
    simpa [q, fieldSupport_rightAct] using congrArg fieldSupport (hpow i hi)
  have horbit :
      (pairOrbitUnion m d).map q.toEmbedding = pairOrbitUnion m' d' := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      rw [pairOrbitUnion, Finset.mem_biUnion] at hy ⊢
      rcases hy with ⟨i, hi, hyi⟩
      have hi4 : i < 4 := by simpa using hi
      refine ⟨i, hi, ?_⟩
      have hyMap : q y ∈ (centeredPairSupport m (primitiveC ^ i * d)).map q.toEmbedding := by
        exact Finset.mem_map.mpr ⟨y, hyi, rfl⟩
      rwa [hsPow i hi4] at hyMap
    · intro hx
      rw [pairOrbitUnion, Finset.mem_biUnion] at hx
      rcases hx with ⟨i, hi, hxi⟩
      have hi4 : i < 4 := by simpa using hi
      have hxMap : x ∈ (centeredPairSupport m (primitiveC ^ i * d)).map q.toEmbedding := by
        rwa [hsPow i hi4]
      rcases Finset.mem_map.mp hxMap with ⟨y, hy, hyx⟩
      exact Finset.mem_map.mpr ⟨y, by
        rw [pairOrbitUnion, Finset.mem_biUnion]
        exact ⟨i, hi, hy⟩, hyx⟩
  have herase :
      Finset.univ.erase (q m) = Finset.univ.erase m' := by
    calc
      Finset.univ.erase (q m) = (Finset.univ.erase m).map q.toEmbedding := by
        symm
        exact map_erase_eq_erase q m
      _ = (pairOrbitUnion m d).map q.toEmbedding := by
        rw [pairOrbitUnion_eq_complement m d hd]
      _ = pairOrbitUnion m' d' := horbit
      _ = Finset.univ.erase m' := pairOrbitUnion_eq_complement m' d' hd'
  by_contra hneq
  have hneq' : q m ≠ m' := by simpa [q, m'] using hneq
  have hmem : q m ∈ Finset.univ.erase m' := by
    simp [hneq']
  have : q m ∈ Finset.univ.erase (q m) := by
    simpa [herase] using hmem
  simp at this

theorem pullbackPerm_midpoint_preserving_of_mem_Sym
    {σ : Equiv.Perm (Fin 9)} (hσ : σ ∈ Sym pairSpiralMap)
    (u v : F9) :
    pullbackPerm σ (midpoint u v) =
      midpoint (pullbackPerm σ u) (pullbackPerm σ v) := by
  by_cases huv : u = v
  · subst huv
    simp [midpoint_self]
  · let m := midpoint u v
    let d := direction u v
    have hd : d ≠ 0 := direction_ne_zero_of_ne huv
    have hmid := pullbackPerm_midpoint_centered_of_mem_Sym
      (σ := σ) hσ (m := m) (d := d) hd
    simpa [m, d, midpoint_add_direction, midpoint_sub_direction] using hmid

private def baseCoordMap (p : ZMod 3 × ZMod 3) : F9 :=
  algebraMap (ZMod 3) F9 p.1 + algebraMap (ZMod 3) F9 p.2 * primitiveC

private theorem baseCoordMap_injective :
    Function.Injective baseCoordMap := by
  intro p q hpq
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  by_cases hb : b = b'
  · subst hb
    have ha : a = a' := by
      apply (algebraMap (ZMod 3) F9).injective
      simpa [baseCoordMap] using hpq
    subst ha
    rfl
  · exfalso
    have hEq0 :
        algebraMap (ZMod 3) F9 a + algebraMap (ZMod 3) F9 b * primitiveC =
          algebraMap (ZMod 3) F9 a' + algebraMap (ZMod 3) F9 b' * primitiveC := by
      simpa [baseCoordMap] using hpq
    have hEq' :
        ((algebraMap (ZMod 3) F9) b - (algebraMap (ZMod 3) F9) b') * primitiveC =
          (algebraMap (ZMod 3) F9) a' - (algebraMap (ZMod 3) F9) a := by
      linear_combination hEq0
    have hEq :
        algebraMap (ZMod 3) F9 (b - b') * primitiveC =
          algebraMap (ZMod 3) F9 (a' - a) := by
      simpa using hEq'
    have hbsub : b - b' ≠ 0 := sub_ne_zero.mpr hb
    have hbF : algebraMap (ZMod 3) F9 (b - b') ≠ 0 := by
      exact (map_ne_zero_iff (algebraMap (ZMod 3) F9) (RingHom.injective _)).2 hbsub
    have hcEq : primitiveC = algebraMap (ZMod 3) F9 ((a' - a) / (b - b')) := by
      rw [map_div₀, eq_div_iff hbF]
      simpa [mul_comm] using hEq
    exact primitiveC_ne_baseField ((a' - a) / (b - b')) hcEq

private theorem baseCoordMap_bijective :
    Function.Bijective baseCoordMap := by
  refine (Fintype.bijective_iff_injective_and_card baseCoordMap).mpr ?_
  refine ⟨baseCoordMap_injective, ?_⟩
  simp [Fintype.card_prod, ZMod.card, card_F9]

private theorem exists_base_coords (z : F9) :
    ∃ a b : ZMod 3,
      z = algebraMap (ZMod 3) F9 a + algebraMap (ZMod 3) F9 b * primitiveC := by
  rcases baseCoordMap_bijective.surjective z with ⟨⟨a, b⟩, hab⟩
  exact ⟨a, b, hab.symm⟩

theorem primitiveC_sq_has_nontrivial_linear_part :
    ∃ a b : ZMod 3,
      b ≠ 0 ∧
        primitiveC ^ 2 =
          algebraMap (ZMod 3) F9 a + algebraMap (ZMod 3) F9 b * primitiveC := by
  rcases exists_base_coords (primitiveC ^ 2) with ⟨a, b, hab⟩
  refine ⟨a, b, ?_, hab⟩
  intro hb0
  have hc2 : primitiveC ^ 2 = algebraMap (ZMod 3) F9 a := by
    simpa [hb0] using hab
  exact primitiveC_sq_ne_baseField a hc2

theorem Sym_pairSpiralMap_le_transportAffineSubgroupFin9 :
    Sym pairSpiralMap ≤ transportAffineSubgroupFin9 := by
  intro σ hσ
  let q : Equiv.Perm F9 := pullbackPerm σ
  let b : F9 := q 0
  let g : F9 → F9 := fun z => q z - b
  have hq : ∀ z : F9, q z = g z + b := by
    intro z
    simp [q, g, b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hg0 : g 0 = 0 := by
    simp [g, b]
  have hmidq :
      ∀ u v : F9, q (midpoint u v) = midpoint (q u) (q v) := by
    intro u v
    simpa [q] using pullbackPerm_midpoint_preserving_of_mem_Sym (σ := σ) hσ u v
  have hmidg : ∀ u v : F9, g (midpoint u v) = midpoint (g u) (g v) := by
    intro u v
    calc
      g (midpoint u v) = q (midpoint u v) - b := by rfl
      _ = midpoint (q u) (q v) - b := by rw [hmidq u v]
      _ = midpoint (g u) (g v) := by
        dsimp [g, b]
        rw [midpoint_sub_same]
  have hadd : ∀ u v : F9, g (u + v) = g u + g v := by
    intro u v
    have hmid0 : midpoint 0 (u + v) = midpoint u v := by
      simp [midpoint]
    have hm :
        midpoint (g 0) (g (u + v)) = midpoint (g u) (g v) := by
      calc
        midpoint (g 0) (g (u + v)) = g (midpoint 0 (u + v)) := (hmidg 0 (u + v)).symm
        _ = g (midpoint u v) := by rw [hmid0]
        _ = midpoint (g u) (g v) := hmidg u v
    have h2 := congrArg (fun t => (2 : F9) * t) hm
    simpa [hg0, two_mul_midpoint, add_assoc, add_left_comm, add_comm] using h2
  let gHom : F9 →+ F9 :=
    { toFun := g
      map_zero' := hg0
      map_add' := hadd }
  have hg_smul (a : ZMod 3) (z : F9) :
      g (a • z) = a • g z := by
    exact ZMod.map_smul gHom a z
  have hg_smul_mul (a : ZMod 3) (z : F9) :
      g (algebraMap (ZMod 3) F9 a * z) =
        algebraMap (ZMod 3) F9 a * g z := by
    simpa [Algebra.smul_def] using hg_smul a z
  have hg_base (a : ZMod 3) :
      g (algebraMap (ZMod 3) F9 a) = algebraMap (ZMod 3) F9 a * g 1 := by
    simpa using hg_smul_mul a (1 : F9)
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply q.injective
    have hxy' := congrArg (fun t => t + b) hxy
    simpa [g, b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hxy'
  have hg_nonzero {w : F9} (hw : w ≠ 0) : g w ≠ 0 := by
    intro hw0
    exact hw (hg_inj (by simpa [hg0] using hw0))
  have hact0 (w : F9) : (centeredPairSeq 0 w).rightAct σ = centeredPairSeq b (g w) := by
    calc
      (centeredPairSeq 0 w).rightAct σ = pairSeq (q w) (q (-w)) := by
        simpa [centeredPairSeq, centeredPairSupport, pairSeq, q, sub_eq_add_neg] using
          centeredPairSeq_rightAct 0 w σ
      _ = centeredPairSeq b (g w) := by
        have hsum : g (-w) + g w = 0 := by
          calc
            g (-w) + g w = g (-w + w) := by
              symm
              exact gHom.map_add (-w) w
            _ = 0 := by simp [hg0]
        have hgneg : g (-w) = -g w := by
          exact eq_neg_iff_add_eq_zero.mpr hsum
        apply fieldSupport_injective
        rw [fieldSupport_pairSeq, fieldSupport_centeredPairSeq]
        simp [centeredPairSupport, hq, hgneg, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hsign (w : F9) :
      g (primitiveC * w) = primitiveC * g w ∨
        g (primitiveC * w) = -primitiveC * g w := by
    by_cases hw : w = 0
    · subst w
      left
      simp [hg0]
    · have hbase : (centeredPairSeq 0 w).rightAct σ = centeredPairSeq b (g w) :=
        hact0 w
      have hstep :
          (centeredPairSeq 0 (primitiveC * w)).rightAct σ =
            centeredPairSeq b (primitiveC * g w) :=
        centeredPairSeq_step_of_mem_Sym (σ := σ) hσ
          (m := 0) (d := w) (m' := b) (d' := g w) hw hbase
      have hcv : (centeredPairSeq 0 (primitiveC * w)).rightAct σ =
          centeredPairSeq b (g (primitiveC * w)) := hact0 (primitiveC * w)
      have heq :
          centeredPairSeq b (g (primitiveC * w)) =
            centeredPairSeq b (primitiveC * g w) := hcv.symm.trans hstep
      rcases (centeredPairSeq_eq_same_midpoint_iff b _ _).1 heq with h | h
      · exact Or.inl h
      · exact Or.inr <| by
          calc
            g (primitiveC * w) = -(primitiveC * g w) := h
            _ = -primitiveC * g w := by ring
  have plus_minus_contra {x y : F9} (hx : x ≠ 0) (hy : y ≠ 0)
      (hplus : g (primitiveC * x) = primitiveC * g x)
      (hminus : g (primitiveC * y) = -primitiveC * g y) :
      False := by
    rcases hsign (x + y) with hsum | hsum
    · have hEq : (2 : F9) * (primitiveC * g y) = 0 := by
        have hsum' : g (primitiveC * (x + y)) = primitiveC * g x + primitiveC * g y := by
          rw [hsum, show g (x + y) = g x + g y by exact gHom.map_add x y, mul_add]
        have hxy' : g (primitiveC * x + primitiveC * y) = primitiveC * g x - primitiveC * g y := by
          rw [show g (primitiveC * x + primitiveC * y) =
              g (primitiveC * x) + g (primitiveC * y) by
                exact gHom.map_add (primitiveC * x) (primitiveC * y)]
          rw [hplus, hminus]
          ring
        have hmain :
            primitiveC * g x + primitiveC * g y = primitiveC * g x - primitiveC * g y := by
          calc
            primitiveC * g x + primitiveC * g y = g (primitiveC * (x + y)) := hsum'.symm
            _ = g (primitiveC * x + primitiveC * y) := by rw [mul_add]
            _ = primitiveC * g x - primitiveC * g y := hxy'
        calc
          (2 : F9) * (primitiveC * g y) =
              (primitiveC * g x + primitiveC * g y) -
                (primitiveC * g x - primitiveC * g y) := by ring
          _ = 0 := by exact sub_eq_zero.mpr hmain
      rcases mul_eq_zero.mp hEq with h2 | hcy
      · exact two_ne_zero h2
      · rcases mul_eq_zero.mp hcy with hc | hgy
        · exact primitiveC_ne_zero hc
        · exact hg_nonzero hy hgy
    · have hEq : (2 : F9) * (primitiveC * g x) = 0 := by
        have hsum' : g (primitiveC * (x + y)) = -(primitiveC * g x + primitiveC * g y) := by
          rw [hsum, show g (x + y) = g x + g y by exact gHom.map_add x y, mul_add]
          ring
        have hxy' : g (primitiveC * x + primitiveC * y) = primitiveC * g x - primitiveC * g y := by
          rw [show g (primitiveC * x + primitiveC * y) =
              g (primitiveC * x) + g (primitiveC * y) by
                exact gHom.map_add (primitiveC * x) (primitiveC * y)]
          rw [hplus, hminus]
          ring
        have hmain :
            primitiveC * g x - primitiveC * g y = -(primitiveC * g x + primitiveC * g y) := by
          calc
            primitiveC * g x - primitiveC * g y = g (primitiveC * x + primitiveC * y) := hxy'.symm
            _ = g (primitiveC * (x + y)) := by rw [mul_add]
            _ = -(primitiveC * g x + primitiveC * g y) := hsum'
        calc
          (2 : F9) * (primitiveC * g x) =
              (primitiveC * g x - primitiveC * g y) -
                (-(primitiveC * g x + primitiveC * g y)) := by ring
          _ = 0 := by exact sub_eq_zero.mpr hmain
      rcases mul_eq_zero.mp hEq with h2 | hcx
      · exact two_ne_zero h2
      · rcases mul_eq_zero.mp hcx with hc | hgx
        · exact primitiveC_ne_zero hc
        · exact hg_nonzero hx hgx
  have hcomm_all : ∀ w : F9, g (primitiveC * w) = primitiveC * g w := by
    have h1cases : g primitiveC = primitiveC * g 1 ∨
        g primitiveC = -primitiveC * g 1 := by
      simpa [mul_one] using hsign (1 : F9)
    rcases h1cases with hplus1 | hminus1
    · intro w
      by_cases hw : w = 0
      · subst w
        simp [hg0]
      · rcases hsign w with hplus | hminus
        · exact hplus
        · have hplus1' : g (primitiveC * 1) = primitiveC * g 1 := by simpa [mul_one] using hplus1
          exact False.elim (plus_minus_contra one_ne_zero_F9 hw hplus1' hminus)
    · exfalso
      have hallminus : ∀ w : F9, w ≠ 0 → g (primitiveC * w) = -primitiveC * g w := by
        intro w hw
        rcases hsign w with hplus | hminus
        · have hminus1' : g (primitiveC * 1) = -primitiveC * g 1 := by simpa [mul_one] using hminus1
          exact False.elim (plus_minus_contra hw one_ne_zero_F9 hplus hminus1')
        · exact hminus
      have hg1_nonzero : g 1 ≠ 0 := hg_nonzero one_ne_zero_F9
      rcases primitiveC_sq_has_nontrivial_linear_part with ⟨a, c0, hc0, hcoord⟩
      have hc0F : (algebraMap (ZMod 3) F9 c0) ≠ 0 := by
        exact (map_ne_zero_iff (algebraMap (ZMod 3) F9) (RingHom.injective _)).2 hc0
      have hgc : g primitiveC = -primitiveC * g 1 := hminus1
      have hgc2mul : g (primitiveC ^ 2) = primitiveC ^ 2 * g 1 := by
        calc
          g (primitiveC ^ 2) = g (primitiveC * primitiveC) := by ring
          _ = -primitiveC * g primitiveC := by simpa using hallminus primitiveC primitiveC_ne_zero
          _ = -primitiveC * (-primitiveC * g 1) := by rw [hgc]
          _ = primitiveC ^ 2 * g 1 := by ring
      have hgc2lin : g (primitiveC ^ 2) =
          (algebraMap (ZMod 3) F9 a) * g 1 +
            (algebraMap (ZMod 3) F9 c0) * g primitiveC := by
        calc
          g (primitiveC ^ 2) =
              g (algebraMap (ZMod 3) F9 a + algebraMap (ZMod 3) F9 c0 * primitiveC) := by
                rw [hcoord]
          _ = g (algebraMap (ZMod 3) F9 a) +
                g (algebraMap (ZMod 3) F9 c0 * primitiveC) := by
                exact gHom.map_add _ _
          _ = (algebraMap (ZMod 3) F9 a) * g 1 +
                (algebraMap (ZMod 3) F9 c0) * g primitiveC := by
                rw [hg_base a, hg_smul_mul c0 primitiveC]
      have hEq :
          ((algebraMap (ZMod 3) F9 a) + (algebraMap (ZMod 3) F9 c0) * primitiveC) * g 1 =
            (algebraMap (ZMod 3) F9 a) * g 1 +
              (algebraMap (ZMod 3) F9 c0) * (-primitiveC * g 1) := by
        calc
          ((algebraMap (ZMod 3) F9 a) + (algebraMap (ZMod 3) F9 c0) * primitiveC) * g 1 =
              primitiveC ^ 2 * g 1 := by rw [hcoord]
          _ = g (primitiveC ^ 2) := hgc2mul.symm
          _ = (algebraMap (ZMod 3) F9 a) * g 1 +
                (algebraMap (ZMod 3) F9 c0) * g primitiveC := hgc2lin
          _ = (algebraMap (ZMod 3) F9 a) * g 1 +
                (algebraMap (ZMod 3) F9 c0) * (-primitiveC * g 1) := by rw [hgc]
      have hTwo : (2 : F9) * ((algebraMap (ZMod 3) F9 c0) * primitiveC * g 1) = 0 := by
        linear_combination hEq
      rcases mul_eq_zero.mp hTwo with h2 | hrest
      · exact two_ne_zero h2
      · rcases mul_eq_zero.mp hrest with hcp | hg1
        · rcases mul_eq_zero.mp hcp with hcF | hc
          · exact hc0F hcF
          · exact primitiveC_ne_zero hc
        · exact hg1_nonzero hg1
  have hgc : g primitiveC = primitiveC * g 1 := by
    simpa [mul_one] using hcomm_all (1 : F9)
  have hg_scalar : ∀ z : F9, g z = z * g 1 := by
    intro z
    rcases exists_base_coords z with ⟨a, c0, hz⟩
    calc
      g z = g (algebraMap (ZMod 3) F9 a + algebraMap (ZMod 3) F9 c0 * primitiveC) := by rw [hz]
      _ = g (algebraMap (ZMod 3) F9 a) + g (algebraMap (ZMod 3) F9 c0 * primitiveC) := by
            exact gHom.map_add _ _
      _ = (algebraMap (ZMod 3) F9 a) * g 1 +
            (algebraMap (ZMod 3) F9 c0) * g primitiveC := by
            rw [hg_base a, hg_smul_mul c0 primitiveC]
      _ = (algebraMap (ZMod 3) F9 a) * g 1 +
            (algebraMap (ZMod 3) F9 c0) * (primitiveC * g 1) := by rw [hgc]
      _ = z * g 1 := by
            rw [hz]
            ring
  have hg1_nonzero : g 1 ≠ 0 := hg_nonzero one_ne_zero_F9
  let u : F9ˣ := Units.mk0 (g 1) hg1_nonzero
  have hσinv : σ⁻¹ ∈ transportAffineSubgroupFin9 := by
    change toF9Perm σ⁻¹ ∈ affineSubgroupF9
    refine ⟨u, q 0, ?_⟩
    intro z
    calc
      toF9Perm σ⁻¹ z = q z := rfl
      _ = g z + b := hq z
      _ = z * g 1 + b := by rw [hg_scalar z]
      _ = (u : F9) * z + b := by
            simp [u, mul_comm]
  simpa using transportAffineSubgroupFin9.inv_mem hσinv

theorem Sym_pairSpiralMap_eq_transportAffineSubgroupFin9 :
    Sym pairSpiralMap = transportAffineSubgroupFin9 := by
  exact le_antisymm Sym_pairSpiralMap_le_transportAffineSubgroupFin9
    transportAffineSubgroupFin9_le_Sym_pairSpiralMap

theorem Sym_pairSpiralMap_eq_AGL19Natural :
    Sym pairSpiralMap = AGL19Natural :=
  Sym_pairSpiralMap_eq_transportAffineSubgroupFin9

end

end AGL19PairSpiral

open AGL19PairSpiral

noncomputable abbrev transportAffineSubgroupFin9 :
    Subgroup (Equiv.Perm (Fin 9)) :=
  AGL19PairSpiral.transportAffineSubgroupFin9

noncomputable abbrev AGL19Natural :
    Subgroup (Equiv.Perm (Fin 9)) :=
  AGL19PairSpiral.AGL19Natural

noncomputable abbrev pairSpiralMap : BoolSeq 9 → BoolSeq 9 :=
  AGL19PairSpiral.pairSpiralMap

theorem pairSpiralMap_fixedPointFree :
    FixedPointFree pairSpiralMap :=
  AGL19PairSpiral.pairSpiralMap_fixedPointFree

theorem Sym_pairSpiralMap_eq_transportAffineSubgroupFin9 :
    Sym pairSpiralMap = transportAffineSubgroupFin9 :=
  AGL19PairSpiral.Sym_pairSpiralMap_eq_transportAffineSubgroupFin9

theorem Sym_pairSpiralMap_eq_AGL19Natural :
    Sym pairSpiralMap = AGL19Natural :=
  AGL19PairSpiral.Sym_pairSpiralMap_eq_AGL19Natural

theorem canonicalAGL19_FPFRepresentable :
    FPFRepresentable AGL19Natural := by
  refine ⟨pairSpiralMap, Sym_pairSpiralMap_eq_AGL19Natural, pairSpiralMap_fixedPointFree⟩

end PermGroupBoolean.Q2fpf

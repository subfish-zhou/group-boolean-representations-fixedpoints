import PermGroupBoolean.Q2fpf.LowerShadowStorage
import PermGroupBoolean.Q2nono.BridgesLayer5D_DirectOrbitalWitnesses
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open PermGroupBoolean
open scoped BigOperators

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

namespace AGL5PairSpiral

abbrev F5 := ZMod 5
abbrev point : Fin 5 ≃ F5 := Q2nono.finZModEquiv 5
abbrev coord : F5 ≃ Fin 5 := point.symm

@[simp] theorem point_coord (z : F5) : point (coord z) = z := by
  simp [point, coord]

@[simp] theorem coord_point (i : Fin 5) : coord (point i) = i := by
  simp [point, coord]

/-- A Boolean pair on `ZMod 5`, viewed on the production carrier `Fin 5`. -/
def pairSeq (u v : F5) : BoolSeq 5 :=
  fun i => decide (point i = u ∨ point i = v)

@[simp] theorem pairSeq_apply (u v : F5) (i : Fin 5) :
    pairSeq u v i = decide (point i = u ∨ point i = v) := rfl

@[simp] theorem pairSeq_apply_coord (u v z : F5) :
    pairSeq u v (coord z) = decide (z = u ∨ z = v) := by
  simp [pairSeq]

@[simp] theorem lambda_pairSeq (u v : F5) :
    (pairSeq u v).lambda = {coord u, coord v} := by
  ext i
  constructor
  · intro hi
    have hmem : point i = u ∨ point i = v := by
      simpa [BoolSeq.mem_lambda, pairSeq] using hi
    have hi' : i = coord u ∨ i = coord v := by
      rcases hmem with h | h
      · exact Or.inl (by simpa [coord] using congrArg coord h)
      · exact Or.inr (by simpa [coord] using congrArg coord h)
    simpa using hi'
  · intro hi
    have hi' : i = coord u ∨ i = coord v := by simpa using hi
    apply (BoolSeq.mem_lambda (pairSeq u v) i).2
    rcases hi' with h | h
    · simpa [pairSeq, h] using show point (coord u) = u ∨ point (coord u) = v from
        Or.inl (point_coord u)
    · simpa [pairSeq, h] using show point (coord v) = u ∨ point (coord v) = v from
        Or.inr (point_coord v)

theorem rank_pairSeq_of_ne {u v : F5} (huv : u ≠ v) :
    rank (pairSeq u v) = 2 := by
  simp [rank, lambda_pairSeq, huv]

theorem exists_pairSeq_of_rank_two {x : BoolSeq 5} (hx : rank x = 2) :
    ∃ u v : F5, u ≠ v ∧ x = pairSeq u v := by
  have hx' : x.lambda.card = 2 := by simpa [rank] using hx
  rcases (Finset.card_eq_two.mp hx') with ⟨i, j, hij, hcard⟩
  refine ⟨point i, point j, ?_, ?_⟩
  · intro h
    exact hij (by simpa using congrArg coord h)
  · apply BoolSeq.ext_lambda
    simpa [lambda_pairSeq, hcard]

/-- Canonical midpoint on `ZMod 5`: `(u + v) / 2 = 3 * (u + v)`. -/
def midpoint (u v : F5) : F5 :=
  (3 : F5) * (u + v)

@[simp] theorem two_mul_midpoint (u v : F5) :
    (2 : F5) * midpoint u v = u + v := by
  have h23 : (2 : F5) * (3 : F5) = 1 := by decide
  calc
    (2 : F5) * midpoint u v = ((2 : F5) * (3 : F5)) * (u + v) := by
      simp [midpoint, mul_assoc]
    _ = u + v := by simp [h23]

theorem midpoint_ne_left {u v : F5} (huv : u ≠ v) :
    midpoint u v ≠ u := by
  intro h
  have h2 : u + v = (2 : F5) * u := by
    calc
      u + v = (2 : F5) * midpoint u v := (two_mul_midpoint u v).symm
      _ = (2 : F5) * u := by rw [h]
  have : v = u := by
    calc
      v = (u + v) - u := by ring
      _ = (2 : F5) * u - u := by rw [h2]
      _ = u := by ring
  exact huv this.symm

theorem midpoint_ne_right {u v : F5} (huv : u ≠ v) :
    midpoint u v ≠ v := by
  intro h
  have : midpoint v u = v := by simpa [midpoint, add_comm] using h
  exact midpoint_ne_left (u := v) (v := u) (by simpa using huv.symm) this

@[simp] theorem midpoint_self (u : F5) : midpoint u u = u := by
  have h6 : (6 : F5) = 1 := by decide
  calc
    midpoint u u = (6 : F5) * u := by
      simp [midpoint]
      ring
    _ = u := by rw [h6, one_mul]

theorem midpoint_affine (a b u v : F5) :
    midpoint (a * u + b) (a * v + b) = a * midpoint u v + b := by
  have h6 : (6 : F5) = 1 := by decide
  calc
    midpoint (a * u + b) (a * v + b) = a * midpoint u v + (6 : F5) * b := by
      simp [midpoint, mul_add, add_mul, mul_assoc]
      ring
    _ = a * midpoint u v + b := by rw [h6, one_mul]

theorem midpoint_sub_same (x y c : F5) :
    midpoint (x - c) (y - c) = midpoint x y - c := by
  have h6 : (6 : F5) = 1 := by decide
  calc
    midpoint (x - c) (y - c) = midpoint x y - (6 : F5) * c := by
      simp [midpoint, sub_eq_add_neg]
      ring
    _ = midpoint x y - c := by rw [h6, one_mul]

@[simp] theorem midpoint_zero_two : midpoint (0 : F5) 2 = 1 := by decide
@[simp] theorem midpoint_one_three : midpoint (1 : F5) 3 = 2 := by decide
@[simp] theorem midpoint_two_four : midpoint (2 : F5) 4 = 3 := by decide
@[simp] theorem midpoint_one_four : midpoint (1 : F5) 4 = 0 := by decide

/-- Transport a production permutation on `Fin 5` to the canonical `ZMod 5` carrier. -/
def toZModPerm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm F5 :=
  point.symm.trans (σ.trans point)

@[simp] theorem toZModPerm_apply (σ : Equiv.Perm (Fin 5)) (z : F5) :
    toZModPerm σ z = point (σ (coord z)) := by
  rfl

@[simp] theorem toZModPerm_mul (σ τ : Equiv.Perm (Fin 5)) :
    toZModPerm (σ * τ) = toZModPerm σ * toZModPerm τ := by
  ext z
  rfl

@[simp] theorem toZModPerm_one :
    toZModPerm (1 : Equiv.Perm (Fin 5)) = 1 := by
  ext z
  rfl

@[simp] theorem toZModPerm_inv (σ : Equiv.Perm (Fin 5)) :
    toZModPerm σ⁻¹ = (toZModPerm σ)⁻¹ := by
  ext z
  simp [toZModPerm]

@[simp] theorem coord_toZModPerm_inv_apply (σ : Equiv.Perm (Fin 5)) (z : F5) :
    coord (toZModPerm σ⁻¹ z) = σ⁻¹ (coord z) := by
  simp [toZModPerm]

/-- The canonical affine subgroup on the literal carrier `ZMod 5`. -/
def affineSubgroupZMod5 : Subgroup (Equiv.Perm F5) where
  carrier := {τ | ∃ a : F5ˣ, ∃ b : F5, ∀ z : F5, τ z = (a : F5) * z + b}
  one_mem' := by
    refine ⟨1, 0, ?_⟩
    intro z
    simp
  mul_mem' := by
    intro σ τ hσ hτ
    rcases hσ with ⟨a, b, ha⟩
    rcases hτ with ⟨c, d, hc⟩
    refine ⟨a * c, (a : F5) * d + b, ?_⟩
    intro z
    simp [ha, hc, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
  inv_mem' := by
    intro σ hσ
    rcases hσ with ⟨a, b, ha⟩
    refine ⟨a⁻¹, -((↑a⁻¹ : F5) * b), ?_⟩
    intro z
    have hz := congrArg (fun t => (↑a⁻¹ : F5) * (t - b)) (ha (σ⁻¹ z))
    simp [sub_eq_add_neg, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm] at hz
    simpa using hz.symm

/-- Transport the canonical `ZMod 5` affine subgroup back to the production carrier `Fin 5`. -/
def transportAffineSubgroupFin5 : Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {σ | toZModPerm σ ∈ affineSubgroupZMod5}
  one_mem' := by simpa using (affineSubgroupZMod5.one_mem)
  mul_mem' := by
    intro σ τ hσ hτ
    simpa [toZModPerm_mul] using (affineSubgroupZMod5.mul_mem hσ hτ)
  inv_mem' := by
    intro σ hσ
    simpa [toZModPerm_inv] using (affineSubgroupZMod5.inv_mem hσ)

@[simp] theorem toZModPerm_affineFinPerm (a : F5ˣ) (b : F5) :
    toZModPerm (Q2nono.affineFinPerm 5 a b) = Q2nono.affineZModPerm 5 a b := by
  ext z
  simp [toZModPerm, Q2nono.affineFinPerm, Q2nono.affineZModPerm]

theorem transportAffineSubgroupFin5_eq_productionAGL1 :
    transportAffineSubgroupFin5 = Q2nono.AGL1 5 := by
  ext σ
  constructor
  · intro hσ
    rcases hσ with ⟨a, b, hτ⟩
    change σ ∈ Q2nono.AGL1_finset 5
    unfold Q2nono.AGL1_finset
    rw [Finset.mem_image]
    refine ⟨(a, b), by simp, ?_⟩
    ext i
    have hσi : point (σ i) = (a : F5) * point i + b := by
      simpa [toZModPerm_apply] using hτ (point i)
    have hAffine : point (Q2nono.affineFinPerm 5 a b i) = (a : F5) * point i + b := by
      simp [Q2nono.affineFinPerm, Q2nono.affineZModPerm, Q2nono.finZModEquiv]
    have hfin : Q2nono.affineFinPerm 5 a b i = σ i := by
      exact point.injective (hAffine.trans hσi.symm)
    exact congrArg Fin.val hfin
  · intro hσ
    change σ ∈ Q2nono.AGL1_finset 5 at hσ
    unfold Q2nono.AGL1_finset at hσ
    rw [Finset.mem_image] at hσ
    rcases hσ with ⟨⟨a, b⟩, -, rfl⟩
    refine ⟨a, b, ?_⟩
    intro z
    have hz := congrArg (fun τ : Equiv.Perm F5 => τ z) (toZModPerm_affineFinPerm a b)
    simpa using hz

@[simp] theorem pairSeq_self_left (u v : F5) :
    pairSeq u v (coord u) = true := by
  simp [pairSeq]

@[simp] theorem pairSeq_self_right (u v : F5) :
    pairSeq u v (coord v) = true := by
  simp [pairSeq]

@[simp] theorem pairSeq_midpoint_false {u v : F5} (huv : u ≠ v) :
    pairSeq u v (coord (midpoint u v)) = false := by
  simp [pairSeq, midpoint_ne_left huv, midpoint_ne_right huv]

theorem complement_pairSeq_midpoint_true {u v : F5} (huv : u ≠ v) :
    (pairSeq u v).complement (coord (midpoint u v)) = true := by
  simp [BoolSeq.complement, pairSeq, midpoint_ne_left huv, midpoint_ne_right huv]

theorem complement_pairSeq_endpoint_false (u v : F5) :
    (pairSeq u v).complement (coord u) = false := by
  simp [BoolSeq.complement]

/-- Midpoint recovered from the support-sum of a rank-2 Boolean pair. -/
def pairSupportMidpoint (x : BoolSeq 5) : F5 :=
  (3 : F5) * x.lambda.sum point

theorem pairSupportMidpoint_pairSeq_of_ne {u v : F5} (huv : u ≠ v) :
    pairSupportMidpoint (pairSeq u v) = midpoint u v := by
  rw [pairSupportMidpoint, lambda_pairSeq]
  simp [huv, midpoint, add_comm, add_left_comm, add_assoc]

/-- The total Boolean map: rank `2` uses the pair spiral payload, every other source uses
Boolean complement. -/
def pairSpiralMap (x : BoolSeq 5) : BoolSeq 5 :=
  if h : rank x = 2 then
    eraseBit x.complement (coord (pairSupportMidpoint x))
  else
    x.complement

theorem pairSpiralMap_of_pairSeq {u v : F5} (huv : u ≠ v) :
    pairSpiralMap (pairSeq u v) =
      eraseBit (pairSeq u v).complement (coord (midpoint u v)) := by
  have hRank : rank (pairSeq u v) = 2 := rank_pairSeq_of_ne huv
  have hCard : ({coord u, coord v} : Finset (Fin 5)).card = 2 := by
    simpa [rank, lambda_pairSeq] using hRank
  ext i
  simp [pairSpiralMap, rank, lambda_pairSeq, hCard,
    pairSupportMidpoint_pairSeq_of_ne huv]

theorem pairSpiralMap_fixedPointFree :
    FixedPointFree pairSpiralMap := by
  intro x hx
  by_cases hRank : rank x = 2
  · rcases exists_pairSeq_of_rank_two hRank with ⟨u, v, huv, rfl⟩
    have hcoord : coord u ≠ coord (midpoint u v) := by
      intro h
      exact midpoint_ne_left huv (coord.injective h.symm)
    have hEval := congrFun hx (coord u)
    rw [pairSpiralMap_of_pairSeq huv, eraseBit_apply_ne _ hcoord,
      complement_pairSeq_endpoint_false] at hEval
    simp at hEval
  · have hx' : x.complement = x := by
      have hRank' : ¬ x.lambda.card = 2 := by simpa [rank] using hRank
      simpa [pairSpiralMap, rank, hRank'] using hx
    exact complement_ne_self (n := 5) x hx'

theorem pairSeq_rightAct (u v : F5) (σ : Equiv.Perm (Fin 5)) :
    (pairSeq u v).rightAct σ = pairSeq (toZModPerm σ⁻¹ u) (toZModPerm σ⁻¹ v) := by
  funext i
  have hProp :
      (point (σ i) = u ∨ point (σ i) = v) ↔
        (point i = toZModPerm σ⁻¹ u ∨ point i = toZModPerm σ⁻¹ v) := by
    constructor
    · intro h
      rcases h with hu | hv
      · left
        have hcoord : σ i = coord u := by simpa using congrArg coord hu
        have hi : i = (σ⁻¹ : Equiv.Perm (Fin 5)) (coord u) := by
          simpa using congrArg (σ⁻¹ : Equiv.Perm (Fin 5)) hcoord
        simpa [toZModPerm_apply] using congrArg point hi
      · right
        have hcoord : σ i = coord v := by simpa using congrArg coord hv
        have hi : i = (σ⁻¹ : Equiv.Perm (Fin 5)) (coord v) := by
          simpa using congrArg (σ⁻¹ : Equiv.Perm (Fin 5)) hcoord
        simpa [toZModPerm_apply] using congrArg point hi
    · intro h
      rcases h with hu | hv
      · left
        have hcoord : i = (σ⁻¹ : Equiv.Perm (Fin 5)) (coord u) := by
          simpa [toZModPerm_apply] using congrArg coord hu
        have hi : σ i = coord u := by simpa using congrArg σ hcoord
        simpa using congrArg point hi
      · right
        have hcoord : i = (σ⁻¹ : Equiv.Perm (Fin 5)) (coord v) := by
          simpa [toZModPerm_apply] using congrArg coord hv
        have hi : σ i = coord v := by simpa using congrArg σ hcoord
        simpa using congrArg point hi
  by_cases h : point (σ i) = u ∨ point (σ i) = v
  · have h' : point i = toZModPerm σ⁻¹ u ∨ point i = toZModPerm σ⁻¹ v := hProp.mp h
    have h'' :
        point i = (Equiv.symm (toZModPerm σ)) u ∨
          point i = (Equiv.symm (toZModPerm σ)) v := by
      simpa [toZModPerm_inv] using h'
    simp [BoolSeq.rightAct, pairSeq, h, h'']
  · have h' : ¬ (point i = toZModPerm σ⁻¹ u ∨ point i = toZModPerm σ⁻¹ v) := by
      intro hi
      exact h (hProp.mpr hi)
    have h'' :
        ¬ (point i = (Equiv.symm (toZModPerm σ)) u ∨
            point i = (Equiv.symm (toZModPerm σ)) v) := by
      simpa [toZModPerm_inv] using h'
    simp [BoolSeq.rightAct, pairSeq, h, h'']

@[simp] theorem midpointFin_coord (u v : F5) :
    Q2nono.midpointFin 5 (3 : F5) (coord u) (coord v) = coord (midpoint u v) := by
  apply coord.injective
  simp [Q2nono.midpointFin, midpoint]

theorem midpointGraph_pair_mem {u v : F5} (huv : u ≠ v) :
    (s(coord u, coord v), coord (midpoint u v)) ∈ Q2nono.midpointGraph 5 (3 : F5) := by
  rw [Q2nono.midpointGraph, Finset.mem_image]
  refine ⟨(coord u, coord v), ?_, ?_⟩
  · simp [huv]
  · simp [midpointFin_coord]

theorem midpointGraph_pair_iff {u v w : F5} (huv : u ≠ v) :
    (s(coord u, coord v), coord w) ∈ Q2nono.midpointGraph 5 (3 : F5) ↔
      w = midpoint u v := by
  constructor
  · intro h
    rw [Q2nono.midpointGraph, Finset.mem_image] at h
    rcases h with ⟨⟨i, j⟩, hij, hEq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hPair : s(i, j) = s(coord u, coord v) := congrArg Prod.fst hEq
    have hMid : Q2nono.midpointFin 5 (3 : F5) i j = coord w := congrArg Prod.snd hEq
    rcases (Sym2.eq_iff.mp hPair) with h' | h'
    · rcases h' with ⟨rfl, rfl⟩
      have hw : w = point (Q2nono.midpointFin 5 (3 : F5) i j) := by
        simpa using (congrArg point hMid).symm
      simpa [midpointFin_coord] using hw
    · rcases h' with ⟨rfl, rfl⟩
      have hw : w = point (Q2nono.midpointFin 5 (3 : F5) i j) := by
        simpa using (congrArg point hMid).symm
      simpa [midpointFin_coord, midpoint, add_comm] using hw
  · intro hw
    subst hw
    exact midpointGraph_pair_mem huv

theorem midpointGraph_image_mem_of_mem_transportAffine
    {σ : Equiv.Perm (Fin 5)} (hσ : σ ∈ transportAffineSubgroupFin5)
    {u v : F5} (huv : u ≠ v) :
    (Sym2.map σ s(coord u, coord v), σ (coord (midpoint u v))) ∈
      Q2nono.midpointGraph 5 (3 : F5) := by
  rcases hσ with ⟨a, b, ha⟩
  have huvσ : toZModPerm σ u ≠ toZModPerm σ v :=
    (toZModPerm σ).injective.ne huv
  have hMid :
      toZModPerm σ (midpoint u v) =
        midpoint (toZModPerm σ u) (toZModPerm σ v) := by
    calc
      toZModPerm σ (midpoint u v) = (a : F5) * midpoint u v + b := ha _
      _ = midpoint ((a : F5) * u + b) ((a : F5) * v + b) := by
        rw [midpoint_affine]
      _ = midpoint (toZModPerm σ u) (toZModPerm σ v) := by rw [ha u, ha v]
  have hCoord :
      σ (coord (midpoint u v)) =
        coord (midpoint (toZModPerm σ u) (toZModPerm σ v)) := by
    simpa [toZModPerm_apply] using congrArg coord hMid
  simpa [Sym2.map_pair_eq, hCoord] using midpointGraph_pair_mem huvσ

theorem mem_midpointGraph_stabilizer_iff_transportAffineSubgroupFin5
    (σ : Equiv.Perm (Fin 5)) :
    σ ∈ (Q2nono.pairPointBoolAction 5).stab (Q2nono.midpointGraph 5 (3 : F5)) ↔
      σ ∈ transportAffineSubgroupFin5 := by
  constructor
  · intro hσ
    rw [Q2nono.Q2B2.BoolAction.mem_stab] at hσ
    have hMid :
        ∀ u v : F5,
          toZModPerm σ (midpoint u v) =
            midpoint (toZModPerm σ u) (toZModPerm σ v) := by
      intro u v
      by_cases huv : u = v
      · subst huv
        simp [midpoint_self]
      · have hp :
            (s(coord u, coord v), coord (midpoint u v)) ∈
              Q2nono.midpointGraph 5 (3 : F5) :=
          midpointGraph_pair_mem huv
        have hpimg :
            (Sym2.map σ s(coord u, coord v), σ (coord (midpoint u v))) ∈
              (Q2nono.pairPointBoolAction 5).smulSet σ
                (Q2nono.midpointGraph 5 (3 : F5)) := by
          rw [Q2nono.Q2B2.BoolAction.smulSet, Finset.mem_image]
          exact ⟨(s(coord u, coord v), coord (midpoint u v)), hp, rfl⟩
        have hmem :
            (Sym2.map σ s(coord u, coord v), σ (coord (midpoint u v))) ∈
              Q2nono.midpointGraph 5 (3 : F5) := by
          simpa [hσ] using hpimg
        have huvσ : toZModPerm σ u ≠ toZModPerm σ v :=
          (toZModPerm σ).injective.ne huv
        have hmem' :
            (s(coord (toZModPerm σ u), coord (toZModPerm σ v)),
              coord (toZModPerm σ (midpoint u v))) ∈
                Q2nono.midpointGraph 5 (3 : F5) := by
          simpa [Sym2.map_pair_eq, toZModPerm_apply] using hmem
        exact
          (midpointGraph_pair_iff (u := toZModPerm σ u) (v := toZModPerm σ v)
            (w := toZModPerm σ (midpoint u v)) huvσ).1 hmem'
    let g : F5 → F5 := fun z => toZModPerm σ z - toZModPerm σ 0
    have hg0 : g 0 = 0 := by
      simp [g]
    have hMidg : ∀ u v : F5, g (midpoint u v) = midpoint (g u) (g v) := by
      intro u v
      calc
        g (midpoint u v) = toZModPerm σ (midpoint u v) - toZModPerm σ 0 := rfl
        _ = midpoint (toZModPerm σ u) (toZModPerm σ v) - toZModPerm σ 0 := by
          rw [hMid u v]
        _ = midpoint (g u) (g v) := by
          rw [midpoint_sub_same]
    have hadd : ∀ u v : F5, g (u + v) = g u + g v := by
      intro u v
      have hmid0 : midpoint 0 (u + v) = midpoint u v := by
        simp [midpoint]
      have hm :
          midpoint (g 0) (g (u + v)) = midpoint (g u) (g v) := by
        calc
          midpoint (g 0) (g (u + v)) = g (midpoint 0 (u + v)) := (hMidg 0 (u + v)).symm
          _ = g (midpoint u v) := by rw [hmid0]
          _ = midpoint (g u) (g v) := hMidg u v
      have h2 := congrArg (fun t => (2 : F5) * t) hm
      simpa [hg0, two_mul_midpoint, add_assoc, add_left_comm, add_comm] using h2
    let a : F5 := g 1
    let gHom : F5 →+ F5 :=
      { toFun := g
        map_zero' := hg0
        map_add' := hadd }
    have hg_mul : ∀ z : F5, g z = a * z := by
      intro z
      have hsmul := (AddMonoidHom.toZModLinearMap 5 gHom).map_smul z (1 : F5)
      simpa [gHom, a, smul_eq_mul, mul_comm] using hsmul
    have hg_inj : Function.Injective g := by
      intro x y hxy
      apply (toZModPerm σ).injective
      have hxy' := congrArg (fun t => t + toZModPerm σ 0) hxy
      simpa [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hxy'
    have ha0 : a ≠ 0 := by
      intro ha
      have hEq : g 1 = g 0 := by simpa [a, hg0, ha]
      have h10 : (1 : F5) = 0 := hg_inj hEq
      exact (show (1 : F5) ≠ (0 : F5) by decide) h10
    change toZModPerm σ ∈ affineSubgroupZMod5
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let u : F5ˣ := Units.mk0 a ha0
    refine ⟨u, toZModPerm σ 0, ?_⟩
    intro z
    calc
      toZModPerm σ z = g z + toZModPerm σ 0 := by
        simp [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ = a * z + toZModPerm σ 0 := by rw [hg_mul z]
      _ = (u : F5) * z + toZModPerm σ 0 := by rfl
  · intro hσ
    rw [Q2nono.Q2B2.BoolAction.mem_stab]
    apply Finset.Subset.antisymm
    · intro q hq
      rw [Q2nono.Q2B2.BoolAction.smulSet, Finset.mem_image] at hq
      rcases hq with ⟨p, hp, rfl⟩
      rw [Q2nono.midpointGraph, Finset.mem_image] at hp
      rcases hp with ⟨⟨i, j⟩, hij, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have huv : point i ≠ point j := by
        intro h
        exact hij (by simpa using congrArg coord h)
      simpa [Sym2.map_pair_eq, midpointFin_coord] using
        midpointGraph_image_mem_of_mem_transportAffine (σ := σ) hσ huv
    · intro q hq
      have hσinv : σ⁻¹ ∈ transportAffineSubgroupFin5 :=
        transportAffineSubgroupFin5.inv_mem hσ
      rw [Q2nono.midpointGraph, Finset.mem_image] at hq
      rcases hq with ⟨⟨i, j⟩, hij, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have huv : point i ≠ point j := by
        intro h
        exact hij (by simpa using congrArg coord h)
      have hpre :
          (Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(i, j),
            (σ⁻¹ : Equiv.Perm (Fin 5)) (Q2nono.midpointFin 5 (3 : F5) i j)) ∈
            Q2nono.midpointGraph 5 (3 : F5) := by
        simpa [Sym2.map_pair_eq, midpointFin_coord] using
          midpointGraph_image_mem_of_mem_transportAffine (σ := σ⁻¹) hσinv huv
      rw [Q2nono.Q2B2.BoolAction.smulSet, Finset.mem_image]
      refine ⟨(Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(i, j),
        (σ⁻¹ : Equiv.Perm (Fin 5)) (Q2nono.midpointFin 5 (3 : F5) i j)), hpre, ?_⟩
      change (Sym2.map σ (Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(i, j)),
        σ ((σ⁻¹ : Equiv.Perm (Fin 5)) (Q2nono.midpointFin 5 (3 : F5) i j))) =
          (s(i, j), Q2nono.midpointFin 5 (3 : F5) i j)
      have hMap :
          Sym2.map σ (Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(i, j)) = s(i, j) := by
        rw [Sym2.map_map]
        calc
          Sym2.map (σ ∘ (σ⁻¹ : Equiv.Perm (Fin 5))) s(i, j) = Sym2.map id s(i, j) := by
            apply Sym2.map_congr
            intro x _
            simp
          _ = s(i, j) := by simp
      simp [hMap]

theorem midpointGraph_stabilizer_eq_transportAffineSubgroupFin5 :
    (Q2nono.pairPointBoolAction 5).stab (Q2nono.midpointGraph 5 (3 : F5)) =
      transportAffineSubgroupFin5 := by
  ext σ
  simpa using mem_midpointGraph_stabilizer_iff_transportAffineSubgroupFin5 σ

theorem pairSeq_pairSpiral_false_false_iff {u v : F5} (huv : u ≠ v) (i : Fin 5) :
    pairSeq u v i = false ∧ pairSpiralMap (pairSeq u v) i = false ↔
      i = coord (midpoint u v) := by
  constructor
  · rintro ⟨hPair, hSpiral⟩
    by_cases hmid : i = coord (midpoint u v)
    · exact hmid
    · have : False := by
        rw [pairSpiralMap_of_pairSeq huv, eraseBit_apply_ne _ hmid, BoolSeq.complement] at hSpiral
        rw [hPair] at hSpiral
        simp at hSpiral
      exact False.elim this
  · intro hmid
    subst hmid
    constructor
    · simpa using pairSeq_midpoint_false huv
    · rw [pairSpiralMap_of_pairSeq huv]
      simp

theorem midpointGraph_image_mem_of_mem_Sym
    {σ : Equiv.Perm (Fin 5)} (hσ : σ ∈ Sym pairSpiralMap)
    {u v : F5} (huv : u ≠ v) :
    (Sym2.map σ s(coord u, coord v), σ (coord (midpoint u v))) ∈
      Q2nono.midpointGraph 5 (3 : F5) := by
  have hσinv : σ⁻¹ ∈ Sym pairSpiralMap := (Sym pairSpiralMap).inv_mem hσ
  have huvσ : toZModPerm σ u ≠ toZModPerm σ v :=
    (toZModPerm σ).injective.ne huv
  have hPairFalse :
      ((pairSeq u v).rightAct σ⁻¹) (σ (coord (midpoint u v))) = false := by
    simpa [BoolSeq.rightAct] using pairSeq_midpoint_false (u := u) (v := v) huv
  have hSpiralFalse :
      pairSpiralMap ((pairSeq u v).rightAct σ⁻¹) (σ (coord (midpoint u v))) = false := by
    have hEval := congrFun (hσinv (pairSeq u v)) (σ (coord (midpoint u v)))
    simpa [BoolSeq.rightAct, pairSpiralMap_of_pairSeq huv] using hEval
  have hMid :
      σ (coord (midpoint u v)) =
        coord (midpoint (toZModPerm σ u) (toZModPerm σ v)) := by
    rw [pairSeq_rightAct] at hPairFalse hSpiralFalse
    exact
      (pairSeq_pairSpiral_false_false_iff (u := toZModPerm σ u) (v := toZModPerm σ v)
        huvσ (σ (coord (midpoint u v)))).1
        ⟨hPairFalse, hSpiralFalse⟩
  simpa [Sym2.map_pair_eq, hMid] using midpointGraph_pair_mem huvσ

theorem Sym_pairSpiralMap_eq_midpointGraph_stabilizer :
    Sym pairSpiralMap = (Q2nono.pairPointBoolAction 5).stab (Q2nono.midpointGraph 5 (3 : F5)) := by
  apply le_antisymm
  · intro σ hσ
    rw [Q2nono.Q2B2.BoolAction.mem_stab]
    apply Finset.Subset.antisymm
    · intro q hq
      rw [Q2nono.Q2B2.BoolAction.smulSet, Finset.mem_image] at hq
      rcases hq with ⟨p, hp, rfl⟩
      rw [Q2nono.midpointGraph, Finset.mem_image] at hp
      rcases hp with ⟨⟨i, j⟩, hij, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have huv : point i ≠ point j := by
        intro h
        exact hij (by simpa using congrArg coord h)
      simpa [Sym2.map_pair_eq, midpointFin_coord] using
        midpointGraph_image_mem_of_mem_Sym (σ := σ) hσ huv
    · intro q hq
      have hσinv : σ⁻¹ ∈ Sym pairSpiralMap := (Sym pairSpiralMap).inv_mem hσ
      rw [Q2nono.midpointGraph, Finset.mem_image] at hq
      rcases hq with ⟨⟨i, j⟩, hij, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have huv : point i ≠ point j := by
        intro h
        exact hij (by simpa using congrArg coord h)
      have hpre :
          (Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(i, j),
            (σ⁻¹ : Equiv.Perm (Fin 5)) (Q2nono.midpointFin 5 (3 : F5) i j)) ∈
            Q2nono.midpointGraph 5 (3 : F5) := by
        simpa [Sym2.map_pair_eq, midpointFin_coord] using
          midpointGraph_image_mem_of_mem_Sym (σ := σ⁻¹) hσinv huv
      rw [Q2nono.Q2B2.BoolAction.smulSet, Finset.mem_image]
      refine ⟨(Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(i, j),
        (σ⁻¹ : Equiv.Perm (Fin 5)) (Q2nono.midpointFin 5 (3 : F5) i j)), hpre, ?_⟩
      change (Sym2.map σ (Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(i, j)),
        σ ((σ⁻¹ : Equiv.Perm (Fin 5)) (Q2nono.midpointFin 5 (3 : F5) i j))) =
          (s(i, j), Q2nono.midpointFin 5 (3 : F5) i j)
      have hMap :
          Sym2.map σ (Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(i, j)) = s(i, j) := by
        rw [Sym2.map_map]
        calc
          Sym2.map (σ ∘ (σ⁻¹ : Equiv.Perm (Fin 5))) s(i, j) = Sym2.map id s(i, j) := by
            apply Sym2.map_congr
            intro x _
            simp
          _ = s(i, j) := by simp
      simp [hMap]
  · intro σ hσ
    intro x
    by_cases hRank : rank x = 2
    · rcases exists_pairSeq_of_rank_two hRank with ⟨u, v, huv, rfl⟩
      have hσinv :
          σ⁻¹ ∈ (Q2nono.pairPointBoolAction 5).stab (Q2nono.midpointGraph 5 (3 : F5)) :=
        ((Q2nono.pairPointBoolAction 5).stab (Q2nono.midpointGraph 5 (3 : F5))).inv_mem hσ
      rw [Q2nono.Q2B2.BoolAction.mem_stab] at hσinv
      have hmem :
          (Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(coord u, coord v),
            (σ⁻¹ : Equiv.Perm (Fin 5)) (coord (midpoint u v))) ∈
            Q2nono.midpointGraph 5 (3 : F5) := by
        have hp : (s(coord u, coord v), coord (midpoint u v)) ∈
            Q2nono.midpointGraph 5 (3 : F5) :=
          midpointGraph_pair_mem huv
        have hpimg :
            (Sym2.map (σ⁻¹ : Equiv.Perm (Fin 5)) s(coord u, coord v),
              (σ⁻¹ : Equiv.Perm (Fin 5)) (coord (midpoint u v))) ∈
              (Q2nono.pairPointBoolAction 5).smulSet σ⁻¹
                (Q2nono.midpointGraph 5 (3 : F5)) := by
          rw [Q2nono.Q2B2.BoolAction.smulSet, Finset.mem_image]
          exact ⟨(s(coord u, coord v), coord (midpoint u v)), hp, rfl⟩
        simpa [hσinv] using hpimg
      have huvσ : toZModPerm σ⁻¹ u ≠ toZModPerm σ⁻¹ v :=
        (toZModPerm σ⁻¹).injective.ne huv
      have hmem' :
          (s(coord (toZModPerm σ⁻¹ u), coord (toZModPerm σ⁻¹ v)),
            coord (toZModPerm σ⁻¹ (midpoint u v))) ∈
              Q2nono.midpointGraph 5 (3 : F5) := by
        simpa [Sym2.map_pair_eq, coord_toZModPerm_inv_apply] using hmem
      have hMid :
          toZModPerm σ⁻¹ (midpoint u v) =
            midpoint (toZModPerm σ⁻¹ u) (toZModPerm σ⁻¹ v) :=
        (midpointGraph_pair_iff (u := toZModPerm σ⁻¹ u) (v := toZModPerm σ⁻¹ v)
          (w := toZModPerm σ⁻¹ (midpoint u v)) huvσ).1 hmem'
      have hCoordMid :
          coord (midpoint (toZModPerm σ⁻¹ u) (toZModPerm σ⁻¹ v)) =
            σ⁻¹ (coord (midpoint u v)) := by
        simpa [coord_toZModPerm_inv_apply] using congrArg coord hMid.symm
      rw [pairSeq_rightAct]
      rw [pairSpiralMap_of_pairSeq huvσ, pairSpiralMap_of_pairSeq huv, hCoordMid]
      calc
        eraseBit (pairSeq (toZModPerm σ⁻¹ u) (toZModPerm σ⁻¹ v)).complement
            (σ⁻¹ (coord (midpoint u v)))
            = eraseBit (((pairSeq u v).rightAct σ).complement)
                (σ⁻¹ (coord (midpoint u v))) := by rw [pairSeq_rightAct]
        _ = eraseBit ((pairSeq u v).complement.rightAct σ)
              (σ⁻¹ (coord (midpoint u v))) := by rw [complement_rightAct]
        _ = (eraseBit (pairSeq u v).complement (coord (midpoint u v))).rightAct σ := by
            exact (rightAct_eraseBit (x := (pairSeq u v).complement) σ
              (coord (midpoint u v))).symm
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
      simp [pairSpiralMap, hCardσ, hCard, complement_rightAct]

theorem Sym_pairSpiralMap_eq_transportAffineSubgroupFin5 :
    Sym pairSpiralMap = transportAffineSubgroupFin5 := by
  rw [Sym_pairSpiralMap_eq_midpointGraph_stabilizer,
    midpointGraph_stabilizer_eq_transportAffineSubgroupFin5]
end AGL5PairSpiral

open AGL5PairSpiral

theorem transportAffineSubgroupFin5_eq_productionAGL1 :
    AGL5PairSpiral.transportAffineSubgroupFin5 = Q2nono.AGL1 5 :=
  AGL5PairSpiral.transportAffineSubgroupFin5_eq_productionAGL1

theorem canonicalAGL5PairMidpointGraph_stabilizer_eq_transportAffineSubgroupFin5 :
    (Q2nono.pairPointBoolAction 5).stab (Q2nono.midpointGraph 5 (3 : ZMod 5)) =
      AGL5PairSpiral.transportAffineSubgroupFin5 :=
  AGL5PairSpiral.midpointGraph_stabilizer_eq_transportAffineSubgroupFin5

theorem canonicalAGL5PairSpiralMap_fixedPointFree :
    FixedPointFree AGL5PairSpiral.pairSpiralMap :=
  AGL5PairSpiral.pairSpiralMap_fixedPointFree

theorem canonicalAGL5PairSpiralMap_Sym_eq_transportAffineSubgroupFin5 :
    Sym AGL5PairSpiral.pairSpiralMap = AGL5PairSpiral.transportAffineSubgroupFin5 :=
  AGL5PairSpiral.Sym_pairSpiralMap_eq_transportAffineSubgroupFin5

theorem canonicalAGL15_FPFRepresentable :
    FPFRepresentable (Q2nono.AGL1 5) := by
  refine ⟨AGL5PairSpiral.pairSpiralMap, ?_, AGL5PairSpiral.pairSpiralMap_fixedPointFree⟩
  rw [AGL5PairSpiral.Sym_pairSpiralMap_eq_transportAffineSubgroupFin5,
    AGL5PairSpiral.transportAffineSubgroupFin5_eq_productionAGL1]

end PermGroupBoolean.Q2fpf

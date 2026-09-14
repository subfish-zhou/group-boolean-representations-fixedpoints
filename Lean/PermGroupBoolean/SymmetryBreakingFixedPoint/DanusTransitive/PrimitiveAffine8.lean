import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitiveDVSExceptions
import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.ProjectivePGLCore

/-!
# The degree-eight affine DVS terminals

This file works on the literal affine line `F_8 ≃ Fin 8`.  The affine group is
identified with its faithful parameter group, while the semilinear extension
is bounded using the ordered-pair orbit and the explicit order-three
Frobenius stabilizer.  No permutation-group enumeration is used.
-/

open PermGroupBoolean
open scoped BigOperators

namespace BooleanFixedPointSymmetry.DanusTransitive

open BoolSeq

noncomputable section

local instance : Fintype F8 := Fintype.ofFinite _
local instance : DecidableEq F8 := Classical.decEq _

private theorem card_affineF8 : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

/-- Parameters for affine maps `x ↦ a*x+b` over `F_8`. -/
structure DVSAGL18Model where
  linear : F8ˣ
  translation : F8
deriving Fintype

private theorem DVSAGL18Model.ext {g h : DVSAGL18Model}
    (hlinear : g.linear = h.linear)
    (htranslation : g.translation = h.translation) : g = h := by
  cases g
  cases h
  simp_all

private def dvsAGL18ModelMul
    (g h : DVSAGL18Model) : DVSAGL18Model :=
  ⟨g.linear * h.linear,
    (g.linear : F8) * h.translation + g.translation⟩

private def dvsAGL18ModelOne : DVSAGL18Model :=
  ⟨1, 0⟩

private def dvsAGL18ModelInv
    (g : DVSAGL18Model) : DVSAGL18Model :=
  ⟨g.linear⁻¹, -((g.linear⁻¹ : F8) * g.translation)⟩

instance dvsAGL18ModelGroup : Group DVSAGL18Model where
  mul := dvsAGL18ModelMul
  one := dvsAGL18ModelOne
  inv := dvsAGL18ModelInv
  mul_assoc g h k := by
    change dvsAGL18ModelMul (dvsAGL18ModelMul g h) k =
      dvsAGL18ModelMul g (dvsAGL18ModelMul h k)
    apply DVSAGL18Model.ext
    · simp [dvsAGL18ModelMul, mul_assoc]
    · change ((g.linear : F8) * (h.linear : F8)) * k.translation +
          ((g.linear : F8) * h.translation + g.translation) =
        (g.linear : F8) *
            ((h.linear : F8) * k.translation + h.translation) +
          g.translation
      ring
  one_mul g := by
    change dvsAGL18ModelMul dvsAGL18ModelOne g = g
    apply DVSAGL18Model.ext
    · simp [dvsAGL18ModelMul, dvsAGL18ModelOne]
    · simp [dvsAGL18ModelMul, dvsAGL18ModelOne]
  mul_one g := by
    change dvsAGL18ModelMul g dvsAGL18ModelOne = g
    apply DVSAGL18Model.ext
    · simp [dvsAGL18ModelMul, dvsAGL18ModelOne]
    · simp [dvsAGL18ModelMul, dvsAGL18ModelOne]
  inv_mul_cancel g := by
    change dvsAGL18ModelMul (dvsAGL18ModelInv g) g =
      dvsAGL18ModelOne
    apply DVSAGL18Model.ext
    · simp [dvsAGL18ModelMul, dvsAGL18ModelInv,
        dvsAGL18ModelOne]
    · simp [dvsAGL18ModelMul, dvsAGL18ModelInv,
        dvsAGL18ModelOne]

private noncomputable def dvsAGL18ModelHom :
    DVSAGL18Model →* Equiv.Perm (Fin 8) where
  toFun g :=
    dvsRelabel dvsF8EquivFin8
      (dvsAffinePerm g.linear g.translation)
  map_one' := by
    apply Equiv.ext
    intro i
    obtain ⟨x, rfl⟩ := dvsF8EquivFin8.surjective i
    simp only [dvsRelabel, dvsAffinePerm, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.Perm.one_apply]
    apply congrArg dvsF8EquivFin8
    change (1 : F8) * x + 0 = x
    simp
  map_mul' g h := by
    apply Equiv.ext
    intro i
    obtain ⟨x, rfl⟩ := dvsF8EquivFin8.surjective i
    simp only [dvsRelabel, dvsAffinePerm, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.Perm.mul_apply]
    apply congrArg dvsF8EquivFin8
    change (((g.linear : F8) * (h.linear : F8)) * x +
        ((g.linear : F8) * h.translation + g.translation)) =
      (g.linear : F8) * ((h.linear : F8) * x + h.translation) +
        g.translation
    ring

private theorem dvsAGL18ModelHom_injective :
    Function.Injective dvsAGL18ModelHom := by
  intro g h hgh
  have hzero := Equiv.congr_fun hgh (dvsF8EquivFin8 0)
  have hone := Equiv.congr_fun hgh (dvsF8EquivFin8 1)
  have hb : g.translation = h.translation := by
    have := congrArg dvsF8EquivFin8.symm hzero
    simpa [dvsAGL18ModelHom, dvsRelabel, dvsAffinePerm] using this
  have ha : g.linear = h.linear := by
    apply Units.ext
    have := congrArg dvsF8EquivFin8.symm hone
    simpa [dvsAGL18ModelHom, dvsRelabel, dvsAffinePerm, hb] using this
  exact DVSAGL18Model.ext ha hb

private theorem dvsAffineGenerators_F8_eq_range :
    dvsAffineGenerators dvsF8EquivFin8 =
      (dvsAGL18ModelHom.range : Set (Equiv.Perm (Fin 8))) := by
  ext σ
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, b⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.linear, g.translation, rfl⟩

/-- The named affine closure is exactly the faithful affine-parameter range. -/
theorem DVSAGL18Natural_eq_modelRange :
    DVSAGL18Natural = dvsAGL18ModelHom.range := by
  rw [DVSAGL18Natural, dvsAffineGenerators_F8_eq_range]
  exact Subgroup.closure_eq _

/-- The literal affine action has order `8·7=56`. -/
theorem card_DVSAGL18Natural : Nat.card DVSAGL18Natural = 56 := by
  rw [DVSAGL18Natural_eq_modelRange]
  change Nat.card (Set.range dvsAGL18ModelHom) = 56
  rw [← Nat.card_congr
    (Equiv.ofInjective dvsAGL18ModelHom dvsAGL18ModelHom_injective)]
  rw [Nat.card_eq_fintype_card]
  let e : DVSAGL18Model ≃ F8ˣ × F8 :=
    { toFun := fun g => (g.linear, g.translation)
      invFun := fun g => ⟨g.1, g.2⟩
      left_inv := by intro g; cases g; rfl
      right_inv := by intro g; cases g; rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_units,
    card_affineF8]

/-- Every displayed affine map belongs to the named closure. -/
theorem dvsAffinePerm_mem_DVSAGL18Natural (a : F8ˣ) (b : F8) :
    dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b) ∈
      DVSAGL18Natural := by
  apply Subgroup.subset_closure
  exact ⟨a, b, rfl⟩

/-- Transitivity comes from the regular translation subgroup. -/
theorem DVSAGL18Natural_transitive (i j : Fin 8) :
    ∃ σ : Equiv.Perm (Fin 8), σ ∈ DVSAGL18Natural ∧ σ i = j := by
  let x := dvsF8EquivFin8.symm i
  let y := dvsF8EquivFin8.symm j
  let σ := dvsRelabel dvsF8EquivFin8
    (dvsAffinePerm (1 : F8ˣ) (y - x))
  refine ⟨σ, dvsAffinePerm_mem_DVSAGL18Natural 1 (y - x), ?_⟩
  dsimp only [σ]
  simp only [dvsRelabel, dvsAffinePerm, Equiv.trans_apply]
  change dvsF8EquivFin8 ((1 : F8) * x + (y - x)) = j
  rw [one_mul, show x + (y - x) = y by ring]
  simp [y]

/-- Ordered pairs of distinct points on the eight-point affine line. -/
def DVSAGL18OrderedPair :=
  {p : Fin 8 × Fin 8 // p.1 ≠ p.2}

theorem card_DVSAGL18OrderedPair : Nat.card DVSAGL18OrderedPair = 56 := by
  classical
  let J (i : Fin 8) := {j : Fin 8 // j ≠ i}
  let e : DVSAGL18OrderedPair ≃ Σ i : Fin 8, J i :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2.symm⟩⟩
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2.symm⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  letI : Fintype DVSAGL18OrderedPair := Fintype.ofEquiv _ e.symm
  have hJ (i : Fin 8) : Fintype.card (J i) = 7 := by
    rw [Fintype.card_subtype_compl (fun j : Fin 8 => j = i)]
    simp
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e,
    Fintype.card_sigma]
  simp [hJ]

instance : MulAction DVSAGL18Natural DVSAGL18OrderedPair where
  smul g p :=
    ⟨(g.1 p.1.1, g.1 p.1.2), g.1.injective.ne p.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem DVSAGL18Natural_sends_ordered_pair
    (x y u v : F8) (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ g : DVSAGL18Natural,
      g.1 (dvsF8EquivFin8 x) = dvsF8EquivFin8 u ∧
      g.1 (dvsF8EquivFin8 y) = dvsF8EquivFin8 v := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  let a : F8ˣ := Units.mk0 ((v - u) / (y - x))
    (div_ne_zero hvu hyx)
  let b : F8 := u - (a : F8) * x
  let σ := dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b)
  refine ⟨⟨σ, dvsAffinePerm_mem_DVSAGL18Natural a b⟩, ?_, ?_⟩
  · simp [σ, dvsRelabel, dvsAffinePerm, b]
  · simp only [σ, dvsRelabel, dvsAffinePerm, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    apply congrArg dvsF8EquivFin8
    change ((v - u) / (y - x)) * y +
        (u - ((v - u) / (y - x)) * x) = v
    field_simp
    ring

instance DVSAGL18Natural_orderedPair_isPretransitive :
    MulAction.IsPretransitive DVSAGL18Natural DVSAGL18OrderedPair := by
  constructor
  intro p q
  let x := dvsF8EquivFin8.symm p.1.1
  let y := dvsF8EquivFin8.symm p.1.2
  let u := dvsF8EquivFin8.symm q.1.1
  let v := dvsF8EquivFin8.symm q.1.2
  have hxy : x ≠ y := by
    intro h
    apply p.2
    simpa [x, y] using congrArg dvsF8EquivFin8 h
  have huv : u ≠ v := by
    intro h
    apply q.2
    simpa [u, v] using congrArg dvsF8EquivFin8 h
  obtain ⟨g, hgx, hgy⟩ :=
    DVSAGL18Natural_sends_ordered_pair x y u v hxy huv
  refine ⟨g, Subtype.ext ?_⟩
  change (g.1 p.1.1, g.1 p.1.2) = (q.1.1, q.1.2)
  have hx : dvsF8EquivFin8 x = p.1.1 := by simp [x]
  have hy : dvsF8EquivFin8 y = p.1.2 := by simp [y]
  have hu : dvsF8EquivFin8 u = q.1.1 := by simp [u]
  have hv : dvsF8EquivFin8 v = q.1.2 := by simp [v]
  rw [← hx, ← hy, hgx, hgy, hu, hv]

/-- The affine group is contained in its semilinear extension. -/
theorem DVSAGL18Natural_le_DVSAGammaL18Natural :
    DVSAGL18Natural ≤ DVSAGammaL18Natural := by
  intro σ hσ
  apply Subgroup.subset_closure
  exact Or.inl hσ

/-- The adjoined Frobenius belongs to the semilinear closure. -/
theorem dvsAGammaL18Frobenius_mem :
    dvsAGammaL18Frobenius ∈ DVSAGammaL18Natural := by
  apply Subgroup.subset_closure
  exact Or.inr (Set.mem_singleton _)

theorem DVSAGammaL18Natural_transitive (i j : Fin 8) :
    ∃ σ : Equiv.Perm (Fin 8), σ ∈ DVSAGammaL18Natural ∧ σ i = j := by
  obtain ⟨σ, hσ, hij⟩ := DVSAGL18Natural_transitive i j
  exact ⟨σ, DVSAGL18Natural_le_DVSAGammaL18Natural hσ, hij⟩

private theorem exists_affineF8_ne_zero_one :
    ∃ x : F8, x ≠ 0 ∧ x ≠ 1 := by
  classical
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset F8) ⊆ {0, 1} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · simp [h x hx]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ, card_affineF8] at hc
  norm_num at hc

private theorem dvsAGammaL18Frobenius_ne_one :
    dvsAGammaL18Frobenius ≠ 1 := by
  obtain ⟨x, hx0, hx1⟩ := exists_affineF8_ne_zero_one
  intro h
  have heval := Equiv.congr_fun h (dvsF8EquivFin8 x)
  have hxpow : x ^ 2 = x := by
    simpa [dvsAGammaL18Frobenius, dvsRelabel, frobeniusF8] using
      congrArg dvsF8EquivFin8.symm heval
  have hmul : x * x = x * 1 := by simpa [pow_two] using hxpow
  exact hx1 (mul_left_cancel₀ hx0 hmul)

/-- Frobenius on the affine line has order exactly three. -/
theorem dvsAGammaL18Frobenius_order :
    orderOf dvsAGammaL18Frobenius = 3 := by
  apply orderOf_eq_prime
  · apply Equiv.ext
    intro i
    obtain ⟨x, rfl⟩ := dvsF8EquivFin8.surjective i
    change dvsAGammaL18Frobenius
      (dvsAGammaL18Frobenius
        (dvsAGammaL18Frobenius (dvsF8EquivFin8 x))) =
      dvsF8EquivFin8 x
    simp only [dvsAGammaL18Frobenius, dvsRelabel, frobeniusF8,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    apply congrArg dvsF8EquivFin8
    change ((x ^ 2) ^ 2) ^ 2 = x
    rw [← pow_mul, ← pow_mul]
    norm_num
    rw [← card_affineF8]
    exact FiniteField.pow_card x
  · exact dvsAGammaL18Frobenius_ne_one

instance : MulAction DVSAGammaL18Natural DVSAGL18OrderedPair where
  smul g p :=
    ⟨(g.1 p.1.1, g.1 p.1.2), g.1.injective.ne p.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance DVSAGammaL18Natural_orderedPair_isPretransitive :
    MulAction.IsPretransitive DVSAGammaL18Natural DVSAGL18OrderedPair := by
  constructor
  intro p q
  obtain ⟨g, hg⟩ :=
    (inferInstance :
      MulAction.IsPretransitive DVSAGL18Natural
        DVSAGL18OrderedPair).exists_smul_eq p q
  exact
    ⟨⟨g.1, DVSAGL18Natural_le_DVSAGammaL18Natural g.2⟩, hg⟩

private noncomputable def DVSAGL18StandardOrderedPair :
    DVSAGL18OrderedPair :=
  ⟨(dvsF8EquivFin8 0, dvsF8EquivFin8 1), by simp⟩

private theorem dvsAGammaL18Frobenius_fixes_standard_pair :
    (⟨dvsAGammaL18Frobenius, dvsAGammaL18Frobenius_mem⟩ :
      DVSAGammaL18Natural) • DVSAGL18StandardOrderedPair =
        DVSAGL18StandardOrderedPair := by
  apply Subtype.ext
  change
    (dvsAGammaL18Frobenius (dvsF8EquivFin8 0),
      dvsAGammaL18Frobenius (dvsF8EquivFin8 1)) =
    (dvsF8EquivFin8 0, dvsF8EquivFin8 1)
  simp [dvsAGammaL18Frobenius, dvsRelabel, frobeniusF8]

private theorem dvsAGammaL18_frobenius_zpowers_le_stabilizer :
    Subgroup.zpowers
        (⟨dvsAGammaL18Frobenius, dvsAGammaL18Frobenius_mem⟩ :
          DVSAGammaL18Natural) ≤
      MulAction.stabilizer DVSAGammaL18Natural
        DVSAGL18StandardOrderedPair := by
  rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
  exact dvsAGammaL18Frobenius_fixes_standard_pair

/-- The semilinear action has cardinal divisible by `56·3=168`. -/
theorem DVSAGammaL18Natural_card_dvd_168 :
    168 ∣ Nat.card DVSAGammaL18Natural := by
  let H :=
    MulAction.stabilizer DVSAGammaL18Natural
      DVSAGL18StandardOrderedPair
  have hzcard : Nat.card ↥(Subgroup.zpowers
      (⟨dvsAGammaL18Frobenius, dvsAGammaL18Frobenius_mem⟩ :
        DVSAGammaL18Natural)) = 3 := by
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe]
    exact dvsAGammaL18Frobenius_order
  have h3 : 3 ∣ Nat.card H := by
    rw [← hzcard]
    exact Subgroup.card_dvd_of_le
      dvsAGammaL18_frobenius_zpowers_le_stabilizer
  obtain ⟨c, hc⟩ := h3
  have horbit : Nat.card DVSAGL18OrderedPair =
      Nat.card ↥(MulAction.orbit DVSAGammaL18Natural
        DVSAGL18StandardOrderedPair) := by
    rw [MulAction.orbit_eq_univ]
    exact
      (Nat.card_congr
        (Equiv.Set.univ DVSAGL18OrderedPair)).symm
  have hindex :
      Nat.card ↥(MulAction.orbit DVSAGammaL18Natural
        DVSAGL18StandardOrderedPair) = H.index := by
    rw [Nat.card_congr
      (MulAction.orbitEquivQuotientStabilizer
        DVSAGammaL18Natural DVSAGL18StandardOrderedPair)]
    exact H.index_eq_card.symm
  refine ⟨c, ?_⟩
  calc
    Nat.card DVSAGammaL18Natural =
        H.index * Nat.card H := H.index_mul_card.symm
    _ = 56 * (3 * c) := by
      rw [← hindex, ← horbit, card_DVSAGL18OrderedPair, hc]
    _ = 168 * c := by ring

theorem DVSAGammaL18Natural_index_dvd_240 :
    DVSAGammaL18Natural.index ∣ 240 := by
  obtain ⟨k, hk⟩ := DVSAGammaL18Natural_card_dvd_168
  have hperm : Nat.card (Equiv.Perm (Fin 8)) = 40320 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have hgroup :
      Nat.card DVSAGammaL18Natural *
          DVSAGammaL18Natural.index = 40320 := by
    rw [DVSAGammaL18Natural.card_mul_index, hperm]
  have hmul :
      168 * (k * DVSAGammaL18Natural.index) = 168 * 240 := by
    calc
      168 * (k * DVSAGammaL18Natural.index) =
          (168 * k) * DVSAGammaL18Natural.index := by ring
      _ = Nat.card DVSAGammaL18Natural *
          DVSAGammaL18Natural.index := by rw [← hk]
      _ = 40320 := hgroup
      _ = 168 * 240 := by norm_num
  have hki : k * DVSAGammaL18Natural.index = 240 :=
    Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  exact ⟨k, by simpa [mul_comm] using hki.symm⟩

theorem DVSAGammaL18Natural_overgroup_rank_le_six :
    factorMultiplicity DVSAGammaL18Natural.index ≤ 6 := by
  apply le_trans
    (factorMultiplicity_le_of_dvd
      (subgroupIndex_ne_zero DVSAGammaL18Natural)
      (by norm_num) DVSAGammaL18Natural_index_dvd_240)
  have h240 : (240 : Nat).factorization =
      Finsupp.single 2 4 + Finsupp.single 3 1 +
        Finsupp.single 5 1 := by
    rw [show (240 : Nat) = (2 ^ 4 * 3 ^ 1) * 5 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, h240]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

/-- The semilinear degree-eight DVS terminal. -/
theorem DVSAGammaL18_actual_exception_terminal :
    Representable DVSAGammaL18Natural →
      SymmetryBreakingFixedPointRepresentable DVSAGammaL18Natural :=
  actual_listed_terminal_generic DVSAGammaL18Natural
    DVSAGammaL18Natural_transitive
    DVSAGammaL18Natural_overgroup_rank_le_six (by norm_num)

/-! ## A structural symmetry-breaking fixed-point certificate for the affine subgroup -/

private theorem exists_affine8_marker_unit :
    ∃ c : F8ˣ,
      (c : F8) ^ 3 = (c : F8) + 1 ∧
      ∀ u : F8ˣ, u ∈ Subgroup.zpowers c := by
  obtain ⟨z, hzorder⟩ :=
    IsCyclic.exists_ofOrder_eq_natCard (α := F8ˣ)
  have hcard : Nat.card F8ˣ = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_affineF8]
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  rw [hcard] at hzorder
  have hzpow : z ^ 7 = 1 := by
    rw [← hzorder]
    exact pow_orderOf_eq_one z
  have hz_ne_one : z ≠ 1 := by
    intro hz
    subst z
    simp at hzorder
  have hz0 : (z : F8) ≠ 0 := Units.ne_zero z
  have hz1 : (z : F8) + 1 ≠ 0 := by
    intro h
    have : (z : F8) = 1 := by
      linear_combination h - htwo
    exact hz_ne_one (Units.ext this)
  have hzpow' : (z : F8) ^ 7 = 1 := by
    simpa using congrArg (fun u : F8ˣ => (u : F8)) hzpow
  have hprod :
      ((z : F8) ^ 3 + (z : F8) + 1) *
          ((z : F8) ^ 3 + (z : F8) ^ 2 + 1) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hz1
    calc
      ((z : F8) + 1) *
            (((z : F8) ^ 3 + (z : F8) + 1) *
              ((z : F8) ^ 3 + (z : F8) ^ 2 + 1))
          = (z : F8) ^ 7 + 1 := by
              ring_nf
              linear_combination
                ((z : F8) + (z : F8) ^ 2 +
                  2 * (z : F8) ^ 3 + 2 * (z : F8) ^ 4 +
                  (z : F8) ^ 5 + (z : F8) ^ 6) * htwo
      _ = 0 := by rw [hzpow']; simpa [one_add_one_eq_two] using htwo
  rcases mul_eq_zero.mp hprod with hroot | hroot
  · refine ⟨z, ?_, ?_⟩
    · linear_combination hroot - ((z : F8) + 1) * htwo
    · intro u
      exact mem_zpowers_of_prime_card hcard hz_ne_one
  · refine ⟨z⁻¹, ?_, ?_⟩
    · simp only [Units.val_inv_eq_inv_val]
      field_simp
      linear_combination hroot -
        ((z : F8) ^ 2 + (z : F8) ^ 3) * htwo
    · intro u
      exact mem_zpowers_of_prime_card hcard ((inv_ne_one).mpr hz_ne_one)

private noncomputable def affine8MarkerUnit : F8ˣ :=
  Classical.choose exists_affine8_marker_unit

private theorem affine8MarkerUnit_cubic :
    (affine8MarkerUnit : F8) ^ 3 =
      (affine8MarkerUnit : F8) + 1 :=
  (Classical.choose_spec exists_affine8_marker_unit).1

private theorem affine8MarkerUnit_generates (u : F8ˣ) :
    u ∈ Subgroup.zpowers affine8MarkerUnit :=
  (Classical.choose_spec exists_affine8_marker_unit).2 u

def affine8Support (x : BoolSeq 8) : Finset F8 :=
  x.lambda.map dvsF8EquivFin8.symm.toEmbedding

def affine8Row (S : Finset F8) : BoolSeq 8 :=
  fun i => decide (dvsF8EquivFin8.symm i ∈ S)

@[simp] theorem affine8Support_row (S : Finset F8) :
    affine8Support (affine8Row S) = S := by
  ext z
  simp [affine8Support, affine8Row]

@[simp] theorem affine8Row_support (x : BoolSeq 8) :
    affine8Row (affine8Support x) = x := by
  funext i
  simp [affine8Row, affine8Support]

theorem affine8Row_injective : Function.Injective affine8Row := by
  intro S T h
  simpa using congrArg affine8Support h

theorem affine8Support_injective :
    Function.Injective affine8Support := by
  intro x y h
  rw [← affine8Row_support x, ← affine8Row_support y, h]

private def affine8Translate (v : F8) (S : Finset F8) : Finset F8 :=
  S.map (Equiv.addRight v).toEmbedding

@[simp] private theorem card_affine8Translate (v : F8) (S : Finset F8) :
    (affine8Translate v S).card = S.card := by
  simp [affine8Translate]

private def affine8MarkerSet (S : Finset F8) : Finset F8 :=
  if S.card = 4 ∧ ∑ z ∈ S, z = 0 then
    S
  else if S.card = 2 then
    affine8Translate ((affine8MarkerUnit : F8) * ∑ z ∈ S, z) S
  else
    Sᶜ

private noncomputable def affine8Marker :
    BoolSeq 8 → BoolSeq 8 :=
  fun x => affine8Row (affine8MarkerSet (affine8Support x))

@[simp] private theorem affine8Support_marker (x : BoolSeq 8) :
    affine8Support (affine8Marker x) =
      affine8MarkerSet (affine8Support x) := by
  simp [affine8Marker]

noncomputable def affine8Pullback
    (sigma : Equiv.Perm (Fin 8)) : Equiv.Perm F8 :=
  dvsF8EquivFin8.trans (sigma.symm.trans dvsF8EquivFin8.symm)

theorem affine8Support_rightAct
    (x : BoolSeq 8) (sigma : Equiv.Perm (Fin 8)) :
    affine8Support (x.rightAct sigma) =
      (affine8Support x).map (affine8Pullback sigma).toEmbedding := by
  ext z
  simp [affine8Support, affine8Pullback, BoolSeq.lambda_rightAct]
  constructor
  · intro hz
    refine ⟨(affine8Pullback sigma).symm z, ?_,
      (affine8Pullback sigma).apply_symm_apply z⟩
    simpa [affine8Pullback] using hz
  · rintro ⟨a, ha, haz⟩
    have hcoord :=
      congrArg (fun w : F8 => sigma (dvsF8EquivFin8 w)) haz
    simp at hcoord
    simpa [hcoord] using ha

private theorem affine8MarkerSet_equivariant_of_sym
    (sigma : Equiv.Perm (Fin 8)) (hsigma : sigma ∈ Sym affine8Marker)
    (S : Finset F8) :
    affine8MarkerSet (S.map (affine8Pullback sigma).toEmbedding) =
      (affine8MarkerSet S).map
        (affine8Pullback sigma).toEmbedding := by
  have h := congrArg affine8Support (hsigma (affine8Row S))
  simpa [affine8Support_rightAct] using h

private theorem sum_map_dvsAffinePerm
    (a : F8ˣ) (b : F8) (S : Finset F8) :
    ∑ z ∈ S.map (dvsAffinePerm a b).toEmbedding, z =
      (a : F8) * ∑ z ∈ S, z + S.card • b := by
  rw [Finset.sum_map]
  change (∑ z ∈ S, ((a : F8) * z + b)) =
    (a : F8) * ∑ z ∈ S, z + S.card • b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

@[simp] private theorem map_compl_equiv
    (q : Equiv.Perm F8) (S : Finset F8) :
    Sᶜ.map q.toEmbedding = (S.map q.toEmbedding)ᶜ := by
  ext z
  simp

private theorem affine8Translate_map_affine_of_card_two
    (a : F8ˣ) (b : F8) (S : Finset F8) (hcard : S.card = 2) :
    affine8Translate
        ((affine8MarkerUnit : F8) *
          ∑ z ∈ S.map (dvsAffinePerm a b).toEmbedding, z)
        (S.map (dvsAffinePerm a b).toEmbedding) =
      (affine8Translate
        ((affine8MarkerUnit : F8) * ∑ z ∈ S, z) S).map
          (dvsAffinePerm a b).toEmbedding := by
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hsum :
      ∑ z ∈ S.map (dvsAffinePerm a b).toEmbedding, z =
        (a : F8) * ∑ z ∈ S, z := by
    rw [sum_map_dvsAffinePerm, hcard]
    simp only [nsmul_eq_mul]
    linear_combination b * htwo
  rw [hsum]
  ext z
  simp only [affine8Translate, Finset.mem_map]
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, hw⟩
    refine ⟨y + (affine8MarkerUnit : F8) * ∑ t ∈ S, t,
      ⟨y, hy, rfl⟩, ?_⟩
    change (a : F8) *
        (y + (affine8MarkerUnit : F8) * ∑ t ∈ S, t) + b = z
    calc
      (a : F8) *
            (y + (affine8MarkerUnit : F8) * ∑ t ∈ S, t) + b =
          (a : F8) * y + b +
            (affine8MarkerUnit : F8) *
              ((a : F8) * ∑ t ∈ S, t) := by ring
      _ = z := hw
  · rintro ⟨w, ⟨y, hy, rfl⟩, hw⟩
    refine ⟨(dvsAffinePerm a b) y, ⟨y, hy, rfl⟩, ?_⟩
    change (a : F8) * y + b +
        (affine8MarkerUnit : F8) *
          ((a : F8) * ∑ t ∈ S, t) = z
    calc
      (a : F8) * y + b +
            (affine8MarkerUnit : F8) *
              ((a : F8) * ∑ t ∈ S, t) =
          (a : F8) *
            (y + (affine8MarkerUnit : F8) * ∑ t ∈ S, t) + b := by ring
      _ = z := hw

private theorem affine8MarkerSet_map_affine
    (a : F8ˣ) (b : F8) (S : Finset F8) :
    affine8MarkerSet (S.map (dvsAffinePerm a b).toEmbedding) =
      (affine8MarkerSet S).map (dvsAffinePerm a b).toEmbedding := by
  let Q := S.map (dvsAffinePerm a b).toEmbedding
  have hcardQ : Q.card = S.card := by simp [Q]
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hsum_four (hcard : S.card = 4) :
      ∑ z ∈ Q, z = (a : F8) * ∑ z ∈ S, z := by
    dsimp [Q]
    rw [sum_map_dvsAffinePerm, hcard]
    simp only [nsmul_eq_mul]
    linear_combination 2 * b * htwo
  have hplane :
      (Q.card = 4 ∧ ∑ z ∈ Q, z = 0) ↔
        (S.card = 4 ∧ ∑ z ∈ S, z = 0) := by
    constructor
    · rintro ⟨hc, hs⟩
      have hc' : S.card = 4 := by simpa [hcardQ] using hc
      refine ⟨hc', ?_⟩
      rw [hsum_four hc'] at hs
      exact (mul_eq_zero.mp hs).resolve_left (Units.ne_zero a)
    · rintro ⟨hc, hs⟩
      refine ⟨by simpa [hcardQ], ?_⟩
      rw [hsum_four hc, hs, mul_zero]
  by_cases hp : S.card = 4 ∧ ∑ z ∈ S, z = 0
  · have hpQ := hplane.mpr hp
    change affine8MarkerSet Q =
      (affine8MarkerSet S).map (dvsAffinePerm a b).toEmbedding
    rw [affine8MarkerSet, if_pos hpQ, affine8MarkerSet, if_pos hp]
  · have hpQ : ¬(Q.card = 4 ∧ ∑ z ∈ Q, z = 0) := by
      exact fun h => hp (hplane.mp h)
    by_cases htwoCard : S.card = 2
    · have htwoCardQ : Q.card = 2 := by simpa [hcardQ]
      change affine8MarkerSet Q =
        (affine8MarkerSet S).map (dvsAffinePerm a b).toEmbedding
      rw [affine8MarkerSet, if_neg hpQ, if_pos htwoCardQ,
        affine8MarkerSet, if_neg hp, if_pos htwoCard]
      dsimp [Q]
      exact affine8Translate_map_affine_of_card_two a b S htwoCard
    · have htwoCardQ : Q.card ≠ 2 := by simpa [hcardQ]
      change affine8MarkerSet Q =
        (affine8MarkerSet S).map (dvsAffinePerm a b).toEmbedding
      rw [affine8MarkerSet, if_neg hpQ, if_neg htwoCardQ,
        affine8MarkerSet, if_neg hp, if_neg htwoCard]
      dsimp [Q]
      exact (map_compl_equiv (dvsAffinePerm a b) S).symm

private theorem affine8Pullback_relabel_affine
    (a : F8ˣ) (b : F8) :
    affine8Pullback
        (dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b)) =
      dvsAffinePerm a⁻¹ (-((a⁻¹ : F8ˣ) : F8) * b) := by
  ext z
  simp only [affine8Pullback, dvsRelabel,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  change ((a⁻¹ : F8ˣ) : F8) * (z - b) =
    ((a⁻¹ : F8ˣ) : F8) * z + -((a⁻¹ : F8ˣ) : F8) * b
  ring

private theorem DVSAGL18Natural_le_marker_sym :
    DVSAGL18Natural ≤ Sym affine8Marker := by
  rw [DVSAGL18Natural]
  rw [Subgroup.closure_le]
  rintro sigma ⟨a, b, rfl⟩
  intro x
  apply affine8Support_injective
  rw [affine8Support_marker, affine8Support_rightAct]
  rw [affine8Support_rightAct, affine8Support_marker]
  rw [affine8Pullback_relabel_affine]
  exact affine8MarkerSet_map_affine _ _ _

private theorem finset_compl_ne_self (S : Finset F8) : Sᶜ ≠ S := by
  intro h
  have hmem := congrArg (fun T : Finset F8 => (0 : F8) ∈ T) h
  simp at hmem

private theorem affine8Pullback_preserves_planes
    (sigma : Equiv.Perm (Fin 8)) (hsigma : sigma ∈ Sym affine8Marker)
    (S : Finset F8) (hcard : S.card = 4)
    (hsum : ∑ z ∈ S, z = 0) :
    ∑ z ∈ S.map (affine8Pullback sigma).toEmbedding, z = 0 := by
  let Q := S.map (affine8Pullback sigma).toEmbedding
  have hcardQ : Q.card = 4 := by simp [Q, hcard]
  have hmarkS : affine8MarkerSet S = S := by
    rw [affine8MarkerSet, if_pos ⟨hcard, hsum⟩]
  have heq := affine8MarkerSet_equivariant_of_sym sigma hsigma S
  rw [hmarkS] at heq
  change affine8MarkerSet Q = Q at heq
  by_contra hsumQ
  have hplaneQ : ¬(Q.card = 4 ∧ ∑ z ∈ Q, z = 0) :=
    fun h => hsumQ h.2
  have hcardFixedPointNormalization : Q.card ≠ 2 := by omega
  rw [affine8MarkerSet, if_neg hplaneQ, if_neg hcardFixedPointNormalization] at heq
  exact finset_compl_ne_self Q heq

private theorem affine8Pullback_centered_add
    (sigma : Equiv.Perm (Fin 8)) (hsigma : sigma ∈ Sym affine8Marker)
    (x y : F8) :
    affine8Pullback sigma (x + y) + affine8Pullback sigma 0 =
      (affine8Pullback sigma x + affine8Pullback sigma 0) +
        (affine8Pullback sigma y + affine8Pullback sigma 0) := by
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hself (z : F8) : z + z = 0 := by
    linear_combination z * htwo
  by_cases hx : x = 0
  · subst x
    rw [zero_add, hself (affine8Pullback sigma 0), zero_add]
  by_cases hy : y = 0
  · subst y
    rw [add_zero, hself (affine8Pullback sigma 0), add_zero]
  by_cases hxy : x = y
  · subst y
    have hxx : x + x = 0 := hself x
    rw [hxx]
    rw [hself (affine8Pullback sigma 0),
      hself (affine8Pullback sigma x + affine8Pullback sigma 0)]
  have hxy0 : x + y ≠ 0 := by
    intro h
    have : x = y := by
      linear_combination h - y * htwo
    exact hxy this
  have hxyx : x + y ≠ x := by
    intro h
    apply hy
    linear_combination h
  have hxyy : x + y ≠ y := by
    intro h
    apply hx
    linear_combination h
  let S : Finset F8 := {0, x, y, x + y}
  have hnot0 : 0 ∉ ({x, y, x + y} : Finset F8) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hx h.symm, fun h => hy h.symm,
      fun h => hxy0 h.symm⟩
  have hnotx : x ∉ ({y, x + y} : Finset F8) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxy, fun h => hxyx h.symm⟩
  have hnoty : y ∉ ({x + y} : Finset F8) := by
    simpa only [Finset.mem_singleton] using
      (fun h => hxyy h.symm)
  have hcardS : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hnot0,
      Finset.card_insert_of_notMem hnotx,
      Finset.card_insert_of_notMem hnoty]
    simp
  have hsumS : ∑ z ∈ S, z = 0 := by
    dsimp [S]
    rw [Finset.sum_insert hnot0, Finset.sum_insert hnotx,
      Finset.sum_insert hnoty]
    simp only [Finset.sum_singleton, zero_add]
    linear_combination (x + y) * htwo
  have hp := affine8Pullback_preserves_planes sigma hsigma S hcardS hsumS
  rw [Finset.sum_map] at hp
  dsimp [S] at hp
  rw [Finset.sum_insert hnot0, Finset.sum_insert hnotx,
    Finset.sum_insert hnoty] at hp
  simp only [Finset.sum_singleton] at hp
  linear_combination hp -
    (affine8Pullback sigma 0 + affine8Pullback sigma x +
      affine8Pullback sigma y) * htwo

private theorem affine8Pullback_marker_dichotomy
    (sigma : Equiv.Perm (Fin 8)) (hsigma : sigma ∈ Sym affine8Marker)
    (x : F8) :
    affine8Pullback sigma ((affine8MarkerUnit : F8) * x) +
          affine8Pullback sigma 0 =
        (affine8MarkerUnit : F8) *
          (affine8Pullback sigma x + affine8Pullback sigma 0) ∨
      affine8Pullback sigma ((affine8MarkerUnit : F8) * x) +
          affine8Pullback sigma 0 =
        ((affine8MarkerUnit : F8) + 1) *
          (affine8Pullback sigma x + affine8Pullback sigma 0) := by
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  by_cases hx : x = 0
  · subst x
    left
    have hself : affine8Pullback sigma 0 + affine8Pullback sigma 0 = 0 := by
      linear_combination affine8Pullback sigma 0 * htwo
    simp [hself]
  let S : Finset F8 := {0, x}
  let Q := S.map (affine8Pullback sigma).toEmbedding
  have hnot0 : 0 ∉ ({x} : Finset F8) := by
    simpa only [Finset.mem_singleton] using fun h => hx h.symm
  have hcardS : S.card = 2 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hnot0]
    simp
  have hsumS : ∑ z ∈ S, z = x := by
    dsimp [S]
    rw [Finset.sum_insert hnot0]
    simp
  have hcardQ : Q.card = 2 := by simp [Q, hcardS]
  have hsumQ :
      ∑ z ∈ Q, z =
        affine8Pullback sigma 0 + affine8Pullback sigma x := by
    dsimp [Q]
    rw [Finset.sum_map]
    dsimp [S]
    rw [Finset.sum_insert hnot0]
    simp
  have hplaneS : ¬(S.card = 4 ∧ ∑ z ∈ S, z = 0) := by omega
  have hplaneQ : ¬(Q.card = 4 ∧ ∑ z ∈ Q, z = 0) := by omega
  have hmarkS :
      affine8MarkerSet S =
        affine8Translate ((affine8MarkerUnit : F8) * x) S := by
    rw [affine8MarkerSet, if_neg hplaneS, if_pos hcardS, hsumS]
  have hmarkQ :
      affine8MarkerSet Q =
        affine8Translate
          ((affine8MarkerUnit : F8) *
            (affine8Pullback sigma 0 + affine8Pullback sigma x)) Q := by
    rw [affine8MarkerSet, if_neg hplaneQ, if_pos hcardQ, hsumQ]
  have heq := affine8MarkerSet_equivariant_of_sym sigma hsigma S
  change affine8MarkerSet Q =
    (affine8MarkerSet S).map (affine8Pullback sigma).toEmbedding at heq
  rw [hmarkQ, hmarkS] at heq
  have hmemS :
      (affine8MarkerUnit : F8) * x ∈
        affine8Translate ((affine8MarkerUnit : F8) * x) S := by
    rw [affine8Translate]
    apply Finset.mem_map.mpr
    exact ⟨0, by simp [S], by simp⟩
  have hmemQ :
      affine8Pullback sigma ((affine8MarkerUnit : F8) * x) ∈
        affine8Translate
          ((affine8MarkerUnit : F8) *
            (affine8Pullback sigma 0 + affine8Pullback sigma x)) Q := by
    rw [heq]
    apply Finset.mem_map.mpr
    exact ⟨(affine8MarkerUnit : F8) * x, hmemS, rfl⟩
  rw [affine8Translate] at hmemQ
  obtain ⟨w, hwQ, hw⟩ := Finset.mem_map.mp hmemQ
  dsimp [Q, S] at hwQ
  simp only [Finset.mem_map, Finset.mem_insert,
    Finset.mem_singleton] at hwQ
  obtain ⟨z, hz, rfl⟩ := hwQ
  rcases hz with hz | hz
  · subst z
    change affine8Pullback sigma 0 +
        (affine8MarkerUnit : F8) *
          (affine8Pullback sigma 0 + affine8Pullback sigma x) =
      affine8Pullback sigma ((affine8MarkerUnit : F8) * x) at hw
    left
    change affine8Pullback sigma
          ((affine8MarkerUnit : F8) * x) +
        affine8Pullback sigma 0 =
      (affine8MarkerUnit : F8) *
        (affine8Pullback sigma x + affine8Pullback sigma 0)
    rw [← hw]
    linear_combination affine8Pullback sigma 0 * htwo
  · rw [hz] at hw
    change affine8Pullback sigma x +
        (affine8MarkerUnit : F8) *
          (affine8Pullback sigma 0 + affine8Pullback sigma x) =
      affine8Pullback sigma ((affine8MarkerUnit : F8) * x) at hw
    right
    change affine8Pullback sigma
          ((affine8MarkerUnit : F8) * x) +
        affine8Pullback sigma 0 =
      ((affine8MarkerUnit : F8) + 1) *
        (affine8Pullback sigma x + affine8Pullback sigma 0)
    rw [← hw]
    ring

private theorem affine8Pullback_centered_injective
    (sigma : Equiv.Perm (Fin 8)) :
    Function.Injective
      (fun x : F8 =>
        affine8Pullback sigma x + affine8Pullback sigma 0) := by
  intro x y h
  apply (affine8Pullback sigma).injective
  exact add_right_cancel h

private theorem affine8Pullback_commutes_marker
    (sigma : Equiv.Perm (Fin 8)) (hsigma : sigma ∈ Sym affine8Marker)
    (x : F8) :
    affine8Pullback sigma ((affine8MarkerUnit : F8) * x) +
        affine8Pullback sigma 0 =
      (affine8MarkerUnit : F8) *
        (affine8Pullback sigma x + affine8Pullback sigma 0) := by
  let L : F8 → F8 :=
    fun z => affine8Pullback sigma z + affine8Pullback sigma 0
  let c : F8 := affine8MarkerUnit
  have hLadd (u v : F8) : L (u + v) = L u + L v :=
    affine8Pullback_centered_add sigma hsigma u v
  have hLinj : Function.Injective L :=
    affine8Pullback_centered_injective sigma
  have hLzero : L 0 = 0 := by
    have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
    dsimp [L]
    linear_combination affine8Pullback sigma 0 * htwo
  have hdich (u : F8) :
      L (c * u) = c * L u ∨
        L (c * u) = (c + 1) * L u :=
    affine8Pullback_marker_dichotomy sigma hsigma u
  by_cases hall : ∀ u : F8, L (c * u) = c * L u
  · exact hall x
  push_neg at hall
  obtain ⟨u, hu⟩ := hall
  have huSecond : L (c * u) = (c + 1) * L u :=
    (hdich u).resolve_left hu
  have huL : L u ≠ 0 := by
    intro h
    apply hu
    rw [huSecond, h]
    simp
  have hsecond : ∀ v : F8, L (c * v) = (c + 1) * L v := by
    intro v
    rcases hdich v with hvFirst | hvSecond
    · rcases hdich (u + v) with huvFirst | huvSecond
      · have heq :
            (c + 1) * L u + c * L v =
              c * (L u + L v) := by
          calc
            (c + 1) * L u + c * L v =
                L (c * u) + L (c * v) := by rw [huSecond, hvFirst]
            _ = L (c * u + c * v) := (hLadd _ _).symm
            _ = L (c * (u + v)) := by congr 1; ring
            _ = c * L (u + v) := huvFirst
            _ = c * (L u + L v) := by rw [hLadd]
        have : L u = 0 := by linear_combination heq
        exact (huL this).elim
      · have heq :
            (c + 1) * L u + c * L v =
              (c + 1) * (L u + L v) := by
          calc
            (c + 1) * L u + c * L v =
                L (c * u) + L (c * v) := by rw [huSecond, hvFirst]
            _ = L (c * u + c * v) := (hLadd _ _).symm
            _ = L (c * (u + v)) := by congr 1; ring
            _ = (c + 1) * L (u + v) := huvSecond
            _ = (c + 1) * (L u + L v) := by rw [hLadd]
        have hv0 : L v = 0 := by linear_combination -heq
        rw [hvFirst, hv0]
        simp
    · exact hvSecond
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hLone : L 1 ≠ 0 := by
    intro h
    have : (1 : F8) = 0 := hLinj (by simpa [hLzero] using h)
    exact one_ne_zero this
  have hiter : L (c ^ 3) = (c + 1) ^ 3 * L 1 := by
    calc
      L (c ^ 3) = L (c * (c * (c * 1))) := by congr 1; ring
      _ = (c + 1) * L (c * (c * 1)) := hsecond _
      _ = (c + 1) * ((c + 1) * L (c * 1)) := by rw [hsecond]
      _ = (c + 1) * ((c + 1) * ((c + 1) * L 1)) := by
        rw [hsecond]
      _ = (c + 1) ^ 3 * L 1 := by ring
  have hleft : L (c ^ 3) = c * L 1 := by
    calc
      L (c ^ 3) = L (c + 1) := by
        rw [show c ^ 3 = c + 1 from affine8MarkerUnit_cubic]
      _ = L c + L 1 := hLadd _ _
      _ = (c + 1) * L 1 + L 1 := by
        rw [show L c = (c + 1) * L 1 by simpa using hsecond 1]
      _ = c * L 1 := by linear_combination L 1 * htwo
  have hcplus : (c + 1) ^ 3 = c ^ 2 := by
    have hcubic : c ^ 3 = c + 1 := affine8MarkerUnit_cubic
    calc
      (c + 1) ^ 3 = c ^ 3 + 3 * c ^ 2 + 3 * c + 1 := by ring
      _ = (c + 1) + 3 * c ^ 2 + 3 * c + 1 := by rw [hcubic]
      _ = c ^ 2 := by
        linear_combination (c ^ 2 + 2 * c + 1) * htwo
  have hscalar : c * L 1 = c ^ 2 * L 1 := by
    rw [← hleft, hiter, hcplus]
  have hc : c = c ^ 2 := mul_right_cancel₀ hLone hscalar
  have hc0 : c ≠ 0 := Units.ne_zero affine8MarkerUnit
  have hc1 : c = 1 := by
    apply mul_left_cancel₀ hc0
    simpa [pow_two] using hc.symm
  have hcubic : c ^ 3 = c + 1 := affine8MarkerUnit_cubic
  rw [hc1] at hcubic
  have : (1 : F8) = 0 := by
    linear_combination -hcubic
  exact (one_ne_zero this).elim

private theorem affine8Pullback_is_affine
    (sigma : Equiv.Perm (Fin 8)) (hsigma : sigma ∈ Sym affine8Marker) :
    ∃ (a : F8ˣ) (b : F8),
      affine8Pullback sigma = dvsAffinePerm a b := by
  let L : F8 → F8 :=
    fun z => affine8Pullback sigma z + affine8Pullback sigma 0
  have hLadd (u v : F8) : L (u + v) = L u + L v :=
    affine8Pullback_centered_add sigma hsigma u v
  have hLinj : Function.Injective L :=
    affine8Pullback_centered_injective sigma
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hLzero : L 0 = 0 := by
    dsimp [L]
    linear_combination affine8Pullback sigma 0 * htwo
  let K : Subgroup F8ˣ :=
    { carrier := {u | ∀ x : F8,
          L ((u : F8) * x) = (u : F8) * L x}
      one_mem' := by intro x; simp
      mul_mem' := by
        intro u v hu hv x
        change L (((u * v : F8ˣ) : F8) * x) =
          ((u * v : F8ˣ) : F8) * L x
        calc
          L (((u * v : F8ˣ) : F8) * x) =
              L ((u : F8) * ((v : F8) * x)) := by
                congr 1
                simp only [Units.val_mul]
                ring
          _ = (u : F8) * L ((v : F8) * x) := hu _
          _ = (u : F8) * ((v : F8) * L x) := by rw [hv]
          _ = ((u * v : F8ˣ) : F8) * L x := by
            simp only [Units.val_mul]
            ring
      inv_mem' := by
        intro u hu x
        change L (((u⁻¹ : F8ˣ) : F8) * x) =
          ((u⁻¹ : F8ˣ) : F8) * L x
        calc
          L (((u⁻¹ : F8ˣ) : F8) * x) =
              ((u⁻¹ : F8ˣ) : F8) *
                ((u : F8) * L (((u⁻¹ : F8ˣ) : F8) * x)) := by
                  simp
          _ = ((u⁻¹ : F8ˣ) : F8) *
                L ((u : F8) * (((u⁻¹ : F8ˣ) : F8) * x)) := by
                  rw [← hu]
          _ = ((u⁻¹ : F8ˣ) : F8) * L x := by simp }
  have hcK : affine8MarkerUnit ∈ K := by
    intro z
    exact affine8Pullback_commutes_marker sigma hsigma z
  have hKtop : K = ⊤ := by
    apply top_unique
    intro u _
    exact (Subgroup.zpowers_le.mpr hcK)
      (affine8MarkerUnit_generates u)
  have hscalar (z : F8) : L z = L 1 * z := by
    by_cases hz : z = 0
    · subst z
      simp [hLzero]
    · let u : F8ˣ := Units.mk0 z hz
      have hu : u ∈ K := by rw [hKtop]; exact Subgroup.mem_top u
      have := hu (1 : F8)
      change L (z * 1) = z * L 1 at this
      simpa [mul_comm] using this
  have ha0 : L 1 ≠ 0 := by
    intro h
    have : (1 : F8) = 0 := hLinj (by simpa [hLzero] using h)
    exact one_ne_zero this
  let a : F8ˣ := Units.mk0 (L 1) ha0
  let b : F8 := affine8Pullback sigma 0
  refine ⟨a, b, ?_⟩
  ext z
  change affine8Pullback sigma z = (a : F8) * z + b
  have hz := hscalar z
  dsimp [L, a, b] at hz ⊢
  linear_combination hz -
    affine8Pullback sigma 0 * htwo

private theorem affine8Relabel_pullback
    (sigma : Equiv.Perm (Fin 8)) :
    dvsRelabel dvsF8EquivFin8 (affine8Pullback sigma) = sigma.symm := by
  ext i
  obtain ⟨z, rfl⟩ := dvsF8EquivFin8.surjective i
  simp [dvsRelabel, affine8Pullback]

private theorem marker_sym_le_DVSAGL18Natural :
    Sym affine8Marker ≤ DVSAGL18Natural := by
  intro sigma hsigma
  obtain ⟨a, b, hab⟩ := affine8Pullback_is_affine sigma hsigma
  have hinv : sigma.symm ∈ DVSAGL18Natural := by
    rw [← affine8Relabel_pullback sigma, hab]
    exact dvsAffinePerm_mem_DVSAGL18Natural a b
  have h := DVSAGL18Natural.inv_mem hinv
  change sigma ∈ DVSAGL18Natural at h
  exact h

private theorem sym_affine8Marker :
    Sym affine8Marker = DVSAGL18Natural :=
  le_antisymm marker_sym_le_DVSAGL18Natural
    DVSAGL18Natural_le_marker_sym

private theorem affine8MarkerUnit_ne_one :
    (affine8MarkerUnit : F8) ≠ 1 := by
  intro h
  have hcubic := affine8MarkerUnit_cubic
  rw [h] at hcubic
  have : (1 : F8) = 0 := by linear_combination -hcubic
  exact one_ne_zero this

/-! ## A fixed-point-free exact marker for `AGL(1,8)`

The preceding marker fixes the affine `F₂`-planes.  To obtain an FPF map without
losing the structural upper-bound proof, we complement those planes and send
the other four-sets to `∅`.  Thus the output cardinality still recognizes the
planes.  On two-sets we retain the multiplicative marker, and off the middle
layer we retain complementation. -/

private def affine8FPFMarkerSet (S : Finset F8) : Finset F8 :=
  if S.card = 4 ∧ ∑ z ∈ S, z = 0 then
    Sᶜ
  else if S.card = 2 then
    affine8Translate ((affine8MarkerUnit : F8) * ∑ z ∈ S, z) S
  else if S.card = 4 then
    ∅
  else
    Sᶜ

/-- The structural fixed-point-free transition attached to the literal
`F₈ ≃ Fin 8` action. -/
noncomputable def DVSAGL18FixedPointFreeMap : BoolSeq 8 → BoolSeq 8 :=
  fun x => affine8Row (affine8FPFMarkerSet (affine8Support x))

@[simp] private theorem affine8Support_fpfMarker (x : BoolSeq 8) :
    affine8Support (DVSAGL18FixedPointFreeMap x) =
      affine8FPFMarkerSet (affine8Support x) := by
  simp [DVSAGL18FixedPointFreeMap]

private theorem affine8FPFMarkerSet_map_affine
    (a : F8ˣ) (b : F8) (S : Finset F8) :
    affine8FPFMarkerSet (S.map (dvsAffinePerm a b).toEmbedding) =
      (affine8FPFMarkerSet S).map (dvsAffinePerm a b).toEmbedding := by
  let Q := S.map (dvsAffinePerm a b).toEmbedding
  have hcardQ : Q.card = S.card := by simp [Q]
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hsum_four (hcard : S.card = 4) :
      ∑ z ∈ Q, z = (a : F8) * ∑ z ∈ S, z := by
    dsimp [Q]
    rw [sum_map_dvsAffinePerm, hcard]
    simp only [nsmul_eq_mul]
    linear_combination 2 * b * htwo
  have hplane :
      (Q.card = 4 ∧ ∑ z ∈ Q, z = 0) ↔
        (S.card = 4 ∧ ∑ z ∈ S, z = 0) := by
    constructor
    · rintro ⟨hc, hs⟩
      have hc' : S.card = 4 := by simpa [hcardQ] using hc
      refine ⟨hc', ?_⟩
      rw [hsum_four hc'] at hs
      exact (mul_eq_zero.mp hs).resolve_left (Units.ne_zero a)
    · rintro ⟨hc, hs⟩
      refine ⟨by simpa [hcardQ], ?_⟩
      rw [hsum_four hc, hs, mul_zero]
  by_cases hp : S.card = 4 ∧ ∑ z ∈ S, z = 0
  · have hpQ := hplane.mpr hp
    change affine8FPFMarkerSet Q =
      (affine8FPFMarkerSet S).map (dvsAffinePerm a b).toEmbedding
    rw [affine8FPFMarkerSet, if_pos hpQ, affine8FPFMarkerSet, if_pos hp,
      map_compl_equiv]
  · have hpQ : ¬(Q.card = 4 ∧ ∑ z ∈ Q, z = 0) :=
      fun h => hp (hplane.mp h)
    by_cases hc2 : S.card = 2
    · have hc2Q : Q.card = 2 := by simpa [hcardQ]
      change affine8FPFMarkerSet Q =
        (affine8FPFMarkerSet S).map (dvsAffinePerm a b).toEmbedding
      rw [affine8FPFMarkerSet, if_neg hpQ, if_pos hc2Q,
        affine8FPFMarkerSet, if_neg hp, if_pos hc2]
      dsimp [Q]
      exact affine8Translate_map_affine_of_card_two a b S hc2
    · have hc2Q : Q.card ≠ 2 := by simpa [hcardQ]
      by_cases hc4 : S.card = 4
      · have hc4Q : Q.card = 4 := by simpa [hcardQ]
        have hs0 : ∑ z ∈ S, z ≠ 0 := fun hs => hp ⟨hc4, hs⟩
        have hq0 : ∑ z ∈ Q, z ≠ 0 := fun hq => hpQ ⟨hc4Q, hq⟩
        change affine8FPFMarkerSet Q =
          (affine8FPFMarkerSet S).map (dvsAffinePerm a b).toEmbedding
        simp [affine8FPFMarkerSet, hs0, hq0, hc2, hc2Q, hc4, hc4Q]
      · have hc4Q : Q.card ≠ 4 := by simpa [hcardQ]
        change affine8FPFMarkerSet Q =
          (affine8FPFMarkerSet S).map (dvsAffinePerm a b).toEmbedding
        rw [affine8FPFMarkerSet, if_neg hpQ, if_neg hc2Q, if_neg hc4Q,
          affine8FPFMarkerSet, if_neg hp, if_neg hc2, if_neg hc4]
        dsimp [Q]
        exact (map_compl_equiv (dvsAffinePerm a b) S).symm

private theorem DVSAGL18Natural_le_fpfMarker_sym :
    DVSAGL18Natural ≤ Sym DVSAGL18FixedPointFreeMap := by
  rw [DVSAGL18Natural, Subgroup.closure_le]
  rintro sigma ⟨a, b, rfl⟩ x
  apply affine8Support_injective
  rw [affine8Support_fpfMarker, affine8Support_rightAct,
    affine8Support_rightAct, affine8Support_fpfMarker,
    affine8Pullback_relabel_affine]
  exact affine8FPFMarkerSet_map_affine _ _ _

private theorem affine8FPFMarkerSet_ne_self (S : Finset F8) :
    affine8FPFMarkerSet S ≠ S := by
  by_cases hp : S.card = 4 ∧ ∑ z ∈ S, z = 0
  · rw [affine8FPFMarkerSet, if_pos hp]
    exact finset_compl_ne_self S
  by_cases hc2 : S.card = 2
  · rw [affine8FPFMarkerSet, if_neg hp, if_pos hc2]
    intro heq
    have hsum_ne : ∑ z ∈ S, z ≠ 0 := by
      intro hzero
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
        hxy, not_false_eq_true] at hzero
      apply hxy
      have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
      linear_combination hzero - y * htwo
    have hv_ne : (affine8MarkerUnit : F8) * ∑ z ∈ S, z ≠ 0 :=
      mul_ne_zero (Units.ne_zero affine8MarkerUnit) hsum_ne
    obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hc2
    subst S
    have hsum : ∑ z ∈ ({x, y} : Finset F8), z = x + y := by
      rw [Finset.sum_insert (by simpa using hxy), Finset.sum_singleton]
    rw [hsum] at heq
    rw [hsum] at hv_ne
    have hswap :
        (affine8MarkerUnit : F8) * (x + y) = 0 ∨
          (affine8MarkerUnit : F8) * (x + y) = x + y := by
      have hxmem : x ∈ affine8Translate
          ((affine8MarkerUnit : F8) * (x + y)) {x, y} := by
        rw [heq]
        simp
      rw [affine8Translate] at hxmem
      rcases Finset.mem_map.mp hxmem with ⟨z, hz, hzval⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · left
        simp at hzval
        rw [hzval, mul_zero]
      · right
        simp at hzval
        have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
        linear_combination hzval - z * htwo
    rcases hswap with hzero | hone
    · exact hv_ne (by simpa using hzero)
    · have hsum0 : x + y ≠ 0 := by
        intro h
        apply hxy
        have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
        linear_combination h - y * htwo
      have hc1 : (affine8MarkerUnit : F8) = 1 := by
        apply mul_right_cancel₀ hsum0
        simpa using hone
      exact affine8MarkerUnit_ne_one hc1
  by_cases hc4 : S.card = 4
  · rw [affine8FPFMarkerSet, if_neg hp, if_neg hc2, if_pos hc4]
    intro h
    have : S.card = 0 := by rw [← h]; simp
    omega
  · rw [affine8FPFMarkerSet, if_neg hp, if_neg hc2, if_neg hc4]
    exact finset_compl_ne_self S

/-- The structural degree-eight affine marker has no fixed Boolean row. -/
theorem DVSAGL18FixedPointFreeMap_fpf :
    FixedPointFree DVSAGL18FixedPointFreeMap := by
  intro x hx
  apply affine8FPFMarkerSet_ne_self (affine8Support x)
  have := congrArg affine8Support hx
  simpa using this

private theorem fpfMarker_sym_le_marker_sym :
    Sym DVSAGL18FixedPointFreeMap ≤ Sym affine8Marker := by
  intro sigma hsigma x
  apply affine8Support_injective
  let S := affine8Support x
  let Q := S.map (affine8Pullback sigma).toEmbedding
  have hcardQ : Q.card = S.card := by simp [Q]
  have heq : affine8FPFMarkerSet Q =
      (affine8FPFMarkerSet S).map (affine8Pullback sigma).toEmbedding := by
    have h := congrArg affine8Support (hsigma x)
    simpa [S, Q, affine8Support_rightAct] using h
  rw [affine8Support_marker, affine8Support_rightAct,
    affine8Support_rightAct, affine8Support_marker]
  change affine8MarkerSet Q =
    (affine8MarkerSet S).map (affine8Pullback sigma).toEmbedding
  have hplane_iff :
      (Q.card = 4 ∧ ∑ z ∈ Q, z = 0) ↔
        (S.card = 4 ∧ ∑ z ∈ S, z = 0) := by
    constructor
    · intro hQ
      by_contra hp
      have hS4 : S.card = 4 := by simpa [hcardQ] using hQ.1
      have hS2 : S.card ≠ 2 := by omega
      rw [affine8FPFMarkerSet, if_pos hQ,
        affine8FPFMarkerSet, if_neg hp, if_neg hS2, if_pos hS4] at heq
      have hc := congrArg Finset.card heq
      simp [Finset.card_compl, card_affineF8, hQ.1] at hc
    · intro hp
      by_contra hQ
      have hQ4 : Q.card = 4 := by simpa [hcardQ] using hp.1
      have hQ2 : Q.card ≠ 2 := by omega
      rw [affine8FPFMarkerSet, if_neg hQ, if_neg hQ2, if_pos hQ4,
        affine8FPFMarkerSet, if_pos hp] at heq
      have hc := congrArg Finset.card heq
      simp [Finset.card_compl, card_affineF8, hp.1] at hc
  by_cases hp : S.card = 4 ∧ ∑ z ∈ S, z = 0
  · have hQplane := hplane_iff.mpr hp
    simp only [affine8MarkerSet, if_pos hp, if_pos hQplane]
    rfl
  · have hQnp : ¬(Q.card = 4 ∧ ∑ z ∈ Q, z = 0) :=
      fun hQ => hp (hplane_iff.mp hQ)
    by_cases hc2 : S.card = 2
    · have hc2Q : Q.card = 2 := by simpa [hcardQ]
      simp only [affine8MarkerSet, if_neg hp, if_pos hc2,
        if_neg hQnp, if_pos hc2Q,
        affine8FPFMarkerSet] at heq ⊢
      exact heq
    · have hc2Q : Q.card ≠ 2 := by simpa [hcardQ]
      simp only [affine8MarkerSet, if_neg hp, if_neg hc2,
        if_neg hQnp, if_neg hc2Q]
      exact (map_compl_equiv (affine8Pullback sigma) S).symm

/-- Exact same-ground symmetry theorem for the structural FPF transition. -/
theorem Sym_DVSAGL18FixedPointFreeMap :
    Sym DVSAGL18FixedPointFreeMap = DVSAGL18Natural :=
  le_antisymm (fun sigma hsigma => by
    rw [← sym_affine8Marker]
    exact fpfMarker_sym_le_marker_sym hsigma)
    DVSAGL18Natural_le_fpfMarker_sym

/-- Internal exact FPF certificate for the literal natural `AGL(1,8)` action. -/
theorem DVSAGL18_fixedPointFreeRepresentable :
    FixedPointFreeRepresentable DVSAGL18Natural :=
  ⟨DVSAGL18FixedPointFreeMap, Sym_DVSAGL18FixedPointFreeMap,
    DVSAGL18FixedPointFreeMap_fpf⟩

/-! ## A fixed-point-free exact marker for `AΓL(1,8)`

For a three-set `S={x,y,z}`, put
`r(S)=(xy+xz+yz)⁴`.  This is the square root of the second elementary
symmetric function.  The important point is that it is an affine covariant in
characteristic two:

`r(aS^[2^k]+b) = a*r(S)^[2^k]+b`.

Thus sending a three-set to the singleton containing `r(S)`, and complementing
all other layers, is semilinear-equivariant and fixed-point-free.  Conversely,
the three-set identity recovers, after centering and scaling, one of the three
Frobenius powers. -/

def affine8SecondElementary (S : Finset F8) : F8 :=
  (∏ z ∈ S, (Polynomial.X - Polynomial.C z)).coeff 1

def affine8TripleRoot (S : Finset F8) : F8 :=
  affine8SecondElementary S ^ 4

theorem affine8SecondElementary_three (x y z : F8)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    affine8SecondElementary {x, y, z} = x * y + x * z + y * z := by
  simp [affine8SecondElementary, hxy, hxz, hyz]
  ring_nf
  simp [Polynomial.coeff_C]

def affine8SemilinearFPFMarkerSet (S : Finset F8) : Finset F8 :=
  if S.card = 3 then {affine8TripleRoot S} else Sᶜ

/-- The structural fixed-point-free transition for the literal natural
`AΓL(1,8)` action. -/
noncomputable def DVSAGammaL18FixedPointFreeMap : BoolSeq 8 → BoolSeq 8 :=
  fun x => affine8Row (affine8SemilinearFPFMarkerSet (affine8Support x))

@[simp] private theorem affine8Support_semilinearMarker (x : BoolSeq 8) :
    affine8Support (DVSAGammaL18FixedPointFreeMap x) =
      affine8SemilinearFPFMarkerSet (affine8Support x) := by
  simp [DVSAGammaL18FixedPointFreeMap]

theorem affine8TripleRoot_map_affine (a : F8ˣ) (b : F8)
    (S : Finset F8) (hS : S.card = 3) :
    affine8TripleRoot (S.map (dvsAffinePerm a b).toEmbedding) =
      dvsAffinePerm a b (affine8TripleRoot S) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  have haxy : dvsAffinePerm a b x ≠ dvsAffinePerm a b y :=
    (dvsAffinePerm a b).injective.ne hxy
  have haxz : dvsAffinePerm a b x ≠ dvsAffinePerm a b z :=
    (dvsAffinePerm a b).injective.ne hxz
  have hayz : dvsAffinePerm a b y ≠ dvsAffinePerm a b z :=
    (dvsAffinePerm a b).injective.ne hyz
  have haxy' : (a : F8) * x + b ≠ (a : F8) * y + b := haxy
  have haxz' : (a : F8) * x + b ≠ (a : F8) * z + b := haxz
  have hayz' : (a : F8) * y + b ≠ (a : F8) * z + b := hayz
  rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]
  change affine8TripleRoot
      {(a : F8) * x + b, (a : F8) * y + b, (a : F8) * z + b} =
    (a : F8) * affine8TripleRoot {x, y, z} + b
  rw [affine8TripleRoot, affine8TripleRoot,
    affine8SecondElementary_three _ _ _ haxy' haxz' hayz',
    affine8SecondElementary_three _ _ _ hxy hxz hyz]
  change (((((a : F8) * x + b) * ((a : F8) * y + b) +
      ((a : F8) * x + b) * ((a : F8) * z + b) +
      ((a : F8) * y + b) * ((a : F8) * z + b))) ^ 4) =
    (a : F8) * ((x * y + x * z + y * z) ^ 4) + b
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have ha8 : (a : F8) ^ 8 = a := by
    rw [← card_affineF8]
    exact FiniteField.pow_card (a : F8)
  have hb8 : b ^ 8 = b := by
    rw [← card_affineF8]
    exact FiniteField.pow_card b
  have hinner :
      ((a : F8) * x + b) * ((a : F8) * y + b) +
          ((a : F8) * x + b) * ((a : F8) * z + b) +
          ((a : F8) * y + b) * ((a : F8) * z + b) =
        (a : F8) ^ 2 * (x * y + x * z + y * z) + b ^ 2 := by
    linear_combination htwo *
      (b ^ 2 + (a : F8) * b * (x + y + z))
  rw [hinner]
  change ((a : F8) ^ 2 * (x * y + x * z + y * z) + b ^ 2) ^ (2 ^ 2) = _
  rw [add_pow_char_pow, mul_pow]
  norm_num [← pow_mul]
  rw [ha8, hb8]

private theorem affine8SemilinearFPFMarkerSet_map_affine
    (a : F8ˣ) (b : F8) (S : Finset F8) :
    affine8SemilinearFPFMarkerSet
        (S.map (dvsAffinePerm a b).toEmbedding) =
      (affine8SemilinearFPFMarkerSet S).map
        (dvsAffinePerm a b).toEmbedding := by
  have hcard : (S.map (dvsAffinePerm a b).toEmbedding).card = S.card := by simp
  by_cases hS : S.card = 3
  · have hQ : (S.map (dvsAffinePerm a b).toEmbedding).card = 3 := by
      simpa [hcard]
    simp only [affine8SemilinearFPFMarkerSet, if_pos hS, if_pos hQ,
      Finset.map_singleton]
    rw [affine8TripleRoot_map_affine a b S hS]
    rfl
  · have hQ : (S.map (dvsAffinePerm a b).toEmbedding).card ≠ 3 := by
      simpa [hcard]
    simp only [affine8SemilinearFPFMarkerSet, if_neg hS, if_neg hQ]
    exact (map_compl_equiv (dvsAffinePerm a b) S).symm

set_option maxHeartbeats 800000 in
theorem affine8TripleRoot_map_frobeniusInv
    (S : Finset F8) (hS : S.card = 3) :
    affine8TripleRoot (S.map frobeniusF8.symm.toEmbedding) =
      frobeniusF8.symm (affine8TripleRoot S) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  have hxy' : x ^ 4 ≠ y ^ 4 := frobeniusF8.symm.injective.ne hxy
  have hxz' : x ^ 4 ≠ z ^ 4 := frobeniusF8.symm.injective.ne hxz
  have hyz' : y ^ 4 ≠ z ^ 4 := frobeniusF8.symm.injective.ne hyz
  rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]
  change affine8TripleRoot {x ^ 4, y ^ 4, z ^ 4} =
    (affine8TripleRoot {x, y, z}) ^ 4
  rw [affine8TripleRoot, affine8TripleRoot,
    affine8SecondElementary_three _ _ _ hxy' hxz' hyz',
    affine8SecondElementary_three _ _ _ hxy hxz hyz]
  have hbase :
      x ^ 4 * y ^ 4 + x ^ 4 * z ^ 4 + y ^ 4 * z ^ 4 =
        (x * y + x * z + y * z) ^ 4 := by
    change _ = (x * y + x * z + y * z) ^ (2 ^ 2)
    rw [add_pow_char_pow, add_pow_char_pow]
    ring
  rw [hbase]

private theorem affine8SemilinearFPFMarkerSet_map_frobeniusInv
    (S : Finset F8) :
    affine8SemilinearFPFMarkerSet (S.map frobeniusF8.symm.toEmbedding) =
      (affine8SemilinearFPFMarkerSet S).map frobeniusF8.symm.toEmbedding := by
  have hcard : (S.map frobeniusF8.symm.toEmbedding).card = S.card := by simp
  by_cases hS : S.card = 3
  · have hQ : (S.map frobeniusF8.symm.toEmbedding).card = 3 := by simpa [hcard]
    simp only [affine8SemilinearFPFMarkerSet, if_pos hS, if_pos hQ,
      Finset.map_singleton]
    rw [affine8TripleRoot_map_frobeniusInv S hS]
    rfl
  · have hQ : (S.map frobeniusF8.symm.toEmbedding).card ≠ 3 := by simpa [hcard]
    simp only [affine8SemilinearFPFMarkerSet, if_neg hS, if_neg hQ]
    exact (map_compl_equiv frobeniusF8.symm S).symm

private theorem affine8Pullback_relabel_frobenius :
    affine8Pullback dvsAGammaL18Frobenius = frobeniusF8.symm := by
  ext z
  simp [affine8Pullback, dvsAGammaL18Frobenius, dvsRelabel]

private theorem DVSAGL18Natural_le_semilinearMarker_sym :
    DVSAGL18Natural ≤ Sym DVSAGammaL18FixedPointFreeMap := by
  rw [DVSAGL18Natural, Subgroup.closure_le]
  rintro sigma ⟨a, b, rfl⟩ x
  apply affine8Support_injective
  rw [affine8Support_semilinearMarker, affine8Support_rightAct,
    affine8Support_rightAct, affine8Support_semilinearMarker,
    affine8Pullback_relabel_affine]
  exact affine8SemilinearFPFMarkerSet_map_affine _ _ _

private theorem DVSAGammaL18Natural_le_semilinearMarker_sym :
    DVSAGammaL18Natural ≤ Sym DVSAGammaL18FixedPointFreeMap := by
  rw [DVSAGammaL18Natural, Subgroup.closure_le]
  rintro sigma (hsigma | rfl)
  · exact DVSAGL18Natural_le_semilinearMarker_sym hsigma
  · intro x
    apply affine8Support_injective
    rw [affine8Support_semilinearMarker, affine8Support_rightAct,
      affine8Support_rightAct, affine8Support_semilinearMarker,
      affine8Pullback_relabel_frobenius]
    exact affine8SemilinearFPFMarkerSet_map_frobeniusInv _

private theorem affine8SemilinearFPFMarkerSet_ne_self (S : Finset F8) :
    affine8SemilinearFPFMarkerSet S ≠ S := by
  by_cases hS : S.card = 3
  · rw [affine8SemilinearFPFMarkerSet, if_pos hS]
    intro h
    have := congrArg Finset.card h
    simp [hS] at this
  · rw [affine8SemilinearFPFMarkerSet, if_neg hS]
    exact finset_compl_ne_self S

/-- The semilinear structural marker has no fixed Boolean row. -/
theorem DVSAGammaL18FixedPointFreeMap_fpf :
    FixedPointFree DVSAGammaL18FixedPointFreeMap := by
  intro x hx
  apply affine8SemilinearFPFMarkerSet_ne_self (affine8Support x)
  simpa using congrArg affine8Support hx

private theorem semilinearMarker_triple_covariant
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym DVSAGammaL18FixedPointFreeMap)
    (x y z : F8) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    affine8Pullback sigma ((x * y + x * z + y * z) ^ 4) =
      ((affine8Pullback sigma x * affine8Pullback sigma y +
        affine8Pullback sigma x * affine8Pullback sigma z +
        affine8Pullback sigma y * affine8Pullback sigma z) ^ 4) := by
  let S : Finset F8 := {x, y, z}
  let q := affine8Pullback sigma
  have hcardS : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz])]
    simp
  have hcardQ : (S.map q.toEmbedding).card = 3 := by simp [hcardS]
  have heq : affine8SemilinearFPFMarkerSet (S.map q.toEmbedding) =
      (affine8SemilinearFPFMarkerSet S).map q.toEmbedding := by
    have h := congrArg affine8Support (hsigma (affine8Row S))
    simpa [S, q, affine8Support_rightAct] using h
  simp only [affine8SemilinearFPFMarkerSet, if_pos hcardS, if_pos hcardQ,
    Finset.map_singleton] at heq
  have hqxy : q x ≠ q y := q.injective.ne hxy
  have hqxz : q x ≠ q z := q.injective.ne hxz
  have hqyz : q y ≠ q z := q.injective.ne hyz
  rw [show S.map q.toEmbedding = {q x, q y, q z} by simp [S],
    affine8TripleRoot,
    affine8SecondElementary_three _ _ _ hqxy hqxz hqyz,
    affine8TripleRoot,
    affine8SecondElementary_three _ _ _ hxy hxz hyz] at heq
  exact Finset.singleton_injective heq.symm

private theorem semilinearMarker_centered_root_mul
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym DVSAGammaL18FixedPointFreeMap)
    (x y : F8) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    (affine8Pullback sigma ((x * y) ^ 4) + affine8Pullback sigma 0) ^ 2 =
      (affine8Pullback sigma x + affine8Pullback sigma 0) *
        (affine8Pullback sigma y + affine8Pullback sigma 0) := by
  have hcov := semilinearMarker_triple_covariant sigma hsigma 0 x y
    (Ne.symm hx) (Ne.symm hy) hxy
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hpow8 (t : F8) : t ^ 8 = t := by
    rw [← card_affineF8]
    exact FiniteField.pow_card t
  simp only [zero_mul, zero_add] at hcov
  let A := affine8Pullback sigma 0 * affine8Pullback sigma x +
    affine8Pullback sigma 0 * affine8Pullback sigma y +
    affine8Pullback sigma x * affine8Pullback sigma y
  rw [hcov]
  change (A ^ 4 + affine8Pullback sigma 0) ^ 2 = _
  have hleft : (A ^ 4 + affine8Pullback sigma 0) ^ 2 =
      A ^ 8 + affine8Pullback sigma 0 ^ 2 := by
    change (A ^ 4 + affine8Pullback sigma 0) ^ (2 ^ 1) = _
    rw [add_pow_char_pow]
    ring
  rw [hleft, hpow8]
  dsimp [A]
  ring

theorem semilinearMarker_sym_pullback_semilinear
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym DVSAGammaL18FixedPointFreeMap) :
    ∃ k : Fin 3, ∃ (a : F8ˣ) (b : F8),
      affine8Pullback sigma =
        match k.1 with
        | 0 => dvsAffinePerm a b
        | 1 => dvsAffinePerm a b * frobeniusF8
        | _ => dvsAffinePerm a b * frobeniusF8.symm := by
  let q := affine8Pullback sigma
  let b : F8 := q 0
  have ha0 : q 1 + b ≠ 0 := by
    intro h
    have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
    have : q 1 = q 0 := by
      dsimp [b] at h
      linear_combination h - q 0 * htwo
    exact zero_ne_one (q.injective this).symm
  let a : F8ˣ := Units.mk0 (q 1 + b) ha0
  let M : F8 → F8 := fun x => (a⁻¹ : F8ˣ) * (q x + b)
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hMzero : M 0 = 0 := by
    dsimp [M, b]
    linear_combination (a⁻¹ : F8ˣ) * q 0 * htwo
  have hMone : M 1 = 1 := by
    change ((a⁻¹ : F8ˣ) : F8) * (a : F8) = 1
    simp
  have hMinj : Function.Injective M := by
    intro x y h
    dsimp [M] at h
    have h' : q x + b = q y + b := mul_left_cancel₀ (Units.ne_zero a⁻¹) h
    exact q.injective (add_right_cancel h')
  have hroot (x y : F8) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
      M ((x * y) ^ 4) ^ 2 = M x * M y := by
    have h := semilinearMarker_centered_root_mul sigma hsigma x y hx hy hxy
    dsimp [M]
    have ha : ((a⁻¹ : F8ˣ) : F8) ^ 2 * ((a : F8) ^ 2) = 1 := by simp
    calc
      (((a⁻¹ : F8ˣ) : F8) * (q ((x * y) ^ 4) + b)) ^ 2 =
          ((a⁻¹ : F8ˣ) : F8) ^ 2 *
            (q ((x * y) ^ 4) + b) ^ 2 := by ring
      _ = ((a⁻¹ : F8ˣ) : F8) ^ 2 * ((q x + b) * (q y + b)) := by rw [h]
      _ = (((a⁻¹ : F8ˣ) : F8) * (q x + b)) *
            (((a⁻¹ : F8ˣ) : F8) * (q y + b)) := by ring
  have hMsq (x : F8) : M (x ^ 2) = M x ^ 2 := by
    by_cases hx0 : x = 0
    · subst x; simp [hMzero]
    by_cases hx1 : x = 1
    · subst x; simp [hMone]
    have h := hroot (x ^ 2) 1 (pow_ne_zero _ hx0) one_ne_zero
      (fun heq => hx1 (by
        rcases sq_eq_one_iff.mp heq with h | h
        · exact h
        · have hm : (-1 : F8) = 1 := by linear_combination -htwo
          simpa [hm] using h))
    have hx8 : x ^ 8 = x := by rw [← card_affineF8]; exact FiniteField.pow_card x
    rw [mul_one, hMone, mul_one] at h
    norm_num [← pow_mul] at h
    rw [hx8] at h
    exact h.symm
  have hMmul (x y : F8) : M (x * y) = M x * M y := by
    by_cases hx0 : x = 0
    · subst x; simp [hMzero]
    by_cases hy0 : y = 0
    · subst y; simp [hMzero]
    by_cases hxy : x = y
    · subst y
      simpa [pow_two] using hMsq x
    have h := hroot x y hx0 hy0 hxy
    have ht : M ((x * y) ^ 4) ^ 2 = M (x * y) := by
      rw [← hMsq]
      have hp : ((x * y) ^ 4) ^ 2 = x * y := by
        rw [← pow_mul]
        norm_num
        rw [← card_affineF8]
        exact FiniteField.pow_card (x * y)
      rw [hp]
    exact ht ▸ h
  let MU : F8ˣ →* F8ˣ :=
    { toFun := fun u => Units.mk0 (M u) (fun h =>
          Units.ne_zero u (hMinj (by simpa [hMzero] using h)))
      map_one' := Units.ext hMone
      map_mul' := fun u v => Units.ext (hMmul u v) }
  let c : F8 := affine8MarkerUnit
  let d : F8 := M c
  have hc0 : c ≠ 0 := Units.ne_zero affine8MarkerUnit
  have hc1 : c ≠ 1 := affine8MarkerUnit_ne_one
  have hd0 : d ≠ 0 := fun h => hc0 (hMinj (by simpa [d, hMzero] using h))
  have hd1 : d ≠ 1 := fun h => hc1 (hMinj (by simpa [d, hMone] using h))
  have hspecial := semilinearMarker_triple_covariant sigma hsigma 1 c (c + 1)
  have hcplus0 : c + 1 ≠ 0 := by
    intro h
    apply hc1
    linear_combination h - htwo
  have hcplus1 : c + 1 ≠ 1 := by
    intro h
    apply hc0
    linear_combination h
  have hccplus : c ≠ c + 1 := by
    intro h
    have : (0 : F8) = 1 := add_left_cancel (show c + 0 = c + 1 by simpa using h)
    exact zero_ne_one this
  specialize hspecial hc1.symm hcplus1.symm hccplus
  have hcubic : c ^ 3 = c + 1 := affine8MarkerUnit_cubic
  have hnormSecond :
      M (1 * c + 1 * (c + 1) + c * (c + 1)) =
        M 1 * M c + M 1 * M (c + 1) + M c * M (c + 1) := by
    let E := 1 * c + 1 * (c + 1) + c * (c + 1)
    let A := q 1 * q c + q 1 * q (c + 1) + q c * q (c + 1)
    have hp8 (t : F8) : t ^ 8 = t := by
      rw [← card_affineF8]
      exact FiniteField.pow_card t
    have hspec : q (E ^ 4) = A ^ 4 := by simpa [E, A, q] using hspecial
    have hME : M (E ^ 4) ^ 2 = M E := by
      rw [← hMsq]
      have he : (E ^ 4) ^ 2 = E := by
        rw [← pow_mul]
        norm_num
        exact hp8 E
      rw [he]
    rw [← hME]
    dsimp [M]
    rw [hspec]
    have hA : (A ^ 4 + b) ^ 2 = A + b ^ 2 := by
      change (A ^ 4 + b) ^ (2 ^ 1) = _
      rw [add_pow_char_pow]
      ring_nf
      rw [hp8]
    rw [mul_pow, hA]
    dsimp [A, a, b, q]
    field_simp
    linear_combination -htwo * ((a⁻¹ : F8ˣ) : F8) ^ 2 *
      ((affine8Pullback sigma 0) ^ 2 +
        affine8Pullback sigma 0 * affine8Pullback sigma 1 +
        affine8Pullback sigma 0 * affine8Pullback sigma c +
        affine8Pullback sigma 0 * affine8Pullback sigma (c + 1))
  have hdpoly : d ^ 5 = d + d ^ 3 + d ^ 4 := by
    have hec : c + (c + 1) + c * (c + 1) = c ^ 5 := by
      linear_combination hcubic * c ^ 2 +
        htwo * (c + 1 - c ^ 4 - c ^ 5) +
        hcubic + htwo * (c + c ^ 2 + c ^ 4)
    have hn := hnormSecond
    simp only [one_mul] at hn
    rw [hec] at hn
    change M (c ^ 5) = M 1 * M c + M 1 * M (c + 1) +
      M c * M (c + 1) at hn
    rw [hMone, show M c = d from rfl, one_mul] at hn
    simp only [one_mul] at hn
    change M (c ^ 5) = d + M (c + 1) + d * M (c + 1) at hn
    rw [← hcubic, show M (c ^ 3) = d ^ 3 by
      rw [show c ^ 3 = c * c ^ 2 by ring, hMmul, hMsq]
      ring] at hn
    have hleft : M (c ^ 5) = d ^ 5 := by
      rw [show c ^ 5 = c * c ^ 4 by ring, hMmul,
        show c ^ 4 = (c ^ 2) ^ 2 by ring, hMsq, hMsq]
      ring
    rw [hleft] at hn
    simpa [pow_succ] using (show d ^ 5 = d + d ^ 3 + d ^ 4 by
      calc
        d ^ 5 = d + d ^ 3 + d * d ^ 3 := hn
        _ = d + d ^ 3 + d ^ 4 := by ring)
  have hdcubic : d ^ 3 = d + 1 := by
    have hfac0 : d * ((d + 1) * (d ^ 3 + d + 1)) = 0 := by
      linear_combination hdpoly + htwo * (d * (d + 1) * (d ^ 2 + 1))
    have hfac : (d + 1) * (d ^ 3 + d + 1) = 0 :=
      (mul_eq_zero.mp hfac0).resolve_left hd0
    have hz := (mul_eq_zero.mp hfac).resolve_left (by
      intro h
      apply hd1
      linear_combination h - htwo)
    linear_combination hz - htwo * (d + 1)
  have hroots : d = c ∨ d = c ^ 2 ∨ d = c ^ 4 := by
    have hprod : (d + c) * (d + c ^ 2) * (d + c ^ 4) = 0 := by
      have hc7 : c ^ 7 = 1 := by
        apply mul_left_cancel₀ hc0
        change c * c ^ 7 = c * 1
        rw [show c * c ^ 7 = c ^ 8 by ring, mul_one, ← card_affineF8]
        exact FiniteField.pow_card c
      have root_aux (C D : F8) (hC : C ^ 3 = C + 1)
          (hD : D ^ 3 = D + 1) (hC7 : C ^ 7 = 1) :
          (D + C) * (D + C ^ 2) * (D + C ^ 4) = 0 := by
        linear_combination hD +
          (C ^ 4 + C ^ 3 * D + C ^ 2 * D + C ^ 2 + C * D ^ 2 +
            C * D + C + D + 1) * hC +
          (C ^ 3 * D + C ^ 2 * D ^ 2 + C ^ 2 * D + C ^ 2 +
            C * D ^ 2 + C * D + C + D + 1) * htwo
      exact root_aux c d hcubic hdcubic hc7
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; linear_combination h - c * htwo
      · right; left; linear_combination h - c ^ 2 * htwo
    · right; right; linear_combination h - c ^ 4 * htwo
  have hMform : (∀ x, M x = x) ∨ (∀ x, M x = x ^ 2) ∨
      (∀ x, M x = x ^ 4) := by
    have hMUc : MU affine8MarkerUnit = Units.mk0 d hd0 := Units.ext rfl
    rcases hroots with hd | hd | hd
    · left
      intro x
      by_cases hx : x = 0
      · subst x; exact hMzero
      let u : F8ˣ := Units.mk0 x hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
        (affine8MarkerUnit_generates u)
      have hmU := map_zpow MU affine8MarkerUnit n
      rw [hn] at hmU
      have hm := congrArg (fun v : F8ˣ => (v : F8)) hmU
      change M x = (((MU affine8MarkerUnit) ^ n : F8ˣ) : F8) at hm
      rw [hMUc] at hm
      have hxn : x = c ^ n := by
        simpa [u, c] using congrArg (fun v : F8ˣ => (v : F8)) hn.symm
      simpa [hd, hxn] using hm
    · right; left
      intro x
      by_cases hx : x = 0
      · subst x; simp [hMzero]
      let u : F8ˣ := Units.mk0 x hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
        (affine8MarkerUnit_generates u)
      have hmU := map_zpow MU affine8MarkerUnit n
      rw [hn] at hmU
      have hm := congrArg (fun v : F8ˣ => (v : F8)) hmU
      change M x = (((MU affine8MarkerUnit) ^ n : F8ˣ) : F8) at hm
      rw [hMUc] at hm
      have hxn : x = c ^ n := by
        simpa [u, c] using congrArg (fun v : F8ˣ => (v : F8)) hn.symm
      calc
        M x = (c ^ (2 : Nat)) ^ n := by simpa [hd] using hm
        _ = (c ^ (2 : Int)) ^ n :=
          congrArg (fun t : F8 => t ^ n) (zpow_natCast c 2).symm
        _ = c ^ ((2 : Int) * n) := (zpow_mul c 2 n).symm
        _ = c ^ (n * (2 : Int)) := by rw [mul_comm]
        _ = (c ^ n) ^ (2 : Int) := zpow_mul c n 2
        _ = (c ^ n) ^ (2 : Nat) := zpow_natCast _ 2
        _ = x ^ 2 := by rw [hxn]
    · right; right
      intro x
      by_cases hx : x = 0
      · subst x; simp [hMzero]
      let u : F8ˣ := Units.mk0 x hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
        (affine8MarkerUnit_generates u)
      have hmU := map_zpow MU affine8MarkerUnit n
      rw [hn] at hmU
      have hm := congrArg (fun v : F8ˣ => (v : F8)) hmU
      change M x = (((MU affine8MarkerUnit) ^ n : F8ˣ) : F8) at hm
      rw [hMUc] at hm
      have hxn : x = c ^ n := by
        simpa [u, c] using congrArg (fun v : F8ˣ => (v : F8)) hn.symm
      calc
        M x = (c ^ (4 : Nat)) ^ n := by simpa [hd] using hm
        _ = (c ^ (4 : Int)) ^ n :=
          congrArg (fun t : F8 => t ^ n) (zpow_natCast c 4).symm
        _ = c ^ ((4 : Int) * n) := (zpow_mul c 4 n).symm
        _ = c ^ (n * (4 : Int)) := by rw [mul_comm]
        _ = (c ^ n) ^ (4 : Int) := zpow_mul c n 4
        _ = (c ^ n) ^ (4 : Nat) := zpow_natCast _ 4
        _ = x ^ 4 := by rw [hxn]
  rcases hMform with hM | hM | hM
  · refine ⟨⟨0, by norm_num⟩, a, b, ?_⟩
    ext x
    have hx := hM x
    dsimp [M] at hx
    change q x = (a : F8) * x + b
    have h := congrArg (fun t : F8 => (a : F8) * t) hx
    simp at h
    calc
      q x = (q x + b) + b := by
        rw [add_assoc, ← two_mul, htwo, zero_mul, add_zero]
      _ = (a : F8) * x + b := by rw [h]
  · refine ⟨⟨1, by norm_num⟩, a, b, ?_⟩
    ext x
    have hx := hM x
    dsimp [M] at hx
    change q x = (a : F8) * (x ^ 2) + b
    have h := congrArg (fun t : F8 => (a : F8) * t) hx
    simp at h
    calc
      q x = (q x + b) + b := by
        rw [add_assoc, ← two_mul, htwo, zero_mul, add_zero]
      _ = (a : F8) * x ^ 2 + b := by rw [h]
  · refine ⟨⟨2, by norm_num⟩, a, b, ?_⟩
    ext x
    have hx := hM x
    dsimp [M] at hx
    change q x = (a : F8) * (x ^ 4) + b
    have h := congrArg (fun t : F8 => (a : F8) * t) hx
    simp at h
    calc
      q x = (q x + b) + b := by
        rw [add_assoc, ← two_mul, htwo, zero_mul, add_zero]
      _ = (a : F8) * x ^ 4 + b := by rw [h]

private theorem affine8Relabel_frobeniusInv :
    dvsRelabel dvsF8EquivFin8 frobeniusF8.symm =
      dvsAGammaL18Frobenius.symm := by
  ext i
  obtain ⟨x, rfl⟩ := dvsF8EquivFin8.surjective i
  simp [dvsRelabel, dvsAGammaL18Frobenius]

private theorem semilinearMarker_sym_le_DVSAGammaL18Natural :
    Sym DVSAGammaL18FixedPointFreeMap ≤ DVSAGammaL18Natural := by
  intro sigma hsigma
  obtain ⟨k, a, b, hform⟩ :=
    semilinearMarker_sym_pullback_semilinear sigma hsigma
  have haff : dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b) ∈
      DVSAGammaL18Natural :=
    DVSAGL18Natural_le_DVSAGammaL18Natural
      (dvsAffinePerm_mem_DVSAGL18Natural a b)
  have hinv : sigma.symm ∈ DVSAGammaL18Natural := by
    rw [← affine8Relabel_pullback sigma, hform]
    have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
    rcases hk with hk | hk | hk
    · simp [hk]
      exact haff
    · simp only [hk]
      rw [dvsRelabel_mul]
      exact DVSAGammaL18Natural.mul_mem haff dvsAGammaL18Frobenius_mem
    · simp only [hk]
      rw [dvsRelabel_mul, affine8Relabel_frobeniusInv]
      exact DVSAGammaL18Natural.mul_mem haff
        (DVSAGammaL18Natural.inv_mem dvsAGammaL18Frobenius_mem)
  have h := DVSAGammaL18Natural.inv_mem hinv
  change sigma ∈ DVSAGammaL18Natural at h
  exact h

/-- Exact same-ground symmetry theorem for the structural semilinear FPF map. -/
theorem Sym_DVSAGammaL18FixedPointFreeMap :
    Sym DVSAGammaL18FixedPointFreeMap = DVSAGammaL18Natural :=
  le_antisymm semilinearMarker_sym_le_DVSAGammaL18Natural
    DVSAGammaL18Natural_le_semilinearMarker_sym

/-- Internal exact FPF certificate for the natural `AΓL(1,8)` action. -/
theorem DVSAGammaL18_fixedPointFreeRepresentable :
    FixedPointFreeRepresentable DVSAGammaL18Natural :=
  ⟨DVSAGammaL18FixedPointFreeMap,
    Sym_DVSAGammaL18FixedPointFreeMap,
    DVSAGammaL18FixedPointFreeMap_fpf⟩

private theorem affine8Marker_has_fixed_point :
    ∃ x : BoolSeq 8, affine8Marker x = x := by
  let c : F8 := affine8MarkerUnit
  let S : Finset F8 := {0, 1, c, c + 1}
  have hc0 : c ≠ 0 := Units.ne_zero affine8MarkerUnit
  have hc1 : c ≠ 1 := affine8MarkerUnit_ne_one
  have hc10 : c + 1 ≠ 0 := by
    intro h
    apply hc1
    have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
    linear_combination h - htwo
  have hc11 : c + 1 ≠ 1 := by
    intro h
    apply hc0
    linear_combination h
  have hcc1 : c ≠ c + 1 := by
    intro h
    have h' : c + 0 = c + 1 := by simpa using h
    have : (0 : F8) = 1 := add_left_cancel h'
    exact zero_ne_one this
  have hnot0 : 0 ∉ ({1, c, c + 1} : Finset F8) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨zero_ne_one, fun h => hc0 h.symm,
      fun h => hc10 h.symm⟩
  have hnot1 : 1 ∉ ({c, c + 1} : Finset F8) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hc1 h.symm, fun h => hc11 h.symm⟩
  have hnotc : c ∉ ({c + 1} : Finset F8) := by
    simpa only [Finset.mem_singleton] using hcc1
  have hcard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hnot0,
      Finset.card_insert_of_notMem hnot1,
      Finset.card_insert_of_notMem hnotc]
    simp
  have hsum : ∑ z ∈ S, z = 0 := by
    have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
    dsimp [S]
    rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1,
      Finset.sum_insert hnotc]
    simp only [Finset.sum_singleton, zero_add]
    linear_combination (c + 1) * htwo
  refine ⟨affine8Row S, ?_⟩
  apply affine8Support_injective
  rw [affine8Support_marker, affine8Support_row]
  rw [affine8MarkerSet, if_pos ⟨hcard, hsum⟩]

private theorem affine8Marker_fixed_card
    (x : BoolSeq 8) (hx : affine8Marker x = x) :
    x.lambda.card = 2 ∨ x.lambda.card = 4 := by
  let S := affine8Support x
  have heq : affine8MarkerSet S = S := by
    have := congrArg affine8Support hx
    simpa [S] using this
  have hcardSupport : S.card = x.lambda.card := by
    simp [S, affine8Support]
  by_cases hp : S.card = 4 ∧ ∑ z ∈ S, z = 0
  · right
    simpa [← hcardSupport] using hp.1
  · by_cases htwo : S.card = 2
    · left
      simpa [← hcardSupport] using htwo
    · rw [affine8MarkerSet, if_neg hp, if_neg htwo] at heq
      exact (finset_compl_ne_self S heq).elim

private theorem symmetryBreakingFixedPointType_affine8Marker : SymmetryBreakingFixedPointType affine8Marker := by
  refine ⟨affine8Marker_has_fixed_point, ?_⟩
  intro x hx
  rcases affine8Marker_fixed_card x hx with htwo | hfour
  · obtain ⟨sigma, hsigma, hne, hmove⟩ :=
      nontrivial_layer_motion_of_transitive DVSAGL18Natural
        DVSAGL18Natural_transitive 2 (by norm_num) (by norm_num) x htwo
    exact ⟨sigma, by simpa [sym_affine8Marker] using hsigma, hne, hmove⟩
  · obtain ⟨sigma, hsigma, hne, hmove⟩ :=
      nontrivial_layer_motion_of_transitive DVSAGL18Natural
        DVSAGL18Natural_transitive 4 (by norm_num) (by norm_num) x hfour
    exact ⟨sigma, by simpa [sym_affine8Marker] using hsigma, hne, hmove⟩

/-- The structural `F_8` marker is an unconditional symmetry-breaking fixed-point representation of
the literal affine action. -/
theorem DVSAGL18_structural_symmetryBreakingFixedPoint :
    SymmetryBreakingFixedPointRepresentable DVSAGL18Natural :=
  ⟨affine8Marker, sym_affine8Marker, symmetryBreakingFixedPointType_affine8Marker⟩

/-- The affine degree-eight DVS terminal, closed by the structural `F_8`
marker rather than by finite permutation enumeration. -/
theorem DVSAGL18_actual_exception_terminal :
    Representable DVSAGL18Natural →
      SymmetryBreakingFixedPointRepresentable DVSAGL18Natural := by
  intro _
  exact DVSAGL18_structural_symmetryBreakingFixedPoint

end

end BooleanFixedPointSymmetry.DanusTransitive

import PermGroupBoolean.Q2.Q2
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open PermGroupBoolean
open scoped BigOperators

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BoolSeq
open BooleanQ2

noncomputable section

local instance : Fintype (GaloisField 2 3) := Fintype.ofFinite _
local instance : DecidableEq (GaloisField 2 3) := Classical.decEq _

/-- The degree-8 field used for the canonical literal `AΓL(1,8)` action. -/
abbrev F8 := GaloisField 2 3

private theorem card_F8 : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

/-- The affine permutation `x ↦ a*x+b` on a field. -/
noncomputable def dvsAffinePerm {F : Type*} [Field F]
    (a : Fˣ) (b : F) : Equiv.Perm F where
  toFun x := (a : F) * x + b
  invFun y := (a⁻¹ : Fˣ) * (y - b)
  left_inv := by
    intro x
    simp [sub_eq_add_neg, add_assoc, add_comm]
  right_inv := by
    intro y
    simp [sub_eq_add_neg, mul_add, add_comm]

/-- Transport a permutation to the fixed literal `Fin n` ground. -/
noncomputable def dvsRelabel {X : Type*} {n : ℕ}
    (e : X ≃ Fin n) (σ : Equiv.Perm X) : Equiv.Perm (Fin n) :=
  e.symm.trans (σ.trans e)

theorem dvsRelabel_mul {X : Type*} {n : ℕ}
    (e : X ≃ Fin n) (σ τ : Equiv.Perm X) :
    dvsRelabel e (σ * τ) = dvsRelabel e σ * dvsRelabel e τ := by
  ext i
  simp [dvsRelabel]

/-- A fixed relabelling of the affine line over `F8` onto `Fin 8`. -/
noncomputable def dvsF8EquivFin8 : F8 ≃ Fin 8 :=
  (Fintype.equivFin F8).trans (finCongr card_F8)

/-- All affine maps over `F8`, transported to `Fin 8`. -/
noncomputable def canonicalAGL18Generators : Set (Equiv.Perm (Fin 8)) :=
  {σ | ∃ (a : F8ˣ) (b : F8), σ = dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b)}

/-- The literal affine action `AGL(1,8)` on the repository ground `Fin 8`. -/
noncomputable def canonicalAGL18Natural : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure canonicalAGL18Generators

/-- The field Frobenius `x ↦ x²`, with inverse `x ↦ x⁴`. -/
noncomputable def frobeniusF8 : F8 ≃ F8 where
  toFun x := x ^ 2
  invFun x := x ^ 4
  left_inv x := by
    change (x ^ 2) ^ 4 = x
    rw [← pow_mul]
    norm_num
    rw [← card_F8]
    exact FiniteField.pow_card x
  right_inv x := by
    change (x ^ 4) ^ 2 = x
    rw [← pow_mul]
    norm_num
    rw [← card_F8]
    exact FiniteField.pow_card x

/-- Frobenius relabelled onto the same literal `Fin 8` ground. -/
noncomputable def canonicalAGammaL18Frobenius : Equiv.Perm (Fin 8) :=
  dvsRelabel dvsF8EquivFin8 frobeniusF8

/-- The rebuilt old DVS literal natural action `AΓL(1,8)` on `Fin 8`. -/
noncomputable def canonicalAGammaL18Natural :
    Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure
    ((canonicalAGL18Natural : Set (Equiv.Perm (Fin 8))) ∪
      {canonicalAGammaL18Frobenius})

/-- Every displayed affine map belongs to the named affine closure. -/
theorem dvsAffinePerm_mem_canonicalAGL18Natural (a : F8ˣ) (b : F8) :
    dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b) ∈
      canonicalAGL18Natural := by
  apply Subgroup.subset_closure
  exact ⟨a, b, rfl⟩

/-- The affine subgroup is contained in its semilinear extension. -/
theorem canonicalAGL18Natural_le_canonicalAGammaL18Natural :
    canonicalAGL18Natural ≤ canonicalAGammaL18Natural := by
  intro σ hσ
  apply Subgroup.subset_closure
  exact Or.inl hσ

/-- The adjoined Frobenius belongs to the semilinear closure. -/
theorem canonicalAGammaL18Frobenius_mem :
    canonicalAGammaL18Frobenius ∈ canonicalAGammaL18Natural := by
  apply Subgroup.subset_closure
  exact Or.inr (Set.mem_singleton _)

private theorem exists_marker_unit :
    ∃ c : F8ˣ,
      (c : F8) ^ 3 = (c : F8) + 1 ∧
      ∀ u : F8ˣ, u ∈ Subgroup.zpowers c := by
  obtain ⟨z, hzorder⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := F8ˣ)
  have hcard : Nat.card F8ˣ = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_F8]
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

private noncomputable def markerUnit : F8ˣ :=
  Classical.choose exists_marker_unit

private theorem markerUnit_cubic :
    (markerUnit : F8) ^ 3 = (markerUnit : F8) + 1 :=
  (Classical.choose_spec exists_marker_unit).1

private theorem markerUnit_generates (u : F8ˣ) :
    u ∈ Subgroup.zpowers markerUnit :=
  (Classical.choose_spec exists_marker_unit).2 u

private theorem markerUnit_ne_one :
    (markerUnit : F8) ≠ 1 := by
  intro h
  have hcubic := markerUnit_cubic
  rw [h] at hcubic
  have : (1 : F8) = 0 := by linear_combination -hcubic
  exact one_ne_zero this

/-- Public alias for the chosen cubic marker unit used by the canonical
`AΓL(1,8)` finite certificate. -/
noncomputable def canonicalAGammaL18MarkerUnit : F8ˣ := markerUnit

/-- The public cubic equation satisfied by the chosen marker unit. -/
theorem canonicalAGammaL18MarkerUnit_cubic :
    (canonicalAGammaL18MarkerUnit : F8) ^ 3 =
      (canonicalAGammaL18MarkerUnit : F8) + 1 :=
  markerUnit_cubic

/-- Every unit of `F8` is an integral power of the chosen marker unit. -/
theorem canonicalAGammaL18MarkerUnit_generates (u : F8ˣ) :
    u ∈ Subgroup.zpowers canonicalAGammaL18MarkerUnit :=
  markerUnit_generates u

/-- The chosen marker unit is not `1`. -/
theorem canonicalAGammaL18MarkerUnit_ne_one :
    (canonicalAGammaL18MarkerUnit : F8) ≠ 1 :=
  markerUnit_ne_one

/-- The support of a Boolean row, viewed as a finite subset of `F8`. -/
private def affine8Support (x : BoolSeq 8) : Finset F8 :=
  x.lambda.map dvsF8EquivFin8.symm.toEmbedding

/-- The Boolean row of a finite subset of `F8`. -/
private def affine8Row (S : Finset F8) : BoolSeq 8 :=
  fun i => decide (dvsF8EquivFin8.symm i ∈ S)

@[simp] private theorem affine8Support_row (S : Finset F8) :
    affine8Support (affine8Row S) = S := by
  ext z
  simp [affine8Support, affine8Row]

@[simp] private theorem affine8Row_support (x : BoolSeq 8) :
    affine8Row (affine8Support x) = x := by
  funext i
  simp [affine8Row, affine8Support]

private theorem affine8Support_injective :
    Function.Injective affine8Support := by
  intro x y h
  rw [← affine8Row_support x, ← affine8Row_support y, h]

private noncomputable def affine8Pullback
    (sigma : Equiv.Perm (Fin 8)) : Equiv.Perm F8 :=
  dvsF8EquivFin8.trans (sigma.symm.trans dvsF8EquivFin8.symm)

private theorem affine8Support_rightAct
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

private theorem affine8Relabel_pullback
    (sigma : Equiv.Perm (Fin 8)) :
    dvsRelabel dvsF8EquivFin8 (affine8Pullback sigma) = sigma.symm := by
  ext i
  obtain ⟨z, rfl⟩ := dvsF8EquivFin8.surjective i
  simp [dvsRelabel, affine8Pullback]

/-- The second elementary symmetric coefficient of the support polynomial. -/
def canonicalAGammaL18SecondElementary (S : Finset F8) : F8 :=
  (∏ z ∈ S, (Polynomial.X - Polynomial.C z)).coeff 1

/-- The triple-root covariant `r(S)=e₂(S)^4`. -/
def canonicalAGammaL18TripleRoot (S : Finset F8) : F8 :=
  canonicalAGammaL18SecondElementary S ^ 4

private theorem canonicalAGammaL18SecondElementary_three
    (x y z : F8) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    canonicalAGammaL18SecondElementary {x, y, z} = x * y + x * z + y * z := by
  simp [canonicalAGammaL18SecondElementary, hxy, hxz, hyz]
  ring_nf
  simp [Polynomial.coeff_C]

/-- Closed form of the second elementary coefficient on a 3-set of distinct
field points. -/
theorem canonicalAGammaL18SecondElementary_three_eq
    (x y z : F8) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    canonicalAGammaL18SecondElementary {x, y, z} = x * y + x * z + y * z :=
  canonicalAGammaL18SecondElementary_three x y z hxy hxz hyz

/-- On a 3-set, the packet is the singleton at the triple root; elsewhere it is
empty. -/
def canonicalAGammaL18PacketD (S : Finset F8) : Finset F8 :=
  if S.card = 3 then {canonicalAGammaL18TripleRoot S} else ∅

/-- The support-level semilinear marker: 3-sets go to `PacketD`, every other
layer is complemented. -/
def canonicalAGammaL18MarkerSet (S : Finset F8) : Finset F8 :=
  if S.card = 3 then canonicalAGammaL18PacketD S else Sᶜ

/-- The canonical literal fixed-point-free map for `AΓL(1,8)`. -/
noncomputable def canonicalAGammaL18FixedPointFreeMap : BoolSeq 8 → BoolSeq 8 :=
  fun x => affine8Row (canonicalAGammaL18MarkerSet (affine8Support x))

@[simp] private theorem affine8Support_canonicalAGammaL18FixedPointFreeMap
    (x : BoolSeq 8) :
    affine8Support (canonicalAGammaL18FixedPointFreeMap x) =
      canonicalAGammaL18MarkerSet (affine8Support x) := by
  simp [canonicalAGammaL18FixedPointFreeMap, canonicalAGammaL18MarkerSet,
    canonicalAGammaL18PacketD]

@[simp] private theorem map_compl_equiv
    (q : Equiv.Perm F8) (S : Finset F8) :
    Sᶜ.map q.toEmbedding = (S.map q.toEmbedding)ᶜ := by
  ext z
  simp

private theorem tripleRoot_map_affine (a : F8ˣ) (b : F8)
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGammaL18TripleRoot (S.map (dvsAffinePerm a b).toEmbedding) =
      dvsAffinePerm a b (canonicalAGammaL18TripleRoot S) := by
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
  change canonicalAGammaL18TripleRoot
      {(a : F8) * x + b, (a : F8) * y + b, (a : F8) * z + b} =
    (a : F8) * canonicalAGammaL18TripleRoot {x, y, z} + b
  rw [canonicalAGammaL18TripleRoot, canonicalAGammaL18TripleRoot,
    canonicalAGammaL18SecondElementary_three _ _ _ haxy' haxz' hayz',
    canonicalAGammaL18SecondElementary_three _ _ _ hxy hxz hyz]
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have ha8 : (a : F8) ^ 8 = a := by
    rw [← card_F8]
    exact FiniteField.pow_card (a : F8)
  have hb8 : b ^ 8 = b := by
    rw [← card_F8]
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

/-- Triple-root affine covariance on the canonical `F8` support model. -/
theorem canonicalAGammaL18TripleRoot_map_affine
    (a : F8ˣ) (b : F8) (S : Finset F8) (hS : S.card = 3) :
    canonicalAGammaL18TripleRoot (S.map (dvsAffinePerm a b).toEmbedding) =
      dvsAffinePerm a b (canonicalAGammaL18TripleRoot S) :=
  tripleRoot_map_affine a b S hS

private theorem markerSet_map_affine
    (a : F8ˣ) (b : F8) (S : Finset F8) :
    canonicalAGammaL18MarkerSet (S.map (dvsAffinePerm a b).toEmbedding) =
      (canonicalAGammaL18MarkerSet S).map
        (dvsAffinePerm a b).toEmbedding := by
  have hcard : (S.map (dvsAffinePerm a b).toEmbedding).card = S.card := by
    simp
  by_cases hS : S.card = 3
  · have hQ : (S.map (dvsAffinePerm a b).toEmbedding).card = 3 := by
      simpa [hcard]
    simp only [canonicalAGammaL18MarkerSet, if_pos hS, if_pos hQ,
      canonicalAGammaL18PacketD, Finset.map_singleton]
    rw [tripleRoot_map_affine a b S hS]
    rfl
  · have hQ : (S.map (dvsAffinePerm a b).toEmbedding).card ≠ 3 := by
      simpa [hcard]
    simp only [canonicalAGammaL18MarkerSet, if_neg hS, if_neg hQ]
    exact (map_compl_equiv (dvsAffinePerm a b) S).symm

set_option maxHeartbeats 800000 in
private theorem tripleRoot_map_frobeniusInv
    (S : Finset F8) (hS : S.card = 3) :
    canonicalAGammaL18TripleRoot (S.map frobeniusF8.symm.toEmbedding) =
      frobeniusF8.symm (canonicalAGammaL18TripleRoot S) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  have hxy' : x ^ 4 ≠ y ^ 4 := frobeniusF8.symm.injective.ne hxy
  have hxz' : x ^ 4 ≠ z ^ 4 := frobeniusF8.symm.injective.ne hxz
  have hyz' : y ^ 4 ≠ z ^ 4 := frobeniusF8.symm.injective.ne hyz
  rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]
  change canonicalAGammaL18TripleRoot {x ^ 4, y ^ 4, z ^ 4} =
    (canonicalAGammaL18TripleRoot {x, y, z}) ^ 4
  rw [canonicalAGammaL18TripleRoot, canonicalAGammaL18TripleRoot,
    canonicalAGammaL18SecondElementary_three _ _ _ hxy' hxz' hyz',
    canonicalAGammaL18SecondElementary_three _ _ _ hxy hxz hyz]
  have hbase :
      x ^ 4 * y ^ 4 + x ^ 4 * z ^ 4 + y ^ 4 * z ^ 4 =
        (x * y + x * z + y * z) ^ 4 := by
    change _ = (x * y + x * z + y * z) ^ (2 ^ 2)
    rw [add_pow_char_pow, add_pow_char_pow]
    ring
  rw [hbase]

private theorem markerSet_map_frobeniusInv
    (S : Finset F8) :
    canonicalAGammaL18MarkerSet (S.map frobeniusF8.symm.toEmbedding) =
      (canonicalAGammaL18MarkerSet S).map frobeniusF8.symm.toEmbedding := by
  have hcard : (S.map frobeniusF8.symm.toEmbedding).card = S.card := by simp
  by_cases hS : S.card = 3
  · have hQ : (S.map frobeniusF8.symm.toEmbedding).card = 3 := by simpa [hcard]
    simp only [canonicalAGammaL18MarkerSet, if_pos hS, if_pos hQ,
      canonicalAGammaL18PacketD, Finset.map_singleton]
    rw [tripleRoot_map_frobeniusInv S hS]
    rfl
  · have hQ : (S.map frobeniusF8.symm.toEmbedding).card ≠ 3 := by simpa [hcard]
    simp only [canonicalAGammaL18MarkerSet, if_neg hS, if_neg hQ]
    exact (map_compl_equiv frobeniusF8.symm S).symm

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

private theorem affine8Pullback_relabel_frobenius :
    affine8Pullback canonicalAGammaL18Frobenius = frobeniusF8.symm := by
  ext z
  simp [affine8Pullback, canonicalAGammaL18Frobenius, dvsRelabel]

private theorem canonicalAGL18Natural_le_marker_sym :
    canonicalAGL18Natural ≤ Sym canonicalAGammaL18FixedPointFreeMap := by
  rw [canonicalAGL18Natural, Subgroup.closure_le]
  rintro sigma ⟨a, b, rfl⟩ x
  apply affine8Support_injective
  rw [affine8Support_canonicalAGammaL18FixedPointFreeMap, affine8Support_rightAct,
    affine8Support_rightAct, affine8Support_canonicalAGammaL18FixedPointFreeMap,
    affine8Pullback_relabel_affine]
  exact markerSet_map_affine _ _ _

private theorem canonicalAGammaL18Natural_le_marker_sym :
    canonicalAGammaL18Natural ≤ Sym canonicalAGammaL18FixedPointFreeMap := by
  rw [canonicalAGammaL18Natural, Subgroup.closure_le]
  rintro sigma (hsigma | rfl)
  · exact canonicalAGL18Natural_le_marker_sym hsigma
  · intro x
    apply affine8Support_injective
    rw [affine8Support_canonicalAGammaL18FixedPointFreeMap, affine8Support_rightAct,
      affine8Support_rightAct, affine8Support_canonicalAGammaL18FixedPointFreeMap,
      affine8Pullback_relabel_frobenius]
    exact markerSet_map_frobeniusInv _

private theorem markerSet_ne_self (S : Finset F8) :
    canonicalAGammaL18MarkerSet S ≠ S := by
  by_cases hS : S.card = 3
  · rw [canonicalAGammaL18MarkerSet, if_pos hS, canonicalAGammaL18PacketD, if_pos hS]
    intro h
    have := congrArg Finset.card h
    simp [hS] at this
  · rw [canonicalAGammaL18MarkerSet, if_neg hS]
    intro h
    have hmem := congrArg (fun T : Finset F8 => (0 : F8) ∈ T) h
    simp at hmem

/-- The canonical semilinear marker has no Boolean fixed point. -/
theorem canonicalAGammaL18FixedPointFreeMap_fpf :
    FixedPointFree canonicalAGammaL18FixedPointFreeMap := by
  intro x hx
  apply markerSet_ne_self (affine8Support x)
  simpa using congrArg affine8Support hx

private theorem semilinearMarker_triple_covariant
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym canonicalAGammaL18FixedPointFreeMap)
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
  have heq : canonicalAGammaL18MarkerSet (S.map q.toEmbedding) =
      (canonicalAGammaL18MarkerSet S).map q.toEmbedding := by
    have h := congrArg affine8Support (hsigma (affine8Row S))
    simpa [S, q, affine8Support_rightAct] using h
  simp only [canonicalAGammaL18MarkerSet, if_pos hcardS, if_pos hcardQ,
    canonicalAGammaL18PacketD, Finset.map_singleton] at heq
  have hqxy : q x ≠ q y := q.injective.ne hxy
  have hqxz : q x ≠ q z := q.injective.ne hxz
  have hqyz : q y ≠ q z := q.injective.ne hyz
  rw [show S.map q.toEmbedding = {q x, q y, q z} by simp [S],
    canonicalAGammaL18TripleRoot,
    canonicalAGammaL18SecondElementary_three _ _ _ hqxy hqxz hqyz,
    canonicalAGammaL18TripleRoot,
    canonicalAGammaL18SecondElementary_three _ _ _ hxy hxz hyz] at heq
  exact Finset.singleton_injective heq.symm

private theorem semilinearMarker_centered_root_mul
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym canonicalAGammaL18FixedPointFreeMap)
    (x y : F8) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    (affine8Pullback sigma ((x * y) ^ 4) + affine8Pullback sigma 0) ^ 2 =
      (affine8Pullback sigma x + affine8Pullback sigma 0) *
        (affine8Pullback sigma y + affine8Pullback sigma 0) := by
  have hcov := semilinearMarker_triple_covariant sigma hsigma 0 x y
    (Ne.symm hx) (Ne.symm hy) hxy
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hpow8 (t : F8) : t ^ 8 = t := by
    rw [← card_F8]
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

private theorem sym_pullback_semilinear
    (sigma : Equiv.Perm (Fin 8))
    (hsigma : sigma ∈ Sym canonicalAGammaL18FixedPointFreeMap) :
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
    have hx8 : x ^ 8 = x := by rw [← card_F8]; exact FiniteField.pow_card x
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
        rw [← card_F8]
        exact FiniteField.pow_card (x * y)
      rw [hp]
    exact ht ▸ h
  let MU : F8ˣ →* F8ˣ :=
    { toFun := fun u => Units.mk0 (M u) (fun h =>
          Units.ne_zero u (hMinj (by simpa [hMzero] using h)))
      map_one' := Units.ext hMone
      map_mul' := fun u v => Units.ext (hMmul u v) }
  let c : F8 := markerUnit
  let d : F8 := M c
  have hc0 : c ≠ 0 := Units.ne_zero markerUnit
  have hc1 : c ≠ 1 := markerUnit_ne_one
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
    have h' : c + 0 = c + 1 := by
      rw [add_zero]
      exact h
    have : (0 : F8) = 1 := add_left_cancel h'
    exact zero_ne_one this
  specialize hspecial hc1.symm hcplus1.symm hccplus
  have hcubic : c ^ 3 = c + 1 := markerUnit_cubic
  have hnormSecond :
      M (1 * c + 1 * (c + 1) + c * (c + 1)) =
        M 1 * M c + M 1 * M (c + 1) + M c * M (c + 1) := by
    let E := 1 * c + 1 * (c + 1) + c * (c + 1)
    let A := q 1 * q c + q 1 * q (c + 1) + q c * q (c + 1)
    have hp8 (t : F8) : t ^ 8 = t := by
      rw [← card_F8]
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
    calc
      d ^ 5 = d + d ^ 3 + d * d ^ 3 := hn
      _ = d + d ^ 3 + d ^ 4 := by ring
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
        rw [show c * c ^ 7 = c ^ 8 by ring, mul_one, ← card_F8]
        exact FiniteField.pow_card c
      have root_aux (C D : F8) (hC : C ^ 3 = C + 1)
          (hD : D ^ 3 = D + 1) (_hC7 : C ^ 7 = 1) :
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
    have hMUc : MU markerUnit = Units.mk0 d hd0 := Units.ext rfl
    rcases hroots with hd | hd | hd
    · left
      intro x
      by_cases hx : x = 0
      · subst x; exact hMzero
      let u : F8ˣ := Units.mk0 x hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (markerUnit_generates u)
      have hmU := map_zpow MU markerUnit n
      rw [hn] at hmU
      have hm := congrArg (fun v : F8ˣ => (v : F8)) hmU
      change M x = (((MU markerUnit) ^ n : F8ˣ) : F8) at hm
      rw [hMUc] at hm
      have hxn : x = c ^ n := by
        simpa [u, c] using congrArg (fun v : F8ˣ => (v : F8)) hn.symm
      simpa [hd, hxn] using hm
    · right; left
      intro x
      by_cases hx : x = 0
      · subst x; simp [hMzero]
      let u : F8ˣ := Units.mk0 x hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (markerUnit_generates u)
      have hmU := map_zpow MU markerUnit n
      rw [hn] at hmU
      have hm := congrArg (fun v : F8ˣ => (v : F8)) hmU
      change M x = (((MU markerUnit) ^ n : F8ˣ) : F8) at hm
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
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (markerUnit_generates u)
      have hmU := map_zpow MU markerUnit n
      rw [hn] at hmU
      have hm := congrArg (fun v : F8ˣ => (v : F8)) hmU
      change M x = (((MU markerUnit) ^ n : F8ˣ) : F8) at hm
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
      canonicalAGammaL18Frobenius.symm := by
  ext i
  obtain ⟨x, rfl⟩ := dvsF8EquivFin8.surjective i
  simp [dvsRelabel, canonicalAGammaL18Frobenius]

private theorem sym_marker_le_canonicalAGammaL18Natural :
    Sym canonicalAGammaL18FixedPointFreeMap ≤ canonicalAGammaL18Natural := by
  intro sigma hsigma
  obtain ⟨k, a, b, hform⟩ := sym_pullback_semilinear sigma hsigma
  have haff : dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b) ∈
      canonicalAGammaL18Natural :=
    canonicalAGL18Natural_le_canonicalAGammaL18Natural
      (dvsAffinePerm_mem_canonicalAGL18Natural a b)
  have hinv : sigma.symm ∈ canonicalAGammaL18Natural := by
    rw [← affine8Relabel_pullback sigma, hform]
    have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
    rcases hk with hk | hk | hk
    · simp [hk]
      exact haff
    · simp only [hk]
      rw [dvsRelabel_mul]
      exact canonicalAGammaL18Natural.mul_mem haff canonicalAGammaL18Frobenius_mem
    · simp only [hk]
      rw [dvsRelabel_mul, affine8Relabel_frobeniusInv]
      exact canonicalAGammaL18Natural.mul_mem haff
        (canonicalAGammaL18Natural.inv_mem canonicalAGammaL18Frobenius_mem)
  have h := canonicalAGammaL18Natural.inv_mem hinv
  change sigma ∈ canonicalAGammaL18Natural at h
  exact h

/-- Exact same-ground symmetry theorem for the canonical literal semilinear
marker. -/
theorem Sym_canonicalAGammaL18FixedPointFreeMap_eq_natural :
    Sym canonicalAGammaL18FixedPointFreeMap = canonicalAGammaL18Natural :=
  le_antisymm sym_marker_le_canonicalAGammaL18Natural
    canonicalAGammaL18Natural_le_marker_sym

/-- The rebuilt canonical literal `AΓL(1,8)` subgroup is fixed-point-free
representable by the semilinear marker map on `Fin 8`. -/
theorem canonicalAGammaL18_fixedPointFreeRepresentable :
    _root_.BooleanQ2.FPFRepresentable canonicalAGammaL18Natural := by
  exact ⟨canonicalAGammaL18FixedPointFreeMap,
    Sym_canonicalAGammaL18FixedPointFreeMap_eq_natural,
    canonicalAGammaL18FixedPointFreeMap_fpf⟩

/-- Any element of the canonical literal semilinear subgroup has inverse in one
of the three affine/Frobenius cosets on the same literal `Fin 8` action. This
is the reusable semilinear decomposition surface for refinements of the
canonical `AΓL(1,8)` witness. -/
theorem mem_canonicalAGammaL18Natural_decompose_inv
    {σ : Equiv.Perm (Fin 8)} (hσ : σ ∈ canonicalAGammaL18Natural) :
    ∃ k : Fin 3, ∃ (a : F8ˣ) (b : F8),
      σ.symm =
        match k.1 with
        | 0 => dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b)
        | 1 => dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b) *
            canonicalAGammaL18Frobenius
        | _ => dvsRelabel dvsF8EquivFin8 (dvsAffinePerm a b) *
            canonicalAGammaL18Frobenius.symm := by
  have hsigma : σ ∈ Sym canonicalAGammaL18FixedPointFreeMap := by
    rw [Sym_canonicalAGammaL18FixedPointFreeMap_eq_natural]
    exact hσ
  obtain ⟨k, a, b, hform⟩ := sym_pullback_semilinear σ hsigma
  refine ⟨k, a, b, ?_⟩
  rw [← affine8Relabel_pullback σ, hform]
  have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
  rcases hk with hk | hk | hk
  · simp [hk]
  · simp [hk, dvsRelabel_mul]
    rfl
  · simp [hk, dvsRelabel_mul, affine8Relabel_frobeniusInv]

end

end PermGroupBoolean.Q2fpf.FiniteCerts

import PermGroupBoolean.SymmetryBreakingFixedPoint.SymmetryBreakingFixedPointDirect_n5_uncovered
import PermGroupBoolean.SymmetryBreakingFixedPoint.CyclicSymmetryBreakingFixedPoint_Polymorphic
import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitiveM9
import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitivePGammaL28
import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitivePGL29
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Named affine actions in the DVS exception list

This file names the four affine actions in the Dalla Volta--Siemons `LST/LOE`
list which were missing from the primitive dispatcher.  Each definition fixes
an actual action on `Fin n`, not merely an abstract group isomorphism.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

noncomputable section

local instance dvsFintypeF8 : Fintype F8 := Fintype.ofFinite _
local instance dvsFintypeF9 : Fintype F9 := Fintype.ofFinite _
local instance dvsPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The affine permutation `x |-> a*x+b` of a field. -/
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

/-- Transport a permutation to a fixed `Fin n` ground. -/
noncomputable def dvsRelabel {X : Type*} {n : Nat}
    (e : X ≃ Fin n) (sigma : Equiv.Perm X) : Equiv.Perm (Fin n) :=
  e.symm.trans (sigma.trans e)

/-- All affine maps over `F`, transported to a fixed `Fin n` ground. -/
noncomputable def dvsAffineGenerators {F : Type*} [Field F] {n : Nat}
    (e : F ≃ Fin n) : Set (Equiv.Perm (Fin n)) :=
  {sigma | ∃ (a : Fˣ) (b : F), sigma = dvsRelabel e (dvsAffinePerm a b)}

private theorem card_DVSF8 : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

private theorem card_DVSF9 : Fintype.card F9 = 9 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
  norm_num

/-- A fixed relabeling of the affine line over `F_8` onto `Fin 8`. -/
noncomputable def dvsF8EquivFin8 : F8 ≃ Fin 8 :=
  (Fintype.equivFin F8).trans (finCongr card_DVSF8)

/-- The degree-eight action `2^3:7 = AGL(1,8)`. -/
noncomputable def DVSAGL18Natural : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (dvsAffineGenerators dvsF8EquivFin8)

/-- Frobenius on the affine line over `F_8`, on the same `Fin 8` ground. -/
noncomputable def dvsAGammaL18Frobenius : Equiv.Perm (Fin 8) :=
  dvsRelabel dvsF8EquivFin8 frobeniusF8

/-- The degree-eight action `2^3:7.3 = AGammaL(1,8)`. -/
noncomputable def DVSAGammaL18Natural : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure
    ((DVSAGL18Natural : Set (Equiv.Perm (Fin 8))) ∪ {dvsAGammaL18Frobenius})

/-- A fixed relabeling of the affine line over `F_9` onto `Fin 9`. -/
noncomputable def dvsF9EquivFin9 : F9 ≃ Fin 9 :=
  (Fintype.equivFin F9).trans (finCongr card_DVSF9)

/-- The degree-nine action `3^2:8 = AGL(1,9)`. -/
noncomputable def DVSAGL19Natural : Subgroup (Equiv.Perm (Fin 9)) :=
  Subgroup.closure (dvsAffineGenerators dvsF9EquivFin9)

/-- A fixed relabeling of the affine line over `F_5` onto `Fin 5`. -/
noncomputable def dvsF5EquivFin5 : ZMod 5 ≃ Fin 5 :=
  (Fintype.equivFin (ZMod 5)).trans (finCongr (by simp))

/-- The degree-five action `F20 = AGL(1,5)`. -/
noncomputable def DVSF20Natural : Subgroup (Equiv.Perm (Fin 5)) :=
  Subgroup.closure (dvsAffineGenerators dvsF5EquivFin5)

/-- All translations and all determinant-one linear equivalences on `F_3^2`,
transported to the fixed `Fin 9` ground. -/
noncomputable def dvsASL23Generators : Set (Equiv.Perm (Fin 9)) :=
  {sigma | ∃ b : M9Point, sigma = m9Relabel (Equiv.addRight b)} ∪
    {sigma | ∃ L : M9Point ≃ₗ[M9F3] M9Point,
      LinearEquiv.det L = 1 ∧ sigma = m9Relabel L.toEquiv}

/-- The standard full degree-nine action
`3^2:SL(2,3) = 3^2:2.L2(3) = ASL(2,3)`. -/
noncomputable def DVSASL23Natural : Subgroup (Equiv.Perm (Fin 9)) :=
  Subgroup.closure dvsASL23Generators

/-! ## Structural degree-nine affine action facts

The two remaining affine actions are handled through their two-transitive point
actions.  The arguments below stay on the field/vector models and are then
relabelled to the literal `Fin 9` ground. -/

theorem dvsRelabel_mul {X : Type*} {n : Nat} (e : X ≃ Fin n)
    (σ τ : Equiv.Perm X) :
    dvsRelabel e (σ * τ) = dvsRelabel e σ * dvsRelabel e τ := by
  ext i
  simp [dvsRelabel]

private theorem dvsAffineNatural_affine_mem {F : Type*} [Field F] {n : Nat}
    (e : F ≃ Fin n) (a : Fˣ) (b : F) :
    dvsRelabel e (dvsAffinePerm a b) ∈
      Subgroup.closure (dvsAffineGenerators e) :=
  Subgroup.subset_closure ⟨a, b, rfl⟩

theorem DVSASL23Natural_translation_mem (b : M9Point) :
    m9Relabel (Equiv.addRight b) ∈ DVSASL23Natural :=
  Subgroup.subset_closure (Or.inl ⟨b, rfl⟩)

theorem DVSASL23Natural_linear_mem (L : M9Point ≃ₗ[M9F3] M9Point)
    (hL : LinearEquiv.det L = 1) :
    m9Relabel L.toEquiv ∈ DVSASL23Natural :=
  Subgroup.subset_closure (Or.inr ⟨L, hL, rfl⟩)

private noncomputable def dvsScaleSecond (c : M9F3ˣ) :
    M9Point ≃ₗ[M9F3] M9Point where
  toFun x := (x.1, (c : M9F3) * x.2)
  invFun x := (x.1, (c⁻¹ : M9F3ˣ) * x.2)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · rfl
    · change (↑(c⁻¹) : M9F3) * ((c : M9F3) * y) = y
      rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · rfl
    · change (c : M9F3) * ((↑(c⁻¹) : M9F3) * y) = y
      rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    ext <;> simp [mul_add]
  map_smul' := by
    rintro a ⟨x, y⟩
    apply Prod.ext
    · rfl
    · change (c : M9F3) * (a * y) = a * ((c : M9F3) * y)
      ring

private theorem dvsScaleSecond_det (c : M9F3ˣ) :
    LinearEquiv.det (dvsScaleSecond c) = c := by
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd M9F3)]
  rw [Matrix.det_fin_two]
  have h00 : (LinearMap.toMatrix (Module.Basis.finTwoProd M9F3)
      (Module.Basis.finTwoProd M9F3)) (dvsScaleSecond c : M9Point →ₗ[M9F3] M9Point)
      0 0 = 1 := by
    rw [LinearMap.toMatrix_apply]
    rw [Module.Basis.finTwoProd_zero]
    change ((Module.Basis.finTwoProd M9F3).repr
      ((1, (c : M9F3) * 0) : M9Point)) 0 = 1
    rw [mul_zero]
    exact congrFun (Module.Basis.coe_finTwoProd_repr ((1, 0) : M9Point)) 0
  have h11 : (LinearMap.toMatrix (Module.Basis.finTwoProd M9F3)
      (Module.Basis.finTwoProd M9F3)) (dvsScaleSecond c : M9Point →ₗ[M9F3] M9Point)
      1 1 = (c : M9F3) := by
    rw [LinearMap.toMatrix_apply]
    rw [Module.Basis.finTwoProd_one]
    change ((Module.Basis.finTwoProd M9F3).repr
      ((0, (c : M9F3) * 1) : M9Point)) 1 = (c : M9F3)
    rw [mul_one]
    exact congrFun (Module.Basis.coe_finTwoProd_repr ((0, (c : M9F3)) : M9Point)) 1
  have h01 : (LinearMap.toMatrix (Module.Basis.finTwoProd M9F3)
      (Module.Basis.finTwoProd M9F3)) (dvsScaleSecond c : M9Point →ₗ[M9F3] M9Point)
      0 1 = 0 := by
    rw [LinearMap.toMatrix_apply]
    rw [Module.Basis.finTwoProd_one]
    change ((Module.Basis.finTwoProd M9F3).repr
      ((0, (c : M9F3) * 1) : M9Point)) 0 = 0
    rw [mul_one]
    exact congrFun (Module.Basis.coe_finTwoProd_repr ((0, (c : M9F3)) : M9Point)) 0
  have h10 : (LinearMap.toMatrix (Module.Basis.finTwoProd M9F3)
      (Module.Basis.finTwoProd M9F3)) (dvsScaleSecond c : M9Point →ₗ[M9F3] M9Point)
      1 0 = 0 := by
    rw [LinearMap.toMatrix_apply]
    rw [Module.Basis.finTwoProd_zero]
    change ((Module.Basis.finTwoProd M9F3).repr
      ((1, (c : M9F3) * 0) : M9Point)) 1 = 0
    rw [mul_zero]
    exact congrFun (Module.Basis.coe_finTwoProd_repr ((1, 0) : M9Point)) 1
  rw [h00, h11, h01, h10]
  ring

/-- Extend a nonzero vector to a basis and normalize the second column so that
the resulting linear equivalence has determinant one. -/
private theorem dvsSL23_exists_det_one_map_e1 (x : M9Point) (hx : x ≠ 0) :
    ∃ L : M9Point ≃ₗ[M9F3] M9Point,
      LinearEquiv.det L = 1 ∧ L (1, 0) = x := by
  have hdim : Module.finrank M9F3 M9Point = 2 := by
    simp [M9Point]
  have hspan : Submodule.span M9F3 {x} < (⊤ : Submodule M9F3 M9Point) := by
    rw [lt_top_iff_ne_top]
    intro heq
    have h := finrank_span_singleton (K := M9F3) hx
    rw [heq] at h
    have : Module.finrank M9F3 M9Point = 1 := by simpa using h
    omega
  obtain ⟨z, _, hz⟩ := SetLike.exists_of_lt hspan
  have hz0 : z ≠ 0 := by
    intro hz0
    subst z
    exact hz (Submodule.zero_mem _)
  have hxz : x ∉ Submodule.span M9F3 {z} := by
    intro hxmem
    rw [Submodule.mem_span_singleton] at hxmem
    obtain ⟨a, ha⟩ := hxmem
    by_cases ha0 : a = 0
    · apply hx
      rw [← ha, ha0, zero_smul]
    · apply hz
      rw [Submodule.mem_span_singleton]
      refine ⟨a⁻¹, ?_⟩
      rw [← ha]
      simp [ha0]
  have htail : LinearIndependent M9F3 (fun _ : Fin 1 => z) :=
    linearIndependent_unique_iff.mpr hz0
  have hli : LinearIndependent M9F3 (Fin.cons x (fun _ : Fin 1 => z)) := by
    apply htail.fin_cons
    simpa using hxz
  let b : Module.Basis (Fin 2) M9F3 M9Point :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simpa using hdim.symm)
  let e : M9Point ≃ₗ[M9F3] M9Point :=
    (Module.Basis.finTwoProd M9F3).equiv b (Equiv.refl (Fin 2))
  let s := dvsScaleSecond (LinearEquiv.det e)⁻¹
  let L := s.trans e
  refine ⟨L, ?_, ?_⟩
  · dsimp [L, s]
    rw [LinearEquiv.det_trans, dvsScaleSecond_det]
    simp
  · change e (s (1, 0)) = x
    have hs : s (1, 0) = (1, 0) := by simp [s, dvsScaleSecond]
    rw [hs, ← Module.Basis.finTwoProd_zero M9F3]
    calc
      e ((Module.Basis.finTwoProd M9F3) 0) = b 0 := by
        simpa only [e, Equiv.refl_apply] using
          Module.Basis.equiv_apply (Module.Basis.finTwoProd M9F3) 0 b
            (Equiv.refl (Fin 2))
      _ = x := by
        change basisOfLinearIndependentOfCardEqFinrank hli _ 0 = x
        rw [show
          ⇑(basisOfLinearIndependentOfCardEqFinrank hli
            (by simpa using hdim.symm)) =
              Fin.cons x (fun _ : Fin 1 => z) from
            coe_basisOfLinearIndependentOfCardEqFinrank hli _]
        simp

private theorem dvsAffineNatural_twoTransitive {F : Type*} [Field F]
    {n : Nat} (e : F ≃ Fin n) (i j k l : Fin n)
    (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ∈ Subgroup.closure (dvsAffineGenerators e) ∧
      σ i = k ∧ σ j = l := by
  let x := e.symm i
  let y := e.symm j
  let u := e.symm k
  let v := e.symm l
  have hxy : y - x ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply hij
    simpa [x, y] using (congrArg e h).symm
  have huv : v - u ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply hkl
    simpa [u, v] using (congrArg e h).symm
  let a : Fˣ := Units.mk0 ((v - u) / (y - x)) (div_ne_zero huv hxy)
  let b : F := u - (a : F) * x
  let σ := dvsRelabel e (dvsAffinePerm a b)
  refine ⟨σ, dvsAffineNatural_affine_mem e a b, ?_, ?_⟩
  · have hmap : dvsAffinePerm a b x = u := by
      change (a : F) * x + b = u
      dsimp [b]
      abel
    change e (dvsAffinePerm a b x) = k
    rw [hmap]
    simp [u]
  · have hmap : dvsAffinePerm a b y = v := by
      change (a : F) * y + b = v
      have ha : (a : F) * (y - x) = v - u := by
        simpa [a] using div_mul_cancel₀ (v - u) hxy
      calc
        (a : F) * y + b = (a : F) * ((y - x) + x) + b := by
          congr 2 <;> abel
        _ = (a : F) * (y - x) + (a : F) * x + b := by rw [mul_add]
        _ = (v - u) + (a : F) * x + b := by rw [ha]
        _ = v := by dsimp [b]; abel
    change e (dvsAffinePerm a b y) = l
    rw [hmap]
    simp [v]

theorem DVSAGL19Natural_twoTransitive (i j k l : Fin 9)
    (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin 9), σ ∈ DVSAGL19Natural ∧
      σ i = k ∧ σ j = l :=
  dvsAffineNatural_twoTransitive dvsF9EquivFin9 i j k l hij hkl

theorem DVSF20Natural_twoTransitive (i j k l : Fin 5)
    (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin 5), σ ∈ DVSF20Natural ∧
      σ i = k ∧ σ j = l :=
  dvsAffineNatural_twoTransitive dvsF5EquivFin5 i j k l hij hkl

theorem DVSASL23Natural_twoTransitive (i j k l : Fin 9)
    (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin 9), σ ∈ DVSASL23Natural ∧
      σ i = k ∧ σ j = l := by
  let x := m9PointEquivFin9.symm i
  let y := m9PointEquivFin9.symm j
  let u := m9PointEquivFin9.symm k
  let v := m9PointEquivFin9.symm l
  have hxy : y - x ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply hij
    simpa [x, y] using (congrArg m9PointEquivFin9 h).symm
  have huv : v - u ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply hkl
    simpa [u, v] using (congrArg m9PointEquivFin9 h).symm
  obtain ⟨Lx, hLxdet, hLx⟩ :=
    dvsSL23_exists_det_one_map_e1 (y - x) hxy
  obtain ⟨Ly, hLydet, hLy⟩ :=
    dvsSL23_exists_det_one_map_e1 (v - u) huv
  let L := Lx.symm.trans Ly
  have hLdet : LinearEquiv.det L = 1 := by
    dsimp [L]
    rw [LinearEquiv.det_trans, LinearEquiv.det_symm, hLydet]
    simp [hLxdet]
  have hLmap : L (y - x) = v - u := by
    change Ly (Lx.symm (y - x)) = v - u
    rw [← hLx, Lx.symm_apply_apply, hLy]
  let b := u - L x
  let σ := m9Relabel (Equiv.addRight b) * m9Relabel L.toEquiv
  have hσmem : σ ∈ DVSASL23Natural :=
    DVSASL23Natural.mul_mem (DVSASL23Natural_translation_mem b)
      (DVSASL23Natural_linear_mem L hLdet)
  refine ⟨σ, hσmem, ?_, ?_⟩
  · have hmap : (Equiv.addRight b) (L x) = u := by
      change L x + b = u
      dsimp [b]
      abel
    simpa [σ, m9Relabel, x, u] using congrArg m9PointEquivFin9 hmap
  · have hmap : (Equiv.addRight b) (L y) = v := by
      change L y + b = v
      dsimp [b]
      rw [show y = (y - x) + x by abel, L.map_add, hLmap]
      abel
    simpa [σ, m9Relabel, y, v] using congrArg m9PointEquivFin9 hmap

private def dvsSingleton {n : Nat} (i : Fin n) : BoolSeq n :=
  fun j => decide (j = i)

private theorem dvsSingleton_rightAct {n : Nat} (i : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    (dvsSingleton i).rightAct σ = dvsSingleton (σ.symm i) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [dvsSingleton, BoolSeq.rightAct, decide_eq_true_eq]
  constructor
  · intro h
    apply σ.injective
    simpa [h]
  · intro h
    simpa [h]

private theorem eq_dvsSingleton_of_lambda_card_one {n : Nat} (x : BoolSeq n)
    (hx : x.lambda.card = 1) :
    ∃ i : Fin n, x = dvsSingleton i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx
  refine ⟨i, ?_⟩
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [← BoolSeq.mem_lambda]
  simp [dvsSingleton, hi]

private theorem exists_ne_fin {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    ∃ j : Fin n, j ≠ i := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  by_cases hi : i = z
  · refine ⟨o, ?_⟩
    rw [hi]
    intro h
    have := congrArg Fin.val h
    simp [o, z] at this
  · exact ⟨z, fun h => hi h.symm⟩

/-- A two-transitive exact symmetry group imposes no restriction at all on
the singleton Hamming layer.  This saves one strict descent. -/
private theorem layerSym_one_eq_top_of_twoTransitive
    {n : Nat} (hn : 2 ≤ n) (G : Subgroup (Equiv.Perm (Fin n)))
    (base : BoolSeq n → BoolSeq n)
    (hbase : Sym base = G)
    (htwo : ∀ i j k l : Fin n, i ≠ j → k ≠ l →
      ∃ g : Equiv.Perm (Fin n), g ∈ G ∧ g i = k ∧ g j = l) :
    layerSym base 1 = ⊤ := by
  apply top_unique
  intro σ _
  intro x hx
  obtain ⟨i, rfl⟩ := eq_dvsSingleton_of_lambda_card_one x hx
  rw [dvsSingleton_rightAct]
  funext t
  let a := σ.symm i
  by_cases ht : t = a
  · obtain ⟨j, hj⟩ := exists_ne_fin hn a
    obtain ⟨r, hr⟩ := exists_ne_fin hn i
    obtain ⟨g, hg, hga, hgj⟩ :=
      htwo a j i r hj.symm hr.symm
    have hgSym : g ∈ Sym base := by simpa [hbase] using hg
    have hcomm := hgSym (dvsSingleton i)
    rw [dvsSingleton_rightAct] at hcomm
    have hpre : g.symm i = a := by
      apply g.injective
      simpa [hga]
    have hcomm' : base (dvsSingleton a) =
        (base (dvsSingleton i)).rightAct g := by
      simpa [hpre] using hcomm
    subst t
    have hσa : σ a = i := by simp [a]
    simpa [BoolSeq.rightAct, hga, hσa] using congrFun hcomm' a
  · have htarget : i ≠ σ t := by
      intro h
      apply ht
      apply σ.injective
      simpa [a, h]
    obtain ⟨g, hg, hga, hgt⟩ :=
      htwo a t i (σ t) (Ne.symm ht) htarget
    have hgSym : g ∈ Sym base := by simpa [hbase] using hg
    have hcomm := hgSym (dvsSingleton i)
    rw [dvsSingleton_rightAct] at hcomm
    have hpre : g.symm i = a := by
      apply g.injective
      simpa [hga]
    have hcomm' : base (dvsSingleton a) =
        (base (dvsSingleton i)).rightAct g := by
      simpa [hpre] using hcomm
    simpa [BoolSeq.rightAct, hgt] using congrFun hcomm' t

/-- Greedy layer descent can avoid the singleton layer whenever that local
symmetry group is already top. -/
private theorem exists_retained_layers_avoiding_one
    {n : Nat} (G : Subgroup (Equiv.Perm (Fin n)))
    (base : BoolSeq n → BoolSeq n)
    (hbase : Sym base = G) (hone : layerSym base 1 = ⊤) :
    ∃ layers : List Nat, 1 ∉ layers ∧ retainedLayerSym base layers = G := by
  classical
  let rG := factorMultiplicity G.index
  have aux : ∀ d : Nat, ∀ K : Subgroup (Equiv.Perm (Fin n)),
      G ≤ K → rG - factorMultiplicity K.index = d →
      ∃ layers : List Nat,
        descendLayerSymGeneric base K layers = G ∧ 1 ∉ layers := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro K hGK hd
      by_cases hKG : K = G
      · subst K
        exact ⟨[], by simp [descendLayerSymGeneric], by simp⟩
      · obtain ⟨k, _hk, hstrict⟩ :=
          exists_strict_hamming_descent_generic G base hbase K hGK hKG
        have hkone : k ≠ 1 := by
          intro hk
          subst k
          have : K < K := by simpa [hone] using hstrict
          exact (lt_irrefl K) this
        let K' := K ⊓ layerSym base k
        have hGK' : G ≤ K' :=
          target_le_descendLayerSymGeneric G base hbase K hGK [k]
        have hrise : factorMultiplicity K.index < factorMultiplicity K'.index :=
          factorMultiplicity_index_lt_of_strictSubgroup hstrict
        have hrK' : factorMultiplicity K'.index ≤ rG := by
          apply factorMultiplicity_le_of_dvd (subgroupIndex_ne_zero K')
            (subgroupIndex_ne_zero G)
          exact Subgroup.index_dvd_of_le hGK'
        have hdiff : rG - factorMultiplicity K'.index < d := by omega
        obtain ⟨layers, hend, havoid⟩ :=
          ih (rG - factorMultiplicity K'.index) hdiff K' hGK' rfl
        refine ⟨k :: layers, ?_, ?_⟩
        · simpa [descendLayerSymGeneric, K'] using hend
        · simp [hkone.symm, havoid]
  obtain ⟨layers, hend, havoid⟩ :=
    aux (rG - factorMultiplicity (⊤ : Subgroup (Equiv.Perm (Fin n))).index)
      ⊤ le_top rfl
  refine ⟨layers, havoid, ?_⟩
  rw [descendLayerSymGeneric_eq_inf_retained] at hend
  simpa using hend

private theorem singleton_layer_motion_of_twoTransitive
    {n : Nat} (hn : 2 ≤ n) (G : Subgroup (Equiv.Perm (Fin n)))
    (htwo : ∀ i j k l : Fin n, i ≠ j → k ≠ l →
      ∃ g : Equiv.Perm (Fin n), g ∈ G ∧ g i = k ∧ g j = l)
    (x : BoolSeq n) (hx : x.lambda.card = 1) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  obtain ⟨i, rfl⟩ := eq_dvsSingleton_of_lambda_card_one x hx
  obtain ⟨j, hji⟩ := exists_ne_fin hn i
  obtain ⟨σ, hσG, hσji, _hσij⟩ :=
    htwo j i i j hji hji.symm
  have hpre : σ.symm i = j := by
    apply σ.injective
    simpa using hσji.symm
  refine ⟨σ, hσG, ?_, ?_⟩
  · intro hσ
    subst σ
    exact hji (by simpa using hσji)
  · rw [dvsSingleton_rightAct, hpre]
    intro h
    have hval := congrFun h j
    simp [dvsSingleton, hji] at hval

/-- Every two-transitive exact action on at least two points admits singleton-layer
surgery: the greedy exact-symmetry descent never needs that already-unrestricted
layer, which remains available for fixed-row insertion. -/
private theorem actual_exception_terminal_of_twoTransitive
    {n : Nat} (hn : 2 ≤ n) (G : Subgroup (Equiv.Perm (Fin n)))
    (htwo : ∀ i j k l : Fin n, i ≠ j → k ≠ l →
      ∃ g : Equiv.Perm (Fin n), g ∈ G ∧ g i = k ∧ g j = l) :
    Representable G → SymmetryBreakingFixedPointRepresentable G := by
  intro hrep
  letI : NeZero n := ⟨by omega⟩
  letI : Fintype G := Fintype.ofFinite G
  exact BooleanFixedPointSymmetry.TailFSurgery.symmetryBreakingFixedPointRepresentable_of_representable_of_exactFixedPointFreeTerminal
      (G := G) hrep fun base  hbaseSym  hbaseFixedPointFree => by
      have hone :=
        layerSym_one_eq_top_of_twoTransitive hn G base hbaseSym htwo
      obtain ⟨layers, havoid, hretain⟩ :=
        exists_retained_layers_avoiding_one G base hbaseSym hone
      exact symmetryBreakingFixedPointRepresentable_of_exact_fixedPointFree_retained_layers G base
        hbaseSym hbaseFixedPointFree layers 1 havoid hretain
        (exists_boolSeq_of_lambda_card (by omega))
        (singleton_layer_motion_of_twoTransitive hn G htwo)

/-- Unconditional terminal for the literal natural `AGL(1,9)` action. -/
theorem DVSAGL19_actual_exception_terminal :
    Representable DVSAGL19Natural → SymmetryBreakingFixedPointRepresentable DVSAGL19Natural :=
  actual_exception_terminal_of_twoTransitive (by omega) DVSAGL19Natural
    DVSAGL19Natural_twoTransitive

/-- Unconditional terminal for the literal natural `ASL(2,3)` action. -/
theorem DVSASL23_actual_exception_terminal :
    Representable DVSASL23Natural → SymmetryBreakingFixedPointRepresentable DVSASL23Natural :=
  actual_exception_terminal_of_twoTransitive (by omega) DVSASL23Natural
    DVSASL23Natural_twoTransitive

/-- The degree-five regular cyclic action, defined structurally as the closure
of a full cycle rather than by a finite membership table. -/
abbrev DVSC5Natural : Subgroup (Equiv.Perm (Fin 5)) :=
  Subgroup.closure ({finRotate 5} : Set (Equiv.Perm (Fin 5)))

/-- The `F20` terminal follows from its structural affine two-transitivity. -/
theorem DVSF20_actual_exception_terminal :
    Representable DVSF20Natural → SymmetryBreakingFixedPointRepresentable DVSF20Natural :=
  actual_exception_terminal_of_twoTransitive (by omega) DVSF20Natural
    DVSF20Natural_twoTransitive

/-- The `C5` exception terminal is closed by the uniform structural cyclic
construction; no finite mask table or group-element enumeration is used. -/
theorem DVSC5_actual_exception_terminal :
    Representable DVSC5Natural → SymmetryBreakingFixedPointRepresentable DVSC5Natural :=
  fun _ => BooleanFixedPointSymmetry.SymmetryBreakingFixedPointRepresentable_C_n_polymorphic 5 (by omega)

end

end BooleanFixedPointSymmetry.DanusTransitive

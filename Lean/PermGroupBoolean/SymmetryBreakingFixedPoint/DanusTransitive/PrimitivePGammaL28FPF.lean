import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitiveAffine8

/-!
# An exact fixed-point-free nucleus marker for `PΓL(2,8)`
-/

open PermGroupBoolean
open scoped BigOperators

namespace BooleanFixedPointSymmetry.DanusTransitive

open BoolSeq

noncomputable section

local instance : Fintype F8 := Fintype.ofFinite _
local instance : DecidableEq F8 := Classical.decEq _

private theorem card_projectiveF8 : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

@[simp] theorem frobeniusF8_symm_apply (x : F8) :
    frobeniusF8.symm x = x ^ 4 := by
  rfl

theorem pgammaL28FrobeniusLine_symm :
    pgammaL28FrobeniusLine.symm = Equiv.optionCongr frobeniusF8.symm := by
  rfl

/-- The finite points in a subset of the projective line. -/
def projective8FinitePart (S : Finset PSL28ProjectiveLine) : Finset F8 :=
  Finset.univ.filter (fun x => some x ∈ S)

@[simp] theorem mem_projective8FinitePart (x : F8) (S : Finset PSL28ProjectiveLine) :
    x ∈ projective8FinitePart S ↔ some x ∈ S := by
  simp [projective8FinitePart]

/-- Third elementary symmetric function of a finite subset. -/
def projective8ThirdElementary (S : Finset F8) : F8 :=
  ∑ z ∈ S, ∏ y ∈ S.erase z, y

private theorem projective8ThirdElementary_four (w x y z : F8)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    projective8ThirdElementary {w, x, y, z} =
      w*x*y + w*x*z + w*y*z + x*y*z := by
  have hw : ({w, x, y, z} : Finset F8).erase w = {x, y, z} := by
    ext t; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hx : ({w, x, y, z} : Finset F8).erase x = {w, y, z} := by
    ext t; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hy : ({w, x, y, z} : Finset F8).erase y = {w, x, z} := by
    ext t; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hz : ({w, x, y, z} : Finset F8).erase z = {w, x, y} := by
    ext t; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  simp [projective8ThirdElementary, hwx, hwy, hwz, hxy, hxz, hyz,
    hw, hx, hy, hz]
  ring

/-- The supplied homogeneous formula for the nucleus of four finite points. -/
def projective8FiniteNucleus (S : Finset F8) : PSL28ProjectiveLine :=
  let e1 := ∑ x ∈ S, x
  if e1 = 0 then none else
    some ((projective8ThirdElementary S / e1) ^ 4)

private theorem projective8FiniteNucleus_map_affine (a : F8ˣ) (b : F8)
    (S : Finset F8) (hS : S.card = 4) :
    projective8FiniteNucleus (S.map (dvsAffinePerm a b).toEmbedding) =
      Option.map (dvsAffinePerm a b) (projective8FiniteNucleus S) := by
  obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩ :=
    Finset.card_eq_four.mp hS
  let f := dvsAffinePerm a b
  have hfwx : f w ≠ f x := f.injective.ne hwx
  have hfwy : f w ≠ f y := f.injective.ne hwy
  have hfwz : f w ≠ f z := f.injective.ne hwz
  have hfxy : f x ≠ f y := f.injective.ne hxy
  have hfxz : f x ≠ f z := f.injective.ne hxz
  have hfyz : f y ≠ f z := f.injective.ne hyz
  rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
    Finset.map_singleton]
  change projective8FiniteNucleus {f w, f x, f y, f z} =
    Option.map f (projective8FiniteNucleus {w, x, y, z})
  have he1src : ∑ t ∈ ({w, x, y, z} : Finset F8), t = w + x + y + z := by
    simp [hwx, hwy, hwz, hxy, hxz, hyz]
    ring
  have he1map : ∑ t ∈ ({f w, f x, f y, f z} : Finset F8), t =
      f w + f x + f y + f z := by
    simp [hfwx, hfwy, hfwz, hfxy, hfxz, hfyz]
    ring
  simp only [projective8FiniteNucleus]
  rw [projective8ThirdElementary_four _ _ _ _ hfwx hfwy hfwz hfxy hfxz hfyz,
    projective8ThirdElementary_four _ _ _ _ hwx hwy hwz hxy hxz hyz,
    he1map, he1src]
  change (if (a : F8) * w + b + ((a : F8) * x + b) +
        ((a : F8) * y + b) + ((a : F8) * z + b) = 0 then none else
      some (((((a : F8) * w + b) * ((a : F8) * x + b) *
        ((a : F8) * y + b) +
        ((a : F8) * w + b) * ((a : F8) * x + b) * ((a : F8) * z + b) +
        ((a : F8) * w + b) * ((a : F8) * y + b) * ((a : F8) * z + b) +
        ((a : F8) * x + b) * ((a : F8) * y + b) * ((a : F8) * z + b)) /
        ((a : F8) * w + b + ((a : F8) * x + b) +
          ((a : F8) * y + b) + ((a : F8) * z + b))) ^ 4)) =
    Option.map f (if w + x + y + z = 0 then none else
      some (((w*x*y + w*x*z + w*y*z + x*y*z) / (w+x+y+z)) ^ 4))
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have ha8 : (a : F8) ^ 8 = a := by
    rw [← card_projectiveF8]
    exact FiniteField.pow_card (a : F8)
  have hb8 : b ^ 8 = b := by
    rw [← card_projectiveF8]
    exact FiniteField.pow_card b
  have he1 : (a : F8) * w + b + ((a : F8) * x + b) +
      ((a : F8) * y + b) + ((a : F8) * z + b) =
      (a : F8) * (w+x+y+z) := by
    linear_combination 2 * b * htwo
  rw [he1]
  by_cases he : w+x+y+z = 0
  · simp [he]
  · have hae : (a : F8) * (w+x+y+z) ≠ 0 :=
      mul_ne_zero (Units.ne_zero a) he
    simp only [if_neg he, if_neg hae, Option.map_some]
    apply congrArg some
    change _ = (a : F8) * (((w*x*y+w*x*z+w*y*z+x*y*z)/(w+x+y+z))^4) + b
    have he3 :
        ((a : F8) * w + b) * ((a : F8) * x + b) * ((a : F8) * y + b) +
        ((a : F8) * w + b) * ((a : F8) * x + b) * ((a : F8) * z + b) +
        ((a : F8) * w + b) * ((a : F8) * y + b) * ((a : F8) * z + b) +
        ((a : F8) * x + b) * ((a : F8) * y + b) * ((a : F8) * z + b) =
        (a : F8)^3 * (w*x*y+w*x*z+w*y*z+x*y*z) +
          (a : F8) * b^2 * (w+x+y+z) := by
      linear_combination htwo *
        ((a : F8)^2*b*(w*x+w*y+w*z+x*y+x*z+y*z) +
          2*b^3 + (a : F8)*b^2*(w+x+y+z))
    rw [he3]
    field_simp
    change (_ + _) ^ (2^2) = _
    rw [add_pow_char_pow]
    ring_nf
    rw [ha8, hb8]

private theorem projective8FiniteNucleus_map_frobeniusInv
    (S : Finset F8) (hS : S.card = 4) :
    projective8FiniteNucleus (S.map frobeniusF8.symm.toEmbedding) =
      Option.map frobeniusF8.symm (projective8FiniteNucleus S) := by
  obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩ :=
    Finset.card_eq_four.mp hS
  have hwx' : w ^ 4 ≠ x ^ 4 := frobeniusF8.symm.injective.ne hwx
  have hwy' : w ^ 4 ≠ y ^ 4 := frobeniusF8.symm.injective.ne hwy
  have hwz' : w ^ 4 ≠ z ^ 4 := frobeniusF8.symm.injective.ne hwz
  have hxy' : x ^ 4 ≠ y ^ 4 := frobeniusF8.symm.injective.ne hxy
  have hxz' : x ^ 4 ≠ z ^ 4 := frobeniusF8.symm.injective.ne hxz
  have hyz' : y ^ 4 ≠ z ^ 4 := frobeniusF8.symm.injective.ne hyz
  rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
    Finset.map_singleton]
  change projective8FiniteNucleus {w ^ 4, x ^ 4, y ^ 4, z ^ 4} =
    Option.map frobeniusF8.symm (projective8FiniteNucleus {w, x, y, z})
  have he1src : ∑ t ∈ ({w, x, y, z} : Finset F8), t = w+x+y+z := by
    simp [hwx, hwy, hwz, hxy, hxz, hyz]; ring
  have he1map : ∑ t ∈ ({w^4, x^4, y^4, z^4} : Finset F8), t =
      w^4+x^4+y^4+z^4 := by
    simp [hwx', hwy', hwz', hxy', hxz', hyz']; ring
  simp only [projective8FiniteNucleus]
  rw [projective8ThirdElementary_four _ _ _ _ hwx' hwy' hwz' hxy' hxz' hyz',
    projective8ThirdElementary_four _ _ _ _ hwx hwy hwz hxy hxz hyz,
    he1map, he1src]
  change (if w^4+x^4+y^4+z^4 = 0 then none else
      some ((((w^4*x^4*y^4+w^4*x^4*z^4+w^4*y^4*z^4+x^4*y^4*z^4) /
        (w^4+x^4+y^4+z^4))^4))) =
    Option.map frobeniusF8.symm
      (if w+x+y+z=0 then none else
        some ((((w*x*y+w*x*z+w*y*z+x*y*z)/(w+x+y+z))^4)))
  have he1pow : w^4+x^4+y^4+z^4 = (w+x+y+z)^4 := by
    change _ = (w+x+y+z)^(2^2)
    rw [add_pow_char_pow, add_pow_char_pow, add_pow_char_pow]
    ring
  have he3pow : w^4*x^4*y^4+w^4*x^4*z^4+w^4*y^4*z^4+x^4*y^4*z^4 =
      (w*x*y+w*x*z+w*y*z+x*y*z)^4 := by
    change _ = (w*x*y+w*x*z+w*y*z+x*y*z)^(2^2)
    rw [add_pow_char_pow, add_pow_char_pow, add_pow_char_pow]
    ring
  rw [he1pow, he3pow]
  by_cases he : w+x+y+z=0
  · simp [he]
  · have he4 : (w+x+y+z)^4 ≠ 0 := pow_ne_zero _ he
    simp only [if_neg he, if_neg he4, Option.map_some]
    congr 1
    rw [frobeniusF8_symm_apply]
    rw [div_pow, div_pow, div_pow]

/-- Nucleus of a projective four-set.  For a set through infinity this is the
existing affine triple root; otherwise it is the homogeneous `e₃/e₁` formula. -/
def projective8Nucleus (S : Finset PSL28ProjectiveLine) : PSL28ProjectiveLine :=
  if none ∈ S then some (affine8TripleRoot (projective8FinitePart S))
  else projective8FiniteNucleus (projective8FinitePart S)

private theorem projective8FinitePart_map_optionCongr (q : Equiv.Perm F8)
    (S : Finset PSL28ProjectiveLine) :
    projective8FinitePart (S.map (Equiv.optionCongr q).toEmbedding) =
      (projective8FinitePart S).map q.toEmbedding := by
  ext x
  simp only [mem_projective8FinitePart, Finset.mem_map]
  constructor
  · rintro ⟨z, hz, hzx⟩
    rcases z with _ | y
    · simp at hzx
    · change some (q y) = some x at hzx
      exact ⟨y, hz, Option.some.inj hzx⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨some y, hy, ?_⟩
    exact congrArg some hyx

private theorem projective8FinitePart_card_of_mem (S : Finset PSL28ProjectiveLine)
    (hS : S.card = 4) (hinf : none ∈ S) :
    (projective8FinitePart S).card = 3 := by
  let someEmb : F8 ↪ PSL28ProjectiveLine :=
    ⟨some, fun _ _ h => Option.some.inj h⟩
  have hmap : (projective8FinitePart S).map someEmb = S.erase none := by
    ext z
    rcases z with _ | x
    · simp [someEmb]
    · rw [Finset.mem_map]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hyx' : y = x := Option.some.inj (by simpa [someEmb] using hyx)
        subst x
        exact Finset.mem_erase.mpr ⟨by simp, (mem_projective8FinitePart y S).mp hy⟩
      · intro hx
        have hx' := Finset.mem_erase.mp hx
        exact ⟨x, (mem_projective8FinitePart x S).mpr hx'.2, rfl⟩
  have hc := congrArg Finset.card hmap
  simp [hS, hinf] at hc
  exact hc

private theorem projective8Nucleus_map_affine (a : F8ˣ) (b : F8)
    (S : Finset PSL28ProjectiveLine) (hS : S.card = 4) :
    projective8Nucleus
        (S.map (Equiv.optionCongr (dvsAffinePerm a b)).toEmbedding) =
      Equiv.optionCongr (dvsAffinePerm a b) (projective8Nucleus S) := by
  let q := dvsAffinePerm a b
  have hpart := projective8FinitePart_map_optionCongr q S
  have hinf : none ∈ S.map (Equiv.optionCongr q).toEmbedding ↔ none ∈ S := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z, hz, hzeq⟩
      rcases z with _ | x
      · exact hz
      · simp at hzeq
    · intro h
      exact ⟨none, h, rfl⟩
  by_cases h : none ∈ S
  · have hc : (projective8FinitePart S).card = 3 :=
      projective8FinitePart_card_of_mem S hS h
    rw [projective8Nucleus, projective8Nucleus, if_pos h,
      if_pos (hinf.mpr h)]
    change some (affine8TripleRoot (projective8FinitePart
      (S.map (Equiv.optionCongr q).toEmbedding))) =
      some (q (affine8TripleRoot (projective8FinitePart S)))
    rw [hpart, affine8TripleRoot_map_affine a b _ hc]
  · have h' : none ∉ S.map (Equiv.optionCongr q).toEmbedding :=
      (not_congr hinf).mpr h
    rw [projective8Nucleus, projective8Nucleus, if_neg h, if_neg h']
    change projective8FiniteNucleus (projective8FinitePart
      (S.map (Equiv.optionCongr q).toEmbedding)) =
      Option.map q (projective8FiniteNucleus (projective8FinitePart S))
    rw [hpart]
    apply projective8FiniteNucleus_map_affine
    let someEmb : F8 ↪ PSL28ProjectiveLine :=
      ⟨some, fun _ _ he => Option.some.inj he⟩
    have hmap : (projective8FinitePart S).map someEmb = S := by
      ext z
      rcases z with _ | x
      · simp [h]
      · rw [Finset.mem_map]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hyx' : y = x := Option.some.inj (by simpa [someEmb] using hyx)
          subst x
          exact (mem_projective8FinitePart y S).mp hy
        · intro hx
          exact ⟨x, (mem_projective8FinitePart x S).mpr hx, rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map] at hc
    rw [hc]
    exact hS

private theorem projective8Nucleus_map_frobeniusInv
    (S : Finset PSL28ProjectiveLine) (hS : S.card = 4) :
    projective8Nucleus (S.map pgammaL28FrobeniusLine.symm.toEmbedding) =
      pgammaL28FrobeniusLine.symm (projective8Nucleus S) := by
  rw [pgammaL28FrobeniusLine_symm]
  have hpart := projective8FinitePart_map_optionCongr frobeniusF8.symm S
  have hinf : none ∈ S.map (Equiv.optionCongr frobeniusF8.symm).toEmbedding ↔
      none ∈ S := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z, hz, hzeq⟩
      rcases z with _ | x
      · exact hz
      · change some (frobeniusF8.symm x) = none at hzeq
        contradiction
    · exact fun h => ⟨none, h, rfl⟩
  by_cases h : none ∈ S
  · have hc := projective8FinitePart_card_of_mem S hS h
    rw [projective8Nucleus, projective8Nucleus, if_pos h, if_pos (hinf.mpr h)]
    change some (affine8TripleRoot (projective8FinitePart
      (S.map (Equiv.optionCongr frobeniusF8.symm).toEmbedding))) =
      some (frobeniusF8.symm (affine8TripleRoot (projective8FinitePart S)))
    rw [hpart, affine8TripleRoot_map_frobeniusInv _ hc]
  · have h' := (not_congr hinf).mpr h
    rw [projective8Nucleus, projective8Nucleus, if_neg h, if_neg h']
    change projective8FiniteNucleus (projective8FinitePart
      (S.map (Equiv.optionCongr frobeniusF8.symm).toEmbedding)) =
      Option.map frobeniusF8.symm (projective8FiniteNucleus (projective8FinitePart S))
    rw [hpart]
    apply projective8FiniteNucleus_map_frobeniusInv
    let someEmb : F8 ↪ PSL28ProjectiveLine :=
      ⟨some, fun _ _ he => Option.some.inj he⟩
    have hmap : (projective8FinitePart S).map someEmb = S := by
      ext z
      rcases z with _ | x
      · simp [h]
      · rw [Finset.mem_map]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hyx' : y = x := Option.some.inj (by simpa [someEmb] using hyx)
          subst x
          exact (mem_projective8FinitePart y S).mp hy
        · exact fun hx => ⟨x, (mem_projective8FinitePart x S).mpr hx, rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map] at hc
    rw [hc]
    exact hS

private theorem projective8_inv_sum_four (w x y z : F8)
    (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w⁻¹ + x⁻¹ + y⁻¹ + z⁻¹ =
      (w*x*y + w*x*z + w*y*z + x*y*z) / (w*x*y*z) := by
  field_simp
  ring

private theorem projective8_inv_e3_four (w x y z : F8)
    (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w⁻¹*x⁻¹*y⁻¹ + w⁻¹*x⁻¹*z⁻¹ + w⁻¹*y⁻¹*z⁻¹ + x⁻¹*y⁻¹*z⁻¹ =
      (w+x+y+z) / (w*x*y*z) := by
  field_simp
  ring

private theorem projective8_e3_ne_zero_of_e1_zero
    (w x y z : F8) (hwx : w ≠ x) (hwy : w ≠ y)
    (hxy : x ≠ y) (he1 : w+x+y+z = 0) :
    w*x*y + w*x*z + w*y*z + x*y*z ≠ 0 := by
  have hz : z = w+x+y := by
    have hneg (a : F8) : -a = a := by
      have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
      apply (neg_eq_iff_add_eq_zero).mpr
      rw [← two_mul, htwo, zero_mul]
    calc
      z = -(w+x+y) := by linear_combination he1
      _ = w+x+y := hneg _
  rw [hz]
  have hfac :
      w*x*y + w*x*(w+x+y) + w*y*(w+x+y) + x*y*(w+x+y) =
        (w+x)*(w+y)*(x+y) := by
    have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
    linear_combination htwo * (w*x*y)
  rw [hfac]
  have hadd_ne (a b : F8) (hab : a ≠ b) : a+b ≠ 0 := by
    intro h
    apply hab
    rw [eq_neg_of_add_eq_zero_left h]
    apply (neg_eq_iff_add_eq_zero).mpr
    have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
    rw [← two_mul, htwo, zero_mul]
  exact mul_ne_zero (mul_ne_zero (hadd_ne w x hwx) (hadd_ne w y hwy))
    (hadd_ne x y hxy)

private theorem projective8Nucleus_inversion_zero
    (x y z : F8) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    projective8Nucleus {none, some x⁻¹, some y⁻¹, some z⁻¹} =
      psl28Inversion (projective8Nucleus {some 0, some x, some y, some z}) := by
  have hixy : x⁻¹ ≠ y⁻¹ := inv_injective.ne hxy
  have hixz : x⁻¹ ≠ z⁻¹ := inv_injective.ne hxz
  have hiyz : y⁻¹ ≠ z⁻¹ := inv_injective.ne hyz
  have hparti : projective8FinitePart {none, some x⁻¹, some y⁻¹, some z⁻¹} =
      {x⁻¹, y⁻¹, z⁻¹} := by
    ext t
    simp [projective8FinitePart]
  have hpart : projective8FinitePart {some 0, some x, some y, some z} =
      {0, x, y, z} := by
    ext t
    simp [projective8FinitePart]
  rw [projective8Nucleus, projective8Nucleus]
  rw [if_pos (by simp), if_neg (by simp), hparti, hpart]
  change some (affine8TripleRoot {x⁻¹, y⁻¹, z⁻¹}) =
    psl28Inversion (projective8FiniteNucleus {0, x, y, z})
  rw [affine8TripleRoot, affine8SecondElementary_three _ _ _ hixy hixz hiyz]
  rw [projective8FiniteNucleus, projective8ThirdElementary_four 0 x y z
    (Ne.symm hx) (Ne.symm hy) (Ne.symm hz) hxy hxz hyz]
  have hsum : ∑ t ∈ ({0, x, y, z} : Finset F8), t = x+y+z := by
    simp [hx, hy, hz, hxy, hxz, hyz]
    ring
  rw [hsum]
  simp only [zero_mul, zero_add]
  have hinv : x⁻¹*y⁻¹ + x⁻¹*z⁻¹ + y⁻¹*z⁻¹ =
      (x+y+z) / (x*y*z) := by
    field_simp
    ring
  rw [hinv]
  by_cases he : x+y+z = 0
  · simp [he]
  · have hxyz : x*y*z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
    have hq : (x*y*z / (x+y+z)) ^ 4 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero hxyz he)
    rw [if_neg he, psl28Inversion_some _ hq]
    congr 1
    rw [← inv_pow, inv_div]

private theorem projective8Nucleus_map_inversion_explicit
    (w x y z : F8) (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    projective8Nucleus
        (({some w, some x, some y, some z} : Finset PSL28ProjectiveLine).map
          psl28Inversion.toEmbedding) =
      psl28Inversion (projective8Nucleus {some w, some x, some y, some z}) := by
  rw [Finset.map_insert, Finset.map_insert, Finset.map_insert, Finset.map_singleton]
  change projective8Nucleus
      {psl28Inversion (some w), psl28Inversion (some x),
        psl28Inversion (some y), psl28Inversion (some z)} =
    psl28Inversion (projective8Nucleus {some w, some x, some y, some z})
  by_cases hp : w * x * y * z = 0
  · rcases mul_eq_zero.mp hp with hp | hz
    · rcases mul_eq_zero.mp hp with hp | hy
      · rcases mul_eq_zero.mp hp with hw | hx
        · subst w
          rw [psl28Inversion_zero, psl28Inversion_some x (Ne.symm hwx),
            psl28Inversion_some y (Ne.symm hwy), psl28Inversion_some z (Ne.symm hwz)]
          exact projective8Nucleus_inversion_zero x y z (Ne.symm hwx)
            (Ne.symm hwy) (Ne.symm hwz) hxy hxz hyz
        · subst x
          rw [psl28Inversion_some w hwx, psl28Inversion_zero,
            psl28Inversion_some y (Ne.symm hxy), psl28Inversion_some z (Ne.symm hxz)]
          simpa [Finset.insert_comm] using
            projective8Nucleus_inversion_zero w y z hwx (Ne.symm hxy)
              (Ne.symm hxz) hwy hwz hyz
      · subst y
        rw [psl28Inversion_some w hwy, psl28Inversion_some x hxy,
          psl28Inversion_zero, psl28Inversion_some z (Ne.symm hyz)]
        simpa [Finset.insert_comm] using
          projective8Nucleus_inversion_zero w x z hwy hxy (Ne.symm hyz)
            hwx hwz hxz
    · subst z
      rw [psl28Inversion_some w hwz, psl28Inversion_some x hxz,
        psl28Inversion_some y hyz, psl28Inversion_zero]
      have hleft :
          ({some w⁻¹, some x⁻¹, some y⁻¹, none} : Finset PSL28ProjectiveLine) =
            {none, some w⁻¹, some x⁻¹, some y⁻¹} := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_singleton]
        aesop
      have hright :
          ({some w, some x, some y, some 0} : Finset PSL28ProjectiveLine) =
            {some 0, some w, some x, some y} := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_singleton]
        aesop
      rw [hleft, hright]
      exact projective8Nucleus_inversion_zero w x y hwz hxz hyz hwx hwy hxy
  · have hw : w ≠ 0 := fun h => hp (by simp [h])
    have hx : x ≠ 0 := fun h => hp (by simp [h])
    have hy : y ≠ 0 := fun h => hp (by simp [h])
    have hz : z ≠ 0 := fun h => hp (by simp [h])
    have hiwx : w⁻¹ ≠ x⁻¹ := inv_injective.ne hwx
    have hiwy : w⁻¹ ≠ y⁻¹ := inv_injective.ne hwy
    have hiwz : w⁻¹ ≠ z⁻¹ := inv_injective.ne hwz
    have hixy : x⁻¹ ≠ y⁻¹ := inv_injective.ne hxy
    have hixz : x⁻¹ ≠ z⁻¹ := inv_injective.ne hxz
    have hiyz : y⁻¹ ≠ z⁻¹ := inv_injective.ne hyz
    rw [psl28Inversion_some w hw, psl28Inversion_some x hx,
      psl28Inversion_some y hy, psl28Inversion_some z hz]
    have hparti : projective8FinitePart
        {some w⁻¹, some x⁻¹, some y⁻¹, some z⁻¹} = {w⁻¹, x⁻¹, y⁻¹, z⁻¹} := by
      ext t
      simp [projective8FinitePart]
    have hpart : projective8FinitePart {some w, some x, some y, some z} =
        {w, x, y, z} := by
      ext t
      simp [projective8FinitePart]
    rw [projective8Nucleus, projective8Nucleus]
    rw [if_neg (by simp), if_neg (by simp), hparti, hpart]
    change projective8FiniteNucleus {w⁻¹, x⁻¹, y⁻¹, z⁻¹} =
      psl28Inversion (projective8FiniteNucleus {w, x, y, z})
    rw [projective8FiniteNucleus, projective8FiniteNucleus,
      projective8ThirdElementary_four _ _ _ _ hiwx hiwy hiwz hixy hixz hiyz,
      projective8ThirdElementary_four _ _ _ _ hwx hwy hwz hxy hxz hyz]
    have he1 : ∑ t ∈ ({w, x, y, z} : Finset F8), t = w+x+y+z := by
      simp [hwx, hwy, hwz, hxy, hxz, hyz]
      ring
    have he1i : ∑ t ∈ ({w⁻¹, x⁻¹, y⁻¹, z⁻¹} : Finset F8), t =
        w⁻¹+x⁻¹+y⁻¹+z⁻¹ := by
      simp [hiwx, hiwy, hiwz, hixy, hixz, hiyz]
      ring
    rw [he1, he1i, projective8_inv_sum_four w x y z hw hx hy hz,
      projective8_inv_e3_four w x y z hw hx hy hz]
    let e1 := w+x+y+z
    let e3 := w*x*y+w*x*z+w*y*z+x*y*z
    let P := w*x*y*z
    have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hw hx) hy) hz
    have hnotboth : e1 = 0 → e3 ≠ 0 :=
      projective8_e3_ne_zero_of_e1_zero w x y z hwx hwy hxy
    change (if e3/P = 0 then none else some (((e1/P)/(e3/P))^4)) =
      psl28Inversion (if e1=0 then none else some ((e3/e1)^4))
    by_cases h1 : e1 = 0
    · have h3 := hnotboth h1
      simp [h1, h3, hP]
    · by_cases h3 : e3 = 0
      · simp [h1, h3, hP]
      · have hq : (e3/e1)^4 ≠ 0 := pow_ne_zero _ (div_ne_zero h3 h1)
        rw [if_neg h1, if_neg (div_ne_zero h3 hP), psl28Inversion_some _ hq]
        congr 1
        field_simp

/-- Orbit-level transition: four-sets go to their singleton nucleus and every
other layer goes to its complement. -/
def projective8NucleusMarkerSet (S : Finset PSL28ProjectiveLine) :
    Finset PSL28ProjectiveLine :=
  if S.card = 4 then {projective8Nucleus S} else Sᶜ

/-- Support of a Boolean row on the literal projective-line ground. -/
def projective8Support (x : BoolSeq 9) : Finset PSL28ProjectiveLine :=
  x.lambda.map psl28LineEquivFin9.symm.toEmbedding

/-- Boolean row belonging to a projective-line subset. -/
def projective8Row (S : Finset PSL28ProjectiveLine) : BoolSeq 9 :=
  fun i => decide (psl28LineEquivFin9.symm i ∈ S)

@[simp] theorem projective8Support_row (S : Finset PSL28ProjectiveLine) :
    projective8Support (projective8Row S) = S := by
  ext z
  simp [projective8Support, projective8Row]

@[simp] theorem projective8Row_support (x : BoolSeq 9) :
    projective8Row (projective8Support x) = x := by
  funext i
  simp [projective8Row, projective8Support]

private theorem projective8Support_injective : Function.Injective projective8Support := by
  intro x y h
  rw [← projective8Row_support x, ← projective8Row_support y, h]

/-- The literal degree-nine nucleus transition. -/
noncomputable def PGammaL28FixedPointFreeMap : BoolSeq 9 → BoolSeq 9 :=
  fun x => projective8Row (projective8NucleusMarkerSet (projective8Support x))

@[simp] private theorem projective8Support_marker (x : BoolSeq 9) :
    projective8Support (PGammaL28FixedPointFreeMap x) =
      projective8NucleusMarkerSet (projective8Support x) := by
  simp [PGammaL28FixedPointFreeMap]

private noncomputable def projective8Pullback
    (sigma : Equiv.Perm (Fin 9)) : Equiv.Perm PSL28ProjectiveLine :=
  psl28LineEquivFin9.trans (sigma.symm.trans psl28LineEquivFin9.symm)

private theorem projective8Support_rightAct
    (x : BoolSeq 9) (sigma : Equiv.Perm (Fin 9)) :
    projective8Support (x.rightAct sigma) =
      (projective8Support x).map (projective8Pullback sigma).toEmbedding := by
  ext z
  simp [projective8Support, projective8Pullback, BoolSeq.lambda_rightAct]
  constructor
  · intro hz
    refine ⟨(projective8Pullback sigma).symm z, ?_,
      (projective8Pullback sigma).apply_symm_apply z⟩
    simpa [projective8Pullback] using hz
  · rintro ⟨a, ha, haz⟩
    have hcoord := congrArg (fun w : PSL28ProjectiveLine =>
      sigma (psl28LineEquivFin9 w)) haz
    simp at hcoord
    simpa [hcoord] using ha

@[simp] private theorem map_compl_projective
    (q : Equiv.Perm PSL28ProjectiveLine) (S : Finset PSL28ProjectiveLine) :
    Sᶜ.map q.toEmbedding = (S.map q.toEmbedding)ᶜ := by
  ext z
  simp

private theorem projective8NucleusMarkerSet_ne_self
    (S : Finset PSL28ProjectiveLine) : projective8NucleusMarkerSet S ≠ S := by
  by_cases hS : S.card = 4
  · rw [projective8NucleusMarkerSet, if_pos hS]
    intro h
    have hc := congrArg Finset.card h
    simp [hS] at hc
  · rw [projective8NucleusMarkerSet, if_neg hS]
    intro h
    have hm := congrArg (fun T : Finset PSL28ProjectiveLine => none ∈ T) h
    simp at hm

/-- The nucleus transition has no fixed Boolean row. -/
theorem PGammaL28FixedPointFreeMap_fpf : FixedPointFree PGammaL28FixedPointFreeMap := by
  intro x hx
  apply projective8NucleusMarkerSet_ne_self (projective8Support x)
  simpa using congrArg projective8Support hx

/-! ## Exact symmetry group -/

private theorem projective8Nucleus_inversion_inf_zero
    (x y : F8) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    projective8Nucleus {none, some 0, some x⁻¹, some y⁻¹} =
      psl28Inversion (projective8Nucleus {none, some 0, some x, some y}) := by
  have hix : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hiy : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hixy : x⁻¹ ≠ y⁻¹ := inv_injective.ne hxy
  have hp (u v : F8) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
      projective8FinitePart {none, some 0, some u, some v} = {0, u, v} := by
    ext t
    simp [projective8FinitePart]
  rw [projective8Nucleus, projective8Nucleus, if_pos (by simp), if_pos (by simp),
    hp x⁻¹ y⁻¹ hix hiy hixy, hp x y hx hy hxy]
  rw [affine8TripleRoot, affine8TripleRoot,
    affine8SecondElementary_three 0 x⁻¹ y⁻¹ (Ne.symm hix) (Ne.symm hiy) hixy,
    affine8SecondElementary_three 0 x y (Ne.symm hx) (Ne.symm hy) hxy]
  simp only [zero_mul, zero_add]
  rw [psl28Inversion_some _ (pow_ne_zero _ (mul_ne_zero hx hy))]
  congr 1
  rw [← inv_pow]
  congr 1
  exact (mul_inv x y).symm

private theorem projective8Nucleus_map_inversion
    (S : Finset PSL28ProjectiveLine) (hS : S.card = 4) :
    projective8Nucleus (S.map psl28Inversion.toEmbedding) =
      psl28Inversion (projective8Nucleus S) := by
  by_cases hinf : none ∈ S
  · have hc : (projective8FinitePart S).card = 3 :=
      projective8FinitePart_card_of_mem S hS hinf
    obtain ⟨x, y, z, hxy, hxz, hyz, hpart⟩ := Finset.card_eq_three.mp hc
    have hS' : S = {none, some x, some y, some z} := by
      ext t
      rcases t with _ | t
      · simp [hinf]
      · rw [← mem_projective8FinitePart]
        simp [hpart]
    rw [hS', Finset.map_insert, Finset.map_insert, Finset.map_insert,
      Finset.map_singleton]
    change projective8Nucleus
        {psl28Inversion none, psl28Inversion (some x),
          psl28Inversion (some y), psl28Inversion (some z)} =
      psl28Inversion (projective8Nucleus {none, some x, some y, some z})
    rw [psl28Inversion_none]
    by_cases hx : x = 0
    · subst x
      rw [psl28Inversion_zero, psl28Inversion_some y (Ne.symm hxy),
        psl28Inversion_some z (Ne.symm hxz)]
      simpa [Finset.insert_comm] using
        projective8Nucleus_inversion_inf_zero y z (Ne.symm hxy) (Ne.symm hxz) hyz
    · by_cases hy : y = 0
      · subst y
        rw [psl28Inversion_some x hx, psl28Inversion_zero,
          psl28Inversion_some z (Ne.symm hyz)]
        simpa [Finset.insert_comm] using
          projective8Nucleus_inversion_inf_zero x z hx (Ne.symm hyz) hxz
      · by_cases hz : z = 0
        · subst z
          rw [psl28Inversion_some x hx, psl28Inversion_some y hy,
            psl28Inversion_zero]
          have heqL : ({some 0, some x⁻¹, some y⁻¹, none} :
              Finset PSL28ProjectiveLine) = {none, some 0, some x⁻¹, some y⁻¹} := by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; aesop
          have heqR : ({none, some x, some y, some 0} :
              Finset PSL28ProjectiveLine) = {none, some 0, some x, some y} := by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; aesop
          rw [heqL, heqR]
          exact projective8Nucleus_inversion_inf_zero x y hx hy hxy
        · rw [psl28Inversion_some x hx, psl28Inversion_some y hy,
            psl28Inversion_some z hz]
          have h := projective8Nucleus_map_inversion_explicit
            x⁻¹ y⁻¹ z⁻¹ 0 (inv_injective.ne hxy) (inv_injective.ne hxz)
              (inv_ne_zero hx) (inv_injective.ne hyz) (inv_ne_zero hy) (inv_ne_zero hz)
          have hi := congrArg psl28Inversion h
          have hinvol (t : PSL28ProjectiveLine) :
              psl28Inversion (psl28Inversion t) = t :=
            psl28Inversion.left_inv t
          rw [hinvol] at hi
          have hleft : ({some 0, some x⁻¹, some y⁻¹, some z⁻¹} :
              Finset PSL28ProjectiveLine) = {some x⁻¹, some y⁻¹, some z⁻¹, some 0} := by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; aesop
          have hright : ({none, some x, some y, some z} :
              Finset PSL28ProjectiveLine) =
              {psl28Inversion (some x⁻¹), psl28Inversion (some y⁻¹),
                psl28Inversion (some z⁻¹), none} := by
            rw [psl28Inversion_some _ (inv_ne_zero hx),
              psl28Inversion_some _ (inv_ne_zero hy),
              psl28Inversion_some _ (inv_ne_zero hz)]
            simp only [inv_inv]
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; aesop
          have hmap : ({psl28Inversion (some x⁻¹), psl28Inversion (some y⁻¹),
                psl28Inversion (some z⁻¹), none} : Finset PSL28ProjectiveLine) =
              ({some x⁻¹, some y⁻¹, some z⁻¹, some 0} :
                Finset PSL28ProjectiveLine).map psl28Inversion.toEmbedding := by
            rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
              Finset.map_singleton]
            change _ = {psl28Inversion (some x⁻¹), psl28Inversion (some y⁻¹),
              psl28Inversion (some z⁻¹), psl28Inversion (some 0)}
            rw [psl28Inversion_zero]
          rw [hleft, hright, hmap]
          exact hi.symm
  · obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, hfour⟩ :=
      Finset.card_eq_four.mp hS
    rcases w with _ | w
    · exact False.elim (hinf (by simpa [hfour]))
    rcases x with _ | x
    · exact False.elim (hinf (by simpa [hfour, Finset.insert_comm]))
    rcases y with _ | y
    · exact False.elim (hinf (by simpa [hfour, Finset.insert_comm]))
    rcases z with _ | z
    · exact False.elim (hinf (by simpa [hfour, Finset.insert_comm]))
    rw [hfour]
    exact projective8Nucleus_map_inversion_explicit w x y z
      (by simpa using hwx) (by simpa using hwy) (by simpa using hwz)
      (by simpa using hxy) (by simpa using hxz) (by simpa using hyz)

private theorem projective8NucleusMarkerSet_map
    (q : Equiv.Perm PSL28ProjectiveLine)
    (hnuc : ∀ S : Finset PSL28ProjectiveLine, S.card = 4 →
      projective8Nucleus (S.map q.toEmbedding) = q (projective8Nucleus S))
    (S : Finset PSL28ProjectiveLine) :
    projective8NucleusMarkerSet (S.map q.toEmbedding) =
      (projective8NucleusMarkerSet S).map q.toEmbedding := by
  have hc : (S.map q.toEmbedding).card = S.card := by simp
  by_cases hS : S.card = 4
  · have hQ : (S.map q.toEmbedding).card = 4 := by simpa [hc]
    simp only [projective8NucleusMarkerSet, if_pos hS, if_pos hQ,
      Finset.map_singleton]
    simpa using hnuc S hS
  · have hQ : (S.map q.toEmbedding).card ≠ 4 := by simpa [hc]
    simp only [projective8NucleusMarkerSet, if_neg hS, if_neg hQ]
    exact (map_compl_projective q S).symm

private theorem projective8Pullback_relabel (q : Equiv.Perm PSL28ProjectiveLine) :
    projective8Pullback (psl28Relabel q) = q.symm := by
  ext z
  simp [projective8Pullback, psl28Relabel]

private theorem projective8Marker_sym_of_covariant
    (sigma : Equiv.Perm (Fin 9))
    (hcov : ∀ S : Finset PSL28ProjectiveLine,
      projective8NucleusMarkerSet
          (S.map (projective8Pullback sigma).toEmbedding) =
        (projective8NucleusMarkerSet S).map
          (projective8Pullback sigma).toEmbedding) :
    sigma ∈ Sym PGammaL28FixedPointFreeMap := by
  intro x
  apply projective8Support_injective
  rw [projective8Support_marker, projective8Support_rightAct,
    projective8Support_rightAct, projective8Support_marker]
  exact hcov _

private theorem PSL28Natural_le_projective8Marker_sym :
    PSL28Natural ≤ Sym PGammaL28FixedPointFreeMap := by
  rw [PSL28Natural, Subgroup.closure_le]
  intro sigma hsigma
  rcases hsigma with (⟨a, rfl⟩ | ⟨u, rfl⟩) | rfl
  · apply projective8Marker_sym_of_covariant
    rw [projective8Pullback_relabel]
    apply projective8NucleusMarkerSet_map
    intro S hS
    simpa [psl28Translation, dvsAffinePerm] using
      projective8Nucleus_map_affine (1 : F8ˣ) (-a) S hS
  · apply projective8Marker_sym_of_covariant
    rw [projective8Pullback_relabel]
    apply projective8NucleusMarkerSet_map
    intro S hS
    simpa [psl28Dilation, dvsAffinePerm] using
      projective8Nucleus_map_affine u⁻¹ 0 S hS
  · apply projective8Marker_sym_of_covariant
    rw [projective8Pullback_relabel]
    apply projective8NucleusMarkerSet_map
    simpa using projective8Nucleus_map_inversion

private theorem pgammaL28Frobenius_mem_projective8Marker_sym :
    pgammaL28Frobenius ∈ Sym PGammaL28FixedPointFreeMap := by
  apply projective8Marker_sym_of_covariant
  rw [show pgammaL28Frobenius = psl28Relabel pgammaL28FrobeniusLine by rfl,
    projective8Pullback_relabel, pgammaL28FrobeniusLine_symm]
  apply projective8NucleusMarkerSet_map
  exact projective8Nucleus_map_frobeniusInv

private theorem PGammaL28Natural_le_projective8Marker_sym :
    PGammaL28Natural ≤ Sym PGammaL28FixedPointFreeMap := by
  rw [PGammaL28Natural, Subgroup.closure_le]
  rintro sigma (hsigma | rfl)
  · exact PSL28Natural_le_projective8Marker_sym hsigma
  · exact pgammaL28Frobenius_mem_projective8Marker_sym

private noncomputable def projective8FiniteImage
    (q : Equiv.Perm PSL28ProjectiveLine) (hfix : q none = none) (x : F8) : F8 :=
  Classical.choose (show ∃ y : F8, q (some x) = some y by
    cases h : q (some x) with
    | none =>
        exfalso
        have := q.injective (h.trans hfix.symm)
        simp at this
    | some y => exact ⟨y, rfl⟩)

private theorem projective8FiniteImage_spec
    (q : Equiv.Perm PSL28ProjectiveLine) (hfix : q none = none) (x : F8) :
    q (some x) = some (projective8FiniteImage q hfix x) :=
  Classical.choose_spec (show ∃ y : F8, q (some x) = some y by
    cases h : q (some x) with
    | none =>
        exfalso
        have := q.injective (h.trans hfix.symm)
        simp at this
    | some y => exact ⟨y, rfl⟩)

private theorem projective8FiniteImage_bijective
    (q : Equiv.Perm PSL28ProjectiveLine) (hfix : q none = none) :
    Function.Bijective (projective8FiniteImage q hfix) := by
  constructor
  · intro x y h
    apply Option.some.inj
    apply q.injective
    calc
      q (some x) = some (projective8FiniteImage q hfix x) :=
        projective8FiniteImage_spec q hfix x
      _ = some (projective8FiniteImage q hfix y) := congrArg some h
      _ = q (some y) := (projective8FiniteImage_spec q hfix y).symm
  · intro y
    obtain ⟨z, hz⟩ := q.surjective (some y)
    cases z with
    | none => simp [hfix] at hz
    | some x =>
        refine ⟨x, ?_⟩
        apply Option.some.inj
        rw [← projective8FiniteImage_spec q hfix x, hz]

private noncomputable def projective8FiniteRestriction
    (q : Equiv.Perm PSL28ProjectiveLine) (hfix : q none = none) : Equiv.Perm F8 :=
  Equiv.ofBijective (projective8FiniteImage q hfix)
    (projective8FiniteImage_bijective q hfix)

private theorem optionCongr_projective8FiniteRestriction
    (q : Equiv.Perm PSL28ProjectiveLine) (hfix : q none = none) :
    Equiv.optionCongr (projective8FiniteRestriction q hfix) = q := by
  apply Equiv.ext
  intro z
  cases z with
  | none => exact hfix.symm
  | some x =>
      exact (projective8FiniteImage_spec q hfix x).symm

private theorem projective8MarkerSet_equivariant_of_sym
    (sigma : Equiv.Perm (Fin 9))
    (hsigma : sigma ∈ Sym PGammaL28FixedPointFreeMap)
    (S : Finset PSL28ProjectiveLine) :
    projective8NucleusMarkerSet
        (S.map (projective8Pullback sigma).toEmbedding) =
      (projective8NucleusMarkerSet S).map
        (projective8Pullback sigma).toEmbedding := by
  have h := congrArg projective8Support (hsigma (projective8Row S))
  simpa [projective8Support_rightAct] using h

/-- A projective marker symmetry fixing infinity induces an affine semilinear
marker symmetry on its finite restriction.  This is the structural bridge used
by the projective upper bound. -/
theorem projective8Marker_sym_finiteRestriction_semilinear
    (sigma : Equiv.Perm (Fin 9))
    (hsigma : sigma ∈ Sym PGammaL28FixedPointFreeMap)
    (hfix : projective8Pullback sigma none = none) :
    let q := projective8FiniteRestriction (projective8Pullback sigma) hfix
    dvsRelabel dvsF8EquivFin8 q.symm ∈ Sym DVSAGammaL18FixedPointFreeMap := by
  dsimp only
  let Q := projective8Pullback sigma
  let q := projective8FiniteRestriction Q hfix
  have hQ : Equiv.optionCongr q = Q :=
    optionCongr_projective8FiniteRestriction Q hfix
  intro x
  apply affine8Support_injective
  simp only [DVSAGammaL18FixedPointFreeMap, affine8Support_row]
  rw [affine8Support_rightAct, affine8Support_rightAct]
  have hpull : affine8Pullback (dvsRelabel dvsF8EquivFin8 q.symm) = q := by
    ext z
    simp [affine8Pullback, dvsRelabel]
  rw [hpull]
  rw [affine8Support_row]
  let S := affine8Support x
  have htriple (T : Finset F8) (hT : T.card = 3) :
      affine8TripleRoot (T.map q.toEmbedding) =
        q (affine8TripleRoot T) := by
    let someEmb : F8 ↪ PSL28ProjectiveLine :=
      ⟨some, fun _ _ h => Option.some.inj h⟩
    let U : Finset PSL28ProjectiveLine :=
      insert none (T.map someEmb)
    have hU : U.card = 4 := by
      dsimp [U]
      rw [Finset.card_insert_of_notMem (by simp)]
      simp [hT]
    have heq : projective8NucleusMarkerSet
          (U.map Q.toEmbedding) =
        (projective8NucleusMarkerSet U).map Q.toEmbedding := by
      simpa [Q] using projective8MarkerSet_equivariant_of_sym sigma hsigma U
    rw [← hQ] at heq
    have hpart : projective8FinitePart U = T := by
      ext z
      simp [U, projective8FinitePart, someEmb]
    have hpartmap : projective8FinitePart
        (U.map (Equiv.optionCongr q).toEmbedding) = T.map q.toEmbedding := by
      rw [projective8FinitePart_map_optionCongr]
      exact congrArg (fun V => V.map q.toEmbedding) hpart
    have hUmap : (U.map (Equiv.optionCongr q).toEmbedding).card = 4 := by
      simp [hU]
    simp only [projective8NucleusMarkerSet, if_pos hU, if_pos hUmap,
      Finset.map_singleton] at heq
    have hnuc : projective8Nucleus
          (U.map (Equiv.optionCongr q).toEmbedding) =
        Equiv.optionCongr q (projective8Nucleus U) :=
      Finset.singleton_injective heq
    rw [projective8Nucleus, projective8Nucleus,
      if_pos (by simp [U]), if_pos (by simp [U]), hpart, hpartmap] at hnuc
    exact Option.some.inj hnuc
  unfold affine8SemilinearFPFMarkerSet
  change (if (S.map q.toEmbedding).card = 3 then
      {affine8TripleRoot (S.map q.toEmbedding)} else
      (S.map q.toEmbedding)ᶜ) =
    (if S.card = 3 then {affine8TripleRoot S} else Sᶜ).map q.toEmbedding
  by_cases hS : S.card = 3
  · have hmap : (S.map q.toEmbedding).card = 3 := by simp [hS]
    simp only [if_pos hS, if_pos hmap, Finset.map_singleton]
    rw [htriple S hS]
    rfl
  · have hmap : (S.map q.toEmbedding).card ≠ 3 := by simpa
    simp only [if_neg hS, if_neg hmap]
    ext z
    simp

/-- Consequently the finite restriction of every infinity-fixing projective
marker symmetry is one of the three affine-semilinear forms. -/
theorem projective8Marker_sym_finiteRestriction_classified
    (sigma : Equiv.Perm (Fin 9))
    (hsigma : sigma ∈ Sym PGammaL28FixedPointFreeMap)
    (hfix : projective8Pullback sigma none = none) :
    let q := projective8FiniteRestriction (projective8Pullback sigma) hfix
    ∃ k : Fin 3, ∃ (a : F8ˣ) (b : F8),
      q = match k.1 with
        | 0 => dvsAffinePerm a b
        | 1 => dvsAffinePerm a b * frobeniusF8
        | _ => dvsAffinePerm a b * frobeniusF8.symm := by
  dsimp only
  let q := projective8FiniteRestriction (projective8Pullback sigma) hfix
  let rho := dvsRelabel dvsF8EquivFin8 q.symm
  have hrho : rho ∈ Sym DVSAGammaL18FixedPointFreeMap := by
    exact projective8Marker_sym_finiteRestriction_semilinear sigma hsigma hfix
  obtain ⟨k, a, b, hk⟩ :=
    semilinearMarker_sym_pullback_semilinear rho hrho
  refine ⟨k, a, b, ?_⟩
  have hpull : affine8Pullback rho = q := by
    ext z
    simp [rho, affine8Pullback, dvsRelabel]
  rw [hpull] at hk
  exact hk

private theorem psl28Relabel_option_affine_mem (a : F8ˣ) (b : F8) :
    psl28Relabel (Equiv.optionCongr (dvsAffinePerm a b)) ∈ PGammaL28Natural := by
  have ht := PSL28Natural_translation_mem b
  have hd := PSL28Natural_dilation_mem a
  apply PSL28Natural_le_PGammaL28Natural
  convert PSL28Natural.mul_mem ht hd using 1
  ext i
  obtain ⟨z, rfl⟩ := psl28LineEquivFin9.surjective i
  rcases z with _ | x
  · simp [psl28Relabel, psl28Translation, psl28Dilation, dvsAffinePerm]
  · simp [psl28Relabel, psl28Translation, psl28Dilation, dvsAffinePerm]

private theorem projective8Marker_sym_le_PGammaL28Natural_of_fix_infinity
    (sigma : Equiv.Perm (Fin 9))
    (hsigma : sigma ∈ Sym PGammaL28FixedPointFreeMap)
    (hfix : projective8Pullback sigma none = none) :
    sigma ∈ PGammaL28Natural := by
  let Q := projective8Pullback sigma
  let q := projective8FiniteRestriction Q hfix
  obtain ⟨k, a, b, hq⟩ :=
    projective8Marker_sym_finiteRestriction_classified sigma hsigma hfix
  change q = _ at hq
  have haff : psl28Relabel (Equiv.optionCongr (dvsAffinePerm a b)) ∈
      PGammaL28Natural := psl28Relabel_option_affine_mem a b
  have hqmem : psl28Relabel (Equiv.optionCongr q) ∈ PGammaL28Natural := by
    have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
    rcases hk with hk | hk | hk
    · rw [hq]
      simpa [hk] using haff
    · rw [hq]
      simp only [hk]
      have hopt : Equiv.optionCongr (dvsAffinePerm a b * frobeniusF8) =
          Equiv.optionCongr (dvsAffinePerm a b) * pgammaL28FrobeniusLine := by
        ext z
        rcases z with _ | x <;> rfl
      rw [hopt]
      convert PGammaL28Natural.mul_mem haff pgammaL28Frobenius_mem using 1
      ext i
      simp [pgammaL28Frobenius, psl28Relabel]
    · rw [hq]
      simp only [hk]
      have hfInv : psl28Relabel (Equiv.optionCongr frobeniusF8.symm) ∈
          PGammaL28Natural := by
        have hf := PGammaL28Natural.inv_mem pgammaL28Frobenius_mem
        convert hf using 1
      have hopt : Equiv.optionCongr (dvsAffinePerm a b * frobeniusF8.symm) =
          Equiv.optionCongr (dvsAffinePerm a b) *
            Equiv.optionCongr frobeniusF8.symm := by
        ext z
        rcases z with _ | x <;> rfl
      rw [hopt]
      convert PGammaL28Natural.mul_mem haff hfInv using 1
      ext i
      simp [psl28Relabel]
  have hQ : Equiv.optionCongr q = Q :=
    optionCongr_projective8FiniteRestriction Q hfix
  rw [hQ] at hqmem
  have hsInv : psl28Relabel Q = sigma.symm := by
    ext i
    simp [Q, projective8Pullback, psl28Relabel]
  rw [hsInv] at hqmem
  exact PGammaL28Natural.inv_mem hqmem

private theorem projective8Marker_sym_le_PGammaL28Natural :
    Sym PGammaL28FixedPointFreeMap ≤ PGammaL28Natural := by
  intro sigma hsigma
  let infinity := psl28LineEquivFin9 none
  obtain ⟨g, hg, hmove⟩ :=
    PGammaL28Natural_transitive (sigma infinity) infinity
  let tau := g * sigma
  have hgSym : g ∈ Sym PGammaL28FixedPointFreeMap :=
    PGammaL28Natural_le_projective8Marker_sym hg
  have htauSym : tau ∈ Sym PGammaL28FixedPointFreeMap :=
    (Sym PGammaL28FixedPointFreeMap).mul_mem hgSym hsigma
  have htauFix : projective8Pullback tau none = none := by
    apply psl28LineEquivFin9.injective
    have htau : tau infinity = infinity := by simpa [tau] using hmove
    have htauInv : tau.symm infinity = infinity := by
      apply tau.injective
      rw [tau.apply_symm_apply, htau]
    simpa [infinity, projective8Pullback] using htauInv
  have htau : tau ∈ PGammaL28Natural :=
    projective8Marker_sym_le_PGammaL28Natural_of_fix_infinity tau htauSym htauFix
  have : g⁻¹ * tau ∈ PGammaL28Natural :=
    PGammaL28Natural.mul_mem (PGammaL28Natural.inv_mem hg) htau
  simpa [tau] using this

/-- Exact same-ground symmetry theorem for the projective semilinear marker. -/
theorem Sym_PGammaL28FixedPointFreeMap :
    Sym PGammaL28FixedPointFreeMap = PGammaL28Natural :=
  le_antisymm projective8Marker_sym_le_PGammaL28Natural
    PGammaL28Natural_le_projective8Marker_sym

/-- Internal fixed-point-free certificate for the natural `PΓL(2,8)` action. -/
theorem PGammaL28_fixedPointFreeRepresentable :
    FixedPointFreeRepresentable PGammaL28Natural :=
  ⟨PGammaL28FixedPointFreeMap, Sym_PGammaL28FixedPointFreeMap,
    PGammaL28FixedPointFreeMap_fpf⟩

end
end BooleanFixedPointSymmetry.DanusTransitive

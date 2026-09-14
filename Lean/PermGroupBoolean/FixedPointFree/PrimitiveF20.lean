import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitiveDVSExceptions

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

open BooleanFixedPointSymmetry

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private abbrev F20Field := ZMod 5

noncomputable section

private theorem f20_two_ne_zero : (2 : F20Field) ≠ 0 := by
  intro h
  have hv : (2 % 5 : ℕ) = 0 := by
    simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val h
  norm_num at hv

private def f20Support (x : BoolSeq 5) : Finset F20Field :=
  x.lambda.map dvsF5EquivFin5.symm.toEmbedding

private def f20Row (S : Finset F20Field) : BoolSeq 5 :=
  fun i => decide (dvsF5EquivFin5.symm i ∈ S)

@[simp] private theorem f20Support_row (S : Finset F20Field) :
    f20Support (f20Row S) = S := by
  ext z
  simp [f20Support, f20Row]

@[simp] private theorem f20Row_support (x : BoolSeq 5) :
    f20Row (f20Support x) = x := by
  funext i
  simp [f20Row, f20Support]

private theorem f20Support_injective : Function.Injective f20Support := by
  intro x y h
  rw [← f20Row_support x, ← f20Row_support y, h]

/-- On a three-set, twice the coordinate sum is its affine midpoint.  In
characteristic five this is the unique point `i` for which the other two points
are `j` and `2*i-j`. -/
private def f20MarkerSet (S : Finset F20Field) : Finset F20Field :=
  if S.card = 0 then Finset.univ
  else if S.card = 3 then {2 * ∑ z ∈ S, z}
  else ∅

private def f20MidpointTransition : BoolSeq 5 → BoolSeq 5 := fun x =>
  f20Row (f20MarkerSet (f20Support x))

private noncomputable def f20Pullback
    (σ : Equiv.Perm (Fin 5)) : Equiv.Perm F20Field :=
  dvsF5EquivFin5.trans (σ.symm.trans dvsF5EquivFin5.symm)

private theorem f20Support_rightAct (x : BoolSeq 5)
    (σ : Equiv.Perm (Fin 5)) :
    f20Support (x.rightAct σ) =
      (f20Support x).map (f20Pullback σ).toEmbedding := by
  ext z
  simp [f20Support, f20Pullback, BoolSeq.lambda_rightAct]
  constructor
  · intro hz
    refine ⟨(f20Pullback σ).symm z, ?_, (f20Pullback σ).apply_symm_apply z⟩
    simpa [f20Pullback] using hz
  · rintro ⟨a, ha, haz⟩
    have hcoord := congrArg (fun w : F20Field => σ (dvsF5EquivFin5 w)) haz
    simp at hcoord
    simpa [hcoord] using ha

private theorem f20MarkerSet_equivariant_of_sym
    (σ : Equiv.Perm (Fin 5)) (hσ : σ ∈ Sym f20MidpointTransition)
    (S : Finset F20Field) :
    f20MarkerSet (S.map (f20Pullback σ).toEmbedding) =
      (f20MarkerSet S).map (f20Pullback σ).toEmbedding := by
  have h := congrArg f20Support (hσ (f20Row S))
  simpa [f20MidpointTransition, f20Support_rightAct] using h

private theorem f20_sum_map_affine (a : F20Fieldˣ) (b : F20Field)
    (S : Finset F20Field) :
    ∑ z ∈ S.map (dvsAffinePerm a b).toEmbedding, z =
      (a : F20Field) * ∑ z ∈ S, z + S.card • b := by
  rw [Finset.sum_map]
  change (∑ z ∈ S, ((a : F20Field) * z + b)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private theorem f20MarkerSet_map_affine (a : F20Fieldˣ) (b : F20Field)
    (S : Finset F20Field) :
    f20MarkerSet (S.map (dvsAffinePerm a b).toEmbedding) =
      (f20MarkerSet S).map (dvsAffinePerm a b).toEmbedding := by
  have hc : (S.map (dvsAffinePerm a b).toEmbedding).card = S.card := by simp
  by_cases h0 : S.card = 0
  · have : S = ∅ := Finset.card_eq_zero.mp h0
    subst S
    ext z
    simp [f20MarkerSet]
  · by_cases h3 : S.card = 3
    · rw [f20MarkerSet, if_neg (by simpa [hc] using h0),
        if_pos (by simpa [hc] using h3), f20MarkerSet, if_neg h0, if_pos h3]
      rw [f20_sum_map_affine, h3]
      simp only [Finset.map_singleton]
      apply congrArg (fun z : F20Field => ({z} : Finset F20Field))
      change 2 * ((a : F20Field) * ∑ t ∈ S, t + 3 • b) =
        (a : F20Field) * (2 * ∑ t ∈ S, t) + b
      simp only [nsmul_eq_mul]
      have hfive : (5 : F20Field) = 0 := ZMod.natCast_self 5
      linear_combination b * hfive
    · have hm0 : (S.map (dvsAffinePerm a b).toEmbedding).card ≠ 0 := by
        intro h; apply h0; rw [← hc, h]
      have hm3 : (S.map (dvsAffinePerm a b).toEmbedding).card ≠ 3 := by
        intro h; apply h3; rw [← hc, h]
      rw [f20MarkerSet, if_neg hm0, if_neg hm3,
        f20MarkerSet, if_neg h0, if_neg h3]
      simp

private theorem dvsAffineGenerator_mem_f20Sym (a : F20Fieldˣ) (b : F20Field) :
    dvsRelabel dvsF5EquivFin5 (dvsAffinePerm a b) ∈ Sym f20MidpointTransition := by
  intro x
  apply f20Support_injective
  change f20Support (f20Row (f20MarkerSet (f20Support (x.rightAct _)))) =
    f20Support ((f20Row (f20MarkerSet (f20Support x))).rightAct _)
  have hpull : f20Pullback (dvsRelabel dvsF5EquivFin5 (dvsAffinePerm a b)) =
      (dvsAffinePerm a b).symm := by
    ext z
    simp [f20Pullback, dvsRelabel]
  rw [f20Support_row]
  rw [f20Support_rightAct x]
  rw [f20Support_rightAct (f20Row (f20MarkerSet (f20Support x)))]
  rw [f20Support_row, hpull]
  -- The inverse affine map is again affine.
  let ai : F20Fieldˣ := a⁻¹
  let bi : F20Field := -(a⁻¹ : F20Fieldˣ) * b
  have hinv : (dvsAffinePerm a b).symm = dvsAffinePerm ai bi := by
    ext z
    change (a⁻¹ : F20Fieldˣ) * (z - b) = (ai : F20Field) * z + bi
    dsimp [ai, bi]
    ring
  rw [hinv, f20MarkerSet_map_affine]

private theorem DVSF20Natural_le_f20Sym :
    DVSF20Natural ≤ Sym f20MidpointTransition := by
  change Subgroup.closure (dvsAffineGenerators dvsF5EquivFin5) ≤ _
  rw [Subgroup.closure_le]
  rintro σ ⟨a, b, rfl⟩
  exact dvsAffineGenerator_mem_f20Sym a b

private theorem f20_first_not_pair (u v : F20Field) (huv : u ≠ v) :
    u ∉ ({v, 2 * u - v} : Finset F20Field) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨huv, ?_⟩
    intro heq
    apply huv
    have hz : u - v = 0 := by linear_combination -heq
    exact sub_eq_zero.mp hz
private theorem f20_second_ne_third (u v : F20Field) (huv : u ≠ v) :
    v ≠ 2 * u - v := by
    intro heq
    apply huv
    have hz : 2 * (u - v) = 0 := by linear_combination -heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left f20_two_ne_zero)

private theorem f20_triple_card (u v : F20Field) (huv : u ≠ v) :
    ({u, v, 2 * u - v} : Finset F20Field).card = 3 := by
  rw [Finset.card_insert_eq_ite, if_neg (f20_first_not_pair u v huv),
    Finset.card_pair (f20_second_ne_third u v huv)]

private theorem f20Pullback_preserves_midpoint
    (σ : Equiv.Perm (Fin 5)) (hσ : σ ∈ Sym f20MidpointTransition)
    (u v : F20Field) (huv : u ≠ v) :
    f20Pullback σ (2 * u - v) =
      2 * f20Pullback σ u - f20Pullback σ v := by
  let q := f20Pullback σ
  let S : Finset F20Field := {u, v, 2 * u - v}
  have hcard : S.card = 3 := f20_triple_card u v huv
  have heq := f20MarkerSet_equivariant_of_sym σ hσ S
  have hmapcard : (S.map q.toEmbedding).card = 3 := by simpa [q, hcard]
  have hsumS : 2 * ∑ z ∈ S, z = u := by
    dsimp [S]
    rw [Finset.sum_insert (f20_first_not_pair u v huv),
      Finset.sum_pair (f20_second_ne_third u v huv)]
    have hfive : (5 : F20Field) = 0 := ZMod.natCast_self 5
    linear_combination u * hfive
  have hne0 : S.card ≠ 0 := by omega
  have hmne0 : (S.map q.toEmbedding).card ≠ 0 := by omega
  rw [f20MarkerSet, if_neg hmne0, if_pos hmapcard,
      f20MarkerSet, if_neg hne0, if_pos hcard] at heq
  have hpoint := Finset.singleton_injective heq
  simp only [Finset.map_singleton] at hpoint
  change 2 * ∑ z ∈ S.map q.toEmbedding, z = q (2 * ∑ z ∈ S, z) at hpoint
  rw [Finset.sum_map, hsumS] at hpoint
  dsimp [S] at hpoint
  rw [Finset.sum_insert (f20_first_not_pair u v huv),
    Finset.sum_pair (f20_second_ne_third u v huv)] at hpoint
  change 2 * (q u + (q v + q (2 * u - v))) = q u at hpoint
  have hchar : (5 : F20Field) = 0 := ZMod.natCast_self 5
  linear_combination 3 * hpoint -
    (q u + q v + q (2 * u - v)) * hchar

private theorem f20Pullback_affine
    (σ : Equiv.Perm (Fin 5)) (hσ : σ ∈ Sym f20MidpointTransition) :
    ∃ a b : F20Field, a ≠ 0 ∧
      ∀ x, f20Pullback σ x = a * x + b := by
  let q := f20Pullback σ
  let b := q 0
  let h : F20Field → F20Field := fun x => q x - b
  have hjensen (u v : F20Field) (huv : u ≠ v) :
      h (2 * u - v) = 2 * h u - h v := by
    dsimp [h]
    rw [f20Pullback_preserves_midpoint σ hσ u v huv]
    ring
  have hzero : h 0 = 0 := by simp [h, b]
  have hdouble (x : F20Field) : h (2 * x) = 2 * h x := by
    by_cases hx : x = 0
    · subst x; simp [hzero]
    · have ht := hjensen x 0 hx
      simpa [hzero] using ht
  have hadd (x y : F20Field) : h (x + y) = h x + h y := by
    by_cases hxy : x = y
    · subst y
      simpa [two_mul] using hdouble x
    · let z : F20Field := 3 * (x + y)
      have hxz : z ≠ x := by
        intro hz
        apply hxy
        dsimp [z] at hz
        have hfive : (5 : F20Field) = 0 := ZMod.natCast_self 5
        linear_combination 3 * hz - (x + 2 * y) * hfive
      have hj := hjensen z x hxz
      have harg : 2 * z - x = y := by
        dsimp [z]
        have hfive : (5 : F20Field) = 0 := ZMod.natCast_self 5
        linear_combination (x + y) * hfive
      rw [harg] at hj
      have hz2 : 2 * z = x + y := by
        dsimp [z]
        have hfive : (5 : F20Field) = 0 := ZMod.natCast_self 5
        linear_combination (x + y) * hfive
      calc
        h (x + y) = h (2 * z) := congrArg h hz2.symm
        _ = 2 * h z := hdouble z
        _ = h x + (2 * h z - h x) := by ring
        _ = h x + h y := by rw [← hj]
  let H : F20Field →+ F20Field :=
    { toFun := h
      map_zero' := hzero
      map_add' := hadd }
  let a := H 1
  have hscalar (x : F20Field) : H x = a * x := by
    calc
      H x = H (x.val • (1 : F20Field)) := by
        congr 1
        simpa [nsmul_eq_mul] using (ZMod.natCast_zmod_val x).symm
      _ = x.val • H 1 := H.map_nsmul 1 x.val
      _ = a * x := by
        rw [show H 1 = a from rfl]
        simp only [nsmul_eq_mul]
        rw [ZMod.natCast_zmod_val]
        ring
  have ha : a ≠ 0 := by
    intro ha
    have hconst : ∀ x, q x = b := by
      intro x
      have ht := hscalar x
      change q x - b = a * x at ht
      rw [ha, zero_mul] at ht
      linear_combination ht
    have ht := q.injective ((hconst 0).trans (hconst 1).symm)
    norm_num at ht
  refine ⟨a, b, ha, ?_⟩
  intro x
  have ht := hscalar x
  change q x - b = a * x at ht
  linear_combination ht

private theorem f20Sym_le_DVSF20Natural :
    Sym f20MidpointTransition ≤ DVSF20Natural := by
  intro σ hσ
  obtain ⟨a, b, ha, hq⟩ := f20Pullback_affine σ hσ
  let au : F20Fieldˣ := Units.mk0 a ha
  have hqeq : f20Pullback σ = dvsAffinePerm au b := by
    ext x
    exact hq x
  have hσeq : σ = dvsRelabel dvsF5EquivFin5
      (dvsAffinePerm au b).symm := by
    ext i
    have hsymm : (f20Pullback σ).symm = (dvsAffinePerm au b).symm :=
      congrArg (fun p : Equiv.Perm F20Field => p.symm) hqeq
    have hi := congrArg (fun p : Equiv.Perm F20Field =>
      dvsF5EquivFin5 (p (dvsF5EquivFin5.symm i))) hsymm
    exact congrArg Fin.val (by simpa [f20Pullback, dvsRelabel] using hi)
  rw [hσeq]
  let ai : F20Fieldˣ := au⁻¹
  let bi : F20Field := -(au⁻¹ : F20Fieldˣ) * b
  have hinv : (dvsAffinePerm au b).symm = dvsAffinePerm ai bi := by
    ext z
    change (au⁻¹ : F20Fieldˣ) * (z - b) = (ai : F20Field) * z + bi
    dsimp [ai, bi]
    ring
  rw [hinv]
  exact Subgroup.subset_closure ⟨ai, bi, rfl⟩

private theorem f20MidpointTransition_sym :
    Sym f20MidpointTransition = DVSF20Natural :=
  le_antisymm f20Sym_le_DVSF20Natural DVSF20Natural_le_f20Sym

private theorem f20MarkerSet_card (S : Finset F20Field) :
    (f20MarkerSet S).card = if S.card = 0 then 5 else if S.card = 3 then 1 else 0 := by
  by_cases h0 : S.card = 0
  · simp [f20MarkerSet, h0]
  · by_cases h3 : S.card = 3 <;> simp [f20MarkerSet, h0, h3]

private theorem f20MidpointTransition_fixedPointFree :
    FixedPointFree f20MidpointTransition := by
  intro x hx
  have hs := congrArg (fun y => (f20Support y).card) hx
  simp only [f20MidpointTransition, f20Support_row] at hs
  rw [f20MarkerSet_card] at hs
  have hbound : (f20Support x).card ≤ 5 := by
    simpa using Finset.card_le_univ (f20Support x)
  split at hs
  next h0 => omega
  next h0 =>
    split at hs
    next h3 => omega
    next h3 => omega

/-- Exact fixed-point-free midpoint certificate for the literal degree-five
DVS action `F20 = AGL(1,5)`. -/
theorem FixedPointFreeRepresentable_DVSF20Natural :
    FixedPointFreeRepresentable DVSF20Natural :=
  ⟨f20MidpointTransition, f20MidpointTransition_sym,
    f20MidpointTransition_fixedPointFree⟩

end

end BooleanFixedPointSymmetry.DanusTransitive

import PermGroupBoolean.Q2fpf.L10PGL29LowHighIncidence
import PermGroupBoolean.Q2fpf.L10PGL29FrobeniusNormalizer

/-!
# Weight three and seven Frobenius incidence for PGL(2,9)

The standard three-set has point orbits of sizes `3 + 6 + 1`.  This file
constructs its six `S₃` transformations abstractly and uses their free orbit on
the six ordinary outside points; no enumeration of the ten-point ground occurs.
-/

open PermGroupBoolean
namespace PermGroupBoolean.Q2fpf.L10PGL29
noncomputable section
open BoolSeq
set_option maxRecDepth 10000

local instance pgl29WeightThreeFintypeF9 : Fintype F9 := Fintype.ofFinite _

private abbrev lp (z : PGL29ProjectiveLine) : Fin 10 := pgl29LineEquivFin10 z

/-- The standard set `{∞,0,1}`. -/
noncomputable def PGL29StandardTripleSet : Finset (Fin 10) :=
  {lp none, lp (some 0), lp (some 1)}

/-- The singleton orbit `{2}` of the standard three-set stabilizer. -/
noncomputable def PGL29StandardTripleSpecialPoint : Fin 10 := lp (some 2)

private noncomputable def stdR : Equiv.Perm (Fin 10) :=
  pgl29Relabel (pgl29Translation 1) * pgl29Relabel (pgl29Dilation (-1))
private noncomputable def stdS : Equiv.Perm (Fin 10) := pgl29Relabel pgl29Inversion

private theorem stdR_mem : stdR ∈ PGL29Natural :=
  PGL29Natural.mul_mem (PGL29Natural_translation_mem 1)
    (PGL29Natural_dilation_mem (-1))
private theorem stdS_mem : stdS ∈ PGL29Natural := PGL29Natural_inversion_mem

private inductive StdS3 | one | r | s | rs | sr | rsr deriving DecidableEq
private instance : Fintype StdS3 where
  elems := {.one, .r, .s, .rs, .sr, .rsr}
  complete := by intro u; cases u <;> simp
private noncomputable def StdS3.toPerm : StdS3 → Equiv.Perm (Fin 10)
  | .one => 1 | .r => stdR | .s => stdS | .rs => stdR * stdS
  | .sr => stdS * stdR | .rsr => stdR * stdS * stdR

private theorem char_three : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
private theorem two_ne_zero : (2 : F9) ≠ 0 := by
  intro h
  have h10 : (1 : F9) = 0 := by
    calc
      (1 : F9) = (3 : F9) - (2 : F9) := by norm_num
      _ = 0 - 0 := by rw [char_three, h]
      _ = 0 := by simp
  exact (zero_ne_one (show (0 : F9) = 1 from h10.symm))
private theorem two_ne_one : (2 : F9) ≠ 1 := by
  intro h
  have h10 : (1 : F9) = 0 := by
    calc
      (1 : F9) = (2 : F9) - 1 := by norm_num
      _ = 1 - 1 := by rw [h]
      _ = 0 := by simp
  exact (zero_ne_one (show (0 : F9) = 1 from h10.symm))

private theorem stdR_apply_some (x : F9) : stdR (lp (some x)) = lp (some (1-x)) := by
  simp [stdR, lp, pgl29Relabel, pgl29Translation, pgl29Dilation]
  ring
private theorem stdR_apply_none : stdR (lp none) = lp none := by
  simp [stdR, lp, pgl29Relabel, pgl29Translation, pgl29Dilation]
private theorem stdS_apply_some (x : F9) (hx : x ≠ 0) :
    stdS (lp (some x)) = lp (some x⁻¹) := by
  simp [stdS, lp, pgl29Relabel, pgl29Inversion_some_of_ne_zero x hx]
private theorem stdS_apply_zero : stdS (lp (some 0)) = lp none := by
  simp [stdS, lp, pgl29Relabel]
private theorem stdS_apply_none : stdS (lp none) = lp (some 0) := by
  simp [stdS, lp, pgl29Relabel]

private theorem stdR_sq : stdR * stdR = 1 := by
  apply Equiv.ext; intro i
  generalize h : pgl29LineEquivFin10.symm i = z
  rcases z with _ | x
  · have hi : i = lp none := by simpa [lp] using congrArg pgl29LineEquivFin10 h
    simp [hi, stdR_apply_none]
  · have hi : i = lp (some x) := by simpa [lp] using congrArg pgl29LineEquivFin10 h
    rw [hi]
    simp [Equiv.Perm.mul_apply, stdR_apply_some, lp]
private theorem stdS_sq : stdS * stdS = 1 := by
  apply Equiv.ext; intro i
  apply pgl29LineEquivFin10.symm.injective
  simp [stdS, pgl29Relabel]
  exact pgl29Inversion.left_inv (pgl29LineEquivFin10.symm i)

private theorem std_braid : stdR * stdS * stdR = stdS * stdR * stdS := by
  apply Equiv.ext; intro i
  generalize h : pgl29LineEquivFin10.symm i = z
  rcases z with _ | x
  · have hi : i = lp none := by simpa [lp] using congrArg pgl29LineEquivFin10 h
    rw [hi]
    simp [stdR_apply_none, stdS_apply_none, stdR_apply_some,
      stdS_apply_some, two_ne_zero, lp]
  · have hi : i = lp (some x) := by simpa [lp] using congrArg pgl29LineEquivFin10 h
    rw [hi]
    by_cases hx0 : x = 0
    · subst x
      simp [stdR_apply_some, stdS_apply_zero, stdS_apply_none,
        stdR_apply_none, stdS_apply_some, lp]
    · by_cases hx1 : x = 1
      · subst x
        simp [stdR_apply_some, stdS_apply_zero, stdS_apply_none,
          stdR_apply_none, stdS_apply_some, lp]
      · have h1x : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
        simp only [Equiv.Perm.mul_apply, stdR_apply_some,
          stdS_apply_some _ hx0, stdS_apply_some _ h1x]
        have hi : x⁻¹ ≠ 1 := by simpa [inv_eq_one] using hx1
        rw [stdS_apply_some _ (sub_ne_zero.mpr (Ne.symm hi))]
        congr 3
        have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
        field_simp [hx0, h1x, hx1']
        ring

private theorem StdS3.toPerm_mem (u : StdS3) : StdS3.toPerm u ∈ PGL29Natural := by
  cases u
  · exact PGL29Natural.one_mem
  · exact stdR_mem
  · exact stdS_mem
  · exact PGL29Natural.mul_mem stdR_mem stdS_mem
  · exact PGL29Natural.mul_mem stdS_mem stdR_mem
  · exact PGL29Natural.mul_mem (PGL29Natural.mul_mem stdR_mem stdS_mem) stdR_mem

private theorem StdS3.preserves_standard (u : StdS3) :
    Finset.map (StdS3.toPerm u).toEmbedding PGL29StandardTripleSet =
      PGL29StandardTripleSet := by
  have hr : Finset.map stdR.toEmbedding PGL29StandardTripleSet =
      PGL29StandardTripleSet := by
    ext i
    simp [PGL29StandardTripleSet, stdR_apply_none, stdR_apply_some, lp]
    tauto
  have hs : Finset.map stdS.toEmbedding PGL29StandardTripleSet =
      PGL29StandardTripleSet := by
    ext i
    simp [PGL29StandardTripleSet, stdS_apply_none, stdS_apply_zero,
      stdS_apply_some, lp]
    tauto
  have comp (a b : Equiv.Perm (Fin 10))
      (ha : Finset.map a.toEmbedding PGL29StandardTripleSet = PGL29StandardTripleSet)
      (hb : Finset.map b.toEmbedding PGL29StandardTripleSet = PGL29StandardTripleSet) :
      Finset.map (a*b).toEmbedding PGL29StandardTripleSet = PGL29StandardTripleSet := by
    calc
      Finset.map (a*b).toEmbedding PGL29StandardTripleSet =
          Finset.map a.toEmbedding (Finset.map b.toEmbedding PGL29StandardTripleSet) := by
            rw [Finset.map_map]; rfl
      _ = PGL29StandardTripleSet := by rw [hb, ha]
  cases u with
  | one => exact Finset.map_refl
  | r => exact hr
  | s => exact hs
  | rs => exact comp stdR stdS hr hs
  | sr => exact comp stdS stdR hs hr
  | rsr => exact comp (stdR*stdS) stdR (comp stdR stdS hr hs) hr

private theorem standard_special_fixed (u : StdS3) :
    StdS3.toPerm u PGL29StandardTripleSpecialPoint = PGL29StandardTripleSpecialPoint := by
  have hr : stdR PGL29StandardTripleSpecialPoint = PGL29StandardTripleSpecialPoint := by
    rw [PGL29StandardTripleSpecialPoint, stdR_apply_some]
    congr 3
    linear_combination -char_three
  have hi : (2 : F9)⁻¹ = 2 := by
    apply (mul_left_cancel₀ two_ne_zero)
    rw [mul_inv_cancel₀ two_ne_zero]
    linear_combination -char_three
  have hs : stdS PGL29StandardTripleSpecialPoint = PGL29StandardTripleSpecialPoint := by
    rw [PGL29StandardTripleSpecialPoint, stdS_apply_some _ two_ne_zero, hi]
  cases u <;> simp [StdS3.toPerm, hr, hs]

private theorem standard_nonidentity_no_fixed_ordinary (x : Fin 10)
    (hxT : x ∉ PGL29StandardTripleSet)
    (hx2 : x ≠ PGL29StandardTripleSpecialPoint)
    (u : StdS3) (hu : u ≠ .one) : StdS3.toPerm u x ≠ x := by
  let z := pgl29LineEquivFin10.symm x
  have hznone : z ≠ none := by
    intro h; apply hxT
    have : x = lp none := by simpa [z, lp] using congrArg pgl29LineEquivFin10 h
    simp [PGL29StandardTripleSet, this]
  obtain ⟨a, ha⟩ : ∃ a : F9, z = some a := by
    cases hz : z with
    | none => exact False.elim (hznone hz)
    | some a => exact ⟨a, rfl⟩
  have hxa : x = lp (some a) := by rw [← ha]; simp [z, lp]
  have ha0 : a ≠ 0 := by
    intro h; apply hxT; simp [PGL29StandardTripleSet, hxa, h]
  have ha1 : a ≠ 1 := by
    intro h; apply hxT; simp [PGL29StandardTripleSet, hxa, h]
  have ha2 : a ≠ 2 := by intro h; apply hx2; simp [PGL29StandardTripleSpecialPoint, hxa, h]
  rw [hxa]
  cases u with
  | one => contradiction
  | r =>
      simp only [StdS3.toPerm, stdR_apply_some]
      intro h; apply ha2
      apply pgl29LineEquivFin10.injective at h
      have heq := Option.some.inj h
      linear_combination -2 * heq - a * char_three
  | s =>
      simp only [StdS3.toPerm, stdS_apply_some _ ha0]
      intro h; apply pgl29LineEquivFin10.injective at h
      have haeq : a⁻¹ = a := Option.some.inj h
      have hsq : a*a=1 := by
        calc a*a = a*a⁻¹ := congrArg (a*·) haeq.symm
             _=1 := mul_inv_cancel₀ ha0
      have : (a-1)*(a-2)=0 := by
        linear_combination hsq - (a - 1) * char_three
      rcases mul_eq_zero.mp this with h | h
      · exact ha1 (sub_eq_zero.mp h)
      · exact ha2 (sub_eq_zero.mp h)
  | rs =>
      simp only [StdS3.toPerm, Equiv.Perm.mul_apply, stdS_apply_some _ ha0,
        stdR_apply_some]
      intro h; apply pgl29LineEquivFin10.injective at h
      have heq := Option.some.inj h
      have hsq : a*a=a-1 := by
        calc a*a = a*(1-a⁻¹) := congrArg (a*·) heq.symm
             _ = a-1 := by field_simp
      have : (a-2)*(a-2)=0 := by
        linear_combination hsq - (a - 1) * char_three
      exact ha2 (sub_eq_zero.mp (mul_self_eq_zero.mp this))
  | sr =>
      have h1a : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
      simp only [StdS3.toPerm, Equiv.Perm.mul_apply, stdR_apply_some,
        stdS_apply_some _ h1a]
      intro h; apply pgl29LineEquivFin10.injective at h
      have heq := Option.some.inj h
      have hsq : a*(1-a)=1 := by
        calc a*(1-a) = (1-a)⁻¹*(1-a) := congrArg (·*(1-a)) heq.symm
             _=1 := inv_mul_cancel₀ h1a
      have : (a-2)*(a-2)=0 := by
        linear_combination -hsq + (1-a)*char_three
      exact ha2 (sub_eq_zero.mp (mul_self_eq_zero.mp this))
  | rsr =>
      have h1a : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
      simp only [StdS3.toPerm, Equiv.Perm.mul_apply, stdR_apply_some,
        stdS_apply_some _ h1a]
      intro h; apply pgl29LineEquivFin10.injective at h
      have heq := Option.some.inj h
      have he : a*(1-a) = -a := by
        calc a*(1-a) = (1-(1-a)⁻¹)*(1-a) := congrArg (·*(1-a)) heq.symm
             _ = -a := by field_simp [h1a]; ring
      have : a*(a-2)=0 := by
        linear_combination -he
      exact (mul_ne_zero ha0 (sub_ne_zero.mpr ha2)) this

private noncomputable def stdOrbit (x : Fin 10) : Finset (Fin 10) :=
  Finset.univ.image (fun u : StdS3 => StdS3.toPerm u x)

private noncomputable def StdS3.rel : StdS3 → StdS3 → StdS3
  | .one, u => u
  | .r, .one => .r | .r, .r => .one | .r, .s => .rs
  | .r, .rs => .s | .r, .sr => .rsr | .r, .rsr => .sr
  | .s, .one => .s | .s, .r => .sr | .s, .s => .one
  | .s, .rs => .rsr | .s, .sr => .r | .s, .rsr => .rs
  | .rs, .one => .sr | .rs, .r => .s | .rs, .s => .rsr
  | .rs, .rs => .one | .rs, .sr => .rs | .rs, .rsr => .r
  | .sr, .one => .rs | .sr, .r => .rsr | .sr, .s => .r
  | .sr, .rs => .sr | .sr, .sr => .one | .sr, .rsr => .s
  | .rsr, .one => .rsr | .rsr, .r => .rs | .rsr, .s => .sr
  | .rsr, .rs => .r | .rsr, .sr => .s | .rsr, .rsr => .one

private theorem StdS3.rel_toPerm (v u : StdS3) :
    (StdS3.toPerm v)⁻¹ * StdS3.toPerm u = StdS3.toPerm (StdS3.rel v u) := by
  have hrinv : stdR⁻¹ = stdR := inv_eq_of_mul_eq_one_left stdR_sq
  have hsinv : stdS⁻¹ = stdS := inv_eq_of_mul_eq_one_left stdS_sq
  have hrr (a : Equiv.Perm (Fin 10)) : a * stdR * stdR = a := by
    rw [mul_assoc, stdR_sq, mul_one]
  have hss (a : Equiv.Perm (Fin 10)) : a * stdS * stdS = a := by
    rw [mul_assoc, stdS_sq, mul_one]
  have hbraidR : stdS * stdR * stdS * stdR = stdR * stdS := by
    rw [← std_braid, hrr]
  have hbraidRS : stdS * stdR * stdS * stdR * stdS = stdR := by
    rw [hbraidR, hss]
  cases v <;> cases u <;>
    simp [StdS3.toPerm, StdS3.rel, hrinv, hsinv, std_braid,
      hrr, hss, hbraidR, hbraidRS, ← mul_assoc, stdR_sq, stdS_sq]

private theorem StdS3.rel_eq_one_iff (v u : StdS3) :
    StdS3.rel v u = .one ↔ u = v := by
  cases v <;> cases u <;> simp [StdS3.rel]

private theorem stdOrbit_card_ordinary (x : Fin 10)
    (hxT : x ∉ PGL29StandardTripleSet) (hx2 : x ≠ PGL29StandardTripleSpecialPoint) :
    (stdOrbit x).card = 6 := by
  rw [stdOrbit, Finset.card_image_iff.mpr]
  · rfl
  · intro u _ v _ huv
    by_contra hne
    have hfix : ((StdS3.toPerm v)⁻¹ * StdS3.toPerm u) x = x := by simp [huv]
    have hw : StdS3.rel v u ≠ .one := by
      simpa [StdS3.rel_eq_one_iff] using hne
    exact standard_nonidentity_no_fixed_ordinary x hxT hx2 (StdS3.rel v u) hw
      (by simpa [← StdS3.rel_toPerm] using hfix)

/-- The standard stabilizer is transitive on the six-point ordinary outside block. -/
theorem PGL29Natural_standardTriple_stabilizer_moves_ordinary
    (i j : Fin 10) (hiT : i ∉ PGL29StandardTripleSet)
    (hjT : j ∉ PGL29StandardTripleSet)
    (hi2 : i ≠ PGL29StandardTripleSpecialPoint)
    (hj2 : j ≠ PGL29StandardTripleSpecialPoint) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      Finset.map g.toEmbedding PGL29StandardTripleSet = PGL29StandardTripleSet ∧ g i = j := by
  have hc : (Finset.univ \ (PGL29StandardTripleSet ∪
      {PGL29StandardTripleSpecialPoint})).card = 6 := by
    rw [Finset.card_sdiff]
    have h20 : lp (some 2) ≠ lp (some 0) := by simp [lp, two_ne_zero]
    have h21 : lp (some 2) ≠ lp (some 1) := by simp [lp, two_ne_one]
    have h01 : lp (some 0) ≠ lp (some 1) := by simp [lp]
    have hn0 : lp none ≠ lp (some 0) := by simp [lp]
    have hn1 : lp none ≠ lp (some 1) := by simp [lp]
    have hn2 : lp none ≠ lp (some 2) := by simp [lp]
    have htriple : PGL29StandardTripleSet.card = 3 := by
      simp [PGL29StandardTripleSet, h01, hn0, hn1]
    have hspecial : PGL29StandardTripleSpecialPoint ∉ PGL29StandardTripleSet := by
      simp [PGL29StandardTripleSet, PGL29StandardTripleSpecialPoint,
        h20, h21, hn2]
    have hunion : (PGL29StandardTripleSet ∪
        {PGL29StandardTripleSpecialPoint}).card = 4 := by
      rw [Finset.card_union_of_disjoint]
      · simp [htriple]
      · simpa [Finset.disjoint_singleton_right]
    simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hunion]
  have hsub : stdOrbit i ⊆ Finset.univ \
      (PGL29StandardTripleSet ∪ {PGL29StandardTripleSpecialPoint}) := by
    intro z hz
    simp only [stdOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨u, rfl⟩ := hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    push_neg
    constructor
    · intro h
      apply hiT
      have hm := StdS3.preserves_standard u
      have hb := congrArg (fun s => StdS3.toPerm u i ∈ s) hm
      simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using
        (iff_of_eq hb).mpr h
    · intro h
      apply hi2
      apply (StdS3.toPerm u).injective
      simpa [standard_special_fixed] using h
  have heq : stdOrbit i = Finset.univ \
      (PGL29StandardTripleSet ∪ {PGL29StandardTripleSpecialPoint}) := by
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [stdOrbit_card_ordinary i hiT hi2, hc])
  have hj : j ∈ stdOrbit i := by rw [heq]; simp [hjT, hj2]
  simp only [stdOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hj
  obtain ⟨u, hu⟩ := hj
  exact ⟨StdS3.toPerm u, StdS3.toPerm_mem u, StdS3.preserves_standard u, hu⟩

private theorem exists_perm_map_finset_of_card_eq
    (s t : Finset (Fin 10)) (hcard : s.card = t.card) :
    ∃ p : Equiv.Perm (Fin 10), Finset.map p.toEmbedding s = t := by
  classical
  let es : ↥s ≃ ↥t := Finset.equivOfCardEq hcard
  have hc : Fintype.card {z : Fin 10 // z ∉ s} =
      Fintype.card {z : Fin 10 // z ∉ t} := by
    simp only [Fintype.card_subtype_compl]
    simpa using congrArg (fun k => 10 - k) hcard
  let ec : {z : Fin 10 // z ∉ s} ≃ {z : Fin 10 // z ∉ t} := Fintype.equivOfCardEq hc
  let p : Equiv.Perm (Fin 10) :=
    (Equiv.sumCompl (fun z : Fin 10 => z ∈ s)).symm.trans
      ((Equiv.sumCongr es ec).trans (Equiv.sumCompl (fun z : Fin 10 => z ∈ t)))
  refine ⟨p, ?_⟩
  ext z
  simp only [Finset.mem_map_equiv]
  by_cases hz : z ∈ t
  · have : p.symm z ∈ s := by
      change (((Equiv.sumCompl (fun z : Fin 10 => z ∈ s)).symm.trans
        ((Equiv.sumCongr es ec).trans
          (Equiv.sumCompl (fun z : Fin 10 => z ∈ t)))).symm z) ∈ s
      simp [hz]
    simp [hz, this]
  · have : p.symm z ∉ s := by
      change (((Equiv.sumCompl (fun z : Fin 10 => z ∈ s)).symm.trans
        ((Equiv.sumCongr es ec).trans
          (Equiv.sumCompl (fun z : Fin 10 => z ∈ t)))).symm z) ∉ s
      simpa [hz] using (ec.symm ⟨z, hz⟩).property
    simp [hz, this]

private theorem normalize_three_set (s : Finset (Fin 10)) (hs : s.card = 3) :
    ∃ p : Equiv.Perm (Fin 10), p ∈ PGL29Natural ∧
      Finset.map p.toEmbedding s = PGL29StandardTripleSet := by
  have hstd : PGL29StandardTripleSet.card = 3 := by
    simp [PGL29StandardTripleSet, lp]
  obtain ⟨π, hπ⟩ := exists_perm_map_finset_of_card_eq s PGL29StandardTripleSet
    (hs.trans hstd.symm)
  obtain ⟨p, hp, hagree⟩ := PGL29Natural_agrees_on_small_subset s (by omega) π
  refine ⟨p, hp, ?_⟩
  ext z
  simp only [Finset.mem_map_equiv]
  constructor
  · intro hz
    have he := hagree (p.symm z) hz
    have he' : π (p.symm z) = z := by simpa using he.symm
    rw [← hπ, Finset.mem_map_equiv, ← he', π.symm_apply_apply]
    exact hz
  · intro hz
    rw [← hπ, Finset.mem_map_equiv] at hz
    have he := hagree (π.symm z) hz
    have he' : p (π.symm z) = z := by simpa using he
    rw [← he', p.symm_apply_apply]
    exact hz

private theorem rightAct_eq_of_map_lambda_eq
    (x : BoolSeq 10) (g : Equiv.Perm (Fin 10))
    (h : Finset.map g.toEmbedding x.lambda = x.lambda) :
    x.rightAct g = x := by
  funext i
  apply Bool.eq_iff_iff.mpr
  have h' := congrArg (fun s => g i ∈ s) h
  simpa only [BoolSeq.rightAct_apply, ← BoolSeq.mem_lambda,
    Finset.mem_map_equiv, Equiv.symm_apply_apply] using (iff_of_eq h').symm

private theorem card_three_stabilizer_moves
    (s : Finset (Fin 10)) (hs : s.card = 3) (p : Equiv.Perm (Fin 10))
    (hp : p ∈ PGL29Natural)
    (hpmap : Finset.map p.toEmbedding s = PGL29StandardTripleSet)
    (i j : Fin 10) (hsame : (i ∈ s ↔ j ∈ s))
    (hspecial : p i = PGL29StandardTripleSpecialPoint ↔
      p j = PGL29StandardTripleSpecialPoint) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  by_cases hi : i ∈ s
  · let π : Equiv.Perm (Fin 10) := Equiv.swap i j
    obtain ⟨g, hg, hagree⟩ := PGL29Natural_agrees_on_small_subset s (by omega) π
    have hmaps : ∀ z ∈ s, g z ∈ s := by
      intro z hz
      rw [hagree z hz]
      have hj : j ∈ s := hsame.mp hi
      by_cases hzi : z = i
      · subst z; simpa [π] using hj
      · by_cases hzj : z = j
        · subst z; simpa [π] using hi
        · simpa [π, Equiv.swap_apply_def, hzi, hzj] using hz
    refine ⟨g, hg, Finset.eq_of_subset_of_card_le ?_ (by simp), ?_⟩
    · intro z hz
      rw [Finset.mem_map_equiv] at hz
      simpa using hmaps (g.symm z) hz
    · rw [hagree i hi]
      simp [π]
  · have hj : j ∉ s := by simpa [hsame] using hi
    by_cases his : p i = PGL29StandardTripleSpecialPoint
    · have hjs := hspecial.mp his
      have hij : i = j := p.injective (his.trans hjs.symm)
      exact ⟨1, PGL29Natural.one_mem, Finset.map_refl, hij⟩
    · have hjs : p j ≠ PGL29StandardTripleSpecialPoint := by simpa [hspecial] using his
      have hpi : p i ∉ PGL29StandardTripleSet := by
        rw [← hpmap, Finset.mem_map_equiv]
        simpa using hi
      have hpj : p j ∉ PGL29StandardTripleSet := by
        rw [← hpmap, Finset.mem_map_equiv]
        simpa using hj
      obtain ⟨h, hh, hhmap, hhij⟩ :=
        PGL29Natural_standardTriple_stabilizer_moves_ordinary
          (p i) (p j) hpi hpj his hjs
      let g := p.symm * h * p
      refine ⟨g, PGL29Natural.mul_mem
        (PGL29Natural.mul_mem (PGL29Natural.inv_mem hp) hh) hp, ?_, ?_⟩
      · calc
          Finset.map g.toEmbedding s = Finset.map p.symm.toEmbedding
              (Finset.map h.toEmbedding (Finset.map p.toEmbedding s)) := by
                rw [Finset.map_map, Finset.map_map]; rfl
          _ = s := by
            rw [hpmap, hhmap]
            have hb := congrArg (Finset.map p.symm.toEmbedding) hpmap
            simpa [Finset.map_map] using hb.symm
      · simp [g, hhij]

/-- Frobenius same-`g` incidence on the weight-three layer.  The conjugate
transporter makes Frobenius preserve the distinguished singleton of the
`3+6+1` stabilizer orbit decomposition. -/
theorem PGL29Natural_frobenius_weightThree_same_g_incidence
    (x : BoolSeq 10) (hweight : x.lambda.card = 3) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      x.rightAct pgammaL29Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 10,
        (∀ τ : Equiv.Perm (Fin 10), τ ∈ PGL29Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL29Frobenius = y.rightAct g := by
  let σ := pgammaL29Frobenius
  obtain ⟨p, hp, hpmap⟩ := normalize_three_set x.lambda hweight
  have hσinv : σ⁻¹ = σ := by
    dsimp [σ]
    have h := pow_orderOf_eq_one pgammaL29Frobenius
    rw [pgammaL29Frobenius_order] at h
    apply inv_eq_of_mul_eq_one_left
    simpa [pow_two] using h
  let q := σ * p * σ⁻¹
  have hq : q ∈ PGL29Natural := by
    exact (Subgroup.mem_normalizer_iff.mp
      pgammaL29Frobenius_mem_PGL29Natural_normalizer p).mp hp
  let g := p.symm * q
  have hg : g ∈ PGL29Natural := PGL29Natural.mul_mem (PGL29Natural.inv_mem hp) hq
  have hσstd : Finset.map σ.toEmbedding PGL29StandardTripleSet =
      PGL29StandardTripleSet := by
    ext z
    simp only [Finset.mem_map_equiv]
    have hfix (w : PGL29ProjectiveLine) (hw : w = none ∨ w = some 0 ∨ w = some 1) :
        σ (lp w) = lp w := by
      rcases hw with rfl | rfl | rfl
      all_goals simp [σ, pgammaL29Frobenius, pgammaL29FrobeniusLine,
        frobeniusF9, pgl29Relabel, lp]
    have hfixsym (w : PGL29ProjectiveLine)
        (hw : w = none ∨ w = some 0 ∨ w = some 1) : σ.symm (lp w) = lp w := by
      apply σ.injective
      simp [hfix w hw]
    simp only [PGL29StandardTripleSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases h with h | h | h
      · left; have he := congrArg σ h
        simpa [hfix none (Or.inl rfl)] using he
      · right; left; have he := congrArg σ h
        simpa [hfix (some 0) (Or.inr (Or.inl rfl))] using he
      · right; right; have he := congrArg σ h
        simpa [hfix (some 1) (Or.inr (Or.inr rfl))] using he
    · intro h
      rcases h with h | h | h
      · left; rw [h, hfixsym none (Or.inl rfl)]
      · right; left; rw [h, hfixsym (some 0) (Or.inr (Or.inl rfl))]
      · right; right; rw [h, hfixsym (some 1) (Or.inr (Or.inr rfl))]
  have hsource : x.rightAct σ = x.rightAct g := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [BoolSeq.rightAct_apply, ← BoolSeq.mem_lambda]
    have he : σ i ∈ x.lambda ↔ p (σ i) ∈ PGL29StandardTripleSet := by
      rw [← hpmap, Finset.mem_map_equiv]
      simp
    have hfrob_std : σ (p (σ i)) ∈ PGL29StandardTripleSet ↔
        p (σ i) ∈ PGL29StandardTripleSet := by
      have hm := congrArg (fun s => σ (p (σ i)) ∈ s) hσstd
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hm
      exact (iff_of_eq hm).symm
    have hgi : g i = p.symm (σ (p (σ i))) := by
      simp [g, q, hσinv]
    rw [hgi, ← Finset.mem_map_equiv, hpmap]
    exact he.trans hfrob_std.symm
  refine ⟨g, hg, hsource, ?_⟩
  intro y hy
  funext i
  have hsame : (σ i ∈ x.lambda ↔ g i ∈ x.lambda) := by
    have he := congrFun hsource i
    simpa only [BoolSeq.rightAct_apply, BoolSeq.mem_lambda] using Bool.eq_iff_iff.mp he
  have hspecial : p (σ i) = PGL29StandardTripleSpecialPoint ↔
      p (g i) = PGL29StandardTripleSpecialPoint := by
    have hgi : p (g i) = σ (p (σ i)) := by simp [g, q, hσinv]
    rw [hgi]
    have hσspecial : σ PGL29StandardTripleSpecialPoint =
        PGL29StandardTripleSpecialPoint := by
      simp only [σ, PGL29StandardTripleSpecialPoint, pgammaL29Frobenius,
        pgammaL29FrobeniusLine, frobeniusF9, pgl29Relabel, lp,
        Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.optionCongr_apply,
        Option.map_some, Equiv.coe_fn_mk]
      congr 2
      linear_combination 2 * char_three
    constructor
    · intro h
      rw [h, hσspecial]
    · intro h
      apply σ.injective
      rw [h, hσspecial]
  obtain ⟨τ, hτ, hτmap, hmove⟩ := card_three_stabilizer_moves
    x.lambda hweight p hp hpmap (σ i) (g i) hsame hspecial
  have hxτ : x.rightAct τ = x := rightAct_eq_of_map_lambda_eq x τ hτmap
  have hyτ := congrFun (hy τ hτ hxτ) (σ i)
  simpa only [BoolSeq.rightAct_apply, hmove] using hyτ.symm

/-- The complementary weight-seven form of the same Frobenius incidence. -/
theorem PGL29Natural_frobenius_weightSeven_same_g_incidence
    (x : BoolSeq 10) (hweight : x.lambda.card = 7) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      x.rightAct pgammaL29Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 10,
        (∀ τ : Equiv.Perm (Fin 10), τ ∈ PGL29Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL29Frobenius = y.rightAct g := by
  have hc : x.lambdaᶜ.card = 3 := by
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  let xc : BoolSeq 10 := fun i => !x i
  have hclambda : xc.lambda = x.lambdaᶜ := by
    ext i
    simp [xc, BoolSeq.mem_lambda]
  obtain ⟨g, hg, hcg, hinc⟩ :=
    PGL29Natural_frobenius_weightThree_same_g_incidence xc (by rw [hclambda]; exact hc)
  refine ⟨g, hg, ?_, ?_⟩
  · funext i
    have := congrFun hcg i
    simpa [xc, BoolSeq.rightAct_apply] using congrArg (fun b => !b) this
  · intro y hy
    apply hinc y
    intro τ hτ hcτ
    apply hy τ hτ
    funext i
    have := congrFun hcτ i
    simpa [xc, BoolSeq.rightAct_apply] using congrArg (fun b => !b) this

end
end L10PGL29

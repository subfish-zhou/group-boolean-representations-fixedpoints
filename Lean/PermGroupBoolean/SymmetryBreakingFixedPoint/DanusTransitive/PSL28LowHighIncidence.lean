import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitivePGammaL28

/-!
# Low and high source layers for the natural `PSL(2,8)` action

This file contains the part of fixed-target Frobenius transport which does not
involve the two middle layers (weights four and five).  All arguments use the
structural triply transitive action; no permutation group is enumerated.
-/

open PermGroupBoolean
namespace BooleanFixedPointSymmetry.DanusTransitive
noncomputable section
open BoolSeq

local instance lowHighDecidableEqFin9 : DecidableEq (Fin 9) := Classical.decEq _
local instance lowHighFintypeF8 : Fintype F8 := Fintype.ofFinite _
local instance lowHighDecidableEqF8 : DecidableEq F8 := Classical.decEq _

/-- `F₈` contains no primitive cube root of unity: such a root would give a
unit whose order divides both `3` and `|F₈ˣ| = 7`. -/
private theorem F8_no_quadratic_unity_root (a : F8)
    (h : a ^ 2 + a + 1 = 0) : False := by
  have hchar : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hneg : (-1 : F8) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    simpa only [one_add_one_eq_two] using hchar
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at h
  have ha1 : a ≠ 1 := by
    intro ha
    subst a
    norm_num at h
    rw [show (3 : F8) = 1 by linear_combination hchar] at h
    exact one_ne_zero h
  let u : F8ˣ := Units.mk0 a ha0
  have hnegall (x : F8) : -x = x := by
    calc
      -x = (-1) * x := by simp
      _ = 1 * x := by rw [hneg]
      _ = x := one_mul x
  have h2 : a ^ 2 = a + 1 := by
    have hh : a ^ 2 + a = 1 := by
      have ht := eq_neg_of_add_eq_zero_left h
      simpa only [hnegall] using ht
    calc
      a ^ 2 = (a ^ 2 + a) + a := by
        have haa : a + a = 0 := by
          calc
            a + a = (2 : F8) * a := by ring
            _ = 0 := by rw [hchar]; simp
        rw [add_assoc, haa, add_zero]
      _ = a + 1 := by rw [hh]; exact add_comm 1 a
  have hu3 : u ^ 3 = 1 := by
    apply Units.ext
    change a ^ 3 = 1
    calc
      a ^ 3 = a * a ^ 2 := by ring
      _ = a * (a + 1) := by rw [h2]
      _ = a ^ 2 + a := by ring
      _ = 1 := by
        rw [h2]
        have haa : a + a = 0 := by
          calc
            a + a = (2 : F8) * a := by ring
            _ = 0 := by rw [hchar]; simp
        calc
          (a + 1) + a = (a + a) + 1 := by ac_rfl
          _ = 1 := by rw [haa, zero_add]
  have hd3 : orderOf u ∣ 3 := (orderOf_dvd_iff_pow_eq_one).mpr hu3
  have hc : Fintype.card F8ˣ = 7 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 3 (by decide)]
    norm_num
  have hd7 : orderOf u ∣ 7 := by rw [← hc]; exact orderOf_dvd_card
  have huord : orderOf u = 1 := by
    have hp3 := (Nat.dvd_prime (by decide)).mp hd3
    have hp7 := (Nat.dvd_prime (by decide)).mp hd7
    omega
  have hu : u = 1 := (orderOf_eq_one_iff).mp huord
  exact ha1 (congrArg Units.val hu)

/-- The ordered-triple action, in a convenient pointwise form. -/
theorem PSL28Natural_three_transitive
    (a b c A B C : Fin 9)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      g a = A ∧ g b = B ∧ g c = C := by
  let s : PSL28OrderedTriple := ⟨(a,b,c), hab, hac, hbc⟩
  let t : PSL28OrderedTriple := ⟨(A,B,C), hAB, hAC, hBC⟩
  obtain ⟨g, hg⟩ :=
    (inferInstance : MulAction.IsPretransitive PSL28Natural PSL28OrderedTriple).exists_smul_eq s t
  refine ⟨g.1, g.2, ?_⟩
  have hv := congrArg Subtype.val hg
  exact ⟨congrArg Prod.fst hv,
    congrArg (fun q => q.2.1) hv, congrArg (fun q => q.2.2) hv⟩

/-- A `PSL(2,8)` element can be made to agree with an arbitrary permutation on
any set of at most three points.  This is the subset-transport form of triple
transitivity used below. -/
theorem PSL28Natural_agrees_on_small_subset
    (u : Finset (Fin 9)) (hu : u.card ≤ 3) (π : Equiv.Perm (Fin 9)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧ ∀ i ∈ u, g i = π i := by
  classical
  obtain ⟨t, hut, ht⟩ := Finset.exists_superset_card_eq hu (by norm_num : 3 ≤ Fintype.card (Fin 9))
  let e : Fin 3 ≃ ↥t := Fintype.equivOfCardEq (by simpa using ht.symm)
  let a : Fin 9 := (e 0).1
  let b : Fin 9 := (e 1).1
  let c : Fin 9 := (e 2).1
  have hab : a ≠ b := by
    intro h
    have : (0 : Fin 3) = 1 := e.injective (Subtype.ext h)
    omega
  have hac : a ≠ c := by
    intro h
    have : (0 : Fin 3) = 2 := e.injective (Subtype.ext h)
    omega
  have hbc : b ≠ c := by
    intro h
    have : (1 : Fin 3) = 2 := e.injective (Subtype.ext h)
    omega
  obtain ⟨g, hg, hga, hgb, hgc⟩ := PSL28Natural_three_transitive
    a b c (π a) (π b) (π c) hab hac hbc
    (π.injective.ne hab) (π.injective.ne hac) (π.injective.ne hbc)
  refine ⟨g, hg, ?_⟩
  intro i hi
  have hit : i ∈ t := hut hi
  let q : Fin 3 := e.symm ⟨i, hit⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
    have : q.val < 3 := q.isLt
    omega
  rcases hq with hq | hq | hq
  · have hi' : i = a := by
      have := congrArg (fun z : Fin 3 => (e z).1) hq
      simpa [q, a] using this
    simpa [hi'] using hga
  · have hi' : i = b := by
      have := congrArg (fun z : Fin 3 => (e z).1) hq
      simpa [q, b] using this
    simpa [hi'] using hgb
  · have hi' : i = c := by
      have := congrArg (fun z : Fin 3 => (e z).1) hq
      simpa [q, c] using this
    simpa [hi'] using hgc

/-- Except for the still-special case of two points outside a three-set, triple
transitivity already gives transitivity of the setwise stabilizer on each
membership block. -/
theorem PSL28Natural_small_stabilizer_moves
    (s : Finset (Fin 9)) (i j : Fin 9)
    (hsame : (i ∈ s ↔ j ∈ s))
    (hsize : s.card ≤ 2 ∨ (s.card ≤ 3 ∧ i ∈ s)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  classical
  let π : Equiv.Perm (Fin 9) := Equiv.swap i j
  let u := insert i s
  have hu : u.card ≤ 3 := by
    rcases hsize with hs | ⟨hs, hi⟩
    · exact (Finset.card_insert_le i s).trans (by omega)
    · simpa [u, Finset.insert_eq_of_mem hi] using hs
  obtain ⟨g, hg, hagree⟩ := PSL28Natural_agrees_on_small_subset u hu π
  have hgi : g i = j := by
    rw [hagree i (by simp [u])]
    simp [π]
  have hmaps : ∀ z ∈ s, g z ∈ s := by
    intro z hz
    rw [hagree z (by simp [u, hz])]
    by_cases hzi : z = i
    · subst z
      simpa [π] using hsame.mp hz
    · by_cases hzj : z = j
      · subst z
        simpa [π] using hsame.mpr hz
      · simpa [π, Equiv.swap_apply_def, hzi, hzj] using hz
  refine ⟨g, hg, ?_, hgi⟩
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rw [Finset.mem_map_equiv] at hz
    have := hmaps (g.symm z) hz
    simpa using this
  · simp

/-! ### The six-point block complementary to the standard triple

The following is the free-action argument for the only block which does not
follow immediately from three-transitivity.  It uses the five fixed-point
conditions for the nonidentity elements of the projective `S₃`; no list of
fifteen pairwise inequalities is formed. -/

private noncomputable def stdR : Equiv.Perm (Fin 9) :=
  psl28Relabel (psl28Translation 1)
private noncomputable def stdS : Equiv.Perm (Fin 9) :=
  psl28Relabel psl28Inversion

private theorem stdR_mem : stdR ∈ PSL28Natural := PSL28Natural_translation_mem 1
private theorem stdS_mem : stdS ∈ PSL28Natural := PSL28Natural_inversion_mem

private theorem std_six_mem (q : Equiv.Perm (Fin 9))
    (hq : q = 1 ∨ q = stdR ∨ q = stdS ∨ q = stdR * stdS ∨
      q = stdS * stdR ∨ q = stdR * stdS * stdR) : q ∈ PSL28Natural := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact PSL28Natural.one_mem
  · exact stdR_mem
  · exact stdS_mem
  · exact PSL28Natural.mul_mem stdR_mem stdS_mem
  · exact PSL28Natural.mul_mem stdS_mem stdR_mem
  · exact PSL28Natural.mul_mem (PSL28Natural.mul_mem stdR_mem stdS_mem) stdR_mem

theorem PSL28StandardS3_nonidentity_fixedPointFree_on_complement (x : F8) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (q : Equiv.Perm (Fin 9))
    (hq : q = stdR ∨ q = stdS ∨ q = stdR * stdS ∨
      q = stdS * stdR ∨ q = stdR * stdS * stdR) :
    q (psl28LineEquivFin9 (some x)) ≠ psl28LineEquivFin9 (some x) := by
  have hchar : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hneg (z : F8) : -z = z := by
    have hm : (-1 : F8) = 1 := by
      apply neg_eq_iff_add_eq_zero.mpr
      simpa only [one_add_one_eq_two] using hchar
    calc -z = (-1) * z := by ring
         _ = z := by rw [hm, one_mul]
  have hadd (z : F8) : z + z = 0 := by
    calc z + z = (2 : F8) * z := by ring
         _ = 0 := by rw [hchar, zero_mul]
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · intro h
    have he : x + 1 = x := by
      simpa [stdR, psl28Relabel, psl28Translation] using
        congrArg psl28LineEquivFin9.symm h
    have : (1 : F8) = 0 := by linear_combination he
    exact one_ne_zero this
  · intro h
    have he : x⁻¹ = x := by
      simpa [stdS, psl28Relabel, psl28Inversion_some_of_ne_zero x hx0] using
        congrArg psl28LineEquivFin9.symm h
    apply hx1
    have hs : x * x = 1 := by
      calc x * x = x * x⁻¹ := by rw [he]
           _ = 1 := mul_inv_cancel₀ hx0
    have : (x + 1) ^ 2 = 0 := by
      rw [pow_two]
      calc
        (x + 1) * (x + 1) = x*x + (x+x) + 1 := by ring
        _ = 0 := by rw [hs, hadd]; norm_num; exact hchar
    have hz := sq_eq_zero_iff.mp this
    have heq : x = -1 := eq_neg_of_add_eq_zero_left hz
    simpa [hneg] using heq
  · intro h
    have he : x⁻¹ + 1 = x := by
      simpa [stdR, stdS, psl28Relabel, psl28Translation,
        psl28Inversion_some_of_ne_zero x hx0] using
          congrArg psl28LineEquivFin9.symm h
    apply F8_no_quadratic_unity_root x
    field_simp [hx0] at he
    calc
      x ^ 2 + x + 1 = (1 + x) + x + 1 := by rw [← he]
      _ = 0 := by linear_combination hadd x + hchar
  · intro h
    have hxadd : x + 1 ≠ 0 := by
      intro hz
      apply hx1
      have he : x = -1 := eq_neg_of_add_eq_zero_left hz
      simpa [hneg] using he
    have he : (x + 1)⁻¹ = x := by
      simpa [stdR, stdS, psl28Relabel, psl28Translation,
        psl28Inversion_some_of_ne_zero (x + 1) hxadd] using
          congrArg psl28LineEquivFin9.symm h
    apply F8_no_quadratic_unity_root x
    field_simp [hxadd] at he
    calc
      x ^ 2 + x + 1 = x * (x + 1) + 1 := by ring
      _ = 1 + 1 := by rw [← he]
      _ = 0 := by norm_num; exact hchar
  · intro h
    have hxadd : x + 1 ≠ 0 := by
      intro hz
      apply hx1
      have he : x = -1 := eq_neg_of_add_eq_zero_left hz
      simpa [hneg] using he
    have he : (x + 1)⁻¹ + 1 = x := by
      simpa [stdR, stdS, psl28Relabel, psl28Translation,
        psl28Inversion_some_of_ne_zero (x + 1) hxadd] using
          congrArg psl28LineEquivFin9.symm h
    apply hx0
    field_simp [hxadd] at he
    apply sq_eq_zero_iff.mp
    calc
      x ^ 2 = x * (x + 1) + x := by
        calc x ^ 2 = x ^ 2 + 0 := by rw [add_zero]
             _ = x * (x + 1) + x := by rw [← hadd x]; ring
      _ = (1 + (x + 1)) + x := by rw [← he]
      _ = 0 := by linear_combination hadd x + hchar

private noncomputable def stdSix : Finset (Equiv.Perm (Fin 9)) :=
  {1, stdR, stdS, stdR * stdS, stdS * stdR, stdR * stdS * stdR}

private noncomputable def stdTriple : Finset (Fin 9) :=
  {psl28LineEquivFin9 none, psl28LineEquivFin9 (some 0),
    psl28LineEquivFin9 (some 1)}

private inductive StdS3
  | one | r | s | rs | sr | rsr
  deriving DecidableEq

private instance : Fintype StdS3 where
  elems := {.one, .r, .s, .rs, .sr, .rsr}
  complete := by intro u; cases u <;> simp

private noncomputable def StdS3.toPerm : StdS3 → Equiv.Perm (Fin 9)
  | .one => 1
  | .r => stdR
  | .s => stdS
  | .rs => stdR * stdS
  | .sr => stdS * stdR
  | .rsr => stdR * stdS * stdR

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

private theorem stdR_sq : stdR * stdR = 1 := by
  apply Equiv.ext
  intro i
  apply psl28LineEquivFin9.symm.injective
  simp [stdR, psl28Relabel, psl28Translation]
  generalize psl28LineEquivFin9.symm i = z
  rcases z with _ | z
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    linear_combination CharP.cast_eq_zero F8 2

private theorem stdS_sq : stdS * stdS = 1 := by
  apply Equiv.ext
  intro i
  apply psl28LineEquivFin9.symm.injective
  simp [stdS, psl28Relabel]
  exact psl28Inversion.left_inv (psl28LineEquivFin9.symm i)

private theorem std_braid : stdR * stdS * stdR = stdS * stdR * stdS := by
  apply Equiv.ext
  intro i
  apply psl28LineEquivFin9.symm.injective
  simp [stdR, stdS, psl28Relabel, psl28Translation]
  generalize psl28LineEquivFin9.symm i = z
  rcases z with _ | z
  · simp only [Option.map_none, psl28Inversion_none, Option.map_some, zero_add]
    simpa using (psl28Inversion_some_of_ne_zero 1 one_ne_zero).symm
  · by_cases hz : z = 0
    · subst z
      simp only [Option.map_some, zero_add, psl28Inversion_zero,
        Option.map_none, psl28Inversion_none]
      rw [psl28Inversion_some_of_ne_zero 1 one_ne_zero]
      simp only [inv_one, Option.map_some, Option.some.injEq]
      simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
    · by_cases hz1 : z = 1
      · subst z
        simp only [Option.map_some]
        have hc : (1 : F8) + 1 = 0 := by
          simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
        rw [hc, psl28Inversion_zero, Option.map_none]
        rw [psl28Inversion_some_of_ne_zero 1 one_ne_zero]
        simp only [inv_one, Option.map_some]
        rw [hc]
        exact psl28Inversion_zero.symm
      · have hza : z + 1 ≠ 0 := by
          intro h
          apply hz1
          have hm : (-1 : F8) = 1 := by
            apply neg_eq_iff_add_eq_zero.mpr
            simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
          simpa [hm] using eq_neg_of_add_eq_zero_left h
        simp only [Option.map_some]
        rw [psl28Inversion_some_of_ne_zero _ hza,
          psl28Inversion_some_of_ne_zero _ hz]
        have hfrac : z⁻¹ + 1 ≠ 0 := by
          intro h
          have hi : z⁻¹ = 1 := by
            have hm : (-1 : F8) = 1 := by
              apply neg_eq_iff_add_eq_zero.mpr
              simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
            simpa [hm] using eq_neg_of_add_eq_zero_left h
          apply hz1
          calc z = (z⁻¹)⁻¹ := by simp
               _ = 1 := by rw [hi, inv_one]
        simp only [Option.map_some]
        rw [psl28Inversion_some_of_ne_zero _ hfrac]
        simp
        field_simp [hz, hza]
        rw [show (1 : F8) + z = z + 1 by ac_rfl]
        field_simp [hza]
        linear_combination CharP.cast_eq_zero F8 2

private theorem StdS3.rel_toPerm (v u : StdS3) :
    (StdS3.toPerm v)⁻¹ * StdS3.toPerm u = StdS3.toPerm (StdS3.rel v u) := by
  have hrinv : stdR⁻¹ = stdR := inv_eq_of_mul_eq_one_left stdR_sq
  have hsinv : stdS⁻¹ = stdS := inv_eq_of_mul_eq_one_left stdS_sq
  have hrr (a : Equiv.Perm (Fin 9)) : a * stdR * stdR = a := by
    rw [mul_assoc, stdR_sq, mul_one]
  have hss (a : Equiv.Perm (Fin 9)) : a * stdS * stdS = a := by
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

private theorem StdS3.nontrivial_toPerm (u : StdS3) (hu : u ≠ .one) :
    StdS3.toPerm u = stdR ∨ StdS3.toPerm u = stdS ∨
      StdS3.toPerm u = stdR * stdS ∨ StdS3.toPerm u = stdS * stdR ∨
      StdS3.toPerm u = stdR * stdS * stdR := by
  cases u <;> simp_all [StdS3.toPerm]

private noncomputable def stdOrbit (a : Fin 9) : Finset (Fin 9) :=
  Finset.univ.image (fun u : StdS3 => StdS3.toPerm u a)

private theorem stdOrbit_card_on_complement (x : F8) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (stdOrbit (psl28LineEquivFin9 (some x))).card = 6 := by
  rw [stdOrbit, Finset.card_image_iff.mpr]
  · rfl
  · intro u _ v _ h
    have hfix : (StdS3.toPerm (StdS3.rel v u))
        (psl28LineEquivFin9 (some x)) = psl28LineEquivFin9 (some x) := by
      rw [← StdS3.rel_toPerm]
      simp [h]
    by_contra huv
    have hn : StdS3.rel v u ≠ .one := by
      simpa [StdS3.rel_eq_one_iff] using huv
    exact PSL28StandardS3_nonidentity_fixedPointFree_on_complement x hx0 hx1 _
      (StdS3.nontrivial_toPerm _ hn) hfix

private theorem StdS3.preserves_stdTriple (u : StdS3) :
    Finset.map (StdS3.toPerm u).toEmbedding stdTriple = stdTriple := by
  have hchar : (1 : F8) + 1 = 0 := by
    simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
  have hr : Finset.map stdR.toEmbedding stdTriple = stdTriple := by
    ext z
    simp [stdTriple, stdR, psl28Relabel, psl28Translation, hchar,
      or_comm, or_left_comm]
  have hs : Finset.map stdS.toEmbedding stdTriple = stdTriple := by
    ext z
    simp [stdTriple, stdS, psl28Relabel,
      psl28Inversion_some_of_ne_zero 1 one_ne_zero, or_comm, or_left_comm]
  have hcomp (a b : Equiv.Perm (Fin 9))
      (ha : Finset.map a.toEmbedding stdTriple = stdTriple)
      (hb : Finset.map b.toEmbedding stdTriple = stdTriple) :
      Finset.map (a * b).toEmbedding stdTriple = stdTriple := by
    calc
      Finset.map (a * b).toEmbedding stdTriple =
          Finset.map a.toEmbedding (Finset.map b.toEmbedding stdTriple) := by
            rw [Finset.map_map]
            rfl
      _ = stdTriple := by rw [hb, ha]
  cases u with
  | one =>
      change Finset.map (Equiv.refl _).toEmbedding stdTriple = stdTriple
      exact Finset.map_refl
  | r => exact hr
  | s => exact hs
  | rs => exact hcomp stdR stdS hr hs
  | sr => exact hcomp stdS stdR hs hr
  | rsr => exact hcomp (stdR * stdS) stdR (hcomp stdR stdS hr hs) hr

private theorem StdS3.toPerm_mem (u : StdS3) : StdS3.toPerm u ∈ PSL28Natural := by
  apply std_six_mem
  cases u <;> simp [StdS3.toPerm]

/-- The setwise stabilizer of the standard projective triple is transitive on
its six-point complement.  The proof counts a free orbit of the six abstract
`S₃` constructors; it does not compare the six field expressions pairwise. -/
theorem PSL28Natural_standardTriple_stabilizer_transitive_on_complement
    (i j : Fin 9) (hi : i ∉ stdTriple) (hj : j ∉ stdTriple) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding stdTriple = stdTriple ∧ g i = j := by
  let oi := psl28LineEquivFin9.symm i
  have hoi : oi ≠ none ∧ oi ≠ some 0 ∧ oi ≠ some 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hi
      have he : i = psl28LineEquivFin9 none := by
        calc
          i = psl28LineEquivFin9 (psl28LineEquivFin9.symm i) := by simp
          _ = psl28LineEquivFin9 none := by simpa [oi] using congrArg psl28LineEquivFin9 h
      simp [stdTriple, he]
    · intro h
      apply hi
      have he : i = psl28LineEquivFin9 (some 0) := by
        calc
          i = psl28LineEquivFin9 (psl28LineEquivFin9.symm i) := by simp
          _ = psl28LineEquivFin9 (some 0) := by
            simpa [oi] using congrArg psl28LineEquivFin9 h
      simp [stdTriple, he]
    · intro h
      apply hi
      have he : i = psl28LineEquivFin9 (some 1) := by
        calc
          i = psl28LineEquivFin9 (psl28LineEquivFin9.symm i) := by simp
          _ = psl28LineEquivFin9 (some 1) := by
            simpa [oi] using congrArg psl28LineEquivFin9 h
      simp [stdTriple, he]
  obtain ⟨x, hx⟩ : ∃ x : F8, oi = some x := by
    cases h : oi with
    | none => exact False.elim (hoi.1 h)
    | some x => exact ⟨x, rfl⟩
  have hi_eq : i = psl28LineEquivFin9 (some x) := by
    rw [← hx]
    simp [oi]
  have hx0 : x ≠ 0 := by
    intro h
    apply hoi.2.1
    simpa [h] using hx
  have hx1 : x ≠ 1 := by
    intro h
    apply hoi.2.2
    simpa [h] using hx
  have horbit : (stdOrbit i).card = 6 := by
    rw [hi_eq]
    exact stdOrbit_card_on_complement x hx0 hx1
  have hsub : stdOrbit i ⊆ Finset.univ \ stdTriple := by
    intro y hy
    simp only [stdOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨u, rfl⟩ := hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hmem
    have hback :
        Finset.map (StdS3.toPerm u).symm.toEmbedding stdTriple = stdTriple := by
      calc
        Finset.map (StdS3.toPerm u).symm.toEmbedding stdTriple =
            Finset.map (StdS3.toPerm u).symm.toEmbedding
              (Finset.map (StdS3.toPerm u).toEmbedding stdTriple) := by
                rw [StdS3.preserves_stdTriple]
        _ = stdTriple := by simp [Finset.map_map]
    have hi' := Finset.mem_map_of_mem (StdS3.toPerm u).symm.toEmbedding hmem
    rw [hback] at hi'
    apply hi
    simpa using hi'
  have hcompcard : (Finset.univ \ stdTriple).card = 6 := by
    rw [Finset.card_sdiff]
    simp [stdTriple]
  have heq : stdOrbit i = Finset.univ \ stdTriple :=
    Finset.Subset.antisymm hsub (Finset.eq_of_subset_of_card_le hsub (by
      rw [horbit, hcompcard])).symm.subset
  have hjorbit : j ∈ stdOrbit i := by
    rw [heq]
    simp [hj]
  simp only [stdOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hjorbit
  obtain ⟨u, hu⟩ := hjorbit
  exact ⟨StdS3.toPerm u, StdS3.toPerm_mem u, StdS3.preserves_stdTriple u, hu⟩

/-! ### Arbitrary small and cosmall sources -/

/-- Two equicardinal finsets can be carried to one another by an ambient
permutation. -/
private theorem exists_perm_map_finset_of_card_eq
    (s t : Finset (Fin 9)) (hcard : s.card = t.card) :
    ∃ p : Equiv.Perm (Fin 9), Finset.map p.toEmbedding s = t := by
  classical
  let es : ↥s ≃ ↥t := Finset.equivOfCardEq hcard
  have hc : Fintype.card {z : Fin 9 // z ∉ s} =
      Fintype.card {z : Fin 9 // z ∉ t} := by
    simp only [Fintype.card_subtype_compl]
    simpa using congrArg (fun k => 9 - k) hcard
  let ec : {z : Fin 9 // z ∉ s} ≃ {z : Fin 9 // z ∉ t} := Fintype.equivOfCardEq hc
  let p : Equiv.Perm (Fin 9) :=
    (Equiv.sumCompl (fun z : Fin 9 => z ∈ s)).symm.trans
      ((Equiv.sumCongr es ec).trans (Equiv.sumCompl (fun z : Fin 9 => z ∈ t)))
  refine ⟨p, ?_⟩
  ext z
  simp only [Finset.mem_map_equiv]
  change (p.symm z ∈ s ↔ z ∈ t)
  by_cases hz : z ∈ t
  · have : p.symm z ∈ s := by
      change (((Equiv.sumCompl (fun z : Fin 9 => z ∈ s)).symm.trans
        ((Equiv.sumCongr es ec).trans
          (Equiv.sumCompl (fun z : Fin 9 => z ∈ t)))).symm z) ∈ s
      simp [hz]
    simp [hz, this]
  · have : p.symm z ∉ s := by
      change (((Equiv.sumCompl (fun z : Fin 9 => z ∈ s)).symm.trans
        ((Equiv.sumCongr es ec).trans
          (Equiv.sumCompl (fun z : Fin 9 => z ∈ t)))).symm z) ∉ s
      simpa [hz] using (ec.symm ⟨z, hz⟩).property
    simp [hz, this]

/-- Every three-set stabilizer is transitive on its six-point complement,
obtained by conjugating the standard-triple result. -/
theorem PSL28Natural_card_three_stabilizer_transitive_on_complement
    (s : Finset (Fin 9)) (hs : s.card = 3)
    (i j : Fin 9) (hi : i ∉ s) (hj : j ∉ s) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  classical
  have hstd : stdTriple.card = 3 := by simp [stdTriple]
  obtain ⟨π, hπ⟩ := exists_perm_map_finset_of_card_eq s stdTriple (hs.trans hstd.symm)
  obtain ⟨p, hp, hagree⟩ := PSL28Natural_agrees_on_small_subset s (by omega) π
  have hpmap : Finset.map p.toEmbedding s = stdTriple := by
    calc
      Finset.map p.toEmbedding s = Finset.map π.toEmbedding s := by
        ext z
        simp only [Finset.mem_map_equiv]
        constructor
        · intro hz
          have he := hagree (p.symm z) hz
          have he' : π (p.symm z) = z := by simpa using he.symm
          have := hz
          rw [← he', π.symm_apply_apply]
          exact this
        · intro hz
          have he := hagree (π.symm z) hz
          have he' : p (π.symm z) = z := by simpa using he
          have := hz
          rw [← he', p.symm_apply_apply]
          exact this
      _ = stdTriple := hπ
  have hpi : p i ∉ stdTriple := by
    rw [← hpmap, Finset.mem_map_equiv]
    simpa using hi
  have hpj : p j ∉ stdTriple := by
    rw [← hpmap, Finset.mem_map_equiv]
    simpa using hj
  obtain ⟨h, hh, hhmap, hhij⟩ :=
    PSL28Natural_standardTriple_stabilizer_transitive_on_complement (p i) (p j) hpi hpj
  let g := p.symm * h * p
  refine ⟨g, PSL28Natural.mul_mem (PSL28Natural.mul_mem (PSL28Natural.inv_mem hp) hh) hp,
    ?_, ?_⟩
  · calc
      Finset.map g.toEmbedding s = Finset.map p.symm.toEmbedding
          (Finset.map h.toEmbedding (Finset.map p.toEmbedding s)) := by
            rw [Finset.map_map, Finset.map_map]
            rfl
      _ = s := by
        rw [hpmap, hhmap]
        have hb := congrArg (Finset.map p.symm.toEmbedding) hpmap
        simpa [Finset.map_map] using hb.symm
  · simp [g, hhij]

/-- For every source of size at most three the setwise stabilizer is transitive
on each of its two membership blocks. -/
theorem PSL28Natural_small_finset_stabilizer_moves
    (s : Finset (Fin 9)) (hs : s.card ≤ 3) (i j : Fin 9)
    (hsame : (i ∈ s ↔ j ∈ s)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  by_cases hle : s.card ≤ 2
  · exact PSL28Natural_small_stabilizer_moves s i j hsame (Or.inl hle)
  have hc : s.card = 3 := by omega
  by_cases hi : i ∈ s
  · exact PSL28Natural_small_stabilizer_moves s i j hsame
      (Or.inr ⟨hs, hi⟩)
  · exact PSL28Natural_card_three_stabilizer_transitive_on_complement s hc i j hi
      (by simpa [hsame] using hi)

/-- The same two-block transitivity holds for small or cosmall sources. -/
theorem PSL28Natural_low_high_finset_stabilizer_moves
    (s : Finset (Fin 9)) (hsize : s.card ≤ 3 ∨ sᶜ.card ≤ 3)
    (i j : Fin 9) (hsame : (i ∈ s ↔ j ∈ s)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  classical
  rcases hsize with hs | hs
  · exact PSL28Natural_small_finset_stabilizer_moves s hs i j hsame
  · obtain ⟨g, hg, hgc, hij⟩ := PSL28Natural_small_finset_stabilizer_moves sᶜ hs i j (by
      simpa only [Finset.mem_compl, not_congr] using not_congr hsame)
    refine ⟨g, hg, ?_, hij⟩
    ext z
    have hc : (g.symm z ∈ sᶜ ↔ z ∈ sᶜ) := by
      have he := congrArg (fun u => z ∈ u) hgc
      simp only [Finset.mem_map_equiv] at he
      exact iff_of_eq he
    simp only [Finset.mem_map_equiv, Finset.mem_compl] at hc ⊢
    tauto

/-- A small or cosmall Boolean source has a PSL element with the same action as
any ambient permutation.  The agreement set is the inverse image of the small
membership block, so bijectivity forces agreement of block membership
coordinatewise. -/
theorem PSL28Natural_low_high_source_transport
    (x : BoolSeq 9) (σ : Equiv.Perm (Fin 9))
    (hsize : x.lambda.card ≤ 3 ∨ x.lambdaᶜ.card ≤ 3) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧ x.rightAct σ = x.rightAct g := by
  classical
  let b : Finset (Fin 9) := if x.lambda.card ≤ 3 then x.lambda else x.lambdaᶜ
  have hb : b.card ≤ 3 := by
    dsimp [b]
    split
    · assumption
    · exact hsize.resolve_left (by assumption)
  let u := Finset.map σ.symm.toEmbedding b
  have hu : u.card ≤ 3 := by simpa [u] using hb
  obtain ⟨g, hg, hagree⟩ := PSL28Natural_agrees_on_small_subset u hu σ
  refine ⟨g, hg, ?_⟩
  funext i
  have hblock : (σ i ∈ b ↔ g i ∈ b) := by
    have hmap : Finset.map g.toEmbedding u = b := by
      calc
        Finset.map g.toEmbedding u = Finset.map σ.toEmbedding u := by
          ext z
          simp only [Finset.mem_map_equiv]
          constructor
          · intro hz
            have he := hagree (g.symm z) hz
            have he' : σ (g.symm z) = z := by simpa using he.symm
            have := hz
            rw [← he', σ.symm_apply_apply]
            exact this
          · intro hz
            have he := hagree (σ.symm z) hz
            have he' : g (σ.symm z) = z := by simpa using he
            have := hz
            rw [← he', g.symm_apply_apply]
            exact this
        _ = b := by simp [u, Finset.map_map]
    have he := congrArg (fun v => g i ∈ v) hmap
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at he
    have hiu : (i ∈ u ↔ σ i ∈ b) := by
      simp [u, Finset.mem_map_equiv]
    exact hiu.symm.trans (iff_of_eq he)
  apply Bool.eq_iff_iff.mpr
  simp only [BoolSeq.rightAct_apply, ← BoolSeq.mem_lambda]
  dsimp [b] at hblock
  split at hblock
  · exact hblock
  · simpa only [Finset.mem_compl, not_iff_not] using hblock

/-- Boolean rows are determined by their true-coordinate finsets. -/
private theorem boolSeq_eq_of_lambda_eq {n : Nat} {x z : BoolSeq n}
    (h : x.lambda = z.lambda) : x = z := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa only [← BoolSeq.mem_lambda, h]

/-- Setwise transport of the true-coordinate finset is exactly right-action
stability of the corresponding Boolean row. -/
private theorem rightAct_eq_of_map_lambda_eq
    (x : BoolSeq 9) (g : Equiv.Perm (Fin 9))
    (h : Finset.map g.toEmbedding x.lambda = x.lambda) :
    x.rightAct g = x := by
  apply boolSeq_eq_of_lambda_eq
  rw [BoolSeq.lambda_rightAct]
  have h' := congrArg (Finset.map g.symm.toEmbedding) h
  simpa [Finset.map_map] using h'.symm

/-- Genuine same-`g` incidence on all small and cosmall source layers: the
single subgroup element chosen to reproduce the source transport also reproduces
the transport of every stabilizer-fixed target. -/
theorem PSL28Natural_low_high_same_g_incidence
    (x : BoolSeq 9) (σ : Equiv.Perm (Fin 9))
    (hsize : x.lambda.card ≤ 3 ∨ x.lambdaᶜ.card ≤ 3) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct σ = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct σ = y.rightAct g := by
  obtain ⟨g, hg, hxg⟩ := PSL28Natural_low_high_source_transport x σ hsize
  refine ⟨g, hg, hxg, ?_⟩
  intro y hy
  funext i
  have hsame : (x (σ i) = true ↔ x (g i) = true) := by
    have he := congrFun hxg i
    simpa only [BoolSeq.rightAct_apply] using Bool.eq_iff_iff.mp he
  obtain ⟨τ, hτ, hτx, hmove⟩ :=
    PSL28Natural_low_high_finset_stabilizer_moves x.lambda hsize (σ i) (g i) (by
      simpa only [BoolSeq.mem_lambda] using hsame)
  have hxτ : x.rightAct τ = x := rightAct_eq_of_map_lambda_eq x τ hτx
  have hyτ := congrFun (hy τ hτ hxτ) (σ i)
  simpa only [BoolSeq.rightAct_apply, hmove] using hyτ.symm

/-- Frobenius same-`g` incidence for precisely weights `0,1,2,3,6,7,8,9`
(written as the equivalent low/high cardinal inequalities). -/
theorem PSL28Natural_low_high_frobenius_same_g_incidence
    (x : BoolSeq 9) (hweight : x.lambda.card ≤ 3 ∨ 6 ≤ x.lambda.card) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  apply PSL28Natural_low_high_same_g_incidence x pgammaL28Frobenius
  rcases hweight with h | h
  · exact Or.inl h
  · right
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega

/-- Stabilizer transitivity on both Boolean blocks for sources of size at most
two, and on the true block also for sources of size three. -/
theorem PSL28Natural_small_source_stabilizer_moves
    (x : BoolSeq 9) (i j : Fin 9)
    (hsame : (x i = true ↔ x j = true))
    (hsize : x.lambda.card ≤ 2 ∨ (x.lambda.card ≤ 3 ∧ x i = true)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct g = x ∧ g i = j := by
  have hsame' : (i ∈ x.lambda ↔ j ∈ x.lambda) := by
    simpa only [BoolSeq.mem_lambda] using hsame
  have hsize' : x.lambda.card ≤ 2 ∨ (x.lambda.card ≤ 3 ∧ i ∈ x.lambda) := by
    simpa only [BoolSeq.mem_lambda] using hsize
  obtain ⟨g, hg, hmap, hij⟩ :=
    PSL28Natural_small_stabilizer_moves x.lambda i j hsame' hsize'
  exact ⟨g, hg, rightAct_eq_of_map_lambda_eq x g hmap, hij⟩

end
end BooleanFixedPointSymmetry.DanusTransitive

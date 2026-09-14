import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PSL28WeightFourNormalForm

/-!
# Frobenius transport of fixed targets in weights four and five

The field Frobenius normalizes the literal natural `PSL(2,8)` action.  Hence
conjugation carries the setwise stabilizer of a Boolean source to the setwise
stabilizer of its Frobenius translate.  The two public specializations below
record this without any caller-supplied orbit or incidence hypothesis.
-/

open PermGroupBoolean
namespace BooleanFixedPointSymmetry.DanusTransitive
noncomputable section

local instance weightFourFintypeF8 : Fintype F8 := Fintype.ofFinite _
local instance weightFourDecidableEqF8 : DecidableEq F8 := Classical.decEq _

private theorem card_F8_weight_four : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

private theorem char2_weight_four : (2 : F8) = 0 := CharP.cast_eq_zero F8 2

/-- The absolute trace, retained as an `F8` value. -/
def psl28AbsoluteTrace (a : F8) : F8 := a + a ^ 2 + a ^ 4

theorem psl28AbsoluteTrace_eq_zero_or_one (a : F8) :
    psl28AbsoluteTrace a = 0 ∨ psl28AbsoluteTrace a = 1 := by
  have ha8 : a ^ 8 = a := by
    rw [← card_F8_weight_four, FiniteField.pow_card]
  have ht : (psl28AbsoluteTrace a) ^ 2 = psl28AbsoluteTrace a := by
    dsimp [psl28AbsoluteTrace]
    have htwo := char2_weight_four
    rw [pow_two]
    linear_combination htwo * (a*a^2 + a*a^4 + a^2*a^4) + ha8
  rw [pow_two] at ht
  have hz : psl28AbsoluteTrace a * (psl28AbsoluteTrace a - 1) = 0 := by
    linear_combination ht
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- Trace-zero transporter, the projective matrix `[[1,1],[1,0]]`. -/
def psl28TraceZeroTransporter : Equiv.Perm (Fin 9) :=
  psl28Relabel (psl28Translation 1) * psl28Relabel psl28Inversion

/-- Trace-one transporter, the projective matrix `[[0,1],[1,1]]`. -/
def psl28TraceOneTransporter : Equiv.Perm (Fin 9) :=
  psl28Relabel psl28Inversion * psl28Relabel (psl28Translation 1)

theorem psl28TraceZeroTransporter_mem :
    psl28TraceZeroTransporter ∈ PSL28Natural :=
  PSL28Natural.mul_mem (PSL28Natural_translation_mem 1)
    PSL28Natural_inversion_mem

theorem psl28TraceOneTransporter_mem :
    psl28TraceOneTransporter ∈ PSL28Natural :=
  PSL28Natural.mul_mem PSL28Natural_inversion_mem
    (PSL28Natural_translation_mem 1)

private theorem trace_zero_transporter_on_infinity :
    psl28TraceZeroTransporter (psl28LineEquivFin9 none) =
      psl28LineEquivFin9 (some 1) := by
  simp [psl28TraceZeroTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_none]

private theorem trace_zero_transporter_on_zero :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some 0)) =
      psl28LineEquivFin9 none := by
  simp [psl28TraceZeroTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_zero]

private theorem trace_zero_transporter_on_one :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some 1)) =
      psl28LineEquivFin9 (some 0) := by
  simp [psl28TraceZeroTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_some_of_ne_zero]
  simpa only [one_add_one_eq_two] using char2_weight_four

private theorem trace_one_transporter_on_infinity :
    psl28TraceOneTransporter (psl28LineEquivFin9 none) =
      psl28LineEquivFin9 (some 0) := by
  simp [psl28TraceOneTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_zero]

private theorem trace_one_transporter_on_zero :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some 0)) =
      psl28LineEquivFin9 (some 1) := by
  simp [psl28TraceOneTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_some_of_ne_zero]

private theorem trace_one_transporter_on_one :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some 1)) =
      psl28LineEquivFin9 none := by
  have htwo : (1 : F8) + 1 = 0 := by
    simpa only [one_add_one_eq_two] using char2_weight_four
  simp [psl28TraceOneTransporter, psl28Relabel, psl28Translation, htwo,
    psl28Inversion_zero]

private theorem trace_zero_formula (z : F8) (hz : z ≠ 0) :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some z)) =
      psl28LineEquivFin9 (some ((z + 1) * z⁻¹)) := by
  simp [psl28TraceZeroTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_some_of_ne_zero, hz]
  field_simp
  exact add_comm 1 z

private theorem trace_one_formula (z : F8) (hz : z + 1 ≠ 0) :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some z)) =
      psl28LineEquivFin9 (some ((z + 1)⁻¹)) := by
  simp [psl28TraceOneTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_some_of_ne_zero, hz]

private theorem neg_one_eq_one_weight_four : (-1 : F8) = 1 := by
  exact neg_eq_of_add_eq_zero_left (by
    simpa only [one_add_one_eq_two] using char2_weight_four)

private theorem pow8_eq_self_weight_four (a : F8) : a ^ 8 = a := by
  rw [← card_F8_weight_four, FiniteField.pow_card]

private theorem neg_self_weight_four (x : F8) : -x = x := by
  apply neg_eq_of_add_eq_zero_left
  calc x + x = (2 : F8) * x := by ring
    _ = 0 := by rw [char2_weight_four]; simp

private theorem trace_zero_parameter_identity (a : F8) (ha0 : a ≠ 0)
    (ht : psl28AbsoluteTrace a = 0) : (a + 1) * a⁻¹ = a ^ 2 := by
  dsimp [psl28AbsoluteTrace] at ht
  have hm : a * (1 + a + a ^ 3) = 0 := by linear_combination ht
  have ht' : 1 + a + a ^ 3 = 0 := (mul_eq_zero.mp hm).resolve_left ha0
  field_simp
  calc
    a + 1 = -(a ^ 3) := by
      apply eq_neg_of_add_eq_zero_left
      linear_combination ht'
    _ = a ^ 3 := neg_self_weight_four _

private theorem trace_zero_transporter_on_parameter (a : F8) (ha0 : a ≠ 0)
    (ht : psl28AbsoluteTrace a = 0) :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some a)) =
      psl28LineEquivFin9 (some (a ^ 2)) := by
  rw [trace_zero_formula a ha0, trace_zero_parameter_identity a ha0 ht]

private theorem trace_zero_transporter_on_nucleus (a : F8) (ha0 : a ≠ 0)
    (ht : psl28AbsoluteTrace a = 0) :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some (a ^ 4))) =
      psl28LineEquivFin9 (some a) := by
  rw [trace_zero_formula (a ^ 4) (pow_ne_zero 4 ha0)]
  congr 2
  dsimp [psl28AbsoluteTrace] at ht
  have hm : a * (1 + a + a ^ 3) = 0 := by linear_combination ht
  have ht' : 1 + a + a ^ 3 = 0 := (mul_eq_zero.mp hm).resolve_left ha0
  field_simp
  have ha4 : a ^ 4 = a + a ^ 2 := by
    have h : a ^ 4 + (a + a ^ 2) = 0 := by linear_combination ht
    calc
      a ^ 4 = -(a + a ^ 2) := eq_neg_of_add_eq_zero_left h
      _ = a + a ^ 2 := neg_self_weight_four _
  have ha3 : a ^ 3 = a + 1 := by
    have h : a ^ 3 + (1 + a) = 0 := by linear_combination ht'
    calc
      a ^ 3 = -(1 + a) := eq_neg_of_add_eq_zero_left h
      _ = 1 + a := neg_self_weight_four _
      _ = a + 1 := add_comm _ _
  have hamul : a ^ 2 + a ^ 3 + a ^ 5 = 0 := by
    linear_combination a * ht
  have ha5 : a ^ 5 = a ^ 2 + a ^ 3 := by
    have h : a ^ 5 + (a ^ 2 + a ^ 3) = 0 := by linear_combination hamul
    calc
      a ^ 5 = -(a ^ 2 + a ^ 3) := eq_neg_of_add_eq_zero_left h
      _ = a ^ 2 + a ^ 3 := neg_self_weight_four _
  calc
    a ^ 4 + 1 = (a + a ^ 2) + 1 := by rw [ha4]
    _ = a ^ 2 + (a + 1) := by ring
    _ = a ^ 2 + a ^ 3 := by rw [ha3]
    _ = a ^ 5 := ha5.symm

private theorem trace_one_parameter_identity (a : F8) (ha1 : a ≠ 1)
    (ht : psl28AbsoluteTrace a = 1) : (a + 1)⁻¹ = a ^ 2 := by
  have haadd : a + 1 ≠ 0 := by
    intro h
    apply ha1
    exact (eq_neg_of_add_eq_zero_left h).trans neg_one_eq_one_weight_four
  dsimp [psl28AbsoluteTrace] at ht
  have htwo := char2_weight_four
  have hfactor : (a + 1) * (a ^ 3 + a ^ 2 + 1) = 0 := by
    linear_combination ht + (a ^ 3 + 1) * htwo
  have hparam : a ^ 3 + a ^ 2 + 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left haadd
  field_simp
  calc
    1 = -(a ^ 3 + a ^ 2) := by
      apply eq_neg_of_add_eq_zero_left
      linear_combination hparam
    _ = a ^ 3 + a ^ 2 := neg_self_weight_four _
    _ = a ^ 2 * (a + 1) := by ring

private theorem trace_one_transporter_on_parameter (a : F8) (ha0 : a ≠ 0)
    (ha1 : a ≠ 1) (ht : psl28AbsoluteTrace a = 1) :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some a)) =
      psl28LineEquivFin9 (some (a ^ 2)) := by
  have haadd : a + 1 ≠ 0 := by
    intro h
    apply ha1
    exact (eq_neg_of_add_eq_zero_left h).trans neg_one_eq_one_weight_four
  rw [trace_one_formula a haadd, trace_one_parameter_identity a ha1 ht]

private theorem trace_one_transporter_on_nucleus (a : F8) (ha0 : a ≠ 0)
    (ha1 : a ≠ 1) (ht : psl28AbsoluteTrace a = 1) :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some (a ^ 4))) =
      psl28LineEquivFin9 (some a) := by
  have ha4add : a ^ 4 + 1 ≠ 0 := by
    intro h
    have ha4 : a ^ 4 = 1 := by
      linear_combination h - char2_weight_four
    have ha8 := pow8_eq_self_weight_four a
    apply ha1
    calc a = a ^ 8 := ha8.symm
      _ = (a ^ 4) ^ 2 := by ring
      _ = 1 := by rw [ha4]; simp
  rw [trace_one_formula (a ^ 4) ha4add]
  congr 2
  dsimp [psl28AbsoluteTrace] at ht
  have htwo := char2_weight_four
  have haadd : a + 1 ≠ 0 := by
    intro h
    apply ha1
    exact (eq_neg_of_add_eq_zero_left h).trans neg_one_eq_one_weight_four
  have hfactor : (a + 1) * (a ^ 3 + a ^ 2 + 1) = 0 := by
    linear_combination ht + (a ^ 3 + 1) * htwo
  have hparam : a ^ 3 + a ^ 2 + 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left haadd
  field_simp
  have ha4add : a ^ 4 + a ^ 2 = a + 1 := by
    have h : a + a ^ 2 + a ^ 4 + 1 = 0 := by
      linear_combination ht + htwo
    calc
      a ^ 4 + a ^ 2 = -(a + 1) := by
        apply eq_neg_of_add_eq_zero_left
        linear_combination h
      _ = a + 1 := neg_self_weight_four _
  have hmul : a ^ 5 + a ^ 4 + a ^ 2 = 0 := by
    linear_combination a ^ 2 * hparam
  have ha5 : a ^ 5 = a ^ 4 + a ^ 2 := by
    have h : a ^ 5 + (a ^ 4 + a ^ 2) = 0 := by linear_combination hmul
    calc
      a ^ 5 = -(a ^ 4 + a ^ 2) := eq_neg_of_add_eq_zero_left h
      _ = a ^ 4 + a ^ 2 := neg_self_weight_four _
  have htarget : a * (a ^ 4 + 1) = 1 := by
    calc
      a * (a ^ 4 + 1) = a ^ 5 + a := by ring
      _ = (a ^ 4 + a ^ 2) + a := by rw [ha5]
      _ = (a + 1) + a := by rw [ha4add]
      _ = 1 := by
        calc
          (a + 1) + a = (2 : F8) * a + 1 := by ring
          _ = 1 := by rw [char2_weight_four]; simp
  exact htarget.symm

/-- The trace-selected projective element simultaneously transports the
normalized four-set and its distinguished nucleus.  This is the block-level
`same-g` statement; no enumeration of `F8` is used. -/
theorem PSL28_normalized_four_same_g_blocks (a : F8) (ha0 : a ≠ 0)
    (ha1 : a ≠ 1) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      (psl28NormalizedFourFin a).image g = psl28NormalizedFourFin (a ^ 2) ∧
      g (psl28LineEquivFin9 (some (a ^ 4))) =
        psl28LineEquivFin9 (some a) := by
  rcases psl28AbsoluteTrace_eq_zero_or_one a with ht | ht
  · refine ⟨psl28TraceZeroTransporter, psl28TraceZeroTransporter_mem, ?_,
      trace_zero_transporter_on_nucleus a ha0 ht⟩
    apply Finset.ext
    intro z
    simp only [Finset.mem_image, psl28NormalizedFourFin, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl
      · rw [trace_zero_transporter_on_infinity]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [trace_zero_transporter_on_zero]
        exact Or.inl rfl
      · rw [trace_zero_transporter_on_one]
        exact Or.inr (Or.inl rfl)
      · rw [trace_zero_transporter_on_parameter a ha0 ht]
        exact Or.inr (Or.inr (Or.inr rfl))
    · intro hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨psl28LineEquivFin9 (some 0), Or.inr (Or.inl rfl),
          trace_zero_transporter_on_zero⟩
      · exact ⟨psl28LineEquivFin9 (some 1), Or.inr (Or.inr (Or.inl rfl)),
          trace_zero_transporter_on_one⟩
      · exact ⟨psl28LineEquivFin9 none, Or.inl rfl,
          trace_zero_transporter_on_infinity⟩
      · exact ⟨psl28LineEquivFin9 (some a), Or.inr (Or.inr (Or.inr rfl)),
          trace_zero_transporter_on_parameter a ha0 ht⟩
  · refine ⟨psl28TraceOneTransporter, psl28TraceOneTransporter_mem, ?_,
      trace_one_transporter_on_nucleus a ha0 ha1 ht⟩
    apply Finset.ext
    intro z
    simp only [Finset.mem_image, psl28NormalizedFourFin, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl
      · rw [trace_one_transporter_on_infinity]
        exact Or.inr (Or.inl rfl)
      · rw [trace_one_transporter_on_zero]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [trace_one_transporter_on_one]
        exact Or.inl rfl
      · rw [trace_one_transporter_on_parameter a ha0 ha1 ht]
        exact Or.inr (Or.inr (Or.inr rfl))
    · intro hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨psl28LineEquivFin9 (some 1), Or.inr (Or.inr (Or.inl rfl)),
          trace_one_transporter_on_one⟩
      · exact ⟨psl28LineEquivFin9 none, Or.inl rfl,
          trace_one_transporter_on_infinity⟩
      · exact ⟨psl28LineEquivFin9 (some 0), Or.inr (Or.inl rfl),
          trace_one_transporter_on_zero⟩
      · exact ⟨psl28LineEquivFin9 (some a), Or.inr (Or.inr (Or.inr rfl)),
          trace_one_transporter_on_parameter a ha0 ha1 ht⟩

private theorem normalized_four_source_stabilizer_fixed_constant
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (x y : BoolSeq 9)
    (hx : x.lambda = psl28NormalizedFourFin a)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y)
    (u v : Fin 9) (hu : u ∈ psl28NormalizedFourFin a)
    (hv : v ∈ psl28NormalizedFourFin a) : y u = y v := by
  let A : F8ˣ := Units.mk0 a ha0
  obtain ⟨τ, hτ, huv, hτS⟩ :=
    PSL28Natural_v4_transitive_on_normalized_fourFin A
      (by simpa [A] using ha1) u v (by simpa [A] using hu)
        (by simpa [A] using hv)
  have hxτ : x.rightAct τ = x := by
    funext z
    have hm : x z = true ↔ x (τ z) = true := by
      rw [← BoolSeq.mem_lambda, ← BoolSeq.mem_lambda, hx]
      simpa [A] using hτS z
    change x (τ z) = x z
    cases h1 : x z <;> cases h2 : x (τ z) <;> simp_all
  have he := congrFun (hy τ hτ hxτ) u
  simpa [huv] using he.symm

private theorem normalized_four_residual_stabilizer_fixed_constant
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (x y : BoolSeq 9)
    (hx : x.lambda = psl28NormalizedFourFin a)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y)
    (u v : Fin 9)
    (hu : u ∈ (Finset.univ \ psl28NormalizedFourFin a) \
      {psl28LineEquivFin9 (some (a^4))})
    (hv : v ∈ (Finset.univ \ psl28NormalizedFourFin a) \
      {psl28LineEquivFin9 (some (a^4))}) : y u = y v := by
  let A : F8ˣ := Units.mk0 a ha0
  obtain ⟨τ, hτ, huv, hτS⟩ :=
    PSL28Natural_v4_transitive_on_normalized_residual A
      (by simpa [A] using ha1) u v (by simpa [A] using hu)
        (by simpa [A] using hv)
  have hxτ : x.rightAct τ = x := by
    funext z
    have hm : x z = true ↔ x (τ z) = true := by
      rw [← BoolSeq.mem_lambda, ← BoolSeq.mem_lambda, hx]
      simpa [A] using hτS z
    change x (τ z) = x z
    cases h1 : x z <;> cases h2 : x (τ z) <;> simp_all
  have he := congrFun (hy τ hτ hxτ) u
  simpa [huv] using he.symm

private theorem frobenius_point_infinity :
    pgammaL28Frobenius (psl28LineEquivFin9 none) =
      psl28LineEquivFin9 none := by
  simp [pgammaL28Frobenius, pgammaL28FrobeniusLine, psl28Relabel,
    frobeniusF8]

private theorem frobenius_point_some (t : F8) :
    pgammaL28Frobenius (psl28LineEquivFin9 (some t)) =
      psl28LineEquivFin9 (some (t^2)) := by
  simp [pgammaL28Frobenius, pgammaL28FrobeniusLine, psl28Relabel,
    frobeniusF8]

private theorem frobenius_point_zero :
    pgammaL28Frobenius (psl28LineEquivFin9 (some 0)) =
      psl28LineEquivFin9 (some 0) := by
  simpa using frobenius_point_some 0

private theorem frobenius_point_one :
    pgammaL28Frobenius (psl28LineEquivFin9 (some 1)) =
      psl28LineEquivFin9 (some 1) := by
  simpa using frobenius_point_some 1

private theorem frobenius_normalized_four_map (t : F8) :
    (psl28NormalizedFourFin t).image pgammaL28Frobenius =
      psl28NormalizedFourFin (t^2) := by
  rw [psl28NormalizedFourFin, psl28NormalizedFourFin,
    Finset.image_insert, Finset.image_insert, Finset.image_insert,
    Finset.image_singleton, frobenius_point_infinity, frobenius_point_zero,
    frobenius_point_one, frobenius_point_some]

private theorem frobenius_normalized_four_map_to_base (a : F8)
    (ha8 : a^8 = a) :
    (psl28NormalizedFourFin (a^4)).image pgammaL28Frobenius =
      psl28NormalizedFourFin a := by
  rw [frobenius_normalized_four_map]
  congr 1
  rw [show (a^4)^2 = a^8 by ring, ha8]

private theorem frobenius_normalized_four_nucleus (a : F8)
    (_ha8 : a^8 = a) :
    pgammaL28Frobenius (psl28LineEquivFin9 (some (a^2))) =
      psl28LineEquivFin9 (some (a^4)) := by
  rw [frobenius_point_some]
  congr 2
  ring

private theorem frobenius_normalized_four_blocks (a : F8) (ha8 : a^8 = a) :
    (psl28NormalizedFourFin (a^4)).image pgammaL28Frobenius =
        psl28NormalizedFourFin a ∧
      pgammaL28Frobenius (psl28LineEquivFin9 (some (a^2))) =
        psl28LineEquivFin9 (some (a^4)) := by
  exact ⟨frobenius_normalized_four_map_to_base a ha8,
    frobenius_normalized_four_nucleus a ha8⟩

private theorem normalized_four_same_partition
    (a : F8) (q r : Equiv.Perm (Fin 9))
    (hqS : (psl28NormalizedFourFin (a^4)).image q = psl28NormalizedFourFin a)
    (hrS : (psl28NormalizedFourFin (a^4)).image r = psl28NormalizedFourFin a)
    (hqN : q (psl28LineEquivFin9 (some (a^2))) =
      psl28LineEquivFin9 (some (a^4)))
    (hrN : r (psl28LineEquivFin9 (some (a^2))) =
      psl28LineEquivFin9 (some (a^4))) (z : Fin 9) :
    (q z ∈ psl28NormalizedFourFin a ∧ r z ∈ psl28NormalizedFourFin a) ∨
    (q z = psl28LineEquivFin9 (some (a^4)) ∧
      r z = psl28LineEquivFin9 (some (a^4))) ∨
    (q z ∈ (Finset.univ \ psl28NormalizedFourFin a) \
        {psl28LineEquivFin9 (some (a^4))} ∧
      r z ∈ (Finset.univ \ psl28NormalizedFourFin a) \
        {psl28LineEquivFin9 (some (a^4))}) := by
  by_cases hzS : z ∈ psl28NormalizedFourFin (a^4)
  · left
    exact ⟨by rw [← hqS]; exact Finset.mem_image.mpr ⟨z, hzS, rfl⟩,
      by rw [← hrS]; exact Finset.mem_image.mpr ⟨z, hzS, rfl⟩⟩
  · by_cases hzN : z = psl28LineEquivFin9 (some (a^2))
    · right; left; simpa [hzN] using And.intro hqN hrN
    · right; right
      have outside (s : Equiv.Perm (Fin 9))
          (hsS : (psl28NormalizedFourFin (a^4)).image s =
            psl28NormalizedFourFin a)
          (hsN : s (psl28LineEquivFin9 (some (a^2))) =
            psl28LineEquivFin9 (some (a^4))) :
          s z ∈ (Finset.univ \ psl28NormalizedFourFin a) \
            {psl28LineEquivFin9 (some (a^4))} := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hm
          rw [← hsS] at hm
          obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hm
          exact hzS (s.injective he ▸ hw)
        · intro he
          exact hzN (s.injective (he.trans hsN.symm))
      exact ⟨outside q hqS hqN, outside r hrS hrN⟩

/-- Frobenius and one element of `PSL(2,8)` have the same incidence on a
standard four-set and on every target fixed by its stabilizer. -/
theorem PSL28_normalized_four_frobenius_same_g_incidence
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (x : BoolSeq 9)
    (hx : x.lambda = psl28NormalizedFourFin a) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  classical
  have ha8 : a^8 = a := pow8_eq_self_weight_four a
  have ha4one : a^4 ≠ 1 := by
    intro h
    apply ha1
    calc a = a^8 := ha8.symm
      _ = (a^4)^2 := by ring
      _ = 1 := by rw [h]; simp
  obtain ⟨g, hg, hgS0, hgN0⟩ :=
    PSL28_normalized_four_same_g_blocks (a^4) (pow_ne_zero 4 ha0) ha4one
  have hp8 : (a^4)^2 = a := by rw [show (a^4)^2=a^8 by ring, ha8]
  have hp16 : (a^4)^4 = a^2 := by
    calc (a^4)^4 = (a^8)^2 := by ring
      _ = a^2 := by rw [ha8]
  have hgS : (psl28NormalizedFourFin (a^4)).image g =
      psl28NormalizedFourFin a := by simpa [hp8] using hgS0
  have hgN : g (psl28LineEquivFin9 (some (a^2))) =
      psl28LineEquivFin9 (some (a^4)) := by simpa [hp16] using hgN0
  obtain ⟨hFS, hFN⟩ := frobenius_normalized_four_blocks a ha8
  have sameBlock (z : Fin 9) :=
    normalized_four_same_partition a pgammaL28Frobenius g hFS hgS hFN hgN z
  refine ⟨g, hg, ?_, ?_⟩
  · funext z
    change x (pgammaL28Frobenius z) = x (g z)
    rcases sameBlock z with hS | hN | hR
    · have h1 : x (pgammaL28Frobenius z) = true := by
        rw [← BoolSeq.mem_lambda, hx]; exact hS.1
      have h2 : x (g z) = true := by rw [← BoolSeq.mem_lambda, hx]; exact hS.2
      simp [h1, h2]
    · rw [hN.1, hN.2]
    · have h1 : x (pgammaL28Frobenius z) = false := by
        cases h : x (pgammaL28Frobenius z) <;>
          simp_all [← BoolSeq.mem_lambda, hx, Finset.mem_sdiff]
      have h2 : x (g z) = false := by
        cases h : x (g z) <;>
          simp_all [← BoolSeq.mem_lambda, hx, Finset.mem_sdiff]
      simp [h1, h2]
  · intro y hy
    funext z
    change y (pgammaL28Frobenius z) = y (g z)
    rcases sameBlock z with hS | hN | hR
    · exact normalized_four_source_stabilizer_fixed_constant
        a ha0 ha1 x y hx hy _ _ hS.1 hS.2
    · rw [hN.1, hN.2]
    · exact normalized_four_residual_stabilizer_fixed_constant
        a ha0 ha1 x y hx hy _ _ hR.1 hR.2

private theorem frobenius_conjugate_PSL28_factor
    (q : Equiv.Perm (Fin 9)) (hq : q ∈ PSL28Natural) :
    ∃ p : Equiv.Perm (Fin 9), p ∈ PSL28Natural ∧
      q⁻¹ * pgammaL28Frobenius * q = pgammaL28Frobenius * p := by
  let p := pgammaL28Frobenius⁻¹ * q⁻¹ * pgammaL28Frobenius * q
  have hFinv : pgammaL28Frobenius⁻¹ ∈ PSL28Natural.normalizer :=
    PSL28Natural.normalizer.inv_mem pgammaL28Frobenius_mem_normalizer
  have hc : pgammaL28Frobenius⁻¹ * q⁻¹ *
      (pgammaL28Frobenius⁻¹)⁻¹ ∈ PSL28Natural :=
    (Subgroup.mem_normalizer_iff.mp hFinv q⁻¹).mp (PSL28Natural.inv_mem hq)
  have hp : p ∈ PSL28Natural := by
    simpa only [p, inv_inv, mul_assoc] using PSL28Natural.mul_mem hc hq
  refine ⟨p, hp, ?_⟩
  dsimp [p]
  group

private theorem conjugate_frobenius_same_g_incidence
    (x : BoolSeq 9) (q p g₀ : Equiv.Perm (Fin 9))
    (hq : q ∈ PSL28Natural) (hp : p ∈ PSL28Natural)
    (hg₀ : g₀ ∈ PSL28Natural)
    (hconj : q⁻¹ * pgammaL28Frobenius * q = pgammaL28Frobenius * p)
    (hx₀ : (x.rightAct q).rightAct pgammaL28Frobenius =
      (x.rightAct q).rightAct g₀)
    (htargets : ∀ y : BoolSeq 9,
      (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
        x.rightAct τ = x → y.rightAct τ = y) →
      (y.rightAct q).rightAct pgammaL28Frobenius =
        (y.rightAct q).rightAct g₀) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  let g := q * (g₀ * p) * q⁻¹
  have hg : g ∈ PSL28Natural :=
    PSL28Natural.mul_mem
      (PSL28Natural.mul_mem hq (PSL28Natural.mul_mem hg₀ hp))
      (PSL28Natural.inv_mem hq)
  have hleft : q * (q⁻¹ * pgammaL28Frobenius * q) * q⁻¹ =
      pgammaL28Frobenius := by group
  have hright : q * (g₀ * p) * q⁻¹ = g := rfl
  refine ⟨g, hg, ?_, ?_⟩
  · have h := congrArg (fun z : BoolSeq 9 => z.rightAct p) hx₀
    have ht : (x.rightAct q).rightAct
          (q⁻¹ * pgammaL28Frobenius * q) =
        (x.rightAct q).rightAct (g₀ * p) := by
      rw [hconj]
      simpa only [← BoolSeq.rightAct_mul] using h
    have hb := congrArg (fun z : BoolSeq 9 => z.rightAct q⁻¹) ht
    simpa only [← BoolSeq.rightAct_mul, hleft, hright] using hb
  · intro y hy
    have hy₀ := htargets y hy
    have h := congrArg (fun z : BoolSeq 9 => z.rightAct p) hy₀
    have ht : (y.rightAct q).rightAct
          (q⁻¹ * pgammaL28Frobenius * q) =
        (y.rightAct q).rightAct (g₀ * p) := by
      rw [hconj]
      simpa only [← BoolSeq.rightAct_mul] using h
    have hb := congrArg (fun z : BoolSeq 9 => z.rightAct q⁻¹) ht
    simpa only [← BoolSeq.rightAct_mul, hleft, hright] using hb

/-- Frobenius and one element of `PSL(2,8)` have the same incidence on every
weight-four source and every target fixed by its setwise stabilizer. -/
theorem PSL28Natural_weight_four_frobenius_same_g_incidence
    (x : BoolSeq 9) (hx : x.lambda.card = 4) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  classical
  obtain ⟨N⟩ := PSL28FourSetNormalForm.exists x hx
  let standard : BoolSeq 9 := x.rightAct N.q
  have hstandard : x.rightAct N.q = standard := rfl
  obtain ⟨g₀, hg₀, hx₀, hy₀⟩ :=
    PSL28_normalized_four_frobenius_same_g_incidence N.a N.ha0 N.ha1
      standard (by simpa [standard] using N.support_eq)
  obtain ⟨p, hp, hconj⟩ := frobenius_conjugate_PSL28_factor N.q N.hq
  apply conjugate_frobenius_same_g_incidence x N.q p g₀ N.hq hp hg₀ hconj
    (by simpa [standard] using hx₀)
  intro y hy
  apply hy₀ (y.rightAct N.q)
  exact PSL28_fixedTarget_transport_to_normalForm x standard y N.q N.hq hstandard hy

private theorem complement_rightAct_weight_five (z : BoolSeq 9)
    (σ : Equiv.Perm (Fin 9)) :
    z.complement.rightAct σ = (z.rightAct σ).complement := by
  rfl

private theorem complement_stabilizer_iff_weight_five (z : BoolSeq 9)
    (σ : Equiv.Perm (Fin 9)) :
    z.complement.rightAct σ = z.complement ↔ z.rightAct σ = z := by
  constructor
  · intro h
    have hc := congrArg BoolSeq.complement h
    simpa only [complement_rightAct_weight_five,
      BoolSeq.complement_complement] using hc
  · intro h
    rw [complement_rightAct_weight_five, h]

/-- The complementary weight-five layer inherits the simultaneous Frobenius
incidence statement from weight four. -/
theorem PSL28Natural_weight_five_frobenius_same_g_incidence
    (x : BoolSeq 9) (hx : x.lambda.card = 5) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  let xc := x.complement
  have hxc : xc.lambda.card = 4 := by
    dsimp [xc]
    rw [BoolSeq.lambda_complement, Finset.card_compl, Fintype.card_fin, hx]
  obtain ⟨g, hg, hxcg, hyg⟩ :=
    PSL28Natural_weight_four_frobenius_same_g_incidence xc hxc
  refine ⟨g, hg, ?_, ?_⟩
  · have hc := congrArg BoolSeq.complement hxcg
    simpa only [xc, complement_rightAct_weight_five,
      BoolSeq.complement_complement] using hc
  · intro y hy
    apply hyg y
    intro τ hτ hτx
    exact hy τ hτ ((complement_stabilizer_iff_weight_five x τ).mp hτx)

private theorem PSL28_fixedTarget_frobenius
    (x y : BoolSeq 9)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y) :
    ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      (x.rightAct pgammaL28Frobenius).rightAct τ =
        x.rightAct pgammaL28Frobenius →
      (y.rightAct pgammaL28Frobenius).rightAct τ =
        y.rightAct pgammaL28Frobenius := by
  intro τ hτ hxτ
  let q := pgammaL28Frobenius * τ * pgammaL28Frobenius⁻¹
  have hq : q ∈ PSL28Natural := by
    exact (Subgroup.mem_normalizer_iff.mp pgammaL28Frobenius_mem_normalizer τ).mp hτ
  have hxq : x.rightAct q = x := by
    have h := congrArg (fun z : BoolSeq 9 =>
      z.rightAct pgammaL28Frobenius⁻¹) hxτ
    simpa [q, ← BoolSeq.rightAct_mul, mul_assoc] using h
  have hyq := hy q hq hxq
  have h := congrArg (fun z : BoolSeq 9 =>
    z.rightAct pgammaL28Frobenius) hyq
  simpa [q, ← BoolSeq.rightAct_mul, mul_assoc] using h

/-- A stabilizer-fixed target for an arbitrary weight-four source remains
stabilizer-fixed after transporting both rows by Frobenius.  No orbit,
incidence, or normal-form premise is exposed to the caller. -/
theorem PSL28_fixedTarget_frobenius_of_card_four
    (x y : BoolSeq 9) (hx : x.lambda.card = 4)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y) :
    ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      (x.rightAct pgammaL28Frobenius).rightAct τ =
        x.rightAct pgammaL28Frobenius →
      (y.rightAct pgammaL28Frobenius).rightAct τ =
        y.rightAct pgammaL28Frobenius := by
  exact PSL28_fixedTarget_frobenius x y hy

/-- The complementary weight-five layer has the same unconditional Frobenius
fixed-target transport statement. -/
theorem PSL28_fixedTarget_frobenius_of_card_five
    (x y : BoolSeq 9) (hx : x.lambda.card = 5)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y) :
    ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      (x.rightAct pgammaL28Frobenius).rightAct τ =
        x.rightAct pgammaL28Frobenius →
      (y.rightAct pgammaL28Frobenius).rightAct τ =
        y.rightAct pgammaL28Frobenius := by
  exact PSL28_fixedTarget_frobenius x y hy

end
end BooleanFixedPointSymmetry.DanusTransitive

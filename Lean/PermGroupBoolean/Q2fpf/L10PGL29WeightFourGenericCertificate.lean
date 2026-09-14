import PermGroupBoolean.Q2fpf.L10PGL29MiddleIncidence

open PermGroupBoolean
namespace PermGroupBoolean.Q2fpf.L10PGL29
noncomputable section
local instance genericCertificateFintypeF9 : Fintype F9 := Fintype.ofFinite _
local instance genericCertificateDecidableEqF9 : DecidableEq F9 := Classical.decEq _

private abbrev e := pgl29LineEquivFin10
private abbrev w : F9 := pgl29Omega
private theorem h3 : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
private theorem h3mul (x : F9) : 3*x = 0 := by rw [h3, zero_mul]
private theorem h2 : (2 : F9) = -1 := by linear_combination h3
private theorem one_ne_zero_F9 : (1 : F9) ≠ 0 := by
  intro h
  exact zero_ne_one h.symm
private theorem hone : (1 : F9) ≠ -1 := by
  intro h
  have htwo : (2 : F9) = 0 := by linear_combination h
  have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  have ho : (1 : F9) = 0 := by
    rw [show (3 : F9) = 2+1 by norm_num, htwo, zero_add] at hc
    exact hc
  exact one_ne_zero_F9 ho
private theorem hw2 : w * w = -1 := by simpa [pow_two] using pgl29Omega_sq
private theorem hw0 : w ≠ 0 := by
  intro h
  have hh := hw2
  rw [h, zero_mul] at hh
  exact one_ne_zero_F9 (neg_eq_zero.mp hh.symm)
private theorem hw1 : w ≠ 1 := by
  intro h
  have hh := hw2
  rw [h, one_mul] at hh
  exact hone (by simpa using hh)
private theorem hwn1 : w ≠ -1 := by
  intro h
  have hh := hw2
  rw [h, neg_mul_neg, one_mul] at hh
  exact hone hh

private def S : Finset (Fin 10) :=
  {e none, e (some 0), e (some 1), e (some w)}
private def B4 : Finset (Fin 10) :=
  {e (some (-w)), e (some (1+w)), e (some (-1)), e (some (-1-w))}
private def B2 : Finset (Fin 10) :=
  {e (some (1-w)), e (some (w-1))}

private noncomputable def uw : F9ˣ := Units.mk0 w hw0
private noncomputable def u1w : F9ˣ := Units.mk0 (1-w) (sub_ne_zero.mpr hw1.symm)
/-- The projectivity `z ↦ ω/z`. -/
private noncomputable def A : Equiv.Perm (Fin 10) :=
  pgl29Relabel (pgl29Dilation uw) * pgl29Relabel pgl29Inversion
/-- The projectivity `z ↦ (z-ω)/(z-1)`. -/
private noncomputable def B : Equiv.Perm (Fin 10) :=
  pgl29Relabel (pgl29Translation 1) * pgl29Relabel (pgl29Dilation u1w) *
    pgl29Relabel pgl29Inversion * pgl29Relabel (pgl29Translation (-1))

private theorem A_mem : A ∈ PGL29Natural :=
  PGL29Natural.mul_mem (PGL29Natural_dilation_mem uw) PGL29Natural_inversion_mem
private theorem B_mem : B ∈ PGL29Natural :=
  PGL29Natural.mul_mem (PGL29Natural.mul_mem
    (PGL29Natural.mul_mem (PGL29Natural_translation_mem 1)
      (PGL29Natural_dilation_mem u1w)) PGL29Natural_inversion_mem)
    (PGL29Natural_translation_mem (-1))

private theorem A_fin (z : F9) (hz : z ≠ 0) :
    A (e (some z)) = e (some (w*z⁻¹)) := by
  simp [A, uw, pgl29Relabel, pgl29Dilation, pgl29Inversion_some, hz]
private theorem B_fin (z : F9) (hz : z ≠ 1) :
    B (e (some z)) = e (some (1+(1-w)*(z-1)⁻¹)) := by
  have hn : z + -1 ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hz
  simp [B, u1w, pgl29Relabel, pgl29Translation, pgl29Dilation,
    pgl29Inversion_some, hn, sub_eq_add_neg, add_comm]

private theorem mul_inv_eq (x y r : F9) (hy : y ≠ 0) (h : x = r*y) :
    x*y⁻¹ = r := by rw [h, mul_assoc, mul_inv_cancel₀ hy, mul_one]
private theorem e_some_eq (a b : F9) (h : a = b) : e (some a) = e (some b) := by
  exact congrArg e (congrArg Option.some h)

/-- Complete point formula for `A` on the three standard blocks. -/
private theorem A_values :
    A (e none)=e (some 0) ∧ A (e (some 0))=e none ∧
    A (e (some 1))=e (some w) ∧ A (e (some w))=e (some 1) ∧
    A (e (some (-w)))=e (some (-1)) ∧
    A (e (some (-1)))=e (some (-w)) ∧
    A (e (some (1+w)))=e (some (-1-w)) ∧
    A (e (some (-1-w)))=e (some (1+w)) ∧
    A (e (some (1-w)))=e (some (1-w)) ∧
    A (e (some (w-1)))=e (some (w-1)) := by
  have hnwp : 1+w ≠ 0 := by intro h; exact hwn1 (by linear_combination h)
  have hnwm : -1-w ≠ 0 := by intro h; apply hnwp; linear_combination -h
  have h1m : 1-w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hm1 : w-1 ≠ 0 := sub_ne_zero.mpr hw1
  constructor
  · simp [A, uw, pgl29Relabel, pgl29Dilation]
  constructor
  · simp [A, uw, pgl29Relabel, pgl29Dilation]
  constructor
  · simpa using A_fin 1 one_ne_zero_F9
  constructor
  · rw [A_fin w hw0]; apply e_some_eq
    exact mul_inv_eq w w 1 hw0 (by ring)
  constructor
  · rw [A_fin (-w) (neg_ne_zero.mpr hw0)]; apply e_some_eq
    exact mul_inv_eq w (-w) (-1) (neg_ne_zero.mpr hw0) (by ring)
  constructor
  · rw [A_fin (-1) (neg_ne_zero.mpr one_ne_zero_F9)]; apply e_some_eq
    exact mul_inv_eq w (-1) (-w) (neg_ne_zero.mpr one_ne_zero_F9) (by ring)
  constructor
  · rw [A_fin (1+w) hnwp]; apply e_some_eq
    apply mul_inv_eq w (1+w) (-1-w) hnwp
    linear_combination hw2 + w*h3
  constructor
  · rw [A_fin (-1-w) hnwm]; apply e_some_eq
    apply mul_inv_eq w (-1-w) (1+w) hnwm
    linear_combination hw2 + w*h3
  constructor
  · rw [A_fin (1-w) h1m]; apply e_some_eq
    apply mul_inv_eq w (1-w) (1-w) h1m
    calc
      w = 1-2*w+w*w := by rw [hw2]; linear_combination w*h3
      _ = (1-w)*(1-w) := by ring
  · rw [A_fin (w-1) hm1]; apply e_some_eq
    apply mul_inv_eq w (w-1) (w-1) hm1
    calc
      w = w*w-2*w+1 := by rw [hw2]; linear_combination w*h3
      _ = (w-1)*(w-1) := by ring

private theorem B_calc (z r : F9) (hz : z ≠ 1) (h : 1-w = r*(z-1)) :
    1+(1-w)*(z-1)⁻¹ = 1+r := by
  congr 1
  exact mul_inv_eq (1-w) (z-1) r (sub_ne_zero.mpr hz) h

/-- Complete point formula for `B` on the three standard blocks. -/
private theorem B_values :
    B (e none)=e (some 1) ∧ B (e (some 1))=e none ∧
    B (e (some 0))=e (some w) ∧ B (e (some w))=e (some 0) ∧
    B (e (some (-w)))=e (some (1+w)) ∧
    B (e (some (1+w)))=e (some (-w)) ∧
    B (e (some (-1)))=e (some (-1-w)) ∧
    B (e (some (-1-w)))=e (some (-1)) ∧
    B (e (some (1-w)))=e (some (w-1)) ∧
    B (e (some (w-1)))=e (some (1-w)) := by
  have hnwn : -w ≠ 1 := by intro h; apply hwn1; simpa using congrArg Neg.neg h
  have h1wp : 1+w ≠ 1 := by intro h; exact hw0 (by linear_combination h)
  have hn1 : (-1 : F9) ≠ 1 := hone.symm
  have hn1w : -1-w ≠ 1 := by
    intro h
    apply hw1
    have hw : -w = 2 := by linear_combination h
    have hw' := congrArg Neg.neg hw
    simpa [h2] using hw'
  have h1mw : 1-w ≠ 1 := by
    intro h
    apply hw0
    have hz : -w = 0 := by linear_combination h
    exact neg_eq_zero.mp hz
  have hwm1 : w-1 ≠ 1 := by intro h; exact hwn1 (by linear_combination h + h3)
  constructor
  · simp [B, u1w, pgl29Relabel, pgl29Translation, pgl29Dilation]
  constructor
  · simp [B, u1w, pgl29Relabel, pgl29Translation, pgl29Dilation]
  constructor
  · rw [B_fin 0 zero_ne_one]; apply e_some_eq
    have hc := B_calc 0 (w-1) zero_ne_one (by ring)
    linear_combination hc
  constructor
  · rw [B_fin w hw1]; apply e_some_eq
    have hc := B_calc w (-1) hw1 (by ring)
    linear_combination hc
  constructor
  · rw [B_fin (-w) hnwn]; apply e_some_eq
    have hc := B_calc (-w) w hnwn (by linear_combination hw2)
    linear_combination hc
  constructor
  · rw [B_fin (1+w) h1wp]; apply e_some_eq
    have hc := B_calc (1+w) (-1-w) h1wp (by linear_combination hw2)
    linear_combination hc
  constructor
  · rw [B_fin (-1) hn1]; apply e_some_eq
    have hc := B_calc (-1) (1-w) hn1 (by linear_combination (1-w)*h3)
    linear_combination hc + h3
  constructor
  · rw [B_fin (-1-w) hn1w]; apply e_some_eq
    have hc := B_calc (-1-w) 1 hn1w (by linear_combination h3)
    linear_combination hc + h3
  constructor
  · rw [B_fin (1-w) h1mw]; apply e_some_eq
    have hc := B_calc (1-w) (w-2) h1mw (by
      calc
        1-w = 1-w := rfl
        _ = (w-2)*(1-w-1) := by
          have hs : w^2 = -1 := by simpa [pow_two] using hw2
          linear_combination hs - h3mul w)
    calc
      1 + (1-w) * (1-w-1)⁻¹ = 1+(w-2) := hc
      _ = w-1 := by
        calc
          1+(w-2) = 1+(w-(-1)) := by rw [h2]
          _ = w-1 := by
            calc
              1+(w-(-1)) = w-1+3 := by ring
              _ = w-1+0 := by rw [h3]
              _ = w-1 := by ring
  · rw [B_fin (w-1) hwm1]; apply e_some_eq
    have hc := B_calc (w-1) (-w) hwm1 (by
      calc
        1-w = 1-w := rfl
        _ = (-w)*(w-1-1) := by
          have hs : w^2 = -1 := by simpa [pow_two] using hw2
          linear_combination hs - h3mul w)
    linear_combination hc

private theorem A_preserves : Finset.map A.toEmbedding S = S := by
  simp only [S, Finset.map_insert, Finset.map_singleton]
  change {A (e none), A (e (some 0)), A (e (some 1)), A (e (some w))} = _
  rw [A_values.1, A_values.2.1, A_values.2.2.1, A_values.2.2.2.1]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto
private theorem B_preserves : Finset.map B.toEmbedding S = S := by
  simp only [S, Finset.map_insert, Finset.map_singleton]
  change {B (e none), B (e (some 0)), B (e (some 1)), B (e (some w))} = _
  rw [B_values.1, B_values.2.1, B_values.2.2.1, B_values.2.2.2.1]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private def V : Finset (Equiv.Perm (Fin 10)) := {1, A, B, A*B}
set_option maxHeartbeats 800000 in
private theorem V_mem (q : Equiv.Perm (Fin 10)) (hq : q ∈ V) :
    q ∈ PGL29Natural ∧ Finset.map q.toEmbedding S = S := by
  simp only [V, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨PGL29Natural.one_mem, Finset.map_refl⟩
  · exact ⟨A_mem, A_preserves⟩
  · exact ⟨B_mem, B_preserves⟩
  · refine ⟨PGL29Natural.mul_mem A_mem B_mem, ?_⟩
    ext x
    simp only [Finset.mem_map_equiv, Equiv.Perm.mul_apply]
    have ha := congrArg (fun C => A.symm x ∈ C) B_preserves
    have hb := congrArg (fun C => x ∈ C) A_preserves
    simp only [Finset.mem_map_equiv] at ha hb
    change B.symm (A.symm x) ∈ S ↔ x ∈ S
    exact iff_of_eq (ha.trans hb)

private theorem orbit_S : V.image (fun q => q (e none)) = S := by
  simp only [V, Finset.image_insert, Finset.image_singleton, Equiv.Perm.one_apply,
    Equiv.Perm.mul_apply, A_values.1, B_values.1, A_values.2.2.1, S]
private theorem orbit_B4 : V.image (fun q => q (e (some (-w)))) = B4 := by
  simp only [V, Finset.image_insert, Finset.image_singleton, Equiv.Perm.one_apply,
    Equiv.Perm.mul_apply, A_values.2.2.2.2.1, B_values.2.2.2.2.1,
    B_values.2.2.2.2.2.1, A_values.2.2.2.2.2.2.1, B4]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto
private theorem orbit_B2 : ({1, B} : Finset _).image (fun q => q (e (some (1-w)))) = B2 := by
  simp only [Finset.image_insert, Finset.image_singleton, Equiv.Perm.one_apply,
    B_values.2.2.2.2.2.2.2.2.1, B2]

private theorem move_in_orbit (C : Finset (Fin 10)) (Q : Finset (Equiv.Perm (Fin 10)))
    (hQ : ∀ q ∈ Q, q ∈ PGL29Natural ∧ Finset.map q.toEmbedding S = S)
    (p : Fin 10) (horb : Q.image (fun q => q p) = C)
    (x y : Fin 10) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ q : Equiv.Perm (Fin 10), q ∈ PGL29Natural ∧
      Finset.map q.toEmbedding S = S ∧ q x = y := by
  rw [← horb] at hx hy
  simp only [Finset.mem_image] at hx hy
  obtain ⟨qx, hqx, rfl⟩ := hx
  obtain ⟨qy, hqy, rfl⟩ := hy
  refine ⟨qy*qx⁻¹, PGL29Natural.mul_mem (hQ qy hqy).1
    (PGL29Natural.inv_mem (hQ qx hqx).1), ?_, by simp⟩
  ext z
  simp only [Finset.mem_map_equiv, Equiv.Perm.mul_apply]
  change qx (qy.symm z) ∈ S ↔ z ∈ S
  have hxdir := congrArg (fun C => qx (qy.symm z) ∈ C) (hQ qx hqx).2
  have hyinv := congrArg (fun C => z ∈ C) (hQ qy hqy).2
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hxdir hyinv
  exact iff_of_eq (hxdir.symm.trans hyinv)

/-- The explicit stabilizer generated by `A,B` is transitive on the source four-block. -/
theorem generic_stabilizer_transitive_on_S (x y : Fin 10) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ q : Equiv.Perm (Fin 10), q ∈ PGL29Natural ∧
      Finset.map q.toEmbedding S = S ∧ q x = y := by
  exact move_in_orbit S V (fun q hq => V_mem q hq) (e none) orbit_S x y hx hy

/-- The explicit stabilizer generated by `A,B` is transitive on the other four-block. -/
theorem generic_stabilizer_transitive_on_B4 (x y : Fin 10) (hx : x ∈ B4) (hy : y ∈ B4) :
    ∃ q : Equiv.Perm (Fin 10), q ∈ PGL29Natural ∧
      Finset.map q.toEmbedding S = S ∧ q x = y := by
  exact move_in_orbit B4 V (fun q hq => V_mem q hq) (e (some (-w))) orbit_B4 x y hx hy

/-- The explicit stabilizer generated by `B` is transitive on the remaining two-block. -/
theorem generic_stabilizer_transitive_on_B2 (x y : Fin 10) (hx : x ∈ B2) (hy : y ∈ B2) :
    ∃ q : Equiv.Perm (Fin 10), q ∈ PGL29Natural ∧
      Finset.map q.toEmbedding S = S ∧ q x = y := by
  refine move_in_orbit B2 {1, B} ?_ (e (some (1-w))) orbit_B2 x y hx hy
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨PGL29Natural.one_mem, Finset.map_refl⟩
    · exact ⟨B_mem, B_preserves⟩

/-! ### The genuine generic weight-four certificate -/

/-- The requested transporter is the literal dilation `z ↦ ωz`. -/
private noncomputable def g : Equiv.Perm (Fin 10) :=
  pgl29Relabel (pgl29Dilation uw)

private theorem g_mem : g ∈ PGL29Natural := PGL29Natural_dilation_mem uw

private theorem frobenius_none :
    pgammaL29Frobenius (e none) = e none := by
  simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, pgl29Relabel, frobeniusF9]
private theorem frobenius_fin (z : F9) :
    pgammaL29Frobenius (e (some z)) = e (some (z^3)) := by
  simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, pgl29Relabel, frobeniusF9]
private theorem g_none : g (e none) = e none := by
  simp [g, uw, pgl29Relabel, pgl29Dilation]
private theorem g_fin (z : F9) : g (e (some z)) = e (some (w*z)) := by
  simp [g, uw, pgl29Relabel, pgl29Dilation]

/-- The common inverse image of the source under Frobenius and the chosen
transporter. -/
private def T : Finset (Fin 10) :=
  {e none, e (some 0), e (some 1), e (some (-w))}

private theorem frobenius_image_T :
    Finset.map pgammaL29Frobenius.toEmbedding T = S := by
  simp only [T, S, Finset.map_insert, Finset.map_singleton]
  change {pgammaL29Frobenius (e none), pgammaL29Frobenius (e (some 0)),
    pgammaL29Frobenius (e (some 1)), pgammaL29Frobenius (e (some (-w)))} = _
  rw [frobenius_none, frobenius_fin, frobenius_fin, frobenius_fin]
  have hpow : (-w)^3 = w := by
    calc
      (-w)^3 = -(w*(w*w)) := by ring
      _ = w := by rw [hw2]; ring
  rw [zero_pow (by norm_num : (3:Nat) ≠ 0), one_pow, hpow]

private theorem g_image_T : Finset.map g.toEmbedding T = S := by
  simp only [T, S, Finset.map_insert, Finset.map_singleton]
  change {g (e none), g (e (some 0)), g (e (some 1)), g (e (some (-w)))} = _
  rw [g_none, g_fin, g_fin, g_fin]
  have hneg : w * -w = 1 := by rw [mul_neg, hw2]; ring
  rw [mul_zero, mul_one, hneg]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem inverse_image_of_image
    (q : Equiv.Perm (Fin 10)) (C D : Finset (Fin 10))
    (h : Finset.map q.toEmbedding C = D) :
    Finset.map q.symm.toEmbedding D = C := by
  rw [← h, Finset.map_map]
  simp

private theorem generic_source_transport :
    Finset.map pgammaL29Frobenius.symm.toEmbedding S =
      Finset.map g.symm.toEmbedding S := by
  rw [inverse_image_of_image pgammaL29Frobenius T S frobenius_image_T,
    inverse_image_of_image g T S g_image_T]

private theorem card_F9_generic : Fintype.card F9 = 9 := by
  have h := card_PGL29ProjectiveLine
  rw [Fintype.card_option] at h
  omega

/-- Exhaustion of `F₉` by the nine affine coordinates used in the three blocks.
This avoids any enumeration tactic: it follows from `z⁹=z` and the displayed
factorization. -/
private theorem F9_coordinate_cases (z : F9) :
    z=0 ∨ z=1 ∨ z=w ∨ z=-w ∨ z=1+w ∨ z=-1 ∨ z=-1-w ∨ z=1-w ∨ z=w-1 := by
  have hwrel : w^2 + 1 = 0 := by rw [pow_two, hw2]; ring
  have hfactor :
      z*(z-1)*(z-w)*(z+w)*(z-(1+w))*(z+1)*(z+(1+w))*(z-(1-w))*(z-(w-1))
        = z^9-z := by
    linear_combination
      (w^4*(-z^3+z) + w^2*(3*z^5-3*z) - 3*z^7-z^3+4*z) * hwrel +
      (z^5-z) * h3
  have hz9 : z^9=z := by
    rw [← card_F9_generic]
    exact FiniteField.pow_card z
  have hp :
      z*(z-1)*(z-w)*(z+w)*(z-(1+w))*(z+1)*(z+(1+w))*(z-(1-w))*(z-(w-1))=0 := by
    rw [hfactor, hz9, sub_self]
  obtain hp | h9 := mul_eq_zero.mp hp
  · obtain hp | h8 := mul_eq_zero.mp hp
    · obtain hp | h7 := mul_eq_zero.mp hp
      · obtain hp | h6 := mul_eq_zero.mp hp
        · obtain hp | h5 := mul_eq_zero.mp hp
          · obtain hp | h4 := mul_eq_zero.mp hp
            · obtain hp | h3' := mul_eq_zero.mp hp
              · obtain h1 | h2' := mul_eq_zero.mp hp
                · exact Or.inl h1
                · right; left; exact sub_eq_zero.mp h2'
              · right; right; left; exact sub_eq_zero.mp h3'
            · right; right; right; left; linear_combination h4
          · right; right; right; right; left; exact sub_eq_zero.mp h5
        · right; right; right; right; right; left; linear_combination h6
      · right; right; right; right; right; right; left; linear_combination h7
    · right; right; right; right; right; right; right; left; exact sub_eq_zero.mp h8
  · right; right; right; right; right; right; right; right; exact sub_eq_zero.mp h9

private theorem hw3 : w^3 = -w := by
  calc
    w^3 = w*(w*w) := by ring
    _ = -w := by rw [hw2]; ring
private theorem hnw3 : (-w)^3 = w := by
  calc
    (-w)^3 = -(w*(w*w)) := by ring
    _ = w := by rw [hw2]; ring
private theorem frob_add_generic (x y : F9) : (x+y)^3 = x^3+y^3 :=
  add_pow_expChar x y 3
private theorem h1pw3 : (1+w)^3 = 1-w := by
  calc
    (1+w)^3 = 1^3+w^3 := frob_add_generic 1 w
    _ = 1-w := by rw [hw3]; ring
private theorem hn1w3 : (-1-w)^3 = w-1 := by
  calc
    (-1-w)^3 = ((-1)+(-w))^3 := by ring
    _ = (-1)^3+(-w)^3 := frob_add_generic (-1) (-w)
    _ = w-1 := by rw [hnw3]; ring
private theorem h1mw3 : (1-w)^3 = 1+w := by
  calc
    (1-w)^3 = (1+(-w))^3 := by ring
    _ = 1^3+(-w)^3 := frob_add_generic 1 (-w)
    _ = 1+w := by rw [hnw3, one_pow]
private theorem hwm13 : (w-1)^3 = -1-w := by
  calc
    (w-1)^3 = (w+(-1))^3 := by ring
    _ = w^3+(-1)^3 := frob_add_generic w (-1)
    _ = -1-w := by rw [hw3]; ring
private theorem gw_negw : w * -w = 1 := by rw [mul_neg, hw2]; ring
private theorem gw_1pw : w*(1+w)=w-1 := by rw [mul_add, hw2]; ring
private theorem gw_n1w : w*(-1-w)=1-w := by
  calc w*(-1-w) = -w-w*w := by ring
       _ = 1-w := by rw [hw2]; ring
private theorem gw_1mw : w*(1-w)=1+w := by
  calc w*(1-w) = w-w*w := by ring
       _ = 1+w := by rw [hw2]; ring
private theorem gw_wm1 : w*(w-1)=-1-w := by
  calc w*(w-1) = w*w-w := by ring
       _ = -1-w := by simpa [hw2]

private theorem same_standard_block (i : Fin 10) :
    (pgammaL29Frobenius i ∈ S ∧ g i ∈ S) ∨
    (pgammaL29Frobenius i ∈ B4 ∧ g i ∈ B4) ∨
    (pgammaL29Frobenius i ∈ B2 ∧ g i ∈ B2) := by
  let z := e.symm i
  have hi : e z = i := by simp [z]
  rw [← hi]
  rcases z with _ | x
  · left
    rw [frobenius_none, g_none]
    simp [S]
  · rcases F9_coordinate_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [frobenius_fin, g_fin]
    · left; simp [S]
    · left; simp [S]
    · right; left
      rw [hw3, hw2]
      simp [B4]
    · left
      rw [hnw3, gw_negw]
      simp [S]
    · right; right
      rw [h1pw3, gw_1pw]
      simp [B2]
    · right; left
      have hn3 : (-1:F9)^3 = -1 := by ring
      rw [hn3]
      simp [B4]
    · right; right
      rw [hn1w3, gw_n1w]
      simp [B2]
    · right; left
      rw [h1mw3, gw_1mw]
      simp [B4]
    · right; left
      rw [hwm13, gw_wm1]
      simp [B4]

/-- The standard generic source `{∞,0,1,ω}` has a genuine orbit certificate for
Frobenius, with the single transporter `z ↦ ωz`. -/
theorem PGL29_weightFour_generic_source_orbit_certificate :
    PGL29SourceOrbitCertificate S pgammaL29Frobenius g := by
  refine ⟨g_mem, generic_source_transport, ?_⟩
  intro i
  rcases same_standard_block i with hS | hB4 | hB2
  · exact generic_stabilizer_transitive_on_S _ _ hS.1 hS.2
  · exact generic_stabilizer_transitive_on_B4 _ _ hB4.1 hB4.2
  · exact generic_stabilizer_transitive_on_B2 _ _ hB2.1 hB2.2

end
end L10PGL29

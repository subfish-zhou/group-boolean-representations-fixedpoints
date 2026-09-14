import PermGroupBoolean.Q2fpf.L10PGL29LowHighIncidence

/-!
# Orbit-level middle-layer incidence for PGL(2,9)

This file isolates the finite-set statement needed by each of the four standard
middle-layer sources.  In particular, a certificate has one transporter and one
statement per *point orbit*; it does not contain a Boolean row table.
-/

open PermGroupBoolean
namespace PermGroupBoolean.Q2fpf.L10PGL29
noncomputable section
open BoolSeq
set_option maxHeartbeats 1000000

/-- The exact orbit-level datum needed for same-`g` incidence.  The last field
says that `σ i` and `g i` are in the same orbit of the setwise stabilizer of the
source. -/
structure PGL29SourceOrbitCertificate (s : Finset (Fin 10))
    (σ g : Equiv.Perm (Fin 10)) : Prop where
  transporter_mem : g ∈ PGL29Natural
  source_transport : Finset.map σ.symm.toEmbedding s =
    Finset.map g.symm.toEmbedding s
  point_orbit : ∀ i : Fin 10, ∃ τ : Equiv.Perm (Fin 10),
    τ ∈ PGL29Natural ∧ Finset.map τ.toEmbedding s = s ∧ τ (σ i) = g i

private theorem boolSeq_eq_of_lambda_eq_middle {x z : BoolSeq 10}
    (h : x.lambda = z.lambda) : x = z := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa only [← BoolSeq.mem_lambda, h]

private theorem rightAct_eq_of_map_lambda_eq_middle
    (x : BoolSeq 10) (g : Equiv.Perm (Fin 10))
    (h : Finset.map g.toEmbedding x.lambda = x.lambda) :
    x.rightAct g = x := by
  apply boolSeq_eq_of_lambda_eq_middle
  rw [BoolSeq.lambda_rightAct]
  have h' := congrArg (Finset.map g.symm.toEmbedding) h
  simpa [Finset.map_map] using h'.symm

/-- A point-orbit certificate proves same-`g` incidence.  This is the reusable
Finset formula replacing a 512-row Boolean verification. -/
theorem PGL29Natural_same_g_incidence_of_orbit_certificate
    (x : BoolSeq 10) (σ g : Equiv.Perm (Fin 10))
    (h : PGL29SourceOrbitCertificate x.lambda σ g) :
    g ∈ PGL29Natural ∧ x.rightAct σ = x.rightAct g ∧
      ∀ y : BoolSeq 10,
        (∀ τ : Equiv.Perm (Fin 10), τ ∈ PGL29Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct σ = y.rightAct g := by
  refine ⟨h.transporter_mem, ?_, ?_⟩
  · apply boolSeq_eq_of_lambda_eq_middle
    simpa only [BoolSeq.lambda_rightAct] using h.source_transport
  · intro y hy
    funext i
    obtain ⟨τ, hτG, hτs, hmove⟩ := h.point_orbit i
    have hxτ : x.rightAct τ = x :=
      rightAct_eq_of_map_lambda_eq_middle x τ hτs
    have hyτ := congrFun (hy τ hτG hxτ) (σ i)
    simpa only [BoolSeq.rightAct_apply, hmove] using hyτ.symm

/-- Complementing a source preserves the same transporter and the same
stabilizer point-orbit correspondence.  This closes weight six once weight four
is certified. -/
theorem PGL29SourceOrbitCertificate.compl
    {s : Finset (Fin 10)} {σ g : Equiv.Perm (Fin 10)}
    (h : PGL29SourceOrbitCertificate s σ g) :
    PGL29SourceOrbitCertificate sᶜ σ g := by
  refine ⟨h.transporter_mem, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_map_equiv, Finset.mem_compl]
    have hs := congrArg (fun u => z ∈ u) h.source_transport
    simp only [Finset.mem_map_equiv] at hs
    exact not_congr (iff_of_eq hs)
  · intro i
    obtain ⟨τ, hτG, hτs, hmove⟩ := h.point_orbit i
    refine ⟨τ, hτG, ?_, hmove⟩
    ext z
    simp only [Finset.mem_map_equiv, Finset.mem_compl]
    have hs := congrArg (fun u => z ∈ u) hτs
    simp only [Finset.mem_map_equiv] at hs
    exact not_congr (iff_of_eq hs)

/-- A normalized middle-layer source remembers an actual PGL transporter, not
merely a cardinality or an external orbit label. -/
structure PGL29MiddleNormalForm (s standard : Finset (Fin 10)) where
  transporter : Equiv.Perm (Fin 10)
  transporter_mem : transporter ∈ PGL29Natural
  image_eq : Finset.map transporter.toEmbedding s = standard

/-- Every source with at least three points can first be normalized so that its
image contains the distinguished triple `(∞,0,1)`.  This is the structural first
step in the weight-4/5 orbit classification. -/
theorem PGL29Natural_normalizes_source_triple
    (s : Finset (Fin 10)) (hs : 3 ≤ s.card) :
    ∃ standard : Finset (Fin 10),
      ∃ nf : PGL29MiddleNormalForm s standard,
      pgl29LineEquivFin10 none ∈ standard ∧
      pgl29LineEquivFin10 (some 0) ∈ standard ∧
      pgl29LineEquivFin10 (some 1) ∈ standard ∧
      standard.card = s.card := by
  classical
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hs
  let e : Fin 3 ≃ ↥t := Fintype.equivOfCardEq (by simpa using htcard.symm)
  let a : Fin 10 := (e 0).1
  let b : Fin 10 := (e 1).1
  let c : Fin 10 := (e 2).1
  have hab : a ≠ b := by
    intro h; have : (0 : Fin 3) = 1 := e.injective (Subtype.ext h); omega
  have hac : a ≠ c := by
    intro h; have : (0 : Fin 3) = 2 := e.injective (Subtype.ext h); omega
  have hbc : b ≠ c := by
    intro h; have : (1 : Fin 3) = 2 := e.injective (Subtype.ext h); omega
  obtain ⟨g, hg, hga, hgb, hgc⟩ := PGL29Natural_three_transitive
    a b c (pgl29LineEquivFin10 none) (pgl29LineEquivFin10 (some 0))
      (pgl29LineEquivFin10 (some 1)) hab hac hbc (by simp) (by simp) (by simp)
  refine ⟨Finset.map g.toEmbedding s, ⟨g, hg, rfl⟩, ?_, ?_, ?_, by simp⟩
  · exact Finset.mem_map.mpr ⟨a, hts (e 0).2, hga⟩
  · exact Finset.mem_map.mpr ⟨b, hts (e 1).2, hgb⟩
  · exact Finset.mem_map.mpr ⟨c, hts (e 2).2, hgc⟩

/-! ### Concrete middle-layer representatives -/

local instance : Fintype F9 := Fintype.ofFinite _
local instance : Fintype F9ˣ := Fintype.ofFinite _
local instance : DecidableEq F9 := Classical.decEq _

private theorem card_F9_middle : Fintype.card F9 = 9 := by
  have h := card_PGL29ProjectiveLine
  rw [Fintype.card_option] at h
  omega

private theorem card_F9_units_middle : Nat.card F9ˣ = 8 := by
  rw [Nat.card_units]
  have h : Nat.card F9 = 9 := by simpa using card_F9_middle
  rw [h]

noncomputable def pgl29Omega : F9 := by
  let u : F9ˣ := Classical.choose
    ((isCyclic_iff_exists_orderOf_eq_natCard (α := F9ˣ)).mp
      (inferInstance : IsCyclic F9ˣ))
  exact ↑(u ^ 2)

theorem pgl29Omega_sq : pgl29Omega ^ 2 = -1 := by
  let u : F9ˣ := Classical.choose
    ((isCyclic_iff_exists_orderOf_eq_natCard (α := F9ˣ)).mp
      (inferInstance : IsCyclic F9ˣ))
  have hu0 : orderOf u = Nat.card F9ˣ := Classical.choose_spec
    ((isCyclic_iff_exists_orderOf_eq_natCard (α := F9ˣ)).mp
      (inferInstance : IsCyclic F9ˣ))
  have hu : orderOf u = 8 := by rw [card_F9_units_middle] at hu0; exact hu0
  let v : F9ˣ := u ^ 2
  have hv : orderOf v = 4 := by simp [v, orderOf_pow, hu]
  have hv4 : v ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hv])
  have hv2 : v ^ 2 ≠ 1 := by
    intro h
    have hd : orderOf v ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [hv] at hd
    omega
  have hs : ((v : F9) ^ 2) ^ 2 = 1 := by
    have hval := congrArg Units.val hv4
    calc
      ((v : F9) ^ 2) ^ 2 = (v : F9) ^ 4 := by ring
      _ = 1 := hval
  rcases (sq_eq_one_iff).mp hs with h | h
  · exact (hv2 (Units.ext h)).elim
  · simpa [pgl29Omega, u, v] using h

/-! ### One weight-four projective image -/

/-- The standard generic four-set on the projective line. -/
noncomputable def PGL29GenericFour : Finset (Fin 10) :=
  {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
    pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some pgl29Omega)}

private noncomputable def pgl29InvOneMinus : Equiv.Perm (Fin 10) :=
  pgl29Relabel
    (((pgl29Dilation (-1)).trans (pgl29Translation 1)).trans pgl29Inversion)

private theorem pgl29Omega_ne_zero : pgl29Omega ≠ 0 := by
  intro h
  have hw := pgl29Omega_sq
  rw [h] at hw
  norm_num at hw

/-- The projective map `x ↦ (1-x)⁻¹` takes the corresponding generic
cross-ratio representative back to the standard generic four-set. -/
theorem pgl29InvOneMinus_maps_generic :
    Finset.map pgl29InvOneMinus.toEmbedding
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1),
        pgl29LineEquivFin10 (some (1 + pgl29Omega))} =
      PGL29GenericFour := by
  classical
  rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
    Finset.map_singleton]
  have hnone : pgl29InvOneMinus (pgl29LineEquivFin10 none) =
      pgl29LineEquivFin10 (some 0) := by
    simp only [pgl29InvOneMinus, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Dilation, pgl29Translation,
      Equiv.optionCongr_apply, Option.map_none, pgl29Inversion_none]
  have hzero : pgl29InvOneMinus (pgl29LineEquivFin10 (some 0)) =
      pgl29LineEquivFin10 (some 1) := by
    simp only [pgl29InvOneMinus, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Dilation, pgl29Translation,
      Equiv.optionCongr_apply, Option.map_some, Equiv.coe_fn_mk, mul_zero]
    change pgl29LineEquivFin10
      (pgl29Inversion (some ((Equiv.addRight 1) 0))) = _
    rw [show (Equiv.addRight 1) (0 : F9) = 1 by
      change (0 : F9) + 1 = 1
      ring]
    rw [pgl29Inversion_some 1 (by
      intro h
      exact zero_ne_one h.symm)]
    simp only [inv_one]
  have hone : pgl29InvOneMinus (pgl29LineEquivFin10 (some 1)) =
      pgl29LineEquivFin10 none := by
    simp only [pgl29InvOneMinus, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Dilation, pgl29Translation,
      Equiv.optionCongr_apply, Option.map_some, Equiv.coe_fn_mk]
    change pgl29LineEquivFin10
      (pgl29Inversion (some ((Equiv.addRight 1) ((-1 : F9) * 1)))) = _
    rw [show (Equiv.addRight 1) ((-1 : F9) * 1) = 0 by
      change (-1 : F9) * 1 + 1 = 0
      ring]
    rw [pgl29Inversion_zero]
  have homega :
      pgl29InvOneMinus (pgl29LineEquivFin10 (some (1 + pgl29Omega))) =
        pgl29LineEquivFin10 (some pgl29Omega) := by
    simp only [pgl29InvOneMinus, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Dilation, pgl29Translation,
      Equiv.optionCongr_apply, Option.map_some, Equiv.coe_fn_mk]
    change pgl29LineEquivFin10
      (pgl29Inversion (some
        ((Equiv.addRight 1) ((-1 : F9) * (1 + pgl29Omega))))) = _
    have harg : (-1 : F9) * (1 + pgl29Omega) + 1 = -pgl29Omega := by ring
    rw [show (Equiv.addRight 1) ((-1 : F9) * (1 + pgl29Omega)) =
      -pgl29Omega by exact harg]
    rw [pgl29Inversion_some (-pgl29Omega)
      (neg_ne_zero.mpr pgl29Omega_ne_zero)]
    apply congrArg pgl29LineEquivFin10
    apply congrArg some
    apply (mul_left_cancel₀ (neg_ne_zero.mpr pgl29Omega_ne_zero))
    rw [mul_inv_cancel₀ (neg_ne_zero.mpr pgl29Omega_ne_zero)]
    calc
      1 = -(pgl29Omega ^ 2) := by rw [pgl29Omega_sq]; ring
      _ = -pgl29Omega * pgl29Omega := by ring
  change {pgl29InvOneMinus (pgl29LineEquivFin10 none),
      pgl29InvOneMinus (pgl29LineEquivFin10 (some 0)),
      pgl29InvOneMinus (pgl29LineEquivFin10 (some 1)),
      pgl29InvOneMinus (pgl29LineEquivFin10 (some (1 + pgl29Omega)))} = _
  rw [hnone, hzero, hone, homega]
  ext z
  simp [PGL29GenericFour, or_assoc, or_comm, or_left_comm]

private noncomputable def pgl29Ratio : Equiv.Perm (Fin 10) :=
  pgl29Relabel ((pgl29Translation (-1)).trans
    (pgl29Inversion.trans (pgl29Translation 1)))

/-- The projective ratio map `x ↦ 1 + (x-1)⁻¹` takes the corresponding generic
cross-ratio representative back to the standard generic four-set. -/
theorem pgl29Ratio_maps_generic :
    Finset.map pgl29Ratio.toEmbedding
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1),
        pgl29LineEquivFin10 (some (-1 + pgl29Omega))} =
      PGL29GenericFour := by
  classical
  rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
    Finset.map_singleton]
  have hnone : pgl29Ratio (pgl29LineEquivFin10 none) =
      pgl29LineEquivFin10 (some 1) := by
    simp only [pgl29Ratio, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Translation, Equiv.optionCongr_apply,
      Option.map_none, pgl29Inversion_none, Option.map_some]
    change pgl29LineEquivFin10 (some ((Equiv.addRight 1) 0)) = _
    rw [show (Equiv.addRight 1) (0 : F9) = 1 by
      change (0 : F9) + 1 = 1
      ring]
  have hzero : pgl29Ratio (pgl29LineEquivFin10 (some 0)) =
      pgl29LineEquivFin10 (some 0) := by
    simp only [pgl29Ratio, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Translation, Equiv.optionCongr_apply,
      Option.map_some]
    rw [show (Equiv.addRight (-1)) (0 : F9) = -1 by
      change (0 : F9) + -1 = -1
      ring]
    rw [pgl29Inversion_some (-1) (by norm_num)]
    norm_num [Equiv.addRight]
  have hone : pgl29Ratio (pgl29LineEquivFin10 (some 1)) =
      pgl29LineEquivFin10 none := by
    simp only [pgl29Ratio, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Translation, Equiv.optionCongr_apply,
      Option.map_some]
    rw [show (Equiv.addRight (-1)) (1 : F9) = 0 by
      change (1 : F9) + -1 = 0
      ring]
    rw [pgl29Inversion_zero]
    simp only [Option.map_none]
  have homega :
      pgl29Ratio (pgl29LineEquivFin10 (some (-1 + pgl29Omega))) =
        pgl29LineEquivFin10 (some pgl29Omega) := by
    simp only [pgl29Ratio, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Translation, Equiv.optionCongr_apply,
      Option.map_some]
    have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
    have htwo : (2 : F9) = -1 := by linear_combination hthree
    have harg : (-1 + pgl29Omega) + -1 = 1 + pgl29Omega := by
      rw [show (-1 + pgl29Omega : F9) + -1 = pgl29Omega - 2 by ring,
        htwo]
      ring
    rw [show (Equiv.addRight (-1)) (-1 + pgl29Omega) =
      1 + pgl29Omega by exact harg]
    have hne : 1 + pgl29Omega ≠ 0 := by
      intro he
      have homega_eq : pgl29Omega = -1 := by linear_combination he
      have hw := pgl29Omega_sq
      rw [homega_eq] at hw
      have htwo_ne : (2 : F9) ≠ 0 := by
        intro htwo_zero
        have hdiv : 3 ∣ 2 :=
          (CharP.cast_eq_zero_iff F9 3 2).mp htwo_zero
        norm_num at hdiv
      apply htwo_ne
      linear_combination hw
    rw [pgl29Inversion_some (1 + pgl29Omega) hne]
    apply congrArg pgl29LineEquivFin10
    apply congrArg some
    change (1 + pgl29Omega)⁻¹ + 1 = pgl29Omega
    apply (mul_left_cancel₀ hne)
    rw [mul_add, mul_inv_cancel₀ hne, mul_one]
    ring_nf
    rw [pgl29Omega_sq]
    linear_combination hthree
  change ({pgl29Ratio (pgl29LineEquivFin10 none),
      pgl29Ratio (pgl29LineEquivFin10 (some 0)),
      pgl29Ratio (pgl29LineEquivFin10 (some 1)),
      pgl29Ratio (pgl29LineEquivFin10 (some (-1 + pgl29Omega)))} :
        Finset (Fin 10)) = _
  rw [hnone, hzero, hone, homega]
  ext z
  simp [PGL29GenericFour, or_assoc, or_comm, or_left_comm]

private noncomputable def pgl29Ratio' : Equiv.Perm (Fin 10) :=
  pgl29Relabel (pgl29Inversion.trans
    ((pgl29Dilation (-1)).trans (pgl29Translation 1)))

/-- The projective ratio map `x ↦ 1-x⁻¹` takes the corresponding generic
cross-ratio representative back to the standard generic four-set. -/
theorem pgl29Ratio'_maps_generic :
    Finset.map pgl29Ratio'.toEmbedding
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1),
        pgl29LineEquivFin10 (some (-1 - pgl29Omega))} =
      PGL29GenericFour := by
  classical
  rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
    Finset.map_singleton]
  have hnone : pgl29Ratio' (pgl29LineEquivFin10 none) =
      pgl29LineEquivFin10 (some 1) := by
    simp only [pgl29Ratio', pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Inversion_none, pgl29Dilation,
      pgl29Translation, Equiv.optionCongr_apply]
    change pgl29LineEquivFin10 (some ((-1 : F9) * 0 + 1)) = _
    rw [show (-1 : F9) * 0 + 1 = 1 by ring]
  have hzero : pgl29Ratio' (pgl29LineEquivFin10 (some 0)) =
      pgl29LineEquivFin10 none := by
    simp only [pgl29Ratio', pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    rw [pgl29Inversion_zero]
    simp only [pgl29Dilation, pgl29Translation, Equiv.optionCongr_apply,
      Option.map_none]
  have hone : pgl29Ratio' (pgl29LineEquivFin10 (some 1)) =
      pgl29LineEquivFin10 (some 0) := by
    simp only [pgl29Ratio', pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    rw [pgl29Inversion_some 1 (by
      intro h
      exact zero_ne_one h.symm)]
    simp only [pgl29Dilation, pgl29Translation, Equiv.optionCongr_apply,
      Option.map_some, Equiv.coe_fn_mk, inv_one]
    change pgl29LineEquivFin10 (some ((-1 : F9) * 1 + 1)) = _
    rw [show (-1 : F9) * 1 + 1 = 0 by ring]
  have homega :
      pgl29Ratio' (pgl29LineEquivFin10 (some (-1 - pgl29Omega))) =
        pgl29LineEquivFin10 (some pgl29Omega) := by
    have hne : -1 - pgl29Omega ≠ 0 := by
      intro he
      have homega_eq : pgl29Omega = -1 := (sub_eq_zero.mp he).symm
      have hw := pgl29Omega_sq
      rw [homega_eq] at hw
      have htwo_ne : (2 : F9) ≠ 0 := by
        intro htwo_zero
        have hdiv : 3 ∣ 2 :=
          (CharP.cast_eq_zero_iff F9 3 2).mp htwo_zero
        norm_num at hdiv
      apply htwo_ne
      linear_combination hw
    simp only [pgl29Ratio', pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    rw [pgl29Inversion_some (-1 - pgl29Omega) hne]
    simp only [pgl29Dilation, pgl29Translation, Equiv.optionCongr_apply,
      Option.map_some, Equiv.coe_fn_mk]
    apply congrArg pgl29LineEquivFin10
    apply congrArg some
    change (-1 : F9) * (-1 - pgl29Omega)⁻¹ + 1 = pgl29Omega
    apply (mul_left_cancel₀ hne)
    have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
    calc
      (-1 - pgl29Omega) *
          ((-1 : F9) * (-1 - pgl29Omega)⁻¹ + 1) =
          (-1 : F9) * ((-1 - pgl29Omega) *
            (-1 - pgl29Omega)⁻¹) + (-1 - pgl29Omega) := by ring
      _ = -1 + (-1 - pgl29Omega) := by
        rw [mul_inv_cancel₀ hne]
        ring
      _ = 1 - pgl29Omega := by
        have htwo : (2 : F9) = -1 := by linear_combination hthree
        have hneg_two : (-2 : F9) = 1 := by rw [htwo]; ring
        rw [show (-1 : F9) + (-1 - pgl29Omega) = -2 - pgl29Omega by ring,
          hneg_two]
      _ = (-1 - pgl29Omega) * pgl29Omega := by
        rw [show (-1 - pgl29Omega) * pgl29Omega =
          -pgl29Omega - pgl29Omega ^ 2 by ring, pgl29Omega_sq]
        ring
  change ({pgl29Ratio' (pgl29LineEquivFin10 none),
      pgl29Ratio' (pgl29LineEquivFin10 (some 0)),
      pgl29Ratio' (pgl29LineEquivFin10 (some 1)),
      pgl29Ratio' (pgl29LineEquivFin10 (some (-1 - pgl29Omega)))} :
        Finset (Fin 10)) = _
  rw [hnone, hzero, hone, homega]
  ext z
  simp [PGL29GenericFour, or_assoc, or_comm, or_left_comm]

/-! ### The unconditional weight-four classification -/

/-- The standard harmonic four-set on the projective line. -/
noncomputable def PGL29HarmonicFour : Finset (Fin 10) :=
  {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
    pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some 2)}

private theorem pgl29_F9_nine_forms (a : F9) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = pgl29Omega ∨ a = -pgl29Omega ∨
    a = 1 + pgl29Omega ∨ a = 1 - pgl29Omega ∨
    a = -1 + pgl29Omega ∨ a = -1 - pgl29Omega := by
  have hp : a ^ 9 = a := by
    simpa [card_F9_middle] using FiniteField.pow_card a
  have hf :
      a * (a - 1) * (a - 2) * (a - pgl29Omega) * (a + pgl29Omega) *
        (a - (1 + pgl29Omega)) * (a - (1 - pgl29Omega)) *
        (a - (-1 + pgl29Omega)) * (a - (-1 - pgl29Omega)) = a ^ 9 - a := by
    have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
    have hw : pgl29Omega ^ 2 = -1 := pgl29Omega_sq
    have hw4 : pgl29Omega ^ 4 = 1 := by
      calc
        pgl29Omega ^ 4 = (pgl29Omega ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hw]; ring
    have hw6 : pgl29Omega ^ 6 = -1 := by
      calc
        pgl29Omega ^ 6 = (pgl29Omega ^ 2) ^ 3 := by ring
        _ = -1 := by rw [hw]; ring
    rw [show (2 : F9) = -1 by linear_combination hc]
    ring_nf
    rw [hw, hw4, hw6, hc]
    rw [show (2 : F9) = -1 by linear_combination hc]
    ring
  have hz :
      a * (a - 1) * (a - 2) * (a - pgl29Omega) * (a + pgl29Omega) *
        (a - (1 + pgl29Omega)) * (a - (1 - pgl29Omega)) *
        (a - (-1 + pgl29Omega)) * (a - (-1 - pgl29Omega)) = 0 := by
    rw [hf, hp]
    ring
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · rcases mul_eq_zero.mp h with h | h
              · rcases mul_eq_zero.mp h with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl (sub_eq_zero.mp h))
              · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl (eq_neg_of_add_eq_zero_left h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl (sub_eq_zero.mp h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (sub_eq_zero.mp h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (sub_eq_zero.mp h))))))))
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact sub_eq_zero.mp h

private noncomputable def pgl29OneMinus : Equiv.Perm (Fin 10) :=
  pgl29Relabel ((pgl29Dilation (-1)).trans (pgl29Translation 1))

private theorem pgl29Relabel_trans (σ τ : Equiv.Perm PGL29ProjectiveLine) :
    pgl29Relabel (σ.trans τ) = pgl29Relabel τ * pgl29Relabel σ := by
  ext x
  simp [pgl29Relabel]

private theorem pgl29_normalized_four_classification (a : F9)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    a = 2 ∨ ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      Finset.map g.toEmbedding
        {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
          pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a)} =
        PGL29GenericFour := by
  rcases pgl29_F9_nine_forms a with h | h | h | h | h | h | h | h | h
  · exact (ha0 h).elim
  · exact (ha1 h).elim
  · exact Or.inl h
  · right
    refine ⟨1, PGL29Natural.one_mem, ?_⟩
    simp [h, PGL29GenericFour]
  · right
    refine ⟨pgl29Relabel pgl29Inversion, PGL29Natural_inversion_mem, ?_⟩
    subst a
    rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
      Finset.map_singleton]
    change {pgl29Relabel pgl29Inversion (pgl29LineEquivFin10 none),
      pgl29Relabel pgl29Inversion (pgl29LineEquivFin10 (some 0)),
      pgl29Relabel pgl29Inversion (pgl29LineEquivFin10 (some 1)),
      pgl29Relabel pgl29Inversion (pgl29LineEquivFin10 (some (-pgl29Omega)))} = _
    have homega : (-pgl29Omega : F9)⁻¹ = pgl29Omega := by
      apply (mul_left_cancel₀ (neg_ne_zero.mpr pgl29Omega_ne_zero))
      rw [mul_inv_cancel₀ (neg_ne_zero.mpr pgl29Omega_ne_zero)]
      calc
        1 = -(pgl29Omega ^ 2) := by rw [pgl29Omega_sq]; ring
        _ = -pgl29Omega * pgl29Omega := by ring
    simp only [pgl29Relabel, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [pgl29Inversion_none, pgl29Inversion_zero,
      pgl29Inversion_some 1 (by
        intro h
        exact zero_ne_one h.symm),
      pgl29Inversion_some (-pgl29Omega) (neg_ne_zero.mpr pgl29Omega_ne_zero)]
    simp only [inv_one, homega]
    ext z
    simp [PGL29GenericFour, or_assoc, or_comm, or_left_comm]
  · right
    refine ⟨pgl29InvOneMinus,
      ?_, ?_⟩
    · simpa [pgl29InvOneMinus, pgl29Relabel_trans] using
        PGL29Natural.mul_mem PGL29Natural_inversion_mem
        (PGL29Natural.mul_mem (PGL29Natural_translation_mem 1)
          (PGL29Natural_dilation_mem (-1)))
    simpa [h] using pgl29InvOneMinus_maps_generic
  · right
    refine ⟨pgl29OneMinus,
      ?_, ?_⟩
    · simpa [pgl29OneMinus, pgl29Relabel_trans] using
        PGL29Natural.mul_mem (PGL29Natural_translation_mem 1)
          (PGL29Natural_dilation_mem (-1))
    subst a
    rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
      Finset.map_singleton]
    change {pgl29OneMinus (pgl29LineEquivFin10 none),
      pgl29OneMinus (pgl29LineEquivFin10 (some 0)),
      pgl29OneMinus (pgl29LineEquivFin10 (some 1)),
      pgl29OneMinus (pgl29LineEquivFin10 (some (1 - pgl29Omega)))} = _
    simp only [pgl29OneMinus, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Dilation, pgl29Translation,
      Equiv.optionCongr_apply, Option.map_none, Option.map_some, Equiv.coe_fn_mk]
    change {pgl29LineEquivFin10 none,
      pgl29LineEquivFin10 (some ((-1 : F9) * 0 + 1)),
      pgl29LineEquivFin10 (some ((-1 : F9) * 1 + 1)),
      pgl29LineEquivFin10 (some ((-1 : F9) * (1 - pgl29Omega) + 1))} = _
    have hlast : (-1 : F9) * (1 - pgl29Omega) + 1 = pgl29Omega := by ring
    rw [show (-1 : F9) * 0 + 1 = 1 by ring,
      show (-1 : F9) * 1 + 1 = 0 by ring, hlast]
    ext z
    simp [PGL29GenericFour, or_assoc, or_comm, or_left_comm]
  · right
    refine ⟨pgl29Ratio,
      ?_, ?_⟩
    · simpa [pgl29Ratio, pgl29Relabel_trans] using PGL29Natural.mul_mem
        (PGL29Natural.mul_mem (PGL29Natural_translation_mem 1)
          PGL29Natural_inversion_mem)
        (PGL29Natural_translation_mem (-1))
    simpa [h] using pgl29Ratio_maps_generic
  · right
    refine ⟨pgl29Ratio',
      ?_, ?_⟩
    · simpa [pgl29Ratio', pgl29Relabel_trans] using PGL29Natural.mul_mem
        (PGL29Natural.mul_mem (PGL29Natural_translation_mem 1)
          (PGL29Natural_dilation_mem (-1)))
        PGL29Natural_inversion_mem
    simpa [h] using pgl29Ratio'_maps_generic

/-- Every four-point source is projectively equivalent to either the harmonic
or the generic standard four-set. -/
theorem PGL29Natural_card_four_normalForm (s : Finset (Fin 10))
    (hs : s.card = 4) :
    Nonempty (PGL29MiddleNormalForm s PGL29HarmonicFour) ∨
      Nonempty (PGL29MiddleNormalForm s PGL29GenericFour) := by
  classical
  obtain ⟨t, nf, hinf, h0, h1, htcard⟩ :=
    PGL29Natural_normalizes_source_triple s (by omega)
  let base : Finset (Fin 10) :=
    {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
      pgl29LineEquivFin10 (some 1)}
  have hbase : base ⊆ t := by
    intro z hz
    simp only [base, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hbc : base.card = 3 := by simp [base]
  obtain ⟨q, hq, hqt⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hbase, by rw [hbc, htcard, hs]⟩
  let A : PGL29ProjectiveLine := pgl29LineEquivFin10.symm q
  obtain ⟨a, ha⟩ : ∃ a : F9, A = some a := by
    rcases hA : A with _ | a
    · exfalso
      apply hq
      simp only [base, Finset.mem_insert, Finset.mem_singleton]
      left
      have hback := pgl29LineEquivFin10.apply_symm_apply q
      calc
        q = pgl29LineEquivFin10 A := hback.symm
        _ = pgl29LineEquivFin10 none := congrArg pgl29LineEquivFin10 hA
    · exact ⟨a, rfl⟩
  have hqeq : q = pgl29LineEquivFin10 (some a) := by
    have hback := pgl29LineEquivFin10.apply_symm_apply q
    calc
      q = pgl29LineEquivFin10 A := hback.symm
      _ = pgl29LineEquivFin10 (some a) := congrArg pgl29LineEquivFin10 ha
  have ha0 : a ≠ 0 := by
    intro e
    apply hq
    simp [base, hqeq, e]
  have ha1 : a ≠ 1 := by
    intro e
    apply hq
    simp [base, hqeq, e]
  have ht : t = {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
      pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a)} := by
    rw [← hqt, hqeq]
    ext z
    simp [base, or_assoc, or_comm, or_left_comm]
  rcases pgl29_normalized_four_classification a ha0 ha1 with ha2 | ⟨g, hg, hgt⟩
  · left
    refine ⟨⟨nf.transporter, nf.transporter_mem, ?_⟩⟩
    rw [nf.image_eq, ht, ha2]
    rfl
  · right
    refine ⟨⟨g * nf.transporter,
      PGL29Natural.mul_mem hg nf.transporter_mem, ?_⟩⟩
    calc
      Finset.map (g * nf.transporter).toEmbedding s =
          Finset.map g.toEmbedding
            (Finset.map nf.transporter.toEmbedding s) := by
            rw [Finset.map_map]
            congr 1
      _ = Finset.map g.toEmbedding t := by rw [nf.image_eq]
      _ = PGL29GenericFour := by rw [ht]; exact hgt

/-! ### The unconditional weight-five classification -/

/-- The standard representative of the weight-five orbit of size 180. -/
noncomputable def pgl29Orbit180FiveSource : Finset (Fin 10) :=
  {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
    pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some pgl29Omega),
    pgl29LineEquivFin10 (some (-pgl29Omega))}

/-- The standard representative of the weight-five orbit of size 72.  In
characteristic three, `1 - ω = 1 + 2ω`. -/
noncomputable def pgl29Orbit72FiveSource : Finset (Fin 10) :=
  {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
    pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some pgl29Omega),
    pgl29LineEquivFin10 (some (1 - pgl29Omega))}

private noncomputable def pgl29Affine (c u : F9) (hu : u ≠ 0) :
    Equiv.Perm (Fin 10) :=
  pgl29Relabel ((pgl29Translation c).trans (pgl29Dilation (Units.mk0 u hu)))

private theorem pgl29Affine_mem (c u : F9) (hu : u ≠ 0) :
    pgl29Affine c u hu ∈ PGL29Natural := by
  simpa [pgl29Affine, pgl29Relabel_trans] using
    PGL29Natural.mul_mem (PGL29Natural_dilation_mem (Units.mk0 u hu))
      (PGL29Natural_translation_mem c)

private theorem pgl29Omega_ne_one : pgl29Omega ≠ 1 := by
  intro h
  have hw := pgl29Omega_sq
  rw [h] at hw
  have htwo : (2 : F9) = 0 := by linear_combination hw
  have : 3 ∣ 2 := (CharP.cast_eq_zero_iff F9 3 2).mp htwo
  norm_num at this

private theorem pgl29Omega_ne_neg_one : pgl29Omega ≠ -1 := by
  intro h
  have hw := pgl29Omega_sq
  rw [h] at hw
  have htwo : (2 : F9) = 0 := by linear_combination hw
  have : 3 ∣ 2 := (CharP.cast_eq_zero_iff F9 3 2).mp htwo
  norm_num at this

private theorem pgl29Affine_maps_five (c u : F9) (hu : u ≠ 0)
    (a b x y : F9)
    (h : ({u * c, u * (c + 1), u * (c + a), u * (c + b)} : Finset F9) =
      {0, 1, x, y}) :
    Finset.map (pgl29Affine c u hu).toEmbedding
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a),
        pgl29LineEquivFin10 (some b)} =
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some x),
        pgl29LineEquivFin10 (some y)} := by
  classical
  rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
    Finset.map_insert, Finset.map_singleton]
  simp only [pgl29Affine, pgl29Relabel, Equiv.trans_apply,
    Equiv.symm_apply_apply, pgl29Translation, pgl29Dilation,
    Equiv.optionCongr_apply, Option.map_none, Option.map_some,
    Equiv.coe_fn_mk, Units.val_mk0]
  ext z
  let q := pgl29LineEquivFin10.symm z
  have hz : z = pgl29LineEquivFin10 q :=
    (pgl29LineEquivFin10.apply_symm_apply z).symm
  rcases q with _ | v
  · subst z
    simp
  · subst z
    have hv := congrArg (fun r : Finset F9 => v ∈ r) h
    simpa [add_comm, or_assoc, or_comm, or_left_comm] using hv

private theorem pgl29_affine_five_nf (c u : F9) (hu : u ≠ 0)
    (a b x y : F9)
    (h : ({u * c, u * (c + 1), u * (c + a), u * (c + b)} : Finset F9) =
      {0, 1, x, y}) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      Finset.map g.toEmbedding
        {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
          pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a),
          pgl29LineEquivFin10 (some b)} =
        {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
          pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some x),
          pgl29LineEquivFin10 (some y)} :=
  ⟨pgl29Affine c u hu, pgl29Affine_mem c u hu,
    pgl29Affine_maps_five c u hu a b x y h⟩

/-- Once a normalized five-set contains the harmonic fourth point `2`, its
remaining point always lies in the orbit-180 normal form.  This is the harmonic
half of the normalized-pair classification. -/
theorem PGL29Natural_normalized_harmonic_five_normalForm (b : F9)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hb2 : b ≠ 2) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      Finset.map g.toEmbedding
        {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
          pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some 2),
          pgl29LineEquivFin10 (some b)} = pgl29Orbit180FiveSource := by
  have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  rcases pgl29_F9_nine_forms b with h | h | h | h | h | h | h | h | h
  · exact (hb0 h).elim
  · exact (hb1 h).elim
  · exact (hb2 h).elim
  all_goals subst b
  · apply pgl29_affine_five_nf 0 (-pgl29Omega)
      (neg_ne_zero.mpr pgl29Omega_ne_zero) 2 pgl29Omega
      pgl29Omega (-pgl29Omega)
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    ring_nf
    rw [pgl29Omega_sq]
    have htwo : (2 : F9) = -1 := by linear_combination hc
    have hfour : (4 : F9) = 1 := by linear_combination hc
    simp [hc, htwo, hfour, or_assoc, or_comm, or_left_comm]
  · apply pgl29_affine_five_nf 0 pgl29Omega pgl29Omega_ne_zero
      2 (-pgl29Omega) pgl29Omega (-pgl29Omega)
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    ring_nf
    rw [pgl29Omega_sq]
    have htwo : (2 : F9) = -1 := by linear_combination hc
    have hfour : (4 : F9) = 1 := by linear_combination hc
    simp [hc, htwo, hfour, or_assoc, or_comm, or_left_comm]
  · apply pgl29_affine_five_nf 2 (-pgl29Omega)
      (neg_ne_zero.mpr pgl29Omega_ne_zero) 2 (1 + pgl29Omega)
      pgl29Omega (-pgl29Omega)
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    ring_nf
    rw [pgl29Omega_sq]
    have htwo : (2 : F9) = -1 := by linear_combination hc
    have hfour : (4 : F9) = 1 := by linear_combination hc
    simp [hc, htwo, hfour, or_assoc, or_comm, or_left_comm]
  · apply pgl29_affine_five_nf 2 pgl29Omega pgl29Omega_ne_zero
      2 (1 - pgl29Omega) pgl29Omega (-pgl29Omega)
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    ring_nf
    rw [pgl29Omega_sq]
    have htwo : (2 : F9) = -1 := by linear_combination hc
    have hfour : (4 : F9) = 1 := by linear_combination hc
    simp [hc, htwo, hfour, or_assoc, or_comm, or_left_comm]
  · apply pgl29_affine_five_nf 1 (-pgl29Omega)
      (neg_ne_zero.mpr pgl29Omega_ne_zero) 2 (-1 + pgl29Omega)
      pgl29Omega (-pgl29Omega)
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    ring_nf
    rw [pgl29Omega_sq]
    have htwo : (2 : F9) = -1 := by linear_combination hc
    have hfour : (4 : F9) = 1 := by linear_combination hc
    simp [hc, htwo, hfour, or_assoc, or_comm, or_left_comm]
  · apply pgl29_affine_five_nf 1 pgl29Omega pgl29Omega_ne_zero
      2 (-1 - pgl29Omega) pgl29Omega (-pgl29Omega)
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    ring_nf
    rw [pgl29Omega_sq]
    have htwo : (2 : F9) = -1 := by linear_combination hc
    have hfour : (4 : F9) = 1 := by linear_combination hc
    simp [hc, htwo, hfour, or_assoc, or_comm, or_left_comm]


private abbrev PGL29GenericFiveResult (a b : F9) :=
  (∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
    Finset.map g.toEmbedding
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a),
        pgl29LineEquivFin10 (some b)} = pgl29Orbit180FiveSource) ∨
  (∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
    Finset.map g.toEmbedding
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a),
        pgl29LineEquivFin10 (some b)} = pgl29Orbit72FiveSource)

private theorem pgl29_generic_pair_swap {a b : F9}
    (h : PGL29GenericFiveResult a b) : PGL29GenericFiveResult b a := by
  rcases h with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
  · left; refine ⟨g, hg, ?_⟩
    rw [← he]
    congr 1
    ext z
    simp [or_assoc, or_comm, or_left_comm]
  · right; refine ⟨g, hg, ?_⟩
    rw [← he]
    congr 1
    ext z
    simp [or_assoc, or_comm, or_left_comm]

macro "pgl29_affine180" c:term "," u:term "," hu:term : tactic =>
  `(tactic|
    (left
     apply pgl29_affine_five_nf $c $u $hu _ _ _ _
     ext z
     simp only [Finset.mem_insert, Finset.mem_singleton]
     ring_nf
     try rw [pgl29Omega_sq]
     have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
     have htwo : (2 : F9) = -1 := by linear_combination hc
     have hfour : (4 : F9) = 1 := by linear_combination hc
     have hneg_two : (-2 : F9) = 1 := by rw [htwo]; ring
     have hneg_one_add : (-1 : F9) + -1 = 1 := by
       calc _ = -2 := by ring
            _ = 1 := hneg_two
     have htwo_mul (x : F9) : 2 * x = -x := by rw [htwo]; ring
     have hmul_two (x : F9) : x * 2 = -x := by rw [htwo]; ring
     simp [hc, htwo, hfour, hneg_two, hneg_one_add, htwo_mul, hmul_two,
       sub_eq_add_neg, add_assoc, add_comm, add_left_comm,
       or_assoc, or_comm, or_left_comm]))

macro "pgl29_affine72" c:term "," u:term "," hu:term : tactic =>
  `(tactic|
    (right
     apply pgl29_affine_five_nf $c $u $hu _ _ _ _
     ext z
     simp only [Finset.mem_insert, Finset.mem_singleton]
     ring_nf
     try rw [pgl29Omega_sq]
     have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
     have htwo : (2 : F9) = -1 := by linear_combination hc
     have hfour : (4 : F9) = 1 := by linear_combination hc
     have hneg_two : (-2 : F9) = 1 := by rw [htwo]; ring
     have hneg_one_add : (-1 : F9) + -1 = 1 := by
       calc _ = -2 := by ring
            _ = 1 := hneg_two
     have htwo_mul (x : F9) : 2 * x = -x := by rw [htwo]; ring
     have hmul_two (x : F9) : x * 2 = -x := by rw [htwo]; ring
     simp [hc, htwo, hfour, hneg_two, hneg_one_add, htwo_mul, hmul_two,
       sub_eq_add_neg, add_assoc, add_comm, add_left_comm,
       or_assoc, or_comm, or_left_comm]))

private theorem pgl29_pair_w_negw :
    PGL29GenericFiveResult pgl29Omega (-pgl29Omega) := by
  left
  refine ⟨1, PGL29Natural.one_mem, ?_⟩
  simp [pgl29Orbit180FiveSource, or_assoc, or_comm, or_left_comm]

private theorem pgl29_pair_w_one_sub_w :
    PGL29GenericFiveResult pgl29Omega (1 - pgl29Omega) := by
  right
  refine ⟨1, PGL29Natural.one_mem, ?_⟩
  simp [pgl29Orbit72FiveSource, or_assoc, or_comm, or_left_comm]

private theorem pgl29_pair_w_neg_one_add_w :
    PGL29GenericFiveResult pgl29Omega (-1 + pgl29Omega) := by
  pgl29_affine72 (1 - pgl29Omega), (1 - pgl29Omega),
    (sub_ne_zero.mpr pgl29Omega_ne_one.symm)

private theorem pgl29_pair_w_neg_one_sub_w :
    PGL29GenericFiveResult pgl29Omega (-1 - pgl29Omega) := by
  pgl29_affine180 (1 + pgl29Omega), (-1 + pgl29Omega), (by
    intro h; apply pgl29Omega_ne_one; linear_combination h)

private theorem pgl29_result_of_map {a b c d : F9}
    (k : Equiv.Perm (Fin 10)) (hk : k ∈ PGL29Natural)
    (hmap : Finset.map k.toEmbedding
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a),
        pgl29LineEquivFin10 (some b)} =
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some c),
        pgl29LineEquivFin10 (some d)})
    (h : PGL29GenericFiveResult c d) : PGL29GenericFiveResult a b := by
  rcases h with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
  · left
    refine ⟨g * k, PGL29Natural.mul_mem hg hk, ?_⟩
    calc
      Finset.map (g * k).toEmbedding _ =
          Finset.map g.toEmbedding (Finset.map k.toEmbedding _) := by
        rw [Finset.map_map]
        congr 1
      _ = _ := by rw [hmap, he]
  · right
    refine ⟨g * k, PGL29Natural.mul_mem hg hk, ?_⟩
    calc
      Finset.map (g * k).toEmbedding _ =
          Finset.map g.toEmbedding (Finset.map k.toEmbedding _) := by
        rw [Finset.map_map]
        congr 1
      _ = _ := by rw [hmap, he]

private theorem pgl29_pair_negw_one_add_w :
    PGL29GenericFiveResult (-pgl29Omega) (1 + pgl29Omega) := by
  pgl29_affine72 pgl29Omega, (-1 - pgl29Omega),
    (sub_ne_zero.mpr pgl29Omega_ne_neg_one.symm)

private theorem pgl29_pair_negw_neg_one_add_w :
    PGL29GenericFiveResult (-pgl29Omega) (-1 + pgl29Omega) := by
  pgl29_affine180 (1 - pgl29Omega), (-1 - pgl29Omega),
    (sub_ne_zero.mpr pgl29Omega_ne_neg_one.symm)

private theorem pgl29_pair_negw_neg_one_sub_w :
    PGL29GenericFiveResult (-pgl29Omega) (-1 - pgl29Omega) := by
  pgl29_affine72 0, pgl29Omega, pgl29Omega_ne_zero

private theorem pgl29_pair_one_add_w_one_sub_w :
    PGL29GenericFiveResult (1 + pgl29Omega) (1 - pgl29Omega) := by
  pgl29_affine180 (-1), (-1), (by norm_num)

private theorem pgl29_pair_one_add_w_neg_one_add_w :
    PGL29GenericFiveResult (1 + pgl29Omega) (-1 + pgl29Omega) := by
  pgl29_affine72 (-1), (-pgl29Omega), (neg_ne_zero.mpr pgl29Omega_ne_zero)

private theorem pgl29_pair_one_add_w_neg_one_sub_w :
    PGL29GenericFiveResult (1 + pgl29Omega) (-1 - pgl29Omega) := by
  pgl29_affine180 (1 + pgl29Omega), (1 + pgl29Omega), (by
    intro h; apply pgl29Omega_ne_neg_one; linear_combination h)

private theorem pgl29_pair_one_sub_w_neg_one_add_w :
    PGL29GenericFiveResult (1 - pgl29Omega) (-1 + pgl29Omega) := by
  pgl29_affine180 (1 - pgl29Omega), (1 - pgl29Omega),
    (sub_ne_zero.mpr pgl29Omega_ne_one.symm)

private theorem pgl29_pair_one_sub_w_neg_one_sub_w :
    PGL29GenericFiveResult (1 - pgl29Omega) (-1 - pgl29Omega) := by
  pgl29_affine72 0, (1 - pgl29Omega),
    (sub_ne_zero.mpr pgl29Omega_ne_one.symm)

private theorem pgl29_pair_w_one_add_w :
    PGL29GenericFiveResult pgl29Omega (1 + pgl29Omega) := by
  have hk : pgl29InvOneMinus ∈ PGL29Natural := by
    simpa [pgl29InvOneMinus, pgl29Relabel_trans] using
      PGL29Natural.mul_mem PGL29Natural_inversion_mem
      (PGL29Natural.mul_mem (PGL29Natural_translation_mem 1)
        (PGL29Natural_dilation_mem (-1)))
  have hwval : pgl29InvOneMinus (pgl29LineEquivFin10 (some pgl29Omega)) =
      pgl29LineEquivFin10 (some (-1 - pgl29Omega)) := by
    simp only [pgl29InvOneMinus, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Dilation, pgl29Translation,
      Equiv.optionCongr_apply, Option.map_some, Equiv.coe_fn_mk]
    change pgl29LineEquivFin10
      (pgl29Inversion (some ((-1 : F9) * pgl29Omega + 1))) = _
    have harg : (-1 : F9) * pgl29Omega + 1 = 1 - pgl29Omega := by ring
    rw [harg, pgl29Inversion_some (1 - pgl29Omega)
      (sub_ne_zero.mpr pgl29Omega_ne_one.symm)]
    apply congrArg pgl29LineEquivFin10
    apply congrArg some
    apply (mul_left_cancel₀ (sub_ne_zero.mpr pgl29Omega_ne_one.symm))
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr pgl29Omega_ne_one.symm)]
    rw [show (1 - pgl29Omega) * (-1 - pgl29Omega) = 1 by
      rw [show (1 - pgl29Omega) * (-1 - pgl29Omega) =
        -1 + pgl29Omega ^ 2 by ring, pgl29Omega_sq]
      have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
      have htwo : (2 : F9) = -1 := by linear_combination hc
      rw [show (-1 : F9) + -1 = -2 by ring, htwo]
      ring]
  apply pgl29_result_of_map pgl29InvOneMinus hk _
    pgl29_pair_w_neg_one_sub_w
  rw [show ({pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
      pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some pgl29Omega),
      pgl29LineEquivFin10 (some (1 + pgl29Omega))} : Finset (Fin 10)) =
      insert (pgl29LineEquivFin10 (some pgl29Omega))
        {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
          pgl29LineEquivFin10 (some 1),
          pgl29LineEquivFin10 (some (1 + pgl29Omega))} by
        ext z; simp [or_assoc, or_comm, or_left_comm]]
  rw [Finset.map_insert, pgl29InvOneMinus_maps_generic]
  change insert (pgl29InvOneMinus (pgl29LineEquivFin10 (some pgl29Omega)))
    PGL29GenericFour = _
  rw [hwval]
  ext z
  simp [PGL29GenericFour, or_assoc, or_comm, or_left_comm]

private theorem pgl29_pair_negw_one_sub_w :
    PGL29GenericFiveResult (-pgl29Omega) (1 - pgl29Omega) := by
  have hk : pgl29OneMinus ∈ PGL29Natural := by
    simpa [pgl29OneMinus, pgl29Relabel_trans] using
      PGL29Natural.mul_mem (PGL29Natural_translation_mem 1)
        (PGL29Natural_dilation_mem (-1))
  apply pgl29_result_of_map pgl29OneMinus hk _
    (pgl29_generic_pair_swap pgl29_pair_w_one_add_w)
  rw [Finset.map_insert, Finset.map_insert, Finset.map_insert,
    Finset.map_insert, Finset.map_singleton]
  change ({pgl29OneMinus (pgl29LineEquivFin10 none),
    pgl29OneMinus (pgl29LineEquivFin10 (some 0)),
    pgl29OneMinus (pgl29LineEquivFin10 (some 1)),
    pgl29OneMinus (pgl29LineEquivFin10 (some (-pgl29Omega))),
    pgl29OneMinus (pgl29LineEquivFin10 (some (1 - pgl29Omega)))} :
      Finset (Fin 10)) = _
  simp only [pgl29OneMinus, pgl29Relabel, Equiv.trans_apply,
    Equiv.symm_apply_apply, pgl29Dilation, pgl29Translation,
    Equiv.optionCongr_apply, Option.map_none, Option.map_some, Equiv.coe_fn_mk]
  change ({pgl29LineEquivFin10 none,
    pgl29LineEquivFin10 (some ((-1 : F9) * 0 + 1)),
    pgl29LineEquivFin10 (some ((-1 : F9) * 1 + 1)),
    pgl29LineEquivFin10 (some ((-1 : F9) * (-pgl29Omega) + 1)),
    pgl29LineEquivFin10 (some ((-1 : F9) * (1 - pgl29Omega) + 1))} :
      Finset (Fin 10)) = _
  rw [show (-1 : F9) * 0 + 1 = 1 by ring,
    show (-1 : F9) * 1 + 1 = 0 by ring,
    show (-1 : F9) * (-pgl29Omega) + 1 = 1 + pgl29Omega by ring,
    show (-1 : F9) * (1 - pgl29Omega) + 1 = pgl29Omega by ring]
  ext z
  simp [or_assoc, or_comm, or_left_comm]

set_option maxHeartbeats 800000 in
private theorem pgl29_pair_neg_one_add_w_neg_one_sub_w :
    PGL29GenericFiveResult (-1 + pgl29Omega) (-1 - pgl29Omega) := by
  have hk : pgl29Ratio ∈ PGL29Natural := by
    simpa [pgl29Ratio, pgl29Relabel_trans] using PGL29Natural.mul_mem
      (PGL29Natural.mul_mem (PGL29Natural_translation_mem 1)
        PGL29Natural_inversion_mem)
      (PGL29Natural_translation_mem (-1))
  have hval : pgl29Ratio (pgl29LineEquivFin10 (some (-1 - pgl29Omega))) =
      pgl29LineEquivFin10 (some (-pgl29Omega)) := by
    simp only [pgl29Ratio, pgl29Relabel, Equiv.trans_apply,
      Equiv.symm_apply_apply, pgl29Translation, Equiv.optionCongr_apply,
      Option.map_some]
    have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
    have harg : (-1 - pgl29Omega : F9) + -1 = 1 - pgl29Omega := by
      have htwo : (2 : F9) = -1 := by linear_combination hc
      rw [show (-1 - pgl29Omega : F9) + -1 = -2 - pgl29Omega by ring,
        htwo]
      ring
    rw [show (Equiv.addRight (-1)) (-1 - pgl29Omega) =
      1 - pgl29Omega by exact harg]
    rw [pgl29Inversion_some (1 - pgl29Omega)
      (sub_ne_zero.mpr pgl29Omega_ne_one.symm)]
    apply congrArg pgl29LineEquivFin10
    apply congrArg some
    change (1 - pgl29Omega)⁻¹ + 1 = -pgl29Omega
    have hinv : (1 - pgl29Omega)⁻¹ = -1 - pgl29Omega := by
      apply (mul_left_cancel₀ (sub_ne_zero.mpr pgl29Omega_ne_one.symm))
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr pgl29Omega_ne_one.symm)]
      rw [show (1 - pgl29Omega) * (-1 - pgl29Omega) =
        -1 + pgl29Omega ^ 2 by ring, pgl29Omega_sq]
      have htwo : (2 : F9) = -1 := by linear_combination hc
      rw [show (-1 : F9) + -1 = -2 by ring, htwo]
      ring
    rw [hinv]
    ring
  apply pgl29_result_of_map pgl29Ratio hk _ pgl29_pair_w_negw
  rw [show ({pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
      pgl29LineEquivFin10 (some 1),
      pgl29LineEquivFin10 (some (-1 + pgl29Omega)),
      pgl29LineEquivFin10 (some (-1 - pgl29Omega))} : Finset (Fin 10)) =
      insert (pgl29LineEquivFin10 (some (-1 - pgl29Omega)))
        {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
          pgl29LineEquivFin10 (some 1),
          pgl29LineEquivFin10 (some (-1 + pgl29Omega))} by
        ext z; simp [or_assoc, or_comm, or_left_comm]]
  rw [Finset.map_insert, pgl29Ratio_maps_generic]
  change insert (pgl29Ratio
    (pgl29LineEquivFin10 (some (-1 - pgl29Omega)))) PGL29GenericFour = _
  rw [hval]
  ext z
  simp [PGL29GenericFour, or_assoc, or_comm, or_left_comm]

/-- A normalized generic five-set has one of the two middle-layer normal forms.
The conclusion retains an actual `PGL(2,9)` transporter and its image equation. -/
theorem PGL29Natural_normalized_generic_five_normalForm (a b : F9)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hb2 : b ≠ 2) (hab : a ≠ b) :
    Nonempty (PGL29MiddleNormalForm
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a),
        pgl29LineEquivFin10 (some b)} pgl29Orbit180FiveSource) ∨
    Nonempty (PGL29MiddleNormalForm
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a),
        pgl29LineEquivFin10 (some b)} pgl29Orbit72FiveSource) := by
  have hresult : PGL29GenericFiveResult a b := by
    rcases pgl29_F9_nine_forms a with ha | ha | ha | ha | ha | ha | ha | ha | ha
    · exact (ha0 ha).elim
    · exact (ha1 ha).elim
    · exact (ha2 ha).elim
    · subst a
      rcases pgl29_F9_nine_forms b with h | h | h | h | h | h | h | h | h
      · exact (hb0 h).elim
      · exact (hb1 h).elim
      · exact (hb2 h).elim
      · exact (hab h.symm).elim
      · simpa [h] using pgl29_pair_w_negw
      · simpa [h] using pgl29_pair_w_one_add_w
      · simpa [h] using pgl29_pair_w_one_sub_w
      · simpa [h] using pgl29_pair_w_neg_one_add_w
      · simpa [h] using pgl29_pair_w_neg_one_sub_w
    · subst a
      rcases pgl29_F9_nine_forms b with h | h | h | h | h | h | h | h | h
      · exact (hb0 h).elim
      · exact (hb1 h).elim
      · exact (hb2 h).elim
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_w_negw
      · exact (hab h.symm).elim
      · simpa [h] using pgl29_pair_negw_one_add_w
      · simpa [h] using pgl29_pair_negw_one_sub_w
      · simpa [h] using pgl29_pair_negw_neg_one_add_w
      · simpa [h] using pgl29_pair_negw_neg_one_sub_w
    · subst a
      rcases pgl29_F9_nine_forms b with h | h | h | h | h | h | h | h | h
      · exact (hb0 h).elim
      · exact (hb1 h).elim
      · exact (hb2 h).elim
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_w_one_add_w
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_negw_one_add_w
      · exact (hab h.symm).elim
      · simpa [h] using pgl29_pair_one_add_w_one_sub_w
      · simpa [h] using pgl29_pair_one_add_w_neg_one_add_w
      · simpa [h] using pgl29_pair_one_add_w_neg_one_sub_w
    · subst a
      rcases pgl29_F9_nine_forms b with h | h | h | h | h | h | h | h | h
      · exact (hb0 h).elim
      · exact (hb1 h).elim
      · exact (hb2 h).elim
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_w_one_sub_w
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_negw_one_sub_w
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_one_add_w_one_sub_w
      · exact (hab h.symm).elim
      · simpa [h] using pgl29_pair_one_sub_w_neg_one_add_w
      · simpa [h] using pgl29_pair_one_sub_w_neg_one_sub_w
    · subst a
      rcases pgl29_F9_nine_forms b with h | h | h | h | h | h | h | h | h
      · exact (hb0 h).elim
      · exact (hb1 h).elim
      · exact (hb2 h).elim
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_w_neg_one_add_w
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_negw_neg_one_add_w
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_one_add_w_neg_one_add_w
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_one_sub_w_neg_one_add_w
      · exact (hab h.symm).elim
      · simpa [h] using pgl29_pair_neg_one_add_w_neg_one_sub_w
    · subst a
      rcases pgl29_F9_nine_forms b with h | h | h | h | h | h | h | h | h
      · exact (hb0 h).elim
      · exact (hb1 h).elim
      · exact (hb2 h).elim
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_w_neg_one_sub_w
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_negw_neg_one_sub_w
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_one_add_w_neg_one_sub_w
      · simpa [h] using pgl29_generic_pair_swap pgl29_pair_one_sub_w_neg_one_sub_w
      · simpa [h] using
          pgl29_generic_pair_swap pgl29_pair_neg_one_add_w_neg_one_sub_w
      · exact (hab h.symm).elim
  rcases hresult with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
  · exact Or.inl ⟨⟨g, hg, he⟩⟩
  · exact Or.inr ⟨⟨g, hg, he⟩⟩

/-- Every five-point source is projectively equivalent to one of the two
middle-layer five-set representatives. -/
theorem PGL29Natural_card_five_normalForm (s : Finset (Fin 10))
    (hs : s.card = 5) :
    Nonempty (PGL29MiddleNormalForm s pgl29Orbit180FiveSource) ∨
      Nonempty (PGL29MiddleNormalForm s pgl29Orbit72FiveSource) := by
  classical
  obtain ⟨t, nf, hinf, h0, h1, htcard⟩ :=
    PGL29Natural_normalizes_source_triple s (by omega)
  let base : Finset (Fin 10) :=
    {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
      pgl29LineEquivFin10 (some 1)}
  have hbase : base ⊆ t := by
    intro z hz
    simp only [base, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hbc : base.card = 3 := by simp [base]
  have hextra_card : (t \ base).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbase, htcard, hs, hbc]
  obtain ⟨q, r, hqr, hextra⟩ := Finset.card_eq_two.mp hextra_card
  have hqextra : q ∈ t \ base := by rw [hextra]; simp
  have hrextra : r ∈ t \ base := by rw [hextra]; simp [hqr]
  have hq : q ∉ base := (Finset.mem_sdiff.mp hqextra).2
  have hr : r ∉ base := (Finset.mem_sdiff.mp hrextra).2
  have ht : t = insert q (insert r base) := by
    calc
      t = (t \ base) ∪ base := (Finset.sdiff_union_of_subset hbase).symm
      _ = {q, r} ∪ base := by rw [hextra]
      _ = insert q (insert r base) := by
        ext z
        simp [or_assoc, or_comm, or_left_comm]
  let A : PGL29ProjectiveLine := pgl29LineEquivFin10.symm q
  let B : PGL29ProjectiveLine := pgl29LineEquivFin10.symm r
  obtain ⟨a, ha⟩ : ∃ a : F9, A = some a := by
    rcases hA : A with _ | a
    · exfalso
      apply hq
      simp only [base, Finset.mem_insert, Finset.mem_singleton]
      left
      have hback := pgl29LineEquivFin10.apply_symm_apply q
      calc
        q = pgl29LineEquivFin10 A := hback.symm
        _ = pgl29LineEquivFin10 none := congrArg pgl29LineEquivFin10 hA
    · exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : F9, B = some b := by
    rcases hB : B with _ | b
    · exfalso
      apply hr
      simp only [base, Finset.mem_insert, Finset.mem_singleton]
      left
      have hback := pgl29LineEquivFin10.apply_symm_apply r
      calc
        r = pgl29LineEquivFin10 B := hback.symm
        _ = pgl29LineEquivFin10 none := congrArg pgl29LineEquivFin10 hB
    · exact ⟨b, rfl⟩
  have hqeq : q = pgl29LineEquivFin10 (some a) := by
    have hback := pgl29LineEquivFin10.apply_symm_apply q
    calc
      q = pgl29LineEquivFin10 A := hback.symm
      _ = pgl29LineEquivFin10 (some a) := congrArg pgl29LineEquivFin10 ha
  have hreq : r = pgl29LineEquivFin10 (some b) := by
    have hback := pgl29LineEquivFin10.apply_symm_apply r
    calc
      r = pgl29LineEquivFin10 B := hback.symm
      _ = pgl29LineEquivFin10 (some b) := congrArg pgl29LineEquivFin10 hb
  have ha0 : a ≠ 0 := by intro e; apply hq; simp [base, hqeq, e]
  have ha1 : a ≠ 1 := by intro e; apply hq; simp [base, hqeq, e]
  have hb0 : b ≠ 0 := by intro e; apply hr; simp [base, hreq, e]
  have hb1 : b ≠ 1 := by intro e; apply hr; simp [base, hreq, e]
  have hab : a ≠ b := by
    intro e
    apply hqr
    rw [hqeq, hreq, e]
  have htnorm : t =
      {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some a),
        pgl29LineEquivFin10 (some b)} := by
    rw [ht, hqeq, hreq]
    ext z
    simp [base, or_assoc, or_comm, or_left_comm]
  by_cases ha2 : a = 2
  · subst a
    obtain ⟨g, hg, hgt⟩ := PGL29Natural_normalized_harmonic_five_normalForm
      b hb0 hb1 (fun e => hab e.symm)
    left
    refine ⟨⟨g * nf.transporter,
      PGL29Natural.mul_mem hg nf.transporter_mem, ?_⟩⟩
    calc
      Finset.map (g * nf.transporter).toEmbedding s =
          Finset.map g.toEmbedding
            (Finset.map nf.transporter.toEmbedding s) := by
        rw [Finset.map_map]
        congr 1
      _ = Finset.map g.toEmbedding t := by rw [nf.image_eq]
      _ = pgl29Orbit180FiveSource := by rw [htnorm]; exact hgt
  · by_cases hb2 : b = 2
    · subst b
      obtain ⟨g, hg, hgt⟩ := PGL29Natural_normalized_harmonic_five_normalForm
        a ha0 ha1 ha2
      left
      refine ⟨⟨g * nf.transporter,
        PGL29Natural.mul_mem hg nf.transporter_mem, ?_⟩⟩
      calc
        Finset.map (g * nf.transporter).toEmbedding s =
            Finset.map g.toEmbedding
              (Finset.map nf.transporter.toEmbedding s) := by
          rw [Finset.map_map]
          congr 1
        _ = Finset.map g.toEmbedding t := by rw [nf.image_eq]
        _ = pgl29Orbit180FiveSource := by
          rw [htnorm]
          convert hgt using 1 <;>
            ext z <;> simp [or_assoc, or_comm, or_left_comm]
    · rcases PGL29Natural_normalized_generic_five_normalForm
        a b ha0 ha1 ha2 hb0 hb1 hb2 hab with h180 | h72
      · left
        obtain ⟨g, hg, hgt⟩ := h180
        refine ⟨⟨g * nf.transporter,
          PGL29Natural.mul_mem hg nf.transporter_mem, ?_⟩⟩
        calc
          Finset.map (g * nf.transporter).toEmbedding s =
              Finset.map g.toEmbedding
                (Finset.map nf.transporter.toEmbedding s) := by
            rw [Finset.map_map]
            congr 1
          _ = Finset.map g.toEmbedding t := by rw [nf.image_eq]
          _ = pgl29Orbit180FiveSource := by rw [htnorm]; exact hgt
      · right
        obtain ⟨g, hg, hgt⟩ := h72
        refine ⟨⟨g * nf.transporter,
          PGL29Natural.mul_mem hg nf.transporter_mem, ?_⟩⟩
        calc
          Finset.map (g * nf.transporter).toEmbedding s =
              Finset.map g.toEmbedding
                (Finset.map nf.transporter.toEmbedding s) := by
            rw [Finset.map_map]
            congr 1
          _ = Finset.map g.toEmbedding t := by rw [nf.image_eq]
          _ = pgl29Orbit72FiveSource := by rw [htnorm]; exact hgt

end
end L10PGL29

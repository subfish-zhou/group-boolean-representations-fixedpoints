import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Final
import PermGroupBoolean.Q2nono.StructuralTransport_Conjugate
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BooleanQ2
open BooleanQ2.DanusIntransitive

variable {m : Nat}

/-! ## The structural classification of groups of order six -/

private theorem factorization_six :
    (6 : Nat).factorization = Finsupp.single 2 1 + Finsupp.single 3 1 := by
  rw [show 6 = 2 ^ 1 * 3 ^ 1 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]

/-- A group of order six is cyclic or dihedral of order six.  The proof below
is the usual Sylow/normal-form proof: the Sylow-three subgroup is unique, an
involution supplies the other coset, and conjugation is either the identity or
inversion. -/
theorem cyclic_or_mulEquiv_dihedralThree
    (H : Type*) [Group H] [Fintype H] (hH : Nat.card H = 6) :
    IsCyclic H ∨ Nonempty (H ≃* DihedralGroup 3) := by
  classical
  let P : Sylow 3 H := default
  have hPcard : Nat.card P = 3 := by
    rw [Sylow.card_eq_multiplicity, hH]
    rw [factorization_six]
    norm_num
  have hPindex : (P : Subgroup H).index = 2 := by
    have hm := Subgroup.index_mul_card (P : Subgroup H)
    rw [hPcard, hH] at hm
    omega
  have hSylowCard : Nat.card (Sylow 3 H) = 1 := by
    have hdvd := P.card_dvd_index
    rw [hPindex] at hdvd
    have hmod := card_sylow_modEq_one 3 H
    change Nat.card (Sylow 3 H) % 3 = 1 % 3 at hmod
    have hpos : 0 < Nat.card (Sylow 3 H) := Nat.card_pos
    have hle : Nat.card (Sylow 3 H) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  letI : Subsingleton (Sylow 3 H) :=
    (Nat.card_eq_one_iff_unique.mp hSylowCard).1
  letI : (P : Subgroup H).Normal := Sylow.normal_of_subsingleton P
  have hPcyc : IsCyclic P := isCyclic_of_prime_card hPcard
  letI : IsCyclic P := hPcyc
  obtain ⟨aP, haP⟩ := IsCyclic.exists_generator (α := P)
  let a : H := aP
  have ha_order : orderOf a = 3 := by
    change orderOf (aP : H) = 3
    rw [Subgroup.orderOf_coe aP, orderOf_eq_card_of_forall_mem_zpowers haP, hPcard]
  have hdvd2 : 2 ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, hH]
    norm_num
  obtain ⟨t, ht_order⟩ := exists_prime_orderOf_dvd_card 2 hdvd2
  have ht_sq : t ^ 2 = 1 := (orderOf_dvd_iff_pow_eq_one.mp (by simp [ht_order]))
  have ht_inv : t⁻¹ = t := by
    have htt : t * t = 1 := by simpa [sq] using ht_sq
    calc t⁻¹ = t⁻¹ * (t * t) := by rw [htt, mul_one]
         _ = t := by group
  have ht_not_mem : t ∉ (P : Subgroup H) := by
    intro htP
    let tP : P := ⟨t, htP⟩
    have hdvd : orderOf tP ∣ Nat.card P := orderOf_dvd_natCard tP
    have htPorder : orderOf tP = 2 := by
      rw [← Subgroup.orderOf_coe tP]
      exact ht_order
    rw [htPorder, hPcard] at hdvd
    norm_num at hdvd
  let nf : P ⊕ P → H
    | Sum.inl p => p
    | Sum.inr p => p * t
  have hnf_inj : Function.Injective nf := by
    rintro (p | p) (q | q) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exfalso
      change (p : H) = (q : H) * t at heq
      apply ht_not_mem
      have : t = (q : H)⁻¹ * p := by
        calc t = (q : H)⁻¹ * ((q : H) * t) := by group
             _ = (q : H)⁻¹ * p := by rw [heq.symm]
      rw [this]
      exact (P : Subgroup H).mul_mem ((P : Subgroup H).inv_mem q.2) p.2
    · exfalso
      change (p : H) * t = (q : H) at heq
      apply ht_not_mem
      have : t = (p : H)⁻¹ * q := by
        calc t = (p : H)⁻¹ * ((p : H) * t) := by group
             _ = (p : H)⁻¹ * q := by rw [heq]
      rw [this]
      exact (P : Subgroup H).mul_mem ((P : Subgroup H).inv_mem p.2) q.2
    · exact congrArg Sum.inr (Subtype.ext (mul_right_cancel heq))
  have hnf_bij : Function.Bijective nf := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hnf_inj, ?_⟩
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hPcard, hH]
  have hconj_mem : t * a * t⁻¹ ∈ (P : Subgroup H) :=
    Subgroup.Normal.conj_mem inferInstance a aP.2 t
  let cP : P := ⟨t * a * t⁻¹, hconj_mem⟩
  have hconj_cases : t * a * t⁻¹ = a ∨ t * a * t⁻¹ = a⁻¹ := by
    have ha_ne : aP ≠ 1 := by
      intro h
      have hone : orderOf a = 1 := orderOf_eq_one_iff.mpr (congrArg Subtype.val h)
      omega
    have ha_inv_ne_one : aP⁻¹ ≠ 1 := by simpa using ha_ne
    have ha_ne_inv : aP ≠ aP⁻¹ := by
      intro h
      have ha_sq : a ^ 2 = 1 := by
        have hh : a = a⁻¹ := congrArg Subtype.val h
        calc a ^ 2 = a * a := by rw [sq]
             _ = a⁻¹ * a := congrArg (fun x => x * a) hh
             _ = 1 := inv_mul_cancel a
      have hdvd : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one ha_sq
      rw [ha_order] at hdvd
      norm_num at hdvd
    have hall : ({1, aP, aP⁻¹} : Finset P) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_pair ha_ne_inv]
        simpa [Nat.card_eq_fintype_card] using hPcard.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ha_ne.symm, ha_inv_ne_one.symm⟩
    have hc : cP = 1 ∨ cP = aP ∨ cP = aP⁻¹ := by
      have hm : cP ∈ ({1, aP, aP⁻¹} : Finset P) := by rw [hall]; simp
      simpa [eq_comm] using hm
    rcases hc with hc | hc | hc
    · exfalso
      have ha_one : a = 1 := by
        calc a = t⁻¹ * (t * a * t⁻¹) * t := by group
             _ = 1 := by simp [show t * a * t⁻¹ = 1 from congrArg Subtype.val hc]
      have hone := orderOf_eq_one_iff.mpr ha_one
      omega
    · left; exact congrArg Subtype.val hc
    · right; exact congrArg Subtype.val hc
  rcases hconj_cases with htriv | hinv
  · left
    have hcomm : Commute a t := by
      have hta : t * a = a * t := by
        calc t * a = (t * a * t⁻¹) * t := by group
             _ = a * t := by rw [htriv]
      exact hta.symm
    have ha_cube : a ^ 3 = 1 := by simpa [ha_order] using pow_orderOf_eq_one a
    have ha_mem : a ∈ Subgroup.zpowers (a * t) := by
      have hpow : (a * t) ^ 4 = a := by
        rw [hcomm.mul_pow]
        have ha4 : a ^ 4 = a := by
          calc a ^ 4 = a ^ 3 * a := by group
               _ = a := by rw [ha_cube, one_mul]
        have ht4 : t ^ 4 = 1 := by
          calc t ^ 4 = (t ^ 2) ^ 2 := by group
               _ = 1 := by rw [ht_sq, one_pow]
        rw [ha4, ht4, mul_one]
      have hm := Subgroup.npow_mem_zpowers (a * t) 4
      rw [hpow] at hm
      exact hm
    have ht_mem : t ∈ Subgroup.zpowers (a * t) := by
      have hpow : (a * t) ^ 3 = t := by
        rw [hcomm.mul_pow, ha_cube, one_mul]
        calc t ^ 3 = t ^ 2 * t := by group
             _ = t := by rw [ht_sq, one_mul]
      have hm := Subgroup.npow_mem_zpowers (a * t) 3
      rw [hpow] at hm
      exact hm
    refine ⟨a * t, ?_⟩
    intro x
    obtain ⟨u, rfl⟩ := hnf_bij.2 x
    cases u with
    | inl p =>
        exact (Subgroup.zpowers_le_of_mem ha_mem) (by
          obtain ⟨k, hk⟩ := haP p
          exact ⟨k, congrArg Subtype.val hk⟩)
    | inr p =>
        exact (Subgroup.zpowers (a * t)).mul_mem
          ((Subgroup.zpowers_le_of_mem ha_mem) (by
            obtain ⟨k, hk⟩ := haP p
            exact ⟨k, congrArg Subtype.val hk⟩)) ht_mem
  · right
    -- The nontrivial action gives the dihedral multiplication table.
    let R := Multiplicative (ZMod 3)
    let r1 : R := Multiplicative.ofAdd 1
    have hr1gen : ∀ x : R, x ∈ Subgroup.zpowers r1 := by
      intro x
      refine ⟨((Multiplicative.toAdd x).val : ℤ), ?_⟩
      change Multiplicative.ofAdd
        (((Multiplicative.toAdd x).cast : ℤ) • (1 : ZMod 3)) = x
      apply Multiplicative.toAdd.injective
      simpa using ZMod.intCast_zmod_cast (Multiplicative.toAdd x)
    have hr1order : orderOf r1 = 3 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hr1gen]
      simp [R]
    have haP_order : orderOf aP = 3 := by
      rw [← Subgroup.orderOf_coe aP]
      exact ha_order
    let eP : R ≃* P := mulEquivOfOrderOfEq hr1gen haP (hr1order.trans haP_order.symm)
    have eP_r1 : eP r1 = aP := mulEquivOfOrderOfEq_apply_gen hr1gen haP _
    let ρ : ZMod 3 → H := fun i => (eP (Multiplicative.ofAdd i) : P)
    have ρ_zero : ρ 0 = 1 := by simp [ρ]
    have ρ_add (i j : ZMod 3) : ρ (i + j) = ρ i * ρ j := by
      simpa [ρ] using congrArg Subtype.val (map_mul eP (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
    have ρ_neg (i : ZMod 3) : ρ (-i) = (ρ i)⁻¹ := by
      simpa [ρ] using congrArg Subtype.val (map_inv eP (Multiplicative.ofAdd i))
    have ρ_one : ρ 1 = a := by simpa [ρ, r1, a] using congrArg Subtype.val eP_r1
    let conjHom : R →* P :=
      { toFun := fun x => ⟨t * (eP x : H) * t⁻¹,
          Subgroup.Normal.conj_mem inferInstance (eP x : H) (eP x).2 t⟩
        map_one' := by simp
        map_mul' := by intro x y; apply Subtype.ext; simp [mul_assoc] }
    let invHom : R →* P := eP.toMonoidHom.comp
      { toFun := fun x : R => x⁻¹
        map_one' := inv_one
        map_mul' := by
          intro x y
          exact mul_inv_rev x y |>.trans (mul_comm _ _) }
    have hhom : conjHom = invHom :=
      (MonoidHom.eq_iff_eq_on_generator hr1gen conjHom invHom).2 (by
        apply Subtype.ext
        simp only [conjHom, invHom, MonoidHom.coe_mk, OneHom.coe_mk,
          MonoidHom.comp_apply]
        have heval : (eP r1 : H) = a := by
          simpa [a] using congrArg Subtype.val eP_r1
        rw [map_inv]
        change t * (eP r1 : H) * t⁻¹ = (eP r1 : H)⁻¹
        rw [heval]
        exact hinv)
    have hconj (i : ZMod 3) : t * ρ i * t⁻¹ = ρ (-i) := by
      have := congrArg (fun f : R →* P => (f (Multiplicative.ofAdd i) : H)) hhom
      simpa [conjHom, invHom, ρ] using this
    let f : DihedralGroup 3 →* H :=
      { toFun := fun x => match x with
          | DihedralGroup.r i => ρ i
          | DihedralGroup.sr i => t * ρ i
        map_one' := ρ_zero
        map_mul' := by
          rintro (i | i) (j | j)
          · simp only [DihedralGroup.r_mul_r]
            exact ρ_add i j
          · simp only [DihedralGroup.r_mul_sr]
            calc t * ρ (j - i) = t * (ρ (-i) * ρ j) := by
                   rw [← ρ_add]
                   simp [sub_eq_add_neg, add_comm]
                 _ = ρ i * (t * ρ j) := by
                   rw [← hconj i, ht_inv]
                   have htt : t * t = 1 := by simpa [sq] using ht_sq
                   calc t * (t * ρ i * t * ρ j) =
                         (t * t) * ρ i * t * ρ j := by group
                        _ = ρ i * (t * ρ j) := by rw [htt, one_mul]; group
          · simp only [DihedralGroup.sr_mul_r]
            rw [ρ_add, mul_assoc]
          · simp only [DihedralGroup.sr_mul_sr]
            calc ρ (j - i) = ρ (-i) * ρ j := by
                   rw [← ρ_add]
                   simp [sub_eq_add_neg, add_comm]
                 _ = (t * ρ i) * (t * ρ j) := by
                   rw [← hconj i, ht_inv]
                   group }
    have hf_surj : Function.Surjective f := by
      intro x
      obtain ⟨u, rfl⟩ := hnf_bij.2 x
      cases u with
      | inl p =>
          obtain ⟨i, hi⟩ := eP.surjective p
          exact ⟨DihedralGroup.r (Multiplicative.toAdd i), by
            change ρ (Multiplicative.toAdd i) = (p : H)
            simpa [ρ] using congrArg Subtype.val hi⟩
      | inr p =>
          obtain ⟨i, hi⟩ := eP.surjective p
          refine ⟨DihedralGroup.sr (-(Multiplicative.toAdd i)), ?_⟩
          simp only [f, MonoidHom.coe_mk, OneHom.coe_mk]
          calc t * ρ (-(Multiplicative.toAdd i)) =
                (t * ρ (-(Multiplicative.toAdd i)) * t⁻¹) * t := by group
               _ = ρ (Multiplicative.toAdd i) * t := by rw [hconj]; simp
               _ = (p : H) * t := by simp [ρ, hi]
    have hf_bij : Function.Bijective f := by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨hf_surj, ?_⟩
      rw [DihedralGroup.card]
      simpa [Nat.card_eq_fintype_card] using hH.symm
    exact ⟨(MulEquiv.ofBijective f hf_bij).symm⟩

/-- Closed classification in the form used by the regular-action dispatcher:
every group of order six is isomorphic to `C₆` or to `D₆ ≃ S₃`. -/
theorem mulEquiv_cyclicSix_or_dihedralThree
    (H : Type*) [Group H] [Fintype H] (hH : Nat.card H = 6) :
    Nonempty (H ≃* Multiplicative (ZMod 6)) ∨
      Nonempty (H ≃* DihedralGroup 3) := by
  classical
  rcases cyclic_or_mulEquiv_dihedralThree H hH with hcyc | hdih
  · left
    letI : IsCyclic H := hcyc
    obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := H)
    let R := Multiplicative (ZMod 6)
    let r1 : R := Multiplicative.ofAdd 1
    have hr1 : ∀ x : R, x ∈ Subgroup.zpowers r1 := by
      intro x
      refine ⟨((Multiplicative.toAdd x).val : ℤ), ?_⟩
      change Multiplicative.ofAdd
        (((Multiplicative.toAdd x).cast : ℤ) • (1 : ZMod 6)) = x
      apply Multiplicative.toAdd.injective
      simpa using ZMod.intCast_zmod_cast (Multiplicative.toAdd x)
    have hrOrder : orderOf r1 = 6 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hr1]
      simp [R]
    have haOrder : orderOf a = 6 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers ha, hH]
    exact ⟨(mulEquivOfOrderOfEq hr1 ha (hrOrder.trans haOrder.symm)).symm⟩
  · exact Or.inr hdih

/-- Evaluation at a point identifies a regular permutation group with its
coordinate set.  Regularity is expressed structurally as transitivity together
with equality of the group order and the degree. -/
noncomputable def regularEvaluationEquiv
    (G : Subgroup (Equiv.Perm (Fin m))) (i : Fin m)
    (htrans : ∀ j : Fin m, ∃ g : G, g.1 i = j)
    (hcard : Nat.card G = m) : G ≃ Fin m := by
  classical
  let f : G → Fin m := fun g => g.1 i
  apply Equiv.ofBijective f
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨htrans, by simpa [Nat.card_eq_fintype_card] using hcard⟩

@[simp] theorem regularEvaluationEquiv_apply
    (G : Subgroup (Equiv.Perm (Fin m))) (i : Fin m)
    (htrans : ∀ j : Fin m, ∃ g : G, g.1 i = j)
    (hcard : Nat.card G = m) (g : G) :
    regularEvaluationEquiv G i htrans hcard g = g.1 i := rfl

/-- Isomorphic regular permutation actions are permutation-conjugate.  This is
an explicit semantic transport theorem: the conjugator sends `h • i` to
`e(h) • j`. -/
theorem regular_subgroups_conjugate_of_mulEquiv
    (G H : Subgroup (Equiv.Perm (Fin m)))
    (i j : Fin m)
    (hGtrans : ∀ x : Fin m, ∃ g : G, g.1 i = x)
    (hHtrans : ∀ x : Fin m, ∃ h : H, h.1 j = x)
    (hGcard : Nat.card G = m) (hHcard : Nat.card H = m)
    (e : H ≃* G) :
    ∃ σ : Equiv.Perm (Fin m),
      G = H.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin m))) :
        Equiv.Perm (Fin m) →* Equiv.Perm (Fin m)) := by
  classical
  let oG := regularEvaluationEquiv G i hGtrans hGcard
  let oH := regularEvaluationEquiv H j hHtrans hHcard
  let σ : Equiv.Perm (Fin m) := oH.symm.trans (e.toEquiv.trans oG)
  have hintertwine (h : H) (x : Fin m) :
      σ (h.1 x) = (e h).1 (σ x) := by
    let k : H := oH.symm x
    have hx : oH k = x := oH.apply_symm_apply x
    change oG (e (oH.symm (h.1 x))) = (e h).1 (oG (e (oH.symm x)))
    have hhk : oH (h * k) = h.1 x := by
      change (h * k).1 j = h.1 x
      rw [Subgroup.coe_mul, Equiv.Perm.mul_apply]
      exact congrArg h.1 hx
    rw [← hhk, oH.symm_apply_apply]
    change (e (h * k)).1 i = (e h).1 ((e k).1 i)
    rw [map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply]
  have hconj (h : H) :
      (MulAut.conj σ : MulAut (Equiv.Perm (Fin m))) h.1 = (e h).1 := by
    apply Equiv.ext
    intro x
    change σ (h.1 (σ⁻¹ x)) = (e h).1 x
    rw [hintertwine]
    simp
  refine ⟨σ, ?_⟩
  ext g
  constructor
  · intro hg
    let gG : G := ⟨g, hg⟩
    let hH : H := e.symm gG
    refine ⟨hH.1, hH.2, ?_⟩
    exact (hconj hH).trans (congrArg Subtype.val (e.apply_symm_apply gG))
  · rintro ⟨h, hh, rfl⟩
    let hH : H := ⟨h, hh⟩
    change (MulAut.conj σ : MulAut (Equiv.Perm (Fin m))) h ∈ G
    rw [hconj hH]
    exact (e hH).2

/-- Degree-six specialization of regular-action transport.  Together with
`mulEquiv_cyclicSix_or_dihedralThree`, this reduces every regular order-six
permutation subgroup to either a chosen regular `C₆` model or a chosen regular
`D₆ ≃ S₃` model, up to permutation conjugacy. -/
theorem regular_orderSix_subgroups_conjugate_of_mulEquiv
    (G H : Subgroup (Equiv.Perm (Fin 6)))
    (i j : Fin 6)
    (hGtrans : ∀ x : Fin 6, ∃ g : G, g.1 i = x)
    (hHtrans : ∀ x : Fin 6, ∃ h : H, h.1 j = x)
    (hGcard : Nat.card G = 6) (hHcard : Nat.card H = 6)
    (e : H ≃* G) :
    ∃ σ : Equiv.Perm (Fin 6),
      G = H.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin 6))) :
        Equiv.Perm (Fin 6) →* Equiv.Perm (Fin 6)) :=
  regular_subgroups_conjugate_of_mulEquiv G H i j hGtrans hHtrans
    hGcard hHcard e

/-! ## Explicit named regular models -/

open PermGroupBoolean.Q2nono.DirectN6

/-- The structural cyclic model has order six because `finRotate 6` is a full
cycle and its closure is its powers subgroup. -/
private theorem card_C_6_subgroup_structural : Nat.card C_6_subgroup = 6 := by
  rw [C_6_subgroup, C_6_rotation, ← Subgroup.zpowers_eq_closure,
    Nat.card_zpowers, (isCycle_finRotate_of_le (by norm_num : 2 ≤ 6)).orderOf,
    support_finRotate_of_le (by norm_num : 2 ≤ 6)]
  simp

/-- The named cyclic terminal is identified with the abstract cyclic group of
order six through generators and their orders, without evaluating a finite
multiplication table. -/
noncomputable def cyclicSixMulEquivNamed :
    Multiplicative (ZMod 6) ≃* C_6_subgroup := by
  let R := Multiplicative (ZMod 6)
  let r1 : R := Multiplicative.ofAdd 1
  have hr1gen : ∀ x : R, x ∈ Subgroup.zpowers r1 := by
    intro x
    refine ⟨((Multiplicative.toAdd x).val : ℤ), ?_⟩
    change Multiplicative.ofAdd
      (((Multiplicative.toAdd x).cast : ℤ) • (1 : ZMod 6)) = x
    apply Multiplicative.toAdd.injective
    simpa using ZMod.intCast_zmod_cast (Multiplicative.toAdd x)
  have hcyclic : IsCyclic C_6_subgroup :=
    (C_6_subgroup.isCyclic_iff_exists_zpowers_eq_top).2
      ⟨C_6_rotation, by
        simpa [C_6_subgroup] using Subgroup.zpowers_eq_closure C_6_rotation⟩
  letI : IsCyclic C_6_subgroup := hcyclic
  let hexists := IsCyclic.exists_generator (α := C_6_subgroup)
  let a := Classical.choose hexists
  have ha := Classical.choose_spec hexists
  have hr1order : orderOf r1 = 6 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hr1gen]
    simp [R]
  have haOrder : orderOf a = 6 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, card_C_6_subgroup_structural]
  exact mulEquivOfOrderOfEq hr1gen ha (hr1order.trans haOrder.symm)

theorem card_C_6_subgroup : Nat.card C_6_subgroup = 6 := by
  exact card_C_6_subgroup_structural

theorem C_6_subgroup_transitive_from_zero (x : Fin 6) :
    ∃ g : C_6_subgroup, g.1 0 = x := by
  have hcycle : Equiv.Perm.IsCycle C_6_rotation := by
    simpa [C_6_rotation] using isCycle_finRotate_of_le (by norm_num : 2 ≤ 6)
  have hsupport : C_6_rotation.support = Finset.univ := by
    simpa [C_6_rotation] using support_finRotate_of_le (by norm_num : 2 ≤ 6)
  obtain ⟨k, hk⟩ := hcycle.exists_pow_eq
    (by
      exact Equiv.Perm.mem_support.mp (by
        rw [hsupport]
        exact Finset.mem_univ (0 : Fin 6)))
    (by
      exact Equiv.Perm.mem_support.mp (by
        rw [hsupport]
        exact Finset.mem_univ x))
  exact ⟨⟨C_6_rotation ^ k, C_6_subgroup.pow_mem
    (Subgroup.subset_closure rfl) k⟩, hk⟩

/-! ## A structural regular `S₃` relation -/

private abbrev RegularS3 := DihedralGroup 3

private def regularS3Rotation : RegularS3 := DihedralGroup.r 1

private def regularS3Reflection : RegularS3 := DihedralGroup.sr 0

private def regularS3Pair (g : RegularS3) : Finset RegularS3 :=
  {g, g * regularS3Reflection}

private def regularS3Triple (g : RegularS3) : Finset RegularS3 :=
  {g, g * regularS3Reflection, g * regularS3Rotation}

private def regularS3Hypergraph (S : Finset RegularS3) : Prop :=
  (∃ g, S = regularS3Pair g) ∨ ∃ g, S = regularS3Triple g

private theorem regularS3_rotation_ne_one :
    regularS3Rotation ≠ 1 := by
  intro h
  change DihedralGroup.r (1 : ZMod 3) = DihedralGroup.r 0 at h
  injection h with h
  norm_num at h

private theorem regularS3_reflection_ne_one :
    regularS3Reflection ≠ 1 := by
  intro h
  change DihedralGroup.sr (0 : ZMod 3) = DihedralGroup.r 0 at h
  contradiction

private theorem regularS3_rotation_ne_reflection :
    regularS3Rotation ≠ regularS3Reflection := by
  simp [regularS3Rotation, regularS3Reflection]

private theorem regularS3_rotation_sq_ne_one :
    regularS3Rotation ^ 2 ≠ 1 := by
  intro h
  have hdvd : orderOf regularS3Rotation ∣ 2 :=
    orderOf_dvd_of_pow_eq_one h
  rw [show orderOf regularS3Rotation = 3 by
    exact DihedralGroup.orderOf_r_one] at hdvd
  norm_num at hdvd

private theorem regularS3_rotation_reflection_ne_one :
    regularS3Rotation * regularS3Reflection ≠ 1 := by
  intro h
  change DihedralGroup.sr (-(1 : ZMod 3)) = DihedralGroup.r 0 at h
  contradiction

private theorem regularS3_rotation_reflection_ne_reflection :
    regularS3Rotation * regularS3Reflection ≠ regularS3Reflection := by
  intro h
  change DihedralGroup.sr (-(1 : ZMod 3)) =
    DihedralGroup.sr 0 at h
  injection h with h
  norm_num at h

private theorem regularS3_rotation_reflection_ne_rotation :
    regularS3Rotation * regularS3Reflection ≠ regularS3Rotation := by
  intro h
  change DihedralGroup.sr (-(1 : ZMod 3)) =
    DihedralGroup.r 1 at h
  contradiction

private theorem regularS3_rotation_reflection_rotation :
    regularS3Rotation * regularS3Reflection * regularS3Rotation =
      regularS3Reflection := by
  simp [regularS3Rotation, regularS3Reflection]

private theorem regularS3_reflection_rotation_reflection :
    regularS3Reflection * regularS3Rotation * regularS3Reflection =
      regularS3Rotation ^ 2 := by
  change DihedralGroup.r (-(1 : ZMod 3)) =
    DihedralGroup.r (1 + 1)
  congr 1

private theorem regularS3_rotation_sq_mul_rotation :
    regularS3Rotation ^ 2 * regularS3Rotation = 1 := by
  change DihedralGroup.r ((1 : ZMod 3) + 1 + 1) =
    DihedralGroup.r 0
  congr 1

private theorem regularS3_rotation_sq_reflection_rotation :
    regularS3Rotation ^ 2 * regularS3Reflection * regularS3Rotation =
      regularS3Reflection * regularS3Rotation ^ 2 := by
  rw [pow_two]
  change DihedralGroup.sr (-(1 + 1 : ZMod 3) + 1) =
    DihedralGroup.sr (1 + 1)
  congr 1

private theorem regularS3_pair_card (g : RegularS3) :
    (regularS3Pair g).card = 2 := by
  have hne : g ≠ g * regularS3Reflection := by
    intro h
    apply regularS3_reflection_ne_one
    exact mul_left_cancel (h.symm.trans (mul_one g).symm)
  rw [regularS3Pair, Finset.card_insert_of_notMem]
  · simp
  · simpa using hne

private theorem regularS3_triple_card (g : RegularS3) :
    (regularS3Triple g).card = 3 := by
  have htr : g * regularS3Reflection ≠ g * regularS3Rotation :=
    mul_left_cancel_iff.not.mpr regularS3_rotation_ne_reflection.symm
  have ht : g * regularS3Reflection ≠ g := by
    intro h
    apply regularS3_reflection_ne_one
    exact mul_left_cancel (h.trans (mul_one g).symm)
  have hr : g * regularS3Rotation ≠ g := by
    intro h
    apply regularS3_rotation_ne_one
    exact mul_left_cancel (h.trans (mul_one g).symm)
  rw [regularS3Triple, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem]
  · simp
  · simpa using htr
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ht.symm, hr.symm⟩

private theorem regularS3_pair_eq_of_mem {g x : RegularS3}
    (hx : x ∈ regularS3Pair g) :
    regularS3Pair x = regularS3Pair g := by
  simp only [regularS3Pair, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rfl
  · ext y
    simp [regularS3Pair, regularS3Reflection, mul_assoc, or_comm]

private theorem regularS3_pair_unique_in_triple {g x : RegularS3}
    (hsub : regularS3Pair x ⊆ regularS3Triple g) :
    regularS3Pair x = regularS3Pair g := by
  have hx : x ∈ regularS3Triple g :=
    hsub (by simp [regularS3Pair])
  simp only [regularS3Triple, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rfl
  · exact regularS3_pair_eq_of_mem (by simp [regularS3Pair])
  · exfalso
    have hpartner :
        g * regularS3Rotation * regularS3Reflection ∈ regularS3Triple g :=
      hsub (by simp [regularS3Pair])
    simp only [regularS3Triple, Finset.mem_insert, Finset.mem_singleton] at hpartner
    rcases hpartner with hpartner | hpartner | hpartner
    · apply regularS3_rotation_reflection_ne_one
      apply mul_left_cancel (a := g)
      simpa [mul_assoc] using hpartner
    · apply regularS3_rotation_reflection_ne_reflection
      apply mul_left_cancel (a := g)
      simpa [mul_assoc] using hpartner
    · apply regularS3_rotation_reflection_ne_rotation
      apply mul_left_cancel (a := g)
      simpa [mul_assoc] using hpartner

private theorem regularS3_map_pair (p : Equiv.Perm RegularS3)
    (hp : ∀ S, regularS3Hypergraph S →
      regularS3Hypergraph (S.map p.toEmbedding)) (g : RegularS3) :
    (regularS3Pair g).map p.toEmbedding = regularS3Pair (p g) := by
  have hrel := hp (regularS3Pair g) (Or.inl ⟨g, rfl⟩)
  rcases hrel with ⟨h, hh⟩ | ⟨h, hh⟩
  · have hmem : p g ∈ regularS3Pair h := by
      rw [← hh]
      simp [regularS3Pair]
    calc
      (regularS3Pair g).map p.toEmbedding = regularS3Pair h := hh
      _ = regularS3Pair (p g) := (regularS3_pair_eq_of_mem hmem).symm
  · have hcard :
        ((regularS3Pair g).map p.toEmbedding).card = 2 := by
      rw [Finset.card_map, regularS3_pair_card]
    rw [hh, regularS3_triple_card] at hcard
    omega

private theorem regularS3_map_triple (p : Equiv.Perm RegularS3)
    (hp : ∀ S, regularS3Hypergraph S →
      regularS3Hypergraph (S.map p.toEmbedding)) (g : RegularS3) :
    ∃ h, (regularS3Triple g).map p.toEmbedding = regularS3Triple h := by
  have hrel := hp (regularS3Triple g) (Or.inr ⟨g, rfl⟩)
  rcases hrel with ⟨h, hh⟩ | ⟨h, hh⟩
  · have hcard :
        ((regularS3Triple g).map p.toEmbedding).card = 3 := by
      rw [Finset.card_map, regularS3_triple_card]
    rw [hh, regularS3_pair_card] at hcard
    omega
  · exact ⟨h, hh⟩

private theorem regularS3_commutes_reflection (p : Equiv.Perm RegularS3)
    (hp : ∀ S, regularS3Hypergraph S →
      regularS3Hypergraph (S.map p.toEmbedding)) (g : RegularS3) :
    p (g * regularS3Reflection) = p g * regularS3Reflection := by
  have hmem :
      p (g * regularS3Reflection) ∈ regularS3Pair (p g) := by
    rw [← regularS3_map_pair p hp g]
    simp [regularS3Pair]
  have hne : p (g * regularS3Reflection) ≠ p g := by
    apply p.injective.ne
    intro h
    apply regularS3_reflection_ne_one
    exact mul_left_cancel (h.trans (mul_one g).symm)
  simpa [regularS3Pair, hne] using hmem

private theorem regularS3_rotation_choice (p : Equiv.Perm RegularS3)
    (hp : ∀ S, regularS3Hypergraph S →
      regularS3Hypergraph (S.map p.toEmbedding)) (g : RegularS3) :
    p (g * regularS3Rotation) = p g * regularS3Rotation ∨
      p (g * regularS3Rotation) =
        p g * regularS3Reflection * regularS3Rotation := by
  obtain ⟨h, htriple⟩ := regularS3_map_triple p hp g
  have hpairSub :
      regularS3Pair (p g) ⊆ regularS3Triple h := by
    rw [← htriple, ← regularS3_map_pair p hp g]
    apply Finset.map_subset_map.mpr
    intro x hx
    simp only [regularS3Pair, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [regularS3Triple]
  have hpair := regularS3_pair_unique_in_triple hpairSub
  have hhmem : h ∈ regularS3Pair (p g) := by
    rw [hpair]
    simp [regularS3Pair]
  have hpgr :
      p (g * regularS3Rotation) ∈ regularS3Triple h := by
    rw [← htriple]
    simp [regularS3Triple]
  have hpgr_not_pair :
      p (g * regularS3Rotation) ∉ regularS3Pair h := by
    intro hm
    have hm' :
        p (g * regularS3Rotation) ∈
          (regularS3Pair g).map p.toEmbedding := by
      rw [regularS3_map_pair p hp g, hpair]
      exact hm
    simp only [Finset.mem_map] at hm'
    obtain ⟨y, hy, hpy⟩ := hm'
    apply regularS3_rotation_ne_one
    have hy' :
        y = g ∨ y = g * regularS3Reflection := by
      simpa [regularS3Pair] using hy
    rcases hy' with hy | hy
    · have hgr : g = g * regularS3Rotation :=
        hy.symm.trans (p.injective hpy)
      exact mul_left_cancel (hgr.symm.trans (mul_one g).symm)
    · have hrt :
          regularS3Rotation = regularS3Reflection := by
        have heq : g * regularS3Reflection =
            g * regularS3Rotation :=
          hy.symm.trans (p.injective hpy)
        exact (mul_left_cancel heq).symm
      exact (regularS3_rotation_ne_reflection hrt).elim
  have hpgr_eq :
      p (g * regularS3Rotation) = h * regularS3Rotation := by
    simp only [regularS3Triple, Finset.mem_insert, Finset.mem_singleton] at hpgr
    rcases hpgr with hpgr | hpgr | hpgr
    · exact False.elim (hpgr_not_pair (by simp [regularS3Pair, hpgr]))
    · exact False.elim (hpgr_not_pair (by simp [regularS3Pair, hpgr]))
    · exact hpgr
  simp only [regularS3Pair, Finset.mem_insert, Finset.mem_singleton] at hhmem
  rcases hhmem with rfl | rfl
  · exact Or.inl hpgr_eq
  · exact Or.inr hpgr_eq

private theorem regularS3_commutes_rotation (p : Equiv.Perm RegularS3)
    (hp : ∀ S, regularS3Hypergraph S →
      regularS3Hypergraph (S.map p.toEmbedding)) (g : RegularS3) :
    p (g * regularS3Rotation) = p g * regularS3Rotation := by
  rcases regularS3_rotation_choice p hp g with hgood | hbad
  · exact hgood
  · exfalso
    let x := g * regularS3Rotation * regularS3Reflection
    have hxmul : x * regularS3Rotation = g * regularS3Reflection := by
      dsimp [x]
      calc
        g * regularS3Rotation * regularS3Reflection * regularS3Rotation =
            g * (regularS3Rotation * regularS3Reflection *
              regularS3Rotation) := by group
        _ = g * regularS3Reflection := by
          simp [regularS3Rotation, regularS3Reflection]
    have hpx :
        p x = p g * regularS3Rotation ^ 2 := by
      calc
        p x = p (g * regularS3Rotation) * regularS3Reflection := by
          exact regularS3_commutes_reflection p hp
            (g * regularS3Rotation)
        _ = p g * regularS3Reflection * regularS3Rotation *
            regularS3Reflection := by rw [hbad]
        _ = p g * regularS3Rotation ^ 2 := by
          calc
            p g * regularS3Reflection * regularS3Rotation *
                regularS3Reflection =
              p g * (regularS3Reflection * regularS3Rotation *
                regularS3Reflection) := by group
            _ = p g * regularS3Rotation ^ 2 := by
              rw [regularS3_reflection_rotation_reflection]
    rcases regularS3_rotation_choice p hp x with hx | hx
    · have htOne : regularS3Reflection = 1 := by
        apply mul_left_cancel (a := p g)
        calc
          p g * regularS3Reflection =
              p (g * regularS3Reflection) := by
                rw [regularS3_commutes_reflection p hp]
          _ = p (x * regularS3Rotation) := by rw [hxmul]
          _ = p x * regularS3Rotation := hx
          _ = p g := by
            rw [hpx]
            calc
              p g * regularS3Rotation ^ 2 * regularS3Rotation =
                  p g * (regularS3Rotation ^ 2 *
                    regularS3Rotation) := by group
              _ = p g := by rw [regularS3_rotation_sq_mul_rotation, mul_one]
          _ = p g * 1 := by simp
      exact regularS3_reflection_ne_one htOne
    · have hrSqOne : regularS3Rotation ^ 2 = 1 := by
        apply mul_left_cancel (a := p g * regularS3Reflection)
        calc
          p g * regularS3Reflection * regularS3Rotation ^ 2 =
              p x * regularS3Reflection * regularS3Rotation := by
                rw [hpx]
                calc
                  p g * regularS3Reflection * regularS3Rotation ^ 2 =
                      p g * (regularS3Reflection *
                        regularS3Rotation ^ 2) := by group
                  _ = p g * (regularS3Rotation ^ 2 *
                      regularS3Reflection * regularS3Rotation) := by
                    rw [regularS3_rotation_sq_reflection_rotation]
                  _ = p g * regularS3Rotation ^ 2 *
                      regularS3Reflection * regularS3Rotation := by group
          _ = p (x * regularS3Rotation) := hx.symm
          _ = p (g * regularS3Reflection) := by rw [hxmul]
          _ = p g * regularS3Reflection := by
            rw [regularS3_commutes_reflection p hp]
          _ = p g * regularS3Reflection * 1 := by simp
      exact regularS3_rotation_sq_ne_one hrSqOne

private theorem regularS3_hypergraph_aut_is_left
    (p : Equiv.Perm RegularS3)
    (hp : ∀ S, regularS3Hypergraph S →
      regularS3Hypergraph (S.map p.toEmbedding)) :
    p = Equiv.mulLeft (p 1) := by
  have hpow (x : RegularS3) (k : Nat) :
      p (x * regularS3Rotation ^ k) =
        p x * regularS3Rotation ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ← mul_assoc, regularS3_commutes_rotation p hp, ih,
          mul_assoc]
  apply Equiv.ext
  rintro (i | i)
  · have hcast : ((i.val : Nat) : ZMod 3) = i :=
      ZMod.natCast_zmod_val i
    calc
      p (DihedralGroup.r i) =
          p (1 * regularS3Rotation ^ i.val) := by
            simp [regularS3Rotation, DihedralGroup.r_one_pow, hcast]
      _ = p 1 * regularS3Rotation ^ i.val := hpow 1 i.val
      _ = p 1 * DihedralGroup.r i := by
        simp [regularS3Rotation, DihedralGroup.r_one_pow, hcast]
      _ = Equiv.mulLeft (p 1) (DihedralGroup.r i) := rfl
  · have hcast : ((i.val : Nat) : ZMod 3) = i :=
      ZMod.natCast_zmod_val i
    calc
      p (DihedralGroup.sr i) =
          p (regularS3Reflection * regularS3Rotation ^ i.val) := by
            simp [regularS3Rotation, regularS3Reflection,
              DihedralGroup.r_one_pow, hcast]
      _ = p regularS3Reflection * regularS3Rotation ^ i.val :=
        hpow regularS3Reflection i.val
      _ = p 1 * regularS3Reflection * regularS3Rotation ^ i.val := by
        rw [← regularS3_commutes_reflection p hp 1]
        simp
      _ = p 1 * DihedralGroup.sr i := by
        simp [regularS3Rotation, regularS3Reflection,
          DihedralGroup.r_one_pow, hcast, mul_assoc]
      _ = Equiv.mulLeft (p 1) (DihedralGroup.sr i) := rfl

noncomputable def regularS3CoordinateEquiv : RegularS3 ≃ Fin 6 :=
  Fintype.equivOfCardEq (by simp [DihedralGroup.card])

noncomputable def regularS3LeftHom : RegularS3 →* Equiv.Perm (Fin 6) where
  toFun g := regularS3CoordinateEquiv.permCongr (Equiv.mulLeft g)
  map_one' := by
    ext i
    simp [Equiv.permCongr_apply]
  map_mul' g h := by
    ext i
    simp [Equiv.permCongr_apply, mul_assoc]

theorem regularS3LeftHom_injective :
    Function.Injective regularS3LeftHom := by
  intro g h hgh
  have hvalue := congrArg
    (fun σ : Equiv.Perm (Fin 6) => σ (regularS3CoordinateEquiv 1)) hgh
  simpa [regularS3LeftHom, Equiv.permCongr_apply] using
    regularS3CoordinateEquiv.injective hvalue

noncomputable def regularS3LeftSubgroup : Subgroup (Equiv.Perm (Fin 6)) :=
  regularS3LeftHom.range

private noncomputable def regularS3Row (S : Finset RegularS3) : BoolSeq 6 :=
  fun i => decide (regularS3CoordinateEquiv.symm i ∈ S)

private theorem regularS3Row_injective :
    Function.Injective regularS3Row := by
  intro S T h
  ext g
  have hg := congrFun h (regularS3CoordinateEquiv g)
  simpa [regularS3Row] using hg

private def regularS3Relation : Set (BoolSeq 6) :=
  {x | ∃ S, regularS3Hypergraph S ∧ x = regularS3Row S}

private theorem regularS3Row_mem_relation_iff (S : Finset RegularS3) :
    regularS3Row S ∈ regularS3Relation ↔ regularS3Hypergraph S := by
  constructor
  · rintro ⟨T, hT, hrow⟩
    have hST : S = T := regularS3Row_injective hrow
    rwa [hST]
  · intro hS
    exact ⟨S, hS, rfl⟩

private noncomputable def regularS3PullPerm (σ : Equiv.Perm (Fin 6)) :
    Equiv.Perm RegularS3 :=
  regularS3CoordinateEquiv.trans (σ.trans regularS3CoordinateEquiv.symm)

private theorem regularS3Row_rightAct (S : Finset RegularS3)
    (σ : Equiv.Perm (Fin 6)) :
    (regularS3Row S).rightAct σ =
      regularS3Row
        (S.map (regularS3PullPerm σ).symm.toEmbedding) := by
  funext i
  simp [regularS3Row, regularS3PullPerm, BoolSeq.rightAct]

private theorem regularS3Hypergraph_map_mulLeft (a : RegularS3)
    {S : Finset RegularS3} (hS : regularS3Hypergraph S) :
    regularS3Hypergraph (S.map (Equiv.mulLeft a).toEmbedding) := by
  rcases hS with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · left
    refine ⟨a * g, ?_⟩
    ext x
    simp [regularS3Pair, mul_assoc]
  · right
    refine ⟨a * g, ?_⟩
    ext x
    simp [regularS3Triple, mul_assoc]

private theorem regularS3LeftHom_preserves_relation (a : RegularS3)
    {x : BoolSeq 6} (hx : x ∈ regularS3Relation) :
    x.rightAct (regularS3LeftHom a) ∈ regularS3Relation := by
  rcases hx with ⟨S, hS, rfl⟩
  rw [regularS3Row_rightAct]
  apply (regularS3Row_mem_relation_iff _).mpr
  have hpull :
      (regularS3PullPerm (regularS3LeftHom a)).symm =
        Equiv.mulLeft a⁻¹ := by
    have hpullDirect :
        regularS3PullPerm (regularS3LeftHom a) =
          Equiv.mulLeft a := by
      ext g
      simp [regularS3PullPerm, regularS3LeftHom,
        Equiv.permCongr_apply]
    rw [hpullDirect, Equiv.mulLeft_symm]
  rw [hpull]
  exact regularS3Hypergraph_map_mulLeft a⁻¹ hS

theorem regularS3_relation_stabilizer :
    relationStabilizer regularS3Relation = regularS3LeftSubgroup := by
  ext σ
  constructor
  · intro hσ
    let p := (regularS3PullPerm σ).symm
    have hp : ∀ S, regularS3Hypergraph S →
        regularS3Hypergraph (S.map p.toEmbedding) := by
      intro S hS
      have hrow :
          (regularS3Row S).rightAct σ ∈ regularS3Relation :=
        (hσ (regularS3Row S)).mpr
          ((regularS3Row_mem_relation_iff S).mpr hS)
      rw [regularS3Row_rightAct] at hrow
      exact (regularS3Row_mem_relation_iff _).mp hrow
    have hleft := regularS3_hypergraph_aut_is_left p hp
    refine ⟨(p 1)⁻¹, ?_⟩
    apply Equiv.ext
    intro i
    let g := regularS3CoordinateEquiv.symm i
    have hpApply := Equiv.congr_fun hleft
      ((regularS3PullPerm σ) g)
    have hpCancel :
        p ((regularS3PullPerm σ) g) = g := by
      exact (regularS3PullPerm σ).symm_apply_apply g
    have hmul : (p 1)⁻¹ * g = (regularS3PullPerm σ) g := by
      apply mul_left_cancel (a := p 1)
      calc
        p 1 * ((p 1)⁻¹ * g) = g := by group
        _ = p ((regularS3PullPerm σ) g) := hpCancel.symm
        _ = p 1 * (regularS3PullPerm σ) g := hpApply
    change regularS3LeftHom ((p 1)⁻¹) i = σ i
    simpa [g, regularS3LeftHom, regularS3PullPerm,
      Equiv.permCongr_apply] using congrArg regularS3CoordinateEquiv hmul
  · rintro ⟨a, rfl⟩
    intro x
    constructor
    · intro hx
      have hback :=
        regularS3LeftHom_preserves_relation (a := a⁻¹) hx
      simpa [← BoolSeq.rightAct_mul, map_mul] using hback
    · exact regularS3LeftHom_preserves_relation a

private theorem regularS3Relation_nonempty :
    regularS3Relation.Nonempty :=
  ⟨regularS3Row (regularS3Pair 1),
    regularS3Row_mem_relation_iff _ |>.mpr (Or.inl ⟨1, rfl⟩)⟩

private theorem regularS3Relation_moved
    (x : BoolSeq 6) (hx : x ∈ regularS3Relation) :
    ∃ σ : Equiv.Perm (Fin 6),
      σ ∈ regularS3LeftSubgroup ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  rcases hx with ⟨S, hS, rfl⟩
  rcases hS with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · let u := g
    let v := g * regularS3Rotation
    let a := u * v⁻¹
    refine ⟨regularS3LeftHom a, ⟨a, rfl⟩, ?_, ?_⟩
    · intro hone
      apply regularS3_rotation_ne_one
      have haOne : a = 1 := regularS3LeftHom_injective (hone.trans
        (map_one regularS3LeftHom).symm)
      have huv : u = v := by
        calc u = a * v := by simp [a]
             _ = v := by rw [haOne, one_mul]
      apply mul_left_cancel (a := g)
      simpa [u, v] using huv
    · intro hfixed
      have hv := congrFun hfixed (regularS3CoordinateEquiv v)
      have hav : a * v = u := by simp [a]
      have hleft :
          ((regularS3Row (regularS3Pair g)).rightAct
            (regularS3LeftHom a)) (regularS3CoordinateEquiv v) = true := by
        rw [BoolSeq.rightAct_apply]
        simp only [regularS3Row]
        have happ :
            regularS3LeftHom a (regularS3CoordinateEquiv v) =
              regularS3CoordinateEquiv (a * v) := by
          simp [regularS3LeftHom, Equiv.permCongr_apply]
        rw [happ]
        simp only [regularS3CoordinateEquiv.symm_apply_apply]
        rw [hav]
        simp [u, regularS3Pair]
      have hvnot : v ∉ regularS3Pair g := by
        simp only [regularS3Pair, Finset.mem_insert, Finset.mem_singleton,
          not_or]
        constructor
        · intro hvg
          apply regularS3_rotation_ne_one
          apply mul_left_cancel (a := g)
          simpa [v] using hvg
        · intro hvgt
          apply regularS3_rotation_ne_reflection
          apply mul_left_cancel (a := g)
          simpa [v, mul_assoc] using hvgt
      have hright :
          regularS3Row (regularS3Pair g)
            (regularS3CoordinateEquiv v) = false := by
        simp [regularS3Row, hvnot]
      rw [hleft, hright] at hv
      contradiction
  · let u := g
    let v := g * regularS3Rotation * regularS3Reflection
    let a := u * v⁻¹
    refine ⟨regularS3LeftHom a, ⟨a, rfl⟩, ?_, ?_⟩
    · intro hone
      have haOne : a = 1 := regularS3LeftHom_injective (hone.trans
        (map_one regularS3LeftHom).symm)
      have huv : u = v := by
        calc u = a * v := by simp [a]
             _ = v := by rw [haOne, one_mul]
      apply regularS3_rotation_reflection_ne_one
      apply mul_left_cancel (a := g)
      simpa [u, v, mul_assoc] using huv.symm
    · intro hfixed
      have hv := congrFun hfixed (regularS3CoordinateEquiv v)
      have hav : a * v = u := by simp [a]
      have hleft :
          ((regularS3Row (regularS3Triple g)).rightAct
            (regularS3LeftHom a)) (regularS3CoordinateEquiv v) = true := by
        rw [BoolSeq.rightAct_apply]
        simp only [regularS3Row]
        have happ :
            regularS3LeftHom a (regularS3CoordinateEquiv v) =
              regularS3CoordinateEquiv (a * v) := by
          simp [regularS3LeftHom, Equiv.permCongr_apply]
        rw [happ]
        simp only [regularS3CoordinateEquiv.symm_apply_apply]
        rw [hav]
        simp [u, regularS3Triple]
      have hvnot : v ∉ regularS3Triple g := by
        simp only [regularS3Triple, Finset.mem_insert, Finset.mem_singleton,
          not_or]
        constructor
        · intro hvg
          apply regularS3_rotation_reflection_ne_one
          apply mul_left_cancel (a := g)
          simpa [v, mul_assoc] using hvg
        · constructor
          · intro hvgt
            apply regularS3_rotation_reflection_ne_reflection
            apply mul_left_cancel (a := g)
            simpa [v, mul_assoc] using hvgt
          · intro hvgr
            apply regularS3_rotation_reflection_ne_rotation
            apply mul_left_cancel (a := g)
            simpa [v, mul_assoc] using hvgr
      have hright :
          regularS3Row (regularS3Triple g)
            (regularS3CoordinateEquiv v) = false := by
        simp [regularS3Row, hvnot]
      rw [hleft, hright] at hv
      contradiction

theorem NoNoRepresentable_regularS3Left :
    NoNoRepresentable regularS3LeftSubgroup :=
  noNoRepresentable_of_moving_relation regularS3LeftSubgroup
    regularS3Relation regularS3_relation_stabilizer
    regularS3Relation_nonempty regularS3Relation_moved

noncomputable def regularS3MulEquivLeftSubgroup :
    RegularS3 ≃* regularS3LeftSubgroup :=
  MonoidHom.ofInjective regularS3LeftHom_injective

theorem card_regularS3LeftSubgroup :
    Nat.card regularS3LeftSubgroup = 6 := by
  rw [← Nat.card_congr regularS3MulEquivLeftSubgroup.toEquiv]
  rw [Nat.card_eq_fintype_card]
  simpa [DihedralGroup.card]

theorem regularS3LeftSubgroup_transitive
    (x : Fin 6) :
    ∃ g : regularS3LeftSubgroup,
      g.1 (regularS3CoordinateEquiv 1) = x := by
  let a := regularS3CoordinateEquiv.symm x
  refine ⟨⟨regularS3LeftHom a, ⟨a, rfl⟩⟩, ?_⟩
  simp [regularS3LeftHom, Equiv.permCongr_apply, a]

/-- Every regular subgroup of `S₆` of order six is no-no representable.  The
cyclic branch uses the structural cycle model; the noncyclic branch uses the
intrinsic regular-`S₃` relation above.  Both are transported by regular-action
conjugacy. -/
theorem regular_orderSix_noNo
    (G : Subgroup (Equiv.Perm (Fin 6)))
    (htrans : ∀ x : Fin 6, ∃ g : G, g.1 0 = x)
    (hcard : Nat.card G = 6) : NoNoRepresentable G := by
  letI : Fintype G := Fintype.ofFinite G
  rcases mulEquiv_cyclicSix_or_dihedralThree G hcard with hcyc | hdih
  · obtain ⟨eG⟩ := hcyc
    let e : C_6_subgroup ≃* G := cyclicSixMulEquivNamed.symm.trans eG.symm
    obtain ⟨σ, hconj⟩ := regular_orderSix_subgroups_conjugate_of_mulEquiv
      G C_6_subgroup 0 0 htrans C_6_subgroup_transitive_from_zero
      hcard card_C_6_subgroup e
    rw [hconj]
    exact NoNoRepresentable_conjMap C_6_subgroup σ NoNoRepresentable_C_6
  · obtain ⟨eG⟩ := hdih
    let e : regularS3LeftSubgroup ≃* G :=
      regularS3MulEquivLeftSubgroup.symm.trans eG.symm
    obtain ⟨σ, hconj⟩ := regular_orderSix_subgroups_conjugate_of_mulEquiv
      G regularS3LeftSubgroup 0 (regularS3CoordinateEquiv 1)
      htrans regularS3LeftSubgroup_transitive
      hcard card_regularS3LeftSubgroup e
    rw [hconj]
    exact NoNoRepresentable_conjMap regularS3LeftSubgroup σ
      NoNoRepresentable_regularS3Left

/-- The nonregular order-six branch has enough relative prime rank to omit one
of the three usable profiles. -/
theorem imprimitive_d2_noNo_of_exact_fpf_base_of_three
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 3) (hne : G ≠ ⊥)
    (hrank : 3 ≤ cardPrimeRank (Nat.card G))
    (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσG
    exact (show σ ∈ Sym base by simpa [hexact] using hσG)
  obtain ⟨S, _hScard, hrecover, t, htS, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_omitted_allPositiveNondegenerate_profile_of_three
      G himp h2 hs hne hrank base hexact
  let q := profileIdentityInsertion G himp base t.1
  have hqG : IsGMap G q :=
    profileIdentityInsertion_isGMap G himp base hbase t.1
  have hfix (x : BoolSeq n) : q x = x ↔ x ∈ indexedProfile G himp t.1 :=
    profileIdentityInsertion_fixed_iff G himp base hfpf t.1 x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedProfile G himp t.1) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro u huS
    apply mem_Sym_profileChannel_of_insertion G himp base t.1 u
    · intro heq
      apply htS
      simpa [heq] using huS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q, hSym, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := htNonempty
    exact ⟨x, (hfix x).2 hx⟩
  · intro x hx
    have hxProfile : x ∈ indexedProfile G himp t.1 := (hfix x).1 hx
    obtain ⟨σ, hσG, hσne, hσmove⟩ := htMoved x hxProfile
    exact ⟨σ, hSym ▸ hσG, hσne, hσmove⟩

/-- Actual `d = 2`, three-block theorem.  Orbit--stabilizer leaves precisely
an order-six regular residual; all larger orders enter the profile-rank branch. -/
theorem imprimitive_d2_noNo_of_three_blocks_HB
    (_HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 3)
    (hne : G ≠ ⊥) (hrep : Representable G) :
    NoNoRepresentable G := by
  classical
  have hn : n = 6 := by
    have hground := ground_card_eq_two_mul_blockCount G himp h2
    omega
  subst n
  letI : Fintype G := Fintype.ofFinite G
  have hdiv : 6 ∣ Nat.card G := by
    simpa [Nat.card_eq_fintype_card] using degree_dvd_card_of_transitive G himp
  by_cases hcard : Nat.card G = 6
  · apply regular_orderSix_noNo G
    · intro x
      obtain ⟨σ, hσG, hσ⟩ := himp.1 0 x
      exact ⟨⟨σ, hσG⟩, hσ⟩
    · exact hcard
  · have hlt : 6 < Nat.card G := by
      have hle : 6 ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos hdiv
      omega
    have hranklt : cardPrimeRank 6 < cardPrimeRank (Nat.card G) :=
      cardPrimeRank_lt_of_dvd_of_lt (by norm_num) (Nat.ne_of_gt Nat.card_pos)
        hdiv hlt
    rw [cardPrimeRank_six] at hranklt
    have hrank : 3 ≤ cardPrimeRank (Nat.card G) := by omega
    letI : NeZero 6 := ⟨by norm_num⟩
    rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
        (G := G) hrep with hFPF | hNoNo
    · obtain ⟨base, hexact, hfpf⟩ := hFPF
      exact imprimitive_d2_noNo_of_exact_fpf_base_of_three
        G himp h2 hs hne hrank base hexact hfpf
    · exact hNoNo

/-- Full dispatcher for the two-point minimal-block branch, covering every
possible block count. -/
theorem imprimitive_d2_noNo_all_blocks_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hne : G ≠ ⊥) (hrep : Representable G) :
    NoNoRepresentable G := by
  have hground := ground_card_eq_two_mul_blockCount G himp h2
  have hn2 : 2 ≤ n := by
    rw [← h2]
    simpa only [Set.ncard_univ, Nat.card_fin] using
      (Set.ncard_le_ncard (Set.subset_univ (minimalBlock G himp)))
  have hsne : blockCount G himp ≠ 1 := by
    intro hs
    have hn : n = 2 := by omega
    exact (minimalBlock_spec G himp).2.1 (by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, Nat.card_fin, h2, hn])
  have hs2 : 2 ≤ blockCount G himp := by omega
  by_cases hs7 : 7 ≤ blockCount G himp
  · exact imprimitive_d2_noNo_of_seven_blocks_HB
      HB G himp h2 hs7 hne hrep
  · have hcases : blockCount G himp = 2 ∨ blockCount G himp = 3 ∨
        blockCount G himp = 4 ∨ blockCount G himp = 5 ∨
        blockCount G himp = 6 := by omega
    rcases hcases with hs | hs | hs | hs | hs
    · exact imprimitive_d2_noNo_of_two_blocks_HB
        HB G himp h2 hs hne hrep
    · exact imprimitive_d2_noNo_of_three_blocks_HB
        HB G himp h2 hs hne hrep
    · exact imprimitive_d2_noNo_of_four_blocks_HB
        HB G himp h2 hs hne hrep
    · exact imprimitive_d2_noNo_of_five_blocks_HB
        HB G himp h2 hs hne hrep
    · exact imprimitive_d2_noNo_of_six_blocks_HB
        HB G himp h2 hs hne hrep

end BooleanQ2.DanusTransitive

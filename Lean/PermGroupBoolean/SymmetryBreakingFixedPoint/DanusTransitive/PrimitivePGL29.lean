import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitivePSL28
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Semantic audit of the natural degree-ten `PGL(2,9)` leaf

This is the degree-ten orbit-equivalent exception `L2(9).2` in the
Dalla Volta--Siemons `LOE` list, represented by the standard `PGL(2,9)` action.
Its non-relation status does not rule out the repository's authoritative
`Representable`, which asks for an equivariant Boolean transition function.

The file also pins down a same-ground named action using explicit
fractional-linear generators, not a cardinality-only group identification.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

open BoolSeq

noncomputable section

local instance : Fintype (GaloisField 3 2) := Fintype.ofFinite _

abbrev F9 := GaloisField 3 2
abbrev PGL29ProjectiveLine := Option F9

/-- The projective line over `F_9` has ten points. -/
theorem card_PGL29ProjectiveLine : Fintype.card PGL29ProjectiveLine = 10 := by
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card,
    GaloisField.card 3 2 (by decide)]
  norm_num

/-- A fixed relabelling of `P¹(F₉)` onto the repository's `Fin 10` ground. -/
noncomputable def pgl29LineEquivFin10 : PGL29ProjectiveLine ≃ Fin 10 :=
  (Fintype.equivFin PGL29ProjectiveLine).trans
    (finCongr card_PGL29ProjectiveLine)

/-- Translation `z ↦ z+a`, fixing infinity. -/
noncomputable def pgl29Translation (a : F9) : Equiv.Perm PGL29ProjectiveLine :=
  Equiv.optionCongr (Equiv.addRight a)

/-- Dilation `z ↦ u*z`, fixing infinity (`u` is a unit). -/
noncomputable def pgl29Dilation (u : F9ˣ) : Equiv.Perm PGL29ProjectiveLine :=
  Equiv.optionCongr
    { toFun := fun x => (u : F9) * x
      invFun := fun x => (↑u⁻¹ : F9) * x
      left_inv := by intro x; simp [← mul_assoc]
      right_inv := by intro x; simp [← mul_assoc] }

private noncomputable def pgl29InvPoint : PGL29ProjectiveLine → PGL29ProjectiveLine := by
  classical
  exact fun z => match z with
    | none => some 0
    | some x => if x = 0 then none else some x⁻¹

private theorem pgl29InvPoint_involutive : Function.Involutive pgl29InvPoint := by
  classical
  intro z
  rcases z with _ | x
  · simp [pgl29InvPoint]
  · by_cases hx : x = 0
    · simp [pgl29InvPoint, hx]
    · simp [pgl29InvPoint, hx, inv_ne_zero hx]

/-- Fractional-linear inversion `z ↦ 1/z`, interchanging zero and infinity. -/
noncomputable def pgl29Inversion : Equiv.Perm PGL29ProjectiveLine :=
  { toFun := pgl29InvPoint
    invFun := pgl29InvPoint
    left_inv := pgl29InvPoint_involutive
    right_inv := pgl29InvPoint_involutive }

/-- Relabel a projective-line permutation onto `Fin 10`. -/
noncomputable def pgl29Relabel (σ : Equiv.Perm PGL29ProjectiveLine) :
    Equiv.Perm (Fin 10) :=
  pgl29LineEquivFin10.symm.trans (σ.trans pgl29LineEquivFin10)

/-- Explicit fractional-linear generator set: translations, nonzero dilations,
and inversion. -/
noncomputable def PGL29FractionalLinearGenerators : Set (Equiv.Perm (Fin 10)) :=
  ({σ | ∃ a : F9, σ = pgl29Relabel (pgl29Translation a)} ∪
   {σ | ∃ u : F9ˣ, σ = pgl29Relabel (pgl29Dilation u)} ∪
   {pgl29Relabel pgl29Inversion})

/-- The independently named natural degree-ten action.  The generators are the
projective transformations attached
to `[[1,a],[0,1]]`, `[[u,0],[0,1]]`, and `[[0,1],[1,0]]`. -/
noncomputable def PGL29Natural : Subgroup (Equiv.Perm (Fin 10)) :=
  Subgroup.closure PGL29FractionalLinearGenerators

/-- Subgroup identification by its explicit fractional-linear generating action,
not by order. -/
theorem PGL29Natural_eq_fractionalLinearClosure :
    PGL29Natural = Subgroup.closure PGL29FractionalLinearGenerators := rfl

/-- Every projective translation is genuinely present in the named action. -/
theorem PGL29Natural_translation_mem (a : F9) :
    pgl29Relabel (pgl29Translation a) ∈ PGL29Natural := by
  apply Subgroup.subset_closure
  exact Or.inl (Or.inl ⟨a, rfl⟩)

/-- Every nonzero projective dilation is genuinely present in the named action. -/
theorem PGL29Natural_dilation_mem (u : F9ˣ) :
    pgl29Relabel (pgl29Dilation u) ∈ PGL29Natural := by
  apply Subgroup.subset_closure
  exact Or.inl (Or.inr ⟨u, rfl⟩)

/-- Fractional-linear inversion is genuinely present in the named action. -/
theorem PGL29Natural_inversion_mem :
    pgl29Relabel pgl29Inversion ∈ PGL29Natural := by
  apply Subgroup.subset_closure
  exact Or.inr (Set.mem_singleton _)

/-- The displayed generators act transitively on the ten points.  This is
proved on the projective line itself; no group enumeration is involved. -/
theorem PGL29Natural_transitive (i j : Fin 10) :
    ∃ σ : Equiv.Perm (Fin 10), σ ∈ PGL29Natural ∧ σ i = j := by
  classical
  let x := pgl29LineEquivFin10.symm i
  let y := pgl29LineEquivFin10.symm j
  have hi : pgl29LineEquivFin10 x = i := by simp [x]
  have hj : pgl29LineEquivFin10 y = j := by simp [y]
  rcases x with _ | x
  · rcases y with _ | y
    · exact ⟨1, PGL29Natural.one_mem, hi.symm.trans hj⟩
    · let τ := pgl29Relabel (pgl29Translation y)
      let ι := pgl29Relabel pgl29Inversion
      refine ⟨τ * ι, PGL29Natural.mul_mem
        (PGL29Natural_translation_mem y) PGL29Natural_inversion_mem, ?_⟩
      rw [← hi, ← hj]
      simp [τ, ι, pgl29Relabel, pgl29Translation, pgl29Inversion,
        pgl29InvPoint]
  · rcases y with _ | y
    · let τ := pgl29Relabel (pgl29Translation (-x))
      let ι := pgl29Relabel pgl29Inversion
      refine ⟨ι * τ, PGL29Natural.mul_mem PGL29Natural_inversion_mem
        (PGL29Natural_translation_mem (-x)), ?_⟩
      rw [← hi, ← hj]
      simp [τ, ι, pgl29Relabel, pgl29Translation, pgl29Inversion,
        pgl29InvPoint]
    · let τ := pgl29Relabel (pgl29Translation (y - x))
      refine ⟨τ, PGL29Natural_translation_mem (y - x), ?_⟩
      rw [← hi, ← hj]
      simp [τ, pgl29Relabel, pgl29Translation, sub_eq_add_neg, add_assoc]

/-! ### The ordered-distinct-triple action -/

/-- Ordered triples of distinct points in the natural degree-ten ground. -/
def PGL29OrderedTriple :=
  {t : Fin 10 × Fin 10 × Fin 10 //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}

/-- There are structurally `10 · 9 · 8 = 720` ordered distinct triples. -/
theorem card_PGL29OrderedTriple : Nat.card PGL29OrderedTriple = 720 := by
  classical
  let J (i : Fin 10) := {j : Fin 10 // j ≠ i}
  let K (i : Fin 10) (j : J i) := {k : Fin 10 // k ≠ i ∧ k ≠ j.1}
  let e : PGL29OrderedTriple ≃ Σ i : Fin 10, Σ j : J i, K i j :=
    { toFun := fun t => ⟨t.1.1, ⟨⟨t.1.2.1, t.2.1.symm⟩,
        ⟨t.1.2.2, t.2.2.1.symm, t.2.2.2.symm⟩⟩⟩
      invFun := fun t => ⟨(t.1, t.2.1.1, t.2.2.1),
        t.2.1.2.symm, t.2.2.2.1.symm, t.2.2.2.2.symm⟩
      left_inv := by intro t; rfl
      right_inv := by intro t; rfl }
  letI : Fintype PGL29OrderedTriple := Fintype.ofEquiv _ e.symm
  have hJ (i : Fin 10) : Fintype.card (J i) = 9 := by
    rw [Fintype.card_subtype_compl (fun j : Fin 10 => j = i)]
    simp
  have hK (i : Fin 10) (j : J i) : Fintype.card (K i j) = 8 := by
    rw [Fintype.card_subtype, Finset.filter_and,
      Finset.filter_ne', Finset.filter_ne']
    have heq : (Finset.univ.erase i ∩ Finset.univ.erase j.1 : Finset (Fin 10)) =
        (Finset.univ.erase i).erase j.1 := by ext; simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (by simpa [J] using j.2),
      Finset.card_erase_of_mem (by simp)]
    norm_num
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e,
    Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, hK]
  simp [hJ]

/-- The natural componentwise action on ordered distinct triples. -/
instance : MulAction PGL29Natural PGL29OrderedTriple where
  smul g t :=
    ⟨(g.1 t.1.1, g.1 t.1.2.1, g.1 t.1.2.2),
      g.1.injective.ne t.2.1,
      g.1.injective.ne t.2.2.1,
      g.1.injective.ne t.2.2.2⟩
  one_smul t := by
    apply Subtype.ext
    change (((1 : PGL29Natural).1 t.1.1), ((1 : PGL29Natural).1 t.1.2.1),
      ((1 : PGL29Natural).1 t.1.2.2)) = t.1
    simp
  mul_smul g h t := by
    apply Subtype.ext
    change ((g.1 * h.1) t.1.1, (g.1 * h.1) t.1.2.1,
      (g.1 * h.1) t.1.2.2) =
      (g.1 (h.1 t.1.1), g.1 (h.1 t.1.2.1), g.1 (h.1 t.1.2.2))
    simp

/-- A projective-line ordered triple is normalized to `(∞,0,1)` by the
fractional-linear generators.  The four structural cases are whether infinity
occurs in the first, second, third, or no coordinate. -/
private theorem pgl29_normalize_from_infinity (y z : F9) (hyz : y ≠ z) :
    ∃ g : PGL29Natural,
      g.1 (pgl29LineEquivFin10 none) = pgl29LineEquivFin10 none ∧
      g.1 (pgl29LineEquivFin10 (some y)) = pgl29LineEquivFin10 (some 0) ∧
      g.1 (pgl29LineEquivFin10 (some z)) = pgl29LineEquivFin10 (some 1) := by
  classical
  have hd : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  let u : F9ˣ := Units.mk0 (z - y) hd
  let τ := pgl29Relabel (pgl29Translation (-y))
  let δ := pgl29Relabel (pgl29Dilation u⁻¹)
  refine ⟨⟨δ * τ, PGL29Natural.mul_mem
    (PGL29Natural_dilation_mem u⁻¹) (PGL29Natural_translation_mem (-y))⟩, ?_⟩
  simp [δ, τ, pgl29Relabel, pgl29Translation, pgl29Dilation, u,
    sub_eq_add_neg]
  exact inv_mul_cancel₀ (by simpa [sub_eq_add_neg] using hd)

private noncomputable def pgl29MoveToInfinity (x : F9) : PGL29Natural :=
  ⟨pgl29Relabel pgl29Inversion * pgl29Relabel (pgl29Translation (-x)),
    PGL29Natural.mul_mem PGL29Natural_inversion_mem
      (PGL29Natural_translation_mem (-x))⟩

private theorem pgl29MoveToInfinity_self (x : F9) :
    (pgl29MoveToInfinity x).1 (pgl29LineEquivFin10 (some x)) =
      pgl29LineEquivFin10 none := by
  simp [pgl29MoveToInfinity, pgl29Relabel, pgl29Translation,
    pgl29Inversion, pgl29InvPoint]

private theorem pgl29MoveToInfinity_none (x : F9) :
    (pgl29MoveToInfinity x).1 (pgl29LineEquivFin10 none) =
      pgl29LineEquivFin10 (some 0) := by
  simp [pgl29MoveToInfinity, pgl29Relabel, pgl29Translation,
    pgl29Inversion, pgl29InvPoint]

private theorem pgl29MoveToInfinity_other (x y : F9) (h : y ≠ x) :
    (pgl29MoveToInfinity x).1 (pgl29LineEquivFin10 (some y)) =
      pgl29LineEquivFin10 (some (y - x)⁻¹) := by
  have hn : y + -x ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr h
  simp [pgl29MoveToInfinity, pgl29Relabel, pgl29Translation,
    pgl29Inversion, pgl29InvPoint, sub_eq_add_neg, hn]

/-- Explicit Möbius normal form for every ordered distinct projective triple. -/
theorem PGL29Natural_normalizes_projective_triple
    (x y z : PGL29ProjectiveLine) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ g : PGL29Natural,
      g.1 (pgl29LineEquivFin10 x) = pgl29LineEquivFin10 none ∧
      g.1 (pgl29LineEquivFin10 y) = pgl29LineEquivFin10 (some 0) ∧
      g.1 (pgl29LineEquivFin10 z) = pgl29LineEquivFin10 (some 1) := by
  classical
  rcases x with _ | x
  · rcases y with _ | y
    · exact (hxy rfl).elim
    · rcases z with _ | z
      · exact (hxz rfl).elim
      · exact pgl29_normalize_from_infinity y z (by
          intro h; apply hyz; simp [h])
  · let q := pgl29MoveToInfinity x
    rcases y with _ | y
    · rcases z with _ | z
      · exact (hyz rfl).elim
      · have hzx : z ≠ x := by intro h; apply hxz; simp [h]
        obtain ⟨g, hg0, hgy, hgz⟩ := pgl29_normalize_from_infinity 0 (z - x)⁻¹
          (inv_ne_zero (sub_ne_zero.mpr hzx)).symm
        refine ⟨g * q, ?_⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [pgl29MoveToInfinity_self, pgl29MoveToInfinity_none,
          pgl29MoveToInfinity_other x z hzx, hg0, hgy, hgz]
        simp
    · have hyx : y ≠ x := by intro h; apply hxy; simp [h]
      rcases z with _ | z
      · obtain ⟨g, hg0, hgy, hgz⟩ := pgl29_normalize_from_infinity (y - x)⁻¹ 0
          (inv_ne_zero (sub_ne_zero.mpr hyx))
        refine ⟨g * q, ?_⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [pgl29MoveToInfinity_self, pgl29MoveToInfinity_other x y hyx,
          pgl29MoveToInfinity_none, hg0, hgy, hgz]
        simp
      · have hzx : z ≠ x := by intro h; apply hxz; simp [h]
        have hInv : (y - x)⁻¹ ≠ (z - x)⁻¹ := by
          intro h
          have h' : y - x = z - x := inv_injective h
          have hyzF : y = z := by
            apply add_right_cancel (b := -x)
            simpa [sub_eq_add_neg] using h'
          exact hyz (congrArg Option.some hyzF)
        obtain ⟨g, hg0, hgy, hgz⟩ := pgl29_normalize_from_infinity
          (y - x)⁻¹ (z - x)⁻¹ hInv
        refine ⟨g * q, ?_⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [pgl29MoveToInfinity_self, pgl29MoveToInfinity_other x y hyx,
          pgl29MoveToInfinity_other x z hzx, hg0, hgy, hgz]
        simp

/-- The distinguished ordered triple `(∞, 0, 1)`. -/
noncomputable def PGL29StandardOrderedTriple : PGL29OrderedTriple :=
  ⟨(pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
      pgl29LineEquivFin10 (some 1)), by simp⟩

/-- Every ordered distinct triple is carried to `(∞, 0, 1)` by an element of
`PGL29Natural`. -/
theorem PGL29Natural_normalizes_ordered_triple (t : PGL29OrderedTriple) :
    ∃ g : PGL29Natural, g • t = PGL29StandardOrderedTriple := by
  classical
  let x := pgl29LineEquivFin10.symm t.1.1
  let y := pgl29LineEquivFin10.symm t.1.2.1
  let z := pgl29LineEquivFin10.symm t.1.2.2
  have hxy : x ≠ y := by
    intro h
    apply t.2.1
    simpa [x, y] using congrArg pgl29LineEquivFin10 h
  have hxz : x ≠ z := by
    intro h
    apply t.2.2.1
    simpa [x, z] using congrArg pgl29LineEquivFin10 h
  have hyz : y ≠ z := by
    intro h
    apply t.2.2.2
    simpa [y, z] using congrArg pgl29LineEquivFin10 h
  obtain ⟨g, hgx, hgy, hgz⟩ :=
    PGL29Natural_normalizes_projective_triple x y z hxy hxz hyz
  refine ⟨g, Subtype.ext ?_⟩
  change (g.1 t.1.1, g.1 t.1.2.1, g.1 t.1.2.2) =
    (pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
      pgl29LineEquivFin10 (some 1))
  have hgx' : g.1 t.1.1 = pgl29LineEquivFin10 none := by simpa [x] using hgx
  have hgy' : g.1 t.1.2.1 = pgl29LineEquivFin10 (some 0) := by simpa [y] using hgy
  have hgz' : g.1 t.1.2.2 = pgl29LineEquivFin10 (some 1) := by simpa [z] using hgz
  rw [hgx', hgy', hgz']

/-- The componentwise action of `PGL29Natural` is transitive on ordered
triples.  If `g` and `h` normalize the source and target respectively, then
`h⁻¹g` carries the source to the target. -/
instance PGL29Natural_orderedTriple_isPretransitive :
    MulAction.IsPretransitive PGL29Natural PGL29OrderedTriple := by
  constructor
  intro t u
  obtain ⟨g, hgt⟩ := PGL29Natural_normalizes_ordered_triple t
  obtain ⟨h, hhu⟩ := PGL29Natural_normalizes_ordered_triple u
  refine ⟨h⁻¹ * g, ?_⟩
  rw [mul_smul, hgt, ← hhu, inv_smul_smul]

/-- Orbit--stabilizer cardinal reduction used by the three-transitivity route.
For the action on ordered distinct triples, `hcard` is `10 · 9 · 8 = 720`;
pretransitivity is exactly transitivity on those triples.  Thus this theorem
turns the action statement into the required divisibility without enumerating
the group. -/
theorem card_dvd_of_pretransitive_action_of_card_720
    (G Ω : Type) [Group G] [Finite G] [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] [Nonempty Ω]
    (hcard : Nat.card Ω = 720) : 720 ∣ Nat.card G := by
  let b : Ω := Classical.choice (inferInstance : Nonempty Ω)
  let H := MulAction.stabilizer G b
  have horbit : Nat.card Ω = Nat.card ↥(MulAction.orbit G b) := by
    rw [MulAction.orbit_eq_univ]
    exact (Nat.card_congr (Equiv.Set.univ Ω)).symm
  have hindex : Nat.card ↥(MulAction.orbit G b) = H.index := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G b)]
    exact H.index_eq_card.symm
  rw [← hcard, horbit, hindex]
  exact ⟨Nat.card H, H.index_mul_card.symm⟩

/-- Concrete specialization of the orbit--stabilizer reduction to the named
`PGL(2,9)` action.  Supplying its pretransitive ordered-triple action and the
independently proved `10·9·8` cardinal identity yields `720 ∣ |G|`. -/
theorem PGL29Natural_card_dvd_of_ordered_triple_action
    (OrderedTriple : Type) [MulAction PGL29Natural OrderedTriple]
    [MulAction.IsPretransitive PGL29Natural OrderedTriple]
    [Nonempty OrderedTriple] [Finite OrderedTriple]
    (hcard : Nat.card OrderedTriple = 720) :
    720 ∣ Nat.card PGL29Natural :=
  card_dvd_of_pretransitive_action_of_card_720
    PGL29Natural OrderedTriple hcard

/-- The named natural group has order divisible by `10 · 9 · 8`, with no action
or cardinality hypotheses left to supply. -/
theorem PGL29Natural_card_dvd_720 : 720 ∣ Nat.card PGL29Natural := by
  letI : Nonempty PGL29OrderedTriple := ⟨PGL29StandardOrderedTriple⟩
  letI : Finite PGL29OrderedTriple :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact PGL29Natural_card_dvd_of_ordered_triple_action
    PGL29OrderedTriple card_PGL29OrderedTriple

/-- Consequently the index of the named group in `S₁₀` divides
`10! / (10 · 9 · 8) = 5040`. -/
theorem PGL29Natural_index_dvd_5040 : PGL29Natural.index ∣ 5040 := by
  obtain ⟨k, hk⟩ := PGL29Natural_card_dvd_720
  have hperm : Nat.card (Equiv.Perm (Fin 10)) = 3628800 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have hgroup : Nat.card PGL29Natural * PGL29Natural.index = 3628800 := by
    rw [PGL29Natural.card_mul_index, hperm]
  have hmul : 720 * (k * PGL29Natural.index) = 720 * 5040 := by
    calc
      720 * (k * PGL29Natural.index) = (720 * k) * PGL29Natural.index := by
        rw [mul_assoc]
      _ = Nat.card PGL29Natural * PGL29Natural.index := by rw [← hk]
      _ = 3628800 := hgroup
      _ = 720 * 5040 := by norm_num
  have hki : k * PGL29Natural.index = 5040 :=
    Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  exact ⟨k, by simpa [mul_comm] using hki.symm⟩

/-! ### Height of the degree-ten overgroup interval -/

/-- The index factorization bounds every strict overgroup chain above the named
`PGL(2,9)` action by eight steps. -/
theorem PGL29Natural_overgroup_rank_le_eight :
    factorMultiplicity PGL29Natural.index ≤ 8 := by
  apply le_trans (factorMultiplicity_le_of_dvd
    (subgroupIndex_ne_zero PGL29Natural) (by norm_num)
    PGL29Natural_index_dvd_5040)
  have h5040 : (5040 : Nat).factorization =
      Finsupp.single 2 4 + Finsupp.single 3 2 +
        Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (5040 : Nat) = ((2 ^ 4 * 3 ^ 2) * 5 ^ 1) * 7 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, h5040]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

/-- Every nonconstant Boolean row is moved by a nonidentity element of the
actual named group.  The witness is obtained by moving a point in its support
to a point outside its support, using the preceding explicit transitivity. -/
theorem PGL29Natural_nontrivial_layer_motion
    (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (x : BoolSeq 10)
    (hx : x.lambda.card = k) :
    ∃ σ : Equiv.Perm (Fin 10),
      σ ∈ PGL29Natural ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  have hne : x.lambda.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have : k = 0 := by simpa [he] using hx.symm
    omega
  obtain ⟨i, hi⟩ := hne
  have hcardlt : x.lambda.card < Fintype.card (Fin 10) := by
    simpa [hx] using (show k < 10 by omega)
  have hnall : x.lambda ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    simp at this
    omega
  obtain ⟨j, hj⟩ : ∃ j : Fin 10, j ∉ x.lambda := by
    simpa [Finset.eq_univ_iff_forall] using hnall
  obtain ⟨σ, hσG, hσji⟩ := PGL29Natural_transitive j i
  refine ⟨σ, hσG, ?_, ?_⟩
  · intro hσ
    have hji : j = i := by simpa [hσ] using hσji
    exact hj (hji ▸ hi)
  · intro heq
    have hback : σ.symm i = j := by
      apply σ.injective
      simpa using hσji.symm
    have hmem : j ∈ (x.rightAct σ).lambda := by
      rw [BoolSeq.lambda_rightAct]
      exact Finset.mem_map.mpr ⟨i, hi, hback⟩
    rw [heq] at hmem
    exact hj hmem

/-- Correct terminal shape after the semantic audit.  Set-transitivity supplies
only the relation obstruction above; this is the actual outstanding listed
leaf consumed by `PrimitiveCompiler.listed`. -/
def PGL29ActualListedTerminal : Prop :=
  Representable PGL29Natural → SymmetryBreakingFixedPointRepresentable PGL29Natural

/-! ### Degree-ten Hamming-layer surgery interface

The layer symmetry and surgery definitions are imported from the generic core in
`PrimitivePSL28`; the descent below is their degree-ten specialization.  The
numerical budget is eight retained layers, leaving one of the nine movable
layers available.
-/

/-- All eleven Hamming layers recover the full symmetry group on degree ten. -/
theorem sym_eq_retainedLayerSym_range_eleven
    (base : BoolSeq 10 → BoolSeq 10) :
    Sym base = retainedLayerSym base (List.range 11) := by
  apply le_antisymm
  · intro σ hσ
    rw [mem_retainedLayerSym_iff]
    intro k _ x _
    exact hσ x
  · intro σ hσ x
    rw [mem_retainedLayerSym_iff] at hσ
    have hxle : x.lambda.card ≤ 10 := by
      simpa using x.lambda.card_le_univ
    exact hσ x.lambda.card (by simp; omega) x rfl

/-- Sequential intersection with degree-ten Hamming-layer symmetry groups. -/
def descendPGL29LayerSym (base : BoolSeq 10 → BoolSeq 10) :
    Subgroup (Equiv.Perm (Fin 10)) → List Nat →
      Subgroup (Equiv.Perm (Fin 10))
  | H, [] => H
  | H, k :: ks => descendPGL29LayerSym base (H ⊓ layerSym base k) ks

theorem descendPGL29LayerSym_eq_inf_retained
    (base : BoolSeq 10 → BoolSeq 10)
    (H : Subgroup (Equiv.Perm (Fin 10))) (layers : List Nat) :
    descendPGL29LayerSym base H layers = H ⊓ retainedLayerSym base layers := by
  induction layers generalizing H with
  | nil => simp [descendPGL29LayerSym, retainedLayerSym]
  | cons k ks ih =>
      rw [descendPGL29LayerSym, ih, retainedLayerSym]
      simp only [inf_assoc, inf_left_comm, inf_comm]

theorem descendPGL29LayerSym_top (base : BoolSeq 10 → BoolSeq 10)
    (layers : List Nat) :
    descendPGL29LayerSym base ⊤ layers = retainedLayerSym base layers := by
  rw [descendPGL29LayerSym_eq_inf_retained]
  simp

/-- The represented target remains in every intermediate greedy intersection. -/
theorem PGL29Natural_le_descendLayerSym
    (base : BoolSeq 10 → BoolSeq 10) (hbase : Sym base = PGL29Natural)
    (H : Subgroup (Equiv.Perm (Fin 10))) (hGH : PGL29Natural ≤ H)
    (layers : List Nat) :
    PGL29Natural ≤ descendPGL29LayerSym base H layers := by
  induction layers generalizing H with
  | nil => simpa [descendPGL29LayerSym]
  | cons k ks ih =>
      apply ih (H := H ⊓ layerSym base k)
      refine le_inf hGH ?_
      intro σ hσ x _
      have : σ ∈ Sym base := by simpa [hbase]
      exact this x

/-- A proper current overgroup is strictly reduced by one of the eleven tests. -/
theorem exists_strict_PGL29_hamming_descent
    (base : BoolSeq 10 → BoolSeq 10) (hbase : Sym base = PGL29Natural)
    (H : Subgroup (Equiv.Perm (Fin 10))) (hGH : PGL29Natural ≤ H)
    (hne : H ≠ PGL29Natural) :
    ∃ k ∈ List.range 11, H ⊓ layerSym base k < H := by
  classical
  by_contra h
  push_neg at h
  have hHlayer : ∀ k ∈ List.range 11, H ≤ layerSym base k := by
    intro k hk
    have hle : H ⊓ layerSym base k ≤ H := inf_le_left
    have hnlt : ¬ H ⊓ layerSym base k < H := h k hk
    have heq : H ⊓ layerSym base k = H := by
      apply le_antisymm hle
      by_contra hnle
      have hne' : H ⊓ layerSym base k ≠ H := by
        intro heq
        apply hnle
        rw [heq]
      exact hnlt (lt_of_le_of_ne hle hne')
    rw [← heq]
    exact inf_le_right
  have hHall : H ≤ retainedLayerSym base (List.range 11) := by
    intro σ hσ
    rw [mem_retainedLayerSym_iff]
    intro k hk
    exact hHlayer k hk hσ
  have hHG : H ≤ PGL29Natural := by
    rw [← hbase, sym_eq_retainedLayerSym_range_eleven]
    exact hHall
  exact hne (le_antisymm hHG hGH)

/-- Greedy extraction, measured by the imported prime-factor multiplicity. -/
theorem exists_greedy_PGL29_retained_layers_from
    (base : BoolSeq 10 → BoolSeq 10) (hbase : Sym base = PGL29Natural)
    (H : Subgroup (Equiv.Perm (Fin 10))) (hGH : PGL29Natural ≤ H) :
    ∃ layers : List Nat,
      descendPGL29LayerSym base H layers = PGL29Natural ∧
      layers.length ≤ factorMultiplicity PGL29Natural.index -
        factorMultiplicity H.index := by
  classical
  let rG := factorMultiplicity PGL29Natural.index
  have aux : ∀ d : Nat, ∀ K : Subgroup (Equiv.Perm (Fin 10)),
      PGL29Natural ≤ K → rG - factorMultiplicity K.index = d →
      ∃ layers : List Nat,
        descendPGL29LayerSym base K layers = PGL29Natural ∧
          layers.length ≤ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro K hGK hd
      by_cases hKG : K = PGL29Natural
      · subst K
        exact ⟨[], by simp [descendPGL29LayerSym], by simp⟩
      · obtain ⟨k, _hk, hstrict⟩ :=
          exists_strict_PGL29_hamming_descent base hbase K hGK hKG
        let K' := K ⊓ layerSym base k
        have hGK' : PGL29Natural ≤ K' :=
          PGL29Natural_le_descendLayerSym base hbase K hGK [k]
        have hrise : factorMultiplicity K.index < factorMultiplicity K'.index :=
          factorMultiplicity_index_lt_of_strictSubgroup hstrict
        have hrK' : factorMultiplicity K'.index ≤ rG := by
          apply factorMultiplicity_le_of_dvd (subgroupIndex_ne_zero K')
            (subgroupIndex_ne_zero PGL29Natural)
          exact Subgroup.index_dvd_of_le hGK'
        have hdiff : rG - factorMultiplicity K'.index < d := by omega
        obtain ⟨layers, hend, hlen⟩ :=
          ih (rG - factorMultiplicity K'.index) hdiff K' hGK' rfl
        refine ⟨k :: layers, ?_, by simp; omega⟩
        simpa [descendPGL29LayerSym, K'] using hend
  exact aux (rG - factorMultiplicity H.index) H hGH rfl

/-- The index bound automatically supplies an exact list of at most eight tests. -/
theorem PGL29Natural_exists_eight_retained_layers
    (base : BoolSeq 10 → BoolSeq 10) (hbase : Sym base = PGL29Natural) :
    ∃ layers : List Nat,
      layers.length ≤ 8 ∧ retainedLayerSym base layers = PGL29Natural := by
  obtain ⟨layers, hend, hlen⟩ :=
    exists_greedy_PGL29_retained_layers_from base hbase ⊤ le_top
  refine ⟨layers, ?_, ?_⟩
  · have htop : factorMultiplicity
        (⊤ : Subgroup (Equiv.Perm (Fin 10))).index = 0 := by
      have hi : (⊤ : Subgroup (Equiv.Perm (Fin 10))).index = 1 := by simp
      rw [hi, factorMultiplicity, Nat.factorization_one]
      rfl
    rw [htop, Nat.sub_zero] at hlen
    exact hlen.trans PGL29Natural_overgroup_rank_le_eight
  · rw [← descendPGL29LayerSym_top]
    exact hend

/-- A list of at most eight tests misses one of the nine nonconstant layers. -/
theorem omitted_PGL29_nontrivial_layer
    (layers : List Nat) (hlen : layers.length ≤ 8) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 9 ∧ k ∉ layers := by
  classical
  by_contra h
  push_neg at h
  have hsub : Finset.Icc 1 9 ⊆ layers.toFinset := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simpa using h k hk.1 hk.2
  have hcard := Finset.card_le_card hsub
  have hto : layers.toFinset.card ≤ layers.length :=
    List.toFinset_card_le layers
  norm_num at hcard
  omega

/-- Degree-ten specialization of the reusable exact-FixedPointFree retained-layer
surgery.  Point motion is discharged by the named projective action. -/
theorem PGL29Natural_symmetryBreakingFixedPoint_of_retained_layers
    (base : BoolSeq 10 → BoolSeq 10)
    (hbaseSym : Sym base = PGL29Natural)
    (hbaseFixedPointFree : FixedPointFree base)
    (layers : List Nat) (hlen : layers.length ≤ 8)
    (hretain : retainedLayerSym base layers = PGL29Natural)
    (hinhabit : ∀ k : Nat, 1 ≤ k → k ≤ 9 →
      ∃ x : BoolSeq 10, x.lambda.card = k) :
    SymmetryBreakingFixedPointRepresentable PGL29Natural := by
  obtain ⟨k, hk1, hk9, hknot⟩ := omitted_PGL29_nontrivial_layer layers hlen
  exact symmetryBreakingFixedPointRepresentable_of_exact_fixedPointFree_retained_layers PGL29Natural base
    hbaseSym hbaseFixedPointFree layers k hknot hretain (hinhabit k hk1 hk9)
      (PGL29Natural_nontrivial_layer_motion k hk1 hk9)

/-- Every nonconstant degree-ten Hamming layer is inhabited. -/
theorem exists_boolSeq10_of_lambda_card
    (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∃ x : BoolSeq 10, x.lambda.card = k := by
  classical
  have hk10 : k ≤ (Finset.univ : Finset (Fin 10)).card := by
    simp
    omega
  obtain ⟨s, _hsu, hscard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 10))) hk10
  let x : BoolSeq 10 := fun i => decide (i ∈ s)
  refine ⟨x, ?_⟩
  have hlambda : x.lambda = s := by
    ext i
    simp [x, BoolSeq.lambda]
  rw [hlambda, hscard]

/-- The natural degree-ten `PGL(2,9)` listed terminal, with no retained-list,
chain, or layer-inhabitation parameters. -/
theorem PGL29_actual_listed_terminal : PGL29ActualListedTerminal := by
  intro hrep
  letI : Fintype PGL29Natural := Fintype.ofFinite PGL29Natural
  exact BooleanFixedPointSymmetry.TailFSurgery.symmetryBreakingFixedPointRepresentable_of_representable_of_exactFixedPointFreeTerminal
      (G := PGL29Natural) hrep fun base  hbaseSym  hbaseFixedPointFree => by
      obtain ⟨layers, hlen, hretain⟩ :=
        PGL29Natural_exists_eight_retained_layers base hbaseSym
      exact PGL29Natural_symmetryBreakingFixedPoint_of_retained_layers base hbaseSym hbaseFixedPointFree
        layers hlen hretain exists_boolSeq10_of_lambda_card

/-- The final FixedPointNormalization dichotomy consumes an eight-test retained-list producer.
This isolates the sole remaining generic index-factor descent obligation. -/
theorem PGL29ActualListedTerminal_of_retained_list
    (hchain : ∀ base : BoolSeq 10 → BoolSeq 10,
      Sym base = PGL29Natural →
      ∃ layers : List Nat, layers.length ≤ 8 ∧
        retainedLayerSym base layers = PGL29Natural)
    (hinhabit : ∀ k : Nat, 1 ≤ k → k ≤ 9 →
      ∃ x : BoolSeq 10, x.lambda.card = k) :
    PGL29ActualListedTerminal := by
  intro hrep
  letI : Fintype PGL29Natural := Fintype.ofFinite PGL29Natural
  exact BooleanFixedPointSymmetry.TailFSurgery.symmetryBreakingFixedPointRepresentable_of_representable_of_exactFixedPointFreeTerminal
      (G := PGL29Natural) hrep fun base  hbaseSym  hbaseFixedPointFree => by
      obtain ⟨layers, hlen, hretain⟩ := hchain base hbaseSym
      exact PGL29Natural_symmetryBreakingFixedPoint_of_retained_layers base hbaseSym hbaseFixedPointFree
        layers hlen hretain hinhabit

/-- Once the two standard action facts are supplied, no relation-terminal proof
can exist for this named action. -/
theorem PGL29Natural_relation_route_obstructed
    (hset : CubeSetTransitive PGL29Natural)
    (hproper : PGL29Natural ≠ ⊤) :
    ¬ ∃ R : Set (BoolSeq 10), relationStabilizer R = PGL29Natural :=
  no_relation_terminal_of_cubeSetTransitive PGL29Natural hset hproper


end

end BooleanFixedPointSymmetry.DanusTransitive

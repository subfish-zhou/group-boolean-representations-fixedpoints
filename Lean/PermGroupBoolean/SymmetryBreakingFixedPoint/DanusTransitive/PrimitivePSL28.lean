import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitiveTerminals
import PermGroupBoolean.FixedPointNormalization.TailFSurgeryAssemble
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Semantic audit of the natural degree-nine `PSL(2,8)` leaf

This is a listed set-transitive exception in the Dalla Volta--Siemons branch.
Therefore its set-transitivity rules out a *relation* terminal; it does not, by
itself, rule out the repository's authoritative `Representable`, which asks for
an equivariant Boolean transition function.  The remaining terminal must have
shape `Representable G → SymmetryBreakingFixedPointRepresentable G`, as in `PrimitiveCompiler.listed`.

The file also pins down a same-ground named action using explicit
fractional-linear generators, not a cardinality-only group identification.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

open BoolSeq

/-- Same orbits on Boolean subsets as the full symmetric group. -/
def CubeSetTransitive {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  BoolSeq.SameOrbitPartition G ⊤

/-- A proper set-transitive group cannot be the full stabilizer of a Boolean
relation.  This is the precise obstruction to routing `PSL(2,8)` through
`symmetryBreakingFixedPointRepresentable_of_transitive_relation`; it deliberately says nothing false
about transition-function `Representable`. -/
theorem no_relation_terminal_of_cubeSetTransitive {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hset : CubeSetTransitive G) (hproper : G ≠ ⊤) :
    ¬ ∃ R : Set (BoolSeq n), relationStabilizer R = G := by
  rintro ⟨R, hR⟩
  apply hproper
  rw [← hR]
  apply top_unique
  intro σ _ x
  have hx : x.rightAct σ ∈ BoolSeq.RightOrbit (⊤ : Subgroup (Equiv.Perm (Fin n))) x :=
    ⟨⟨σ, by trivial⟩, rfl⟩
  rw [← hset x] at hx
  obtain ⟨γ, hγ⟩ := hx
  have hγstab : (γ : Equiv.Perm (Fin n)) ∈ relationStabilizer R := by
    simpa [hR] using γ.property
  rw [hγ]
  exact hγstab x

noncomputable section

local instance psl28NaturalFintypeF8 : Fintype (GaloisField 2 3) := Fintype.ofFinite _

abbrev F8 := GaloisField 2 3
abbrev PSL28ProjectiveLine := Option F8

/-- The projective line over `F_8` has nine points. -/
theorem card_PSL28ProjectiveLine : Fintype.card PSL28ProjectiveLine = 9 := by
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card,
    GaloisField.card 2 3 (by decide)]
  norm_num

/-- A fixed relabelling of `P¹(F₈)` onto the repository's `Fin 9` ground. -/
noncomputable def psl28LineEquivFin9 : PSL28ProjectiveLine ≃ Fin 9 :=
  (Fintype.equivFin PSL28ProjectiveLine).trans
    (finCongr card_PSL28ProjectiveLine)

/-- Translation `z ↦ z+a`, fixing infinity. -/
noncomputable def psl28Translation (a : F8) : Equiv.Perm PSL28ProjectiveLine :=
  Equiv.optionCongr (Equiv.addRight a)

/-- Dilation `z ↦ u*z`, fixing infinity (`u` is a unit). -/
noncomputable def psl28Dilation (u : F8ˣ) : Equiv.Perm PSL28ProjectiveLine :=
  Equiv.optionCongr
    { toFun := fun x => (u : F8) * x
      invFun := fun x => (↑u⁻¹ : F8) * x
      left_inv := by intro x; simp [← mul_assoc]
      right_inv := by intro x; simp [← mul_assoc] }

private noncomputable def psl28InvPoint : PSL28ProjectiveLine → PSL28ProjectiveLine := by
  classical
  exact fun z => match z with
    | none => some 0
    | some x => if x = 0 then none else some x⁻¹

private theorem psl28InvPoint_involutive : Function.Involutive psl28InvPoint := by
  classical
  intro z
  rcases z with _ | x
  · simp [psl28InvPoint]
  · by_cases hx : x = 0
    · simp [psl28InvPoint, hx]
    · simp [psl28InvPoint, hx, inv_ne_zero hx]

/-- Fractional-linear inversion `z ↦ 1/z`, interchanging zero and infinity. -/
noncomputable def psl28Inversion : Equiv.Perm PSL28ProjectiveLine :=
  { toFun := psl28InvPoint
    invFun := psl28InvPoint
    left_inv := psl28InvPoint_involutive
    right_inv := psl28InvPoint_involutive }

@[simp] theorem psl28Inversion_none : psl28Inversion none = some 0 := by
  simp [psl28Inversion, psl28InvPoint]

@[simp] theorem psl28Inversion_zero : psl28Inversion (some 0) = none := by
  simp [psl28Inversion, psl28InvPoint]

theorem psl28Inversion_some_of_ne_zero (x : F8) (hx : x ≠ 0) :
    psl28Inversion (some x) = some x⁻¹ := by
  simp [psl28Inversion, psl28InvPoint, hx]

/-- Public compatibility form used by the semilinear FPF marker. -/
@[simp] theorem psl28Inversion_some (x : F8) (hx : x ≠ 0) :
    psl28Inversion (some x) = some x⁻¹ :=
  psl28Inversion_some_of_ne_zero x hx

/-- Relabel a projective-line permutation onto `Fin 9`. -/
noncomputable def psl28Relabel (σ : Equiv.Perm PSL28ProjectiveLine) :
    Equiv.Perm (Fin 9) :=
  psl28LineEquivFin9.symm.trans (σ.trans psl28LineEquivFin9)

/-- Explicit fractional-linear generator set: translations, nonzero dilations,
and inversion. -/
noncomputable def PSL28FractionalLinearGenerators : Set (Equiv.Perm (Fin 9)) :=
  ({σ | ∃ a : F8, σ = psl28Relabel (psl28Translation a)} ∪
   {σ | ∃ u : F8ˣ, σ = psl28Relabel (psl28Dilation u)} ∪
   {psl28Relabel psl28Inversion})

/-- The independently named natural degree-nine action.  In characteristic two
`PSL(2,8)=PGL(2,8)`; the generators are the projective transformations attached
to `[[1,a],[0,1]]`, `[[u,0],[0,1]]`, and `[[0,1],[1,0]]`. -/
noncomputable def PSL28Natural : Subgroup (Equiv.Perm (Fin 9)) :=
  Subgroup.closure PSL28FractionalLinearGenerators

/-- Subgroup identification by its explicit fractional-linear generating action,
not by order. -/
theorem PSL28Natural_eq_fractionalLinearClosure :
    PSL28Natural = Subgroup.closure PSL28FractionalLinearGenerators := rfl

/-- Every projective translation is genuinely present in the named action. -/
theorem PSL28Natural_translation_mem (a : F8) :
    psl28Relabel (psl28Translation a) ∈ PSL28Natural := by
  apply Subgroup.subset_closure
  exact Or.inl (Or.inl ⟨a, rfl⟩)

/-- Every nonzero projective dilation is genuinely present in the named action. -/
theorem PSL28Natural_dilation_mem (u : F8ˣ) :
    psl28Relabel (psl28Dilation u) ∈ PSL28Natural := by
  apply Subgroup.subset_closure
  exact Or.inl (Or.inr ⟨u, rfl⟩)

/-- Fractional-linear inversion is genuinely present in the named action. -/
theorem PSL28Natural_inversion_mem :
    psl28Relabel psl28Inversion ∈ PSL28Natural := by
  apply Subgroup.subset_closure
  exact Or.inr (Set.mem_singleton _)

/-- The displayed generators act transitively on the nine points.  This is
proved on the projective line itself; no group enumeration is involved. -/
theorem PSL28Natural_transitive (i j : Fin 9) :
    ∃ σ : Equiv.Perm (Fin 9), σ ∈ PSL28Natural ∧ σ i = j := by
  classical
  let x := psl28LineEquivFin9.symm i
  let y := psl28LineEquivFin9.symm j
  have hi : psl28LineEquivFin9 x = i := by simp [x]
  have hj : psl28LineEquivFin9 y = j := by simp [y]
  rcases x with _ | x
  · rcases y with _ | y
    · exact ⟨1, PSL28Natural.one_mem, hi.symm.trans hj⟩
    · let τ := psl28Relabel (psl28Translation y)
      let ι := psl28Relabel psl28Inversion
      refine ⟨τ * ι, PSL28Natural.mul_mem
        (PSL28Natural_translation_mem y) PSL28Natural_inversion_mem, ?_⟩
      rw [← hi, ← hj]
      simp [τ, ι, psl28Relabel, psl28Translation, psl28Inversion,
        psl28InvPoint]
  · rcases y with _ | y
    · let τ := psl28Relabel (psl28Translation (-x))
      let ι := psl28Relabel psl28Inversion
      refine ⟨ι * τ, PSL28Natural.mul_mem PSL28Natural_inversion_mem
        (PSL28Natural_translation_mem (-x)), ?_⟩
      rw [← hi, ← hj]
      simp [τ, ι, psl28Relabel, psl28Translation, psl28Inversion,
        psl28InvPoint]
    · let τ := psl28Relabel (psl28Translation (y - x))
      refine ⟨τ, PSL28Natural_translation_mem (y - x), ?_⟩
      rw [← hi, ← hj]
      simp [τ, psl28Relabel, psl28Translation, sub_eq_add_neg, add_assoc]

/-! ### The ordered-distinct-triple action -/

/-- Ordered triples of distinct points in the natural degree-nine ground. -/
def PSL28OrderedTriple :=
  {t : Fin 9 × Fin 9 × Fin 9 //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}

/-- There are structurally `9 · 8 · 7 = 504` ordered distinct triples. -/
theorem card_PSL28OrderedTriple : Nat.card PSL28OrderedTriple = 504 := by
  classical
  let J (i : Fin 9) := {j : Fin 9 // j ≠ i}
  let K (i : Fin 9) (j : J i) := {k : Fin 9 // k ≠ i ∧ k ≠ j.1}
  let e : PSL28OrderedTriple ≃ Σ i : Fin 9, Σ j : J i, K i j :=
    { toFun := fun t => ⟨t.1.1, ⟨⟨t.1.2.1, t.2.1.symm⟩,
        ⟨t.1.2.2, t.2.2.1.symm, t.2.2.2.symm⟩⟩⟩
      invFun := fun t => ⟨(t.1, t.2.1.1, t.2.2.1),
        t.2.1.2.symm, t.2.2.2.1.symm, t.2.2.2.2.symm⟩
      left_inv := by intro t; rfl
      right_inv := by intro t; rfl }
  letI : Fintype PSL28OrderedTriple := Fintype.ofEquiv _ e.symm
  have hJ (i : Fin 9) : Fintype.card (J i) = 8 := by
    rw [Fintype.card_subtype_compl (fun j : Fin 9 => j = i)]
    simp
  have hK (i : Fin 9) (j : J i) : Fintype.card (K i j) = 7 := by
    rw [Fintype.card_subtype, Finset.filter_and,
      Finset.filter_ne', Finset.filter_ne']
    have heq : (Finset.univ.erase i ∩ Finset.univ.erase j.1 : Finset (Fin 9)) =
        (Finset.univ.erase i).erase j.1 := by ext; simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (by simpa [J] using j.2),
      Finset.card_erase_of_mem (by simp)]
    norm_num
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e,
    Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, hK]
  simp [hJ]

/-- The natural componentwise action on ordered distinct triples. -/
instance : MulAction PSL28Natural PSL28OrderedTriple where
  smul g t :=
    ⟨(g.1 t.1.1, g.1 t.1.2.1, g.1 t.1.2.2),
      g.1.injective.ne t.2.1,
      g.1.injective.ne t.2.2.1,
      g.1.injective.ne t.2.2.2⟩
  one_smul t := by
    apply Subtype.ext
    change (((1 : PSL28Natural).1 t.1.1), ((1 : PSL28Natural).1 t.1.2.1),
      ((1 : PSL28Natural).1 t.1.2.2)) = t.1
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
private theorem psl28_normalize_from_infinity (y z : F8) (hyz : y ≠ z) :
    ∃ g : PSL28Natural,
      g.1 (psl28LineEquivFin9 none) = psl28LineEquivFin9 none ∧
      g.1 (psl28LineEquivFin9 (some y)) = psl28LineEquivFin9 (some 0) ∧
      g.1 (psl28LineEquivFin9 (some z)) = psl28LineEquivFin9 (some 1) := by
  classical
  have hd : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  let u : F8ˣ := Units.mk0 (z - y) hd
  let τ := psl28Relabel (psl28Translation (-y))
  let δ := psl28Relabel (psl28Dilation u⁻¹)
  refine ⟨⟨δ * τ, PSL28Natural.mul_mem
    (PSL28Natural_dilation_mem u⁻¹) (PSL28Natural_translation_mem (-y))⟩, ?_⟩
  simp [δ, τ, psl28Relabel, psl28Translation, psl28Dilation, u,
    sub_eq_add_neg]
  exact inv_mul_cancel₀ (by simpa [sub_eq_add_neg] using hd)

private noncomputable def psl28MoveToInfinity (x : F8) : PSL28Natural :=
  ⟨psl28Relabel psl28Inversion * psl28Relabel (psl28Translation (-x)),
    PSL28Natural.mul_mem PSL28Natural_inversion_mem
      (PSL28Natural_translation_mem (-x))⟩

private theorem psl28MoveToInfinity_self (x : F8) :
    (psl28MoveToInfinity x).1 (psl28LineEquivFin9 (some x)) =
      psl28LineEquivFin9 none := by
  simp [psl28MoveToInfinity, psl28Relabel, psl28Translation,
    psl28Inversion, psl28InvPoint]

private theorem psl28MoveToInfinity_none (x : F8) :
    (psl28MoveToInfinity x).1 (psl28LineEquivFin9 none) =
      psl28LineEquivFin9 (some 0) := by
  simp [psl28MoveToInfinity, psl28Relabel, psl28Translation,
    psl28Inversion, psl28InvPoint]

private theorem psl28MoveToInfinity_other (x y : F8) (h : y ≠ x) :
    (psl28MoveToInfinity x).1 (psl28LineEquivFin9 (some y)) =
      psl28LineEquivFin9 (some (y - x)⁻¹) := by
  have hn : y + -x ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr h
  simp [psl28MoveToInfinity, psl28Relabel, psl28Translation,
    psl28Inversion, psl28InvPoint, sub_eq_add_neg, hn]

/-- Explicit Möbius normal form for every ordered distinct projective triple. -/
theorem PSL28Natural_normalizes_projective_triple
    (x y z : PSL28ProjectiveLine) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ g : PSL28Natural,
      g.1 (psl28LineEquivFin9 x) = psl28LineEquivFin9 none ∧
      g.1 (psl28LineEquivFin9 y) = psl28LineEquivFin9 (some 0) ∧
      g.1 (psl28LineEquivFin9 z) = psl28LineEquivFin9 (some 1) := by
  classical
  rcases x with _ | x
  · rcases y with _ | y
    · exact (hxy rfl).elim
    · rcases z with _ | z
      · exact (hxz rfl).elim
      · exact psl28_normalize_from_infinity y z (by
          intro h; apply hyz; simp [h])
  · let q := psl28MoveToInfinity x
    rcases y with _ | y
    · rcases z with _ | z
      · exact (hyz rfl).elim
      · have hzx : z ≠ x := by intro h; apply hxz; simp [h]
        obtain ⟨g, hg0, hgy, hgz⟩ := psl28_normalize_from_infinity 0 (z - x)⁻¹
          (inv_ne_zero (sub_ne_zero.mpr hzx)).symm
        refine ⟨g * q, ?_⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [psl28MoveToInfinity_self, psl28MoveToInfinity_none,
          psl28MoveToInfinity_other x z hzx, hg0, hgy, hgz]
        simp
    · have hyx : y ≠ x := by intro h; apply hxy; simp [h]
      rcases z with _ | z
      · obtain ⟨g, hg0, hgy, hgz⟩ := psl28_normalize_from_infinity (y - x)⁻¹ 0
          (inv_ne_zero (sub_ne_zero.mpr hyx))
        refine ⟨g * q, ?_⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [psl28MoveToInfinity_self, psl28MoveToInfinity_other x y hyx,
          psl28MoveToInfinity_none, hg0, hgy, hgz]
        simp
      · have hzx : z ≠ x := by intro h; apply hxz; simp [h]
        have hInv : (y - x)⁻¹ ≠ (z - x)⁻¹ := by
          intro h
          have h' : y - x = z - x := inv_injective h
          have hyzF : y = z := by
            apply add_right_cancel (b := -x)
            simpa [sub_eq_add_neg] using h'
          exact hyz (congrArg Option.some hyzF)
        obtain ⟨g, hg0, hgy, hgz⟩ := psl28_normalize_from_infinity
          (y - x)⁻¹ (z - x)⁻¹ hInv
        refine ⟨g * q, ?_⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rw [psl28MoveToInfinity_self, psl28MoveToInfinity_other x y hyx,
          psl28MoveToInfinity_other x z hzx, hg0, hgy, hgz]
        simp

/-- The distinguished ordered triple `(∞, 0, 1)`. -/
noncomputable def PSL28StandardOrderedTriple : PSL28OrderedTriple :=
  ⟨(psl28LineEquivFin9 none, psl28LineEquivFin9 (some 0),
      psl28LineEquivFin9 (some 1)), by simp⟩

/-- Every ordered distinct triple is carried to `(∞, 0, 1)` by an element of
`PSL28Natural`. -/
theorem PSL28Natural_normalizes_ordered_triple (t : PSL28OrderedTriple) :
    ∃ g : PSL28Natural, g • t = PSL28StandardOrderedTriple := by
  classical
  let x := psl28LineEquivFin9.symm t.1.1
  let y := psl28LineEquivFin9.symm t.1.2.1
  let z := psl28LineEquivFin9.symm t.1.2.2
  have hxy : x ≠ y := by
    intro h
    apply t.2.1
    simpa [x, y] using congrArg psl28LineEquivFin9 h
  have hxz : x ≠ z := by
    intro h
    apply t.2.2.1
    simpa [x, z] using congrArg psl28LineEquivFin9 h
  have hyz : y ≠ z := by
    intro h
    apply t.2.2.2
    simpa [y, z] using congrArg psl28LineEquivFin9 h
  obtain ⟨g, hgx, hgy, hgz⟩ :=
    PSL28Natural_normalizes_projective_triple x y z hxy hxz hyz
  refine ⟨g, Subtype.ext ?_⟩
  change (g.1 t.1.1, g.1 t.1.2.1, g.1 t.1.2.2) =
    (psl28LineEquivFin9 none, psl28LineEquivFin9 (some 0),
      psl28LineEquivFin9 (some 1))
  have hgx' : g.1 t.1.1 = psl28LineEquivFin9 none := by simpa [x] using hgx
  have hgy' : g.1 t.1.2.1 = psl28LineEquivFin9 (some 0) := by simpa [y] using hgy
  have hgz' : g.1 t.1.2.2 = psl28LineEquivFin9 (some 1) := by simpa [z] using hgz
  rw [hgx', hgy', hgz']

/-- The componentwise action of `PSL28Natural` is transitive on ordered
triples.  If `g` and `h` normalize the source and target respectively, then
`h⁻¹g` carries the source to the target. -/
instance PSL28Natural_orderedTriple_isPretransitive :
    MulAction.IsPretransitive PSL28Natural PSL28OrderedTriple := by
  constructor
  intro t u
  obtain ⟨g, hgt⟩ := PSL28Natural_normalizes_ordered_triple t
  obtain ⟨h, hhu⟩ := PSL28Natural_normalizes_ordered_triple u
  refine ⟨h⁻¹ * g, ?_⟩
  rw [mul_smul, hgt, ← hhu, inv_smul_smul]

/-- Orbit--stabilizer cardinal reduction used by the three-transitivity route.
For the action on ordered distinct triples, `hcard` is `9 · 8 · 7 = 504`;
pretransitivity is exactly transitivity on those triples.  Thus this theorem
turns the action statement into the required divisibility without enumerating
the group. -/
theorem card_dvd_of_pretransitive_action_of_card_504
    (G Ω : Type) [Group G] [Finite G] [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] [Nonempty Ω]
    (hcard : Nat.card Ω = 504) : 504 ∣ Nat.card G := by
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
`PSL(2,8)` action.  Supplying its pretransitive ordered-triple action and the
independently proved `9·8·7` cardinal identity yields `504 ∣ |G|`. -/
theorem PSL28Natural_card_dvd_of_ordered_triple_action
    (OrderedTriple : Type) [MulAction PSL28Natural OrderedTriple]
    [MulAction.IsPretransitive PSL28Natural OrderedTriple]
    [Nonempty OrderedTriple] [Finite OrderedTriple]
    (hcard : Nat.card OrderedTriple = 504) :
    504 ∣ Nat.card PSL28Natural :=
  card_dvd_of_pretransitive_action_of_card_504
    PSL28Natural OrderedTriple hcard

/-- The named natural group has order divisible by `9 · 8 · 7`, with no action
or cardinality hypotheses left to supply. -/
theorem PSL28Natural_card_dvd_504 : 504 ∣ Nat.card PSL28Natural := by
  letI : Nonempty PSL28OrderedTriple := ⟨PSL28StandardOrderedTriple⟩
  letI : Finite PSL28OrderedTriple :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact PSL28Natural_card_dvd_of_ordered_triple_action
    PSL28OrderedTriple card_PSL28OrderedTriple

/-- Consequently the index of the named group in `S₉` divides
`9! / (9 · 8 · 7) = 720`. -/
theorem PSL28Natural_index_dvd_720 : PSL28Natural.index ∣ 720 := by
  obtain ⟨k, hk⟩ := PSL28Natural_card_dvd_504
  have hperm : Nat.card (Equiv.Perm (Fin 9)) = 362880 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have hgroup : Nat.card PSL28Natural * PSL28Natural.index = 362880 := by
    rw [PSL28Natural.card_mul_index, hperm]
  have hmul : 504 * (k * PSL28Natural.index) = 504 * 720 := by
    calc
      504 * (k * PSL28Natural.index) = (504 * k) * PSL28Natural.index := by
        rw [mul_assoc]
      _ = Nat.card PSL28Natural * PSL28Natural.index := by rw [← hk]
      _ = 362880 := hgroup
      _ = 504 * 720 := by norm_num
  have hki : k * PSL28Natural.index = 720 :=
    Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  exact ⟨k, by simpa [mul_comm] using hki.symm⟩

/-! ### The height of the overgroup interval -/

/-- The total number of prime factors, with multiplicity. -/
def factorMultiplicity (m : Nat) : Nat :=
  m.factorization.sum fun _ e => e

theorem factorMultiplicity_mul {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    factorMultiplicity (a * b) = factorMultiplicity a + factorMultiplicity b := by
  rw [factorMultiplicity, Nat.factorization_mul ha hb]
  simpa [factorMultiplicity] using
    (Finsupp.sum_add_index (f := a.factorization) (g := b.factorization)
      (h := fun _ e => e) (by simp) (by simp))

theorem factorMultiplicity_pos {m : Nat} (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    0 < factorMultiplicity m := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hfac : m.factorization ≠ 0 := by
    intro hzero
    have hz : m.factorization p = 0 := by rw [hzero]; rfl
    rw [Nat.factorization_eq_zero_iff] at hz
    rcases hz with h | h | h
    · exact h hp
    · exact h hpm
    · exact hm0 h
  apply Finsupp.sum_pos
  · intro p hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  · exact hfac

theorem factorMultiplicity_le_of_dvd {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) : factorMultiplicity a ≤ factorMultiplicity b := by
  obtain ⟨c, hc⟩ := hab
  have hc0 : c ≠ 0 := by
    intro h
    subst c
    simp at hc
    exact hb hc
  rw [hc, factorMultiplicity_mul ha hc0]
  exact Nat.le_add_right _ _

theorem factorMultiplicity_lt_of_proper_dvd {a b : Nat}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) (hne : a ≠ b) :
    factorMultiplicity a < factorMultiplicity b := by
  obtain ⟨c, hc⟩ := hab
  have hc0 : c ≠ 0 := by
    intro h
    subst c
    simp at hc
    exact hb hc
  have hc1 : c ≠ 1 := by
    intro h
    subst c
    apply hne
    simpa using hc.symm
  rw [hc, factorMultiplicity_mul ha hc0]
  exact Nat.lt_add_of_pos_right (factorMultiplicity_pos hc0 hc1)

/-- An index in a finite ambient group is nonzero. -/
theorem subgroupIndex_ne_zero {Γ : Type} [Group Γ] [Finite Γ]
    (H : Subgroup Γ) : H.index ≠ 0 := by
  intro h
  have hc := H.index_mul_card
  rw [h, zero_mul] at hc
  exact Nat.card_pos.ne' hc.symm

/-- Proper inclusion of finite subgroups strictly decreases ambient index. -/
theorem index_lt_of_strictOvergroup {Γ : Type} [Group Γ] [Finite Γ]
    {H K : Subgroup Γ} (hHK : H < K) : K.index < H.index := by
  have hcard : Nat.card H < Nat.card K :=
    Set.Finite.card_lt_card
      (show (K : Set Γ).Finite from Set.toFinite _) hHK
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hKpos : 0 < K.index := Nat.pos_of_ne_zero (subgroupIndex_ne_zero K)
  have hmul : Nat.card H * K.index < Nat.card H * H.index := by
    calc
      Nat.card H * K.index < Nat.card K * K.index :=
        (Nat.mul_lt_mul_right hKpos).mpr hcard
      _ = Nat.card Γ := K.card_mul_index
      _ = Nat.card H * H.index := H.card_mul_index.symm
  exact (Nat.mul_lt_mul_left hHpos).mp hmul

/-- The prime-factor rank of the index strictly rises at every strict downward
step in a finite subgroup interval. -/
theorem factorMultiplicity_index_lt_of_strictSubgroup
    {Γ : Type} [Group Γ] [Finite Γ] {H K : Subgroup Γ} (hHK : H < K) :
    factorMultiplicity K.index < factorMultiplicity H.index := by
  apply factorMultiplicity_lt_of_proper_dvd (subgroupIndex_ne_zero K)
    (subgroupIndex_ne_zero H) (Subgroup.index_dvd_of_le hHK.le)
  exact ne_of_lt (index_lt_of_strictOvergroup hHK)

/-- The actual `PSL(2,8)` overgroup interval has strict-chain height at most
seven.  This is the factor-multiplicity argument from `index ∣ 720`; no list of
divisors or subgroup enumeration is used. -/
theorem PSL28Natural_overgroup_rank_le_seven :
    factorMultiplicity PSL28Natural.index ≤ 7 := by
  apply le_trans (factorMultiplicity_le_of_dvd
    (subgroupIndex_ne_zero PSL28Natural) (by norm_num)
    PSL28Natural_index_dvd_720)
  have h720 : (720 : Nat).factorization =
      Finsupp.single 2 4 + Finsupp.single 3 2 + Finsupp.single 5 1 := by
    rw [show (720 : Nat) = (2 ^ 4 * 3 ^ 2) * 5 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, h720]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

/-- Every nonconstant Boolean row is moved by a nonidentity element of the
actual named group.  The witness is obtained by moving a point in its support
to a point outside its support, using the preceding explicit transitivity. -/
theorem PSL28Natural_nontrivial_layer_motion
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (x : BoolSeq 9)
    (hx : x.lambda.card = k) :
    ∃ σ : Equiv.Perm (Fin 9),
      σ ∈ PSL28Natural ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  have hne : x.lambda.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have : k = 0 := by simpa [he] using hx.symm
    omega
  obtain ⟨i, hi⟩ := hne
  have hcardlt : x.lambda.card < Fintype.card (Fin 9) := by
    simpa [hx] using (show k < 9 by omega)
  have hnall : x.lambda ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    simp at this
    omega
  obtain ⟨j, hj⟩ : ∃ j : Fin 9, j ∉ x.lambda := by
    simpa [Finset.eq_univ_iff_forall] using hnall
  obtain ⟨σ, hσG, hσji⟩ := PSL28Natural_transitive j i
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
def PSL28ActualListedTerminal : Prop :=
  Representable PSL28Natural → SymmetryBreakingFixedPointRepresentable PSL28Natural

/-- Once the two standard action facts are supplied, no relation-terminal proof
can exist for this named action. -/
theorem PSL28Natural_relation_route_obstructed
    (hset : CubeSetTransitive PSL28Natural)
    (hproper : PSL28Natural ≠ ⊤) :
    ¬ ∃ R : Set (BoolSeq 9), relationStabilizer R = PSL28Natural :=
  no_relation_terminal_of_cubeSetTransitive PSL28Natural hset hproper

/-! ## Finite-overgroup-chain transition surgery

This is independent of the failed relation route.  The former version of this
section incorrectly specialized a *maximal-subgroup* lemma to `PSL(2,8)`.
That group is not maximal in `S₉`: the field automorphism gives the genuine
chain `PSL(2,8) < PΓL(2,8) < A₉ < S₉`.

The corrected argument retains several Hamming layers.  A finite bound on the
height of the overgroup interval greedily supplies a short list whose local
symmetries intersect to exactly `G`; a different layer is then fixed.  The
specific PSL terminal below consequently asks for the honest depth-three
classification fact, rather than false maximality.
-/

/-- Symmetries of a transition function tested only on one Hamming layer. -/
def layerSym {n : Nat} (f : BoolSeq n → BoolSeq n) (k : Nat) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, x.lambda.card = k →
    f (x.rightAct σ) = (f x).rightAct σ}
  one_mem' := by intro x _; simp
  mul_mem' := by
    intro σ τ hσ hτ x hx
    rw [BoolSeq.rightAct_mul,
      hτ (x.rightAct σ) (by simpa [BoolSeq.lambda_rightAct] using hx),
      hσ x hx, ← BoolSeq.rightAct_mul]
  inv_mem' := by
    intro σ hσ x hx
    have hw : (x.rightAct σ⁻¹).lambda.card = k := by
      simpa [BoolSeq.lambda_rightAct] using hx
    have h := hσ (x.rightAct σ⁻¹) hw
    rw [← BoolSeq.rightAct_mul, inv_mul_cancel,
      BoolSeq.rightAct_one_perm] at h
    have h' := congrArg (fun y => y.rightAct σ⁻¹) h
    simp only [← BoolSeq.rightAct_mul] at h'
    rw [mul_inv_cancel, BoolSeq.rightAct_one_perm] at h'
    exact h'.symm

/-- Replace precisely one Hamming layer by identity. -/
def fixLayer {n : Nat} (f : BoolSeq n → BoolSeq n) (k : Nat) :
    BoolSeq n → BoolSeq n := fun x =>
  if x.lambda.card = k then x else f x

/-- Intersection of the local symmetry groups on a finite retained list. -/
def retainedLayerSym {n : Nat} (f : BoolSeq n → BoolSeq n) :
    List Nat → Subgroup (Equiv.Perm (Fin n))
  | [] => ⊤
  | k :: ks => layerSym f k ⊓ retainedLayerSym f ks

/-- Membership in a retained intersection is exactly membership in every listed
local symmetry group. -/
theorem mem_retainedLayerSym_iff {n : Nat} (f : BoolSeq n → BoolSeq n)
    (layers : List Nat) (σ : Equiv.Perm (Fin n)) :
    σ ∈ retainedLayerSym f layers ↔ ∀ k ∈ layers, σ ∈ layerSym f k := by
  induction layers with
  | nil => simp [retainedLayerSym]
  | cons k ks ih => simp [retainedLayerSym, ih]

/-- All ten Hamming layers, including the two constant layers, recover the full
symmetry group of a Boolean transition function. -/
theorem sym_eq_retainedLayerSym_range_ten (base : BoolSeq 9 → BoolSeq 9) :
    Sym base = retainedLayerSym base (List.range 10) := by
  apply le_antisymm
  · intro σ hσ
    rw [mem_retainedLayerSym_iff]
    intro k _ x _
    exact hσ x
  · intro σ hσ x
    rw [mem_retainedLayerSym_iff] at hσ
    have hxle : x.lambda.card ≤ 9 := by
      simpa using x.lambda.card_le_univ
    exact hσ x.lambda.card (by simp; omega) x rfl

/-- Sequentially intersect a current overgroup with selected Hamming-layer
symmetry groups. -/
def descendLayerSym (base : BoolSeq 9 → BoolSeq 9) :
    Subgroup (Equiv.Perm (Fin 9)) → List Nat → Subgroup (Equiv.Perm (Fin 9))
  | H, [] => H
  | H, k :: ks => descendLayerSym base (H ⊓ layerSym base k) ks

theorem descendLayerSym_eq_inf_retained (base : BoolSeq 9 → BoolSeq 9)
    (H : Subgroup (Equiv.Perm (Fin 9))) (layers : List Nat) :
    descendLayerSym base H layers = H ⊓ retainedLayerSym base layers := by
  induction layers generalizing H with
  | nil => simp [descendLayerSym, retainedLayerSym]
  | cons k ks ih =>
      rw [descendLayerSym, ih, retainedLayerSym]
      simp only [inf_assoc, inf_left_comm, inf_comm]

/-- Starting sequential descent at the top is the retained-layer intersection. -/
theorem descendLayerSym_top (base : BoolSeq 9 → BoolSeq 9) (layers : List Nat) :
    descendLayerSym base ⊤ layers = retainedLayerSym base layers := by
  rw [descendLayerSym_eq_inf_retained]
  simp

/-- The target symmetry group remains below every greedy intermediate. -/
theorem target_le_descendLayerSym (base : BoolSeq 9 → BoolSeq 9)
    (hbase : Sym base = PSL28Natural)
    (H : Subgroup (Equiv.Perm (Fin 9))) (hGH : PSL28Natural ≤ H)
    (layers : List Nat) :
    PSL28Natural ≤ descendLayerSym base H layers := by
  induction layers generalizing H with
  | nil => simpa [descendLayerSym]
  | cons k ks ih =>
      apply ih (H := H ⊓ layerSym base k)
      refine le_inf hGH ?_
      intro σ hσ x hx
      have : σ ∈ Sym base := by simpa [hbase]
      exact this x

/-- Unless the current overgroup already is the target, one of the ten Hamming
layers strictly lowers it. -/
theorem exists_strict_hamming_descent (base : BoolSeq 9 → BoolSeq 9)
    (hbase : Sym base = PSL28Natural)
    (H : Subgroup (Equiv.Perm (Fin 9))) (hGH : PSL28Natural ≤ H)
    (hne : H ≠ PSL28Natural) :
    ∃ k ∈ List.range 10, H ⊓ layerSym base k < H := by
  classical
  by_contra h
  push_neg at h
  have hHlayer : ∀ k ∈ List.range 10, H ≤ layerSym base k := by
    intro k hk
    have hle : H ⊓ layerSym base k ≤ H := inf_le_left
    have hnlt : ¬ H ⊓ layerSym base k < H := h k hk
    have heq : H ⊓ layerSym base k = H := by
      apply le_antisymm hle
      by_contra hnle
      have hne : H ⊓ layerSym base k ≠ H := by
        intro heq
        apply hnle
        rw [heq]
      exact hnlt (lt_of_le_of_ne hle hne)
    rw [← heq]
    exact inf_le_right
  have hHall : H ≤ retainedLayerSym base (List.range 10) := by
    intro σ hσ
    rw [mem_retainedLayerSym_iff]
    intro k hk
    exact hHlayer k hk hσ
  have hHG : H ≤ PSL28Natural := by
    rw [← hbase, sym_eq_retainedLayerSym_range_ten]
    exact hHall
  exact hne (le_antisymm hHG hGH)

/-- Greedy Hamming-layer extraction.  Its length is bounded by the increase in
total prime-factor multiplicity between the current overgroup and the target. -/
theorem exists_greedy_retained_layers_from (base : BoolSeq 9 → BoolSeq 9)
    (hbase : Sym base = PSL28Natural)
    (H : Subgroup (Equiv.Perm (Fin 9))) (hGH : PSL28Natural ≤ H) :
    ∃ layers : List Nat,
      descendLayerSym base H layers = PSL28Natural ∧
      layers.length ≤ factorMultiplicity PSL28Natural.index - factorMultiplicity H.index := by
  classical
  let rG := factorMultiplicity PSL28Natural.index
  have hrH : factorMultiplicity H.index ≤ rG := by
    apply factorMultiplicity_le_of_dvd (subgroupIndex_ne_zero H)
      (subgroupIndex_ne_zero PSL28Natural)
    exact Subgroup.index_dvd_of_le hGH
  have aux : ∀ d : Nat, ∀ K : Subgroup (Equiv.Perm (Fin 9)),
      PSL28Natural ≤ K → rG - factorMultiplicity K.index = d →
      ∃ layers : List Nat,
        descendLayerSym base K layers = PSL28Natural ∧ layers.length ≤ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro K hGK hd
      by_cases hKG : K = PSL28Natural
      · subst K
        exact ⟨[], by simp [descendLayerSym], by simp⟩
      · obtain ⟨k, hk, hstrict⟩ :=
          exists_strict_hamming_descent base hbase K hGK hKG
        let K' := K ⊓ layerSym base k
        have hGK' : PSL28Natural ≤ K' :=
          target_le_descendLayerSym base hbase K hGK [k]
        have hrise : factorMultiplicity K.index < factorMultiplicity K'.index := by
          exact factorMultiplicity_index_lt_of_strictSubgroup hstrict
        have hrK' : factorMultiplicity K'.index ≤ rG := by
          apply factorMultiplicity_le_of_dvd (subgroupIndex_ne_zero K')
            (subgroupIndex_ne_zero PSL28Natural)
          exact Subgroup.index_dvd_of_le hGK'
        have hdiff : rG - factorMultiplicity K'.index < d := by omega
        obtain ⟨layers, hend, hlen⟩ :=
          ih (rG - factorMultiplicity K'.index) hdiff K' hGK' rfl
        refine ⟨k :: layers, ?_, by simp; omega⟩
        simpa [descendLayerSym, K'] using hend
  exact aux (rG - factorMultiplicity H.index) H hGH rfl

/-- Applied at the top, greedy extraction supplies at most seven retained
Hamming layers whose exact intersection is the named group. -/
theorem PSL28Natural_exists_seven_retained_layers
    (base : BoolSeq 9 → BoolSeq 9) (hbase : Sym base = PSL28Natural) :
    ∃ layers : List Nat,
      layers.length ≤ 7 ∧ retainedLayerSym base layers = PSL28Natural := by
  obtain ⟨layers, hend, hlen⟩ :=
    exists_greedy_retained_layers_from base hbase ⊤ le_top
  refine ⟨layers, ?_, ?_⟩
  · have htop : factorMultiplicity (⊤ : Subgroup (Equiv.Perm (Fin 9))).index = 0 := by
      have hi : (⊤ : Subgroup (Equiv.Perm (Fin 9))).index = 1 := by simp
      rw [hi, factorMultiplicity, Nat.factorization_one]
      rfl
    rw [htop, Nat.sub_zero] at hlen
    exact hlen.trans PSL28Natural_overgroup_rank_le_seven
  · rw [← descendLayerSym_top]
    exact hend

/-- Fixing an unretained layer preserves all retained local tests. -/
theorem sym_fixLayer_le_retainedLayerSym {n : Nat}
    (f : BoolSeq n → BoolSeq n) (layers : List Nat) (k : Nat)
    (hk : k ∉ layers) :
    Sym (fixLayer f k) ≤ retainedLayerSym f layers := by
  classical
  induction layers with
  | nil => exact le_top
  | cons j js ih =>
      rw [retainedLayerSym]
      intro σ hσ
      constructor
      · intro x hxj
        have hjk : j ≠ k := by
          intro h
          apply hk
          simp [h]
        have hxk : x.lambda.card ≠ k := by simpa [hxj] using hjk
        have hw : (x.rightAct σ).lambda.card = x.lambda.card := by
          simp [BoolSeq.lambda_rightAct]
        simpa [fixLayer, hxk, hw] using hσ x
      · apply ih
        · intro hmem
          exact hk (by simp [hmem])
        · exact hσ

/-- Multi-layer surgery.  Every listed layer is left unchanged, so their
intersection still forces exact symmetry; the unlisted layer `k` is made
pointwise fixed.  Unlike the old one-layer lemma this makes no maximality
assumption. -/
theorem symmetryBreakingFixedPointRepresentable_of_exact_fixedPointFree_retained_layers
    {n : Nat} (G : Subgroup (Equiv.Perm (Fin n)))
    (base : BoolSeq n → BoolSeq n)
    (hbaseSym : Sym base = G) (hbaseFixedPointFree : FixedPointFree base)
    (layers : List Nat) (k : Nat) (hk : k ∉ layers)
    (hretain : retainedLayerSym base layers = G)
    (hinhabit : ∃ x : BoolSeq n, x.lambda.card = k)
    (hmove : ∀ x : BoolSeq n, x.lambda.card = k →
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) :
    SymmetryBreakingFixedPointRepresentable G := by
  classical
  let g := fixLayer base k
  have hGg : G ≤ Sym g := by
    intro σ hσ x
    have hw : (x.rightAct σ).lambda.card = x.lambda.card := by
      simp [BoolSeq.lambda_rightAct]
    have hb : base (x.rightAct σ) = (base x).rightAct σ := by
      have hσ' : σ ∈ Sym base := by simpa [hbaseSym] using hσ
      exact hσ' x
    by_cases hx : x.lambda.card = k
    · simp [g, fixLayer, hx, hw, hb]
    · simp [g, fixLayer, hx, hw, hb]
  have hlocal : Sym g ≤ retainedLayerSym base layers := by
    simpa [g] using sym_fixLayer_le_retainedLayerSym base layers k hk
  have hSymg : Sym g = G := by
    apply le_antisymm
    · simpa [hretain] using hlocal
    · exact hGg
  refine ⟨g, hSymg, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := hinhabit
    exact ⟨x, by simp [g, fixLayer, hx]⟩
  · intro x hx
    have hxk : x.lambda.card = k := by
      by_contra h
      exact hbaseFixedPointFree x (by simpa [g, fixLayer, h] using hx)
    simpa [hSymg] using hmove x hxk

/-- Numerical greedy pigeonhole: a retained list of interval height at most seven
cannot contain all eight nontrivial Hamming layers.  This is the cardinal step
used after the overgroup interval has supplied a list of at most seven strict
drops. -/
theorem omitted_nontrivial_layer_of_intervalHeight_le_seven
    (layers : List Nat) (hlen : layers.length ≤ 7) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ k ∉ layers := by
  classical
  by_contra h
  push_neg at h
  have hsub : Finset.Icc 1 8 ⊆ layers.toFinset := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simpa using h k hk.1 hk.2
  have hcard := Finset.card_le_card hsub
  have hto : layers.toFinset.card ≤ layers.length :=
    List.toFinset_card_le layers
  norm_num at hcard
  omega

/-- Explicit seven-drop greedy interface.  Once interval descent has retained
at most seven local symmetry tests, one of the eight movable rows is available
for surgery.  Unlike the obsolete depth-three certificate, the numerical
height bound is an argument and the omitted layer is produced here. -/
theorem symmetryBreakingFixedPointRepresentable_of_intervalHeight_le_seven
    (base : BoolSeq 9 → BoolSeq 9) (hbaseSym : Sym base = PSL28Natural)
    (hbaseFixedPointFree : FixedPointFree base) (layers : List Nat)
    (hheight7 : layers.length ≤ 7)
    (hretain : retainedLayerSym base layers = PSL28Natural)
    (hinhabit : ∀ k : Nat, 1 ≤ k → k ≤ 8 →
      ∃ x : BoolSeq 9, x.lambda.card = k) :
    SymmetryBreakingFixedPointRepresentable PSL28Natural := by
  obtain ⟨k, hk1, hk8, hknot⟩ :=
    omitted_nontrivial_layer_of_intervalHeight_le_seven layers hheight7
  exact symmetryBreakingFixedPointRepresentable_of_exact_fixedPointFree_retained_layers PSL28Natural base
    hbaseSym hbaseFixedPointFree layers k hknot hretain (hinhabit k hk1 hk8)
    (PSL28Natural_nontrivial_layer_motion k hk1 hk8)

/-- Every nontrivial Hamming layer on the nine-point ground is inhabited. -/
theorem exists_boolSeq9_of_lambda_card
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    ∃ x : BoolSeq 9, x.lambda.card = k := by
  classical
  have hk9 : k ≤ (Finset.univ : Finset (Fin 9)).card := by
    simp
    omega
  obtain ⟨s, _hsu, hscard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 9))) hk9
  let x : BoolSeq 9 := fun i => decide (i ∈ s)
  refine ⟨x, ?_⟩
  have hlambda : x.lambda = s := by
    ext i
    simp [x, BoolSeq.lambda]
  rw [hlambda, hscard]

/-- The natural degree-nine `PSL(2,8)` listed terminal, with no residual action,
cardinality, overgroup, or retained-layer hypotheses. -/
theorem PSL28_actual_listed_terminal : PSL28ActualListedTerminal := by
  intro hrep
  letI : Fintype PSL28Natural := Fintype.ofFinite PSL28Natural
  exact BooleanFixedPointSymmetry.TailFSurgery.symmetryBreakingFixedPointRepresentable_of_representable_of_exactFixedPointFreeTerminal
      (G := PSL28Natural) hrep fun base  hbaseSym  hbaseFixedPointFree => by
      obtain ⟨layers, hlen, hretain⟩ :=
        PSL28Natural_exists_seven_retained_layers base hbaseSym
      exact symmetryBreakingFixedPointRepresentable_of_intervalHeight_le_seven base hbaseSym hbaseFixedPointFree
        layers hlen hretain exists_boolSeq9_of_lambda_card

/-- Legacy interface for an exact retained list.  The old version misleadingly
hard-coded depth three from an overgroup classification.  It is deliberately
downgraded to the elementary seven-drop bound; new code should use
`symmetryBreakingFixedPointRepresentable_of_intervalHeight_le_seven` directly. -/
def PSL28LayerChainCertificate (base : BoolSeq 9 → BoolSeq 9) : Prop :=
  ∃ (layers : List Nat) (k : Nat),
    layers.length ≤ 7 ∧ 1 ≤ k ∧ k ≤ 8 ∧ k ∉ layers ∧
      retainedLayerSym base layers = PSL28Natural ∧
      ∃ x : BoolSeq 9, x.lambda.card = k

/-- Degree-nine specialization of multi-layer surgery; motion is now discharged
by the explicit natural action above. -/
theorem PSL28Natural_symmetryBreakingFixedPoint_of_exact_fixedPointFree_chain_and_motion
    (base : BoolSeq 9 → BoolSeq 9)
    (hbaseSym : Sym base = PSL28Natural)
    (hbaseFixedPointFree : FixedPointFree base)
    (hchain : PSL28LayerChainCertificate base) :
    SymmetryBreakingFixedPointRepresentable PSL28Natural := by
  obtain ⟨layers, k, _, hk1, hk8, hknot, hretain, hinhabit⟩ := hchain
  exact symmetryBreakingFixedPointRepresentable_of_exact_fixedPointFree_retained_layers PSL28Natural base
    hbaseSym hbaseFixedPointFree layers k hknot hretain hinhabit
      (PSL28Natural_nontrivial_layer_motion k hk1 hk8)

/-- Listed-leaf reduction with the motion obligation fully closed.  Only the
exact retained-list construction remains in this legacy interface. -/
theorem PSL28ActualListedTerminal_of_chain_and_motion
    (hchain : ∀ base : BoolSeq 9 → BoolSeq 9,
      Sym base = PSL28Natural → PSL28LayerChainCertificate base) :
    PSL28ActualListedTerminal := by
  intro hrep
  letI : Fintype PSL28Natural := Fintype.ofFinite PSL28Natural
  exact BooleanFixedPointSymmetry.TailFSurgery.symmetryBreakingFixedPointRepresentable_of_representable_of_exactFixedPointFreeTerminal
      (G := PSL28Natural) hrep fun base  hbaseSym  hbaseFixedPointFree => by
      exact PSL28Natural_symmetryBreakingFixedPoint_of_exact_fixedPointFree_chain_and_motion base hbaseSym hbaseFixedPointFree
        (hchain base hbaseSym)

end

end BooleanFixedPointSymmetry.DanusTransitive

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Logic.Equiv.Option
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PermGroupBoolean.Q2fpf.EndClRepresentability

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

namespace Q2CloseoutPSL28Internal

open BoolSeq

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


end
end Q2CloseoutPSL28Internal


/-!
# Projective rigidity of the natural `PSL(2,8)` action

Every element of the generator closure is represented by an invertible
homogeneous two-by-two matrix.  This proves sharp three-transitivity and the
affine normal form for the stabilizer of infinity without enumerating the
group.  These are the rigidity inputs for the weight-four nucleus argument.
-/

namespace Q2CloseoutPSL28Internal
noncomputable section
local instance projectiveRigidityFintypeF8 : Fintype F8 := Fintype.ofFinite _

private def hrep : PSL28ProjectiveLine → F8 × F8
  | none => (1, 0)
  | some x => (x, 1)

private def pscale (v w : F8 × F8) : Prop :=
  ∃ u : F8, u ≠ 0 ∧ v = (u * w.1, u * w.2)

private theorem pscale_refl (v : F8 × F8) : pscale v v := by
  exact ⟨1, one_ne_zero, by simp⟩

private theorem pscale_trans {v w q : F8 × F8} :
    pscale v w → pscale w q → pscale v q := by
  rintro ⟨u, hu, rfl⟩ ⟨t, ht, rfl⟩
  exact ⟨u*t, mul_ne_zero hu ht, by ext <;> simp [mul_assoc]⟩

private theorem pscale_symm {v w : F8 × F8} : pscale v w → pscale w v := by
  rintro ⟨u, hu, rfl⟩
  exact ⟨u⁻¹, inv_ne_zero hu, by ext <;> simp [hu]⟩

private def mapply (a b c d : F8) (v : F8 × F8) : F8 × F8 :=
  (a*v.1+b*v.2, c*v.1+d*v.2)

private theorem mapply_scale (a b c d u : F8) (v : F8 × F8) :
    mapply a b c d (u*v.1,u*v.2) =
      (u*(mapply a b c d v).1,u*(mapply a b c d v).2) := by
  ext <;> simp [mapply] <;> ring

private def projectiveLinear (σ : Equiv.Perm PSL28ProjectiveLine) : Prop :=
  ∃ a b c d : F8, a*d-b*c ≠ 0 ∧
    ∀ z, pscale (hrep (σ z)) (mapply a b c d (hrep z))

private theorem projectiveLinear_one : projectiveLinear (1 : Equiv.Perm PSL28ProjectiveLine) := by
  refine ⟨1,0,0,1,by simp,?_⟩
  intro z
  simpa [mapply] using pscale_refl (hrep z)

private theorem projectiveLinear_mul {σ τ : Equiv.Perm PSL28ProjectiveLine}
    (hσ : projectiveLinear σ) (hτ : projectiveLinear τ) :
    projectiveLinear (σ * τ) := by
  obtain ⟨a,b,c,d,hdet,hσ⟩ := hσ
  obtain ⟨e,f,g,h,hdet',hτ⟩ := hτ
  refine ⟨a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h,?_,?_⟩
  · have heq :
        (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g) =
          (a*d-b*c) * (e*h-f*g) := by ring
    rw [heq]
    exact mul_ne_zero hdet hdet'
  · intro z
    have hzτ := hτ z
    have hzσ := hσ (τ z)
    apply pscale_trans hzσ
    obtain ⟨u,hu,heu⟩ := hzτ
    apply pscale_trans (show pscale (mapply a b c d (hrep (τ z)))
      (mapply a b c d (mapply e f g h (hrep z))) by
        refine ⟨u,hu,?_⟩
        rw [heu,mapply_scale])
    have hm : mapply (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) (hrep z) =
        mapply a b c d (mapply e f g h (hrep z)) := by
      ext <;> simp [mapply] <;> ring
    rw [hm]
    apply pscale_refl

private theorem projectiveLinear_inv {σ : Equiv.Perm PSL28ProjectiveLine}
    (hσ : projectiveLinear σ) : projectiveLinear σ⁻¹ := by
  obtain ⟨a,b,c,d,hdet,hσ⟩ := hσ
  refine ⟨d,-b,-c,a,?_,?_⟩
  · have heq : d*a-(-b)*(-c) = a*d-b*c := by ring
    rw [heq]
    exact hdet
  · intro z
    have hz := hσ (σ⁻¹ z)
    obtain ⟨u,hu,heu⟩ := hz
    have hsig : σ (σ⁻¹ z) = z := Equiv.apply_symm_apply σ z
    rw [hsig] at heu
    let q := u * (a*d-b*c)
    have hq : q ≠ 0 := mul_ne_zero hu hdet
    refine ⟨q⁻¹,inv_ne_zero hq,?_⟩
    rw [heu]
    dsimp [q, mapply]
    ext <;> field_simp <;> ring

private theorem projectiveLinear_translation (x : F8) :
    projectiveLinear (psl28Translation x) := by
  refine ⟨1,x,0,1,by simp,?_⟩
  intro z
  rcases z with _ | z
  · exact ⟨1,one_ne_zero,by simp [hrep,mapply,psl28Translation]⟩
  · exact ⟨1,one_ne_zero,by simp [hrep,mapply,psl28Translation]⟩

private theorem projectiveLinear_dilation (u : F8ˣ) :
    projectiveLinear (psl28Dilation u) := by
  refine ⟨u,0,0,1,by simp,?_⟩
  intro z
  rcases z with _ | z
  · refine ⟨(u:F8)⁻¹,inv_ne_zero (Units.ne_zero u),?_⟩
    simp [hrep,mapply,psl28Dilation]
  · exact ⟨1,one_ne_zero,by simp [hrep,mapply,psl28Dilation]⟩

private theorem projectiveLinear_inversion : projectiveLinear psl28Inversion := by
  refine ⟨0,1,1,0,by simp,?_⟩
  intro z
  rcases z with _ | z
  · exact ⟨1,one_ne_zero,by simp [hrep,mapply]⟩
  · by_cases hz : z=0
    · subst z
      exact ⟨1,one_ne_zero,by simp [hrep,mapply]⟩
    · refine ⟨z⁻¹,inv_ne_zero hz,?_⟩
      simp [hrep,mapply,psl28Inversion_some_of_ne_zero z hz,hz]

private noncomputable def psl28Unrelabel (σ : Equiv.Perm (Fin 9)) :
    Equiv.Perm PSL28ProjectiveLine :=
  psl28LineEquivFin9.trans (σ.trans psl28LineEquivFin9.symm)

private theorem psl28Unrelabel_relabel (σ : Equiv.Perm PSL28ProjectiveLine) :
    psl28Unrelabel (psl28Relabel σ) = σ := by
  ext z
  simp [psl28Unrelabel,psl28Relabel]

private theorem psl28Unrelabel_mul (σ τ : Equiv.Perm (Fin 9)) :
    psl28Unrelabel (σ*τ) = psl28Unrelabel σ * psl28Unrelabel τ := by
  ext z
  simp [psl28Unrelabel]

private theorem psl28Unrelabel_inv (σ : Equiv.Perm (Fin 9)) :
    psl28Unrelabel σ⁻¹ = (psl28Unrelabel σ)⁻¹ := by
  apply Equiv.ext
  intro z
  apply psl28LineEquivFin9.injective
  simp [psl28Unrelabel]

private theorem PSL28Natural_projectiveLinear (σ : Equiv.Perm (Fin 9))
    (hσ : σ ∈ PSL28Natural) : projectiveLinear (psl28Unrelabel σ) := by
  apply Subgroup.closure_induction (p := fun σ _ => projectiveLinear (psl28Unrelabel σ)) _ _ _ _ hσ
  · intro σ h
    rcases h with (⟨x,rfl⟩|⟨u,rfl⟩)|rfl
    · rw [psl28Unrelabel_relabel]
      exact projectiveLinear_translation x
    · rw [psl28Unrelabel_relabel]
      exact projectiveLinear_dilation u
    · rw [psl28Unrelabel_relabel]
      exact projectiveLinear_inversion
  · rw [show psl28Unrelabel 1=1 by ext z; simp [psl28Unrelabel]]
    exact projectiveLinear_one
  · intro σ τ _ _ hσ hτ
    rw [psl28Unrelabel_mul]
    exact projectiveLinear_mul hσ hτ
  · intro σ _ hσ
    rw [psl28Unrelabel_inv]
    exact projectiveLinear_inv hσ

theorem PSL28Natural_fixing_three_points_eq_one
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ PSL28Natural)
    (hinf : σ (psl28LineEquivFin9 none) = psl28LineEquivFin9 none)
    (h0 : σ (psl28LineEquivFin9 (some 0)) = psl28LineEquivFin9 (some 0))
    (h1 : σ (psl28LineEquivFin9 (some 1)) = psl28LineEquivFin9 (some 1)) : σ=1 := by
  obtain ⟨a,b,c,d,hdet,hlin⟩ := PSL28Natural_projectiveLinear σ hσ
  have huinf := hlin none
  have hu0 := hlin (some 0)
  have hu1 := hlin (some 1)
  have hUinf : psl28Unrelabel σ none=none := by
    apply psl28LineEquivFin9.injective
    simpa [psl28Unrelabel] using hinf
  have hU0 : psl28Unrelabel σ (some 0)=some 0 := by
    apply psl28LineEquivFin9.injective
    simpa [psl28Unrelabel] using h0
  have hU1 : psl28Unrelabel σ (some 1)=some 1 := by
    apply psl28LineEquivFin9.injective
    simpa [psl28Unrelabel] using h1
  rw [hUinf] at huinf
  rw [hU0] at hu0
  rw [hU1] at hu1
  obtain ⟨uinf,huinf0,heinf⟩ := huinf
  obtain ⟨u0,hu00,he0⟩ := hu0
  obtain ⟨u1,hu10,he1⟩ := hu1
  have hc : c=0 := by
    have h := congrArg Prod.snd heinf
    simp [hrep,mapply] at h
    exact h.resolve_left huinf0
  have hb : b=0 := by
    have h := congrArg Prod.fst he0
    simp [hrep,mapply] at h
    exact h.resolve_left hu00
  have had : a=d := by
    have hx := congrArg Prod.fst he1
    have hy := congrArg Prod.snd he1
    simp [hrep,mapply,hb,hc] at hx hy
    exact mul_left_cancel₀ hu10 (hx.symm.trans hy)
  apply Equiv.ext
  intro i
  let z := psl28LineEquivFin9.symm i
  rw [← show psl28LineEquivFin9 z=i by simp [z]]
  have hzfix : psl28Unrelabel σ z=z := by
    have hz := hlin z
    rw [hb,hc,had] at hdet hz
    have hd : d≠0 := by
      intro hd
      apply hdet
      simp [hd]
    rcases z with _|z
    · obtain ⟨u,hu,he⟩ := hz
      rcases hval : psl28Unrelabel σ none with _|w
      · rfl
      · simp [hrep,mapply,hval] at he
    · obtain ⟨u,hu,he⟩ := hz
      have hey := congrArg Prod.snd he
      have hex := congrArg Prod.fst he
      rcases hval : psl28Unrelabel σ (some z) with _|w
      · simp [hrep,mapply,hval] at hey
        exact (hey.elim hu hd).elim
      · simp [hrep,mapply,hval] at hey hex ⊢
        have huD : u*d=1 := by simpa using hey.symm
        calc w = u*(d*z) := hex
             _ = (u*d)*z := by ring
             _ = z := by rw [huD]; simp
  simpa [psl28Unrelabel] using congrArg psl28LineEquivFin9 hzfix

theorem PSL28Natural_fixing_infinity_affine
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ PSL28Natural)
    (hinf : σ (psl28LineEquivFin9 none) = psl28LineEquivFin9 none) :
    ∃ u : F8, u ≠ 0 ∧ ∃ v : F8, ∀ z : F8,
      σ (psl28LineEquivFin9 (some z)) =
        psl28LineEquivFin9 (some (u*z+v)) := by
  obtain ⟨a,b,c,d,hdet,hlin⟩ := PSL28Natural_projectiveLinear σ hσ
  have hUinf : psl28Unrelabel σ none=none := by
    apply psl28LineEquivFin9.injective
    simpa [psl28Unrelabel] using hinf
  obtain ⟨t,ht,he⟩ := hlin none
  rw [hUinf] at he
  have hc : c=0 := by
    have h := congrArg Prod.snd he
    simp [hrep,mapply] at h
    exact h.resolve_left ht
  have ha : a≠0 := by
    intro ha
    apply hdet
    simp [ha,hc]
  have hd : d≠0 := by
    intro hd
    apply hdet
    simp [hd,hc]
  refine ⟨a*d⁻¹,mul_ne_zero ha (inv_ne_zero hd),b*d⁻¹,?_⟩
  intro z
  have hz := hlin (some z)
  obtain ⟨q,hq,heq⟩ := hz
  rw [hc] at heq
  rcases hw : psl28Unrelabel σ (some z) with _|w
  · have hs := congrArg Prod.snd heq
    simp [hrep,mapply,hw] at hs
    exact (hs.elim hq hd).elim
  · have hs := congrArg Prod.snd heq
    have hf := congrArg Prod.fst heq
    simp [hrep,mapply,hw] at hs hf
    have hqd : q*d=1 := by simpa using hs.symm
    have hweq : w=(a*d⁻¹)*z+b*d⁻¹ := by
      calc
        w = q*(a*z+b) := hf
        _ = (q*d)*(a*d⁻¹*z+b*d⁻¹) := by field_simp
        _ = _ := by rw [hqd,one_mul]
    simpa [psl28Unrelabel,hweq] using congrArg psl28LineEquivFin9 hw

end
end Q2CloseoutPSL28Internal

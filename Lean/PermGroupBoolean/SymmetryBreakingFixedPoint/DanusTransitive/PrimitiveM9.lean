import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitivePSL28
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# The same-ground degree-nine affine Mathieu action

This project-owned `M9` action is the sharply 2-transitive affine group
`3^2:Q8`.  It is not either DVS degree-nine exception (`3^2:8` or
`3^2:2.L2(3)`).  We construct it on `F3^2`, using the eight explicit quaternion matrices

`A_(a,b) = [[a, -q*b], [b, q*a]]`,  where `q=a²+b²`.

For every nonzero `(a,b)` over `F₃`, `q=±1`.  These eight matrices form `Q₈`;
the coordinate checks below concern only identities in `F₃` (there is no
permutation-group enumeration).  The affine action is then relabelled, once and
for all, onto the literal ground `Fin 9`.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

set_option maxHeartbeats 200000

open BoolSeq

abbrev M9F3 := ZMod 3
abbrev M9Point := M9F3 × M9F3

private def m9q (v : M9Point) : M9F3 := v.1 * v.1 + v.2 * v.2

/-- The displayed quaternion matrix with first column `v`. -/
def m9QMap (v x : M9Point) : M9Point :=
  (x.1 * v.1 - x.2 * (m9q v * v.2),
   x.1 * v.2 + x.2 * (m9q v * v.1))

/-- The eight nonzero first columns parameterize the quaternion matrices. -/
abbrev M9Q8 := {v : M9Point // v ≠ 0}

@[simp] theorem m9QMap_zero (v : M9Point) : m9QMap v 0 = 0 := by
  simp [m9QMap]

@[simp] theorem m9QMap_e1 (v : M9Point) : m9QMap v (1, 0) = v := by
  simp [m9QMap]

/-- Matrix multiplication, read in first columns. -/
def m9QMul (v w : M9Q8) : M9Point := m9QMap v.1 w.1

private theorem m9QMul_ne_zero (v w : M9Q8) : m9QMul v w ≠ 0 := by
  revert v w
  decide

private def m9QInvPoint (v : M9Q8) : M9Point :=
  if v.1.2 = 0 then v.1 else -v.1

private theorem m9QInvPoint_ne_zero (v : M9Q8) : m9QInvPoint v ≠ 0 := by
  simp only [m9QInvPoint]
  split
  · exact v.2
  · exact neg_ne_zero.mpr v.2

/-- The group law on the eight matrices.  Its multiplication is matrix
composition, so this is the quaternion group in its faithful `GL₂(3)` action. -/
instance : Group M9Q8 where
  mul v w := ⟨m9QMul v w, m9QMul_ne_zero v w⟩
  one := ⟨(1, 0), by decide⟩
  inv v := ⟨m9QInvPoint v, m9QInvPoint_ne_zero v⟩
  mul_assoc := by
    intro a b c
    revert a b c
    decide
  one_mul := by
    intro a
    revert a
    decide
  mul_one := by
    intro a
    revert a
    decide
  inv_mul_cancel := by
    intro a
    revert a
    decide

/-- The defining coordinate identity: multiplication in `M9Q8` is composition
of the displayed matrices. -/
theorem m9QMap_mul (v w : M9Q8) (x : M9Point) :
    m9QMap (v * w).1 x = m9QMap v.1 (m9QMap w.1 x) := by
  revert v w x
  decide

@[simp] theorem m9QMap_one (x : M9Point) :
    m9QMap (1 : M9Q8).1 x = x := by
  revert x
  decide

theorem m9QMap_add (v : M9Point) (x y : M9Point) :
    m9QMap v (x + y) = m9QMap v x + m9QMap v y := by
  revert v x y
  decide

theorem m9QMap_sub (v : M9Point) (x y : M9Point) :
    m9QMap v (x - y) = m9QMap v x - m9QMap v y := by
  revert v x y
  decide

/-- A quaternion matrix sends a nonzero vector to a nonzero vector. -/
theorem m9QMap_ne_zero (v : M9Q8) (x : M9Point) (hx : x ≠ 0) :
    m9QMap v.1 x ≠ 0 := by
  revert v x
  decide

private theorem m9QMap_fixed_injective (x : M9Point) (hx : x ≠ 0) :
    Function.Injective (fun v : M9Q8 => m9QMap v.1 x) := by
  revert x
  decide

/-- The matrix action is regular on the eight nonzero vectors. -/
theorem m9Q8_regular_nonzero (x y : M9Point) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃! v : M9Q8, m9QMap v.1 x = y := by
  let f : M9Q8 → M9Q8 := fun v => ⟨m9QMap v.1 x, m9QMap_ne_zero v x hx⟩
  have hf : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      (by
        refine ⟨?_, rfl⟩
        intro v w h
        apply m9QMap_fixed_injective x hx
        exact congrArg Subtype.val h)
  obtain ⟨v, hv⟩ := hf.2 ⟨y, hy⟩
  refine ⟨v, congrArg Subtype.val hv, ?_⟩
  intro w hw
  apply m9QMap_fixed_injective x hx
  exact hw.trans (congrArg Subtype.val hv).symm

/-- In particular the linear quaternion action is faithful. -/
theorem m9QMap_faithful : Function.Injective (fun v : M9Q8 => m9QMap v.1) := by
  intro v w h
  apply Subtype.ext
  simpa using congrFun h (1, 0)

/-- There are exactly eight displayed quaternion matrices. -/
theorem card_M9Q8 : Fintype.card M9Q8 = 8 := by
  classical
  change Fintype.card {v : M9Point // ¬v = 0} = 8
  rw [Fintype.card_subtype_compl (fun v : M9Point => v = 0)]
  simp

/-- The affine semidirect product `F₃² ⋊ Q₈`. -/
def M9Affine := M9Point × M9Q8

private theorem M9Affine_ext {g h : M9Affine}
    (h₁ : g.1 = h.1) (h₂ : g.2 = h.2) : g = h := by
  exact Prod.ext h₁ h₂

noncomputable instance : Fintype M9Affine :=
  Fintype.ofEquiv (M9Point × M9Q8) (Equiv.refl _)

instance : Group M9Affine where
  mul g h := (g.1 + m9QMap g.2.1 h.1, g.2 * h.2)
  one := (0, 1)
  inv g := (-m9QMap g.2⁻¹.1 g.1, g.2⁻¹)
  mul_assoc := by
    intro g h k
    apply M9Affine_ext
    · change (g.1 + m9QMap g.2.1 h.1) + m9QMap (g.2 * h.2).1 k.1 =
        g.1 + m9QMap g.2.1 (h.1 + m9QMap h.2.1 k.1)
      rw [m9QMap_mul, m9QMap_add]
      abel
    · change (g.2 * h.2) * k.2 = g.2 * (h.2 * k.2)
      exact mul_assoc _ _ _
  one_mul := by
    intro g
    apply M9Affine_ext
    · change 0 + m9QMap (1 : M9Q8).1 g.1 = g.1
      revert g
      decide
    · exact one_mul g.2
  mul_one := by
    intro g
    apply M9Affine_ext
    · change g.1 + m9QMap g.2.1 0 = g.1
      simp
    · exact mul_one g.2
  inv_mul_cancel := by
    intro g
    apply M9Affine_ext
    · change -m9QMap g.2⁻¹.1 g.1 + m9QMap g.2⁻¹.1 g.1 = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel g.2

/-- Literal affine action on `F₃²`. -/
instance : MulAction M9Affine M9Point where
  smul g x := g.1 + m9QMap g.2.1 x
  one_smul x := by
    change 0 + m9QMap (1 : M9Q8).1 x = x
    revert x
    decide
  mul_smul g h x := by
    change (g.1 + m9QMap g.2.1 h.1) + m9QMap (g.2 * h.2).1 x =
      g.1 + m9QMap g.2.1 (h.1 + m9QMap h.2.1 x)
    rw [m9QMap_mul, m9QMap_add]
    abel

/-- The affine action is faithful: the image of zero recovers the translation,
and then the image of `e₁` recovers the quaternion matrix. -/
theorem M9Affine_action_faithful :
    Function.Injective (MulAction.toPermHom M9Affine M9Point) := by
  intro g h heq
  have hzero := congrFun (congrArg DFunLike.coe heq) (0 : M9Point)
  have hb : g.1 = h.1 := by
    change g.1 + m9QMap g.2.1 0 = h.1 + m9QMap h.2.1 0 at hzero
    simpa using hzero
  have he1 := congrFun (congrArg DFunLike.coe heq) (1, 0)
  apply M9Affine_ext hb
  apply Subtype.ext
  change g.1 + m9QMap g.2.1 (1, 0) = h.1 + m9QMap h.2.1 (1, 0) at he1
  simpa [hb] using congrArg (fun z : M9Point => z - g.1) he1

/-- `F₃²` has nine points. -/
theorem card_M9Point : Fintype.card M9Point = 9 := by
  rw [Fintype.card_prod, ZMod.card]

/-- A fixed relabelling onto the repository's same ground `Fin 9`. -/
noncomputable def m9PointEquivFin9 : M9Point ≃ Fin 9 :=
  (Fintype.equivFin M9Point).trans (finCongr card_M9Point)

/-- Conjugate an affine permutation onto `Fin 9`. -/
noncomputable def m9Relabel (σ : Equiv.Perm M9Point) : Equiv.Perm (Fin 9) :=
  m9PointEquivFin9.symm.trans (σ.trans m9PointEquivFin9)

private noncomputable def m9RelabelHom :
    Equiv.Perm M9Point →* Equiv.Perm (Fin 9) where
  toFun := m9Relabel
  map_one' := by ext x; simp [m9Relabel]
  map_mul' := by intro σ τ; ext x; simp [m9Relabel]

private noncomputable def m9AffinePermHom : M9Affine →* Equiv.Perm (Fin 9) :=
  m9RelabelHom.comp (MulAction.toPermHom M9Affine M9Point)

/-- The natural same-ground degree-nine `M₉ = 3² : Q₈`. -/
noncomputable def M9Natural : Subgroup (Equiv.Perm (Fin 9)) :=
  (m9AffinePermHom).range

/-- The relabelled affine representation is faithful. -/
theorem m9AffinePermHom_injective : Function.Injective m9AffinePermHom := by
  intro g h heq
  apply M9Affine_action_faithful
  apply Equiv.ext
  intro x
  have hx := congrFun (congrArg DFunLike.coe heq) (m9PointEquivFin9 x)
  simpa [m9AffinePermHom, m9RelabelHom, m9Relabel] using
    congrArg m9PointEquivFin9.symm hx

/-- Exact order `9·8=72`, obtained from the faithful semidirect-product model. -/
theorem card_M9Natural : Nat.card M9Natural = 72 := by
  change Nat.card (Set.range m9AffinePermHom) = 72
  rw [← Nat.card_congr (Equiv.ofInjective m9AffinePermHom m9AffinePermHom_injective)]
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (M9Point × M9Q8) = 72
  rw [Fintype.card_prod, card_M9Point, card_M9Q8]

/-- The literal affine action is sharply two-transitive. -/
theorem M9Affine_sharply_two_transitive
    (i j k l : M9Point) (hij : i ≠ j) (hkl : k ≠ l) :
    ∃! g : M9Affine, g • i = k ∧ g • j = l := by
  have hji : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hlk : l - k ≠ 0 := sub_ne_zero.mpr hkl.symm
  obtain ⟨v, hv, hvuniq⟩ := m9Q8_regular_nonzero (j - i) (l - k) hji hlk
  let b : M9Point := k - m9QMap v.1 i
  refine ⟨(b, v), ?_, ?_⟩
  · constructor
    · change b + m9QMap v.1 i = k
      simp [b]
    · change b + m9QMap v.1 j = l
      rw [show j = (j - i) + i by abel, m9QMap_add, hv]
      dsimp only [b]
      abel
  · rintro ⟨c, w⟩ ⟨hci, hcj⟩
    have hw : m9QMap w.1 (j - i) = l - k := by
      change c + m9QMap w.1 j = l at hcj
      change c + m9QMap w.1 i = k at hci
      rw [m9QMap_sub]
      calc
        m9QMap w.1 j - m9QMap w.1 i =
            (c + m9QMap w.1 j) - (c + m9QMap w.1 i) := by abel
        _ = l - k := by rw [hcj, hci]
    have hwv : w = v := hvuniq w hw
    subst w
    have hcb : c = b := by
      change c + m9QMap v.1 i = k at hci
      simp [b, ← hci]
    simp [hcb]

/-- Same-ground transitivity of the named subgroup. -/
theorem M9Natural_transitive (i j : Fin 9) :
    ∃ σ : Equiv.Perm (Fin 9), σ ∈ M9Natural ∧ σ i = j := by
  let x := m9PointEquivFin9.symm i
  let y := m9PointEquivFin9.symm j
  let g : M9Affine := (y - x, 1)
  refine ⟨m9AffinePermHom g, ⟨g, rfl⟩, ?_⟩
  simp only [m9AffinePermHom, MonoidHom.comp_apply, m9Relabel, Equiv.trans_apply]
  change m9PointEquivFin9 (g • m9PointEquivFin9.symm i) = j
  have hmap : m9QMap (1 : M9Q8).1 x = x := m9QMap_one x
  have hg : g • x = y := by
    change (y - x) + m9QMap (1 : M9Q8).1 x = y
    rw [hmap]
    abel
  rw [show m9PointEquivFin9.symm i = x by rfl, hg]
  simp [y]

/-- The full symmetric index is `9!/72=5040`; this records precisely why the
generic eight-layer terminal ties rather than closes. -/
theorem M9Natural_index : M9Natural.index = 5040 := by
  have hperm : Nat.card (Equiv.Perm (Fin 9)) = 362880 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have h := M9Natural.card_mul_index
  rw [card_M9Natural, hperm] at h
  omega

/-- The generic prime-factor bound is exactly eight, so it cannot by itself
produce an omitted one of the eight nonconstant layers. -/
theorem M9Natural_overgroup_rank_le_eight :
    factorMultiplicity M9Natural.index ≤ 8 := by
  rw [M9Natural_index]
  have h5040 : (5040 : Nat).factorization =
      Finsupp.single 2 4 + Finsupp.single 3 2 +
        Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (5040 : Nat) = ((2 ^ 4 * 3 ^ 2) * 5 ^ 1) * 7 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, h5040]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

/-! ## The direction matching quotient

The four projective directions of the affine plane are most economically
labelled by the Klein four group.  A perfect matching is then a fixed nonzero
difference.  The following lemma is the non-enumerative core of the proposed
three-matching relation: preserving the three matchings separately forces a
permutation of the directions to be a translation, hence to lie in the regular
Klein four group.
-/

/-- A four-element coordinate model for the direction quotient. -/
abbrev M9Direction := Fin 2 × Fin 2

/-- The matching indexed by `d`: its edges have difference `d`. -/
def m9DirectionMatching (d x y : M9Direction) : Prop := y - x = d

/-- Setwise preservation of one labelled direction matching. -/
def m9PreservesDirectionMatching (σ : Equiv.Perm M9Direction)
    (d : M9Direction) : Prop :=
  ∀ x y, m9DirectionMatching d (σ x) (σ y) ↔ m9DirectionMatching d x y

/-- The three nonzero differences, i.e. the three perfect matchings. -/
def m9MatchingA : M9Direction := (1, 0)
def m9MatchingB : M9Direction := (0, 1)
def m9MatchingC : M9Direction := (1, 1)

theorem m9Direction_nonzero_cases (d : M9Direction) (hd : d ≠ 0) :
    d = m9MatchingA ∨ d = m9MatchingB ∨ d = m9MatchingC := by
  have h₁ : d.1 = 0 ∨ d.1 = 1 := by omega
  have h₂ : d.2 = 0 ∨ d.2 = 1 := by omega
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exfalso
    apply hd
    apply Prod.ext <;> simp_all
  · exact Or.inr (Or.inl (Prod.ext h₁ h₂))
  · exact Or.inl (Prod.ext h₁ h₂)
  · exact Or.inr (Or.inr (Prod.ext h₁ h₂))

/-- Exact three-matching stabilizer on the direction quotient: it is precisely
the regular Klein four translation group.  The proof recovers the translation
parameter as `σ 0`; no permutation-group enumeration is involved. -/
theorem m9_three_matchings_exact_stabilizer (σ : Equiv.Perm M9Direction) :
    (m9PreservesDirectionMatching σ m9MatchingA ∧
      m9PreservesDirectionMatching σ m9MatchingB ∧
      m9PreservesDirectionMatching σ m9MatchingC) ↔
    ∃ c : M9Direction, σ = Equiv.addRight c := by
  constructor
  · rintro ⟨hA, hB, hC⟩
    refine ⟨σ 0, Equiv.ext fun x => ?_⟩
    by_cases hx : x = 0
    · subst x
      simp
    · have hd := m9Direction_nonzero_cases x hx
      have hp : m9PreservesDirectionMatching σ x := by
        rcases hd with rfl | rfl | rfl
        · exact hA
        · exact hB
        · exact hC
      have hs : σ x - σ 0 = x := by
        exact (hp 0 x).2 (by simp [m9DirectionMatching])
      change σ x = x + σ 0
      exact (sub_eq_iff_eq_add).mp hs
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> intro x y <;>
      simp [m9PreservesDirectionMatching, m9DirectionMatching]

/-- Two distinct matchings already recover the third one.  Geometrically, the
`C`-edge from `0` is the two-step path consisting of an `A`-edge followed by a
`B`-edge.  Thus no third colour is needed in the degree-nine relation. -/
theorem m9_two_matchings_exact_stabilizer (σ : Equiv.Perm M9Direction) :
    (m9PreservesDirectionMatching σ m9MatchingA ∧
      m9PreservesDirectionMatching σ m9MatchingB) ↔
    ∃ c : M9Direction, σ = Equiv.addRight c := by
  constructor
  · rintro ⟨hA, hB⟩
    have hσA : σ m9MatchingA - σ 0 = m9MatchingA :=
      (hA 0 m9MatchingA).2 (by simp [m9DirectionMatching, m9MatchingA])
    have hσB : σ m9MatchingB - σ 0 = m9MatchingB :=
      (hB 0 m9MatchingB).2 (by simp [m9DirectionMatching, m9MatchingB])
    have hCA : m9DirectionMatching m9MatchingB m9MatchingA m9MatchingC := by
      simp [m9DirectionMatching, m9MatchingA, m9MatchingB, m9MatchingC]
    have hσC : σ m9MatchingC - σ m9MatchingA = m9MatchingB :=
      (hB m9MatchingA m9MatchingC).2 hCA
    refine ⟨σ 0, Equiv.ext fun x => ?_⟩
    by_cases hx : x = 0
    · subst x
      simp
    · rcases m9Direction_nonzero_cases x hx with rfl | rfl | rfl
      · change σ m9MatchingA = m9MatchingA + σ 0
        exact (sub_eq_iff_eq_add).mp hσA
      · change σ m9MatchingB = m9MatchingB + σ 0
        exact (sub_eq_iff_eq_add).mp hσB
      · have hAeq : σ m9MatchingA = m9MatchingA + σ 0 :=
          (sub_eq_iff_eq_add).mp hσA
        have hCeq : σ m9MatchingC = m9MatchingB + σ m9MatchingA :=
          (sub_eq_iff_eq_add).mp hσC
        have hCAB : m9MatchingB + m9MatchingA = m9MatchingC := by
          simp [m9MatchingA, m9MatchingB, m9MatchingC]
        change σ m9MatchingC = m9MatchingC + σ 0
        calc
          σ m9MatchingC = m9MatchingB + σ m9MatchingA := hCeq
          _ = (m9MatchingB + m9MatchingA) + σ 0 := by rw [hAeq]; abel
          _ = m9MatchingC + σ 0 := by rw [hCAB]
  · rintro ⟨c, rfl⟩
    constructor <;> intro x y <;>
      simp [m9PreservesDirectionMatching, m9DirectionMatching]

/-! ## Reconstruction from affine lines

Over `F₃`, the three distinct points on a line sum to zero.  This gives a
particularly short fundamental theorem of affine geometry in our concrete
plane: after subtracting the image of zero, preservation of line triples
forces additivity.  No classification of permutations of the nine points is
used. -/

/-- Ternary form of preserving every affine three-point line. -/
def m9PreservesLineTriples (σ : Equiv.Perm M9Point) : Prop :=
  ∀ x y z : M9Point, x ≠ y → y ≠ z → z ≠ x →
    (x + y + z = 0 ↔ σ x + σ y + σ z = 0)

private lemma m9_three_add_eq_zero (x : M9Point) : x + x + x = 0 := by
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_zero]
    calc
      x.1 + x.1 + x.1 = (3 : M9F3) * x.1 := by ring
      _ = 0 := by rw [show (3 : M9F3) = 0 by decide]; simp
  · simp only [Prod.snd_add, Prod.snd_zero]
    calc
      x.2 + x.2 + x.2 = (3 : M9F3) * x.2 := by ring
      _ = 0 := by rw [show (3 : M9F3) = 0 by decide]; simp

private lemma m9_two_add_eq_neg (x : M9Point) : x + x = -x := by
  rw [eq_neg_iff_add_eq_zero]
  simpa [add_assoc] using m9_three_add_eq_zero x

/-- Affine-line collineation reconstruction on `F₃²`.  A permutation which
preserves all affine three-point lines is a translation followed by an
additive equivalence. -/
theorem m9_line_stabilizer_affine (σ : Equiv.Perm M9Point)
    (hσ : m9PreservesLineTriples σ) :
    ∃ (b : M9Point) (L : M9Point ≃+ M9Point), ∀ x, σ x = b + L x := by
  let b : M9Point := σ 0
  let τ : M9Point → M9Point := fun x => σ x - b
  have hτ0 : τ 0 = 0 := by simp [τ, b]
  have hτinj : Function.Injective τ := by
    intro x y h
    apply σ.injective
    simpa [τ] using congrArg (fun z => z + b) h
  have hneg : ∀ x, τ (-x) = -τ x := by
    intro x
    by_cases hx : x = 0
    · subst x; simp [hτ0]
    · have hnx : -x ≠ x := by
        intro heq
        have htwo : x + x = 0 := by
          rw [← neg_eq_iff_add_eq_zero, heq]
        have hthree := m9_three_add_eq_zero x
        have : x = 0 := calc
          x = (x + x) + x := by rw [htwo, zero_add]
          _ = 0 := hthree
        exact hx this
      have h0x : (0 : M9Point) ≠ x := Ne.symm hx
      have hline :=
        (hσ 0 x (-x) h0x hnx.symm (neg_ne_zero.mpr hx)).1 (by simp)
      have hs (u) : σ u = τ u + b := by simp [τ]
      rw [hs 0, hs x, hs (-x)] at hline
      rw [hτ0] at hline
      have hb3 := m9_three_add_eq_zero b
      have hz : (b + b + b) + (τ (-x) + τ x) = 0 := by
        calc
          _ = 0 + b + (τ x + b) + (τ (-x) + b) := by ac_rfl
          _ = 0 := hline
      rw [hb3, zero_add] at hz
      exact eq_neg_of_add_eq_zero_left hz
  have hadd : ∀ x y, τ (x + y) = τ x + τ y := by
    intro x y
    by_cases hxy : x = y
    · subst y
      have hxx := m9_two_add_eq_neg x
      rw [hxx, hneg]
      exact (m9_two_add_eq_neg (τ x)).symm
    · have hz_x : -(x + y) ≠ x := by
        intro h
        have h' : x + y = -x := by simpa using congrArg Neg.neg h
        have : y = x := by
          apply add_left_cancel (a := x)
          rw [h', m9_two_add_eq_neg]
        exact hxy this.symm
      have hy_z : y ≠ -(x + y) := by
        intro h
        have h' : x + y = -y := by simpa using congrArg Neg.neg h.symm
        have : x = y := by
          apply add_right_cancel (b := y)
          rw [h', m9_two_add_eq_neg]
        exact hxy this
      have hsum : x + y + -(x + y) = 0 := by abel
      have hline := (hσ x y (-(x + y)) hxy hy_z hz_x).1 hsum
      have hs (u) : σ u = τ u + b := by simp [τ]
      rw [hs x, hs y, hs (-(x + y))] at hline
      rw [hneg] at hline
      have hb3 := m9_three_add_eq_zero b
      have hz : (b + b + b) + ((τ x + τ y) + (-τ (x + y))) = 0 := by
        calc
          _ = (τ x + b) + (τ y + b) + (-τ (x + y) + b) := by ac_rfl
          _ = 0 := hline
      rw [hb3, zero_add] at hz
      have heq := eq_neg_of_add_eq_zero_left hz
      simpa using heq.symm
  have hτsurj : Function.Surjective τ := by
    intro y
    refine ⟨σ.symm (y + b), ?_⟩
    simp [τ]
  let f : M9Point →+ M9Point :=
    { toFun := τ, map_zero' := hτ0, map_add' := hadd }
  let L : M9Point ≃+ M9Point := AddEquiv.ofBijective f ⟨hτinj, hτsurj⟩
  exact ⟨b, L, fun x => by simp [L, f, τ]⟩

/-! ## The nondegenerate three-weight relation

We first define it on the literal affine plane and only then apply the fixed
relabeling to `Fin 9`.  Writing it as three `M9Affine`-orbits makes invariance
transparent, while the displayed base sets record the intended geometry:
weight 3 is a line, weight 4 is an xor-cross, and weight 5 is a union-cross.
-/

def m9AffineLine (p d : M9Point) : Set M9Point :=
  {x | ∃ t : M9F3, x = p + t • d}

def m9SetXor (S T : Set M9Point) : Set M9Point :=
  {x | (x ∈ S ∧ x ∉ T) ∨ (x ∉ S ∧ x ∈ T)}

private def m9e1 : M9Point := (1, 0)
private def m9e2 : M9Point := (0, 1)
private def m9diag : M9Point := (1, 1)

def m9BaseLine : Set M9Point := m9AffineLine 0 m9e1
def m9BaseXorCross : Set M9Point :=
  m9SetXor (m9AffineLine 0 m9e1) (m9AffineLine 0 m9e2)
def m9BaseUnionCross : Set M9Point :=
  m9AffineLine 0 m9e1 ∪ m9AffineLine 0 m9diag

noncomputable def m9Row (S : Set M9Point) : BoolSeq 9 := fun i =>
  @ite Bool (m9PointEquivFin9.symm i ∈ S) (Classical.propDecidable _) true false

noncomputable def m9RowOrbit (b x : BoolSeq 9) : Prop :=
  ∃ g : M9Affine, x = b.rightAct (m9AffinePermHom g)

/-- Affine lines plus two differently coloured cross orbits. -/
noncomputable def M9Relation : Set (BoolSeq 9) :=
  {x | m9RowOrbit (m9Row m9BaseLine) x ∨
    m9RowOrbit (m9Row m9BaseXorCross) x ∨
    m9RowOrbit (m9Row m9BaseUnionCross) x}

/-- Pull a permutation of the displayed nine points back to the affine plane. -/
noncomputable def m9Unrelabel (σ : Equiv.Perm (Fin 9)) : Equiv.Perm M9Point :=
  m9PointEquivFin9.trans (σ.trans m9PointEquivFin9.symm)

/-- Number of points in the support of a row, computed on the affine labels. -/
noncomputable def m9RowWeight (x : BoolSeq 9) : Nat :=
  Nat.card {p : M9Point // x (m9PointEquivFin9 p) = true}

private theorem m9RowWeight_rightAct (x : BoolSeq 9) (σ : Equiv.Perm (Fin 9)) :
    m9RowWeight (x.rightAct σ) = m9RowWeight x := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (m9Unrelabel σ)
    (fun p => by simp [m9Unrelabel, BoolSeq.rightAct])

theorem m9BaseLine_weight : m9RowWeight (m9Row m9BaseLine) = 3 := by
  rw [m9RowWeight]
  rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl M9Point)
    (p := fun p => m9Row m9BaseLine (m9PointEquivFin9 p) = true)
    (q := fun p => p.2 = 0) (fun p => by
      simp [m9Row, m9BaseLine, m9AffineLine, m9e1]
      decide +revert))]
  rw [Nat.card_eq_fintype_card]
  decide

theorem m9BaseXorCross_weight : m9RowWeight (m9Row m9BaseXorCross) = 4 := by
  rw [m9RowWeight]
  rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl M9Point)
    (p := fun p => m9Row m9BaseXorCross (m9PointEquivFin9 p) = true)
    (q := fun p => (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 ≠ 0 ∧ p.2 = 0))
    (fun p => by
      simp [m9Row, m9BaseXorCross, m9SetXor, m9AffineLine, m9e1, m9e2]
      decide +revert))]
  rw [Nat.card_eq_fintype_card]
  decide

theorem m9BaseUnionCross_weight : m9RowWeight (m9Row m9BaseUnionCross) = 5 := by
  rw [m9RowWeight]
  rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl M9Point)
    (p := fun p => m9Row m9BaseUnionCross (m9PointEquivFin9 p) = true)
    (q := fun p => p.2 = 0 ∨ p.1 = p.2) (fun p => by
      simp [m9Row, m9BaseUnionCross, m9AffineLine, m9e1, m9diag]
      decide +revert))]
  rw [Nat.card_eq_fintype_card]
  decide

private theorem m9RowOrbit_weight {b x : BoolSeq 9} (hx : m9RowOrbit b x) :
    m9RowWeight x = m9RowWeight b := by
  rcases hx with ⟨g, rfl⟩
  exact m9RowWeight_rightAct _ _

/-- The three orbit colours really are distinguished intrinsically by their
support sizes. -/
theorem m9Relation_weight_cases {x : BoolSeq 9} (hx : x ∈ M9Relation) :
    (m9RowWeight x = 3 ∧ m9RowOrbit (m9Row m9BaseLine) x) ∨
    (m9RowWeight x = 4 ∧ m9RowOrbit (m9Row m9BaseXorCross) x) ∨
    (m9RowWeight x = 5 ∧ m9RowOrbit (m9Row m9BaseUnionCross) x) := by
  rcases hx with hx | hx | hx
  · exact Or.inl ⟨(m9RowOrbit_weight hx).trans m9BaseLine_weight, hx⟩
  · exact Or.inr (Or.inl ⟨(m9RowOrbit_weight hx).trans m9BaseXorCross_weight, hx⟩)
  · exact Or.inr (Or.inr ⟨(m9RowOrbit_weight hx).trans m9BaseUnionCross_weight, hx⟩)

private theorem m9RowOrbit_rightAct (b x : BoolSeq 9) (h : M9Affine) :
    m9RowOrbit b (x.rightAct (m9AffinePermHom h)) ↔ m9RowOrbit b x := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g * h⁻¹, ?_⟩
    have hh := congrArg (fun z => z.rightAct (m9AffinePermHom h⁻¹)) hg
    simpa [← BoolSeq.rightAct_mul] using hh
  · rintro ⟨g, rfl⟩
    refine ⟨g * h, ?_⟩
    rw [← BoolSeq.rightAct_mul]
    simp

/-- Invariance of the nondegenerate relation, by orbit algebra. -/
theorem M9Natural_le_relationStabilizer :
    M9Natural ≤ relationStabilizer M9Relation := by
  rintro σ ⟨h, rfl⟩ x
  change
    (m9RowOrbit (m9Row m9BaseLine) (x.rightAct (m9AffinePermHom h)) ∨
      m9RowOrbit (m9Row m9BaseXorCross) (x.rightAct (m9AffinePermHom h)) ∨
      m9RowOrbit (m9Row m9BaseUnionCross) (x.rightAct (m9AffinePermHom h))) ↔ _
  rw [show x ∈ M9Relation ↔
      m9RowOrbit (m9Row m9BaseLine) x ∨
      m9RowOrbit (m9Row m9BaseXorCross) x ∨
      m9RowOrbit (m9Row m9BaseUnionCross) x by rfl]
  simp only [m9RowOrbit_rightAct]

theorem M9Relation_nonempty : M9Relation.Nonempty := by
  refine ⟨m9Row m9BaseLine, Or.inl ?_⟩
  exact ⟨1, by simp⟩

@[simp] private theorem m9Row_at_point (S : Set M9Point) (p : M9Point) :
    m9Row S (m9PointEquivFin9 p) = (p ∈ S) := by
  simp [m9Row]

@[simp] private theorem m9Row_at_point_false (S : Set M9Point) (p : M9Point) :
    m9Row S (m9PointEquivFin9 p) = false ↔ p ∉ S := by
  simp [m9Row]

/-! ## Recovering the affine plane from the weight-three orbit -/

private theorem m9QMap_smul (v x : M9Point) (t : M9F3) :
    m9QMap v (t • x) = t • m9QMap v x := by
  apply Prod.ext <;> simp [m9QMap] <;> ring

/-- Affine transformations carry affine lines to affine lines. -/
theorem m9Affine_mem_line_iff (g : M9Affine) (p d x : M9Point) :
    g • x ∈ m9AffineLine (g • p) (m9QMap g.2.1 d) ↔
      x ∈ m9AffineLine p d := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply (MulAction.toPerm g).injective
    change g • x = g • (p + t • d)
    rw [ht]
    change (g.1 + m9QMap g.2.1 p) + t • m9QMap g.2.1 d =
      g.1 + m9QMap g.2.1 (p + t • d)
    rw [m9QMap_add, m9QMap_smul]
    abel
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change g.1 + m9QMap g.2.1 (p + t • d) =
      (g.1 + m9QMap g.2.1 p) + t • m9QMap g.2.1 d
    rw [m9QMap_add, m9QMap_smul]
    abel

private theorem m9Row_rightAct_affine (S : Set M9Point) (g : M9Affine) :
    (m9Row S).rightAct (m9AffinePermHom g) =
      m9Row {x | g • x ∈ S} := by
  apply funext
  intro i
  obtain ⟨p, rfl⟩ := m9PointEquivFin9.surjective i
  simp [BoolSeq.rightAct, m9AffinePermHom, m9RelabelHom, m9Relabel, m9Row]

/-- The weight-three orbit is exactly the family of rows of affine lines with
nonzero direction. -/
theorem m9BaseLine_orbit_iff (x : BoolSeq 9) :
    m9RowOrbit (m9Row m9BaseLine) x ↔
      ∃ p d : M9Point, d ≠ 0 ∧ x = m9Row (m9AffineLine p d) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹ • 0, m9QMap g.2⁻¹.1 m9e1,
      m9QMap_ne_zero g.2⁻¹ m9e1 (by decide), ?_⟩
    rw [m9Row_rightAct_affine]
    apply congrArg m9Row
    ext x
    change (g • x ∈ m9BaseLine) ↔
      x ∈ m9AffineLine (g⁻¹ • 0) (m9QMap g.2⁻¹.1 m9e1)
    rw [← m9Affine_mem_line_iff g]
    have hinv : m9QMap g.2.1 (m9QMap g.2⁻¹.1 m9e1) = m9e1 := by
      rw [← m9QMap_mul]
      simp
    rw [hinv]
    simp [m9BaseLine]
  · rintro ⟨p, d, hd, rfl⟩
    obtain ⟨v, hv, -⟩ := m9Q8_regular_nonzero d m9e1 hd (by decide)
    let g : M9Affine := (-m9QMap v.1 p, v)
    refine ⟨g, ?_⟩
    rw [m9Row_rightAct_affine]
    apply congrArg m9Row
    ext x
    change (x ∈ m9AffineLine p d) ↔ g • x ∈ m9BaseLine
    have hgp : g • p = 0 := by
      change -m9QMap v.1 p + m9QMap v.1 p = 0
      exact neg_add_cancel _
    have hgd : m9QMap g.2.1 d = m9e1 := hv
    rw [← m9Affine_mem_line_iff g, hgp, hgd]
    rfl

private theorem m9_three_distinct_scalars_sum_zero (a b c : M9F3)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : a + b + c = 0 := by
  have hnotbc : b ∉ ({c} : Finset M9F3) := by simpa using hbc
  have hnotabc : a ∉ ({b, c} : Finset M9F3) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hca.symm⟩
  have hcard : ({a, b, c} : Finset M9F3).card = 3 := by
    rw [Finset.card_insert_of_notMem hnotabc,
      Finset.card_insert_of_notMem hnotbc]
    simp
  have huniv : ({a, b, c} : Finset M9F3) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  let S : M9F3 := ∑ t : M9F3, t
  have hneg : -S = S := by
    change -(∑ t : M9F3, t) = ∑ t : M9F3, t
    rw [← Finset.sum_neg_distrib]
    exact Equiv.sum_comp (Equiv.neg M9F3) id
  have hS : S = 0 := by
    have hchar : (3 : M9F3) = 0 := CharP.cast_eq_zero M9F3 3
    linear_combination hneg + S * hchar
  have hsum_insert : ∑ t ∈ ({a, b, c} : Finset M9F3), t = a + b + c := by
    rw [Finset.sum_insert hnotabc, Finset.sum_insert hnotbc]
    simp only [Finset.sum_singleton, add_assoc]
  calc
    a + b + c = ∑ t ∈ ({a, b, c} : Finset M9F3), t := hsum_insert.symm
    _ = S := by simp [huniv, S]
    _ = 0 := hS

private theorem m9_three_points_on_line_sum_zero (p d x y z : M9Point)
    (hd : d ≠ 0) (hx : x ∈ m9AffineLine p d)
    (hy : y ∈ m9AffineLine p d) (hz : z ∈ m9AffineLine p d)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) : x + y + z = 0 := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  rcases hz with ⟨c, rfl⟩
  have hab : a ≠ b := by
    intro h
    apply hxy
    rw [h]
  have hbc : b ≠ c := by
    intro h
    apply hyz
    rw [h]
  have hca : c ≠ a := by
    intro h
    apply hzx
    rw [h]
  have habc := m9_three_distinct_scalars_sum_zero a b c hab hbc hca
  have hp1 := congrArg Prod.fst (m9_three_add_eq_zero p)
  have hp2 := congrArg Prod.snd (m9_three_add_eq_zero p)
  simp only [Prod.fst_add, Prod.fst_zero] at hp1
  simp only [Prod.snd_add, Prod.snd_zero] at hp2
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_zero, Prod.smul_fst, smul_eq_mul]
    linear_combination hp1 + d.1 * habc
  · simp only [Prod.snd_add, Prod.snd_zero, Prod.smul_snd, smul_eq_mul]
    linear_combination hp2 + d.2 * habc

private theorem m9Row_rightAct_unrelabel (S : Set M9Point)
    (σ : Equiv.Perm (Fin 9)) :
    (m9Row S).rightAct σ = m9Row {x | m9Unrelabel σ x ∈ S} := by
  apply funext
  intro i
  obtain ⟨p, rfl⟩ := m9PointEquivFin9.surjective i
  simp [BoolSeq.rightAct, m9Unrelabel, m9Row]

private theorem m9Row_injective : Function.Injective m9Row := by
  intro S T h
  ext p
  have hp := congrFun h (m9PointEquivFin9 p)
  simpa [m9Row] using hp

/-- A stabilizer of the three-weight relation sends every affine-line row to
another affine-line row.  Weight separation is what prevents either cross
colour from intervening. -/
theorem m9_relationStabilizer_preserves_line_rows
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ relationStabilizer M9Relation)
    (p d : M9Point) (hd : d ≠ 0) :
    ∃ q e : M9Point, e ≠ 0 ∧
      (m9Row (m9AffineLine p d)).rightAct σ = m9Row (m9AffineLine q e) := by
  have horbit : m9RowOrbit (m9Row m9BaseLine) (m9Row (m9AffineLine p d)) :=
    (m9BaseLine_orbit_iff _).2 ⟨p, d, hd, rfl⟩
  have hrel : (m9Row (m9AffineLine p d)).rightAct σ ∈ M9Relation :=
    (hσ (m9Row (m9AffineLine p d))).2 (Or.inl horbit)
  have hw : m9RowWeight ((m9Row (m9AffineLine p d)).rightAct σ) = 3 := by
    rw [m9RowWeight_rightAct]
    exact (m9RowOrbit_weight horbit).trans m9BaseLine_weight
  rcases m9Relation_weight_cases hrel with ⟨_, hline⟩ |
      ⟨hfour, _⟩ | ⟨hfive, _⟩
  · exact (m9BaseLine_orbit_iff _).1 hline
  · omega
  · omega

private theorem m9_sum_zero_mem_line (x y z : M9Point)
    (hsum : x + y + z = 0) : z ∈ m9AffineLine x (y - x) := by
  refine ⟨-1, ?_⟩
  simp only [neg_smul, one_smul]
  have hx3 := m9_three_add_eq_zero x
  have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right hsum
  calc
    z = -(x + y) := hz
    _ = -(x + y) + (x + x + x) := by rw [hx3, add_zero]
    _ = x + -(y - x) := by abel

/-- Relation stabilization therefore induces an affine collineation on the
unrelabelled affine plane. -/
theorem m9_relationStabilizer_unrelabel_affine
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ relationStabilizer M9Relation) :
    ∃ (b : M9Point) (L : M9Point ≃+ M9Point),
      ∀ x, m9Unrelabel σ x = b + L x := by
  have hline (ρ : Equiv.Perm (Fin 9))
      (hρ : ρ ∈ relationStabilizer M9Relation) (p d : M9Point) (hd : d ≠ 0) :
      ∃ q e : M9Point, e ≠ 0 ∧
        (m9Row (m9AffineLine p d)).rightAct ρ = m9Row (m9AffineLine q e) :=
    m9_relationStabilizer_preserves_line_rows ρ hρ p d hd
  have htriples : m9PreservesLineTriples (m9Unrelabel σ) := by
    intro x y z hxy hyz hzx
    constructor
    · intro hsum
      have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
      obtain ⟨q, e, he, hrow⟩ := hline σ⁻¹
        ((relationStabilizer M9Relation).inv_mem hσ) x (y - x) hd
      have hset : {u | m9Unrelabel σ⁻¹ u ∈ m9AffineLine x (y - x)} =
          m9AffineLine q e := by
        apply m9Row_injective
        simpa only [m9Row_rightAct_unrelabel] using hrow
      have hxline : m9Unrelabel σ x ∈ m9AffineLine q e := by
        rw [← hset]
        simpa [m9Unrelabel] using
          (show x ∈ m9AffineLine x (y - x) from ⟨0, by simp⟩)
      have hyline : m9Unrelabel σ y ∈ m9AffineLine q e := by
        rw [← hset]
        simpa [m9Unrelabel] using
          (show y ∈ m9AffineLine x (y - x) from ⟨1, by simp⟩)
      have hzline : m9Unrelabel σ z ∈ m9AffineLine q e := by
        rw [← hset]
        simpa [m9Unrelabel] using m9_sum_zero_mem_line x y z hsum
      exact m9_three_points_on_line_sum_zero q e _ _ _ he hxline hyline hzline
        (fun h => hxy ((m9Unrelabel σ).injective h))
        (fun h => hyz ((m9Unrelabel σ).injective h))
        (fun h => hzx ((m9Unrelabel σ).injective h))
    · intro hsum
      have hd : m9Unrelabel σ y - m9Unrelabel σ x ≠ 0 :=
        sub_ne_zero.mpr ((m9Unrelabel σ).injective.ne hxy).symm
      obtain ⟨q, e, he, hrow⟩ := hline σ hσ (m9Unrelabel σ x)
        (m9Unrelabel σ y - m9Unrelabel σ x) hd
      have hset : {u | m9Unrelabel σ u ∈
          m9AffineLine (m9Unrelabel σ x)
            (m9Unrelabel σ y - m9Unrelabel σ x)} = m9AffineLine q e := by
        apply m9Row_injective
        simpa only [m9Row_rightAct_unrelabel] using hrow
      have hxline : x ∈ m9AffineLine q e := by
        rw [← hset]
        exact ⟨0, by simp⟩
      have hyline : y ∈ m9AffineLine q e := by
        rw [← hset]
        refine ⟨1, ?_⟩
        simp
      have hzline : z ∈ m9AffineLine q e := by
        rw [← hset]
        exact m9_sum_zero_mem_line _ _ _ hsum
      exact m9_three_points_on_line_sum_zero q e x y z he hxline hyline hzline
        hxy hyz hzx
  exact m9_line_stabilizer_affine (m9Unrelabel σ) htriples

private theorem m9BaseLine_nonconstant :
    ∃ i j, m9Row m9BaseLine i = true ∧ m9Row m9BaseLine j = false := by
  refine ⟨m9PointEquivFin9 (0, 0), m9PointEquivFin9 (0, 1), ?_, ?_⟩
  · rw [m9Row_at_point]
    exact ⟨0, by simp [m9BaseLine, m9AffineLine]⟩
  · rw [m9Row_at_point_false]
    change ¬(∃ t, (0, 1) = (0, 0) + t • m9e1)
    rintro ⟨t, ht⟩
    have := congrArg Prod.snd ht
    simp [m9BaseLine, m9AffineLine, m9e1] at this

private theorem m9BaseXorCross_nonconstant :
    ∃ i j, m9Row m9BaseXorCross i = true ∧ m9Row m9BaseXorCross j = false := by
  refine ⟨m9PointEquivFin9 (1, 0), m9PointEquivFin9 (0, 0), ?_, ?_⟩
  · rw [m9Row_at_point]
    left
    refine ⟨⟨1, by simp [m9AffineLine, m9e1]⟩, ?_⟩
    rintro ⟨t, ht⟩
    have := congrArg Prod.fst ht
    simp [m9AffineLine, m9e2] at this
  · rw [m9Row_at_point_false]
    change ¬(((0, 0) ∈ m9AffineLine 0 m9e1 ∧
      (0, 0) ∉ m9AffineLine 0 m9e2) ∨
      ((0, 0) ∉ m9AffineLine 0 m9e1 ∧ (0, 0) ∈ m9AffineLine 0 m9e2))
    intro hxor
    have hA : (0, 0) ∈ m9AffineLine 0 m9e1 := ⟨0, by simp [m9AffineLine]⟩
    have hB : (0, 0) ∈ m9AffineLine 0 m9e2 := ⟨0, by simp [m9AffineLine]⟩
    rcases hxor with ⟨_, hnB⟩ | ⟨hnA, _⟩
    · exact hnB hB
    · exact hnA hA

private theorem m9BaseUnionCross_nonconstant :
    ∃ i j, m9Row m9BaseUnionCross i = true ∧ m9Row m9BaseUnionCross j = false := by
  refine ⟨m9PointEquivFin9 (0, 0), m9PointEquivFin9 (0, 1), ?_, ?_⟩
  · rw [m9Row_at_point]
    exact Or.inl ⟨0, by simp [m9AffineLine]⟩
  · rw [m9Row_at_point_false]
    change ¬((0, 1) ∈ m9AffineLine 0 m9e1 ∨
      (0, 1) ∈ m9AffineLine 0 m9diag)
    push_neg
    constructor <;> intro h <;> rcases h with ⟨t, ht⟩
    · have := congrArg Prod.snd ht
      simp [m9AffineLine, m9e1] at this
    · have h1 := congrArg Prod.fst ht
      have h2 := congrArg Prod.snd ht
      simp [m9AffineLine, m9diag] at h1 h2
      exact zero_ne_one (h1.trans h2.symm)

private theorem m9_nonconstant_of_rowOrbit {b x : BoolSeq 9}
    (hb : ∃ i j, b i = true ∧ b j = false) (hx : m9RowOrbit b x) :
    ∃ i j, x i = true ∧ x j = false := by
  rcases hb with ⟨i, j, hi, hj⟩
  rcases hx with ⟨g, rfl⟩
  refine ⟨(m9AffinePermHom g).symm i, (m9AffinePermHom g).symm j, ?_, ?_⟩ <;>
    simpa [BoolSeq.rightAct] using ‹b _ = _›

/-- Every row of the displayed relation is genuinely moved by the natural
`M₉` action.  This avoids relying on the terminal's later removal of constant
rows. -/
theorem M9Relation_moving_rows (x : BoolSeq 9) (hx : x ∈ M9Relation) :
    ∃ σ : Equiv.Perm (Fin 9), σ ∈ M9Natural ∧ x.rightAct σ ≠ x := by
  have hnc : ∃ i j, x i = true ∧ x j = false := by
    rcases hx with h | h | h
    · exact m9_nonconstant_of_rowOrbit m9BaseLine_nonconstant h
    · exact m9_nonconstant_of_rowOrbit m9BaseXorCross_nonconstant h
    · exact m9_nonconstant_of_rowOrbit m9BaseUnionCross_nonconstant h
  rcases hnc with ⟨i, j, hi, hj⟩
  obtain ⟨σ, hσ, hσji⟩ := M9Natural_transitive j i
  refine ⟨σ, hσ, ?_⟩
  intro heq
  have h_at_j := congrFun heq j
  simp only [BoolSeq.rightAct_apply, hσji, hi, hj] at h_at_j
  exact Bool.noConfusion h_at_j

/-! ## Structural linear-algebra input for cross recovery

The remaining cross-to-quaternion step has to pass through the canonical four
directions and `m9_two_matchings_exact_stabilizer`; a finite truth table is not
an acceptable substitute.  We retain the independently useful determinant
step below, proved by exhibiting a kernel vector rather than enumerating
`F₃²`. -/

/-- Two vectors have the same (projective) direction when one is a nonzero
scalar multiple of the other. -/
def M9SameDirection (u v : M9Point) : Prop :=
  ∃ a : M9F3, a ≠ 0 ∧ v = a • u

theorem m9_sameDirection_refl (u : M9Point) : M9SameDirection u u := by
  exact ⟨1, one_ne_zero, by simp⟩

theorem m9_sameDirection_symm {u v : M9Point}
    (h : M9SameDirection u v) : M9SameDirection v u := by
  rcases h with ⟨a, ha, rfl⟩
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul]

theorem m9_sameDirection_trans {u v w : M9Point}
    (huv : M9SameDirection u v) (hvw : M9SameDirection v w) :
    M9SameDirection u w := by
  rcases huv with ⟨a, ha, rfl⟩
  rcases hvw with ⟨b, hb, rfl⟩
  exact ⟨b * a, mul_ne_zero hb ha, by rw [smul_smul]⟩

abbrev M9NonzeroPoint := {u : M9Point // u ≠ 0}

private instance m9DirectionSetoid : Setoid M9NonzeroPoint where
  r u v := M9SameDirection u.1 v.1
  iseqv := ⟨fun u => m9_sameDirection_refl u.1,
    fun {_ _} h => m9_sameDirection_symm h,
    fun {_ _ _} h₁ h₂ => m9_sameDirection_trans h₁ h₂⟩

/-- The canonical projective quotient of the eight nonzero vectors. -/
def M9ProjectiveDirection := Quotient m9DirectionSetoid

/-- A nonzero scalar in `F₃` is intrinsically one of `1,-1`; this uses
Fermat's identity and factorisation, not inspection of the field elements. -/
theorem m9_nonzero_scalar_eq_one_or_neg_one (a : M9F3) (ha : a ≠ 0) :
    a = 1 ∨ a = -1 := by
  have ha2 : a ^ 2 = 1 := by
    simpa [ha] using (ZMod.pow_card_sub_one a)
  have hfac : (a - 1) * (a + 1) = 0 := by
    calc
      (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
      _ = 0 := by rw [ha2]; simp
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- The fourth standard representative, beside `e₁`, `e₂`, and the diagonal. -/
def m9anti : M9Point := (1, -1)

def m9ProjectiveE1 : M9ProjectiveDirection :=
  Quotient.mk' (⟨m9e1, by simp [m9e1]⟩ : M9NonzeroPoint)
def m9ProjectiveE2 : M9ProjectiveDirection :=
  Quotient.mk' (⟨m9e2, by simp [m9e2]⟩ : M9NonzeroPoint)
def m9ProjectiveDiag : M9ProjectiveDirection :=
  Quotient.mk' (⟨m9diag, by simp [m9diag]⟩ : M9NonzeroPoint)
def m9ProjectiveAnti : M9ProjectiveDirection :=
  Quotient.mk' (⟨m9anti, by simp [m9anti]⟩ : M9NonzeroPoint)

/-- Every projective direction has a standard representative.  The splits ask
only whether a coordinate vanishes; the field step is the factorisation lemma. -/
theorem m9_projectiveDirection_four_representatives (D : M9ProjectiveDirection) :
    D = m9ProjectiveE1 ∨ D = m9ProjectiveE2 ∨
      D = m9ProjectiveDiag ∨ D = m9ProjectiveAnti := by
  refine Quotient.inductionOn D ?_
  rintro ⟨u, hu⟩
  by_cases hu1 : u.1 = 0
  · have hu2 : u.2 ≠ 0 := by
      intro hu2
      exact hu (Prod.ext hu1 hu2)
    apply Or.inr; apply Or.inl
    change Quotient.mk _ (⟨u, hu⟩ : M9NonzeroPoint) =
      Quotient.mk _ (⟨m9e2, by simp [m9e2]⟩ : M9NonzeroPoint)
    symm
    apply Quotient.sound
    refine ⟨u.2, hu2, ?_⟩
    apply Prod.ext <;> simp [m9e2, hu1]
  · by_cases hu2 : u.2 = 0
    · apply Or.inl
      change Quotient.mk _ (⟨u, hu⟩ : M9NonzeroPoint) =
        Quotient.mk _ (⟨m9e1, by simp [m9e1]⟩ : M9NonzeroPoint)
      symm
      apply Quotient.sound
      refine ⟨u.1, hu1, ?_⟩
      apply Prod.ext <;> simp [m9e1, hu2]
    · have hr : u.2 / u.1 ≠ 0 := div_ne_zero hu2 hu1
      rcases m9_nonzero_scalar_eq_one_or_neg_one (u.2 / u.1) hr with hr | hr
      · apply Or.inr; apply Or.inr; apply Or.inl
        change Quotient.mk _ (⟨u, hu⟩ : M9NonzeroPoint) =
          Quotient.mk _ (⟨m9diag, by simp [m9diag]⟩ : M9NonzeroPoint)
        symm
        apply Quotient.sound
        refine ⟨u.1, hu1, ?_⟩
        apply Prod.ext
        · simp [m9diag]
        · have : u.2 = u.1 := (div_eq_one_iff_eq hu1).mp hr
          simp [m9diag, this]
      · apply Or.inr; apply Or.inr; apply Or.inr
        change Quotient.mk _ (⟨u, hu⟩ : M9NonzeroPoint) =
          Quotient.mk _ (⟨m9anti, by simp [m9anti]⟩ : M9NonzeroPoint)
        symm
        apply Quotient.sound
        refine ⟨u.1, hu1, ?_⟩
        apply Prod.ext
        · simp [m9anti]
        ·
          have : u.2 = -u.1 := by
            have h := (div_eq_iff hu1).mp hr
            simpa using h
          simp [m9anti, this]

private theorem m9_standard_projective_ne (u v : M9Point)
    (hu : u ≠ 0) (hv : v ≠ 0) (hnot : ¬ M9SameDirection u v) :
    (Quotient.mk' (⟨u, hu⟩ : M9NonzeroPoint) : M9ProjectiveDirection) ≠
      Quotient.mk' (⟨v, hv⟩ : M9NonzeroPoint) := by
  intro h
  exact hnot (Quotient.exact h)

private theorem m9ProjectiveE1_ne_E2 : m9ProjectiveE1 ≠ m9ProjectiveE2 := by
  apply m9_standard_projective_ne
  rintro ⟨a, ha, h⟩
  exact (one_ne_zero : (1 : M9F3) ≠ 0)
    (by simpa [m9e1, m9e2] using congrArg Prod.snd h)

private theorem m9ProjectiveE1_ne_Diag : m9ProjectiveE1 ≠ m9ProjectiveDiag := by
  apply m9_standard_projective_ne
  rintro ⟨a, ha, h⟩
  exact (one_ne_zero : (1 : M9F3) ≠ 0)
    (by simpa [m9e1, m9diag] using congrArg Prod.snd h)

private theorem m9ProjectiveE1_ne_Anti : m9ProjectiveE1 ≠ m9ProjectiveAnti := by
  apply m9_standard_projective_ne
  rintro ⟨a, ha, h⟩
  have hs := congrArg Prod.snd h
  simp [m9e1, m9anti] at hs

private theorem m9ProjectiveE2_ne_Diag : m9ProjectiveE2 ≠ m9ProjectiveDiag := by
  apply m9_standard_projective_ne
  rintro ⟨a, ha, h⟩
  exact (one_ne_zero : (1 : M9F3) ≠ 0)
    (by simpa [m9e2, m9diag] using congrArg Prod.fst h)

private theorem m9ProjectiveE2_ne_Anti : m9ProjectiveE2 ≠ m9ProjectiveAnti := by
  apply m9_standard_projective_ne
  rintro ⟨a, ha, h⟩
  exact (one_ne_zero : (1 : M9F3) ≠ 0)
    (by simpa [m9e2, m9anti] using congrArg Prod.fst h)

private theorem m9ProjectiveDiag_ne_Anti : m9ProjectiveDiag ≠ m9ProjectiveAnti := by
  apply m9_standard_projective_ne
  rintro ⟨a, ha, h⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [m9diag, m9anti] at h1 h2
  have hx : (1 : M9F3) = -1 := h1.trans h2.symm
  have htwo : (2 : M9F3) = 0 := by
    linear_combination hx
  have hdiv : 3 ∣ 2 := (CharP.cast_eq_zero_iff M9F3 3 2).mp htwo
  omega

/-- Canonical coordinates on the four projective directions.  The chosen
labelling is `e₁ ↦ 00`, `e₂ ↦ 10`, `diag ↦ 01`, `anti ↦ 11`. -/
noncomputable def m9ProjectiveDirectionEquiv :
    M9ProjectiveDirection ≃ M9Direction := by
  classical
  refine ⟨(fun D =>
      (if D = m9ProjectiveE2 ∨ D = m9ProjectiveAnti then 1 else 0,
        if D = m9ProjectiveDiag ∨ D = m9ProjectiveAnti then 1 else 0)),
    (fun z => if z.1 = 0 then
      if z.2 = 0 then m9ProjectiveE1 else m9ProjectiveDiag
    else if z.2 = 0 then m9ProjectiveE2 else m9ProjectiveAnti), ?_, ?_⟩
  · intro D
    rcases m9_projectiveDirection_four_representatives D with
      rfl | rfl | rfl | rfl
    · simp [m9ProjectiveE1_ne_E2, m9ProjectiveE1_ne_Diag,
        m9ProjectiveE1_ne_Anti]
    · simp [m9ProjectiveE1_ne_E2, m9ProjectiveE2_ne_Diag,
        m9ProjectiveE2_ne_Anti]
    · simp [m9ProjectiveE1_ne_Diag, m9ProjectiveE2_ne_Diag,
        m9ProjectiveE2_ne_Diag.symm, m9ProjectiveDiag_ne_Anti]
    · simp [m9ProjectiveE1_ne_Anti, m9ProjectiveE2_ne_Anti,
        m9ProjectiveDiag_ne_Anti]
  · intro z
    by_cases h1 : z.1 = 0
    · by_cases h2 : z.2 = 0
      · apply Prod.ext <;> simp [h1, h2, m9ProjectiveE1_ne_E2,
          m9ProjectiveE1_ne_Diag, m9ProjectiveE1_ne_Anti]
      · have h2one : z.2 = 1 := by omega
        apply Prod.ext <;> simp [h1, h2, h2one, m9ProjectiveE1_ne_Diag,
          m9ProjectiveE2_ne_Diag, m9ProjectiveE2_ne_Diag.symm,
          m9ProjectiveDiag_ne_Anti]
    · have h1one : z.1 = 1 := by omega
      by_cases h2 : z.2 = 0
      · apply Prod.ext <;> simp [h1, h1one, h2, m9ProjectiveE1_ne_E2,
          m9ProjectiveE2_ne_Diag, m9ProjectiveE2_ne_Anti]
      · have h2one : z.2 = 1 := by omega
        apply Prod.ext <;> simp [h1, h1one, h2, h2one]

@[simp] theorem m9ProjectiveDirectionEquiv_e1 :
    m9ProjectiveDirectionEquiv m9ProjectiveE1 = (0, 0) := by
  simp [m9ProjectiveDirectionEquiv, m9ProjectiveE1_ne_E2,
    m9ProjectiveE1_ne_Diag, m9ProjectiveE1_ne_Anti]

@[simp] theorem m9ProjectiveDirectionEquiv_e2 :
    m9ProjectiveDirectionEquiv m9ProjectiveE2 = (1, 0) := by
  simp [m9ProjectiveDirectionEquiv, m9ProjectiveE2_ne_Diag,
    m9ProjectiveE2_ne_Anti]

@[simp] theorem m9ProjectiveDirectionEquiv_diag :
    m9ProjectiveDirectionEquiv m9ProjectiveDiag = (0, 1) := by
  simp [m9ProjectiveDirectionEquiv, m9ProjectiveE2_ne_Diag,
    m9ProjectiveE2_ne_Diag.symm, m9ProjectiveDiag_ne_Anti]

@[simp] theorem m9ProjectiveDirectionEquiv_anti :
    m9ProjectiveDirectionEquiv m9ProjectiveAnti = (1, 1) := by
  simp [m9ProjectiveDirectionEquiv]

/-- The xor-cross orbit is the first projective matching. -/
def m9ProjectiveXorMatching (D E : M9ProjectiveDirection) : Prop :=
  m9DirectionMatching m9MatchingA
    (m9ProjectiveDirectionEquiv D) (m9ProjectiveDirectionEquiv E)

/-- The union-cross orbit is the second projective matching. -/
def m9ProjectiveUnionMatching (D E : M9ProjectiveDirection) : Prop :=
  m9DirectionMatching m9MatchingB
    (m9ProjectiveDirectionEquiv D) (m9ProjectiveDirectionEquiv E)

/-- On the four displayed directions, xor-crosses are exactly the two edges
`{e₁,e₂}` and `{diag,anti}` of matching A. -/
theorem m9_xorcross_direction_pairs_are_matchingA :
    m9ProjectiveXorMatching m9ProjectiveE1 m9ProjectiveE2 ∧
      m9ProjectiveXorMatching m9ProjectiveDiag m9ProjectiveAnti := by
  constructor <;>
    simp [m9ProjectiveXorMatching, m9DirectionMatching, m9MatchingA]

/-- Likewise union-crosses give `{e₁,diag}` and `{e₂,anti}`, exactly matching
B.  These two statements are the promised explicit cross-orbit labelling. -/
theorem m9_unioncross_direction_pairs_are_matchingB :
    m9ProjectiveUnionMatching m9ProjectiveE1 m9ProjectiveDiag ∧
      m9ProjectiveUnionMatching m9ProjectiveE2 m9ProjectiveAnti := by
  constructor <;>
    simp [m9ProjectiveUnionMatching, m9DirectionMatching, m9MatchingB]

/-- An additive equivalence respects multiplication by every nonzero scalar of
`F₃`; the projective construction needs no stronger linearity assertion. -/
theorem m9_addEquiv_smul_nonzero (L : M9Point ≃+ M9Point)
    (a : M9F3) (ha : a ≠ 0) (x : M9Point) : L (a • x) = a • L x := by
  rcases m9_nonzero_scalar_eq_one_or_neg_one a ha with rfl | rfl
  · simp
  · simp

private def m9NonzeroMap (L : M9Point ≃+ M9Point) :
    M9NonzeroPoint ≃ M9NonzeroPoint :=
  Equiv.subtypeEquiv L.toEquiv
    (p := fun x : M9Point => x ≠ 0) (q := fun x : M9Point => x ≠ 0)
    (fun x => by simp)

private theorem m9NonzeroMap_respects_direction (L : M9Point ≃+ M9Point)
    {u v : M9NonzeroPoint} (h : u ≈ v) :
    m9NonzeroMap L u ≈ m9NonzeroMap L v := by
  change M9SameDirection u.1 v.1 at h
  change M9SameDirection (m9NonzeroMap L u).1 (m9NonzeroMap L v).1
  rcases h with ⟨a, ha, hv⟩
  refine ⟨a, ha, ?_⟩
  change L v.1 = a • L u.1
  rw [hv, m9_addEquiv_smul_nonzero L a ha]

/-- Every additive equivalence induces, functorially, an equivalence of the
canonical projective directions. -/
def m9ProjectiveDirectionMap (L : M9Point ≃+ M9Point) :
    M9ProjectiveDirection ≃ M9ProjectiveDirection where
  toFun := Quotient.map (m9NonzeroMap L)
    (fun {_ _} h => m9NonzeroMap_respects_direction L h)
  invFun := Quotient.map (m9NonzeroMap L.symm)
    (fun {_ _} h => m9NonzeroMap_respects_direction L.symm h)
  left_inv := by
    intro D
    refine Quotient.inductionOn D ?_
    intro u
    change Quotient.mk' (m9NonzeroMap L.symm (m9NonzeroMap L u)) = Quotient.mk' u
    congr 1
    apply Subtype.ext
    exact L.symm_apply_apply u.1
  right_inv := by
    intro D
    refine Quotient.inductionOn D ?_
    intro u
    change Quotient.mk' (m9NonzeroMap L (m9NonzeroMap L.symm u)) = Quotient.mk' u
    congr 1
    apply Subtype.ext
    exact L.apply_symm_apply u.1

/-- The direction map sends the class represented by `u` to that represented
by `L u`. -/
@[simp] theorem m9ProjectiveDirectionMap_mk (L : M9Point ≃+ M9Point)
    (u : M9NonzeroPoint) :
    m9ProjectiveDirectionMap L (Quotient.mk' u) =
      Quotient.mk' (m9NonzeroMap L u) := by
  rfl

/-- The permutation of Klein-four coordinates induced by an additive
collineation. -/
noncomputable def m9DirectionPermutation (L : M9Point ≃+ M9Point) :
    Equiv.Perm M9Direction :=
  m9ProjectiveDirectionEquiv.symm.trans
    ((m9ProjectiveDirectionMap L).trans m9ProjectiveDirectionEquiv)

/-- **Cross orbit → two matchings → V4.**  Once the xor- and union-cross set
identities have recovered their unordered projective direction pairs, their
induced map preserves matching A and matching B.  The exact two-matching
stabilizer then says that it is a Klein-four translation. -/
theorem m9_cross_orbits_two_matchings
    (L : M9Point ≃+ M9Point)
    (hxor : ∀ D E, m9ProjectiveXorMatching
        (m9ProjectiveDirectionMap L D) (m9ProjectiveDirectionMap L E) ↔
      m9ProjectiveXorMatching D E)
    (hunion : ∀ D E, m9ProjectiveUnionMatching
        (m9ProjectiveDirectionMap L D) (m9ProjectiveDirectionMap L E) ↔
      m9ProjectiveUnionMatching D E) :
    ∃ c : M9Direction, m9DirectionPermutation L = Equiv.addRight c := by
  have hA : m9PreservesDirectionMatching (m9DirectionPermutation L)
      m9MatchingA := by
    intro x y
    simpa [m9DirectionPermutation, m9ProjectiveXorMatching] using
      hxor (m9ProjectiveDirectionEquiv.symm x)
        (m9ProjectiveDirectionEquiv.symm y)
  have hB : m9PreservesDirectionMatching (m9DirectionPermutation L)
      m9MatchingB := by
    intro x y
    simpa [m9DirectionPermutation, m9ProjectiveUnionMatching] using
      hunion (m9ProjectiveDirectionEquiv.symm x)
        (m9ProjectiveDirectionEquiv.symm y)
  exact (m9_two_matchings_exact_stabilizer (m9DirectionPermutation L)).mp
    ⟨hA, hB⟩

/-- Additivity over the prime field gives scalar compatibility also at zero. -/
theorem m9_addEquiv_smul (L : M9Point ≃+ M9Point)
    (a : M9F3) (x : M9Point) : L (a • x) = a • L x := by
  by_cases ha : a = 0
  · subst a; simp
  · exact m9_addEquiv_smul_nonzero L a ha x

/-- A centered line is transported to the centered line of the induced
projective direction.  This is the point-level bridge used to read cross
colours on the direction quotient. -/
theorem m9_addEquiv_mem_centeredLine_iff (L : M9Point ≃+ M9Point)
    (d x : M9Point) :
    L x ∈ m9AffineLine 0 (L d) ↔ x ∈ m9AffineLine 0 d := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply L.injective
    simpa [m9_addEquiv_smul] using ha
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    simp [m9_addEquiv_smul]

/-- Equality of centered lines recovers exactly `SameDirection`.  In
particular, no coordinate labelling is hidden in the projective quotient. -/
theorem m9_centeredLine_eq_iff_sameDirection (u v : M9Point)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    m9AffineLine 0 u = m9AffineLine 0 v ↔ M9SameDirection u v := by
  constructor
  · intro hline
    have hvline : v ∈ m9AffineLine 0 u := by
      rw [hline]
      exact ⟨1, by simp⟩
    rcases hvline with ⟨a, ha⟩
    have hva : v = a • u := by simpa using ha
    have ha0 : a ≠ 0 := by
      intro ha0
      subst a
      exact hv (by simpa using hva)
    exact ⟨a, ha0, hva⟩
  · rintro ⟨a, ha, rfl⟩
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t * a⁻¹, ?_⟩
      simp only [zero_add, smul_smul]
      rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
    · rintro ⟨t, rfl⟩
      refine ⟨t * a, ?_⟩
      simp [smul_smul]

/-- A centered xor-cross, parameterised without choosing names for its two
projective directions. -/
def m9CenteredXorCross (d e : M9Point) : Set M9Point :=
  m9SetXor (m9AffineLine 0 d) (m9AffineLine 0 e)

/-- The weight-four cross construction is functorial on canonical projective
directions.  Thus an additive equivalence preserves the matching consisting
of the two direction pairs represented by its xor-crosses. -/
theorem m9_addEquiv_mem_centeredXorCross_iff (L : M9Point ≃+ M9Point)
    (d e x : M9Point) :
    L x ∈ m9CenteredXorCross (L d) (L e) ↔
      x ∈ m9CenteredXorCross d e := by
  simp only [m9CenteredXorCross, m9SetXor, Set.mem_setOf_eq]
  rw [m9_addEquiv_mem_centeredLine_iff,
    m9_addEquiv_mem_centeredLine_iff]

/-- The analogous transport for the weight-five union-cross. -/
def m9CenteredUnionCross (d e : M9Point) : Set M9Point :=
  m9AffineLine 0 d ∪ m9AffineLine 0 e

/-- The same two cross constructions with their affine centre exposed. -/
def m9AffineXorCross (p d e : M9Point) : Set M9Point :=
  m9SetXor (m9AffineLine p d) (m9AffineLine p e)

def m9AffineUnionCross (p d e : M9Point) : Set M9Point :=
  m9AffineLine p d ∪ m9AffineLine p e

/-- Central symmetry is an intrinsic predicate on a point set.  The extra
inside/outside clause distinguishes the odd union-cross from the even
xor-cross. -/
def M9IsXorCrossCenter (S : Set M9Point) (p : M9Point) : Prop :=
  p ∉ S ∧ ∀ x, x ∈ S ↔ p + p - x ∈ S

def M9IsUnionCrossCenter (S : Set M9Point) (p : M9Point) : Prop :=
  p ∈ S ∧ ∀ x, x ∈ S ↔ p + p - x ∈ S

private theorem m9_central_symmetry_centers_eq (S : Set M9Point)
    (p q : M9Point)
    (hp : ∀ x, x ∈ S ↔ p + p - x ∈ S)
    (hq : ∀ x, x ∈ S ↔ q + q - x ∈ S)
    (hcard : Nat.card S = 4 ∨ Nat.card S = 5) : p = q := by
  letI := Fintype.ofFinite S
  let t : M9Point := (q + q) - (p + p)
  have htrans (x : M9Point) : x ∈ S ↔ x + t ∈ S := by
    constructor
    · intro hx
      have hpx : p + p - x ∈ S := (hp x).1 hx
      have hqx : q + q - (p + p - x) ∈ S :=
        (hq (p + p - x)).1 hpx
      convert hqx using 1 <;> simp only [t] <;> abel
    · intro hxt
      have hqx : q + q - (x + t) ∈ S := (hq (x + t)).1 hxt
      have hpx : p + p - (q + q - (x + t)) ∈ S :=
        (hp (q + q - (x + t))).1 hqx
      convert hpx using 1 <;> simp only [t] <;> abel
  let τ : S ≃ S := {
    toFun x := ⟨x.1 + t, (htrans x.1).1 x.2⟩
    invFun x := ⟨x.1 - t, by
      apply (htrans (x.1 - t)).2
      simpa using x.2⟩
    left_inv x := by apply Subtype.ext; simp
    right_inv x := by apply Subtype.ext; simp }
  have hsum := Equiv.sum_comp τ (fun x : S => x.1)
  change (∑ x : S, (x.1 + t)) = ∑ x : S, x.1 at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const] at hsum
  have ht : Fintype.card S • t = 0 := by
    exact add_left_cancel (hsum.trans (add_zero _).symm)
  have ht0 : t = 0 := by
    have hcard' : Fintype.card S = 4 ∨ Fintype.card S = 5 := by
      simpa [Nat.card_eq_fintype_card] using hcard
    rcases hcard' with h4 | h5
    · rw [h4] at ht
      change (4 • t.1, 4 • t.2) = (0, 0) at ht
      simp only [Prod.mk.injEq, nsmul_eq_mul] at ht
      have h3 : (3 : M9F3) = 0 := CharP.cast_eq_zero M9F3 3
      apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero]
      · linear_combination ht.1 - t.1 * h3
      · linear_combination ht.2 - t.2 * h3
    · rw [h5] at ht
      change (5 • t.1, 5 • t.2) = (0, 0) at ht
      simp only [Prod.mk.injEq, nsmul_eq_mul] at ht
      have h3 : (3 : M9F3) = 0 := CharP.cast_eq_zero M9F3 3
      apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero]
      · linear_combination -ht.1 + 2 * t.1 * h3
      · linear_combination -ht.2 + 2 * t.2 * h3
  have htwice : q + q = p + p := sub_eq_zero.mp ht0
  have hthree := m9_three_add_eq_zero (q - p)
  have htwo : (q - p) + (q - p) = 0 := by
    calc
      (q - p) + (q - p) = (q + q) - (p + p) := by abel
      _ = 0 := sub_eq_zero.mpr htwice
  have hqp : q - p = 0 := by
    calc
      q - p = ((q - p) + (q - p)) + (q - p) := by rw [htwo, zero_add]
      _ = 0 := hthree
  exact (sub_eq_zero.mp hqp).symm

/-- A four-point xor-cross has at most one intrinsic symmetry centre. -/
theorem m9_xorCross_center_unique (S : Set M9Point)
    (hcard : Nat.card S = 4) {p q : M9Point}
    (hp : M9IsXorCrossCenter S p) (hq : M9IsXorCrossCenter S q) : p = q :=
  m9_central_symmetry_centers_eq S p q hp.2 hq.2 (Or.inl hcard)

/-- A five-point union-cross has at most one intrinsic symmetry centre. -/
theorem m9_unionCross_center_unique (S : Set M9Point)
    (hcard : Nat.card S = 5) {p q : M9Point}
    (hp : M9IsUnionCrossCenter S p) (hq : M9IsUnionCrossCenter S q) : p = q :=
  m9_central_symmetry_centers_eq S p q hp.2 hq.2 (Or.inr hcard)

private theorem m9_mem_affineLine_reflect_iff (p d x : M9Point) :
    p + p - x ∈ m9AffineLine p d ↔ x ∈ m9AffineLine p d := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    calc
      x = p + p - (p + a • d) := by rw [← ha]; abel
      _ = p + (-a) • d := by simp only [neg_smul]; abel
  · rintro ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    simp only [neg_smul]
    abel

/-- The displayed affine xor-cross is centrally symmetric about its omitted
intersection point. -/
theorem m9_affineXorCross_is_center (p d e : M9Point) :
    M9IsXorCrossCenter (m9AffineXorCross p d e) p := by
  constructor
  · intro hp
    have hpd : p ∈ m9AffineLine p d := ⟨0, by simp⟩
    have hpe : p ∈ m9AffineLine p e := ⟨0, by simp⟩
    rcases hp with ⟨_, hn⟩ | ⟨hn, _⟩
    · exact hn hpe
    · exact hn hpd
  · intro x
    simp only [m9AffineXorCross, m9SetXor, Set.mem_setOf_eq]
    rw [m9_mem_affineLine_reflect_iff, m9_mem_affineLine_reflect_iff]

/-- The displayed affine union-cross is centrally symmetric about its common
intersection point. -/
theorem m9_affineUnionCross_is_center (p d e : M9Point) :
    M9IsUnionCrossCenter (m9AffineUnionCross p d e) p := by
  constructor
  · exact Or.inl ⟨0, by simp⟩
  · intro x
    simp only [m9AffineUnionCross, Set.mem_union]
    rw [m9_mem_affineLine_reflect_iff, m9_mem_affineLine_reflect_iff]

theorem m9_addEquiv_mem_centeredUnionCross_iff (L : M9Point ≃+ M9Point)
    (d e x : M9Point) :
    L x ∈ m9CenteredUnionCross (L d) (L e) ↔
      x ∈ m9CenteredUnionCross d e := by
  simp only [m9CenteredUnionCross, Set.mem_union]
  rw [m9_addEquiv_mem_centeredLine_iff,
    m9_addEquiv_mem_centeredLine_iff]

/-! ## Intrinsic recovery of the two directions of a cross -/

/-- A point set is the symmetric-difference cross of two projective
directions. -/
def IsXorCrossOfDirections (S : Set M9Point)
    (D E : M9ProjectiveDirection) : Prop :=
  ∃ d e : M9NonzeroPoint,
    Quotient.mk' d = D ∧ Quotient.mk' e = E ∧
      S = m9CenteredXorCross d.1 e.1

/-- A point set is the union cross of two projective directions. -/
def IsUnionCrossOfDirections (S : Set M9Point)
    (D E : M9ProjectiveDirection) : Prop :=
  ∃ d e : M9NonzeroPoint,
    Quotient.mk' d = D ∧ Quotient.mk' e = E ∧
      S = m9CenteredUnionCross d.1 e.1

private theorem m9_nonzero_mem_centeredLine_iff_sameDirection
    (u v : M9Point) (hu : u ≠ 0) (hv : v ≠ 0) :
    v ∈ m9AffineLine 0 u ↔ M9SameDirection u v := by
  constructor
  · rintro ⟨a, ha⟩
    have hvau : v = a • u := by simpa using ha
    have ha0 : a ≠ 0 := by
      intro ha0
      subst a
      exact hv (by simpa using hvau)
    exact ⟨a, ha0, hvau⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, by simp⟩

private theorem m9_xorCross_pair_unique
    (d e u v : M9NonzeroPoint)
    (hde : ¬ M9SameDirection d.1 e.1)
    (_huv : ¬ M9SameDirection u.1 v.1)
    (hset : m9CenteredXorCross d.1 e.1 =
      m9CenteredXorCross u.1 v.1) :
    (M9SameDirection d.1 u.1 ∧ M9SameDirection e.1 v.1) ∨
      (M9SameDirection d.1 v.1 ∧ M9SameDirection e.1 u.1) := by
  have hdmem : d.1 ∈ m9CenteredXorCross d.1 e.1 := by
    left
    refine ⟨⟨1, by simp⟩, ?_⟩
    intro hdine
    have hed := (m9_nonzero_mem_centeredLine_iff_sameDirection
      e.1 d.1 e.2 d.2).mp hdine
    exact hde (m9_sameDirection_symm hed)
  have hemel : e.1 ∈ m9CenteredXorCross d.1 e.1 := by
    right
    refine ⟨?_, ⟨1, by simp⟩⟩
    exact fun heind => hde ((m9_nonzero_mem_centeredLine_iff_sameDirection
      d.1 e.1 d.2 e.2).mp heind)
  have hdright : M9SameDirection u.1 d.1 ∨ M9SameDirection v.1 d.1 := by
    have hm := hset ▸ hdmem
    rcases hm with h | h
    · exact Or.inl ((m9_nonzero_mem_centeredLine_iff_sameDirection
        u.1 d.1 u.2 d.2).mp h.1)
    · exact Or.inr ((m9_nonzero_mem_centeredLine_iff_sameDirection
        v.1 d.1 v.2 d.2).mp h.2)
  have heright : M9SameDirection u.1 e.1 ∨ M9SameDirection v.1 e.1 := by
    have hm := hset ▸ hemel
    rcases hm with h | h
    · exact Or.inl ((m9_nonzero_mem_centeredLine_iff_sameDirection
        u.1 e.1 u.2 e.2).mp h.1)
    · exact Or.inr ((m9_nonzero_mem_centeredLine_iff_sameDirection
        v.1 e.1 v.2 e.2).mp h.2)
  rcases hdright with hdu | hdv <;> rcases heright with heu | hev
  · exact False.elim (hde
      (m9_sameDirection_trans (m9_sameDirection_symm hdu) heu))
  · exact Or.inl ⟨m9_sameDirection_symm hdu, m9_sameDirection_symm hev⟩
  · exact Or.inr ⟨m9_sameDirection_symm hdv, m9_sameDirection_symm heu⟩
  · exact False.elim (hde
      (m9_sameDirection_trans (m9_sameDirection_symm hdv) hev))

private theorem m9_unionCross_pair_unique
    (d e u v : M9NonzeroPoint)
    (hde : ¬ M9SameDirection d.1 e.1)
    (_huv : ¬ M9SameDirection u.1 v.1)
    (hset : m9CenteredUnionCross d.1 e.1 =
      m9CenteredUnionCross u.1 v.1) :
    (M9SameDirection d.1 u.1 ∧ M9SameDirection e.1 v.1) ∨
      (M9SameDirection d.1 v.1 ∧ M9SameDirection e.1 u.1) := by
  have hdmem : d.1 ∈ m9CenteredUnionCross d.1 e.1 :=
    Or.inl ⟨1, by simp⟩
  have hemel : e.1 ∈ m9CenteredUnionCross d.1 e.1 :=
    Or.inr ⟨1, by simp⟩
  have hdright : M9SameDirection u.1 d.1 ∨ M9SameDirection v.1 d.1 := by
    have hm := hset ▸ hdmem
    rcases hm with h | h
    · exact Or.inl ((m9_nonzero_mem_centeredLine_iff_sameDirection
        u.1 d.1 u.2 d.2).mp h)
    · exact Or.inr ((m9_nonzero_mem_centeredLine_iff_sameDirection
        v.1 d.1 v.2 d.2).mp h)
  have heright : M9SameDirection u.1 e.1 ∨ M9SameDirection v.1 e.1 := by
    have hm := hset ▸ hemel
    rcases hm with h | h
    · exact Or.inl ((m9_nonzero_mem_centeredLine_iff_sameDirection
        u.1 e.1 u.2 e.2).mp h)
    · exact Or.inr ((m9_nonzero_mem_centeredLine_iff_sameDirection
        v.1 e.1 v.2 e.2).mp h)
  rcases hdright with hdu | hdv <;> rcases heright with heu | hev
  · exact False.elim (hde
      (m9_sameDirection_trans (m9_sameDirection_symm hdu) heu))
  · exact Or.inl ⟨m9_sameDirection_symm hdu, m9_sameDirection_symm hev⟩
  · exact Or.inr ⟨m9_sameDirection_symm hdv, m9_sameDirection_symm heu⟩
  · exact False.elim (hde
      (m9_sameDirection_trans (m9_sameDirection_symm hdv) hev))

/-- A nondegenerate xor-cross representation is unique up to swapping its two
projective directions. -/
theorem m9_xorCross_directions_unique (S : Set M9Point)
    (D E U V : M9ProjectiveDirection) (hDE : D ≠ E) (hUV : U ≠ V)
    (h₁ : IsXorCrossOfDirections S D E)
    (h₂ : IsXorCrossOfDirections S U V) :
    (D = U ∧ E = V) ∨ (D = V ∧ E = U) := by
  rcases h₁ with ⟨d, e, hd, he, hS⟩
  rcases h₂ with ⟨u, v, hu, hv, hS'⟩
  have hde : ¬ M9SameDirection d.1 e.1 := by
    intro h
    exact hDE (hd ▸ he ▸ Quotient.sound h)
  have huv : ¬ M9SameDirection u.1 v.1 := by
    intro h
    exact hUV (hu ▸ hv ▸ Quotient.sound h)
  rcases m9_xorCross_pair_unique d e u v hde huv (hS.symm.trans hS') with h | h
  · exact Or.inl ⟨hd.symm.trans ((Quotient.sound h.1).trans hu),
      he.symm.trans ((Quotient.sound h.2).trans hv)⟩
  · exact Or.inr ⟨hd.symm.trans ((Quotient.sound h.1).trans hv),
      he.symm.trans ((Quotient.sound h.2).trans hu)⟩

/-- A nondegenerate union-cross representation is unique up to swapping its
two projective directions. -/
theorem m9_unionCross_directions_unique (S : Set M9Point)
    (D E U V : M9ProjectiveDirection) (hDE : D ≠ E) (hUV : U ≠ V)
    (h₁ : IsUnionCrossOfDirections S D E)
    (h₂ : IsUnionCrossOfDirections S U V) :
    (D = U ∧ E = V) ∨ (D = V ∧ E = U) := by
  rcases h₁ with ⟨d, e, hd, he, hS⟩
  rcases h₂ with ⟨u, v, hu, hv, hS'⟩
  have hde : ¬ M9SameDirection d.1 e.1 := by
    intro h
    exact hDE (hd ▸ he ▸ Quotient.sound h)
  have huv : ¬ M9SameDirection u.1 v.1 := by
    intro h
    exact hUV (hu ▸ hv ▸ Quotient.sound h)
  rcases m9_unionCross_pair_unique d e u v hde huv (hS.symm.trans hS') with h | h
  · exact Or.inl ⟨hd.symm.trans ((Quotient.sound h.1).trans hu),
      he.symm.trans ((Quotient.sound h.2).trans hv)⟩
  · exact Or.inr ⟨hd.symm.trans ((Quotient.sound h.1).trans hv),
      he.symm.trans ((Quotient.sound h.2).trans hu)⟩

theorem m9ProjectiveXorMatching_symm {D E : M9ProjectiveDirection}
    (h : m9ProjectiveXorMatching D E) :
    m9ProjectiveXorMatching E D := by
  unfold m9ProjectiveXorMatching m9DirectionMatching at h ⊢
  have hn := congrArg Neg.neg h
  simpa [m9MatchingA] using hn

theorem m9ProjectiveUnionMatching_symm {D E : M9ProjectiveDirection}
    (h : m9ProjectiveUnionMatching D E) :
    m9ProjectiveUnionMatching E D := by
  unfold m9ProjectiveUnionMatching m9DirectionMatching at h ⊢
  have hn := congrArg Neg.neg h
  simpa [m9MatchingB] using hn

/-- **`hxor` extraction.** Equality of nondegenerate xor-cross
representations preserves exactly the xor projective matching predicate. -/
theorem m9_xorCross_extracts_projectiveMatching (S : Set M9Point)
    (D E U V : M9ProjectiveDirection) (hDE : D ≠ E) (hUV : U ≠ V)
    (h₁ : IsXorCrossOfDirections S D E)
    (h₂ : IsXorCrossOfDirections S U V) :
    m9ProjectiveXorMatching D E ↔ m9ProjectiveXorMatching U V := by
  rcases m9_xorCross_directions_unique S D E U V hDE hUV h₁ h₂ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact ⟨m9ProjectiveXorMatching_symm,
      m9ProjectiveXorMatching_symm⟩

/-- **`hunion` extraction.** Equality of nondegenerate union-cross
representations preserves exactly the union projective matching predicate. -/
theorem m9_unionCross_extracts_projectiveMatching (S : Set M9Point)
    (D E U V : M9ProjectiveDirection) (hDE : D ≠ E) (hUV : U ≠ V)
    (h₁ : IsUnionCrossOfDirections S D E)
    (h₂ : IsUnionCrossOfDirections S U V) :
    m9ProjectiveUnionMatching D E ↔ m9ProjectiveUnionMatching U V := by
  rcases m9_unionCross_directions_unique S D E U V hDE hUV h₁ h₂ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact ⟨m9ProjectiveUnionMatching_symm,
      m9ProjectiveUnionMatching_symm⟩

/-- Forward transport of the intrinsic xor-cross predicate by an additive
 equivalence. -/
theorem m9_addEquiv_isXorCrossOfDirections (L : M9Point ≃+ M9Point)
    (S : Set M9Point) (D E : M9ProjectiveDirection)
    (h : IsXorCrossOfDirections S D E) :
    IsXorCrossOfDirections {y | L.symm y ∈ S}
      (m9ProjectiveDirectionMap L D) (m9ProjectiveDirectionMap L E) := by
  rcases h with ⟨d, e, hd, he, hS⟩
  refine ⟨m9NonzeroMap L d, m9NonzeroMap L e, ?_, ?_, ?_⟩
  · rw [← hd]
    rfl
  · rw [← he]
    rfl
  · ext y
    change L.symm y ∈ S ↔
      y ∈ m9CenteredXorCross (L d.1) (L e.1)
    rw [hS]
    have ht := m9_addEquiv_mem_centeredXorCross_iff L d.1 e.1 (L.symm y)
    simpa using ht.symm

/-- Forward transport of the intrinsic union-cross predicate by an additive
 equivalence. -/
theorem m9_addEquiv_isUnionCrossOfDirections (L : M9Point ≃+ M9Point)
    (S : Set M9Point) (D E : M9ProjectiveDirection)
    (h : IsUnionCrossOfDirections S D E) :
    IsUnionCrossOfDirections {y | L.symm y ∈ S}
      (m9ProjectiveDirectionMap L D) (m9ProjectiveDirectionMap L E) := by
  rcases h with ⟨d, e, hd, he, hS⟩
  refine ⟨m9NonzeroMap L d, m9NonzeroMap L e, ?_, ?_, ?_⟩
  · rw [← hd]
    rfl
  · rw [← he]
    rfl
  · ext y
    change L.symm y ∈ S ↔
      y ∈ m9CenteredUnionCross (L d.1) (L e.1)
    rw [hS]
    have ht := m9_addEquiv_mem_centeredUnionCross_iff L d.1 e.1 (L.symm y)
    simpa using ht.symm

/-! ## Connecting the cross colours to the actual relation stabilizer -/

private theorem m9_centeredXorCross_rowOrbit_of_q (v : M9Q8) :
    m9RowOrbit (m9Row m9BaseXorCross)
      (m9Row (m9CenteredXorCross
        (m9QMap v⁻¹.1 m9e1) (m9QMap v⁻¹.1 m9e2))) := by
  let g : M9Affine := (0, v)
  refine ⟨g, ?_⟩
  rw [m9Row_rightAct_affine]
  apply congrArg m9Row
  ext x
  have h₁ := m9Affine_mem_line_iff g (g⁻¹ • 0)
    (m9QMap g.2⁻¹.1 m9e1) x
  have h₂ := m9Affine_mem_line_iff g (g⁻¹ • 0)
    (m9QMap g.2⁻¹.1 m9e2) x
  have hz : g⁻¹ • (0 : M9Point) = 0 := by
    change -m9QMap v⁻¹.1 0 + m9QMap v⁻¹.1 0 = 0
    simp
  have hg0 : g • (0 : M9Point) = 0 := by
    change 0 + m9QMap v.1 0 = 0
    simp
  simp only [m9BaseXorCross, m9CenteredXorCross, m9SetXor,
    Set.mem_setOf_eq] at h₁ h₂ ⊢
  simpa [g, hz, hg0, ← m9QMap_mul] using
    or_congr (and_congr h₁ (not_congr h₂))
      (and_congr (not_congr h₁) h₂) |>.symm

private theorem m9_centeredUnionCross_rowOrbit_of_q (v : M9Q8) :
    m9RowOrbit (m9Row m9BaseUnionCross)
      (m9Row (m9CenteredUnionCross
        (m9QMap v⁻¹.1 m9e1) (m9QMap v⁻¹.1 m9diag))) := by
  let g : M9Affine := (0, v)
  refine ⟨g, ?_⟩
  rw [m9Row_rightAct_affine]
  apply congrArg m9Row
  ext x
  have h₁ := m9Affine_mem_line_iff g (g⁻¹ • 0)
    (m9QMap g.2⁻¹.1 m9e1) x
  have h₂ := m9Affine_mem_line_iff g (g⁻¹ • 0)
    (m9QMap g.2⁻¹.1 m9diag) x
  have hz : g⁻¹ • (0 : M9Point) = 0 := by
    change -m9QMap v⁻¹.1 0 + m9QMap v⁻¹.1 0 = 0
    simp
  have hg0 : g • (0 : M9Point) = 0 := by
    change 0 + m9QMap v.1 0 = 0
    simp
  simp only [m9BaseUnionCross, m9CenteredUnionCross, Set.mem_union] at h₁ h₂ ⊢
  simpa [g, hz, hg0, ← m9QMap_mul] using (or_congr h₁ h₂).symm

private theorem m9_xorMatching_standard_pairs {D E : M9ProjectiveDirection}
    (h : m9ProjectiveXorMatching D E) :
    (D = m9ProjectiveE1 ∧ E = m9ProjectiveE2) ∨
    (D = m9ProjectiveE2 ∧ E = m9ProjectiveE1) ∨
    (D = m9ProjectiveDiag ∧ E = m9ProjectiveAnti) ∨
    (D = m9ProjectiveAnti ∧ E = m9ProjectiveDiag) := by
  have hE : m9ProjectiveDirectionEquiv E =
      m9MatchingA + m9ProjectiveDirectionEquiv D :=
    (sub_eq_iff_eq_add.mp h)
  rcases m9_projectiveDirection_four_representatives D with rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl, m9ProjectiveDirectionEquiv.injective ?_⟩
    simpa [m9MatchingA] using hE
  · right; left
    refine ⟨rfl, m9ProjectiveDirectionEquiv.injective ?_⟩
    simpa [m9MatchingA] using hE
  · right; right; left
    refine ⟨rfl, m9ProjectiveDirectionEquiv.injective ?_⟩
    simpa [m9MatchingA] using hE
  · right; right; right
    refine ⟨rfl, m9ProjectiveDirectionEquiv.injective ?_⟩
    simpa [m9MatchingA] using hE

private theorem m9_unionMatching_standard_pairs {D E : M9ProjectiveDirection}
    (h : m9ProjectiveUnionMatching D E) :
    (D = m9ProjectiveE1 ∧ E = m9ProjectiveDiag) ∨
    (D = m9ProjectiveDiag ∧ E = m9ProjectiveE1) ∨
    (D = m9ProjectiveE2 ∧ E = m9ProjectiveAnti) ∨
    (D = m9ProjectiveAnti ∧ E = m9ProjectiveE2) := by
  have hE : m9ProjectiveDirectionEquiv E =
      m9MatchingB + m9ProjectiveDirectionEquiv D :=
    (sub_eq_iff_eq_add.mp h)
  rcases m9_projectiveDirection_four_representatives D with rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl, m9ProjectiveDirectionEquiv.injective ?_⟩
    simpa [m9MatchingB] using hE
  · right; right; left
    refine ⟨rfl, m9ProjectiveDirectionEquiv.injective ?_⟩
    simpa [m9MatchingB] using hE
  · right; left
    refine ⟨rfl, m9ProjectiveDirectionEquiv.injective ?_⟩
    simpa [m9MatchingB] using hE
  · right; right; right
    refine ⟨rfl, m9ProjectiveDirectionEquiv.injective ?_⟩
    simpa [m9MatchingB] using hE

private theorem m9_centeredLine_neg (d : M9Point) :
    m9AffineLine 0 (-d) = m9AffineLine 0 d := by
  ext x
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    simpa [neg_smul] using ha
  · rintro ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    simpa [neg_smul] using ha

private theorem m9_diag_anti_xor_rowOrbit :
    m9RowOrbit (m9Row m9BaseXorCross)
      (m9Row (m9CenteredXorCross m9diag m9anti)) := by
  let v : M9Q8 := ⟨m9anti, by simp [m9anti]⟩
  have h₁ : m9QMap v⁻¹.1 m9e1 = -m9anti := by
    change m9QMap (m9QInvPoint v) m9e1 = -m9anti
    simp [v, m9QInvPoint, m9QMap, m9q, m9e1, m9anti]
  have h₂ : m9QMap v⁻¹.1 m9e2 = m9diag := by
    change m9QMap (m9QInvPoint v) m9e2 = m9diag
    simp [v, m9QInvPoint, m9QMap, m9q, m9e2, m9diag, m9anti]
    have hchar : (3 : M9F3) = 0 := CharP.cast_eq_zero M9F3 3
    linear_combination -hchar
  have hv := m9_centeredXorCross_rowOrbit_of_q v
  rw [h₁, h₂, m9CenteredXorCross, m9_centeredLine_neg] at hv
  convert hv using 1
  apply congrArg m9Row
  ext x
  simp [m9CenteredXorCross, m9SetXor, and_comm, or_comm]

private theorem m9_e2_anti_union_rowOrbit :
    m9RowOrbit (m9Row m9BaseUnionCross)
      (m9Row (m9CenteredUnionCross m9e2 m9anti)) := by
  let v : M9Q8 := ⟨(0, -1), by simp⟩
  have h₁ : m9QMap v⁻¹.1 m9e1 = m9e2 := by
    change m9QMap (m9QInvPoint v) m9e1 = m9e2
    simp [v, m9QInvPoint, m9QMap, m9q, m9e1, m9e2]
  have h₂ : m9QMap v⁻¹.1 m9diag = -m9anti := by
    change m9QMap (m9QInvPoint v) m9diag = -m9anti
    simp [v, m9QInvPoint, m9QMap, m9q, m9diag, m9anti]
  have hv := m9_centeredUnionCross_rowOrbit_of_q v
  rw [h₁, h₂, m9CenteredUnionCross, m9_centeredLine_neg] at hv
  exact hv

/-- Every edge of the first canonical projective matching has an actual
weight-four orbit witness.  The proof uses the standard-pair decomposition;
in particular this is not a search through permutations. -/
theorem m9_xorMatching_actual_orbit_witness
    {D E : M9ProjectiveDirection} (h : m9ProjectiveXorMatching D E) :
    ∃ S : Set M9Point, IsXorCrossOfDirections S D E ∧
      m9RowOrbit (m9Row m9BaseXorCross) (m9Row S) := by
  rcases m9_xorMatching_standard_pairs h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨m9CenteredXorCross m9e1 m9e2, ?_, ?_⟩
    · exact ⟨⟨m9e1, by simp [m9e1]⟩, ⟨m9e2, by simp [m9e2]⟩,
        rfl, rfl, rfl⟩
    · exact ⟨1, by simp [m9BaseXorCross, m9CenteredXorCross]⟩
  · refine ⟨m9CenteredXorCross m9e2 m9e1, ?_, ?_⟩
    · exact ⟨⟨m9e2, by simp [m9e2]⟩, ⟨m9e1, by simp [m9e1]⟩,
        rfl, rfl, rfl⟩
    · convert (show m9RowOrbit (m9Row m9BaseXorCross)
        (m9Row (m9CenteredXorCross m9e1 m9e2)) from
          ⟨1, by simp [m9BaseXorCross, m9CenteredXorCross]⟩) using 1
      apply congrArg m9Row
      ext x
      simp [m9CenteredXorCross, m9SetXor, and_comm, or_comm]
  · refine ⟨m9CenteredXorCross m9diag m9anti, ?_,
      m9_diag_anti_xor_rowOrbit⟩
    exact ⟨⟨m9diag, by simp [m9diag]⟩, ⟨m9anti, by simp [m9anti]⟩,
      rfl, rfl, rfl⟩
  · refine ⟨m9CenteredXorCross m9anti m9diag, ?_, ?_⟩
    · exact ⟨⟨m9anti, by simp [m9anti]⟩, ⟨m9diag, by simp [m9diag]⟩,
        rfl, rfl, rfl⟩
    · convert m9_diag_anti_xor_rowOrbit using 1
      apply congrArg m9Row
      ext x
      simp [m9CenteredXorCross, m9SetXor, and_comm, or_comm]

/-- Every edge of the second canonical projective matching likewise has an
actual weight-five orbit witness. -/
theorem m9_unionMatching_actual_orbit_witness
    {D E : M9ProjectiveDirection} (h : m9ProjectiveUnionMatching D E) :
    ∃ S : Set M9Point, IsUnionCrossOfDirections S D E ∧
      m9RowOrbit (m9Row m9BaseUnionCross) (m9Row S) := by
  rcases m9_unionMatching_standard_pairs h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨m9CenteredUnionCross m9e1 m9diag, ?_, ?_⟩
    · exact ⟨⟨m9e1, by simp [m9e1]⟩, ⟨m9diag, by simp [m9diag]⟩,
        rfl, rfl, rfl⟩
    · exact ⟨1, by simp [m9BaseUnionCross, m9CenteredUnionCross]⟩
  · refine ⟨m9CenteredUnionCross m9diag m9e1, ?_, ?_⟩
    · exact ⟨⟨m9diag, by simp [m9diag]⟩, ⟨m9e1, by simp [m9e1]⟩,
        rfl, rfl, rfl⟩
    · convert (show m9RowOrbit (m9Row m9BaseUnionCross)
        (m9Row (m9CenteredUnionCross m9e1 m9diag)) from
          ⟨1, by simp [m9BaseUnionCross, m9CenteredUnionCross]⟩) using 1
      apply congrArg m9Row
      ext x
      simp [m9CenteredUnionCross, or_comm]
  · refine ⟨m9CenteredUnionCross m9e2 m9anti, ?_,
      m9_e2_anti_union_rowOrbit⟩
    exact ⟨⟨m9e2, by simp [m9e2]⟩, ⟨m9anti, by simp [m9anti]⟩,
      rfl, rfl, rfl⟩
  · refine ⟨m9CenteredUnionCross m9anti m9e2, ?_, ?_⟩
    · exact ⟨⟨m9anti, by simp [m9anti]⟩, ⟨m9e2, by simp [m9e2]⟩,
        rfl, rfl, rfl⟩
    · convert m9_e2_anti_union_rowOrbit using 1
      apply congrArg m9Row
      ext x
      simp [m9CenteredUnionCross, or_comm]

/-- Stabilizing the actual relation preserves the weight-four colour, not just
relation membership.  The reverse implication is obtained from the inverse
permutation, so this is suitable for transport along arbitrary matching
edges. -/
theorem m9_relationStabilizer_xorOrbit_iff
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ relationStabilizer M9Relation)
    (x : BoolSeq 9) :
    m9RowOrbit (m9Row m9BaseXorCross) (x.rightAct σ) ↔
      m9RowOrbit (m9Row m9BaseXorCross) x := by
  have forward (ρ : Equiv.Perm (Fin 9))
      (hρ : ρ ∈ relationStabilizer M9Relation) (y : BoolSeq 9)
      (hy : m9RowOrbit (m9Row m9BaseXorCross) y) :
      m9RowOrbit (m9Row m9BaseXorCross) (y.rightAct ρ) := by
    have hrel : y.rightAct ρ ∈ M9Relation :=
      (hρ y).2 (Or.inr (Or.inl hy))
    have hw : m9RowWeight (y.rightAct ρ) = 4 := by
      rw [m9RowWeight_rightAct]
      exact (m9RowOrbit_weight hy).trans m9BaseXorCross_weight
    rcases m9Relation_weight_cases hrel with ⟨h3, _⟩ | ⟨_, hout⟩ | ⟨h5, _⟩
    · omega
    · exact hout
    · omega
  constructor
  · intro hout
    have hi := forward σ⁻¹ ((relationStabilizer M9Relation).inv_mem hσ)
      (x.rightAct σ) hout
    simpa [← BoolSeq.rightAct_mul] using hi
  · exact forward σ hσ x

/-- The analogous colour-preservation statement for the weight-five orbit. -/
theorem m9_relationStabilizer_unionOrbit_iff
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ relationStabilizer M9Relation)
    (x : BoolSeq 9) :
    m9RowOrbit (m9Row m9BaseUnionCross) (x.rightAct σ) ↔
      m9RowOrbit (m9Row m9BaseUnionCross) x := by
  have forward (ρ : Equiv.Perm (Fin 9))
      (hρ : ρ ∈ relationStabilizer M9Relation) (y : BoolSeq 9)
      (hy : m9RowOrbit (m9Row m9BaseUnionCross) y) :
      m9RowOrbit (m9Row m9BaseUnionCross) (y.rightAct ρ) := by
    have hrel : y.rightAct ρ ∈ M9Relation :=
      (hρ y).2 (Or.inr (Or.inr hy))
    have hw : m9RowWeight (y.rightAct ρ) = 5 := by
      rw [m9RowWeight_rightAct]
      exact (m9RowOrbit_weight hy).trans m9BaseUnionCross_weight
    rcases m9Relation_weight_cases hrel with ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, hout⟩
    · omega
    · omega
    · exact hout
  constructor
  · intro hout
    have hi := forward σ⁻¹ ((relationStabilizer M9Relation).inv_mem hσ)
      (x.rightAct σ) hout
    simpa [← BoolSeq.rightAct_mul] using hi
  · exact forward σ hσ x

/-- The actual stabilizer therefore simultaneously has an affine decomposition
and preserves both cross colours.  This packages the input needed by the
intrinsic matching extractors without replacing the stabilizer by a
conditional hypothesis. -/
theorem m9_relationStabilizer_affine_and_cross_colours
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ relationStabilizer M9Relation) :
    ∃ (b : M9Point) (L : M9Point ≃+ M9Point),
      (∀ x, m9Unrelabel σ x = b + L x) ∧
      (∀ r, m9RowOrbit (m9Row m9BaseXorCross) (r.rightAct σ) ↔
        m9RowOrbit (m9Row m9BaseXorCross) r) ∧
      (∀ r, m9RowOrbit (m9Row m9BaseUnionCross) (r.rightAct σ) ↔
        m9RowOrbit (m9Row m9BaseUnionCross) r) := by
  obtain ⟨b, L, haff⟩ := m9_relationStabilizer_unrelabel_affine σ hσ
  exact ⟨b, L, haff, m9_relationStabilizer_xorOrbit_iff σ hσ,
    m9_relationStabilizer_unionOrbit_iff σ hσ⟩

/-- Cross-colour preservation applies to every edge of the two canonical
matchings, not merely to the displayed base crosses.  This is the actual
stabilizer-to-cross transport step: the standard-pair witnesses above supply
the source orbit, while the affine decomposition rewrites its image as the
cross preimage under `x ↦ b + L x`. -/
theorem m9_relationStabilizer_transports_all_matching_crosses
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ relationStabilizer M9Relation) :
    ∃ (b : M9Point) (L : M9Point ≃+ M9Point),
      (∀ x, m9Unrelabel σ x = b + L x) ∧
      (∀ D E, m9ProjectiveXorMatching D E →
        ∃ S : Set M9Point, IsXorCrossOfDirections S D E ∧
          m9RowOrbit (m9Row m9BaseXorCross) (m9Row S) ∧
          m9RowOrbit (m9Row m9BaseXorCross)
            (m9Row {x | b + L x ∈ S})) ∧
      (∀ D E, m9ProjectiveUnionMatching D E →
        ∃ S : Set M9Point, IsUnionCrossOfDirections S D E ∧
          m9RowOrbit (m9Row m9BaseUnionCross) (m9Row S) ∧
          m9RowOrbit (m9Row m9BaseUnionCross)
            (m9Row {x | b + L x ∈ S})) := by
  obtain ⟨b, L, haff, hxorColour, hunionColour⟩ :=
    m9_relationStabilizer_affine_and_cross_colours σ hσ
  refine ⟨b, L, haff, ?_, ?_⟩
  · intro D E hDE
    obtain ⟨S, hS, horbit⟩ := m9_xorMatching_actual_orbit_witness hDE
    refine ⟨S, hS, horbit, ?_⟩
    have hout := (hxorColour (m9Row S)).2 horbit
    have hrow : (m9Row S).rightAct σ = m9Row {x | b + L x ∈ S} := by
      rw [m9Row_rightAct_unrelabel]
      apply congrArg m9Row
      ext x
      simp only [Set.mem_setOf_eq, haff]
    rwa [hrow] at hout
  · intro D E hDE
    obtain ⟨S, hS, horbit⟩ := m9_unionMatching_actual_orbit_witness hDE
    refine ⟨S, hS, horbit, ?_⟩
    have hout := (hunionColour (m9Row S)).2 horbit
    have hrow : (m9Row S).rightAct σ = m9Row {x | b + L x ∈ S} := by
      rw [m9Row_rightAct_unrelabel]
      apply congrArg m9Row
      ext x
      simp only [Set.mem_setOf_eq, haff]
    rwa [hrow] at hout

private theorem m9RowWeight_row (S : Set M9Point) :
    m9RowWeight (m9Row S) = Nat.card S := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl M9Point)
    (fun p => by simp [m9Row])

private theorem m9_affine_preimage_xorCross
    (b : M9Point) (L : M9Point ≃+ M9Point) (d e : M9Point) :
    {x | b + L x ∈ m9CenteredXorCross d e} =
      m9AffineXorCross (-L.symm b) (L.symm d) (L.symm e) := by
  ext x
  simp only [m9CenteredXorCross, m9AffineXorCross, m9SetXor,
    Set.mem_setOf_eq]
  have hline (u : M9Point) :
      b + L x ∈ m9AffineLine 0 u ↔
        x ∈ m9AffineLine (-L.symm b) (L.symm u) := by
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply L.injective
      simp only [map_add, map_neg, AddEquiv.apply_symm_apply,
        m9_addEquiv_smul]
      simp only [zero_add] at ha
      rw [← ha]
      abel
    · rintro ⟨a, ha⟩
      have h := congrArg L ha
      simp only [map_add, map_neg, AddEquiv.apply_symm_apply,
        m9_addEquiv_smul] at h
      refine ⟨a, ?_⟩
      simp only [zero_add]
      rw [h]
      abel
  rw [hline d, hline e]

private theorem m9_affine_preimage_unionCross
    (b : M9Point) (L : M9Point ≃+ M9Point) (d e : M9Point) :
    {x | b + L x ∈ m9CenteredUnionCross d e} =
      m9AffineUnionCross (-L.symm b) (L.symm d) (L.symm e) := by
  ext x
  simp only [m9CenteredUnionCross, m9AffineUnionCross, Set.mem_setOf_eq,
    Set.mem_union]
  have hline (u : M9Point) :
      b + L x ∈ m9AffineLine 0 u ↔
        x ∈ m9AffineLine (-L.symm b) (L.symm u) := by
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply L.injective
      simp only [map_add, map_neg, AddEquiv.apply_symm_apply,
        m9_addEquiv_smul]
      simp only [zero_add] at ha
      rw [← ha]
      abel
    · rintro ⟨a, ha⟩
      have h := congrArg L ha
      simp only [map_add, map_neg, AddEquiv.apply_symm_apply,
        m9_addEquiv_smul] at h
      refine ⟨a, ?_⟩
      simp only [zero_add]
      rw [h]
      abel
  rw [hline d, hline e]

private theorem m9_xorOrbit_affine_q_cross (T : Set M9Point)
    (hT : m9RowOrbit (m9Row m9BaseXorCross) (m9Row T)) :
    ∃ (g : M9Affine), T = m9AffineXorCross (g⁻¹ • 0)
      (m9QMap g.2⁻¹.1 m9e1) (m9QMap g.2⁻¹.1 m9e2) := by
  rcases hT with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  apply m9Row_injective
  rw [hg, m9Row_rightAct_affine]
  apply congrArg m9Row
  ext x
  have h₁ := m9Affine_mem_line_iff g (g⁻¹ • 0)
    (m9QMap g.2⁻¹.1 m9e1) x
  have h₂ := m9Affine_mem_line_iff g (g⁻¹ • 0)
    (m9QMap g.2⁻¹.1 m9e2) x
  simp only [m9BaseXorCross, m9AffineXorCross, m9SetXor,
    Set.mem_setOf_eq] at h₁ h₂ ⊢
  simpa [← m9QMap_mul] using
    or_congr (and_congr h₁ (not_congr h₂))
      (and_congr (not_congr h₁) h₂)

private theorem m9_unionOrbit_affine_q_cross (T : Set M9Point)
    (hT : m9RowOrbit (m9Row m9BaseUnionCross) (m9Row T)) :
    ∃ (g : M9Affine), T = m9AffineUnionCross (g⁻¹ • 0)
      (m9QMap g.2⁻¹.1 m9e1) (m9QMap g.2⁻¹.1 m9diag) := by
  rcases hT with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  apply m9Row_injective
  rw [hg, m9Row_rightAct_affine]
  apply congrArg m9Row
  ext x
  have h₁ := m9Affine_mem_line_iff g (g⁻¹ • 0)
    (m9QMap g.2⁻¹.1 m9e1) x
  have h₂ := m9Affine_mem_line_iff g (g⁻¹ • 0)
    (m9QMap g.2⁻¹.1 m9diag) x
  simp only [m9BaseUnionCross, m9AffineUnionCross, Set.mem_union] at h₁ h₂ ⊢
  simpa [← m9QMap_mul] using (or_congr h₁ h₂)

private def m9Rot (u : M9Point) : M9Point := (-u.2, u.1)

private theorem m9_q_second_sameDirection_rot (w : M9Q8) :
    M9SameDirection (m9QMap w.1 m9e2) (m9Rot w.1) := by
  have hq : m9q w.1 ≠ 0 := by
    intro hq
    have hz : m9QMap w.1 m9e2 = 0 := by
      apply Prod.ext <;> simp [m9QMap, m9e2, hq]
    exact m9QMap_ne_zero w m9e2 (by simp [m9e2]) hz
  refine ⟨(m9q w.1)⁻¹, inv_ne_zero hq, ?_⟩
  apply Prod.ext <;> simp [m9QMap, m9Rot, m9e2, hq]

private theorem m9_rot_respects_direction {u v : M9Point}
    (h : M9SameDirection u v) : M9SameDirection (m9Rot u) (m9Rot v) := by
  rcases h with ⟨a, ha, rfl⟩
  exact ⟨a, ha, by apply Prod.ext <;> simp [m9Rot]⟩

private theorem m9_q_diag_respects_direction (w : M9Q8) (r : M9Point)
    (hr : r ≠ 0) (h : M9SameDirection w.1 r) :
    M9SameDirection (m9QMap w.1 m9diag) (m9QMap r m9diag) := by
  rcases h with ⟨a, ha, rfl⟩
  rcases m9_nonzero_scalar_eq_one_or_neg_one a ha with rfl | rfl
  · simpa using m9_sameDirection_refl (m9QMap w.1 m9diag)
  · refine ⟨-1, by simp, ?_⟩
    apply Prod.ext <;> simp [m9QMap, m9q, m9diag] <;> ring

private theorem m9_q_xor_pair_matching (w : M9Q8) :
    m9ProjectiveXorMatching
      (Quotient.mk' (⟨m9QMap w.1 m9e1,
        m9QMap_ne_zero w m9e1 (by simp [m9e1])⟩ : M9NonzeroPoint))
      (Quotient.mk' (⟨m9QMap w.1 m9e2,
        m9QMap_ne_zero w m9e2 (by simp [m9e2])⟩ : M9NonzeroPoint)) := by
  let U : M9ProjectiveDirection := Quotient.mk'
    (⟨m9QMap w.1 m9e1, m9QMap_ne_zero w m9e1 (by simp [m9e1])⟩ : M9NonzeroPoint)
  let V : M9ProjectiveDirection := Quotient.mk'
    (⟨m9QMap w.1 m9e2, m9QMap_ne_zero w m9e2 (by simp [m9e2])⟩ : M9NonzeroPoint)
  change m9ProjectiveXorMatching U V
  have hUV : M9SameDirection (m9QMap w.1 m9e2) (m9Rot w.1) :=
    m9_q_second_sameDirection_rot w
  rcases m9_projectiveDirection_four_representatives U with hU | hU | hU | hU
  all_goals rw [hU]
  · have hw : M9SameDirection w.1 m9e1 := by
      simpa [U, m9QMap, m9e1] using Quotient.exact hU
    have hV : V = m9ProjectiveE2 := by
      apply Quotient.sound
      change M9SameDirection (m9QMap w.1 m9e2) m9e2
      simpa [m9Rot, m9e1, m9e2] using
        m9_sameDirection_trans hUV (m9_rot_respects_direction hw)
    rw [hV]
    exact m9_xorcross_direction_pairs_are_matchingA.1
  · have hw : M9SameDirection w.1 m9e2 := by
      simpa [U, m9QMap, m9e1] using Quotient.exact hU
    have hV : V = m9ProjectiveE1 := by
      apply Quotient.sound
      change M9SameDirection (m9QMap w.1 m9e2) m9e1
      have hrot := m9_sameDirection_trans hUV (m9_rot_respects_direction hw)
      exact m9_sameDirection_trans hrot
        ⟨-1, by simp, by apply Prod.ext <;> simp [m9Rot, m9e1, m9e2]⟩
    rw [hV]
    exact m9ProjectiveXorMatching_symm m9_xorcross_direction_pairs_are_matchingA.1
  · have hw : M9SameDirection w.1 m9diag := by
      simpa [U, m9QMap, m9e1] using Quotient.exact hU
    have hV : V = m9ProjectiveAnti := by
      apply Quotient.sound
      change M9SameDirection (m9QMap w.1 m9e2) m9anti
      have hrot := m9_sameDirection_trans hUV (m9_rot_respects_direction hw)
      exact m9_sameDirection_trans hrot
        ⟨-1, by simp, by apply Prod.ext <;> simp [m9Rot, m9diag, m9anti]⟩
    rw [hV]
    exact m9_xorcross_direction_pairs_are_matchingA.2
  · have hw : M9SameDirection w.1 m9anti := by
      simpa [U, m9QMap, m9e1] using Quotient.exact hU
    have hV : V = m9ProjectiveDiag := by
      apply Quotient.sound
      change M9SameDirection (m9QMap w.1 m9e2) m9diag
      simpa [m9Rot, m9diag, m9anti] using
        m9_sameDirection_trans hUV (m9_rot_respects_direction hw)
    rw [hV]
    exact m9ProjectiveXorMatching_symm m9_xorcross_direction_pairs_are_matchingA.2

private theorem m9_q_union_pair_matching (w : M9Q8) :
    m9ProjectiveUnionMatching
      (Quotient.mk' (⟨m9QMap w.1 m9e1,
        m9QMap_ne_zero w m9e1 (by simp [m9e1])⟩ : M9NonzeroPoint))
      (Quotient.mk' (⟨m9QMap w.1 m9diag,
        m9QMap_ne_zero w m9diag (by simp [m9diag])⟩ : M9NonzeroPoint)) := by
  let U : M9ProjectiveDirection := Quotient.mk'
    (⟨m9QMap w.1 m9e1, m9QMap_ne_zero w m9e1 (by simp [m9e1])⟩ : M9NonzeroPoint)
  let V : M9ProjectiveDirection := Quotient.mk'
    (⟨m9QMap w.1 m9diag, m9QMap_ne_zero w m9diag (by simp [m9diag])⟩ : M9NonzeroPoint)
  change m9ProjectiveUnionMatching U V
  rcases m9_projectiveDirection_four_representatives U with hU | hU | hU | hU
  all_goals rw [hU]
  · have hw : M9SameDirection w.1 m9e1 := by
      simpa [U, m9QMap, m9e1] using Quotient.exact hU
    have hV : V = m9ProjectiveDiag := by
      apply Quotient.sound
      change M9SameDirection (m9QMap w.1 m9diag) m9diag
      have h := m9_q_diag_respects_direction w m9e1 (by simp [m9e1]) hw
      simpa [V, m9QMap, m9q, m9e1, m9diag] using h
    rw [hV]
    exact m9_unioncross_direction_pairs_are_matchingB.1
  · have hw : M9SameDirection w.1 m9e2 := by
      simpa [U, m9QMap, m9e1] using Quotient.exact hU
    have hV : V = m9ProjectiveAnti := by
      apply Quotient.sound
      change M9SameDirection (m9QMap w.1 m9diag) m9anti
      have h := m9_q_diag_respects_direction w m9e2 (by simp [m9e2]) hw
      exact m9_sameDirection_trans h
        ⟨-1, by simp, by
          apply Prod.ext <;> simp [m9QMap, m9q, m9e2, m9diag, m9anti]⟩
    rw [hV]
    exact m9_unioncross_direction_pairs_are_matchingB.2
  · have hw : M9SameDirection w.1 m9diag := by
      simpa [U, m9QMap, m9e1] using Quotient.exact hU
    have hV : V = m9ProjectiveE1 := by
      apply Quotient.sound
      change M9SameDirection (m9QMap w.1 m9diag) m9e1
      have h := m9_q_diag_respects_direction w m9diag (by simp [m9diag]) hw
      exact m9_sameDirection_trans h
        ⟨-1, by simp, by
          apply Prod.ext
          · simp [m9QMap, m9q, m9e1, m9diag]
          · simpa [m9QMap, m9q, m9e1, m9diag] using
              (CharP.cast_eq_zero M9F3 3)⟩
    rw [hV]
    exact m9ProjectiveUnionMatching_symm m9_unioncross_direction_pairs_are_matchingB.1
  · have hw : M9SameDirection w.1 m9anti := by
      simpa [U, m9QMap, m9e1] using Quotient.exact hU
    have hV : V = m9ProjectiveE2 := by
      apply Quotient.sound
      change M9SameDirection (m9QMap w.1 m9diag) m9e2
      have h := m9_q_diag_respects_direction w m9anti (by simp [m9anti]) hw
      simpa [V, m9QMap, m9q, m9e2, m9diag, m9anti] using h
    rw [hV]
    exact m9ProjectiveUnionMatching_symm m9_unioncross_direction_pairs_are_matchingB.2

/-- The additive equivalence underlying a quaternion matrix. -/
def m9QAddEquiv (v : M9Q8) : M9Point ≃+ M9Point where
  toFun := m9QMap v.1
  invFun := m9QMap v⁻¹.1
  left_inv x := by
    change m9QMap v⁻¹.1 (m9QMap v.1 x) = x
    rw [← m9QMap_mul]
    simp
  right_inv x := by
    change m9QMap v.1 (m9QMap v⁻¹.1 x) = x
    rw [← m9QMap_mul]
    simp
  map_add' := m9QMap_add v.1

private theorem m9_projective_matching_right_unique
    (d : M9Direction) (D E F : M9ProjectiveDirection)
    (hE : m9DirectionMatching d (m9ProjectiveDirectionEquiv D)
      (m9ProjectiveDirectionEquiv E))
    (hF : m9DirectionMatching d (m9ProjectiveDirectionEquiv D)
      (m9ProjectiveDirectionEquiv F)) : E = F := by
  apply m9ProjectiveDirectionEquiv.injective
  unfold m9DirectionMatching at hE hF
  exact sub_left_inj.mp (hE.trans hF.symm)

private theorem m9_q_projective_inv_apply (v : M9Q8)
    (D : M9ProjectiveDirection) :
    m9ProjectiveDirectionMap (m9QAddEquiv v⁻¹)
      (m9ProjectiveDirectionMap (m9QAddEquiv v) D) = D := by
  refine Quotient.inductionOn D ?_
  intro u
  apply Quotient.sound
  refine ⟨1, one_ne_zero, ?_⟩
  change u.1 = 1 • m9QMap v⁻¹.1 (m9QMap v.1 u.1)
  rw [← m9QMap_mul]
  simp

/-- Quaternion matrices preserve the xor matching on all projective directions.
The regular action supplies a matrix taking `e₁` to the first endpoint; the
second endpoint is then forced by uniqueness of its matching partner. -/
theorem m9_q_xor_matching_iff (v : M9Q8) (D E : M9ProjectiveDirection) :
    m9ProjectiveXorMatching (m9ProjectiveDirectionMap (m9QAddEquiv v) D)
      (m9ProjectiveDirectionMap (m9QAddEquiv v) E) ↔
    m9ProjectiveXorMatching D E := by
  have forward (w : M9Q8) (A B : M9ProjectiveDirection)
      (hAB : m9ProjectiveXorMatching A B) :
      m9ProjectiveXorMatching (m9ProjectiveDirectionMap (m9QAddEquiv w) A)
        (m9ProjectiveDirectionMap (m9QAddEquiv w) B) := by
    refine Quotient.inductionOn A ?_ hAB
    rintro ⟨a, ha⟩ hAB
    obtain ⟨q, hq, -⟩ := m9Q8_regular_nonzero m9e1 a
      (by simp [m9e1]) ha
    let A₀ : M9ProjectiveDirection := Quotient.mk'
      (⟨m9QMap q.1 m9e1, m9QMap_ne_zero q m9e1 (by simp [m9e1])⟩ : M9NonzeroPoint)
    let B₀ : M9ProjectiveDirection := Quotient.mk'
      (⟨m9QMap q.1 m9e2, m9QMap_ne_zero q m9e2 (by simp [m9e2])⟩ : M9NonzeroPoint)
    have hA : A₀ = Quotient.mk' (⟨a, ha⟩ : M9NonzeroPoint) := by
      apply Quotient.sound
      exact ⟨1, one_ne_zero, by simpa [A₀] using hq.symm⟩
    have hqpair : m9ProjectiveXorMatching A₀ B₀ := m9_q_xor_pair_matching q
    have hB : B = B₀ := by
      apply m9_projective_matching_right_unique m9MatchingA
        (Quotient.mk' (⟨a, ha⟩ : M9NonzeroPoint)) B B₀
      · exact hAB
      · rw [← hA]
        exact hqpair
    rw [hB]
    change m9ProjectiveXorMatching
      (m9ProjectiveDirectionMap (m9QAddEquiv w)
        (Quotient.mk' (⟨a, ha⟩ : M9NonzeroPoint)))
      (m9ProjectiveDirectionMap (m9QAddEquiv w) B₀)
    rw [← hA]
    have hvq := m9_q_xor_pair_matching (w * q)
    convert hvq using 1 <;> apply Quotient.sound <;>
      refine ⟨1, one_ne_zero, ?_⟩ <;>
      simp only [one_smul, m9QAddEquiv, m9NonzeroMap,
        Equiv.subtypeEquiv_apply] <;> rw [m9QMap_mul] <;> rfl
  constructor
  · intro h
    have h' := forward v⁻¹
      (m9ProjectiveDirectionMap (m9QAddEquiv v) D)
      (m9ProjectiveDirectionMap (m9QAddEquiv v) E) h
    rw [m9_q_projective_inv_apply, m9_q_projective_inv_apply] at h'
    exact h'
  · exact forward v D E

/-- Quaternion matrices likewise preserve the union matching. -/
theorem m9_q_union_matching_iff (v : M9Q8) (D E : M9ProjectiveDirection) :
    m9ProjectiveUnionMatching (m9ProjectiveDirectionMap (m9QAddEquiv v) D)
      (m9ProjectiveDirectionMap (m9QAddEquiv v) E) ↔
    m9ProjectiveUnionMatching D E := by
  have forward (w : M9Q8) (A B : M9ProjectiveDirection)
      (hAB : m9ProjectiveUnionMatching A B) :
      m9ProjectiveUnionMatching (m9ProjectiveDirectionMap (m9QAddEquiv w) A)
        (m9ProjectiveDirectionMap (m9QAddEquiv w) B) := by
    refine Quotient.inductionOn A ?_ hAB
    rintro ⟨a, ha⟩ hAB
    obtain ⟨q, hq, -⟩ := m9Q8_regular_nonzero m9e1 a
      (by simp [m9e1]) ha
    let A₀ : M9ProjectiveDirection := Quotient.mk'
      (⟨m9QMap q.1 m9e1, m9QMap_ne_zero q m9e1 (by simp [m9e1])⟩ : M9NonzeroPoint)
    let B₀ : M9ProjectiveDirection := Quotient.mk'
      (⟨m9QMap q.1 m9diag, m9QMap_ne_zero q m9diag (by simp [m9diag])⟩ : M9NonzeroPoint)
    have hA : A₀ = Quotient.mk' (⟨a, ha⟩ : M9NonzeroPoint) := by
      apply Quotient.sound
      exact ⟨1, one_ne_zero, by simpa [A₀] using hq.symm⟩
    have hqpair : m9ProjectiveUnionMatching A₀ B₀ := m9_q_union_pair_matching q
    have hB : B = B₀ := by
      apply m9_projective_matching_right_unique m9MatchingB
        (Quotient.mk' (⟨a, ha⟩ : M9NonzeroPoint)) B B₀
      · exact hAB
      · rw [← hA]
        exact hqpair
    rw [hB]
    change m9ProjectiveUnionMatching
      (m9ProjectiveDirectionMap (m9QAddEquiv w)
        (Quotient.mk' (⟨a, ha⟩ : M9NonzeroPoint)))
      (m9ProjectiveDirectionMap (m9QAddEquiv w) B₀)
    rw [← hA]
    have hvq := m9_q_union_pair_matching (w * q)
    convert hvq using 1 <;> apply Quotient.sound <;>
      refine ⟨1, one_ne_zero, ?_⟩ <;>
      simp only [one_smul, m9QAddEquiv, m9NonzeroMap,
        Equiv.subtypeEquiv_apply] <;> rw [m9QMap_mul] <;> rfl
  constructor
  · intro h
    have h' := forward v⁻¹
      (m9ProjectiveDirectionMap (m9QAddEquiv v) D)
      (m9ProjectiveDirectionMap (m9QAddEquiv v) E) h
    rw [m9_q_projective_inv_apply, m9_q_projective_inv_apply] at h'
    exact h'
  · exact forward v D E

private theorem m9_translate_affineXorCross (p d e : M9Point) :
    {x | p + x ∈ m9AffineXorCross p d e} = m9CenteredXorCross d e := by
  ext x
  simp [m9AffineXorCross, m9CenteredXorCross, m9SetXor, m9AffineLine]

private theorem m9_translate_affineUnionCross (p d e : M9Point) :
    {x | p + x ∈ m9AffineUnionCross p d e} = m9CenteredUnionCross d e := by
  ext x
  simp [m9AffineUnionCross, m9CenteredUnionCross, m9AffineLine]

private theorem m9ProjectiveDirectionMap_symm
    (L : M9Point ≃+ M9Point) :
    m9ProjectiveDirectionMap L.symm = (m9ProjectiveDirectionMap L).symm := by
  apply Equiv.ext
  intro D
  refine Quotient.inductionOn D ?_
  intro u
  rfl

private theorem m9_xorMatching_ne {D E : M9ProjectiveDirection}
    (h : m9ProjectiveXorMatching D E) : D ≠ E := by
  intro hDE
  subst E
  unfold m9ProjectiveXorMatching m9DirectionMatching at h
  have := congrArg Prod.fst h
  simp [m9MatchingA] at this

private theorem m9_unionMatching_ne {D E : M9ProjectiveDirection}
    (h : m9ProjectiveUnionMatching D E) : D ≠ E := by
  intro hDE
  subst E
  unfold m9ProjectiveUnionMatching m9DirectionMatching at h
  have := congrArg Prod.snd h
  simp [m9MatchingB] at this

/-- The actual relation stabilizer preserves both canonical projective
matchings.  The affine preimage has centre `-L⁻¹b`; uniqueness of the intrinsic
cross centre identifies it with the centre supplied by its quaternion-orbit
witness, after which the already proved direction extraction applies. -/
theorem m9_relationStabilizer_two_matchings_v4
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ relationStabilizer M9Relation) :
    ∃ (b : M9Point) (L : M9Point ≃+ M9Point),
      (∀ x, m9Unrelabel σ x = b + L x) ∧
      ∃ c : M9Direction, m9DirectionPermutation L = Equiv.addRight c := by
  obtain ⟨b, L, haff, hxorTransport, hunionTransport⟩ :=
    m9_relationStabilizer_transports_all_matching_crosses σ hσ
  have backXor : ∀ D E, m9ProjectiveXorMatching D E →
      m9ProjectiveXorMatching (m9ProjectiveDirectionMap L.symm D)
        (m9ProjectiveDirectionMap L.symm E) := by
    intro D E hDE
    obtain ⟨S, hS, _, hTorb⟩ := hxorTransport D E hDE
    rcases hS with ⟨d, e, hd, he, hSset⟩
    let T : Set M9Point := {x | b + L x ∈ S}
    have hTsource : T = m9AffineXorCross (-L.symm b)
        (L.symm d.1) (L.symm e.1) := by
      change {x | b + L x ∈ S} = _
      rw [hSset, m9_affine_preimage_xorCross]
    obtain ⟨g, hTtarget⟩ := m9_xorOrbit_affine_q_cross T hTorb
    have hcard : Nat.card T = 4 := by
      rw [← m9RowWeight_row]
      exact (m9RowOrbit_weight hTorb).trans m9BaseXorCross_weight
    have hcenter : g⁻¹ • (0 : M9Point) = -L.symm b := by
      apply m9_xorCross_center_unique T hcard
      · rw [hTtarget]
        exact m9_affineXorCross_is_center _ _ _
      · rw [hTsource]
        exact m9_affineXorCross_is_center _ _ _
    let C : Set M9Point := {x | -L.symm b + x ∈ T}
    have hCsource : C = m9CenteredXorCross (L.symm d.1) (L.symm e.1) := by
      dsimp only [C]
      rw [hTsource]
      exact m9_translate_affineXorCross _ _ _
    have hCtarget : C = m9CenteredXorCross
        (m9QMap g.2⁻¹.1 m9e1) (m9QMap g.2⁻¹.1 m9e2) := by
      dsimp only [C]
      rw [hTtarget, hcenter]
      exact m9_translate_affineXorCross _ _ _
    let U : M9ProjectiveDirection := Quotient.mk'
      (⟨m9QMap g.2⁻¹.1 m9e1,
        m9QMap_ne_zero g.2⁻¹ m9e1 (by simp [m9e1])⟩ : M9NonzeroPoint)
    let V : M9ProjectiveDirection := Quotient.mk'
      (⟨m9QMap g.2⁻¹.1 m9e2,
        m9QMap_ne_zero g.2⁻¹ m9e2 (by simp [m9e2])⟩ : M9NonzeroPoint)
    have h₁ : IsXorCrossOfDirections C
        (m9ProjectiveDirectionMap L.symm D)
        (m9ProjectiveDirectionMap L.symm E) :=
      ⟨m9NonzeroMap L.symm d, m9NonzeroMap L.symm e,
        by rw [← hd]; rfl, by rw [← he]; rfl, hCsource⟩
    have h₂ : IsXorCrossOfDirections C U V :=
      ⟨⟨m9QMap g.2⁻¹.1 m9e1, m9QMap_ne_zero g.2⁻¹ m9e1 (by simp [m9e1])⟩,
       ⟨m9QMap g.2⁻¹.1 m9e2, m9QMap_ne_zero g.2⁻¹ m9e2 (by simp [m9e2])⟩,
       rfl, rfl, hCtarget⟩
    have hUV : m9ProjectiveXorMatching U V := m9_q_xor_pair_matching g.2⁻¹
    exact (m9_xorCross_extracts_projectiveMatching C
      (m9ProjectiveDirectionMap L.symm D)
      (m9ProjectiveDirectionMap L.symm E) U V
      ((m9ProjectiveDirectionMap L.symm).injective.ne (m9_xorMatching_ne hDE))
      (m9_xorMatching_ne hUV) h₁ h₂).2 hUV
  have backUnion : ∀ D E, m9ProjectiveUnionMatching D E →
      m9ProjectiveUnionMatching (m9ProjectiveDirectionMap L.symm D)
        (m9ProjectiveDirectionMap L.symm E) := by
    intro D E hDE
    obtain ⟨S, hS, _, hTorb⟩ := hunionTransport D E hDE
    rcases hS with ⟨d, e, hd, he, hSset⟩
    let T : Set M9Point := {x | b + L x ∈ S}
    have hTsource : T = m9AffineUnionCross (-L.symm b)
        (L.symm d.1) (L.symm e.1) := by
      change {x | b + L x ∈ S} = _
      rw [hSset, m9_affine_preimage_unionCross]
    obtain ⟨g, hTtarget⟩ := m9_unionOrbit_affine_q_cross T hTorb
    have hcard : Nat.card T = 5 := by
      rw [← m9RowWeight_row]
      exact (m9RowOrbit_weight hTorb).trans m9BaseUnionCross_weight
    have hcenter : g⁻¹ • (0 : M9Point) = -L.symm b := by
      apply m9_unionCross_center_unique T hcard
      · rw [hTtarget]
        exact m9_affineUnionCross_is_center _ _ _
      · rw [hTsource]
        exact m9_affineUnionCross_is_center _ _ _
    let C : Set M9Point := {x | -L.symm b + x ∈ T}
    have hCsource : C = m9CenteredUnionCross (L.symm d.1) (L.symm e.1) := by
      dsimp only [C]
      rw [hTsource]
      exact m9_translate_affineUnionCross _ _ _
    have hCtarget : C = m9CenteredUnionCross
        (m9QMap g.2⁻¹.1 m9e1) (m9QMap g.2⁻¹.1 m9diag) := by
      dsimp only [C]
      rw [hTtarget, hcenter]
      exact m9_translate_affineUnionCross _ _ _
    let U : M9ProjectiveDirection := Quotient.mk'
      (⟨m9QMap g.2⁻¹.1 m9e1,
        m9QMap_ne_zero g.2⁻¹ m9e1 (by simp [m9e1])⟩ : M9NonzeroPoint)
    let V : M9ProjectiveDirection := Quotient.mk'
      (⟨m9QMap g.2⁻¹.1 m9diag,
        m9QMap_ne_zero g.2⁻¹ m9diag (by simp [m9diag])⟩ : M9NonzeroPoint)
    have h₁ : IsUnionCrossOfDirections C
        (m9ProjectiveDirectionMap L.symm D)
        (m9ProjectiveDirectionMap L.symm E) :=
      ⟨m9NonzeroMap L.symm d, m9NonzeroMap L.symm e,
        by rw [← hd]; rfl, by rw [← he]; rfl, hCsource⟩
    have h₂ : IsUnionCrossOfDirections C U V :=
      ⟨⟨m9QMap g.2⁻¹.1 m9e1, m9QMap_ne_zero g.2⁻¹ m9e1 (by simp [m9e1])⟩,
       ⟨m9QMap g.2⁻¹.1 m9diag, m9QMap_ne_zero g.2⁻¹ m9diag (by simp [m9diag])⟩,
       rfl, rfl, hCtarget⟩
    have hUV : m9ProjectiveUnionMatching U V := m9_q_union_pair_matching g.2⁻¹
    exact (m9_unionCross_extracts_projectiveMatching C
      (m9ProjectiveDirectionMap L.symm D)
      (m9ProjectiveDirectionMap L.symm E) U V
      ((m9ProjectiveDirectionMap L.symm).injective.ne (m9_unionMatching_ne hDE))
      (m9_unionMatching_ne hUV) h₁ h₂).2 hUV
  have autoXor : ∀ D E, m9ProjectiveXorMatching
      (m9ProjectiveDirectionMap L.symm D) (m9ProjectiveDirectionMap L.symm E) ↔
      m9ProjectiveXorMatching D E := by
    intro D E
    constructor
    · intro h
      let E₀ := m9ProjectiveDirectionEquiv.symm
        (m9MatchingA + m9ProjectiveDirectionEquiv D)
      have h₀ : m9ProjectiveXorMatching D E₀ := by
        simp [m9ProjectiveXorMatching, m9DirectionMatching, E₀]
      have hb := backXor D E₀ h₀
      have heq : E = E₀ := by
        apply (m9ProjectiveDirectionMap L.symm).injective
        apply m9ProjectiveDirectionEquiv.injective
        unfold m9ProjectiveXorMatching m9DirectionMatching at h hb
        exact sub_left_inj.mp (h.trans hb.symm)
      rwa [heq]
    · exact backXor D E
  have autoUnion : ∀ D E, m9ProjectiveUnionMatching
      (m9ProjectiveDirectionMap L.symm D) (m9ProjectiveDirectionMap L.symm E) ↔
      m9ProjectiveUnionMatching D E := by
    intro D E
    constructor
    · intro h
      let E₀ := m9ProjectiveDirectionEquiv.symm
        (m9MatchingB + m9ProjectiveDirectionEquiv D)
      have h₀ : m9ProjectiveUnionMatching D E₀ := by
        simp [m9ProjectiveUnionMatching, m9DirectionMatching, E₀]
      have hb := backUnion D E₀ h₀
      have heq : E = E₀ := by
        apply (m9ProjectiveDirectionMap L.symm).injective
        apply m9ProjectiveDirectionEquiv.injective
        unfold m9ProjectiveUnionMatching m9DirectionMatching at h hb
        exact sub_left_inj.mp (h.trans hb.symm)
      rwa [heq]
    · exact backUnion D E
  have hxor : ∀ D E, m9ProjectiveXorMatching
      (m9ProjectiveDirectionMap L D) (m9ProjectiveDirectionMap L E) ↔
      m9ProjectiveXorMatching D E := by
    intro D E
    have h := autoXor (m9ProjectiveDirectionMap L D)
      (m9ProjectiveDirectionMap L E)
    rw [m9ProjectiveDirectionMap_symm] at h
    simpa using h.symm
  have hunion : ∀ D E, m9ProjectiveUnionMatching
      (m9ProjectiveDirectionMap L D) (m9ProjectiveDirectionMap L E) ↔
      m9ProjectiveUnionMatching D E := by
    intro D E
    have h := autoUnion (m9ProjectiveDirectionMap L D)
      (m9ProjectiveDirectionMap L E)
    rw [m9ProjectiveDirectionMap_symm] at h
    simpa using h.symm
  exact ⟨b, L, haff, m9_cross_orbits_two_matchings L hxor hunion⟩

/-- A linear map whose projective action is a Klein-four translation is one of
the eight quaternion matrices.  Agreement on `e₁` selects the quaternion
matrix by regularity; projective agreement then fixes `e₂` (the negative choice
is ruled out by the diagonal direction). -/
theorem m9_v4_linear_lift (L : M9Point ≃+ M9Point)
    (hL : ∃ c : M9Direction,
      m9DirectionPermutation L = Equiv.addRight c) :
    ∃ v : M9Q8, L = m9QAddEquiv v := by
  rcases hL with ⟨c, hc⟩
  have hLe1 : L m9e1 ≠ 0 := by simp [m9e1]
  obtain ⟨v, hv, -⟩ := m9Q8_regular_nonzero m9e1 (L m9e1)
    (by simp [m9e1]) hLe1
  let Q : M9Point ≃+ M9Point := m9QAddEquiv v
  obtain ⟨cQ, hcQ⟩ := m9_cross_orbits_two_matchings Q
    (m9_q_xor_matching_iff v) (m9_q_union_matching_iff v)
  have hAt : m9DirectionPermutation L (0, 0) =
      m9DirectionPermutation Q (0, 0) := by
    change m9ProjectiveDirectionEquiv
        (m9ProjectiveDirectionMap L m9ProjectiveE1) =
      m9ProjectiveDirectionEquiv
        (m9ProjectiveDirectionMap Q m9ProjectiveE1)
    apply congrArg m9ProjectiveDirectionEquiv
    apply Quotient.sound
    refine ⟨1, one_ne_zero, ?_⟩
    change Q m9e1 = 1 • L m9e1
    simpa [Q, m9QAddEquiv, m9e1] using hv
  have hccQ : c = cQ := by
    have h₁ := congrFun (congrArg DFunLike.coe hc) (0, 0)
    have h₂ := congrFun (congrArg DFunLike.coe hcQ) (0, 0)
    simpa using h₁.symm.trans (hAt.trans h₂)
  have hperm : m9DirectionPermutation L = m9DirectionPermutation Q := by
    rw [hc, hcQ, hccQ]
  have hproj : m9ProjectiveDirectionMap L = m9ProjectiveDirectionMap Q := by
    apply Equiv.ext
    intro D
    apply m9ProjectiveDirectionEquiv.injective
    have h := congrFun (congrArg DFunLike.coe hperm)
      (m9ProjectiveDirectionEquiv D)
    simpa [m9DirectionPermutation] using h
  let K : M9Point ≃+ M9Point := L.trans Q.symm
  have hKe1 : K m9e1 = m9e1 := by
    dsimp only [K, AddEquiv.trans_apply]
    change Q.symm (L m9e1) = m9e1
    rw [← hv]
    exact Q.symm_apply_apply m9e1
  have hKproj : m9ProjectiveDirectionMap K = 1 := by
    apply Equiv.ext
    intro D
    refine Quotient.inductionOn D ?_
    intro u
    have hp := congrFun (congrArg DFunLike.coe hproj) (Quotient.mk' u)
    have hs : M9SameDirection (L u.1) (Q u.1) := Quotient.exact hp
    rcases hs with ⟨a, ha, hQa⟩
    apply Quotient.sound
    refine ⟨a, ha, ?_⟩
    change u.1 = a • K u.1
    calc
      u.1 = Q.symm (Q u.1) := (Q.symm_apply_apply u.1).symm
      _ = Q.symm (a • L u.1) := by rw [hQa]
      _ = a • Q.symm (L u.1) := m9_addEquiv_smul Q.symm a (L u.1)
      _ = a • K u.1 := rfl
  have hKe2dir : M9SameDirection m9e2 (K m9e2) := by
    apply m9_sameDirection_symm
    have h := congrFun (congrArg DFunLike.coe hKproj) m9ProjectiveE2
    change m9ProjectiveDirectionMap K m9ProjectiveE2 = m9ProjectiveE2 at h
    exact Quotient.exact h
  rcases hKe2dir with ⟨a, ha, hKe2⟩
  have ha1 : a = 1 := by
    rcases m9_nonzero_scalar_eq_one_or_neg_one a ha with ha1 | haneg
    · exact ha1
    · exfalso
      have hKdiag : K m9diag = m9anti := by
        rw [show m9diag = m9e1 + m9e2 by
          apply Prod.ext <;> simp [m9diag, m9e1, m9e2], map_add,
          hKe1, hKe2, haneg]
        apply Prod.ext <;> simp [m9e1, m9e2, m9anti]
      have hd := congrFun (congrArg DFunLike.coe hKproj) m9ProjectiveDiag
      change m9ProjectiveDirectionMap K m9ProjectiveDiag =
        m9ProjectiveDiag at hd
      apply m9ProjectiveDiag_ne_Anti
      rw [← hd]
      change Quotient.mk' (m9NonzeroMap K
        (⟨m9diag, by simp [m9diag]⟩ : M9NonzeroPoint)) = m9ProjectiveAnti
      apply Quotient.sound
      refine ⟨1, one_ne_zero, ?_⟩
      change m9anti = 1 • K m9diag
      simpa [hKdiag]
  have hKe2one : K m9e2 = m9e2 := by simpa [ha1] using hKe2
  have hKid : K = AddEquiv.refl M9Point := by
    apply AddEquiv.ext
    intro x
    have hx : x = x.1 • m9e1 + x.2 • m9e2 := by
      apply Prod.ext <;> simp [m9e1, m9e2]
    rw [hx, map_add, m9_addEquiv_smul, m9_addEquiv_smul,
      hKe1, hKe2one]
    rfl
  refine ⟨v, ?_⟩
  apply AddEquiv.ext
  intro x
  have hkx := congrFun (congrArg DFunLike.coe hKid) x
  dsimp only [K, AddEquiv.trans_apply, AddEquiv.refl_apply] at hkx
  change Q.symm (L x) = x at hkx
  apply Q.injective
  simpa [Q] using congrArg Q hkx

/-- The two columns of a bijective linear map have nonzero determinant.
If the determinant vanished, `(w₁,-u₁)` is a kernel vector unless the first
row vanishes; in that case injectivity is already contradicted by `e₁`, or by
the analogous second-row argument. -/
theorem m9_det_ne_zero_of_bijective (u w : M9Point)
    (hbij : Function.Bijective (fun x : M9Point => x.1 • u + x.2 • w)) :
    u.1 * w.2 - u.2 * w.1 ≠ 0 := by
  intro hdet
  have hinj := hbij.1
  by_cases hu₁ : u.1 = 0
  · have hprod : u.2 * w.1 = 0 := by simpa [hu₁] using hdet
    rcases mul_eq_zero.mp hprod with hu₂ | hw₁
    · have hu : u = 0 := Prod.ext hu₁ hu₂
      have hk := hinj (show (fun x : M9Point => x.1 • u + x.2 • w) (1, 0) =
          (fun x : M9Point => x.1 • u + x.2 • w) 0 by simp [hu])
      exact one_ne_zero (congrArg Prod.fst hk)
    · let z : M9Point := (w.2, -u.2)
      have hzmap : z.1 • u + z.2 • w = 0 := by
        apply Prod.ext
        · simp [z, hu₁, hw₁]
        · simp [z, smul_eq_mul]
          ring
      have hz : z = 0 := hinj (by simpa [hzmap])
      have hw₂ : w.2 = 0 := congrArg Prod.fst hz
      have hu₂ : u.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd hz)
      have hu : u = 0 := Prod.ext hu₁ hu₂
      have hk := hinj (show (fun x : M9Point => x.1 • u + x.2 • w) (1, 0) =
          (fun x : M9Point => x.1 • u + x.2 • w) 0 by simp [hu])
      exact one_ne_zero (congrArg Prod.fst hk)
  · let z : M9Point := (w.1, -u.1)
    have hzmap : z.1 • u + z.2 • w = 0 := by
      apply Prod.ext
      · simp [z, smul_eq_mul]
        ring
      · simp [z, smul_eq_mul]
        linear_combination -hdet
    have hz : z = 0 := hinj (by simpa [hzmap])
    exact hu₁ (neg_eq_zero.mp (congrArg Prod.snd hz))

/-- The displayed three-weight relation has exactly the natural affine
`3² : Q₈` symmetry group. -/
theorem M9Relation_exact_stabilizer :
    relationStabilizer M9Relation = M9Natural := by
  apply le_antisymm
  · intro σ hσ
    obtain ⟨b, L, haff, hV4⟩ := m9_relationStabilizer_two_matchings_v4 σ hσ
    obtain ⟨v, hLv⟩ := m9_v4_linear_lift L hV4
    have hσeq : σ = m9AffinePermHom (b, v) := by
      apply Equiv.ext
      intro i
      apply m9PointEquivFin9.symm.injective
      have h := haff (m9PointEquivFin9.symm i)
      rw [hLv] at h
      simpa [m9Unrelabel, m9AffinePermHom, m9RelabelHom, m9Relabel,
        m9QAddEquiv] using h
    rw [hσeq]
    exact ⟨(b, v), rfl⟩
  · exact M9Natural_le_relationStabilizer

/-- Compatibility wrapper for callers which already provide an exact defining
relation. -/
theorem M9_actual_listed_terminal_of_relation
    (R : Set (BoolSeq 9)) (hR : relationStabilizer R = M9Natural) :
    Representable M9Natural → SymmetryBreakingFixedPointRepresentable M9Natural := by
  intro _
  exact symmetryBreakingFixedPointRepresentable_of_transitive_relation M9Natural M9Natural_transitive
    (by
      intro hbot
      have hc := card_M9Natural
      rw [hbot] at hc
      norm_num at hc)
    R hR

/-- Parameter-free standalone terminal for `M9`, using the concrete moving
three-weight relation and its exact stabilizer. -/
theorem M9_actual_listed_terminal :
    Representable M9Natural → SymmetryBreakingFixedPointRepresentable M9Natural := by
  intro _
  apply symmetryBreakingFixedPointRepresentable_of_moving_relation M9Natural M9Relation
    M9Relation_exact_stabilizer M9Relation_nonempty
  intro x hx
  obtain ⟨σ, hσ, hmove⟩ := M9Relation_moving_rows x hx
  refine ⟨σ, hσ, ?_, hmove⟩
  intro hσone
  subst σ
  simpa using hmove

end BooleanFixedPointSymmetry.DanusTransitive

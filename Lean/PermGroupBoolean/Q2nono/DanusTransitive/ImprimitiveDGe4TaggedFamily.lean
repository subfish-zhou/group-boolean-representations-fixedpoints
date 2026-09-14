import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4AssemblyCore

/-! # The all-interior-pairs tagged family (`d ≥ 4`)

Besides every singleton interior rank, this family uses every unordered pair of
distinct interior ranks.  The pair parameter is structural: a two-element
`Finset (Fin (d-1))`, rather than a list of distance templates.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive

/-- A structural unordered pair of interior ranks (stored before the `+1` shift). -/
def DGe4InteriorPair (d : Nat) := {P : Finset (Fin (d - 1)) // P.card = 2}

/-- One interior rank, or an arbitrary unordered pair of distinct interior ranks. -/
def DGe4AnchorShape (d : Nat) := Fin (d - 1) ⊕ DGe4InteriorPair d

def dGe4AnchorScaleCount (s : Nat) : DGe4AnchorShape d → Nat
  | .inl _ => s - 1
  | .inr _ => (s - 1) / 2

/-- `Bool` is the endpoint tag; the last coordinate is the positive scale minus one. -/
def DGe4TaggedIndex (d s : Nat) :=
  (side : Bool) × (shape : DGe4AnchorShape d) × Fin (dGe4AnchorScaleCount s shape)

noncomputable instance (d : Nat) : Fintype (DGe4InteriorPair d) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable instance (d s : Nat) : Fintype (DGe4TaggedIndex d s) := by
  unfold DGe4TaggedIndex DGe4AnchorShape
  infer_instance

def dGe4ShapeWeight : DGe4AnchorShape d → Nat
  | .inl _ => 1
  | .inr _ => 2

/-- The unshifted interior support. -/
def dGe4ShapeSupport : DGe4AnchorShape d → Finset (Fin (d - 1))
  | .inl r => {r}
  | .inr P => P.1

def dGe4TaggedScale (t : DGe4TaggedIndex d s) : Nat := t.2.2.1 + 1

def dGe4TaggedInteriorMultiplicity (t : DGe4TaggedIndex d s) (k : Nat) : Nat :=
  if ∃ r ∈ dGe4ShapeSupport t.2.1, k = r.1 + 1 then dGe4TaggedScale t else 0

/-- False tags have anchor zero; true tags have anchor `d`. -/
def dGe4TaggedDistribution (d s : Nat) (t : DGe4TaggedIndex d s) : Fin (d + 1) → Nat :=
  fun k =>
    if t.1 = false ∧ k.1 = 0 then
      s - dGe4ShapeWeight t.2.1 * dGe4TaggedScale t
    else if t.1 = true ∧ k.1 = d then
      s - dGe4ShapeWeight t.2.1 * dGe4TaggedScale t
    else dGe4TaggedInteriorMultiplicity t k.1

private theorem tagged_anchor_positive {d s : Nat} (hs : 2 ≤ s)
    (t : DGe4TaggedIndex d s) :
    0 < s - dGe4ShapeWeight t.2.1 * dGe4TaggedScale t := by
  rcases t with ⟨side, shape, b⟩
  rcases shape with r | P
  · simp only [dGe4ShapeWeight, dGe4TaggedScale]
    have hb := b.isLt
    change b.1 < s - 1 at hb
    omega
  · simp only [dGe4ShapeWeight, dGe4TaggedScale]
    have hb := b.isLt
    change b.1 < (s - 1) / 2 at hb
    have hdiv : 2 * ((s - 1) / 2) ≤ s - 1 := by omega
    omega

private theorem tagged_interior_zero (t : DGe4TaggedIndex d s) :
    dGe4TaggedInteriorMultiplicity t 0 = 0 := by
  simp [dGe4TaggedInteriorMultiplicity]

/-- The endpoint tag is visible in the actual distribution. -/
theorem dGe4TaggedDistribution_side_disjoint
    {d s : Nat} (hd : 4 ≤ d) (hs : 2 ≤ s)
    {u v : DGe4TaggedIndex d s} (hu : u.1 = false) (hv : v.1 = true) :
    dGe4TaggedDistribution d s u ≠ dGe4TaggedDistribution d s v := by
  intro h
  have h0 := congrFun h (⟨0, by omega⟩ : Fin (d + 1))
  have hp := tagged_anchor_positive hs u
  have h0d : 0 ≠ d := by omega
  simp [dGe4TaggedDistribution, hu, hv, h0d, tagged_interior_zero] at h0
  omega

private theorem dGe4TaggedDistribution_interior_eq
    {d s : Nat} {u v : DGe4TaggedIndex d s}
    (h : dGe4TaggedDistribution d s u = dGe4TaggedDistribution d s v)
    (r : Fin (d - 1)) :
    dGe4TaggedInteriorMultiplicity u (r.1 + 1) =
      dGe4TaggedInteriorMultiplicity v (r.1 + 1) := by
  have hrd : r.1 + 1 < d := by have := r.isLt; omega
  have he := congrFun h (⟨r.1 + 1, by omega⟩ : Fin (d + 1))
  simp [dGe4TaggedDistribution, Nat.ne_of_gt (by omega : 0 < r.1 + 1),
    Nat.ne_of_lt hrd] at he
  exact he

@[simp] private theorem taggedInteriorMultiplicity_shift
    (t : DGe4TaggedIndex d s) (r : Fin (d - 1)) :
    dGe4TaggedInteriorMultiplicity t (r.1 + 1) =
      if r ∈ dGe4ShapeSupport t.2.1 then dGe4TaggedScale t else 0 := by
  unfold dGe4TaggedInteriorMultiplicity
  congr 1
  apply propext
  constructor
  · rintro ⟨q, hq, heq⟩
    have : q = r := Fin.ext (by omega)
    simpa [this] using hq
  · intro hr
    exact ⟨r, hr, rfl⟩

private theorem dGe4ShapeSupport_nonempty (shape : DGe4AnchorShape d) :
    (dGe4ShapeSupport shape).Nonempty := by
  rcases shape with r | P
  · simp [dGe4ShapeSupport]
  · exact Finset.card_pos.mp (by simp [dGe4ShapeSupport, P.2])

private theorem dGe4ShapeSupport_injective :
    Function.Injective (dGe4ShapeSupport : DGe4AnchorShape d → Finset (Fin (d - 1))) := by
  intro a b h
  rcases a with r | P <;> rcases b with q | Q
  · simp only [dGe4ShapeSupport] at h
    exact congrArg Sum.inl (Finset.singleton_injective h)
  · simp only [dGe4ShapeSupport] at h
    have hc := congrArg Finset.card h
    exfalso
    simpa [Q.2] using hc
  · simp only [dGe4ShapeSupport] at h
    have hc := congrArg Finset.card h
    exfalso
    simpa [P.2] using hc
  · apply congrArg Sum.inr
    apply Subtype.ext
    simpa [dGe4ShapeSupport] using h

/-- The endpoint, arbitrary support, and positive scale can all be recovered
from the actual rank vector.  This is global injectivity, not fixed-shape
injectivity. -/
theorem dGe4TaggedDistribution_injective
    {d s : Nat} (hd : 4 ≤ d) (hs : 2 ≤ s) :
    Function.Injective (dGe4TaggedDistribution d s) := by
  intro u v h
  have hside : u.1 = v.1 := by
    cases hu : u.1 <;> cases hv : v.1
    · rfl
    · exact False.elim ((dGe4TaggedDistribution_side_disjoint hd hs hu hv) h)
    · exact False.elim ((dGe4TaggedDistribution_side_disjoint hd hs hv hu) h.symm)
    · rfl
  have hsupp : dGe4ShapeSupport u.2.1 = dGe4ShapeSupport v.2.1 := by
    ext r
    have he := dGe4TaggedDistribution_interior_eq h r
    simp only [taggedInteriorMultiplicity_shift] at he
    constructor <;> intro hr
    · simp [hr] at he
      by_contra hrv
      simp [hrv] at he
      have hp : 0 < dGe4TaggedScale u := by simp [dGe4TaggedScale]
      omega
    · simp [hr] at he
      by_contra hru
      simp [hru] at he
      have hp : 0 < dGe4TaggedScale v := by simp [dGe4TaggedScale]
      omega
  have hshape : u.2.1 = v.2.1 := dGe4ShapeSupport_injective hsupp
  rcases dGe4ShapeSupport_nonempty u.2.1 with ⟨r, hr⟩
  have hscale := dGe4TaggedDistribution_interior_eq h r
  simp only [taggedInteriorMultiplicity_shift, hr, if_true] at hscale
  have hrv : r ∈ dGe4ShapeSupport v.2.1 := hsupp ▸ hr
  simp only [hrv, if_true] at hscale
  rcases u with ⟨us, ush, ub⟩
  rcases v with ⟨vs, vsh, vb⟩
  simp only at hside hshape hscale
  subst vs
  subst vsh
  have hb : ub = vb := Fin.ext (by simpa [dGe4TaggedScale] using hscale)
  subst vb
  rfl

theorem card_DGe4InteriorPair (d : Nat) :
    Fintype.card (DGe4InteriorPair d) = (d - 1).choose 2 := by
  classical
  let e : DGe4InteriorPair d ≃
      {P : Finset (Fin (d - 1)) // P ∈ Finset.univ.powersetCard 2} :=
    { toFun := fun P => ⟨P.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, P.2⟩⟩
      invFun := fun P => ⟨P.1, (Finset.mem_powersetCard.mp P.2).2⟩
      left_inv := fun P => rfl
      right_inv := fun P => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
  simp

/-- Exact raw cardinality for all unordered interior pairs. -/
theorem card_DGe4TaggedIndex (d s : Nat) :
    Fintype.card (DGe4TaggedIndex d s) =
      2 * ((d - 1) * (s - 1) + (d - 1).choose 2 * ((s - 1) / 2)) := by
  classical
  simp [DGe4TaggedIndex, DGe4AnchorShape, dGe4AnchorScaleCount,
    Fintype.card_sigma, card_DGe4InteriorPair]

/-- Lower bound after deleting at most one exceptional scale per endpoint/support. -/
def dGe4TaggedGoodLowerBound (d s : Nat) : Nat :=
  2 * ((d - 1) * (s - 2) +
    (d - 1).choose 2 * (((s - 1) / 2) - 1))

/-- The actual parameter range certified by the all-interior-pairs bank,
including the exceptional `(4,20)` point supplied by the protected
first-adjacent pair. -/
def DGe4AllPairsParameterRange (d s : Nat) : Prop :=
  (d = 4 ∧ 19 ≤ s) ∨
  (d = 5 ∧ 9 ≤ s) ∨
  ((d = 6 ∨ d = 7) ∧ 7 ≤ s) ∨
  (8 ≤ d ∧ 5 ≤ s)

/-- The structural range always supplies enough blocks for the actual-state
construction. -/
theorem five_le_of_DGe4AllPairsParameterRange {d s : Nat}
    (hrange : DGe4AllPairsParameterRange d s) : 5 ≤ s := by
  rcases hrange with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> omega

/-- In the exact structural range, the all-pairs good bank beats `2ds-3`. -/
theorem two_mul_d_mul_s_sub_three_lt_dGe4TaggedGoodLowerBound
    {d s : Nat} (hrange : DGe4AllPairsParameterRange d s)
    (hnotHole : ¬ (d = 4 ∧ s = 20)) :
    2 * d * s - 3 < dGe4TaggedGoodLowerBound d s := by
  rcases hrange with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ |
      ⟨rfl | rfl, hs⟩ | ⟨hd, hs⟩
  · have hs' : s = 19 ∨ 21 ≤ s := by omega
    rcases hs' with rfl | hs
    · norm_num [dGe4TaggedGoodLowerBound, Nat.choose]
    · unfold dGe4TaggedGoodLowerBound
      norm_num [Nat.choose]
      omega
  · unfold dGe4TaggedGoodLowerBound
    norm_num [Nat.choose]
    omega
  · unfold dGe4TaggedGoodLowerBound
    norm_num [Nat.choose]
    omega
  · unfold dGe4TaggedGoodLowerBound
    norm_num [Nat.choose]
    omega
  · unfold dGe4TaggedGoodLowerBound
    let q := (s - 1) / 2
    have hq : 2 ≤ q := by dsimp [q]; omega
    have hs_cases : s = 2*q+1 ∨ s = 2*q+2 := by
      have : q = (s-1)/2 := rfl
      omega
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨Q, hQ⟩ := Nat.exists_eq_add_of_le hq
    have hchoose : 19 + 6*D ≤ (7+D).choose 2 := by
      rw [Nat.choose_two_right]
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      have hm : 7 + D - 1 = 6 + D := by omega
      rw [hm]
      nlinarith
    rcases hs_cases with hodd | heven
    · rw [hodd, hQ]
      norm_num
      have hc := Nat.mul_le_mul_right (1+Q) hchoose
      have hbank := Nat.add_le_add_left hc ((7+D) * (2*(2+Q)+1-2))
      have hsub : 2*(2+Q)+1-2 = 3+2*Q := by omega
      rw [hsub] at hbank ⊢
      rw [Nat.sub_lt_iff_lt_add (by nlinarith)]
      calc
        2 * (8+D) * (2*(2+Q)+1) <
            2 * ((7+D) * (3+2*Q) + (19+6*D)*(1+Q)) + 3 := by
          nlinarith
        _ ≤ 2 * ((7+D) * (3+2*Q) +
              (7+D).choose 2 * (1+Q)) + 3 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 2 hbank) 3
    · rw [heven, hQ]
      norm_num
      have hdiv : (2 * (2 + Q) + 1) / 2 - 1 = 1 + Q := by omega
      rw [hdiv]
      have hc := Nat.mul_le_mul_right (1+Q) hchoose
      have hbank := Nat.add_le_add_left hc ((7+D) * (2*(2+Q)+2-2))
      have hsub : 2*(2+Q)+2-2 = 4+2*Q := by omega
      rw [hsub] at hbank
      have heq : 4+2*Q = 2*(2+Q) := by omega
      rw [heq] at hbank
      rw [Nat.sub_lt_iff_lt_add (by nlinarith)]
      calc
        2 * (8+D) * (2*(2+Q)+2) <
            2 * ((7+D) * (2*(2+Q)) + (19+6*D)*(1+Q)) + 3 := by
          nlinarith
        _ ≤ 2 * ((7+D) * (2*(2+Q)) +
              (7+D).choose 2 * (1+Q)) + 3 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 2 hbank) 3

end BooleanQ2.DanusTransitive

/-
# LiteratureRelationBridge

The exact same-ground-set bridge supplied by the relation-group literature.
An unordered relation on an n-set is equivalently a scalar Boolean function on
`BoolSeq n`. Besides the standard constant-vector promotion, there is a direct
fixed-point-free promotion: interchange the two coordinate-fixed endpoints
`0^n,1^n`, and send every other input to the endpoint recording its scalar bit.
For nonzero n this preserves the symmetry group exactly.

This is deliberately *not* a QCert recoverability theorem. The standard promoted
targets are constant Boolean sequences and hence belong to `fullyFixed G`; thus
that compiler supplies no active label. This limitation does not block the direct
endpoint compiler below: it constructs the final fixed-point-free representative
without asking for active targets or recoverability.
-/

import PermGroupBoolean.FixedPointFree.Definitions

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- Coordinate-permutation symmetry group of a scalar Boolean function.  This
is the automorphism group of the corresponding unordered relation (hypergraph)
on the same `Fin n` ground set. -/
def scalarBooleanSym (c : BoolSeq n → Bool) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, c (x.rightAct σ) = c x}
  one_mem' := by
    intro x
    simp
  mul_mem' := by
    intro σ τ hσ hτ x
    rw [BoolSeq.rightAct_mul, hτ, hσ]
  inv_mem' := by
    intro σ hσ x
    have h := hσ (x.rightAct σ⁻¹)
    rw [← BoolSeq.rightAct_mul, inv_mul_cancel,
      BoolSeq.rightAct_one_perm] at h
    exact h.symm

/-- The standard same-ground-set promotion of a scalar relation indicator to a
vector-valued Boolean transition: repeat its truth value in every coordinate. -/
def relationTransition (c : BoolSeq n → Bool) : BoolSeq n → BoolSeq n :=
  fun x _ => c x

/-- Exact compiler identity.  The nonzero-degree assumption is necessary for
the reverse implication: in degree zero there is no output coordinate from
which to recover the scalar value. -/
theorem sym_relationTransition [NeZero n] (c : BoolSeq n → Bool) :
    Sym (relationTransition c) = scalarBooleanSym c := by
  ext σ
  constructor
  · intro h x
    have hx := h x
    exact congrFun hx (0 : Fin n)
  · intro h x
    funext i
    exact h x

/-- Every relation group on `Fin n`, presented by its scalar characteristic
function, is representable by a vector-valued Boolean transition on exactly the
same Boolean cube.  No extra vertices, colours, or coordinates are introduced. -/
theorem representable_of_scalarBooleanSym [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (h : ∃ c : BoolSeq n → Bool, scalarBooleanSym c = G) :
    Representable G := by
  obtain ⟨c, hc⟩ := h
  refine ⟨relationTransition c, ?_⟩
  rw [sym_relationTransition, hc]

/-- The standard relation-to-transition compiler always lands in the fully
fixed reservoir.  This is the exact obstruction to treating relation-group
representation as an active-QCert certificate. -/
theorem relationTransition_mem_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) (c : BoolSeq n → Bool)
    (x : BoolSeq n) : relationTransition c x ∈ fullyFixed G := by
  intro σ hσ
  funext i
  rfl

/-- In particular, the direct relation compiler cannot witness the `active`
field, whose target must lie outside `fullyFixed G`. -/
theorem relationTransition_not_active_target
    (G : Subgroup (Equiv.Perm (Fin n))) (c : BoolSeq n → Bool)
    (x : BoolSeq n) : ¬ relationTransition c x ∉ fullyFixed G := by
  exact not_not_intro (relationTransition_mem_fullyFixed G c x)

/-! ## Direct fixed-point-free endpoint compiler -/

/-- Compile a scalar Boolean relation directly to a vector transition. The two
coordinate-fixed endpoints form a 2-cycle; every internal input is sent to the
endpoint encoding its scalar relation value. -/
def scalarRelationFixedPointFreeTransition (c : BoolSeq n → Bool) :
    BoolSeq n → BoolSeq n := fun x =>
  if x = BoolSeq.zero then BoolSeq.one
  else if x = BoolSeq.one then BoolSeq.zero
  else if c x then BoolSeq.one else BoolSeq.zero

private theorem zero_ne_one [NeZero n] :
    (BoolSeq.zero : BoolSeq n) ≠ BoolSeq.one := by
  intro h
  have := congrFun h (0 : Fin n)
  simp [BoolSeq.zero, BoolSeq.one] at this

private theorem one_ne_zero [NeZero n] :
    (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero :=
  Ne.symm zero_ne_one

private theorem rightAct_zero (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero := by
  rfl

private theorem rightAct_one (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.one : BoolSeq n).rightAct σ = BoolSeq.one := by
  rfl

private theorem rightAct_ne_zero {x : BoolSeq n} (σ : Equiv.Perm (Fin n))
    (hx : x ≠ BoolSeq.zero) : x.rightAct σ ≠ BoolSeq.zero := by
  intro h
  apply hx
  have h' := congrArg (fun y => y.rightAct σ⁻¹) h
  simpa [← BoolSeq.rightAct_mul, rightAct_zero] using h'

private theorem rightAct_ne_one {x : BoolSeq n} (σ : Equiv.Perm (Fin n))
    (hx : x ≠ BoolSeq.one) : x.rightAct σ ≠ BoolSeq.one := by
  intro h
  apply hx
  have h' := congrArg (fun y => y.rightAct σ⁻¹) h
  simpa [← BoolSeq.rightAct_mul, rightAct_one] using h'

/-- The direct scalar-relation compiler has no fixed point. -/
theorem scalarRelationFixedPointFreeTransition_fpf [NeZero n]
    (c : BoolSeq n → Bool) :
    FixedPointFree (scalarRelationFixedPointFreeTransition c) := by
  intro x
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    simp [scalarRelationFixedPointFreeTransition, one_ne_zero]
  by_cases hx1 : x = BoolSeq.one
  · subst x
    simp [scalarRelationFixedPointFreeTransition, zero_ne_one, one_ne_zero]
  intro hfix
  simp [scalarRelationFixedPointFreeTransition, hx0, hx1] at hfix
  cases hc : c x <;> simp [hc] at hfix
  · exact hx0 hfix.symm
  · exact hx1 hfix.symm

/-- Exact symmetry identity for the fixed-point-free endpoint compiler. Values
of `c` at the two endpoints need not be recoverable: every coordinate
permutation fixes those inputs, so scalar symmetry there is automatic. -/
theorem sym_scalarRelationFixedPointFreeTransition [NeZero n]
    (c : BoolSeq n → Bool) :
    Sym (scalarRelationFixedPointFreeTransition c) = scalarBooleanSym c := by
  ext σ
  constructor
  · intro hσ x
    by_cases hx0 : x = BoolSeq.zero
    · subst x
      rw [rightAct_zero]
    by_cases hx1 : x = BoolSeq.one
    · subst x
      rw [rightAct_one]
    have hxσ0 := rightAct_ne_zero σ hx0
    have hxσ1 := rightAct_ne_one σ hx1
    have h := hσ x
    simp only [scalarRelationFixedPointFreeTransition, hx0, hx1, hxσ0, hxσ1,
      if_false] at h
    cases hcσ : c (x.rightAct σ) <;> cases hc : c x
    all_goals simp [hcσ, hc, rightAct_zero, rightAct_one, zero_ne_one,
      one_ne_zero] at h ⊢
  · intro hσ x
    by_cases hx0 : x = BoolSeq.zero
    · subst x
      simp [scalarRelationFixedPointFreeTransition, rightAct_zero, rightAct_one]
    by_cases hx1 : x = BoolSeq.one
    · subst x
      simp [scalarRelationFixedPointFreeTransition, one_ne_zero,
        rightAct_zero, rightAct_one]
    have hxσ0 := rightAct_ne_zero σ hx0
    have hxσ1 := rightAct_ne_one σ hx1
    rw [scalarRelationFixedPointFreeTransition]
    simp only [hxσ0, hxσ1, if_false]
    rw [hσ x]
    cases hc : c x <;>
      simp [hc, scalarRelationFixedPointFreeTransition, hx0, hx1,
        rightAct_zero, rightAct_one]

/-- Every same-ground-set scalar relation group in positive degree has a direct
fixed-point-free vector-transition representation. This theorem does not pass
through QCert, activity, or recoverability. -/
theorem fixedPointFreeRepresentable_of_scalarBooleanSym [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (h : ∃ c : BoolSeq n → Bool, scalarBooleanSym c = G) :
    FixedPointFreeRepresentable G := by
  obtain ⟨c, hc⟩ := h
  exact ⟨scalarRelationFixedPointFreeTransition c,
    (sym_scalarRelationFixedPointFreeTransition c).trans hc,
    scalarRelationFixedPointFreeTransition_fpf c⟩

/-- Consumer corollary for a Grech--Kisielewicz relation witness. -/
theorem fixedPointFreeRepresentable_of_GK_relation [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hRelation : ∃ c : BoolSeq n → Bool, scalarBooleanSym c = G) :
    FixedPointFreeRepresentable G :=
  fixedPointFreeRepresentable_of_scalarBooleanSym G hRelation

/-- Consumer corollary for a Dalla Volta--Siemons relation witness. -/
theorem fixedPointFreeRepresentable_of_DVS_relation [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hRelation : ∃ c : BoolSeq n → Bool, scalarBooleanSym c = G) :
    FixedPointFreeRepresentable G :=
  fixedPointFreeRepresentable_of_scalarBooleanSym G hRelation

/-- Consumer corollary for a concrete Witt/Steiner block-relation witness. -/
theorem fixedPointFreeRepresentable_of_Steiner_relation [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hBlocks : ∃ c : BoolSeq n → Bool, scalarBooleanSym c = G) :
    FixedPointFreeRepresentable G :=
  fixedPointFreeRepresentable_of_scalarBooleanSym G hBlocks

end PermGroupBoolean.FixedPointFree

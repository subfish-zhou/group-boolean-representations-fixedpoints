import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- A strict pointed row map sends `0` back to `0` and never writes a `true`
bit where the source row already has a `true` bit. -/
structure IsStrictPointedRowMap (Z : BoolSeq n → BoolSeq n) : Prop where
  map_zero : Z BoolSeq.zero = BoolSeq.zero
  support_disjoint : ∀ x p, Z x p = true → x p = false

/-- Compile a strict pointed row map by publishing the distinguished zero row
as the full row `1`, while keeping every nonzero source row literal. -/
def strictPointedRelationCompiler
    (Z : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => if x = BoolSeq.zero then BoolSeq.one else Z x

@[simp] theorem strictPointedRelationCompiler_zero
    (Z : BoolSeq n → BoolSeq n) :
    strictPointedRelationCompiler Z BoolSeq.zero = BoolSeq.one := by
  simp [strictPointedRelationCompiler]

@[simp] theorem strictPointedRelationCompiler_of_ne_zero
    (Z : BoolSeq n → BoolSeq n) {x : BoolSeq n}
    (hx : x ≠ BoolSeq.zero) :
    strictPointedRelationCompiler Z x = Z x := by
  simp [strictPointedRelationCompiler, hx]

private theorem exists_true_coordinate_of_ne_zero
    {x : BoolSeq n} (hx : x ≠ BoolSeq.zero) :
    ∃ p, x p = true := by
  by_contra hFalse
  apply hx
  funext p
  cases hxp : x p with
  | false =>
      simp [BoolSeq.zero]
  | true =>
      exact False.elim (hFalse ⟨p, hxp⟩)

theorem strictPointedRelationCompiler_fixedPointFree [NeZero n]
    {Z : BoolSeq n → BoolSeq n}
    (hZ : IsStrictPointedRowMap Z) :
    FixedPointFree (strictPointedRelationCompiler Z) := by
  intro x
  by_cases hx : x = BoolSeq.zero
  · subst x
    simpa [strictPointedRelationCompiler] using (one_ne_zero (n := n))
  · intro hFix
    have hLiteral : Z x = x := by
      simpa [strictPointedRelationCompiler, hx] using hFix
    rcases exists_true_coordinate_of_ne_zero hx with ⟨p, hp⟩
    have hImage : Z x p = true := by
      simpa [hp] using congrFun hLiteral p
    have hSource : x p = false := hZ.support_disjoint x p hImage
    rw [hp] at hSource
    cases hSource

theorem Sym_strictPointedRelationCompiler_eq
    {Z : BoolSeq n → BoolSeq n}
    (hZero : Z BoolSeq.zero = BoolSeq.zero) :
    Sym (strictPointedRelationCompiler Z) = Sym Z := by
  apply le_antisymm
  · intro σ hσ x
    by_cases hx : x = BoolSeq.zero
    · subst x
      simp [hZero, zero_rightAct]
    · have hxσ : x.rightAct σ ≠ BoolSeq.zero := by
        intro hZeroAct
        exact hx ((rightAct_eq_zero_iff x σ).1 hZeroAct)
      have hEq := hσ x
      simpa [strictPointedRelationCompiler, hx, hxσ] using hEq
  · intro σ hσ x
    by_cases hx : x = BoolSeq.zero
    · subst x
      simp [strictPointedRelationCompiler, zero_rightAct, one_rightAct]
    · have hxσ : x.rightAct σ ≠ BoolSeq.zero := by
        intro hZeroAct
        exact hx ((rightAct_eq_zero_iff x σ).1 hZeroAct)
      simpa [strictPointedRelationCompiler, hx, hxσ] using hσ x

theorem strictPointedRelationCompiler_symm_eq
    {Z : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hZ : IsStrictPointedRowMap Z)
    (hSym : Sym Z = G) :
    Sym (strictPointedRelationCompiler Z) = G := by
  rw [Sym_strictPointedRelationCompiler_eq hZ.map_zero, hSym]

theorem strictPointedRelationCompiler_fpfRepresentable_of_symm_eq [NeZero n]
    {Z : BoolSeq n → BoolSeq n}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hZ : IsStrictPointedRowMap Z)
    (hSym : Sym Z = G) :
    FPFRepresentable G := by
  refine ⟨strictPointedRelationCompiler Z, ?_, strictPointedRelationCompiler_fixedPointFree hZ⟩
  exact strictPointedRelationCompiler_symm_eq hZ hSym

end PermGroupBoolean.Q2fpf

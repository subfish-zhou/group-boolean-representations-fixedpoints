/-
# Zero-background residual recovery

The unselected part of `residualGraphOf` already gives the missing `p = 0`
Case-A colour: its edge is literally `(x, 0)`.  This file proves that this
colour cannot migrate into a selected active component under `outsideStab G`.

It also records the remaining collision audit.  Besides the familiar
identity/complement collision, a literal active edge `x ↦ x XOR p` has exactly
the same uncoloured edge as the Case-A code for every nonzero fixed colour
`p`.  Thus without an additional representation-aware separation hypothesis,
the residual ambiguity is not confined to the complement colour (`p = 1`).
-/
import PermGroupBoolean.FixedPointFree.RepresentationAwareXor

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree
open BooleanFixedPointSymmetry

/-- Zero is a free fixed colour for every group. -/
theorem zero_mem_fullyFixed {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.zero : BoolSeq n) ∈ fullyFixed G := by
  intro σ hσ
  rfl

/-- Activity at one point and transitivity imply that every target of an
active label lies outside `F_G`.  This is the active/zero separation used by
the residual graph, stated explicitly for later normalization arguments. -/
theorem activeLabel_target_outside {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) {x : BoolSeq n} (hx : x ∈ α.source) :
    α.label x ∉ fullyFixed G := by
  obtain ⟨z, hz, hzout⟩ := α.active
  obtain ⟨g, hg⟩ := α.source_transitive z hz x hx
  intro hfixed
  have heq := α.equivariant (g : Equiv.Perm (Fin n)) g.property z hz
  rw [← hg] at heq
  apply hzout
  intro τ hτ
  have hG : (g : Equiv.Perm (Fin n))⁻¹ * τ *
      (g : Equiv.Perm (Fin n)) ∈ G := by
    exact G.mul_mem (G.mul_mem (G.inv_mem g.property) hτ) g.property
  have hfix := hfixed _ hG
  rw [heq, BoolSeq.rightAct_mul, BoolSeq.rightAct_mul] at hfix
  have hc := congrArg (fun y => y.rightAct (g : Equiv.Perm (Fin n))⁻¹) hfix
  simpa [← BoolSeq.rightAct_mul] using hc

/-- A selected edge can never have a fully-fixed target.  In particular it
can never be mistaken for a zero-background edge. -/
theorem selectedGraph_target_outside {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    {x y : BoolSeq n} (hxy : (x, y) ∈ selectedGraph labels) :
    y ∉ fullyFixed G := by
  obtain ⟨α, hα, hx, hy⟩ := hxy
  change y = α.label x at hy
  rw [hy]
  exact activeLabel_target_outside α hx

/-- **Unconditional `p = 0` migration recovery.**  If an automorphism of the
actual residual graph starts at an unselected outside source, its zero edge
lands at another zero-background source.  No label for that source is needed,
and no assumptions on the other labels (beyond their bundled activity) enter.
-/
theorem zeroBackground_migration_recovers {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn (outsideStab G) (residualGraphOf labels))
    {x : BoolSeq n} (hx : (x, BoolSeq.zero) ∈ zeroBackground labels) :
    (x.rightAct σ, BoolSeq.zero) ∈ zeroBackground labels := by
  have hp : (x, BoolSeq.zero) ∈ residualGraphOf labels := Or.inr hx
  have hm := hσ.2.1 (x, BoolSeq.zero) hp
  change (x.rightAct σ, BoolSeq.zero) ∈ residualGraphOf labels at hm
  rcases hm with hs | hz
  · exact (selectedGraph_target_outside hs (zero_mem_fullyFixed G)).elim
  · exact hz

/-- Setwise form: within the actual residual graph, the sources carrying the
zero background are invariant under every element of its stabilizer. -/
theorem zeroBackground_source_iff_rightAct {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn (outsideStab G) (residualGraphOf labels))
    (x : BoolSeq n) :
    (x.rightAct σ, BoolSeq.zero) ∈ zeroBackground labels ↔
      (x, BoolSeq.zero) ∈ zeroBackground labels := by
  constructor
  · intro hx
    have hi : σ⁻¹ ∈ graphStabIn (outsideStab G) (residualGraphOf labels) :=
      (graphStabIn (outsideStab G) (residualGraphOf labels)).inv_mem hσ
    have := zeroBackground_migration_recovers hi hx
    simpa [← BoolSeq.rightAct_mul] using this
  · exact zeroBackground_migration_recovers hσ

/-- The concrete Case-A target convention: `p = 0` is represented by the
zero background; every nonzero fixed colour uses the XOR edge. -/
def caseAResidualTarget {n : ℕ} (x p : BoolSeq n) : BoolSeq n :=
  if p = BoolSeq.zero then BoolSeq.zero else BoolSeq.xor x p

@[simp] theorem caseAResidualTarget_zero {n : ℕ} (x : BoolSeq n) :
    caseAResidualTarget x BoolSeq.zero = BoolSeq.zero := by
  simp [caseAResidualTarget]

@[simp] theorem caseAResidualTarget_of_ne_zero {n : ℕ}
    (x p : BoolSeq n) (hp : p ≠ BoolSeq.zero) :
    caseAResidualTarget x p = BoolSeq.xor x p := by
  simp [caseAResidualTarget, hp]

/-- Collision audit: every nonzero fixed colour has a literal active edge with
exactly the same endpoints as its Case-A XOR code.  The target is outside and
the edge is fixed-point-free, so activity alone does not separate the two
representations. -/
theorem caseA_literal_collision {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {x p : BoolSeq n}
    (hx : x ∉ fullyFixed G) (hpF : p ∈ fullyFixed G)
    (hp0 : p ≠ BoolSeq.zero) :
    let y := BoolSeq.xor x p
    y ∉ fullyFixed G ∧ y ≠ x ∧ caseAResidualTarget x p = y := by
  dsimp
  exact ⟨xor_fixedColor_outside hx hpF,
    (xor_fixedColor_ne_source_iff x p).2 hp0,
    caseAResidualTarget_of_ne_zero x p hp0⟩

/-- XOR by the all-one fixed colour is precisely complement.  Hence the usual
identity/genuine-complement collision is only the `p = 1` member of the larger
collision family above. -/
theorem xor_one_eq_complement {n : ℕ} (x : BoolSeq n) :
    BoolSeq.xor x BoolSeq.one = x.complement := by
  funext i
  cases h : x i <;> simp [BoolSeq.xor, BoolSeq.one, BoolSeq.complement, h]

end PermGroupBoolean.FixedPointFree

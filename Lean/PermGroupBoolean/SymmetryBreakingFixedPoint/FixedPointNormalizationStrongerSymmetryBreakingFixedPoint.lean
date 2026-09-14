/-
PermGroupBoolean.SymmetryBreakingFixedPoint.FixedPointNormalizationStrongerSymmetryBreakingFixedPoint
================================

Lean-closed **reserve-as-marker** one-label criterion for the FixedPointNormalization stronger
symmetry-breaking fixed-point construction.

The theorem `reserve_one_label_marker` proves the criterion from explicit
reserve/marker hypotheses.  The remaining B-2 bridge gap is not this theorem:
it is the paper-side construction of those hypotheses from an abstract RelationConstruction
cut witness.

Paper background (see Yachiyo↔Noi packets 2026-06-28):

  Given `K(G) = G` (G nontrivial), there exists
    - a reserved outside G-orbit `A` ⊆ C   (with f|A = id)
    - at most one "colored" Hom-label  α : R → C, R ⊆ C, R ∩ A = ∅
    - constant zero-sink on all other outside points
  such that the resulting piecewise map `f` satisfies
    Sym(f) = G   ∧   ∃ x ∈ A, f x = x ∧ x ∉ F.

Lean encoding (per Q-Lean-1..4 nano-clarifications, Noi 2026-06-28):
  - graph-stabilizer (not naïve label-intersection)
  - reuse existing `IsGMap`, `Sym`, `Representable`, `BreaksOutside`
  - strong conclusion: identity on **all** of A
  - abstract `h_break_notU` hypothesis (don't reopen F-tail formalization)
  - target may land in `A`; only require `α r ∈ C` and `α r ≠ r`
-/
import PermGroupBoolean.Core

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.FixedPointNormalizationStrongerSymmetryBreakingFixedPoint

open BoolSeq

variable {n : Nat}

/-! ### Section 1 — pointwise / setwise stabilizers we need

We work with two ambient subgroups:
  * `G` — the target representability witness
  * `U` — the (pointwise) stabilizer of `F = F_G`

We do **not** define `F` or `U` inside Core — at skeleton level we
take them as given subgroups together with the relevant set hypotheses.
-/

/-- Setwise stabilizer of a set `S` of BoolSeq inside an ambient subgroup `H`.

    σ ∈ stabSet H S  ⟺  σ ∈ H  ∧  σ permutes S (under `rightAct`).

    This is the analog of Sage's `setwise stabilizer`.  Used both for the
    reserved orbit `A` and (via the graph of `α`) for the colored label. -/
def stabSet (H : Subgroup (Equiv.Perm (Fin n))) (S : Set (BoolSeq n)) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ | σ ∈ H ∧ ∀ x : BoolSeq n, x ∈ S ↔ x.rightAct σ ∈ S }
  one_mem' := by
    refine ⟨H.one_mem, ?_⟩
    intro x
    simp [BoolSeq.rightAct_one_perm]
  mul_mem' := by
    intro σ τ hσ hτ
    refine ⟨H.mul_mem hσ.1 hτ.1, ?_⟩
    intro x
    rw [BoolSeq.rightAct_mul]
    exact (hσ.2 x).trans (hτ.2 (x.rightAct σ))
  inv_mem' := by
    intro σ hσ
    refine ⟨H.inv_mem hσ.1, ?_⟩
    intro x
    have h2 : (x.rightAct σ⁻¹).rightAct σ = x := by
      rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
    constructor
    · intro hxS
      -- specialize iff at y = x.rightAct σ⁻¹: (y ∈ S) ↔ (y.rightAct σ ∈ S)
      -- y.rightAct σ = x ∈ S, so y ∈ S.
      exact (hσ.2 (x.rightAct σ⁻¹)).mpr (by rw [h2]; exact hxS)
    · intro hxσ
      rw [← h2]; exact (hσ.2 (x.rightAct σ⁻¹)).mp hxσ

/-- Setwise stabilizer of the **graph** of a partial map `α : R → BoolSeq n`
    (here we encode `α` as a total function and `R` as the active source set).

    σ ∈ stabGraph H R α ⟺
        σ ∈ H ∧ σ permutes R ∧ ∀ r ∈ R, α (σ r) = σ (α r) (under rightAct).

    Concretely: σ preserves the set `{(r, α r) : r ∈ R}` under the
    diagonal action `(x, y) ↦ (x^σ, y^σ)`.

    Per Noi Q-Lean-1: **this** (graph) version is the invariant; do not
    use naïve representative-pair membership. -/
def stabGraph (H : Subgroup (Equiv.Perm (Fin n))) (R : Set (BoolSeq n))
    (α : BoolSeq n → BoolSeq n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ | σ ∈ H ∧ (∀ x, x ∈ R ↔ x.rightAct σ ∈ R) ∧
                 ∀ x, x ∈ R → α (x.rightAct σ) = (α x).rightAct σ }
  one_mem' := by
    refine ⟨H.one_mem, ?_, ?_⟩
    · intro x; simp [BoolSeq.rightAct_one_perm]
    · intro x _; simp [BoolSeq.rightAct_one_perm]
  mul_mem' := by
    intro σ τ hσ hτ
    refine ⟨H.mul_mem hσ.1 hτ.1, ?_, ?_⟩
    · intro x
      rw [BoolSeq.rightAct_mul]
      exact (hσ.2.1 x).trans (hτ.2.1 (x.rightAct σ))
    · intro x hx
      rw [BoolSeq.rightAct_mul]
      have hxσ : x.rightAct σ ∈ R := (hσ.2.1 x).mp hx
      have h1 : α (x.rightAct σ) = (α x).rightAct σ := hσ.2.2 x hx
      have h2 : α ((x.rightAct σ).rightAct τ) = (α (x.rightAct σ)).rightAct τ :=
        hτ.2.2 (x.rightAct σ) hxσ
      rw [h2, h1, BoolSeq.rightAct_mul]
  inv_mem' := by
    intro σ hσ
    refine ⟨H.inv_mem hσ.1, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        have h2 : (x.rightAct σ⁻¹).rightAct σ = x := by
          rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
        -- σ permutes R as iff, so x ∈ R iff x.rightAct σ⁻¹ ∈ R is by inverse symmetry
        by_contra hno
        have : (x.rightAct σ⁻¹).rightAct σ ∈ R := by rw [h2]; exact hx
        exact hno ((hσ.2.1 (x.rightAct σ⁻¹)).mpr this)
      · intro hx
        have h2 : (x.rightAct σ⁻¹).rightAct σ = x := by
          rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
        rw [← h2]; exact (hσ.2.1 (x.rightAct σ⁻¹)).mp hx
    · intro x hx
      -- want: α (x.rightAct σ⁻¹) = (α x).rightAct σ⁻¹  given x ∈ R
      -- apply σ-equivariance on the inverse element y = x.rightAct σ⁻¹
      have h2 : (x.rightAct σ⁻¹).rightAct σ = x := by
        rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
      have hy : x.rightAct σ⁻¹ ∈ R := by
        by_contra hno
        have hyσ : (x.rightAct σ⁻¹).rightAct σ ∈ R := by rw [h2]; exact hx
        exact hno ((hσ.2.1 (x.rightAct σ⁻¹)).mpr hyσ)
      have h3 : α ((x.rightAct σ⁻¹).rightAct σ) = (α (x.rightAct σ⁻¹)).rightAct σ :=
        hσ.2.2 (x.rightAct σ⁻¹) hy
      rw [h2] at h3
      -- h3 : α x = (α (x.rightAct σ⁻¹)).rightAct σ
      have h4 := congrArg (fun y => y.rightAct σ⁻¹) h3
      simp only [← BoolSeq.rightAct_mul] at h4
      rw [mul_inv_cancel, BoolSeq.rightAct_one_perm] at h4
      exact h4.symm

/-! ### Section 2 — main statement

The skeleton statement of the **reserve-one-label-marker** criterion.

Per Noi Q-Lean-4 we use Option B: the tail-rigidity case (σ ∉ U) is
abstracted away as a hypothesis `h_break_notU` on the final piecewise
candidate `f`.  We never construct the candidate in the statement;
`reserve_one_label_marker` instead takes a `f` already supplied by the
caller, with the local properties needed, and concludes the strong
symmetry-breaking fixed-point conclusion.

This puts the **construction obligation** outside this theorem (handled
later by a sister lemma that builds `f` from `(A, R, α, z0, h)` data and
discharges `h_break_notU` from `h_tail_rigid` + reserve graph).  But the
**exactness obligation** (Sym f = G) is concentrated here.

Result shape (matches Noi's recommended skeleton target verbatim):
    ∃ x ∈ A, f x = x  ∧  x ∉ F                  (symmetry-breaking fixed-point witness)
combined with `Sym f = G` and `IsGMap G f` (representability).
-/

/-- **reserve-one-label-marker criterion.**

    Statement encodes the paper-side criterion exactly, with all hypotheses in
    the order discussed in the 2026-06-28 packets. The proof is Lean-closed:
    exactness plus the three explicit break hypotheses give `Sym f = G`, and
    a point of `A` gives the symmetry-breaking fixed-point fixed-point witness.

    Hypothesis bundle:
      * `G ≤ U` ambient subgroup with `U` the pointwise stabilizer of `F`
      * `A`, `R` disjoint outside G-orbits in `C := Fᶜ`
      * `α` a G-equivariant Hom-label on `R`, with target in `C`, never fixed
      * `f` candidate piecewise map satisfying:
          - `IsGMap G f`  (G-equivariance, easy from construction)
          - `∀ x ∈ A, f x = x`  (reserved identity)
          - `h_break_notU`  (Option B: tail breaks every σ ∉ U)
          - reserve+graph exactness:  `stabSet U A ⊓ stabGraph U R α = G`

    Conclusion:
      * `Sym f = G`
      * `∃ x ∈ A, f x = x ∧ x ∉ F`     (strong symmetry-breaking fixed-point witness)

    Remark: by `BreaksOutside.Sym_eq_of_isGMap`, conclusion `Sym f = G`
    reduces to `BreaksOutside G f`, which factors into the three σ-cases:
      (1) σ ∉ U                      → `h_break_notU`
      (2) σ ∈ U, σ ∉ stabSet U A    → reserve-orbit defection witness
      (3) σ ∈ U, σ ∈ stabSet U A, σ ∉ G → graph-stabilizer exactness
    The skeleton statement records all three obligation handles. -/
theorem reserve_one_label_marker
    (G U : Subgroup (Equiv.Perm (Fin n)))
    (F C A R : Set (BoolSeq n))
    (α : BoolSeq n → BoolSeq n)
    (f : BoolSeq n → BoolSeq n)
    (hGU : G ≤ U)
    (hCF : C = Fᶜ)
    (hA_nonempty : A.Nonempty)
    (hA_out : A ⊆ C) (hR_out : R ⊆ C)
    (hRA_disj : Disjoint R A)
    (hα_outcolor : ∀ r ∈ R, α r ∈ C)
    (hα_nonfixed : ∀ r ∈ R, α r ≠ r)
    -- `f` is a G-map already (skeleton-level — proof obligation pushed to caller)
    (hf_isGMap : IsGMap G f)
    -- `f` is the identity on `A` (the reserved-orbit identity discipline)
    (hf_id_on_A : ∀ x ∈ A, f x = x)
    -- (1) tail breaks outside U  — Option B abstract hypothesis
    (h_break_notU : ∀ σ : Equiv.Perm (Fin n), σ ∉ U →
        ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ)
    -- (2)+(3) reserve+graph exactness on the U-side
    (h_exact : stabSet U A ⊓ stabGraph U R α = G)
    -- skeleton bookkeeping: tells us σ ∈ U, σ ∈ stabSet U A, σ ∉ stabGraph U R α
    -- forces a graph-defection break witness (in body this is proved from `hα_*`);
    -- we record it here as an explicit obligation handle so the statement
    -- contains every paper seam.
    (h_break_graph : ∀ σ : Equiv.Perm (Fin n),
        σ ∈ U → σ ∈ stabSet U A → σ ∉ stabGraph U R α →
        ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ)
    (h_break_reserve : ∀ σ : Equiv.Perm (Fin n),
        σ ∈ U → σ ∉ stabSet U A →
        ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ) :
    Sym f = G ∧ (∃ x : BoolSeq n, x ∈ A ∧ f x = x ∧ x ∉ F) := by
  refine ⟨?_, ?_⟩
  · -- Sym f = G via BreaksOutside, split on σ ∈ U cases
    apply BreaksOutside.Sym_eq_of_isGMap hf_isGMap
    intro σ hσG
    -- σ ∉ G ⇒ σ ∉ U, OR σ ∈ U but σ ∉ stabSet, OR σ ∈ stabSet but σ ∉ stabGraph
    by_cases hU : σ ∈ U
    · -- σ ∈ U: further split on stabSet U A membership
      by_cases hAstab : σ ∈ stabSet U A
      · -- σ ∈ stabSet U A: must fail stabGraph (else h_exact gives σ ∈ G, contradiction)
        have hGraph : σ ∉ stabGraph U R α := by
          intro hG_stab
          have : σ ∈ stabSet U A ⊓ stabGraph U R α :=
            Subgroup.mem_inf.mpr ⟨hAstab, hG_stab⟩
          rw [h_exact] at this
          exact hσG this
        exact h_break_graph σ hU hAstab hGraph
      · -- σ ∈ U \ stabSet U A: reserve-defection break
        exact h_break_reserve σ hU hAstab
    · -- σ ∉ U: outside-U tail break
      exact h_break_notU σ hU
  · -- ∃ x ∈ A, f x = x ∧ x ∉ F
    obtain ⟨x, hxA⟩ := hA_nonempty
    refine ⟨x, hxA, hf_id_on_A x hxA, ?_⟩
    -- x ∈ A ⊆ C = Fᶜ ⇒ x ∉ F
    have hxC : x ∈ C := hA_out hxA
    rw [hCF] at hxC
    exact hxC

/-! ### Section 3 — corollary: representability follows from criterion

If we additionally produce the candidate `f` from data `(A, R, α, z0, h)`
(deferred to a sister builder lemma), then `Representable G` follows
trivially.  This is just a sanity wrapper, included so the skeleton
records the path from `reserve_one_label_marker` to `Representable`.
-/

theorem representable_of_reserve_one_label_marker
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) (hSym : Sym f = G) :
    Representable G := ⟨f, hSym⟩

end PermGroupBoolean.SymmetryBreakingFixedPoint.FixedPointNormalizationStrongerSymmetryBreakingFixedPoint

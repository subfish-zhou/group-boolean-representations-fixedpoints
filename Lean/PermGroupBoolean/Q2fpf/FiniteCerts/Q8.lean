/-
# Q2fpf/FiniteCerts/Q8.lean — Layer 4: `Q8` HomPairCert (W14)

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W14 (per noi audit `2026-07-02-noi-audit-yachiyo-q2fpf-W13-q8.md`
§3-§4: classify Q8 as right-translation subgroup, then table-driven fields).

## W14 architecture

Following noi §3-§4 audit:

1. **Classification** (`mem_Q8_iff_exists_q8Right`): `g ∈ Q8 ↔ ∃ a, g = q8Right a`
   via closure minimality argument.
2. **W14a fields**: `Q8_wellDefined`, `Q8_fpf`, `Q8_active` — table-driven
   after `obtain ⟨a, rfl⟩` on `g : Q8`.
3. **W14b `Q8_graphStab_exact`**: 8-source-translate upper bound.
4. **W14c packaging**: `Q8_homPairCert : HomPairCert Q8`, `Q8_recoverable`.

## Discipline (per noi 方案 A, C5/Q8Setup lessons)

Table-driven proofs only. `fin_cases <;> decide` closes 8×8 or 8×8×8
goals. No `ring` / `abel` on Fin. No abstract quaternion theory.
-/

import PermGroupBoolean.Q2fpf.FiniteCerts.Q8Setup

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-! ## Section CL — Q8 = right-translation subgroup (noi §3) -/

/-- The set of all right-translations by `Q8` elements. -/
def Q8RightSet : Set (Equiv.Perm (Fin 8)) := {σ | ∃ a : Fin 8, σ = q8Right a}

/-- `Q8RightSet` as a subgroup. Identity is `q8Right 0`; multiplication uses
`q8Right_mul` (anti-hom, but `q8Mul` closes on `Fin 8`); inverse is
`q8Right (q8Inv a)`. -/
def Q8RightSubgroup : Subgroup (Equiv.Perm (Fin 8)) where
  carrier := Q8RightSet
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨q8Mul b a, q8Right_mul a b⟩
  one_mem' := ⟨0, q8Right_zero_eq_one.symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨q8Inv a, ?_⟩
    -- Need: (q8Right a)⁻¹ = q8Right (q8Inv a).
    -- Both are permutations; check apply.
    apply Equiv.Perm.ext
    intro x
    simp only [q8Right_inv_apply, q8Right_apply]

/-- `q8Right a ∈ Q8RightSubgroup`. -/
theorem q8Right_mem_Q8RightSubgroup (a : Fin 8) :
    q8Right a ∈ Q8RightSubgroup :=
  ⟨a, rfl⟩

/-- **Closure minimality**: `Q8 ≤ Q8RightSubgroup`. -/
theorem Q8_le_Q8RightSubgroup : Q8 ≤ Q8RightSubgroup := by
  apply Subgroup.closure_le _ |>.mpr
  intro σ hσ
  rcases hσ with hσ | hσ
  · rw [hσ]; exact q8Right_mem_Q8RightSubgroup 2
  · simp only [Set.mem_singleton_iff] at hσ
    rw [hσ]; exact q8Right_mem_Q8RightSubgroup 4

/-- **Classification lemma** (noi §3): `g ∈ Q8 ↔ ∃ a : Fin 8, g = q8Right a`. -/
theorem mem_Q8_iff_exists_q8Right (g : Equiv.Perm (Fin 8)) :
    g ∈ Q8 ↔ ∃ a : Fin 8, g = q8Right a := by
  constructor
  · intro hg
    exact Q8_le_Q8RightSubgroup hg
  · rintro ⟨a, rfl⟩
    exact q8Right_mem_Q8 a

/-- **Forward extraction** (used in field proofs): from `g : Q8`, extract
`a : Fin 8` with `g = q8Right a`. -/
theorem Q8_exists_q8Right (g : Q8) :
    ∃ a : Fin 8, (g : Equiv.Perm (Fin 8)) = q8Right a :=
  (mem_Q8_iff_exists_q8Right (g : Equiv.Perm (Fin 8))).mp g.property

/-! ## Section IN — inverses of `q8Right a` on the source/target points -/

/-- `(q8Right a)⁻¹ 0 = q8Inv a`. (Right-inverse translation applied to identity;
`q8Mul 0 x = x` by defeq from the pattern-match.) -/
theorem q8Right_inv_apply_zero (a : Fin 8) :
    (q8Right a)⁻¹ 0 = q8Inv a := rfl

/-- `(q8Right a)⁻¹ 2 = q8Mul 2 (q8Inv a)`. -/
theorem q8Right_inv_apply_two (a : Fin 8) :
    (q8Right a)⁻¹ 2 = q8Mul 2 (q8Inv a) := rfl

/-- `(q8Right a)⁻¹ 4 = q8Mul 4 (q8Inv a)`. -/
theorem q8Right_inv_apply_four (a : Fin 8) :
    (q8Right a)⁻¹ 4 = q8Mul 4 (q8Inv a) := rfl

/-! ## Section WD — Q8 wellDefined -/

/-- **Q8_wellDefined**: table-drive via classification. -/
theorem Q8_wellDefined :
    ∀ g h : Q8, (q8A).rightAct (g : Equiv.Perm (Fin 8))
              = (q8A).rightAct (h : Equiv.Perm (Fin 8))
              → (q8B).rightAct (g : Equiv.Perm (Fin 8))
              = (q8B).rightAct (h : Equiv.Perm (Fin 8)) := by
  intro g h heq
  obtain ⟨a, ha⟩ := Q8_exists_q8Right g
  obtain ⟨b, hb⟩ := Q8_exists_q8Right h
  rw [ha, hb] at heq ⊢
  -- Rewrite via rightAct_doubleton.
  show (doubleton 0 4).rightAct (q8Right a) = (doubleton 0 4).rightAct (q8Right b)
  rw [rightAct_doubleton, rightAct_doubleton]
  -- Similar for heq.
  have heq' : (doubleton 0 2).rightAct (q8Right a)
            = (doubleton 0 2).rightAct (q8Right b) := heq
  rw [rightAct_doubleton, rightAct_doubleton] at heq'
  rw [q8Right_inv_apply_zero, q8Right_inv_apply_zero,
      q8Right_inv_apply_two, q8Right_inv_apply_two] at heq'
  rw [q8Right_inv_apply_zero, q8Right_inv_apply_zero,
      q8Right_inv_apply_four, q8Right_inv_apply_four]
  -- Now equations are on concrete Fin 8 values determined by a, b.
  -- 8×8 = 64 case table.
  revert heq'
  fin_cases a <;> fin_cases b <;> decide

/-! ## Section FPF — Q8 fpf -/

/-- **Q8_fpf**: `q8A^g ≠ q8B^g` for every `g ∈ Q8`. -/
theorem Q8_fpf :
    ∀ g : Q8, (q8A).rightAct (g : Equiv.Perm (Fin 8))
            ≠ (q8B).rightAct (g : Equiv.Perm (Fin 8)) := by
  intro g heq
  obtain ⟨a, ha⟩ := Q8_exists_q8Right g
  rw [ha] at heq
  -- Reshape heq to concrete doubletons.
  have heq' : (doubleton 0 2).rightAct (q8Right a)
            = (doubleton 0 4).rightAct (q8Right a) := heq
  rw [rightAct_doubleton, rightAct_doubleton] at heq'
  rw [q8Right_inv_apply_zero, q8Right_inv_apply_two, q8Right_inv_apply_four] at heq'
  -- doubleton (q8Inv a) (q8Mul 2 (q8Inv a)) = doubleton (q8Inv a) (q8Mul 4 (q8Inv a))
  -- Case on a; table check contradiction.
  revert heq'
  fin_cases a <;> decide

/-! ## Section AC — Q8 active -/

/-- Prep: `q8B ∉ fullyFixed Q8`. Use `q8Right 2` (= right by `i`) as mover;
`q8B.rightAct (q8Right 2) = doubleton (q8Right 2)⁻¹ 0 (q8Right 2)⁻¹ 4
= doubleton 3 7 ≠ doubleton 0 4 = q8B`. -/
theorem q8B_not_fullyFixed : q8B ∉ fullyFixed Q8 := by
  intro hFix
  have h := hFix (q8Right 2) q8Right_i_mem_Q8
  -- h : q8B.rightAct (q8Right 2) = q8B
  have h' : (doubleton 0 4).rightAct (q8Right 2) = doubleton 0 4 := h
  rw [rightAct_doubleton] at h'
  rw [q8Right_inv_apply_zero, q8Right_inv_apply_four] at h'
  -- h' : doubleton (q8Inv 2) (q8Mul 4 (q8Inv 2)) = doubleton 0 4
  -- q8Inv 2 = 3, q8Mul 4 3 = 7, so LHS = doubleton 3 7 ≠ doubleton 0 4.
  revert h'; decide

/-- **Q8_active**: for every translate, `q8B.rightAct g ∉ fullyFixed Q8`.

Strategy: `q8B.rightAct g` is in the `Q8`-orbit of `q8B` (via `g ∈ Q8`).
`fullyFixed Q8` is `Q8`-invariant. So `q8B.rightAct g ∈ fullyFixed Q8`
would imply `q8B ∈ fullyFixed Q8` (apply `g⁻¹`), contradicting `q8B_not_fullyFixed`. -/
theorem Q8_active :
    ∀ g : Q8, (q8B).rightAct (g : Equiv.Perm (Fin 8)) ∉ fullyFixed Q8 := by
  intro g hFix
  apply q8B_not_fullyFixed
  intro g' hg'
  -- Get: q8B.rightAct g' = q8B.
  -- Use: (q8B.rightAct g).rightAct (g⁻¹ * g' * g) = q8B.rightAct g
  --   iff q8B.rightAct (g' * g * g⁻¹) = q8B, but that's not immediate.
  -- Simpler: q8B = (q8B.rightAct g).rightAct g⁻¹ (rightAct is an action).
  --   q8B.rightAct g' = (q8B.rightAct g).rightAct (g⁻¹ * g' * g).rightAct⁻¹... too complex.
  -- Direct approach: apply hFix at (g⁻¹ * g' * g), which is in Q8 (conjugate).
  -- Wait: fullyFixed means: for every h ∈ Q8, x.rightAct h = x.
  -- hFix : ∀ h ∈ Q8, (q8B.rightAct g).rightAct h = q8B.rightAct g.
  -- Want: q8B.rightAct g' = q8B.
  -- Note: q8B = (q8B.rightAct g).rightAct g⁻¹ (via rightAct action law).
  -- Also: q8B.rightAct g' = ((q8B.rightAct g).rightAct g⁻¹).rightAct g' = (q8B.rightAct g).rightAct (g⁻¹ * g').
  -- To land on `q8B` on the LHS after action g', we need to show LHS = q8B.
  -- Explicit: let h := g⁻¹ * g' * g ∈ Q8. Then hFix h says (q8B.rightAct g).rightAct h = q8B.rightAct g.
  -- Compute: (q8B.rightAct g).rightAct (g⁻¹ * g' * g) = q8B.rightAct (g * (g⁻¹ * g' * g)) = q8B.rightAct (g' * g).
  -- (using BoolSeq.rightAct_mul with the right order.)
  -- So we get q8B.rightAct (g' * g) = q8B.rightAct g.
  -- Then multiply both sides by g⁻¹: q8B.rightAct g' = q8B.
  have hInv : (g : Equiv.Perm (Fin 8))⁻¹ ∈ Q8 := Q8.inv_mem g.property
  set g_val : Equiv.Perm (Fin 8) := (g : Equiv.Perm (Fin 8))
  set g'_val : Equiv.Perm (Fin 8) := g'
  -- Conjugate: h := g⁻¹ * g' * g ∈ Q8.
  have hConj : g_val⁻¹ * g'_val * g_val ∈ Q8 := by
    exact Q8.mul_mem (Q8.mul_mem hInv hg') g.property
  have hStep := hFix (g_val⁻¹ * g'_val * g_val) hConj
  -- (q8B.rightAct g).rightAct (g⁻¹ * g' * g) = q8B.rightAct g
  rw [← BoolSeq.rightAct_mul] at hStep
  -- q8B.rightAct (g * (g⁻¹ * g' * g)) = q8B.rightAct g
  have hSimp : g_val * (g_val⁻¹ * g'_val * g_val) = g'_val * g_val := by
    group
  rw [hSimp] at hStep
  -- q8B.rightAct (g' * g) = q8B.rightAct g.
  -- Apply rightAct g⁻¹ on both sides.
  have := congrArg (fun x : BoolSeq 8 => x.rightAct g_val⁻¹) hStep
  simp only [← BoolSeq.rightAct_mul] at this
  rw [mul_assoc, mul_inv_cancel, mul_one] at this
  -- this : q8B.rightAct g' = q8B.rightAct (g * g⁻¹) = q8B.rightAct 1 = q8B.
  simp only [mul_inv_cancel, BoolSeq.rightAct_one_perm] at this
  exact this

/-! ## Section GE — Q8 graphStab_exact (W14b) -/

/-- **Q8 orbit graph** — the ordered orbital graph on the pair `(q8A, q8B)`. -/
abbrev q8Graph : Set (BoolSeq 8 × BoolSeq 8) := orbitPairGraph Q8 q8A q8B

/-- **Lower bound**: `Q8 ≤ graphStabIn (outsideStab Q8) q8Graph`
(standard orbit argument: `g ∈ Q8` preserves any `Q8`-orbit graph). -/
theorem Q8_le_graphStabIn :
    Q8 ≤ graphStabIn (outsideStab Q8) q8Graph := by
  intro g hg
  refine ⟨le_outsideStab Q8 hg, ?_, ?_⟩
  · intro p ⟨g', hg'p⟩
    refine ⟨g' * ⟨g, hg⟩, ?_⟩
    rw [hg'p]
    apply Prod.ext
    · show (q8A.rightAct (g' : Equiv.Perm (Fin 8))).rightAct g =
           q8A.rightAct ((g' * ⟨g, hg⟩ : Q8) : Equiv.Perm (Fin 8))
      rw [← BoolSeq.rightAct_mul]
      rfl
    · show (q8B.rightAct (g' : Equiv.Perm (Fin 8))).rightAct g =
           q8B.rightAct ((g' * ⟨g, hg⟩ : Q8) : Equiv.Perm (Fin 8))
      rw [← BoolSeq.rightAct_mul]
      rfl
  · intro p ⟨g', hg'p⟩
    have hginv : g⁻¹ ∈ Q8 := Q8.inv_mem hg
    refine ⟨g' * ⟨g⁻¹, hginv⟩, ?_⟩
    rw [hg'p]
    apply Prod.ext
    · show (q8A.rightAct (g' : Equiv.Perm (Fin 8))).rightAct g⁻¹ =
           q8A.rightAct ((g' * ⟨g⁻¹, hginv⟩ : Q8) : Equiv.Perm (Fin 8))
      rw [← BoolSeq.rightAct_mul]
      rfl
    · show (q8B.rightAct (g' : Equiv.Perm (Fin 8))).rightAct g⁻¹ =
           q8B.rightAct ((g' * ⟨g⁻¹, hginv⟩ : Q8) : Equiv.Perm (Fin 8))
      rw [← BoolSeq.rightAct_mul]
      rfl

/-! ## Section UB — Upper bound key lemma (W14b partial)

The **key mathematical observation** for Q8 upper bound:
if `σ` preserves `q8Graph` (base edge), then extracting `a` from the base
edge preservation `(q8A.rightAct σ, q8B.rightAct σ) = (q8A.rightAct (q8Right a),
q8B.rightAct (q8Right a))` forces **σ 0 = a** (hence σ⁻¹ 0 = q8Inv a).

The argument: `{σ⁻¹ 0, σ⁻¹ 2} = {q8Inv a, q8Mul 2 (q8Inv a)}` and
`{σ⁻¹ 0, σ⁻¹ 4} = {q8Inv a, q8Mul 4 (q8Inv a)}` share only `q8Inv a`, so
σ⁻¹ 0 = q8Inv a.

Below is a **first step** of this argument; full upper bound requires
extending to all 8 points using other edges. -/

/-- **σ 0 extraction**: if `σ` preserves the base edge equations, then σ⁻¹ 0
equals `q8Inv a` (the "hub" of the target translate). -/
theorem sigma_inv_zero_of_base_edge_preservation
    (σ : Equiv.Perm (Fin 8)) (a : Fin 8)
    (hA : q8A.rightAct σ = q8A.rightAct (q8Right a))
    (hB : q8B.rightAct σ = q8B.rightAct (q8Right a)) :
    σ⁻¹ 0 = q8Inv a := by
  rw [show q8A = doubleton 0 2 from rfl, rightAct_doubleton, rightAct_doubleton,
      q8Right_inv_apply_zero, q8Right_inv_apply_two] at hA
  rw [show q8B = doubleton 0 4 from rfl, rightAct_doubleton, rightAct_doubleton,
      q8Right_inv_apply_zero, q8Right_inv_apply_four] at hB
  -- hA : doubleton (σ⁻¹ 0) (σ⁻¹ 2) = doubleton (q8Inv a) (q8Mul 2 (q8Inv a))
  -- hB : doubleton (σ⁻¹ 0) (σ⁻¹ 4) = doubleton (q8Inv a) (q8Mul 4 (q8Inv a))
  -- Value at q8Inv a: LHS gives true, RHS gives true. So σ⁻¹ 0 = q8Inv a ∨ σ⁻¹ 2 = q8Inv a.
  have hA_at : doubleton (σ⁻¹ 0) (σ⁻¹ 2) (q8Inv a)
             = doubleton (q8Inv a) (q8Mul 2 (q8Inv a)) (q8Inv a) := by rw [hA]
  have hB_at : doubleton (σ⁻¹ 0) (σ⁻¹ 4) (q8Inv a)
             = doubleton (q8Inv a) (q8Mul 4 (q8Inv a)) (q8Inv a) := by rw [hB]
  -- RHSs = true.
  have hA_rhs_eq : doubleton (q8Inv a) (q8Mul 2 (q8Inv a)) (q8Inv a) = true := by
    simp [doubleton_apply]
  have hB_rhs_eq : doubleton (q8Inv a) (q8Mul 4 (q8Inv a)) (q8Inv a) = true := by
    simp [doubleton_apply]
  rw [hA_rhs_eq] at hA_at
  rw [hB_rhs_eq] at hB_at
  simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at hA_at hB_at
  -- hA_at : q8Inv a = σ⁻¹ 0 ∨ q8Inv a = σ⁻¹ 2
  -- hB_at : q8Inv a = σ⁻¹ 0 ∨ q8Inv a = σ⁻¹ 4
  -- If q8Inv a = σ⁻¹ 0 in either, done.
  -- Otherwise: q8Inv a = σ⁻¹ 2 AND q8Inv a = σ⁻¹ 4 → σ⁻¹ 2 = σ⁻¹ 4 → 2 = 4, contradiction.
  rcases hA_at with h1 | h2
  · exact h1.symm
  · rcases hB_at with h3 | h4
    · exact h3.symm
    · exfalso
      have : σ⁻¹ 2 = σ⁻¹ 4 := by rw [← h2, ← h4]
      have : (2 : Fin 8) = 4 := σ⁻¹.injective this
      exact absurd this (by decide)

/-- **σ 2 extraction**: given hA and σ⁻¹ 0 = q8Inv a, σ⁻¹ 2 = q8Mul 2 (q8Inv a). -/
theorem sigma_inv_two_of_base_edge_preservation
    (σ : Equiv.Perm (Fin 8)) (a : Fin 8)
    (hA : q8A.rightAct σ = q8A.rightAct (q8Right a))
    (hInv0 : σ⁻¹ 0 = q8Inv a) :
    σ⁻¹ 2 = q8Mul 2 (q8Inv a) := by
  rw [show q8A = doubleton 0 2 from rfl, rightAct_doubleton, rightAct_doubleton,
      q8Right_inv_apply_zero, q8Right_inv_apply_two] at hA
  -- hA : doubleton (σ⁻¹ 0) (σ⁻¹ 2) = doubleton (q8Inv a) (q8Mul 2 (q8Inv a))
  -- Substituting σ⁻¹ 0 = q8Inv a, sides at q8Mul 2 (q8Inv a) both give true iff... reason:
  -- LHS at q8Mul 2 (q8Inv a): decide (= σ⁻¹ 0) ∨ decide (= σ⁻¹ 2).
  --   decide (q8Mul 2 (q8Inv a) = σ⁻¹ 0) = decide (q8Mul 2 (q8Inv a) = q8Inv a) = false (since q8Mul 2 x = x false).
  --   So needs decide (q8Mul 2 (q8Inv a) = σ⁻¹ 2) = true.
  rw [hInv0] at hA
  have hAt : doubleton (q8Inv a) (σ⁻¹ 2) (q8Mul 2 (q8Inv a))
           = doubleton (q8Inv a) (q8Mul 2 (q8Inv a)) (q8Mul 2 (q8Inv a)) := by rw [hA]
  have hRhs : doubleton (q8Inv a) (q8Mul 2 (q8Inv a)) (q8Mul 2 (q8Inv a)) = true := by
    simp [doubleton_apply]
  rw [hRhs] at hAt
  simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at hAt
  rcases hAt with h1 | h2
  · -- q8Mul 2 (q8Inv a) = q8Inv a → false by table.
    exfalso; revert h1; fin_cases a <;> decide
  · exact h2.symm

/-- **σ 4 extraction**: given hB and σ⁻¹ 0 = q8Inv a, σ⁻¹ 4 = q8Mul 4 (q8Inv a). -/
theorem sigma_inv_four_of_base_edge_preservation
    (σ : Equiv.Perm (Fin 8)) (a : Fin 8)
    (hB : q8B.rightAct σ = q8B.rightAct (q8Right a))
    (hInv0 : σ⁻¹ 0 = q8Inv a) :
    σ⁻¹ 4 = q8Mul 4 (q8Inv a) := by
  rw [show q8B = doubleton 0 4 from rfl, rightAct_doubleton, rightAct_doubleton,
      q8Right_inv_apply_zero, q8Right_inv_apply_four] at hB
  rw [hInv0] at hB
  have hAt : doubleton (q8Inv a) (σ⁻¹ 4) (q8Mul 4 (q8Inv a))
           = doubleton (q8Inv a) (q8Mul 4 (q8Inv a)) (q8Mul 4 (q8Inv a)) := by rw [hB]
  have hRhs : doubleton (q8Inv a) (q8Mul 4 (q8Inv a)) (q8Mul 4 (q8Inv a)) = true := by
    simp [doubleton_apply]
  rw [hRhs] at hAt
  simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at hAt
  rcases hAt with h1 | h2
  · exfalso; revert h1; fin_cases a <;> decide
  · exact h2.symm

/-! ## Section EX — Extending σ⁻¹ to remaining points via edge_2 and edge_3 (W14b)

Following the mathematical argument in the section header, we now leverage
`τ := σ * (q8Right a)⁻¹` which fixes {0,2,4} pointwise. Edge preservation of
edges a=2 and a=3 then pins down τ on {1, 3, 6, 7}, and bijectivity gives
τ 5 = 5. -/

/-- **σ⁻¹ agrees with (q8Right a)⁻¹ on hub**: σ⁻¹ 0 = q8Inv a AND σ⁻¹ 2 = q8Mul 2 (q8Inv a)
AND σ⁻¹ 4 = q8Mul 4 (q8Inv a).  Consequence: σ * (q8Right a)⁻¹ fixes {0, 2, 4}. -/
theorem sigma_inv_hub_of_base
    (σ : Equiv.Perm (Fin 8)) (a : Fin 8)
    (hA : q8A.rightAct σ = q8A.rightAct (q8Right a))
    (hB : q8B.rightAct σ = q8B.rightAct (q8Right a)) :
    σ⁻¹ 0 = q8Inv a ∧ σ⁻¹ 2 = q8Mul 2 (q8Inv a) ∧ σ⁻¹ 4 = q8Mul 4 (q8Inv a) := by
  have h0 : σ⁻¹ 0 = q8Inv a := sigma_inv_zero_of_base_edge_preservation σ a hA hB
  refine ⟨h0, ?_, ?_⟩
  · exact sigma_inv_two_of_base_edge_preservation σ a hA h0
  · exact sigma_inv_four_of_base_edge_preservation σ a hB h0

/-- Edge_a = 2 in `q8Graph`: source `doubleton 0 3`, target `doubleton 3 6`.
Derived from `q8Inv 2 = 3, q8Mul 2 3 = 0, q8Mul 4 3 = 6`. -/
theorem edge2_mem_q8Graph : (doubleton 0 3, doubleton 3 6) ∈ q8Graph := by
  refine ⟨⟨q8Right 2, q8Right_mem_Q8 2⟩, ?_⟩
  show (doubleton 0 3, doubleton 3 6) = (q8A.rightAct (q8Right 2), q8B.rightAct (q8Right 2))
  rw [show q8A = doubleton 0 2 from rfl, show q8B = doubleton 0 4 from rfl,
      rightAct_doubleton, rightAct_doubleton,
      q8Right_inv_apply_zero, q8Right_inv_apply_two, q8Right_inv_apply_four]
  decide

/-- Edge_a = 3 in `q8Graph`: source `doubleton 2 1`, target `doubleton 2 7`.
Derived from `q8Inv 3 = 2, q8Mul 2 2 = 1, q8Mul 4 2 = 7`. -/
theorem edge3_mem_q8Graph : (doubleton 2 1, doubleton 2 7) ∈ q8Graph := by
  refine ⟨⟨q8Right 3, q8Right_mem_Q8 3⟩, ?_⟩
  show (doubleton 2 1, doubleton 2 7) = (q8A.rightAct (q8Right 3), q8B.rightAct (q8Right 3))
  rw [show q8A = doubleton 0 2 from rfl, show q8B = doubleton 0 4 from rfl,
      rightAct_doubleton, rightAct_doubleton,
      q8Right_inv_apply_zero, q8Right_inv_apply_two, q8Right_inv_apply_four]
  decide

/-- **Extension via edge_3**: if `τ` fixes hub {0, 2, 4} pointwise AND `τ` preserves
`q8Graph`, then `τ⁻¹ 1 = 1` and `τ⁻¹ 7 = 7`. -/
theorem tau_inv_one_seven_of_hub_and_preserves
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise q8Graph τ)
    (hInv0 : τ⁻¹ 0 = 0) (hInv2 : τ⁻¹ 2 = 2) (hInv4 : τ⁻¹ 4 = 4) :
    τ⁻¹ 1 = 1 ∧ τ⁻¹ 7 = 7 := by
  -- τ preserves edge_3: (doubleton (τ⁻¹ 2) (τ⁻¹ 1), doubleton (τ⁻¹ 2) (τ⁻¹ 7)) ∈ q8Graph.
  have hEdge3 := hτ (doubleton 2 1, doubleton 2 7) edge3_mem_q8Graph
  simp only [rightAct_doubleton] at hEdge3
  rw [hInv2] at hEdge3
  -- (doubleton 2 (τ⁻¹ 1), doubleton 2 (τ⁻¹ 7)) ∈ q8Graph.
  obtain ⟨h_g, h_g_eq⟩ := hEdge3
  obtain ⟨b, h_g_b⟩ := Q8_exists_q8Right h_g
  rw [h_g_b] at h_g_eq
  rw [show q8A = doubleton 0 2 from rfl, show q8B = doubleton 0 4 from rfl,
      rightAct_doubleton, rightAct_doubleton,
      q8Right_inv_apply_zero, q8Right_inv_apply_two, q8Right_inv_apply_four] at h_g_eq
  -- h_g_eq: (doubleton 2 (τ⁻¹ 1), doubleton 2 (τ⁻¹ 7))
  --       = (doubleton (q8Inv b) (q8Mul 2 (q8Inv b)),
  --          doubleton (q8Inv b) (q8Mul 4 (q8Inv b)))
  have hSrc : doubleton 2 (τ⁻¹ 1) = doubleton (q8Inv b) (q8Mul 2 (q8Inv b)) :=
    (Prod.mk.injEq _ _ _ _).mp h_g_eq |>.1
  have hTgt : doubleton 2 (τ⁻¹ 7) = doubleton (q8Inv b) (q8Mul 4 (q8Inv b)) :=
    (Prod.mk.injEq _ _ _ _).mp h_g_eq |>.2
  -- Value at 2: LHS_src (2) = true, so RHS_src (2) = true, so q8Inv b = 2 ∨ q8Mul 2 (q8Inv b) = 2.
  -- Similarly at 0: LHS_src (0) = decide (0=2)||decide(0=τ⁻¹ 1). If τ⁻¹ 1 = 0 = τ⁻¹ 0, contradiction.
  -- So τ⁻¹ 1 ≠ 0. Similarly τ⁻¹ 1 ≠ 2, τ⁻¹ 1 ≠ 4.
  have hInv1_ne_0 : τ⁻¹ 1 ≠ 0 := fun h => by
    have h_inj : τ⁻¹ 1 = τ⁻¹ 0 := h.trans hInv0.symm
    exact absurd (τ⁻¹.injective h_inj) (by decide)
  have hInv1_ne_2 : τ⁻¹ 1 ≠ 2 := fun h => by
    have h_inj : τ⁻¹ 1 = τ⁻¹ 2 := h.trans hInv2.symm
    exact absurd (τ⁻¹.injective h_inj) (by decide)
  have hInv1_ne_4 : τ⁻¹ 1 ≠ 4 := fun h => by
    have h_inj : τ⁻¹ 1 = τ⁻¹ 4 := h.trans hInv4.symm
    exact absurd (τ⁻¹.injective h_inj) (by decide)
  have hInv7_ne_0 : τ⁻¹ 7 ≠ 0 := fun h => by
    have h_inj : τ⁻¹ 7 = τ⁻¹ 0 := h.trans hInv0.symm
    exact absurd (τ⁻¹.injective h_inj) (by decide)
  have hInv7_ne_2 : τ⁻¹ 7 ≠ 2 := fun h => by
    have h_inj : τ⁻¹ 7 = τ⁻¹ 2 := h.trans hInv2.symm
    exact absurd (τ⁻¹.injective h_inj) (by decide)
  have hInv7_ne_4 : τ⁻¹ 7 ≠ 4 := fun h => by
    have h_inj : τ⁻¹ 7 = τ⁻¹ 4 := h.trans hInv4.symm
    exact absurd (τ⁻¹.injective h_inj) (by decide)
  -- Now case on b to force τ⁻¹ 1 = 1 and τ⁻¹ 7 = 7.
  -- For each b, hSrc and hTgt determine possible values, then use ne constraints.
  fin_cases b
  all_goals (
    -- Try to derive τ⁻¹ 1 = 1 and τ⁻¹ 7 = 7 from the concrete b case.
    first
    | (
        -- b = 3: expected valid case; direct extraction.
        refine ⟨?_, ?_⟩
        · -- doubleton 2 (τ⁻¹ 1) = doubleton 2 1
          have h_src_1 : doubleton 2 (τ⁻¹ 1) 1 = true := by rw [hSrc]; decide
          simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at h_src_1
          rcases h_src_1 with h | h
          · exact absurd h (by decide)
          · exact h.symm
        · have h_tgt_7 : doubleton 2 (τ⁻¹ 7) 7 = true := by rw [hTgt]; decide
          simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at h_tgt_7
          rcases h_tgt_7 with h | h
          · exact absurd h (by decide)
          · exact h.symm)
    | (
        -- Other cases: hSrc says τ⁻¹ 1 ∈ some set; use ne constraints to contradict.
        exfalso
        -- Every non-b=3 case has one of {q8Inv b, q8Mul 2 (q8Inv b)} = 0, 2, 4 or similar,
        -- forcing τ⁻¹ 1 ∈ {0, 2, 4} which contradicts.
        -- Extract at some suitable index j from hSrc = 0, then combine with hInv?_ne_?.
        -- The specific j to test depends on b; use case split with decide.
        revert hSrc hTgt
        simp only [q8Inv, q8Mul]
        intro hSrc hTgt
        -- hSrc: doubleton 2 (τ⁻¹ 1) = doubleton <c1> <c2> where {c1, c2} ≠ {2, 1}.
        -- One of c1, c2 is in {0, 2, 4} \ {2} = {0, 4}. So τ⁻¹ 1 ∈ {c1, c2} ⊆ hub, contradiction.
        -- We look at doubleton (τ⁻¹ 1) at values 0, 2, 4.
        -- Extract at concrete indices to force τ⁻¹ 1 = one of {0, 2, 4}.
        first
        | (
            -- Case: RHS doesn't contain 2, but LHS at 2 = true. Direct contradiction.
            have h_src_2 : doubleton 2 (τ⁻¹ 1) 2 = true := by simp [doubleton_apply]
            rw [hSrc] at h_src_2
            revert h_src_2
            decide)
        | (
            -- Case: doubleton 2 (τ⁻¹ 1) = doubleton _ 0 → τ⁻¹ 1 = 0 or 2.
            have h_src_0 : doubleton 2 (τ⁻¹ 1) 0 = true := by rw [hSrc]; decide
            simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at h_src_0
            rcases h_src_0 with h | h
            · exact absurd h (by decide)
            · exact hInv1_ne_0 h.symm)
        | (
            have h_src_4 : doubleton 2 (τ⁻¹ 1) 4 = true := by rw [hSrc]; decide
            simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at h_src_4
            rcases h_src_4 with h | h
            · exact absurd h (by decide)
            · exact hInv1_ne_4 h.symm)))

/-- **Extension via edge_2**: if `τ` fixes hub {0, 2, 4} pointwise AND `τ` preserves
`q8Graph`, then `τ⁻¹ 3 = 3` and `τ⁻¹ 6 = 6`. -/
theorem tau_inv_three_six_of_hub_and_preserves
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise q8Graph τ)
    (hInv0 : τ⁻¹ 0 = 0) (hInv2 : τ⁻¹ 2 = 2) (hInv4 : τ⁻¹ 4 = 4) :
    τ⁻¹ 3 = 3 ∧ τ⁻¹ 6 = 6 := by
  have hEdge2 := hτ (doubleton 0 3, doubleton 3 6) edge2_mem_q8Graph
  simp only [rightAct_doubleton] at hEdge2
  rw [hInv0] at hEdge2
  obtain ⟨h_g, h_g_eq⟩ := hEdge2
  obtain ⟨b, h_g_b⟩ := Q8_exists_q8Right h_g
  rw [h_g_b] at h_g_eq
  rw [show q8A = doubleton 0 2 from rfl, show q8B = doubleton 0 4 from rfl,
      rightAct_doubleton, rightAct_doubleton,
      q8Right_inv_apply_zero, q8Right_inv_apply_two, q8Right_inv_apply_four] at h_g_eq
  have hSrc : doubleton 0 (τ⁻¹ 3) = doubleton (q8Inv b) (q8Mul 2 (q8Inv b)) :=
    (Prod.mk.injEq _ _ _ _).mp h_g_eq |>.1
  have hTgt : doubleton (τ⁻¹ 3) (τ⁻¹ 6) = doubleton (q8Inv b) (q8Mul 4 (q8Inv b)) :=
    (Prod.mk.injEq _ _ _ _).mp h_g_eq |>.2
  have hInv3_ne_0 : τ⁻¹ 3 ≠ 0 := fun h => by
    have h_inj : τ⁻¹ 3 = τ⁻¹ 0 := h.trans hInv0.symm
    exact absurd (τ⁻¹.injective h_inj) (by decide)
  have hInv3_ne_2 : τ⁻¹ 3 ≠ 2 := fun h => by
    have h_inj : τ⁻¹ 3 = τ⁻¹ 2 := h.trans hInv2.symm
    exact absurd (τ⁻¹.injective h_inj) (by decide)
  have hInv3_ne_4 : τ⁻¹ 3 ≠ 4 := fun h => by
    have h_inj : τ⁻¹ 3 = τ⁻¹ 4 := h.trans hInv4.symm
    exact absurd (τ⁻¹.injective h_inj) (by decide)
  fin_cases b
  all_goals (
    first
    | (
        -- b = 2: doubleton 0 (τ⁻¹ 3) = doubleton 0 3 valid case.
        refine ⟨?_, ?_⟩
        · have h_src_3 : doubleton 0 (τ⁻¹ 3) 3 = true := by rw [hSrc]; decide
          simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at h_src_3
          rcases h_src_3 with h | h
          · exact absurd h (by decide)
          · exact h.symm
        · have hInv3_eq : τ⁻¹ 3 = 3 := by
            have h_src_3 : doubleton 0 (τ⁻¹ 3) 3 = true := by rw [hSrc]; decide
            simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at h_src_3
            rcases h_src_3 with h | h
            · exact absurd h (by decide)
            · exact h.symm
          -- hTgt : doubleton 3 (τ⁻¹ 6) = doubleton 3 6
          rw [hInv3_eq] at hTgt
          have h_tgt_6 : doubleton 3 (τ⁻¹ 6) 6 = true := by rw [hTgt]; decide
          simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at h_tgt_6
          rcases h_tgt_6 with h | h
          · exact absurd h (by decide)
          · exact h.symm)
    | (
        exfalso
        revert hSrc hTgt
        simp only [q8Inv, q8Mul]
        intro hSrc hTgt
        first
        | (
            -- RHS doesn't contain 0 → contradict at 0.
            have h_src_0 : doubleton 0 (τ⁻¹ 3) 0 = true := by simp [doubleton_apply]
            rw [hSrc] at h_src_0
            revert h_src_0; decide)
        | (
            -- doubleton 0 (τ⁻¹ 3) has value at 2 = decide (2 = τ⁻¹ 3). So τ⁻¹ 3 = 2 (contradicting).
            have h_src_2 : doubleton 0 (τ⁻¹ 3) 2 = true := by rw [hSrc]; decide
            simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at h_src_2
            rcases h_src_2 with h | h
            · exact absurd h (by decide)
            · exact hInv3_ne_2 h.symm)
        | (
            have h_src_4 : doubleton 0 (τ⁻¹ 3) 4 = true := by rw [hSrc]; decide
            simp only [doubleton_apply, Bool.or_eq_true, decide_eq_true_iff] at h_src_4
            rcases h_src_4 with h | h
            · exact absurd h (by decide)
            · exact hInv3_ne_4 h.symm)))

/-- **Bijection completion**: after fixing 7 of 8 points, the 8th is forced.

Approach: convert τ⁻¹ x = x hypotheses into τ x = x, then show `τ = 1` by proving
each of 8 point-values, using bijectivity for the 8th (5). -/
theorem tau_five_of_others
    (τ : Equiv.Perm (Fin 8))
    (h0 : τ 0 = 0) (h1 : τ 1 = 1) (h2 : τ 2 = 2) (h3 : τ 3 = 3) (h4 : τ 4 = 4)
    (h6 : τ 6 = 6) (h7 : τ 7 = 7) :
    τ 5 = 5 := by
  have h_inj := τ.injective
  -- Since τ maps 7 values {0,1,2,3,4,6,7} to themselves, and τ is a bijection of Fin 8,
  -- τ 5 = 5 (the remaining value).
  -- Use ∀ j, τ j = τ 5 → j = 5 via inj.
  have h_uniq : ∀ j : Fin 8, τ j = τ 5 → j = 5 := fun j hj => h_inj hj
  -- Now enumerate τ 5 possible values via fin_cases on the fresh variable.
  -- Use `generalize hk : τ 5 = k` and case on k.
  generalize hk : τ 5 = k
  -- Now k : Fin 8. Test each value; if k ≠ 5, use h_uniq to contradict.
  fin_cases k
  · exfalso; have := h_uniq 0 (h0.trans hk.symm); exact absurd this (by decide)
  · exfalso; have := h_uniq 1 (h1.trans hk.symm); exact absurd this (by decide)
  · exfalso; have := h_uniq 2 (h2.trans hk.symm); exact absurd this (by decide)
  · exfalso; have := h_uniq 3 (h3.trans hk.symm); exact absurd this (by decide)
  · exfalso; have := h_uniq 4 (h4.trans hk.symm); exact absurd this (by decide)
  · rfl  -- k = 5, τ 5 = 5, done.
  · exfalso; have := h_uniq 6 (h6.trans hk.symm); exact absurd this (by decide)
  · exfalso; have := h_uniq 7 (h7.trans hk.symm); exact absurd this (by decide)

/-- **`τ = 1` from hub-fixing and graph preservation**. -/
theorem tau_eq_one_of_hub_and_preserves
    (τ : Equiv.Perm (Fin 8))
    (hτ : preservesPairwise q8Graph τ)
    (hInv0 : τ⁻¹ 0 = 0) (hInv2 : τ⁻¹ 2 = 2) (hInv4 : τ⁻¹ 4 = 4) :
    τ = 1 := by
  obtain ⟨hInv1, hInv7⟩ := tau_inv_one_seven_of_hub_and_preserves τ hτ hInv0 hInv2 hInv4
  obtain ⟨hInv3, hInv6⟩ := tau_inv_three_six_of_hub_and_preserves τ hτ hInv0 hInv2 hInv4
  -- Convert τ⁻¹ x = x → τ x = x.
  have h0 : τ 0 = 0 := by
    have := τ.apply_symm_apply 0
    rw [show τ.symm = τ⁻¹ from rfl, hInv0] at this; exact this
  have h1 : τ 1 = 1 := by
    have := τ.apply_symm_apply 1
    rw [show τ.symm = τ⁻¹ from rfl, hInv1] at this; exact this
  have h2 : τ 2 = 2 := by
    have := τ.apply_symm_apply 2
    rw [show τ.symm = τ⁻¹ from rfl, hInv2] at this; exact this
  have h3 : τ 3 = 3 := by
    have := τ.apply_symm_apply 3
    rw [show τ.symm = τ⁻¹ from rfl, hInv3] at this; exact this
  have h4 : τ 4 = 4 := by
    have := τ.apply_symm_apply 4
    rw [show τ.symm = τ⁻¹ from rfl, hInv4] at this; exact this
  have h6 : τ 6 = 6 := by
    have := τ.apply_symm_apply 6
    rw [show τ.symm = τ⁻¹ from rfl, hInv6] at this; exact this
  have h7 : τ 7 = 7 := by
    have := τ.apply_symm_apply 7
    rw [show τ.symm = τ⁻¹ from rfl, hInv7] at this; exact this
  have h5 := tau_five_of_others τ h0 h1 h2 h3 h4 h6 h7
  -- τ = 1 by pointwise agreement.
  apply Equiv.Perm.ext; intro i
  fin_cases i
  · show τ 0 = (1 : Equiv.Perm (Fin 8)) 0; rw [h0]; rfl
  · show τ 1 = (1 : Equiv.Perm (Fin 8)) 1; rw [h1]; rfl
  · show τ 2 = (1 : Equiv.Perm (Fin 8)) 2; rw [h2]; rfl
  · show τ 3 = (1 : Equiv.Perm (Fin 8)) 3; rw [h3]; rfl
  · show τ 4 = (1 : Equiv.Perm (Fin 8)) 4; rw [h4]; rfl
  · show τ 5 = (1 : Equiv.Perm (Fin 8)) 5; rw [h5]; rfl
  · show τ 6 = (1 : Equiv.Perm (Fin 8)) 6; rw [h6]; rfl
  · show τ 7 = (1 : Equiv.Perm (Fin 8)) 7; rw [h7]; rfl

/-! ## Section UF — Upper bound final: σ preserves q8Graph → σ ∈ Q8 -/

/-- **q8Graph base edge** — `(q8A, q8B) ∈ q8Graph` via `g = 1`. -/
theorem base_edge_mem_q8Graph : (q8A, q8B) ∈ q8Graph := by
  refine ⟨⟨1, Q8.one_mem⟩, ?_⟩
  simp [BoolSeq.rightAct_one_perm]

/-- **Q8_graphStab upper bound**: if σ preserves q8Graph (and σ⁻¹ preserves), then σ ∈ Q8. -/
theorem sigma_mem_Q8_of_preserves
    (σ : Equiv.Perm (Fin 8))
    (hσ : preservesPairwise q8Graph σ)
    (_hσinv : preservesPairwise q8Graph σ⁻¹) :
    σ ∈ Q8 := by
  -- Get a from base edge preservation.
  obtain ⟨h_g, h_g_eq⟩ := hσ (q8A, q8B) base_edge_mem_q8Graph
  obtain ⟨a, h_g_a⟩ := Q8_exists_q8Right h_g
  rw [h_g_a] at h_g_eq
  have hA : q8A.rightAct σ = q8A.rightAct (q8Right a) :=
    (Prod.mk.injEq _ _ _ _).mp h_g_eq |>.1
  have hB : q8B.rightAct σ = q8B.rightAct (q8Right a) :=
    (Prod.mk.injEq _ _ _ _).mp h_g_eq |>.2
  -- Get σ⁻¹ agrees with (q8Right a)⁻¹ on hub {0, 2, 4}.
  obtain ⟨hInv0, hInv2, hInv4⟩ := sigma_inv_hub_of_base σ a hA hB
  -- Define τ := σ * (q8Right a)⁻¹. τ⁻¹ = q8Right a * σ⁻¹.
  set τ := σ * (q8Right a)⁻¹ with hτ_def
  -- τ⁻¹ 0 = 0: τ⁻¹ = (σ * (q8Right a)⁻¹)⁻¹ = q8Right a * σ⁻¹.
  --   So τ⁻¹ 0 = q8Right a (σ⁻¹ 0) = q8Right a (q8Inv a) = q8Mul (q8Inv a) a = 0.
  have hτInv0 : τ⁻¹ 0 = 0 := by
    show (σ * (q8Right a)⁻¹)⁻¹ 0 = 0
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hInv0]
    show q8Mul (q8Inv a) a = 0
    exact q8Inv_mul a
  have hτInv2 : τ⁻¹ 2 = 2 := by
    show (σ * (q8Right a)⁻¹)⁻¹ 2 = 2
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hInv2]
    show q8Mul (q8Mul 2 (q8Inv a)) a = 2
    rw [q8Mul_assoc]; rw [q8Inv_mul]
    -- q8Mul 2 0 = 2 (defeq)
    rfl
  have hτInv4 : τ⁻¹ 4 = 4 := by
    show (σ * (q8Right a)⁻¹)⁻¹ 4 = 4
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hInv4]
    show q8Mul (q8Mul 4 (q8Inv a)) a = 4
    rw [q8Mul_assoc, q8Inv_mul]
    rfl
  -- τ preserves q8Graph (composition of preservers).
  have hτ_pres : preservesPairwise q8Graph τ := by
    have h_q8Right_a_pres : preservesPairwise q8Graph (q8Right a) := by
      have := Q8_le_graphStabIn (q8Right_mem_Q8 a)
      exact this.2.1
    have h_q8Right_a_inv_pres : preservesPairwise q8Graph (q8Right a)⁻¹ := by
      have := Q8_le_graphStabIn (Q8.inv_mem (q8Right_mem_Q8 a))
      have h_inv_eq : ((⟨q8Right a, q8Right_mem_Q8 a⟩ : Q8) : Equiv.Perm (Fin 8))⁻¹
                    = (q8Right a)⁻¹ := rfl
      -- Q8_le_graphStabIn gives (q8Right a)⁻¹ ∈ Q8 preserves...
      -- Actually need directly (q8Right a)⁻¹ preserves.
      -- Since (q8Right a)⁻¹ ∈ Q8, it preserves.
      exact (Q8_le_graphStabIn (Q8.inv_mem (q8Right_mem_Q8 a))).2.1
    exact preservesPairwise_mul hσ h_q8Right_a_inv_pres
  -- τ = 1.
  have hτ_eq : τ = 1 := tau_eq_one_of_hub_and_preserves τ hτ_pres hτInv0 hτInv2 hτInv4
  -- So σ = q8Right a (from σ * (q8Right a)⁻¹ = 1).
  have hσ_eq : σ = q8Right a := by
    have h_mul : σ * (q8Right a)⁻¹ = 1 := hτ_eq
    -- Multiply both sides by q8Right a on the right.
    have := congrArg (· * q8Right a) h_mul
    simp only [mul_assoc, inv_mul_cancel, mul_one, one_mul] at this
    exact this
  rw [hσ_eq]
  exact q8Right_mem_Q8 a

/-! ## Section GX — Q8_graphStab_exact assembly -/

/-- **Q8_graphStab_exact**: `graphStabIn (outsideStab Q8) q8Graph = Q8`. -/
theorem Q8_graphStab_exact :
    graphStabIn (outsideStab Q8) q8Graph = Q8 := by
  apply le_antisymm
  · -- Upper bound: graphStabIn ≤ Q8.
    intro σ ⟨_hσU, hσPres, hσInvPres⟩
    exact sigma_mem_Q8_of_preserves σ hσPres hσInvPres
  · -- Lower bound.
    exact Q8_le_graphStabIn

/-! ## Section PK — Q8 packaged HomPairCert + recoverable -/

/-- **`Q8_homPairCert`** — Layer 4 concrete certificate for `Q8`. -/
def Q8_homPairCert : HomPairCert Q8 where
  A := q8A
  B := q8B
  wellDefined := Q8_wellDefined
  fpf := Q8_fpf
  active := Q8_active
  graphStab_exact := Q8_graphStab_exact

/-- **`Q8_recoverable`** — Layer 4 concrete `RecoverableActiveBaseSelection Q8`. -/
theorem Q8_recoverable : RecoverableActiveBaseSelection Q8 :=
  homPair_to_recoverable_from_homPair Q8_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts

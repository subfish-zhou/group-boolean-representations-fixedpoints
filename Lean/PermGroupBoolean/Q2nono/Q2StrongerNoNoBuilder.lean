/-
PermGroupBoolean.Q2nono.Q2StrongerNoNoBuilder
======================================

Sister lemma to `Q2StrongerNoNo.reserve_one_label_marker`:
mechanically discharge the `h_break_reserve` and `h_break_graph`
obligation handles, given a piecewise-defined candidate `f`
matching the reserve/marker/sink spec.

Per Noi 2026-06-28 (ownership ack + builder fix route):
  Use lightweight option (a): add explicit hypotheses
    hU_fix_F : ∀ σ ∈ U, ∀ x ∈ F, x.rightAct σ = x
    h_nonfixed_C_notA : ∀ x ∈ C, x ∉ A → f x ≠ x
  Do not define `U` internally; do not reopen the F-tail formalization.

This file does **not** touch the global reserve-cover1 lemma.
It builds the two break-witness lemmas that compose with
`reserve_one_label_marker` to discharge half its hypothesis bundle.

Specification of the piecewise `f`:
  • on `A`        :  identity (f x = x)
  • on `R`        :  f x = α x
  • elsewhere in C:  f x = z0
  • on `F`        :  f x = h x   (rigid F-tail; handled by separate skeleton hyp)

The two break lemmas below take only σ ∈ U as input.
-/
import PermGroupBoolean.Core
import PermGroupBoolean.Q2nono.Q2StrongerNoNo

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono.Q2StrongerNoNoBuilder

open BoolSeq
open PermGroupBoolean.Q2nono.Q2StrongerNoNo (stabSet stabGraph)

variable {n : Nat}

/-! ### Piecewise candidate spec -/

/-- The piecewise spec the builder lemmas need.
    `A` reserved (identity), `R` colored by `α`, rest of `C` sunk to `z0`. -/
structure PieceSpec (f : BoolSeq n → BoolSeq n)
    (A R C : Set (BoolSeq n)) (α : BoolSeq n → BoolSeq n)
    (z0 : BoolSeq n) : Prop where
  on_A    : ∀ x, x ∈ A → f x = x
  on_R    : ∀ x, x ∈ R → f x = α x
  on_sink : ∀ x, x ∈ C → x ∉ A → x ∉ R → f x = z0

/-! ### Auxiliary: σ ∈ U preserves C = Fᶜ as a set

Given `hU_fix_F`, σ ∈ U fixes F pointwise, hence permutes its complement.
We state this as a local lemma. -/

/-- If σ fixes F pointwise, then `x.rightAct σ ∈ F ↔ x ∈ F`.
    Equivalently for `C = Fᶜ`. -/
private lemma rightAct_mem_F_iff
    {F : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hFix : ∀ x ∈ F, x.rightAct σ = x)
    (x : BoolSeq n) : x.rightAct σ ∈ F ↔ x ∈ F := by
  constructor
  · intro hxσ
    -- if x.rightAct σ ∈ F, then σ fixes (x.rightAct σ), so its preimage under σ is itself
    -- but we need to show x ∈ F. Use: if x ∉ F, want contradiction.
    -- Strategy: apply hFix at y = x.rightAct σ if y ∈ F: gives y.rightAct σ = y.
    -- So x.rightAct σ.rightAct σ = x.rightAct σ, i.e. x.rightAct (σ*σ) = x.rightAct σ.
    -- This doesn't directly help. Instead use injectivity of rightAct σ.
    -- Use a different tack: σ is a permutation, so rightAct σ is injective.
    -- If x.rightAct σ ∈ F, then by hFix: x.rightAct σ.rightAct σ = x.rightAct σ.
    -- But LHS = x.rightAct (σ*σ). So x.rightAct (σ*σ) = x.rightAct σ.
    -- By injectivity (rightAct cancellative): x.rightAct σ = x.
    have hfix_at_xσ : (x.rightAct σ).rightAct σ = x.rightAct σ := hFix _ hxσ
    -- Apply rightAct σ⁻¹ to both sides:
    have : ((x.rightAct σ).rightAct σ).rightAct σ⁻¹ = (x.rightAct σ).rightAct σ⁻¹ := by
      rw [hfix_at_xσ]
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm,
        ← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm] at this
    -- this : x.rightAct σ = x
    -- so x ∈ F iff x.rightAct σ ∈ F (since they're equal): from hxσ + this
    rw [← this]; exact hxσ
  · intro hxF
    rw [hFix x hxF]; exact hxF

/-- C = Fᶜ membership is preserved by σ ∈ U. -/
private lemma rightAct_mem_C
    {F C : Set (BoolSeq n)} (hCF : C = Fᶜ) {σ : Equiv.Perm (Fin n)}
    (hFix : ∀ x ∈ F, x.rightAct σ = x)
    {x : BoolSeq n} (hxC : x ∈ C) : x.rightAct σ ∈ C := by
  rw [hCF] at hxC ⊢
  intro hxσF
  exact hxC ((rightAct_mem_F_iff hFix x).mp hxσF)

/-! ### Section 1 — reserve-defection break -/

/-- Reserve-defection break.

    If σ ∈ U \ stabSet U A, and the piecewise `f` lies in `PieceSpec`,
    and we have the lightweight hypotheses `hU_fix_F` and `h_nonfixed_C_notA`,
    then `f` fails σ-commutation.

    Per Noi 2026-06-28 option (a). -/
theorem break_reserve
    {G U : Subgroup (Equiv.Perm (Fin n))}
    {F C A R : Set (BoolSeq n)}
    {α : BoolSeq n → BoolSeq n} {z0 : BoolSeq n}
    {f : BoolSeq n → BoolSeq n}
    (hCF       : C = Fᶜ)
    (hA_out    : A ⊆ C)
    (hf_spec   : PieceSpec f A R C α z0)
    (hU_fix_F  : ∀ σ : Equiv.Perm (Fin n), σ ∈ U → ∀ x ∈ F, x.rightAct σ = x)
    (h_nonfixed_C_notA : ∀ x, x ∈ C → x ∉ A → f x ≠ x)
    (σ : Equiv.Perm (Fin n))
    (hσU       : σ ∈ U)
    (hσ_notA   : σ ∉ stabSet U A) :
    ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ := by
  -- Extract a defection witness.
  have hdef : ¬ (∀ x : BoolSeq n, x ∈ A ↔ x.rightAct σ ∈ A) := by
    intro hAinv; exact hσ_notA ⟨hσU, hAinv⟩
  push_neg at hdef
  obtain ⟨a, ha⟩ := hdef
  -- ha : a ∈ A ∧ a^σ ∉ A   ∨   a ∉ A ∧ a^σ ∈ A
  rcases ha with ⟨haA, haσ_notA⟩ | ⟨haA, haσ_A⟩
  · -- Case 1: a ∈ A, a^σ ∉ A.
    -- f a = a, so (f a)^σ = a^σ.
    -- We need f(a^σ) ≠ a^σ. Since a ∈ A ⊆ C and σ ∈ U permutes C, a^σ ∈ C.
    -- And a^σ ∉ A by hypothesis. So h_nonfixed_C_notA applies.
    refine ⟨a, ?_⟩
    rw [hf_spec.on_A a haA]
    -- goal: f (a.rightAct σ) ≠ a.rightAct σ
    have haC : a ∈ C := hA_out haA
    have haσC : a.rightAct σ ∈ C :=
      rightAct_mem_C hCF (hU_fix_F σ hσU) haC
    exact h_nonfixed_C_notA _ haσC haσ_notA
  · -- Case 2: a ∉ A, a^σ ∈ A.
    -- (f a)^σ vs f(a^σ) = a^σ. Need f a ≠ a (then (f a)^σ ≠ a^σ by σ injective).
    -- a ∈ C? Since a^σ ∈ A ⊆ C, and σ permutes C, a ∈ C too.
    -- (More precisely: a ∈ C iff a^σ ∈ C iff a^σ ∈ A's superset C - which holds.)
    refine ⟨a, ?_⟩
    rw [hf_spec.on_A _ haσ_A]
    -- goal: f a ≠ (a.rightAct σ) — wait, after rw of (f x)^σ at x=a-side...
    -- Re-read: goal `f (a.rightAct σ) ≠ (f a).rightAct σ` BEFORE rw.
    -- rw on `f (a.rightAct σ) = a.rightAct σ` (from hf_spec.on_A applied to haσ_A).
    -- So new goal: `a.rightAct σ ≠ (f a).rightAct σ`.
    -- This is equivalent to `a ≠ f a` by σ injective on BoolSeq.
    intro hAbs
    -- hAbs : a.rightAct σ = (f a).rightAct σ
    -- Apply rightAct σ⁻¹:
    have : (a.rightAct σ).rightAct σ⁻¹ = ((f a).rightAct σ).rightAct σ⁻¹ := by rw [hAbs]
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm,
        ← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm] at this
    -- this : a = f a
    -- We need: a ∈ C, a ∉ A ⇒ f a ≠ a. Apply h_nonfixed_C_notA.
    -- a ∈ C since a^σ ∈ A ⊆ C and σ permutes C:
    have haσC : a.rightAct σ ∈ C := hA_out haσ_A
    -- Use that σ ∈ U permutes C: a ∈ C iff a^σ ∈ C, but here we already have a^σ ∈ C
    -- and want a ∈ C. Apply rightAct_mem_C with σ⁻¹: need to know σ⁻¹ ∈ U.
    -- Actually simpler: use rightAct_mem_F_iff at σ to get x ∈ F ↔ x.rightAct σ ∈ F.
    have hiff := rightAct_mem_F_iff (hU_fix_F σ hσU) a
    -- hiff : a.rightAct σ ∈ F ↔ a ∈ F
    -- a.rightAct σ ∈ A ⊆ C = Fᶜ ⇒ a.rightAct σ ∉ F ⇒ a ∉ F ⇒ a ∈ C.
    have haσ_notF : a.rightAct σ ∉ F := by
      rw [hCF] at haσC; exact haσC
    have ha_notF : a ∉ F := fun hF => haσ_notF (hiff.mpr hF)
    have haC : a ∈ C := by rw [hCF]; exact ha_notF
    exact h_nonfixed_C_notA _ haC haA this.symm

/-! ### Section 2 — graph-defection break -/

/-- Graph-defection break.

    If σ ∈ U, σ ∈ stabSet U A, σ ∉ stabGraph U R α, and `f` matches
    `PieceSpec`, then `f` fails σ-commutation.

    Same lightweight hypotheses as `break_reserve`.

    The proof handles both cases of stabGraph failure:
    (a) σ doesn't permute R: r ∈ R but r^σ ∉ R, or vice versa.
        In this case r^σ ∉ A either (since σ permutes A, and r ∉ A by R ∩ A = ∅).
        r^σ lands in C \ (A ∪ R), so f(r^σ) = z0 ∈ F, while f(r) = α r ∈ C ⇒
        (f r)^σ = (α r)^σ ∈ C (σ permutes C). So z0 ≠ (α r)^σ.
        Wait — actually simpler: f(r^σ) = z0 but (f r)^σ = (α r)^σ.
        Need z0 ≠ (α r)^σ. Since z0 ∈ F and (α r)^σ ∈ C (as α r ∈ C), they differ.
    (b) α-commutation fails on some r ∈ R, r^σ ∈ R: direct witness. -/
theorem break_graph
    {G U : Subgroup (Equiv.Perm (Fin n))}
    {F C A R : Set (BoolSeq n)}
    {α : BoolSeq n → BoolSeq n} {z0 : BoolSeq n}
    {f : BoolSeq n → BoolSeq n}
    (hCF       : C = Fᶜ)
    (hRA_disj  : Disjoint R A)
    (hα_outcolor : ∀ r ∈ R, α r ∈ C)
    (hR_out    : R ⊆ C)
    (hz0F      : z0 ∈ F)
    (hf_spec   : PieceSpec f A R C α z0)
    (hU_fix_F  : ∀ σ : Equiv.Perm (Fin n), σ ∈ U → ∀ x ∈ F, x.rightAct σ = x)
    (σ : Equiv.Perm (Fin n))
    (hσU       : σ ∈ U)
    (hσA       : σ ∈ stabSet U A)
    (hσ_notG   : σ ∉ stabGraph U R α) :
    ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ := by
  have hdef : ¬ ((∀ x, x ∈ R ↔ x.rightAct σ ∈ R) ∧
                  (∀ x, x ∈ R → α (x.rightAct σ) = (α x).rightAct σ)) := by
    intro hAB; exact hσ_notG ⟨hσU, hAB.1, hAB.2⟩
  push_neg at hdef
  by_cases hRperm : ∀ x, x ∈ R ↔ x.rightAct σ ∈ R
  · -- (b) R permuted; α-commutation fails on some r ∈ R.
    obtain ⟨r, hrR, hαbreak⟩ := hdef hRperm
    have hrσR : r.rightAct σ ∈ R := (hRperm r).mp hrR
    refine ⟨r, ?_⟩
    rw [hf_spec.on_R r hrR, hf_spec.on_R _ hrσR]
    exact hαbreak
  · -- (a) R NOT permuted: r ∈ R ∧ r^σ ∉ R, or r ∉ R ∧ r^σ ∈ R.
    push_neg at hRperm
    obtain ⟨r, hr⟩ := hRperm
    rcases hr with ⟨hrR, hrσ_notR⟩ | ⟨hrR, hrσR⟩
    · -- r ∈ R, r^σ ∉ R. Determine where r^σ lives.
      -- σ ∈ stabSet U A ⇒ r^σ ∈ A iff r ∈ A. r ∈ R and R∩A=∅ ⇒ r ∉ A ⇒ r^σ ∉ A.
      have hrA : r ∉ A := Set.disjoint_left.mp hRA_disj hrR
      have hrσ_notA : r.rightAct σ ∉ A := fun h => hrA ((hσA.2 r).mpr h)
      -- r^σ ∈ C: since r ∈ R ⊆ C and σ permutes C.
      have hrC : r ∈ C := hR_out hrR
      have hrσC : r.rightAct σ ∈ C :=
        rightAct_mem_C hCF (hU_fix_F σ hσU) hrC
      -- f(r^σ) = z0 (sink); f(r) = α r ∈ C, so (f r)^σ = (α r)^σ.
      -- α r ∈ C and σ permutes C ⇒ (α r)^σ ∈ C. z0 ∈ F. So they differ.
      refine ⟨r, ?_⟩
      rw [hf_spec.on_sink _ hrσC hrσ_notA hrσ_notR, hf_spec.on_R r hrR]
      -- goal: z0 ≠ (α r).rightAct σ
      have hαC : α r ∈ C := hα_outcolor r hrR
      have hαC_σ : (α r).rightAct σ ∈ C :=
        rightAct_mem_C hCF (hU_fix_F σ hσU) hαC
      -- z0 ∈ F and (α r)^σ ∈ C = Fᶜ. So z0 ≠ (α r)^σ.
      intro hAbs
      rw [hCF] at hαC_σ
      apply hαC_σ
      rw [← hAbs]; exact hz0F
    · -- r ∉ R, r^σ ∈ R. Symmetric.
      have hrσA_eq : r ∈ A ↔ r.rightAct σ ∈ A := hσA.2 r
      have hrσR_notA : r.rightAct σ ∉ A := Set.disjoint_left.mp hRA_disj hrσR
      have hrA : r ∉ A := fun h => hrσR_notA (hrσA_eq.mp h)
      have hrσC : r.rightAct σ ∈ C := hR_out hrσR
      -- pull r ∈ C from r^σ ∈ C via inverse-direction membership iff
      have hiff := rightAct_mem_F_iff (hU_fix_F σ hσU) r
      have hrσ_notF : r.rightAct σ ∉ F := by rw [hCF] at hrσC; exact hrσC
      have hr_notF : r ∉ F := fun hF => hrσ_notF (hiff.mpr hF)
      have hrC : r ∈ C := by rw [hCF]; exact hr_notF
      -- f r = z0 (since r ∈ C, r ∉ A, r ∉ R). f(r^σ) = α(r^σ).
      -- (f r)^σ = z0^σ = z0 (σ ∈ U fixes F pointwise, z0 ∈ F).
      refine ⟨r, ?_⟩
      rw [hf_spec.on_R _ hrσR, hf_spec.on_sink r hrC hrA hrR]
      -- goal: α (r.rightAct σ) ≠ z0.rightAct σ
      -- z0.rightAct σ = z0 (since z0 ∈ F, σ ∈ U fixes F)
      rw [hU_fix_F σ hσU z0 hz0F]
      -- goal: α (r.rightAct σ) ≠ z0
      have hαC : α (r.rightAct σ) ∈ C := hα_outcolor _ hrσR
      intro hAbs
      rw [hCF] at hαC
      apply hαC
      rw [hAbs]; exact hz0F

/-! ### Section 3 — composed builder lemma

Compose `break_reserve` and `break_graph` with `reserve_one_label_marker`
to produce a clean entry point: given a `PieceSpec`-conformant `f`, plus
the lightweight hypotheses, the local criterion's exactness obligations
are fully discharged (excluding the F-tail `h_break_notU` which is the
separate paper-side input). -/

theorem reserve_one_label_marker_via_pieceSpec
    {G U : Subgroup (Equiv.Perm (Fin n))}
    {F C A R : Set (BoolSeq n)}
    {α : BoolSeq n → BoolSeq n} {z0 : BoolSeq n}
    {f : BoolSeq n → BoolSeq n}
    (hGU : G ≤ U)
    (hCF : C = Fᶜ)
    (hA_nonempty : A.Nonempty)
    (hA_out : A ⊆ C) (hR_out : R ⊆ C)
    (hRA_disj : Disjoint R A)
    (hα_outcolor : ∀ r ∈ R, α r ∈ C)
    (hα_nonfixed : ∀ r ∈ R, α r ≠ r)
    (hz0F : z0 ∈ F)
    (hf_isGMap : IsGMap G f)
    (hf_spec : PieceSpec f A R C α z0)
    (hU_fix_F : ∀ σ : Equiv.Perm (Fin n), σ ∈ U → ∀ x ∈ F, x.rightAct σ = x)
    (h_nonfixed_C_notA : ∀ x, x ∈ C → x ∉ A → f x ≠ x)
    (h_break_notU : ∀ σ : Equiv.Perm (Fin n), σ ∉ U →
        ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ)
    (h_exact : stabSet U A ⊓ stabGraph U R α = G) :
    Sym f = G ∧ (∃ x : BoolSeq n, x ∈ A ∧ f x = x ∧ x ∉ F) := by
  refine PermGroupBoolean.Q2nono.Q2StrongerNoNo.reserve_one_label_marker
    G U F C A R α f hGU hCF hA_nonempty hA_out hR_out hRA_disj hα_outcolor hα_nonfixed
    hf_isGMap hf_spec.on_A h_break_notU h_exact ?_ ?_
  · -- h_break_graph
    intro σ hσU hσA hσ_notG
    exact break_graph (G := G) hCF hRA_disj hα_outcolor hR_out hz0F hf_spec hU_fix_F σ hσU hσA hσ_notG
  · -- h_break_reserve
    intro σ hσU hσ_notA
    exact break_reserve (G := G) hCF hA_out hf_spec hU_fix_F h_nonfixed_C_notA σ hσU hσ_notA

end PermGroupBoolean.Q2nono.Q2StrongerNoNoBuilder

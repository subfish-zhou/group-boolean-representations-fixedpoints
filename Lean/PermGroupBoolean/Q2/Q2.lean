import PermGroupBoolean.Core
import PermGroupBoolean.C3Calibration
import Mathlib.Tactic.FinCases

open PermGroupBoolean

/-!
# Question 2 definitions — Boolean transition function classes from paper §1

Paper Question 2 asks: does there exist a group `G ≤ S_n` that is representable
by some Boolean transition function but representable by NO fixed-point-free
function AND NO no-no type function?

This module:
 1. defines `FixedPointFree`, `NoNoType`, and the function-level `ThirdType`;
 2. proves `thirdType_iff_exists_fullyFixed_fixed`, identifying third type with
    the existence of a fixed point in `fullyFixed (Sym f)`;
 3. defines the existential predicates `FPFRepresentable` and
    `NoNoRepresentable` at the level of permutation subgroups;
 4. records the `C3 ≤ S3` calibration: explicit fpf and nono witnesses for
    `C3` give `FPFRepresentable C3 ∨ NoNoRepresentable C3`;
 5. proves the group-level bridge
 `fpf_or_nono_representable_of_exact_no_fullyFixed_fixed`: if an exact
 representative `f` of `G` has all its fix points outside `fullyFixed G`,
 then `G` is fpf-representable or nono-representable.

A numerical sweep at `n ≤ 5` finds 0 groups for which both
`FPFRepresentable` and `NoNoRepresentable` fail. The main theorem
(`representable_imp_fpf_or_nono_representable`, in `TailFSurgeryAssemble.lean`)
lifts this to a structural proof for all `n ≥ 1`.
-/

namespace BooleanQ2

open BoolSeq

variable {n : Nat}

/-- A Boolean transition function `f` is fixed-point-free if no input is a fix point. -/
def FixedPointFree (f : BoolSeq n → BoolSeq n) : Prop :=
  ∀ x, f x ≠ x

/-- A Boolean transition function `f` is **no-no type** (paper Definition 3):
 (1) `f` has at least one fix point, AND
 (2) every fix point of `f` is moved by some non-identity element of `Sym f`. -/
def NoNoType (f : BoolSeq n → BoolSeq n) : Prop :=
  (∃ x, f x = x) ∧
  (∀ x, f x = x → ∃ σ : Equiv.Perm (Fin n),
      σ ∈ Sym f ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x)

/-- A transition function is of the **third type** if it is neither
fixed-point-free nor no-no type.  For an exact representative, this is precisely
the obstruction eliminated by representative-relative tail surgery. -/
def ThirdType (f : BoolSeq n → BoolSeq n) : Prop :=
  ¬ FixedPointFree f ∧ ¬ NoNoType f

/-- Convenience: the set of fix points of `f`. -/
def fixSet (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  { x | f x = x }

/-- Convenience: the set of points of `B^n` fixed by *every* element of `G`. -/
def fullyFixed (G : Subgroup (Equiv.Perm (Fin n))) : Set (BoolSeq n) :=
  { x | ∀ σ ∈ G, x.rightAct σ = x }

/-- Third type is equivalent to having a fixed point that is fixed by every
exact symmetry of the function. -/
theorem thirdType_iff_exists_fullyFixed_fixed {f : BoolSeq n → BoolSeq n} :
    ThirdType f ↔ ∃ x, f x = x ∧ x ∈ fullyFixed (Sym f) := by
  classical
  constructor
  · rintro ⟨hNotFPF, hNotNoNo⟩
    have hHasFix : ∃ x, f x = x := by
      unfold FixedPointFree at hNotFPF
      push_neg at hNotFPF
      exact hNotFPF
    by_contra hNoFullyFixedFix
    apply hNotNoNo
    refine ⟨hHasFix, ?_⟩
    intro x hx
    have hxNotFullyFixed : x ∉ fullyFixed (Sym f) := by
      intro hxFullyFixed
      exact hNoFullyFixedFix ⟨x, hx, hxFullyFixed⟩
    unfold fullyFixed at hxNotFullyFixed
    simp only [Set.mem_setOf_eq] at hxNotFullyFixed
    push_neg at hxNotFullyFixed
    obtain ⟨σ, hσSym, hσMove⟩ := hxNotFullyFixed
    refine ⟨σ, hσSym, ?_, hσMove⟩
    intro hσOne
    subst σ
    exact hσMove (rightAct_one_perm x)
  · rintro ⟨x, hxFix, hxFullyFixed⟩
    constructor
    · intro hFPF
      exact hFPF x hxFix
    · rintro ⟨_hHasFix, hEveryFixMoved⟩
      obtain ⟨σ, hσSym, _hσNe, hσMove⟩ := hEveryFixMoved x hxFix
      exact hσMove (hxFullyFixed σ hσSym)

/-- `G` is **fpf-representable** if some fpf transition function has `Sym = G`. -/
def FPFRepresentable (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ f : BoolSeq n → BoolSeq n, Sym f = G ∧ FixedPointFree f

/-- `G` is **nono-representable** if some no-no type function has `Sym = G`. -/
def NoNoRepresentable (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ f : BoolSeq n → BoolSeq n, Sym f = G ∧ NoNoType f

/-! ## Paper Question 2 — direct formulation

Paper Question 2 asks: does there exist a permutation group `G ≤ S_n` that is
representable by some Boolean transition function but representable by NO
fixed-point-free function AND NO no-no type function?

We do not introduce a dedicated predicate for this property; the question
is encoded directly as the implication
 `Representable G → FPFRepresentable G ∨ NoNoRepresentable G`,
and our main theorem (in `TailFSurgeryAssemble.lean`) establishes that this
implication always holds (for `n ≥ 1`). The contrapositive — the failure of
that disjunction together with representability — would describe exactly the
groups paper Question 2 asks about; our result shows no such group exists.
-/

end BooleanQ2

namespace BooleanQ2

open BoolSeq C3Calibration

/-! ## `C3 ≤ S3` calibration: fpf-representable AND nono-representable

We've already proved `representable_C3` and built `fC3` as one witness.
This section adds two more concrete f's, one fpf and one nono, with `Sym = C3`,
showing C3 fails the separator predicate on both counts.

Sources from numerical sweep (q2_sampling.py, n=3, G=C3):
 - 40 fpf representing fcns; first example:
 reps = [(0,0,0), (0,0,1), (0,1,1), (1,1,1)]
 imgs = [(1,1,1), (0,0,0), (0,1,0), (0,0,0)]
 - 8 nono representing fcns; first example:
 reps = [(0,0,0), (0,0,1), (0,1,1), (1,1,1)]
 imgs = [(1,1,1), (1,0,0), (0,1,1), (0,0,0)]
 fix = {(0,1,1), (1,0,1), (1,1,0)} (orbit of (0,1,1) under C3) — outside Fix^C3_full

We materialize these in Lean below.
-/

/-- A fpf representing function for C3. Built from numerical witness;
 `Sym(fC3_fpf) = C3` (proved below) and `∀ x, fC3_fpf x ≠ x` (proved below).

 Concrete table (from `python3 q2_sampling.py 3` search):
 (0,0,0) ↦ (1,1,1) ; (1,1,1) ↦ (0,0,0)
 (0,0,1) ↦ (0,0,0) ; (0,1,0) ↦ (0,0,0) ; (1,0,0) ↦ (0,0,0)
 (0,1,1) ↦ (0,1,0) ; (1,0,1) ↦ (0,0,1) ; (1,1,0) ↦ (1,0,0)

 Built via Theorem-2 extension: pick image on orbit rep, push around.
-/
def fC3_fpf : BoolSeq 3 → BoolSeq 3 := fun x =>
  match x 0, x 1, x 2 with
  | false, false, false => (fun _ => true)             -- (0,0,0) ↦ (1,1,1)
  | true,  true,  true  => (fun _ => false)            -- (1,1,1) ↦ (0,0,0)
  -- weight-1 orbit {(1,0,0), (0,1,0), (0,0,1)}: all ↦ (0,0,0)
  | true,  false, false => (fun _ => false)
  | false, true,  false => (fun _ => false)
  | false, false, true  => (fun _ => false)
  -- weight-2 orbit {(0,1,1), (1,0,1), (1,1,0)} cycled:
  -- (0,1,1) ↦ (0,1,0) = {i=1}; (1,0,1) ↦ (0,0,1) = {i=2}; (1,1,0) ↦ (1,0,0) = {i=0}.
  | false, true,  true  => (fun i => decide (i = 1))   -- (0,1,1) ↦ (0,1,0)
  | true,  false, true  => (fun i => decide (i = 2))   -- (1,0,1) ↦ (0,0,1)
  | true,  true,  false => (fun i => decide (i = 0))   -- (1,1,0) ↦ (1,0,0)

/-- Sanity decide-checks for `fC3_fpf`. -/
example : fC3_fpf (fun _ => false) = (fun _ => true) := by funext i; fin_cases i <;> decide
example : fC3_fpf (fun _ => true) = (fun _ => false) := by funext i; fin_cases i <;> decide
example : fC3_fpf (fun i => decide (i = 0)) = (fun _ => false) := by funext i; fin_cases i <;> decide
example : fC3_fpf (fun i => decide (i = 1)) = (fun _ => false) := by funext i; fin_cases i <;> decide
example : fC3_fpf (fun i => decide (i = 2)) = (fun _ => false) := by funext i; fin_cases i <;> decide

/-- `fC3_fpf` is fixed-point-free. -/
theorem fC3_fpf_fixed_point_free : FixedPointFree fC3_fpf := by
  intro x hx
  -- Exhaustive case-split on x.
  have h0 : x 0 = x 0 := rfl
  rcases hx0 : x 0 with _ | _ <;>
    rcases hx1 : x 1 with _ | _ <;>
    rcases hx2 : x 2 with _ | _ <;>
    (have eq_at_0 := congrFun hx 0;
     have eq_at_1 := congrFun hx 1;
     have eq_at_2 := congrFun hx 2;
     simp [fC3_fpf, hx0, hx1, hx2] at eq_at_0 eq_at_1 eq_at_2)

/-! ## Witness function for nono-representable C3

 From `q2_sampling.py` enumeration: nono rep f's exist for C3. First example:
 reps = [(0,0,0), (0,0,1), (0,1,1), (1,1,1)]
 imgs = [(1,1,1), (1,0,0), (0,1,1), (0,0,0)]
 Expanded under C3 action:
 (0,0,0) ↦ (1,1,1) ; (1,1,1) ↦ (0,0,0)
 (0,0,1) ↦ (1,0,0) ; (0,1,0) ↦ (0,1,0) [fix!] ; (1,0,0) ↦ (0,0,1)
 Wait — (0,1,0) being a fix point conflicts with cycle. Let me recompute.
 Actually fC3 extension: (0,0,1) ↦ (1,0,0).
 (0,1,0) = (0,0,1)^c3 ; image = (1,0,0)^c3 = (0,0,1). Not fix!
 (1,0,0) = (0,0,1)^c3² ; image = (1,0,0)^c3² = (0,1,0). Not fix!
 On orbit of (0,1,1):
 (0,1,1) ↦ (0,1,1) [FIX]
 (1,0,1) = (0,1,1)^c3 ; image = (0,1,1)^c3 = (1,0,1) [FIX]
 (1,1,0) = (0,1,1)^c3² ; image = (0,1,1)^c3² = (1,1,0) [FIX]

 So weight-2 orbit is FULLY fixed. Are those fix points "outside Fix^C3_full"?
 Fix^C3_full = {(0,0,0), (1,1,1)} — yes, weight-2 orbit is outside, ✓.
 So `nono` ✓ : ∃ fix point (weight-2 orbit), and all fix points moved by c3.
-/

/-- A nono-representing function for C3. Concrete table per numerical witness:
 (0,0,0) ↦ (1,1,1); (1,1,1) ↦ (0,0,0);
 weight-1 orbit cycled: (0,0,1) ↦ (1,0,0); (0,1,0) ↦ (0,0,1); (1,0,0) ↦ (0,1,0);
 weight-2 orbit all fixed: (0,1,1) ↦ (0,1,1); (1,0,1) ↦ (1,0,1); (1,1,0) ↦ (1,1,0). -/
def fC3_nono : BoolSeq 3 → BoolSeq 3 := fun x =>
  match x 0, x 1, x 2 with
  | false, false, false => (fun _ => true)
  | true,  true,  true  => (fun _ => false)
  | false, false, true  => (fun i => decide (i = 0))    -- (0,0,1) ↦ (1,0,0)
  | false, true,  false => (fun i => decide (i = 2))    -- (0,1,0) ↦ (0,0,1)
  | true,  false, false => (fun i => decide (i = 1))    -- (1,0,0) ↦ (0,1,0)
  | false, true,  true  => (fun i => decide (i ≠ 0))    -- (0,1,1) ↦ (0,1,1)
  | true,  false, true  => (fun i => decide (i ≠ 1))    -- (1,0,1) ↦ (1,0,1)
  | true,  true,  false => (fun i => decide (i ≠ 2))    -- (1,1,0) ↦ (1,1,0)

/-- Direct decide-check: the weight-2 orbit is fixed pointwise under `fC3_nono`. -/
example : fC3_nono (fun i => decide (i ≠ 0)) = (fun i => decide (i ≠ 0)) := by
  funext i; fin_cases i <;> decide
example : fC3_nono (fun i => decide (i ≠ 1)) = (fun i => decide (i ≠ 1)) := by
  funext i; fin_cases i <;> decide
example : fC3_nono (fun i => decide (i ≠ 2)) = (fun i => decide (i ≠ 2)) := by
  funext i; fin_cases i <;> decide

/-- `fC3_nono` has a fix point. Witness: (0,1,1). -/
theorem fC3_nono_has_fix : ∃ x, fC3_nono x = x := by
  refine ⟨(fun i => decide (i ≠ 0)), ?_⟩
  funext i; fin_cases i <;> decide

/-- For C3, `Fix^C3_full = {0^3, 1^3}`. -/
theorem fullyFixed_C3 :
    fullyFixed C3Calibration.C3 = ({(fun _ => false), (fun _ => true)} : Set (BoolSeq 3)) := by
  ext x; constructor
  · intro hx
    have hc3 : x.rightAct C3Calibration.c3 = x :=
      hx C3Calibration.c3 (Subgroup.subset_closure rfl)
    have h0 : x (C3Calibration.c3 0) = x 0 := congrFun hc3 0
    have h1 : x (C3Calibration.c3 1) = x 1 := congrFun hc3 1
    have h2 : x (C3Calibration.c3 2) = x 2 := congrFun hc3 2
    have e0 : C3Calibration.c3 0 = 1 := by decide
    have e1 : C3Calibration.c3 1 = 2 := by decide
    have e2 : C3Calibration.c3 2 = 0 := by decide
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    -- h0: x 1 = x 0, h1: x 2 = x 1, h2: x 0 = x 2 ⇒ x is constant.
    -- Treat as two cases on x 0.
    cases hx0 : x 0 with
    | true =>
      right
      funext i; fin_cases i
      · exact hx0
      · simp [h0, hx0]
      · simp [h1, h0, hx0]
    | false =>
      left
      funext i; fin_cases i
      · exact hx0
      · simp [h0, hx0]
      · simp [h1, h0, hx0]
  · rintro (h | h) σ _ <;> subst h <;> funext i <;> rfl

end BooleanQ2

/-! ## closure of C3 calibration

Following the paper-side plan:
prove `Sym fC3_fpf = C3`, `Sym fC3_nono = C3`, `NoNoType fC3_nono`, and derive
`FPFRepresentable C3`, `NoNoRepresentable C3`, hence `FPFRepresentable C3 ∨ NoNoRepresentable C3`.

Strategy mirrors `C3Calibration.Sym_fC3_eq_C3`:
- `c3_mem_Sym_fC3_{fpf,nono}`: 8-case split on `(x 0, x 1, x 2)` + `decide`.
- `C3 ≤ Sym ...`: closure-generation off the generator membership.
- `Sym ... ≤ C3`: `fin_cases σ`; rotations decide, reflections exfalso via
 a fixed witness from numerical sampling (via numerical sampling):
 * fC3_fpf: witness `(0,1,1) = fun i => decide (i ≠ 0)`, all 3 reflections break.
 * fC3_nono: witness `(0,0,1) = fun i => decide (i = 2)`, all 3 reflections break.

`NoNoType fC3_nono`: case-split on `x` against `fC3_nono`'s 8-case table,
hx forces `x` into the weight-2 fixed orbit `{(0,1,1),(1,0,1),(1,1,0)}`,
each moved by `c3` (which is in `Sym fC3_nono` so witness picks itself). -/

namespace BooleanQ2

open BoolSeq C3Calibration

-- ===========================================================================
-- .A: Sym fC3_fpf = C3
-- ===========================================================================

theorem c3_mem_Sym_fC3_fpf : c3 ∈ Sym fC3_fpf := by
  intro x
  rcases h0 : x 0 with _ | _ <;> rcases h1 : x 1 with _ | _ <;> rcases h2 : x 2 with _ | _ <;>
    (rw [boolseq3_eq_of_components x _ _ _ h0 h1 h2]; decide)

theorem C3_le_Sym_fC3_fpf : C3 ≤ Sym fC3_fpf := by
  unfold C3
  rw [Subgroup.closure_le]
  intro g hg
  rcases hg with rfl
  exact c3_mem_Sym_fC3_fpf

/-- `x011 = (0,1,1)`: the universal reflection-breaker for `fC3_fpf`. -/
private def x011 : BoolSeq 3 := fun i => decide (i ≠ 0)

theorem Sym_fC3_fpf_le_C3 : Sym fC3_fpf ≤ C3 := by
  intro σ hσ
  apply mem_C3_of_mem_C3_enum
  fin_cases σ
  all_goals
    first
      | decide
      | (exfalso
         have hbad := hσ x011
         revert hbad
         decide)

theorem Sym_fC3_fpf_eq_C3 : Sym fC3_fpf = C3 :=
  le_antisymm Sym_fC3_fpf_le_C3 C3_le_Sym_fC3_fpf

/-- `C3` is fpf-representable: witnessed by `fC3_fpf`. -/
theorem FPFRepresentable_C3 : FPFRepresentable C3 :=
  ⟨fC3_fpf, Sym_fC3_fpf_eq_C3, fC3_fpf_fixed_point_free⟩

-- ===========================================================================
-- .B: Sym fC3_nono = C3
-- ===========================================================================

theorem c3_mem_Sym_fC3_nono : c3 ∈ Sym fC3_nono := by
  intro x
  rcases h0 : x 0 with _ | _ <;> rcases h1 : x 1 with _ | _ <;> rcases h2 : x 2 with _ | _ <;>
    (rw [boolseq3_eq_of_components x _ _ _ h0 h1 h2]; decide)

theorem C3_le_Sym_fC3_nono : C3 ≤ Sym fC3_nono := by
  unfold C3
  rw [Subgroup.closure_le]
  intro g hg
  rcases hg with rfl
  exact c3_mem_Sym_fC3_nono

/-- `x001 = (0,0,1)`: the universal reflection-breaker for `fC3_nono`. -/
private def x001 : BoolSeq 3 := fun i => decide (i = 2)

theorem Sym_fC3_nono_le_C3 : Sym fC3_nono ≤ C3 := by
  intro σ hσ
  apply mem_C3_of_mem_C3_enum
  fin_cases σ
  all_goals
    first
      | decide
      | (exfalso
         have hbad := hσ x001
         revert hbad
         decide)

theorem Sym_fC3_nono_eq_C3 : Sym fC3_nono = C3 :=
  le_antisymm Sym_fC3_nono_le_C3 C3_le_Sym_fC3_nono

-- ===========================================================================
-- .C: NoNoType fC3_nono
-- ===========================================================================

/-- `fC3_nono` is no-no: it has fix points, and every fix point is moved by
 some non-identity element of `Sym fC3_nono` (witness: `c3`).

 The fix point set of `fC3_nono` is exactly the weight-2 orbit
 `{(0,1,1), (1,0,1), (1,1,0)}`; each weight-2 point is moved by `c3`. -/
theorem fC3_nono_noNoType : NoNoType fC3_nono := by
  refine ⟨fC3_nono_has_fix, ?_⟩
  intro x hx
  refine ⟨c3, c3_mem_Sym_fC3_nono, ?_, ?_⟩
  · -- c3 ≠ 1
    intro hone
    have h00 : c3 0 = (1 : Equiv.Perm (Fin 3)) 0 := by rw [hone]
    have : c3 0 = 1 := by decide
    have h1 : (1 : Equiv.Perm (Fin 3)) 0 = 0 := rfl
    rw [this, h1] at h00
    exact (by decide : (1 : Fin 3) ≠ 0) h00
  · -- x.rightAct c3 ≠ x. Case-split on 8 patterns of (x 0, x 1, x 2).
    -- Non-weight-2 cases: hx says fC3_nono x = x, which forces fix-point set;
    -- non-weight-2 patterns make hx false, contradicting.
    -- Weight-2 cases: x is fixed but moved by c3 (cycle on the orbit).
    rcases h0 : x 0 with _ | _ <;>
      rcases h1 : x 1 with _ | _ <;>
      rcases h2 : x 2 with _ | _
    all_goals
      (rw [boolseq3_eq_of_components x _ _ _ h0 h1 h2] at hx
       rw [boolseq3_eq_of_components x _ _ _ h0 h1 h2])
    -- 8 goals. Now in each goal hx and the goal are concrete; decide handles all
    -- (in non-fix cases hx becomes False; in weight-2 cases the inequality of
    -- BoolSeqs reduces via congrFun-on-the-goal but we just decide directly
    -- on x.rightAct c3 ≠ x for the explicit BoolSeq).
    all_goals (revert hx; decide)

/-- `C3` is nono-representable: witnessed by `fC3_nono`. -/
theorem NoNoRepresentable_C3 : NoNoRepresentable C3 :=
  ⟨fC3_nono, Sym_fC3_nono_eq_C3, fC3_nono_noNoType⟩

-- ===========================================================================
-- C3 is fpf-representable (and hence satisfies the Question 2 disjunction)
-- ===========================================================================

/-- `C3 ≤ S3` is both fpf-representable and nono-representable. In particular,
 it satisfies the disjunction `FPFRepresentable C3 ∨ NoNoRepresentable C3`. -/
theorem C3_fpf_or_nono_representable :
    FPFRepresentable (C3 : Subgroup (Equiv.Perm (Fin 3))) ∨
    NoNoRepresentable (C3 : Subgroup (Equiv.Perm (Fin 3))) :=
  Or.inl FPFRepresentable_C3

-- ===========================================================================
-- interface lemmas aligning NoNoType with fullyFixed obstruction
-- ===========================================================================

/-! ## interface: `NoNoType` ↔ "fix points exist and avoid `fullyFixed G`"

Following paper-side plan
(the paper):
the the Question 2 obstruction is sharper if we phrase the no-no condition in terms of
`fullyFixed G` instead of "some non-identity element of `Sym f` moves x".

For an exact representative (`Sym f = G`):
 `NoNoType f` ↔ `(∃ x, f x = x) ∧ (∀ x, f x = x → x ∉ fullyFixed G)`.

Direction ⇐: from `x ∉ fullyFixed G` pick `σ ∈ G` moving x; σ ≠ 1
 automatically because `x.rightAct 1 = x` (BoolSeq.rightAct_one_perm).
Direction ⇒: from a moving `σ ∈ Sym f = G`, witness `x ∉ fullyFixed G`. -/

theorem NoNoType_iff_fix_disjoint_fullyFixed
    {f : BoolSeq n → BoolSeq n} {G : Subgroup (Equiv.Perm (Fin n))}
    (hSym : Sym f = G) :
    NoNoType f ↔ (∃ x, f x = x) ∧ (∀ x, f x = x → x ∉ fullyFixed G) := by
  constructor
  · -- ⇒
    rintro ⟨hfix, hmove⟩
    refine ⟨hfix, ?_⟩
    intro x hx hxFF
    obtain ⟨σ, hσSym, hσne, hxσ⟩ := hmove x hx
    -- σ ∈ Sym f = G; x ∈ fullyFixed G ⇒ x.rightAct σ = x, contradicting hxσ.
    have hσG : σ ∈ G := by rw [← hSym]; exact hσSym
    exact hxσ (hxFF σ hσG)
  · -- ⇐
    rintro ⟨hfix, hOutside⟩
    refine ⟨hfix, ?_⟩
    intro x hx
    have hxFF : x ∉ fullyFixed G := hOutside x hx
    -- ¬ (∀ σ ∈ G, x.rightAct σ = x) ⇒ ∃ σ ∈ G, x.rightAct σ ≠ x.
    -- We need to produce such σ AND show σ ≠ 1 (automatic).
    by_contra hno
    -- hno : ¬ ∃ σ ∈ Sym f, σ ≠ 1 ∧ x.rightAct σ ≠ x
    push_neg at hno
    -- hno : ∀ σ ∈ Sym f, σ ≠ 1 → x.rightAct σ = x
    apply hxFF
    intro σ hσG
    have hσSym : σ ∈ Sym f := by rw [hSym]; exact hσG
    by_cases h1 : σ = 1
    · subst h1; exact rightAct_one_perm x
    · exact hno σ hσSym h1

-- ===========================================================================
-- the main-implication bridge: exact rep with fixpoints outside fullyFixed → fpf-rep or nono-rep
-- ===========================================================================

/-! ## the main-implication bridge

If we can produce an exact representative `f` of `G` whose fix points all lie
outside `fullyFixed G`, then `G` is fpf-representable or nono-representable.
The dichotomy:

 - `f` has no fix point ⇒ `f` is fpf ⇒ `FPFRepresentable G`.
 - `f` has at least one fix point, all outside `fullyFixed G`
 ⇒ `NoNoType f` via `NoNoType_iff_fix_disjoint_fullyFixed`
 ⇒ `NoNoRepresentable G`.
-/

theorem fpf_or_nono_representable_of_exact_no_fullyFixed_fixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    (h : ∃ f : BoolSeq n → BoolSeq n,
            Sym f = G ∧ ∀ x, f x = x → x ∉ fullyFixed G) :
    FPFRepresentable G ∨ NoNoRepresentable G := by
  obtain ⟨f, hSym, hNoFullFix⟩ := h
  by_cases hfix : ∃ x, f x = x
  · -- has a fix point; all such fix points avoid fullyFixed G ⇒ NoNoType
    right
    refine ⟨f, hSym, ?_⟩
    exact (NoNoType_iff_fix_disjoint_fullyFixed (f := f) (G := G) hSym).2
      ⟨hfix, hNoFullFix⟩
  · -- no fix point ⇒ f is fpf
    left
    refine ⟨f, hSym, ?_⟩
    intro x hx
    exact hfix ⟨x, hx⟩

end BooleanQ2

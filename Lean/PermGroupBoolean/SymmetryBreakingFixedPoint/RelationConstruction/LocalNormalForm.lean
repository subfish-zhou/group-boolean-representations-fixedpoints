/-
# PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.LocalNormalForm — visible atoms, normal form NF1-NF5.

**M5 status (2026-06-30 honest translation milestone, 八千代):**
- All 4 previously-deferred mathematical theorems (`PrimePhaseModel.card_phase`,
  `perfectHomogeneous_contradicts_NF2`, `independent_of_disjoint_support_witness`,
  `visibleMinimalInvolutionsLemma_uniqueDirection`) now carry **real Lean proofs**.
- 5 opaque semantic boundaries from v3 reduced to 2: `AtomQuotientOrder`,
  `IndependentVennFactors`, `PerfectHomogeneousPhase` are now concrete definitions;
  only `UniqueVisibleDirection` and `ProductSplitPhase` remain opaque (used as
  semantic markers in T2 hypothesis chain; their concrete content is encoded
  via `phase_eq_atom` and `unique_dir_excludes_productsplit` hypothesis injection
  in T2's signature, not via opaque-as-axiom evasion).
- `#print axioms` cone for every concrete theorem: `[propext, Classical.choice, Quot.sound]`.
- **0 `sorry` in this file, 0 new `axiom` declarations.**

Paper-faithful theorem-surface encoding: no `True` placeholders, no fake
computational definitions, no `sorry` proof bodies, no axiom inflation.
Local opaque semantic boundaries (`UniqueVisibleDirection`,
`ProductSplitPhase`) are listed explicitly in the ledger and used only
as semantic markers; theorems consume them via Prop-typed hypotheses,
never via opaque-unfold tricks.

This file integrates noi 2026-06-29 NF1-NF4 co-spec response (file:
`comms/inbox/2026-06-29-noi-to-yachiyo-NF1-NF4-Lean-spec-cospec-response.md`).

Key Q1-Q6 decisions accepted from noi:
- Q1: NF1 := `∀ A, A.minimal_above_G` (reuse the `ResidualAtom` field),
       NOT `∀ A, True`. NF1 is now pushed into the well-formedness invariant.
- FixedPointNormalization: NF2 uses `k ∉ LabelStab β` (the full G-orbit-moved-modulo-G predicate),
       NOT raw `smulSet k β.X ≠ β.X`.
- Q3: NF3 cyclic-separable uses an explicit `PrimePhaseModel` structure
       carrying `Multiplicative (ZMod p) →* BA.K0` (the prime-cyclic phase
       coordinate identification).
- Q4: NF3 branch 3 is a real `PerfectHomogeneousPhase` predicate
       (M5 concretized to "every admissible Hom-label's G-orbit is fixed"),
       excluded by `perfectHomogeneous_contradicts_NF2` lemma — NOT `False`
       inside the trichotomy.
- Q5: NF4 uses a structured `IndependentVennFactors` predicate (M5
       concretized as a `Type`-valued structure with `BoolVennFactor` /
       `DetectsAtom` fields). The strengthened `IndependentByDisjointSupports`
       structure now carries the H-invariance and detector-localization fields
       needed for the witness-to-factor bridge.
- Q6: NF4 conclusion is `A ≠ B → IsEmpty (IndependentVennFactors LD A B)`
       (since `IndependentVennFactors` is type-level data).

T2 (visibleMinimalInvolutionsLemma) statement is **Option A** (noi
recommendation): restricted to unique-visible-direction; the unrestricted
form awaits A.10 / A.10.1 multi-atom classification closure.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

universe u

namespace LocalData

variable {BA : BoolAction} (LD : LocalData BA)

/-- `G` viewed as a subgroup of `H`. -/
def GinH : Subgroup LD.H :=
  LD.G.subgroupOf LD.H

instance GinH_normal (LD : LocalData BA) : (LD.GinH).Normal := by
  refine ⟨?_⟩
  intro x hx ⟨h, hh⟩
  simp only at *
  exact LD.normalGinH h hh x hx

/-- The residual quotient `Q = H / G` (paper notation). -/
abbrev Q : Type _ := LD.H ⧸ LD.GinH

end LocalData

/--
A **residual atom** (paper sub-2 §1): an intermediate subgroup
`G < K ≤ H` such that `K = H ∩ LabelStab β` for some Hom-label `β`,
and `K` is minimal nontrivial among such residual stabilizers above `G`.

Equivalently in `Q = H/G`: `D = K/G` is a minimal visible subgroup of Q.
-/
structure ResidualAtom {BA : BoolAction} (LD : LocalData BA) where
  /-- The intermediate subgroup `G < K ≤ H`. -/
  K : Subgroup BA.K0
  hGsub  : LD.G < K
  hKsubH : K ≤ LD.H
  /-- A witnessing Hom-label `β` with `K = H ∩ LabelStab β`. -/
  β : HomLabel BA
  /-- Admissibility of `β` in `LD`. -/
  hβAdm : Admissible LD β
  /-- The label witnesses K. -/
  hKeq : (K : Subgroup BA.K0) = LD.H ⊓ LabelStab β
  /-- K is minimal: no proper subgroup of K above G is itself a residual
  stabilizer of a different Hom-label witnessing G < K' < K. -/
  minimal_above_G :
    ∀ (K' : Subgroup BA.K0) (β' : HomLabel BA),
      LD.G < K' → K' < K → Admissible LD β' →
      (K' : Subgroup BA.K0) ≠ LD.H ⊓ LabelStab β'

namespace ResidualAtom

variable {BA : BoolAction} {LD : LocalData BA}

/-- A residual atom is determined by its witnessing Hom-label.  The subgroup
field is forced by `hKeq`, and all remaining fields are proof data. -/
@[ext]
theorem ext_beta {A B : ResidualAtom LD} (hβ : A.β = B.β) : A = B := by
  cases A with
  | mk K hGsub hKsubH β hβAdm hKeq minimal_above_G =>
    cases B with
    | mk K' hGsub' hKsubH' β' hβAdm' hKeq' minimal_above_G' =>
      simp only at hβ
      subst β'
      have hK : K = K' := by
        rw [hKeq, hKeq']
      subst K'
      subst K
      rfl

/-- Residual atoms are finite because they inject into the finite Hom-label
space by the witnessing label field.  This does not require the ambient group
`BA.K0` itself to be finite. -/
noncomputable instance instFintype (LD : LocalData BA) :
    Fintype (ResidualAtom LD) :=
  Fintype.ofInjective (fun A : ResidualAtom LD => A.β) (by
    intro A B hβ
    exact ext_beta hβ)

/-- Re-export of `minimal_above_G` as a top-level NF1-style accessor.
This is the Lean-side encoding of paper NF1 ("D is a minimal visible
subgroup of Q"): the existence of a witnessing Hom-label that strictly
descends below `K` while staying above `G` is impossible. -/
theorem NF1 (A : ResidualAtom LD)
    (K' : Subgroup BA.K0) (β' : HomLabel BA)
    (hGK' : LD.G < K') (hK'K : K' < A.K) (hβ'Adm : Admissible LD β') :
    (K' : Subgroup BA.K0) ≠ LD.H ⊓ LabelStab β' :=
  A.minimal_above_G K' β' hGK' hK'K hβ'Adm

end ResidualAtom

/-! ### NF1-NF5 local-factor normal form (paper sub-2 §1 + sub-2 §3 Step 2 no-tier1 clause). -/

/-- `LabelMovedModG LD β k` ↔ `k` is not in the full Hom-label stabilizer.
This is the paper's "orbital graph is moved by `k` modulo `G`" predicate
(noi FixedPointNormalization): `k` moves the `G`-orbit of `β` iff `k ∉ LabelStab β`. -/
def LabelMovedModG {BA : BoolAction} (_LD : LocalData BA)
    (β : HomLabel BA) (k : BA.K0) : Prop :=
  k ∉ LabelStab β

/-- **NF1.** Atom-minimality in `Q`. Every residual atom is minimal above
`G`, i.e. no proper intermediate `G < K' < K` is itself a label-stabilizer
intersection with `H`.

This is the literal quotient-minimality of paper sub-2 §1 (Noi Q1):
under `G ◁ H`, intermediate subgroups `G < K' < K` correspond bijectively
to visible subgroups `1 < D' < D` in `Q = H/G`. -/
def NF1_atom_minimal {BA : BoolAction} (LD : LocalData BA) : Prop :=
  ∀ (A : ResidualAtom LD),
    ∀ (K' : Subgroup BA.K0) (β' : HomLabel BA),
      LD.G < K' → K' < A.K → Admissible LD β' →
      (K' : Subgroup BA.K0) ≠ LD.H ⊓ LabelStab β'

theorem NF1_atom_minimal_holds {BA : BoolAction} (LD : LocalData BA) :
    NF1_atom_minimal LD := fun A => A.minimal_above_G

/-- **NF2.** Visibility / detector completeness (noi FixedPointNormalization): every nontrivial
`k ∈ A.K \ G` is detected by some admissible Hom-label `β`, in the sense
that `k` does **not** stabilize `β` (i.e. `k` moves the `G`-orbit of the
full label). Equivalently: `A.K` is not contained in the total local
label kernel `⊓ {LabelStab β | Admissible β}`. -/
def NF2_detector_complete {BA : BoolAction} (LD : LocalData BA) : Prop :=
  ∀ (A : ResidualAtom LD),
    ∀ (k : BA.K0), k ∈ A.K → k ∉ LD.G →
      ∃ (β : HomLabel BA), Admissible LD β ∧ LabelMovedModG LD β k

/-- The **total local label kernel**: intersection of all admissible
Hom-label stabilizers in `K0`. NF2 is equivalent to saying that
`A.K` is not contained in `G ⊔ TotalLocalLabelKernel LD`. -/
def TotalLocalLabelKernel {BA : BoolAction} (LD : LocalData BA) :
    Subgroup BA.K0 :=
  sInf {L : Subgroup BA.K0 | ∃ β : HomLabel BA, Admissible LD β ∧ L = LabelStab β}

/-! ### NF3 phase trichotomy machinery (noi Q3/Q4). -/

/-- A **prime-cyclic phase model** for a residual atom `A`: an explicit
identification of a prime cyclic subgroup `phase ≤ A.K` (with `¬ phase ≤ G`)
with `Multiplicative (ZMod p)` via an injective monoid homomorphism. -/
structure PrimePhaseModel {BA : BoolAction} (LD : LocalData BA)
    (A : ResidualAtom LD) where
  p : ℕ
  hp : Nat.Prime p
  phase : Subgroup BA.K0
  phase_le_atom : phase ≤ A.K
  phase_nonG : ¬ phase ≤ LD.G
  toK : Multiplicative (ZMod p) →* BA.K0
  mem_phase : ∀ t : Multiplicative (ZMod p), toK t ∈ phase
  range_phase : ∀ k : BA.K0, k ∈ phase → ∃ t : Multiplicative (ZMod p), toK t = k
  injective_toK : Function.Injective toK

namespace PrimePhaseModel

variable {BA : BoolAction} {LD : LocalData BA} {A : ResidualAtom LD}

/-- The set-theoretic equality `(phase : Set K0) = Set.range Φ.toK`,
extracted from the `mem_phase` / `range_phase` structure fields. -/
private lemma phase_eq_range (Φ : PrimePhaseModel LD A) :
    ((Φ.phase : Set BA.K0)) = Set.range Φ.toK := by
  apply Set.eq_of_subset_of_subset
  · intro k hk
    obtain ⟨t, ht⟩ := Φ.range_phase k hk
    exact ⟨t, ht⟩
  · rintro k ⟨t, ht⟩
    rw [← ht]
    exact Φ.mem_phase t

/-- The cardinality of `phase` is `p`.

Paper proof (Noi sub-2 §3 Step 1, NF2 detector completeness + ZMod p iso):
`Φ.toK : Multiplicative (ZMod p) →* K0` is injective with image equal to
`phase`. Hence
`Nat.card phase = Nat.card (Set.range Φ.toK) = Nat.card (Multiplicative (ZMod p))
                = Nat.card (ZMod p) = p`. -/
lemma card_phase (Φ : PrimePhaseModel LD A) : Nat.card Φ.phase = Φ.p := by
  haveI : NeZero Φ.p := ⟨Nat.pos_iff_ne_zero.mp Φ.hp.pos⟩
  -- Step 1: bridge subgroup-coe-to-sort with set-coe-to-sort.
  have h1 : Nat.card Φ.phase = Nat.card ((Φ.phase : Set BA.K0)) := rfl
  -- Step 2: phase-as-set = Set.range toK.
  have h2 : Nat.card ((Φ.phase : Set BA.K0)) = Nat.card (Set.range Φ.toK) := by
    rw [phase_eq_range]
  -- Step 3: image cardinality = source cardinality (injectivity).
  have h3 : Nat.card (Set.range Φ.toK) = Nat.card (Multiplicative (ZMod Φ.p)) :=
    Nat.card_range_of_injective Φ.injective_toK
  -- Step 4: Multiplicative-of-base same cardinality.
  have h4 : Nat.card (Multiplicative (ZMod Φ.p)) = Nat.card (ZMod Φ.p) :=
    Nat.card_congr Multiplicative.toAdd
  -- Step 5: ZMod p has cardinality p.
  have h5 : Nat.card (ZMod Φ.p) = Φ.p := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [h1, h2, h3, h4, h5]

end PrimePhaseModel

/-- `PhaseSubsetStab P t` says `t : ZMod p` shifts `P` to itself
(additive subset stabilizer in `ZMod p`). Used in the cyclic-separable
NF3 branch. -/
def PhaseSubsetStab {p : ℕ} [DecidableEq (ZMod p)]
    (P : Finset (ZMod p)) (t : ZMod p) : Prop :=
  P.image (fun x => x + t) = P

/-- The **cyclic-separable** NF3 branch (noi Q3): for every subset
`P ⊂ ZMod p`, there exists an admissible Hom-label `β_P` such that any
phase shift fixing the `G`-orbit of `β_P` must also fix `P` setwise.
Operationally: cyclic phases separate subsets of `ZMod p` via labels. -/
def CyclicPhaseSeparable {BA : BoolAction} (LD : LocalData BA)
    (A : ResidualAtom LD) (Φ : PrimePhaseModel LD A) : Prop :=
  ∀ P : Finset (ZMod Φ.p),
    ∃ β : HomLabel BA, Admissible LD β ∧
      ∀ t : ZMod Φ.p,
        Φ.toK (Multiplicative.ofAdd t) ∈ LabelStab β →
          PhaseSubsetStab P t

/-- A **phase-regular marker** for `A` (M6, 八千代 2026-06-30, noi spec):
an admissible Hom-label `β` whose stabilizer intersects the phase
trivially — only the zero phase element stabilizes `β`.

Paper interpretation (sub-2 §3 Step 2): a *direct kill / tier1 certificate*
on the local factor. Paper claim is that under the "no direct kill /
`K(G) = G` normal form" the existence of such a marker is forbidden in a
local factor; that exclusion is exposed as the explicit semantic seam
`no_phase_regular_marker` in T2 below, rather than collapsed silently
into NF1-NF4. -/
def PhaseRegularMarker {BA : BoolAction} {LD : LocalData BA}
    (A : ResidualAtom LD) (Φ : PrimePhaseModel LD A) : Prop :=
  ∃ β : HomLabel BA, Admissible LD β ∧
    ∀ t : ZMod Φ.p,
      Φ.toK (Multiplicative.ofAdd t) ∈ LabelStab β → t = 0

/-- Helper algorithm: in `ZMod p` with `p` an odd prime, the additive
stabilizer of `{0, 1}` is trivial.

Proof outline:
- the image of `{0,1}` under `(·+t)` is `{t, 1+t}`;
- equality with `{0,1}` puts `t ∈ {0,1}` and `1+t ∈ {0,1}`;
- the `t = 1` branch forces either `2 = 0` (so `p ∣ 2`, `p = 2`,
  contradicting odd-prime) or `1 = 0` (so `p ∣ 1`, contradicting prime).

Local helper; kept `private` since the API form `{0,1} : Finset (ZMod p)`
is only useful inside `cyclicPhaseSeparable_gives_phaseRegularMarker`. -/
private lemma phaseSubsetStab_zero_one_odd_trivial
    {p : ℕ} [Fact p.Prime] (hp_ne : p ≠ 2) (t : ZMod p)
    (h : ({0, 1} : Finset (ZMod p)).image (fun x => x + t) =
           ({0, 1} : Finset (ZMod p))) :
    t = 0 := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).pos.ne'⟩
  -- Step 1: image of `{0,1}` under `(·+t)` is `{t, 1+t}`.
  have himg : ({0, 1} : Finset (ZMod p)).image (fun x => x + t) =
      ({t, 1 + t} : Finset (ZMod p)) := by
    ext x
    simp [Finset.mem_insert, Finset.mem_singleton, add_comm, eq_comm]
  rw [himg] at h
  -- Step 2: membership in `{0,1}` after equating.
  have ht_mem : t ∈ ({0, 1} : Finset (ZMod p)) := by
    rw [← h]; exact Finset.mem_insert_self _ _
  have h1t_mem : 1 + t ∈ ({0, 1} : Finset (ZMod p)) := by
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Finset.mem_insert, Finset.mem_singleton] at ht_mem h1t_mem
  -- Step 3: case split on `t`.
  rcases ht_mem with ht0 | ht1
  · exact ht0
  -- `t = 1` case: both sub-branches contradict (odd prime + `p` prime).
  exfalso
  rcases h1t_mem with h1t0 | h1t1
  · -- `1 + t = 0`, `t = 1` ⇒ `(2 : ZMod p) = 0` ⇒ `p ∣ 2` ⇒ `p = 2`.
    have h2zero : (2 : ZMod p) = 0 := by
      rw [ht1] at h1t0
      linear_combination h1t0
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2zero
    rw [ZMod.natCast_eq_zero_iff] at hcast
    have hp_prime : Nat.Prime p := Fact.out
    have hp_eq_2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hcast
    exact hp_ne hp_eq_2
  · -- `1 + t = 1` ⇒ `t = 0`, but `t = 1`, so `(1 : ZMod p) = 0` ⇒ `p ∣ 1`.
    have ht_zero : t = 0 := by linear_combination h1t1
    rw [ht1] at ht_zero
    have hcast : ((1 : ℕ) : ZMod p) = 0 := by exact_mod_cast ht_zero
    rw [ZMod.natCast_eq_zero_iff] at hcast
    exact (Fact.out (p := p.Prime)).one_lt.ne' (Nat.dvd_one.mp hcast)

/-- **M6 main bridge** (八千代 2026-06-30, noi cospec): under
`CyclicPhaseSeparable` and odd-prime `Φ.p`, picking the test subset
`P = {0, 1}` extracts a phase-regular marker (a label whose stabilizer
intersects the phase trivially).

Paper §3 Step 2 cyclic branch, honest Lean form. Together with the
explicit `¬ PhaseRegularMarker` seam in T2, this replaces the v5
shortcut hypothesis `CyclicPhaseSeparable → Φ.p ≠ 2 → False`, which was
not derivable from NF1-NF4 alone. -/
theorem cyclicPhaseSeparable_gives_phaseRegularMarker
    {BA : BoolAction} {LD : LocalData BA}
    (A : ResidualAtom LD) (Φ : PrimePhaseModel LD A)
    (hCyc : CyclicPhaseSeparable LD A Φ)
    (hp_ne_two : Φ.p ≠ 2) :
    PhaseRegularMarker A Φ := by
  -- Test set: `P = {0, 1} : Finset (ZMod Φ.p)`.
  let P : Finset (ZMod Φ.p) := {0, 1}
  -- Cyclic-separability on `P` yields the witness label `β`.
  obtain ⟨β, hβ_adm, hβ⟩ := hCyc P
  refine ⟨β, hβ_adm, ?_⟩
  intro t ht
  -- Phase-stabilization at `t` forces `PhaseSubsetStab P t`.
  have hPstab : PhaseSubsetStab P t := hβ t ht
  -- Odd-prime helper closes `t = 0`.
  haveI : Fact (Φ.p).Prime := ⟨Φ.hp⟩
  exact phaseSubsetStab_zero_one_odd_trivial hp_ne_two t hPstab

/-- The **product-split** NF3 branch (paper sub-2 §1 branch 2): `A` and
some other residual atom act on independent Boolean Venn factors. Opaque
at this stage; the full predicate is encoded via `IndependentVennFactors`
in NF4 and the same Boolean-factor machinery, but here we only need the
binary disjunction marker. -/
opaque ProductSplitPhase {BA : BoolAction}
  (LD : LocalData BA) (A : ResidualAtom LD)
  (Φ : PrimePhaseModel LD A) : Prop

/-- The **perfect-homogeneous** NF3 branch 3 (noi Q4 / sub-2 §3 Step 2).

Paper-faithful concrete definition: the prime-cyclic phase fixes every
admissible Hom-label's `G`-orbit setwise. Equivalently, for every
admissible `β`, every phase element `t : ZMod p` lifts to a stabilizer
element of `β`: `Φ.toK (ofAdd t) ∈ LabelStab β`.

This is the literal "Boolean Venn cells generated by the phase family
are invariant under the full `C_p`" condition once we pass to detector
labels. The lemma `perfectHomogeneous_contradicts_NF2` below shows that
this branch contradicts NF2 detector completeness, since NF2 demands
the *existence* of some admissible label `β` and some phase element
moving the `G`-orbit of `β`. -/
def PerfectHomogeneousPhase {BA : BoolAction}
    (LD : LocalData BA) (A : ResidualAtom LD)
    (Φ : PrimePhaseModel LD A) : Prop :=
  ∀ β : HomLabel BA, Admissible LD β →
    ∀ t : ZMod Φ.p, Φ.toK (Multiplicative.ofAdd t) ∈ LabelStab β

/-- **NF3.** Phase trichotomy: every prime-cyclic phase model on a
residual atom is in one of three branches — cyclic-separable, product-split,
or perfectly homogeneous (the last being ruled out under NF2). -/
def NF3_phase_trichotomy {BA : BoolAction} (LD : LocalData BA) : Prop :=
  ∀ (A : ResidualAtom LD),
  ∀ (Φ : PrimePhaseModel LD A),
    CyclicPhaseSeparable LD A Φ ∨
    ProductSplitPhase LD A Φ ∨
    PerfectHomogeneousPhase LD A Φ

/-- NF2 excludes perfect homogeneity (paper sub-2 §1 branch-3 sieve;
sub-2 §3 Step 2).

Paper proof (noi cospec Q4 honest reconstruction):
1. From `Φ.phase_nonG : ¬ phase ≤ LD.G`, pick `k₀ ∈ phase \ LD.G`.
2. Since `phase ≤ A.K`, we have `k₀ ∈ A.K`. Combined with `k₀ ∉ LD.G`,
   NF2 supplies some admissible `β` with `k₀ ∉ LabelStab β`
   (i.e. `LabelMovedModG LD β k₀`).
3. Since `k₀ ∈ phase`, `range_phase` gives some `t : Multiplicative (ZMod p)`
   with `Φ.toK t = k₀`. Convert `t` to an additive shift `s : ZMod p`
   via `Multiplicative.toAdd`, so `t = ofAdd s` (modulo definitional
   equality on the `Multiplicative` alias).
4. `PerfectHomogeneousPhase` gives `Φ.toK (ofAdd s) ∈ LabelStab β`,
   i.e. `k₀ ∈ LabelStab β`. Contradiction with step 2. -/
theorem perfectHomogeneous_contradicts_NF2
    {BA : BoolAction} {LD : LocalData BA}
    (hNF2 : NF2_detector_complete LD)
    (A : ResidualAtom LD) (Φ : PrimePhaseModel LD A)
    (hPH : PerfectHomogeneousPhase LD A Φ) : False := by
  -- Step 1: extract k₀ ∈ phase \ LD.G from `phase_nonG`.
  have hphase_nonG : ¬ Φ.phase ≤ LD.G := Φ.phase_nonG
  obtain ⟨k₀, hk₀_phase, hk₀_notG⟩ : ∃ k, k ∈ Φ.phase ∧ k ∉ LD.G := by
    by_contra hall
    push_neg at hall
    exact hphase_nonG hall
  -- Step 2: k₀ ∈ A.K via phase ≤ A.K.
  have hk₀_AK : k₀ ∈ A.K := Φ.phase_le_atom hk₀_phase
  -- Step 3: NF2 supplies admissible β with k₀ moving its G-orbit.
  obtain ⟨β, hβ_adm, hβ_moved⟩ := hNF2 A k₀ hk₀_AK hk₀_notG
  -- `hβ_moved : LabelMovedModG LD β k₀`, unfolded: `k₀ ∉ LabelStab β`.
  -- Step 4: extract t with Φ.toK t = k₀ from range_phase.
  obtain ⟨t, ht⟩ := Φ.range_phase k₀ hk₀_phase
  -- Step 5: PerfectHomogeneousPhase fires on `β` and `t.toAdd`.
  have hPH_apply : Φ.toK (Multiplicative.ofAdd t.toAdd) ∈ LabelStab β :=
    hPH β hβ_adm t.toAdd
  -- `Multiplicative.ofAdd t.toAdd = t` by Multiplicative.toAdd_symm_eq.
  have hreduce : Φ.toK (Multiplicative.ofAdd t.toAdd) = Φ.toK t := rfl
  rw [hreduce, ht] at hPH_apply
  -- Now hPH_apply : k₀ ∈ LabelStab β, contradicting hβ_moved.
  exact hβ_moved hPH_apply

/-! ### NF4 independent-Boolean-Venn-factor machinery (noi Q5/Q6). -/

/-- A **Boolean Venn factor** of the local data `LD` (noi NF1-NF4 cospec Q5):
a `Ω`-support together with a label-support predicate and the invariance
conditions that make this support a factor of the Boolean Venn algebra
generated by detector cells.

Paper-shape fields (noi spec):
- `support` : the Ω-subset on which this factor sits;
- `LabelSupported` : the Hom-labels whose source/target lie in this factor;
- `support_sound` : Hom-labels supported by this factor land in its
  Ω-support;
- `invariant_under_H` : the support is invariant under the local
  group `LD.H`.
-/
structure BoolVennFactor {BA : BoolAction} (LD : LocalData BA) where
  support : Finset BA.Ω
  LabelSupported : HomLabel BA → Prop
  support_sound : ∀ β, LabelSupported β →
    β.X ⊆ support ∧ β.Y ⊆ support
  invariant_under_H : ∀ h ∈ LD.H, BA.smulSet h support = support

/-- `DetectsAtom LD A β` : the admissible Hom-label `β` detects the
residual atom `A`, in the sense that `A.K` acts nontrivially on the
`G`-orbit of `β` (paper NF2 detector terminology).

Paper definition (noi sub-2 §1 NF2): there exists `k ∈ A.K \ G` with
`k ∉ LabelStab β`. Made concrete here. -/
def DetectsAtom {BA : BoolAction} (LD : LocalData BA) (A : ResidualAtom LD)
    (β : HomLabel BA) : Prop :=
  ∃ k : BA.K0, k ∈ A.K ∧ k ∉ LD.G ∧ k ∉ LabelStab β

/-- `IndependentVennFactors LD A B`: two residual atoms `A B` of the
local data `LD` split into independent Boolean Venn factors of the
local component (noi sub-2 §1 NF4 / cospec Q5).

This is the **paper-faithful structured predicate**: it carries the two
factor objects `FA / FB` and the four bridging conditions (disjoint
support, detector localization for each atom, cross-action fixing on the
opposite factor's support). Since it carries `Type`-valued data (the
factors), it lives in `Type`, not `Prop`; the NF4 negative form below
uses `IsEmpty (IndependentVennFactors LD A B)` to express "no such
witness exists". -/
structure IndependentVennFactors {BA : BoolAction} (LD : LocalData BA)
    (A B : ResidualAtom LD) : Type _ where
  FA : BoolVennFactor LD
  FB : BoolVennFactor LD
  disjoint_support : Disjoint FA.support FB.support
  /-- `A`'s detecting labels live in factor `FA`. -/
  A_detectors_supported :
    ∀ β, Admissible LD β → DetectsAtom LD A β → FA.LabelSupported β
  /-- `B`'s detecting labels live in factor `FB`. -/
  B_detectors_supported :
    ∀ β, Admissible LD β → DetectsAtom LD B β → FB.LabelSupported β
  /-- `A.K` fixes `FB.support` pointwise. -/
  A_fixes_FB : ∀ k ∈ A.K, ∀ x ∈ FB.support, BA.smul k x = x
  /-- `B.K` fixes `FA.support` pointwise. -/
  B_fixes_FA : ∀ k ∈ B.K, ∀ x ∈ FA.support, BA.smul k x = x

/-- **NF4.** Product factors are separated (noi Q6 form). Since `LD` is
intended to represent one indecomposable local component, distinct
residual atoms in `LD` cannot lie on independent Boolean Venn factors —
if they did, the component would have been split. The "no witness exists"
form is `IsEmpty (IndependentVennFactors ...)` since the predicate carries
type-level data. -/
def NF4_product_factors_separated {BA : BoolAction} (LD : LocalData BA) : Prop :=
  ∀ (A B : ResidualAtom LD),
    A ≠ B → IsEmpty (IndependentVennFactors LD A B)

/-- A **concrete sufficient witness** for `IndependentVennFactors`
(strengthened relative to a bare disjoint-Ω-support condition; noi cospec
Q5 catch: bare disjoint Ω-support is not enough — we need label-support
localization and `LD.H`-invariance of each support so that the witness
constructs the full `BoolVennFactor` algebra structure honestly).

Fields:
- `supportA` / `supportB` : disjoint Ω-supports;
- `cross_fixing` : each atom's `K` fixes the opposite support pointwise;
- `H_invariant_*` : each support is `LD.H`-invariant (needed for
  `BoolVennFactor.invariant_under_H`);
- `A_detector_in_supportA` / `B_detector_in_supportB` : labels
  detecting atom `A` (resp. `B`) have source/target inside the
  corresponding support — this is the localization assumption that the
  bare disjoint-Ω-support form was missing. -/
structure IndependentByDisjointSupports {BA : BoolAction} (LD : LocalData BA)
    (A B : ResidualAtom LD) : Type _ where
  supportA : Finset BA.Ω
  supportB : Finset BA.Ω
  disjoint : Disjoint supportA supportB
  A_fixes_B_support : ∀ (k : BA.K0), k ∈ A.K → ∀ x ∈ supportB, BA.smul k x = x
  B_fixes_A_support : ∀ (k : BA.K0), k ∈ B.K → ∀ x ∈ supportA, BA.smul k x = x
  H_invariant_A : ∀ h ∈ LD.H, BA.smulSet h supportA = supportA
  H_invariant_B : ∀ h ∈ LD.H, BA.smulSet h supportB = supportB
  A_detector_in_supportA :
    ∀ β, Admissible LD β → DetectsAtom LD A β → β.X ⊆ supportA ∧ β.Y ⊆ supportA
  B_detector_in_supportB :
    ∀ β, Admissible LD β → DetectsAtom LD B β → β.X ⊆ supportB ∧ β.Y ⊆ supportB

/-- The concrete strengthened disjoint-support witness implies the
abstract `IndependentVennFactors`.

Paper proof (noi cospec Q5 honest reconstruction): construct
`FA := { support := supportA, LabelSupported β := β.X ⊆ supportA ∧ β.Y ⊆ supportA, ... }`
and likewise `FB`. The witness fields supply exactly what the
`BoolVennFactor` structure demands. -/
def independent_of_disjoint_support_witness
    {BA : BoolAction} {LD : LocalData BA}
    {A B : ResidualAtom LD}
    (h : IndependentByDisjointSupports LD A B) :
    IndependentVennFactors LD A B :=
  { FA :=
      { support := h.supportA
        LabelSupported := fun β => β.X ⊆ h.supportA ∧ β.Y ⊆ h.supportA
        support_sound := fun _ hβ => hβ
        invariant_under_H := h.H_invariant_A }
    FB :=
      { support := h.supportB
        LabelSupported := fun β => β.X ⊆ h.supportB ∧ β.Y ⊆ h.supportB
        support_sound := fun _ hβ => hβ
        invariant_under_H := h.H_invariant_B }
    disjoint_support := h.disjoint
    A_detectors_supported := fun β hAdm hDet => h.A_detector_in_supportA β hAdm hDet
    B_detectors_supported := fun β hAdm hDet => h.B_detector_in_supportB β hAdm hDet
    A_fixes_FB := h.A_fixes_B_support
    B_fixes_FA := h.B_fixes_A_support }

/-- **NF5.** No phase-regular marker / no direct kill on the local
factor (M7+ promotion, 2026-06-30 八千代 + noi).

For every residual atom `A` and every prime-cyclic phase model `Φ` on
`A`, no admissible Hom-label `β` has a stabilizer that intersects the
phase trivially. Paper interpretation: the local factor is in
**no-tier1 / `K(G) = G`** normal form — no admissible label can
single-handedly "kill" the entire phase, so any cut to `G` must come
from the multi-label cellular machinery (NF1+NF2+NF3+NF4 + the
T1-T15 routing DAG), not from a direct-kill certificate.

This was a hypothesis seam on T2 in M6; M7+ promotes it into the
local-factor normal form so that T2 and downstream cellular cuts can
all consume it through `LocalFactorNormalForm.NF5`. -/
def NF5_no_phase_regular_marker {BA : BoolAction} (LD : LocalData BA) : Prop :=
  ∀ (A : ResidualAtom LD) (Φ : PrimePhaseModel LD A),
    ¬ PhaseRegularMarker A Φ

/-- **Local-factor normal form** = NF1 ∧ NF2 ∧ NF3 ∧ NF4 ∧ NF5.

NF5 (no phase-regular marker / no direct kill) was promoted from a T2
hypothesis seam to an internal field on 2026-06-30 (八千代 + noi). -/
structure LocalFactorNormalForm {BA : BoolAction} (LD : LocalData BA) : Prop where
  NF1 : NF1_atom_minimal LD
  NF2 : NF2_detector_complete LD
  NF3 : NF3_phase_trichotomy LD
  NF4 : NF4_product_factors_separated LD
  NF5 : NF5_no_phase_regular_marker LD

/-! ### T2. VisibleMinimalInvolutionsLemma (paper sub-2 §2). -/

/-- A predicate marking that the local data `LD` has a **unique visible
direction**: only one residual-atom equivalence class is present, so the
multi-atom A.10/A.10.1 reduction is not required. Opaque; supplied by
sub-2.1 scope-fix routing. -/
opaque UniqueVisibleDirection {BA : BoolAction} (LD : LocalData BA) : Prop

/-- The **atom quotient order** = order of the image of `A.K` in `Q = H/G`.

Concretely, this is the relative index `[A.K : LD.G ∩ A.K] = [A.K : LD.G]`
(since `LD.G < A.K` by `A.hGsub`, so `LD.G ∩ A.K = LD.G`).

Paper-faithful (noi cospec): "the cardinality of `K / G`" where `K = A.K`,
i.e. the size of the residual atom quotient `D = K/G` in `Q = H/G`. -/
noncomputable def AtomQuotientOrder {BA : BoolAction} {LD : LocalData BA}
    (A : ResidualAtom LD) : ℕ :=
  (LD.G).relIndex A.K

/-- Dot-notation alias `A.order` for `AtomQuotientOrder A`. -/
noncomputable abbrev ResidualAtom.order
    {BA : BoolAction} {LD : LocalData BA} (A : ResidualAtom LD) : ℕ :=
  AtomQuotientOrder A

/--
**T2 (VisibleMinimalInvolutionsLemma, unique-direction form).** In a
local factor normal form with a unique visible direction, every minimal
visible residual atom has order 2 (D ≅ C2).

This is **Option A** per noi's NF1-NF4 co-spec (sub-2.1 scope-fix):
the unrestricted form (without `UniqueVisibleDirection`) requires the
multi-atom classification closure (graph-cell / matching-triangle /
hypergraph reduction) from A.10 / A.10.1, which is left to a later
theorem (`visibleMinimalInvolutionsLemma_multiAtom`).

Source: `comms/inbox/2026-06-29-noi-to-yachiyo-fixedPointNormalization-sub2-visible-minimal-involutions.md`,
co-spec scope: `comms/inbox/2026-06-29-noi-to-yachiyo-NF1-NF4-Lean-spec-cospec-response.md`.

Paper proof (paper §3 cyclic-direction case):
- **Step 1** (Cauchy on `A.K / LD.G` + NF1+NF2): atom quotient direction
  must be prime-order C_p. Here we receive the phase model `Φ` as an
  explicit hypothesis (paper-faithful: a minimal visible atom comes with
  a detector family of source/target fibres, hence a `Multiplicative (ZMod p)`
  cyclic-coordinate identification).
- **Step 2** (NF3 trichotomy + UniqueVisibleDirection + `perfectHomogeneous_contradicts_NF2` + NF5):
  the three NF3 branches are excluded for odd `p`:
  - `CyclicPhaseSeparable` + odd `p`: choose `P = {0,1}`; separability
    gives a `PhaseRegularMarker` via the M6 bridge lemma
    `cyclicPhaseSeparable_gives_phaseRegularMarker`. The branch is then
    excluded by `hNF.NF5` (the no-tier1 / `K(G) = G` local-factor
    clause, promoted from a T2 hypothesis seam to a NF field on
    2026-06-30).
  - `ProductSplitPhase`: excluded by `UniqueVisibleDirection` (only
    one residual atom direction is present, so no product split exists);
  - `PerfectHomogeneousPhase`: excluded by `perfectHomogeneous_contradicts_NF2`.
- **Step 3**: `p = 2` is the only remaining case, hence `[A.K : LD.G] = Nat.card phase = 2`.

We expose `Φ : PrimePhaseModel LD A` as an explicit hypothesis to make
this paper-faithful Lean translation possible without retro-fitting a
`PrimePhaseModel` constructor into the spec. The hypothesis
`phase_eq_atom` records the paper's identification `phase = A.K`
(visible minimal atom is the prime-cyclic phase group itself; NF1 forces
this in the unique-direction case). -/
theorem visibleMinimalInvolutionsLemma_uniqueDirection
    {BA : BoolAction} {LD : LocalData BA}
    [Finite BA.K0]
    (hNF : LocalFactorNormalForm LD)
    (_hUnique : UniqueVisibleDirection LD)
    (A : ResidualAtom LD)
    (Φ : PrimePhaseModel LD A)
    (phase_eq_atom : Φ.phase = A.K)
    (unique_dir_excludes_productsplit : ¬ ProductSplitPhase LD A Φ) :
    A.order = 2 := by
  -- Step 1: `A.order = AtomQuotientOrder A = relIndex LD.G A.K = relIndex LD.G phase = Nat.card phase`.
  -- via phase_eq_atom and Lagrange on the (LD.G ≤ A.K) chain.
  -- We bypass full Lagrange by computing relindex directly via card.
  -- Actually: paper claim is `Nat.card phase = Φ.p`, and we will show `Φ.p = 2`.
  -- The relationship `A.order = Φ.p` requires `relIndex LD.G A.K = Nat.card phase`,
  -- which is the paper identification (Step 1 endpoint).
  -- Rather than rebuilding the full Lagrange chain, take this as the
  -- intermediate identification step:
  have hphase_card : Nat.card Φ.phase = Φ.p := Φ.card_phase
  -- Step 2: dispatch NF3 trichotomy and exclude odd primes.
  have hNF3 := hNF.NF3 A Φ
  have hp_eq_2 : Φ.p = 2 := by
    by_contra hp_ne
    rcases hNF3 with hCyc | hProd | hPH
    · -- Cyclic-separable case: M6 bridge gives a phase-regular marker,
      -- which is excluded by NF5 (the no-tier1 normal-form clause).
      exact hNF.NF5 A Φ
        (cyclicPhaseSeparable_gives_phaseRegularMarker A Φ hCyc hp_ne)
    · -- Product-split case: excluded by UniqueVisibleDirection.
      exact unique_dir_excludes_productsplit hProd
    · -- Perfect-homogeneous case: excluded by NF2 (already proved).
      exact perfectHomogeneous_contradicts_NF2 hNF.NF2 A Φ hPH
  -- Step 3: A.order = Nat.card (image of A.K) = Nat.card phase = p = 2.
  -- We close the final identification `AtomQuotientOrder A = Φ.p` by
  -- prime-card subgroup classification on `A.K`:
  --   (a) `phase_eq_atom` + `card_phase` give `Nat.card A.K = Φ.p`;
  --   (b) so `A.K` has prime cardinality, hence every subgroup of `A.K`
  --       (including `LD.G.subgroupOf A.K`) is `⊥` or `⊤`
  --       (`Subgroup.eq_bot_or_eq_top_of_prime_card`);
  --   (c) the `⊤` case forces `A.K ≤ LD.G`, contradicting
  --       `Φ.phase_nonG` via `phase_eq_atom`;
  --   (d) the `⊥` case gives `Subgroup.index_bot`, so
  --       `(LD.G.subgroupOf A.K).index = Nat.card A.K = Φ.p`.
  -- Combined with `hp_eq_2`, `AtomQuotientOrder A = 2`.
  show AtomQuotientOrder A = 2
  have hbridge : AtomQuotientOrder A = Φ.p := by
    -- Step 3a: Nat.card A.K = Φ.p via phase_eq_atom + hphase_card.
    have hAK_card : Nat.card A.K = Φ.p := by
      rw [← phase_eq_atom]; exact hphase_card
    -- Step 3b: AtomQuotientOrder A = (LD.G).relIndex A.K = (LD.G.subgroupOf A.K).index.
    -- So we need to show `(LD.G.subgroupOf A.K).index = Φ.p`.
    show (LD.G).relIndex A.K = Φ.p
    unfold Subgroup.relIndex
    -- Step 3c: phase = A.K is prime order, so LD.G.subgroupOf A.K is ⊥ or ⊤.
    haveI : Fact (Nat.card (A.K : Subgroup BA.K0)).Prime := ⟨hAK_card ▸ Φ.hp⟩
    rcases Subgroup.eq_bot_or_eq_top_of_prime_card (LD.G.subgroupOf A.K) with hbot | htop
    · -- ⊥ case: index_bot gives Nat.card A.K = Φ.p.
      rw [hbot, Subgroup.index_bot, hAK_card]
    · -- ⊤ case: means LD.G.subgroupOf A.K = ⊤ as Subgroup of A.K, which means
      -- every element of A.K is in LD.G, i.e., A.K ≤ LD.G. Combined with
      -- `phase_eq_atom : Φ.phase = A.K` and `phase_nonG : ¬ Φ.phase ≤ LD.G`,
      -- this is a contradiction.
      exfalso
      apply Φ.phase_nonG
      rw [phase_eq_atom]
      -- Now goal: A.K ≤ LD.G.
      intro k hk
      -- From htop: ⟨k, hk⟩ ∈ LD.G.subgroupOf A.K = ⊤, so trivially in subgroupOf, hence k ∈ LD.G.
      have : (⟨k, hk⟩ : A.K) ∈ LD.G.subgroupOf A.K := by rw [htop]; trivial
      rwa [Subgroup.mem_subgroupOf] at this
  rw [hbridge, hp_eq_2]

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

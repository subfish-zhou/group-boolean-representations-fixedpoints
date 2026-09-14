/-
# SymmetryBreakingFixedPoint/BridgesLayer7.lean — BridgeB2Packet reduction via reserve-as-marker

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 17:35
Trigger: Layer 6 done, continue to Layer 7 (BridgeB2Packet reduction).

## Goal

Layer 7: reduce `BridgeB2Packet` (the B-2 side of SymmetryBreakingFixedPoint) to a small named
`Prop` packet using the existing `FixedPointNormalizationStrongerSymmetryBreakingFixedPoint.reserve_one_label_marker`
theorem as the mechanized engine.

## Structure

`reserve_one_label_marker` is `[✓ Lean-closed]`. It takes:

- explicit `G, U, F, C, A, R, α, f` data
- 8 preconditions (hGU, hCF, hA_nonempty, hA_out, hR_out, hRA_disj,
  hα_outcolor, hα_nonfixed)
- 3 breaking-witness hypotheses (hf_isGMap, hf_id_on_A, h_break_notU,
  h_break_graph, h_break_reserve)
- 1 exactness hypothesis (h_exact : stabSet U A ⊓ stabGraph U R α = G)

and produces `Sym f = G ∧ (∃ x ∈ A, f x = x ∧ x ∉ F)`.

The second conjunct is a **SymmetryBreakingFixedPoint witness**: `f x = x` (fix point) and `x ∉ F`
(hence there exists a σ ∈ Sym f = G with x.rightAct σ ≠ x, by the paper
convention that F is the fully-fixed set of Sym f). Thus
`SymmetryBreakingFixedPointType f` holds and `SymmetryBreakingFixedPointRepresentable G` follows.

The B-2 packet is exactly:

```
BridgeB2Packet := for every abstract cut in the RelationConstruction setup, the
                  reserve-as-marker preconditions are constructible from
                  the paper-side data (H = Z(A), the ground link, etc.).
```

Layer 7 formalizes this by:

1. Defining `ReserveMarkerPreconditionsPacket`: the aggregate `Prop` of
   "for every G, ∃ concrete (F, C, A, R, α, f) plus all 11 hypotheses".
2. Proving `bridgeB2Packet_of_markerPreconditions`: consuming the packet
   discharges `BridgeB2Packet`.
3. Composing with Layer 5 for the final `symmetryBreakingFixedPoint_of_paper_packets_full`.

## Reduction path (final)

```
BridgeB2Packet
  = ∀ G nontriv rep, ∀ BA LD, ∃ β CutsToG → SymmetryBreakingFixedPointRepresentable G

Layer 7 (this): ReserveMarkerPreconditionsPacket → BridgeB2Packet
```

The `ReserveMarkerPreconditionsPacket` captures the paper obligation of
"turn an abstract cut into a concrete reserve-as-marker configuration
in the natural BoolSeq n setup." This is the exact scope originally left
open as "noi paper-side reserve-as-marker reconstruction from tier-1 cut."
-/

import PermGroupBoolean.Core
import PermGroupBoolean.SymmetryBreakingFixedPoint.Bridges
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer1
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer2
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer5
import PermGroupBoolean.SymmetryBreakingFixedPoint.FixedPointNormalizationStrongerSymmetryBreakingFixedPoint
import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization
import PermGroupBoolean.SymmetryBreakingFixedPoint.B2Semantics
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open BooleanFixedPointSymmetry
open FixedPointNormalizationStrongerSymmetryBreakingFixedPoint (stabSet stabGraph)

universe u

/-! ### Layer 7: reserve-marker preconditions packet -/

/-- **Reserve-as-marker preconditions packet**.

Given a group `G ≤ Equiv.Perm (Fin n)` and a concrete symmetry-breaking fixed-point witness setup
`(F, C, A, R, α, f)`, this bundles the 11 hypotheses required by
`FixedPointNormalizationStrongerSymmetryBreakingFixedPoint.reserve_one_label_marker` to produce `Sym f = G` and a
SymmetryBreakingFixedPoint witness `∃ x ∈ A, f x = x ∧ x ∉ F`. -/
structure ReserveMarkerConfig {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) where
  /-- Ambient over-group. -/
  U : Subgroup (Equiv.Perm (Fin n))
  /-- Fully-fixed set of Sym f. -/
  F : Set (BoolSeq n)
  /-- Complement of F. -/
  C : Set (BoolSeq n)
  /-- Reserved orbit. -/
  A : Set (BoolSeq n)
  /-- Reserve tail. -/
  R : Set (BoolSeq n)
  /-- Alpha marker. -/
  α : BoolSeq n → BoolSeq n
  /-- Witness function. -/
  f : BoolSeq n → BoolSeq n

/-- The 11 preconditions bundled as a Prop. -/
structure ReserveMarkerHypotheses {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (cfg : ReserveMarkerConfig G) : Prop where
  hGU : G ≤ cfg.U
  hCF : cfg.C = cfg.Fᶜ
  hA_nonempty : cfg.A.Nonempty
  hA_out : cfg.A ⊆ cfg.C
  hR_out : cfg.R ⊆ cfg.C
  hRA_disj : Disjoint cfg.R cfg.A
  hα_outcolor : ∀ r ∈ cfg.R, cfg.α r ∈ cfg.C
  hα_nonfixed : ∀ r ∈ cfg.R, cfg.α r ≠ r
  hf_isGMap : IsGMap G cfg.f
  hf_id_on_A : ∀ x ∈ cfg.A, cfg.f x = x
  h_break_notU : ∀ σ : Equiv.Perm (Fin n), σ ∉ cfg.U →
      ∃ x : BoolSeq n, cfg.f (x.rightAct σ) ≠ (cfg.f x).rightAct σ
  h_exact : stabSet cfg.U cfg.A ⊓ stabGraph cfg.U cfg.R cfg.α = G
  h_break_graph : ∀ σ : Equiv.Perm (Fin n),
      σ ∈ cfg.U → σ ∈ stabSet cfg.U cfg.A → σ ∉ stabGraph cfg.U cfg.R cfg.α →
      ∃ x : BoolSeq n, cfg.f (x.rightAct σ) ≠ (cfg.f x).rightAct σ
  h_break_reserve : ∀ σ : Equiv.Perm (Fin n),
      σ ∈ cfg.U → σ ∉ stabSet cfg.U cfg.A →
      ∃ x : BoolSeq n, cfg.f (x.rightAct σ) ≠ (cfg.f x).rightAct σ
  /-- SymmetryBreakingFixedPointType clause 2: every fix point of f is moved by some σ ∈ Sym f. -/
  hSymmetryBreakingFixedPoint_move : ∀ x, cfg.f x = x → ∃ σ : Equiv.Perm (Fin n),
      σ ∈ Sym cfg.f ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x

/-! ### Layer 7 core: `reserve_one_label_marker` consumption -/

/-- **Layer 7 core theorem**: from `ReserveMarkerConfig` + `ReserveMarkerHypotheses`,
we get both parts of SymmetryBreakingFixedPointRepresentable: (i) `Sym f = G`, (ii) `SymmetryBreakingFixedPointType f`. -/
theorem symmetryBreakingFixedPointRepresentable_of_markerConfig {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (cfg : ReserveMarkerConfig G)
    (hyp : ReserveMarkerHypotheses G cfg) :
    SymmetryBreakingFixedPointRepresentable G := by
  -- Use reserve_one_label_marker to get Sym f = G + fix point witness.
  have hcore := FixedPointNormalizationStrongerSymmetryBreakingFixedPoint.reserve_one_label_marker
    G cfg.U cfg.F cfg.C cfg.A cfg.R cfg.α cfg.f
    hyp.hGU hyp.hCF hyp.hA_nonempty hyp.hA_out hyp.hR_out
    hyp.hRA_disj hyp.hα_outcolor hyp.hα_nonfixed
    hyp.hf_isGMap hyp.hf_id_on_A
    hyp.h_break_notU hyp.h_exact
    hyp.h_break_graph hyp.h_break_reserve
  obtain ⟨hSym, ⟨x, _hxA, hfx, _hxF⟩⟩ := hcore
  -- Build SymmetryBreakingFixedPointRepresentable = ∃ f, Sym f = G ∧ SymmetryBreakingFixedPointType f.
  refine ⟨cfg.f, hSym, ?_, ?_⟩
  · -- Clause 1: ∃ x, f x = x (from the fix-point conjunct).
    exact ⟨x, hfx⟩
  · -- Clause 2: every fix point is moved by some σ ∈ Sym f (packet-supplied).
    exact hyp.hSymmetryBreakingFixedPoint_move

/-! ### Layer 7 packet form -/

/-- **Reserve-marker preconditions packet** (Layer 7): for every representable
nontrivial G with an abstract RelationConstruction cut, there is a concrete
`ReserveMarkerConfig` + `ReserveMarkerHypotheses` witness.

This is the exact paper obligation for B-2: convert every abstract cut
into a concrete reserve-as-marker configuration on the natural
`BoolSeq n` setup. -/
def ReserveMarkerPreconditionsPacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : RelationConstruction.BoolAction.{0}) (LD : RelationConstruction.LocalData BA),
      (∃ β : RelationConstruction.HomLabel BA,
          RelationConstruction.Admissible LD β ∧ RelationConstruction.CutsToG LD β) →
      ∃ (cfg : ReserveMarkerConfig G), ReserveMarkerHypotheses G cfg

/-! ### Layer 7 semantic-transport reduction -/

/-- The one reserve-marker hypothesis not present in `ReserveMarkerSemantics`:
the SymmetryBreakingFixedPointType movement clause for every fixed point of the constructed map. -/
def ReserveMarkerSemanticsSymmetryBreakingFixedPointMove
    {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {BA : RelationConstruction.BoolAction} {LD : RelationConstruction.LocalData BA}
    {β : RelationConstruction.HomLabel BA}
    (S : ReserveMarkerSemantics G LD β) : Prop :=
  ∀ x, S.f x = x → ∃ σ : Equiv.Perm (Fin n),
    σ ∈ Sym S.f ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x

/-- A semantic reserve-marker construction packet.  Compared with
`ReserveMarkerPreconditionsPacket`, this is the sharper paper-side obligation:
for each abstract RelationConstruction cut label, construct the semantic transport record.
The exactness field in `ReserveMarkerHypotheses` is then derived by
`ReserveMarkerSemantics.h_exact_of_reserveMarkerSemantics`; it is not repeated
as a caller obligation. -/
def ReserveMarkerSemanticsPacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : RelationConstruction.BoolAction.{0}) (LD : RelationConstruction.LocalData BA)
      (β : RelationConstruction.HomLabel BA),
      RelationConstruction.Admissible LD β → RelationConstruction.CutsToG LD β →
      ∃ S : ReserveMarkerSemantics G LD β,
        ReserveMarkerSemanticsSymmetryBreakingFixedPointMove S

/-! ### A canonical semantic package from an existing symmetry-breaking fixed-point representative -/

/-- Any already-known symmetry-breaking fixed-point representative of `G` canonically yields a
`ReserveMarkerSemantics` record for any abstract RelationConstruction cut context.

This is not a proof of the B-2 construction from `CutsToG`; it is a useful
normal form for downstream finite cases.  Take `U = G`, use the fixed-point
set of the symmetry-breaking fixed-point map as `A`, and take an empty reserve graph `R`.  The graph
and reserve break obligations are then impossible cases, while the outside-`U`
break comes from `Sym f = G`. -/
theorem reserveMarkerSemantics_of_symmetryBreakingFixedPointRepresentable
    {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hSymmetryBreakingFixedPoint : SymmetryBreakingFixedPointRepresentable G)
    (BA : RelationConstruction.BoolAction.{0}) (LD : RelationConstruction.LocalData BA)
    (β : RelationConstruction.HomLabel BA) :
    ∃ S : ReserveMarkerSemantics G LD β,
      ReserveMarkerSemanticsSymmetryBreakingFixedPointMove S := by
  rcases hSymmetryBreakingFixedPoint with ⟨f, hSym, hSymmetryBreakingFixedPointType⟩
  let U : Subgroup (Equiv.Perm (Fin n)) := G
  let F : Set (BoolSeq n) := ∅
  let C : Set (BoolSeq n) := Set.univ
  let A : Set (BoolSeq n) := {x | f x = x}
  let R : Set (BoolSeq n) := ∅
  let α : BoolSeq n → BoolSeq n := id
  have hA_nonempty : A.Nonempty := by
    rcases hSymmetryBreakingFixedPointType.1 with ⟨x, hx⟩
    exact ⟨x, hx⟩
  have hA_stable :
      ∀ σ ∈ G, ∀ x : BoolSeq n, x ∈ A ↔ x.rightAct σ ∈ A := by
    intro σ hσ x
    constructor
    · intro hx
      change f (x.rightAct σ) = x.rightAct σ
      have hσSym : σ ∈ Sym f := by
        rw [hSym]
        exact hσ
      rw [hσSym x, hx]
    · intro hx
      change f x = x
      have hσinvSym : σ⁻¹ ∈ Sym f := by
        rw [hSym]
        exact G.inv_mem hσ
      have h := hσinvSym (x.rightAct σ)
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm] at h
      rw [hx, ← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm] at h
      exact h
  have hstabSet_eq : stabSet U A = G := by
    ext σ
    constructor
    · intro hσ
      exact hσ.1
    · intro hσ
      exact ⟨hσ, hA_stable σ hσ⟩
  have hstabGraph_empty_eq : stabGraph U R α = G := by
    ext σ
    constructor
    · intro hσ
      exact hσ.1
    · intro hσ
      refine ⟨hσ, ?_, ?_⟩
      · intro x
        simp [R]
      · intro x hx
        cases hx
  have h_exact : stabSet U A ⊓ stabGraph U R α = G := by
    ext σ
    constructor
    · intro hσ
      exact hσ.1.1
    · intro hσ
      exact Subgroup.mem_inf.mpr
        ⟨by rw [hstabSet_eq]; exact hσ,
         by rw [hstabGraph_empty_eq]; exact hσ⟩
  have hf_isGMap : IsGMap G f := by
    intro σ hσ x
    have hσSym : σ ∈ Sym f := by
      rw [hSym]
      exact hσ
    exact hσSym x
  have h_break_notU : ∀ σ : Equiv.Perm (Fin n), σ ∉ U →
      ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ := by
    intro σ hσU
    by_contra hnone
    have hσSym : σ ∈ Sym f := by
      intro x
      by_contra hx
      exact hnone ⟨x, hx⟩
    have hσG : σ ∈ G := by
      rw [← hSym]
      exact hσSym
    exact hσU hσG
  have h_break_graph : ∀ σ : Equiv.Perm (Fin n),
      σ ∈ U → σ ∈ stabSet U A → σ ∉ stabGraph U R α →
      ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ := by
    intro σ hσU _hσA hσGraph
    have : σ ∈ stabGraph U R α := by
      rw [hstabGraph_empty_eq]
      exact hσU
    exact False.elim (hσGraph this)
  have h_break_reserve : ∀ σ : Equiv.Perm (Fin n),
      σ ∈ U → σ ∉ stabSet U A →
      ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ := by
    intro σ hσU hσA
    have : σ ∈ stabSet U A := by
      rw [hstabSet_eq]
      exact hσU
    exact False.elim (hσA this)
  refine ⟨?S, ?_⟩
  · exact
      { U := U
        F := F
        C := C
        A := A
        R := R
        α := α
        f := f
        hGU := fun _ hσ => hσ
        hCF := by
          ext x
          simp [F, C]
        hA_nonempty := hA_nonempty
        hA_out := by
          intro x _hx
          simp [C]
        hR_out := by
          intro x hx
          cases hx
        hRA_disj := by
          simp [R]
        hα_outcolor := by
          intro r hr
          cases hr
        hα_nonfixed := by
          intro r hr
          cases hr
        hH_as_stabSet := stabSet U A
        hH_as_stabSet_eq := rfl
        hG_as_G := G
        hG_as_G_eq := rfl
        hLabelStab_as_stabGraph := stabGraph U R α
        hLabelStab_as_stabGraph_eq := rfl
        h_exact_transported := h_exact
        hf_isGMap := hf_isGMap
        hf_id_on_A := by
          intro x hx
          exact hx
        h_break_notU := h_break_notU
        h_break_graph := h_break_graph
        h_break_reserve := h_break_reserve }
  · intro x hx
    exact hSymmetryBreakingFixedPointType.2 x hx

/-! ### Atom-count split of the semantic construction obligation -/

/-- `ResidualAtomCount LD m` is the finite visible-residual-atom count
available in the current RelationConstruction encoding.  The paper notation `|Λ| = m` is not
a field of `RelationConstruction.LocalData`; the encoded atom object is
`RelationConstruction.ResidualAtom LD`, so this predicate makes the finite count explicit
instead of hiding a choice of `Fintype` instance in typeclass search. -/
def ResidualAtomCount {BA : RelationConstruction.BoolAction} (LD : RelationConstruction.LocalData BA)
    (m : ℕ) : Prop :=
  ∃ inst : Fintype (RelationConstruction.ResidualAtom LD),
    @Fintype.card (RelationConstruction.ResidualAtom LD) inst = m

/-- The residual-atom count attached to the canonical finite instance. -/
theorem residualAtomCount_card {BA : RelationConstruction.BoolAction}
    (LD : RelationConstruction.LocalData BA) :
    ResidualAtomCount LD (Fintype.card (RelationConstruction.ResidualAtom LD)) := by
  exact ⟨inferInstance, rfl⟩

/-- Semantic reserve-marker construction restricted to local windows with
exactly `m` encoded residual atoms. -/
def ReserveMarkerSemanticsAtomCountCasePacket (m : ℕ) : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : RelationConstruction.BoolAction.{0}) (LD : RelationConstruction.LocalData BA)
      (β : RelationConstruction.HomLabel BA),
      ResidualAtomCount LD m →
      RelationConstruction.Admissible LD β → RelationConstruction.CutsToG LD β →
      ∃ S : ReserveMarkerSemantics G LD β,
        ReserveMarkerSemanticsSymmetryBreakingFixedPointMove S

abbrev ReserveMarkerSemanticsCase0Packet : Prop :=
  ReserveMarkerSemanticsAtomCountCasePacket 0

abbrev ReserveMarkerSemanticsCase1Packet : Prop :=
  ReserveMarkerSemanticsAtomCountCasePacket 1

abbrev ReserveMarkerSemanticsCase2Packet : Prop :=
  ReserveMarkerSemanticsAtomCountCasePacket 2

abbrev ReserveMarkerSemanticsCase3Packet : Prop :=
  ReserveMarkerSemanticsAtomCountCasePacket 3

abbrev ReserveMarkerSemanticsCase4Packet : Prop :=
  ReserveMarkerSemanticsAtomCountCasePacket 4

/-- Explicit five-case form of the finite `|Λ| ≤ 4` residual-atom obligation.
The finer graph/action subclasses for each cardinality are not fields of
`RelationConstruction.LocalData`; they must be discharged inside the corresponding cardinality
case proof. -/
structure ReserveMarkerSemanticsSmallCasesPacket : Prop where
  case0 : ReserveMarkerSemanticsCase0Packet
  case1 : ReserveMarkerSemanticsCase1Packet
  case2 : ReserveMarkerSemanticsCase2Packet
  case3 : ReserveMarkerSemanticsCase3Packet
  case4 : ReserveMarkerSemanticsCase4Packet

/-- The small finite cases, grouped in the form most convenient for
composition.  The five named abbreviations above are the intended proof
targets when the cases are discharged one by one. -/
def ReserveMarkerSemanticsSmallAtomPacket : Prop :=
  ∀ m : ℕ, m ≤ 4 → ReserveMarkerSemanticsAtomCountCasePacket m

/-- The five explicit cardinality cases compose to the grouped small-atom
packet. -/
theorem reserveMarkerSemanticsSmallAtomPacket_of_cases
    (h : ReserveMarkerSemanticsSmallCasesPacket) :
    ReserveMarkerSemanticsSmallAtomPacket := by
  intro m hm
  interval_cases m
  · exact h.case0
  · exact h.case1
  · exact h.case2
  · exact h.case3
  · exact h.case4

/-- The general high-atom case.  This is the remaining paper §5.2/§6 reserve
geometry obligation after the finite `|Λ| ≤ 4` cases are split off. -/
def ReserveMarkerSemanticsLargeAtomPacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : RelationConstruction.BoolAction.{0}) (LD : RelationConstruction.LocalData BA)
      (β : RelationConstruction.HomLabel BA) (m : ℕ),
      ResidualAtomCount LD m → 5 ≤ m →
      RelationConstruction.Admissible LD β → RelationConstruction.CutsToG LD β →
      ∃ S : ReserveMarkerSemantics G LD β,
        ReserveMarkerSemanticsSymmetryBreakingFixedPointMove S

/-- Count availability for the encoded residual atoms.  This is separated
because `RelationConstruction.LocalData` does not carry a `Fintype` instance for residual atoms,
even though the intended paper applications are finite. -/
def ReserveMarkerSemanticsAtomCountAvailablePacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : RelationConstruction.BoolAction.{0}) (LD : RelationConstruction.LocalData BA)
      (β : RelationConstruction.HomLabel BA),
      RelationConstruction.Admissible LD β → RelationConstruction.CutsToG LD β →
      ∃ m : ℕ, ResidualAtomCount LD m

/-- The encoded residual atoms always have a finite count.  The proof is
independent of the semantic hypotheses; they remain in the packet only because
the packet is shaped for composition with the small/large semantic cases. -/
theorem reserveMarkerSemanticsAtomCountAvailable_closed :
    ReserveMarkerSemanticsAtomCountAvailablePacket := by
  intro _n _ G _hG_nontrivial _hRep BA LD β _hAdm _hCut
  exact ⟨Fintype.card (RelationConstruction.ResidualAtom LD), residualAtomCount_card LD⟩

/-- **Reserve-marker semantic construction packet, v2.**

This is a strictly split version of `ReserveMarkerSemanticsPacket`:

* `count_available` exposes the missing finite residual-atom count for the
  current abstract `LocalData`;
* `small_atoms` is the finite `|Λ| ≤ 4` construction target;
* `large_atoms` is the `|Λ| ≥ 5` construction target.

The theorem `reserveMarkerSemanticsPacket_of_v2` below proves that these
sharper sub-obligations compose back to the round-7c semantic packet. -/
structure ReserveMarkerSemanticsPacket_v2 : Prop where
  count_available : ReserveMarkerSemanticsAtomCountAvailablePacket
  small_atoms : ReserveMarkerSemanticsSmallAtomPacket
  large_atoms : ReserveMarkerSemanticsLargeAtomPacket

/-- The atom-count split packet implies the round-7c semantic packet. -/
theorem reserveMarkerSemanticsPacket_of_v2
    (h : ReserveMarkerSemanticsPacket_v2) :
    ReserveMarkerSemanticsPacket := by
  intro n _ G hG_nontrivial hRep BA LD β hAdm hCut
  obtain ⟨m, hm⟩ :=
    h.count_available G hG_nontrivial hRep BA LD β hAdm hCut
  rcases Nat.lt_or_ge m 5 with hSmall | hLarge
  · exact h.small_atoms m (Nat.lt_succ_iff.mp hSmall)
      G hG_nontrivial hRep BA LD β hm hAdm hCut
  · exact h.large_atoms G hG_nontrivial hRep BA LD β m hm hLarge hAdm hCut

/-- Named composition theorem for the `|Λ| ≤ 4` split plus the separate
`|Λ| ≥ 5` and count-availability obligations. -/
theorem reserveMarkerSemanticsPacket_of_smallLambda
    (hCount : ReserveMarkerSemanticsAtomCountAvailablePacket)
    (hSmall : ReserveMarkerSemanticsSmallAtomPacket)
    (hLarge : ReserveMarkerSemanticsLargeAtomPacket) :
    ReserveMarkerSemanticsPacket :=
  reserveMarkerSemanticsPacket_of_v2
    { count_available := hCount
      small_atoms := hSmall
      large_atoms := hLarge }

/-- Same as `reserveMarkerSemanticsPacket_of_smallLambda`, with the small
side supplied as the five explicit cardinality cases. -/
theorem reserveMarkerSemanticsPacket_of_smallLambda_cases
    (hCount : ReserveMarkerSemanticsAtomCountAvailablePacket)
    (hSmall : ReserveMarkerSemanticsSmallCasesPacket)
    (hLarge : ReserveMarkerSemanticsLargeAtomPacket) :
    ReserveMarkerSemanticsPacket :=
  reserveMarkerSemanticsPacket_of_smallLambda hCount
    (reserveMarkerSemanticsSmallAtomPacket_of_cases hSmall) hLarge

/-- The concrete `ReserveMarkerConfig` read off from a semantic-transport
record. -/
def reserveMarkerConfigOfSemantics
    {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {BA : RelationConstruction.BoolAction} {LD : RelationConstruction.LocalData BA}
    {β : RelationConstruction.HomLabel BA}
    (S : ReserveMarkerSemantics G LD β) : ReserveMarkerConfig G where
  U := S.U
  F := S.F
  C := S.C
  A := S.A
  R := S.R
  α := S.α
  f := S.f

/-- `ReserveMarkerSemantics` supplies every field of
`ReserveMarkerHypotheses`; exactness is the Layer-S rewrite theorem, and the
SymmetryBreakingFixedPoint movement clause is the separate `ReserveMarkerSemanticsSymmetryBreakingFixedPointMove`
obligation. -/
theorem reserveMarkerHypotheses_of_semantics
    {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {BA : RelationConstruction.BoolAction} {LD : RelationConstruction.LocalData BA}
    {β : RelationConstruction.HomLabel BA}
    (S : ReserveMarkerSemantics G LD β)
    (hMove : ReserveMarkerSemanticsSymmetryBreakingFixedPointMove S) :
    ReserveMarkerHypotheses G (reserveMarkerConfigOfSemantics S) where
  hGU := S.hGU
  hCF := S.hCF
  hA_nonempty := S.hA_nonempty
  hA_out := S.hA_out
  hR_out := S.hR_out
  hRA_disj := S.hRA_disj
  hα_outcolor := S.hα_outcolor
  hα_nonfixed := S.hα_nonfixed
  hf_isGMap := S.hf_isGMap
  hf_id_on_A := S.hf_id_on_A
  h_break_notU := S.h_break_notU
  h_exact := ReserveMarkerSemantics.h_exact_of_reserveMarkerSemantics S
  h_break_graph := S.h_break_graph
  h_break_reserve := S.h_break_reserve
  hSymmetryBreakingFixedPoint_move := hMove

/-- **Partial ReserveMarkerPreconditionsPacket proof.**  A
`ReserveMarkerSemanticsPacket` is enough to construct the concrete
`ReserveMarkerConfig` and all preconditions; the exactness field is proved by
the existing semantic rewrite theorem. -/
theorem reserveMarkerPreconditions_of_semantics
    (hSem : ReserveMarkerSemanticsPacket) :
    ReserveMarkerPreconditionsPacket := by
  intro n _ G hG_nontrivial hRep BA LD h_cut
  obtain ⟨β, hAdm, hCut⟩ := h_cut
  obtain ⟨S, hMove⟩ := hSem G hG_nontrivial hRep BA LD β hAdm hCut
  exact ⟨reserveMarkerConfigOfSemantics S,
    reserveMarkerHypotheses_of_semantics S hMove⟩

/-- Direct precondition-packet consumer for the split semantic packet. -/
theorem reserveMarkerPreconditions_of_semantics_v2
    (hSem : ReserveMarkerSemanticsPacket_v2) :
    ReserveMarkerPreconditionsPacket :=
  reserveMarkerPreconditions_of_semantics
    (reserveMarkerSemanticsPacket_of_v2 hSem)

/-- **Layer 7 composition**: from `ReserveMarkerPreconditionsPacket`, derive
`BridgeB2Packet`. -/
theorem bridgeB2Packet_of_markerPreconditions
    (hMarker : ReserveMarkerPreconditionsPacket) :
    BridgeB2Packet := by
  intro n _ G hG_nontrivial hRep BA LD h_cut
  obtain ⟨cfg, hyp⟩ := hMarker G hG_nontrivial hRep BA LD h_cut
  exact symmetryBreakingFixedPointRepresentable_of_markerConfig G cfg hyp

/-! ### Final SymmetryBreakingFixedPoint top theorem via all paper packets -/

/-- **The final Lean-side reduction of SymmetryBreakingFixedPoint**: assuming both paper packets
(`ReserveChooserPacket` for B-1 and `ReserveMarkerPreconditionsPacket` for
B-2), the UniversalSymmetryBreakingFixedPointRepresentability closes with standard axiom cone. -/
theorem symmetryBreakingFixedPoint_of_all_paper_packets
    (hReserve : ReserveChooserPacket)
    (hMarker : ReserveMarkerPreconditionsPacket) :
    UniversalSymmetryBreakingFixedPointRepresentability :=
  symmetryBreakingFixedPoint_of_paper_packets hReserve (bridgeB2Packet_of_markerPreconditions hMarker)

end PermGroupBoolean.SymmetryBreakingFixedPoint

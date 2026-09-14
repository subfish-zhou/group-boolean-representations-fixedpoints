/-
# RelationConstruction.A05_Tagged — T5, T6, T7 (paper sub-5 / sub-5.1 / sub-5.2).

**M8 milestone (2026-06-30 八千代):** paper-faithful Lean translation of
the RelationPlusMarkerLift / TaggedToOneHomCoding / ReservoirFusion-Hall
trio. NO `True` placeholders, NO `sorry`, NO axiom inflation.

Sources:
- sub-5 §1 RelationPlusMarkerLift main theorem;
- sub-5.1 TaggedToOneHomCoding (as dependency hypothesis);
- sub-5.2 ReservoirFusionHallSplitting (as dependency hypothesis).

Per noi sub-5 §4-§5, `TaggedToOneHomCoding` and `ReservoirFusion / Hall`
are explicitly **separate finite-coding dependencies** — they are not
proved inside the lift theorem. We encode them as Prop-typed hypotheses
in T6/T7, following the same paper-honest pattern used in M5/M6 for
similarly-factored seams.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.CellLayer
import Mathlib.Combinatorics.Hall.Finite

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### T5 infrastructure: Q-action on a finite relation carrier. -/

namespace SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA} (L : SeparatedFirstFaithfulLayer LD)

/-- A **finite relation carrier** over the layer `L`: an abstract finite
type `R` carrying its own Q-induced (i.e. `LD.H`-via-Q) action plus a
`relationLift` mapping each element to a Boolean cut.

Paper-shape (noi sub-5 §1-§2):
- `R = Ω0^k` for a relation of arity `k`, OR a colored relation family;
- the `Q`-action on `R` is coordinate-wise via `qAct` on `Ω0`;
- `relationLift r : BSet BA` is the Boolean encoding of `r` (e.g. via
  `Enc` plus disjoint coordinate tags from `TaggedToOneHomCoding`).

We abstract these into a structure to avoid arity-tuple bureaucracy.
The structure's three lemma-style fields (`relationLift_H_equivariant`,
`relationLift_inj`, `relationLift_G_invariant`) are the paper-§2
properties that the concrete tuple-encoding would satisfy. -/
structure RelationCarrier (L : SeparatedFirstFaithfulLayer LD) where
  R : Type
  [fintype : Fintype R]
  [decEq : DecidableEq R]
  /-- Q-action via `LD.H` (factoring through G-cosets). -/
  qAct : LD.H → R → R
  qAct_one : ∀ r, qAct 1 r = r
  qAct_mul : ∀ h₁ h₂ r, qAct (h₁ * h₂) r = qAct h₁ (qAct h₂ r)
  qAct_G_trivial : ∀ h : LD.H, (h : BA.K0) ∈ LD.G → ∀ r, qAct h r = r
  /-- Boolean encoding of relation elements. -/
  relationLift : R → BSet BA
  /-- The lift is H-equivariant: `h · lift(r) = lift(qAct h r)`. -/
  relationLift_H_equivariant :
    ∀ (h : LD.H) (r : R), BA.smulSet (h : BA.K0) (relationLift r) = relationLift (qAct h r)
  /-- The lift is G-invariant (G fixes each lifted cell setwise). -/
  relationLift_G_invariant :
    ∀ (r : R) (g : BA.K0), g ∈ LD.G → BA.smulSet g (relationLift r) = relationLift r

attribute [instance] RelationCarrier.fintype RelationCarrier.decEq

namespace RelationCarrier

variable {L} (RC : L.RelationCarrier)

/-- `Aut_Q(R')` for a subset `R' ⊆ R`: elements of `LD.H` whose Q-action
preserves `R'` setwise. -/
def AutSubset (R' : Finset RC.R) (h : LD.H) : Prop :=
  R'.image (RC.qAct h) = R'

/-- Combined lift of a finite subset `R' ⊆ R`: the union of all lifted
cells of elements of `R'`. (Paper: `R_lift := { Enc(t) : t ∈ R }` as a
disjoint union encoded with tags; here we abstract that as a `BSet`
biUnion.) -/
def CombinedLift (R' : Finset RC.R) : BSet BA :=
  R'.biUnion RC.relationLift

end RelationCarrier
end SeparatedFirstFaithfulLayer

/-! ### T5: stabilizer-family equality for a relation carrier. -/

namespace SeparatedFirstFaithfulLayer.RelationCarrier

variable {BA : BoolAction} {LD : LocalData BA} {L : SeparatedFirstFaithfulLayer LD}

/-- **Key technical lemma**: a `LD.H`-element `h` preserves the source
component of `CombinedLift R'` setwise iff `h` preserves the relation
subset `R'` setwise (under the Q-action on the carrier).

This is the **carrier-level analogue** of `cellLayerReduction`, but
with the additional assumption that the relation-lift is injective
into distinct G-orbit classes — which is the role played by
`TaggedToOneHomCoding`.

We expose the injectivity assumption as an explicit hypothesis
`lift_inj_modG`, matching noi's sub-5 §4 dependency factoring. -/
theorem combinedLift_stab
    (RC : L.RelationCarrier)
    (R' : Finset RC.R)
    (lift_inj_modG :
      ∀ R₁ R₂ : Finset RC.R,
        R₁.biUnion RC.relationLift = R₂.biUnion RC.relationLift → R₁ = R₂)
    (h : LD.H) :
    BA.smulSet (h : BA.K0) (RC.CombinedLift R') = RC.CombinedLift R' ↔
      RC.AutSubset R' h := by
  unfold CombinedLift AutSubset
  constructor
  · -- h · biUnion R' lift = biUnion R' lift ⇒ image (qAct h) R' = R'.
    intro hStab
    -- h · biUnion R' lift = biUnion (image qAct h R') lift (by H-equivariance).
    have hequiv :
        BA.smulSet (h : BA.K0) (R'.biUnion RC.relationLift)
          = (R'.image (RC.qAct h)).biUnion RC.relationLift := by
      apply Finset.ext
      intro x
      simp only [BoolAction.smulSet, Finset.mem_image, Finset.mem_biUnion]
      constructor
      · rintro ⟨y, ⟨r, hrR', hyr⟩, rfl⟩
        refine ⟨RC.qAct h r, ⟨r, hrR', rfl⟩, ?_⟩
        have heq : BA.smulSet (h : BA.K0) (RC.relationLift r)
                  = RC.relationLift (RC.qAct h r) := RC.relationLift_H_equivariant h r
        have hy_in : BA.smul (h : BA.K0) y ∈ BA.smulSet (h : BA.K0) (RC.relationLift r) :=
          Finset.mem_image.mpr ⟨y, hyr, rfl⟩
        rwa [heq] at hy_in
      · rintro ⟨r', ⟨r, hrR', hreq⟩, hx⟩
        have heq : BA.smulSet (h : BA.K0) (RC.relationLift r) = RC.relationLift r' := by
          rw [RC.relationLift_H_equivariant h r, hreq]
        rw [← heq] at hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
        exact ⟨y, ⟨r, hrR', hy⟩, hyx⟩
    rw [hequiv] at hStab
    exact lift_inj_modG _ _ hStab
  · -- AutSubset R' h ⇒ h · biUnion R' lift = biUnion R' lift.
    intro hAut
    apply Finset.ext
    intro x
    simp only [BoolAction.smulSet, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, ⟨r, hrR', hyr⟩, rfl⟩
      refine ⟨RC.qAct h r, ?_, ?_⟩
      · -- qAct h r ∈ R' because image (qAct h) R' = R' and r ∈ R'.
        have : RC.qAct h r ∈ R'.image (RC.qAct h) := Finset.mem_image.mpr ⟨r, hrR', rfl⟩
        rwa [hAut] at this
      · have heq : BA.smulSet (h : BA.K0) (RC.relationLift r)
                  = RC.relationLift (RC.qAct h r) := RC.relationLift_H_equivariant h r
        have hy_in : BA.smul (h : BA.K0) y ∈ BA.smulSet (h : BA.K0) (RC.relationLift r) :=
          Finset.mem_image.mpr ⟨y, hyr, rfl⟩
        rwa [heq] at hy_in
    · rintro ⟨r, hrR', hx⟩
      -- Need y ∈ biUnion R' lift with h · y = x. Use h⁻¹.
      -- First: r ∈ R' = image (qAct h) R', so r = qAct h r' for some r' ∈ R'.
      have hrIm : r ∈ R'.image (RC.qAct h) := hAut.symm ▸ hrR'
      obtain ⟨r', hr'R', hreq⟩ := Finset.mem_image.mp hrIm
      -- x ∈ lift r = lift (qAct h r') = h · lift r'.
      have heq : BA.smulSet (h : BA.K0) (RC.relationLift r') = RC.relationLift r := by
        rw [RC.relationLift_H_equivariant h r', hreq]
      rw [← heq] at hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      exact ⟨y, ⟨r', hr'R', hy⟩, hyx⟩

/-- The `CombinedLift R'` is G-invariant: every `g ∈ LD.G` fixes it. -/
theorem combinedLift_G_invariant
    (RC : L.RelationCarrier) (R' : Finset RC.R)
    (g : BA.K0) (hg : g ∈ LD.G) :
    BA.smulSet g (RC.CombinedLift R') = RC.CombinedLift R' := by
  unfold CombinedLift
  apply Finset.ext
  intro x
  simp only [BoolAction.smulSet, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨y, ⟨r, hrR', hyr⟩, rfl⟩
    refine ⟨r, hrR', ?_⟩
    have hGr : BA.smulSet g (RC.relationLift r) = RC.relationLift r :=
      RC.relationLift_G_invariant r g hg
    have hy_in : BA.smul g y ∈ BA.smulSet g (RC.relationLift r) :=
      Finset.mem_image.mpr ⟨y, hyr, rfl⟩
    rwa [hGr] at hy_in
  · rintro ⟨r, hrR', hx⟩
    have hGr : BA.smulSet g⁻¹ (RC.relationLift r) = RC.relationLift r :=
      RC.relationLift_G_invariant r g⁻¹ (LD.G.inv_mem hg)
    have hx_inv : BA.smul g⁻¹ x ∈ RC.relationLift r := by
      have h1 : BA.smul g⁻¹ x ∈ BA.smulSet g⁻¹ (RC.relationLift r) :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rwa [hGr] at h1
    refine ⟨BA.smul g⁻¹ x, ⟨r, hrR', hx_inv⟩, ?_⟩
    rw [← BA.mul_smul, mul_inv_cancel, BA.one_smul]

end SeparatedFirstFaithfulLayer.RelationCarrier

namespace SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA} {L : SeparatedFirstFaithfulLayer LD}

/-! ### T5 RelationPlusMarkerLift (paper sub-5 §1). -/

/--
**T5 (RelationPlusMarkerLift, paper sub-5 §1).**

Given a relation carrier `RC`, a relation subset `R' ⊂ RC.R`, and a
marker subset `W ⊂ Ω0`, if the combined relation-plus-marker Q-stabilizer
on the carrier and on Ω0 is trivial, then the intersected residual
stabilizer is exactly `G`.

Formally: if for every `h ∈ LD.H`,
- `RC.AutSubset R' h` (`h` preserves the relation), AND
- `L.qSetwise h W = W` (`h` preserves the marker)
together imply `h ∈ LD.G`, then

```text
LD.H ⊓ LabelStab (β_W : source=target W-marker) ⊓ ⟨stab CombinedLift R'⟩ = LD.G
```

(Here the relation lift `CombinedLift R'` is treated as the second
stabilizer condition; we package it as a `Subgroup`-intersection
membership predicate. The full single-label fusion is T6.)

We expose `lift_inj_modG` (paper sub-5.1 TaggedToOneHomCoding
non-confusion dependency) as a Prop-typed hypothesis. This is the same
honest-seam pattern used in M5/M6 (e.g. `cyclicSep_excludes_odd` →
`PhaseRegularMarker`): the underlying coding lemma is a separate
finite-combinatorics dependency.

Paper proof (sub-5 §3): intersect the two stabilizer-family equalities
`(H∩L(R_lift))/G = Aut_Q(R)` (from `combinedLift_stab`) and
`(H∩L(W_lift))/G = St_Q(W)` (from `cellLayerReduction`); apply the
`(RPM)` hypothesis to conclude the intersection is `G`. -/
theorem relationPlusMarkerLift
    (RC : L.RelationCarrier) (R' : Finset RC.R) (W : Finset L.Ω0)
    (lift_inj_modG :
      ∀ R₁ R₂ : Finset RC.R,
        R₁.biUnion RC.relationLift = R₂.biUnion RC.relationLift → R₁ = R₂)
    (RPM : ∀ h : LD.H, RC.AutSubset R' h → L.qSetwise h W = W → (h : BA.K0) ∈ LD.G) :
    -- The full residual stabilizer:
    --   LD.H ⊓ LabelStab (labelOfSubset W) ⊓ (stab (CombinedLift R') intersected with H)
    -- equals LD.G.
    ∀ k : BA.K0,
      (k ∈ LD.H ∧ k ∈ LabelStab (L.labelOfSubset W) ∧
        BA.smulSet k (RC.CombinedLift R') = RC.CombinedLift R') ↔ k ∈ LD.G := by
  intro k
  constructor
  · rintro ⟨hkH, hkβW, hkR⟩
    -- Lift k to LD.H, then apply RPM.
    have hkH_lift : (⟨k, hkH⟩ : LD.H) = ⟨k, hkH⟩ := rfl
    have hRC : RC.AutSubset R' ⟨k, hkH⟩ :=
      (RC.combinedLift_stab R' lift_inj_modG ⟨k, hkH⟩).mp hkR
    have hW : L.qSetwise ⟨k, hkH⟩ W = W :=
      (L.cellLayerReduction ⟨k, hkH⟩ W).mp hkβW
    exact RPM ⟨k, hkH⟩ hRC hW
  · intro hkG
    have hkH : k ∈ LD.H := LD.hGsubH hkG
    refine ⟨hkH, ?_, ?_⟩
    · -- LabelStab β_W: G fixes Enc W setwise.
      unfold labelOfSubset LabelStab
      rw [Subgroup.mem_inf]
      have hGE : BA.smulSet k (L.Enc W) = L.Enc W := L.Enc_G_invariant W k hkG
      exact ⟨BoolAction.mem_stab.mpr hGE, BoolAction.mem_stab.mpr hGE⟩
    · -- k fixes CombinedLift R' setwise via G-invariance.
      exact RC.combinedLift_G_invariant R' k hkG

end SeparatedFirstFaithfulLayer

/-! ### T6 / T7 — TaggedToOneHomCoding / ReservoirFusion-Hall (paper sub-5 §4-§5). -/

namespace SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA} {L : SeparatedFirstFaithfulLayer LD}

/-- **T6 statement (TaggedToOneHomCoding, paper sub-5 §4 / sub-5.1).**

Per paper §4, T6 is **a finite-coding dependency**, not a theorem proved
inside the stabilizer-family lemma. We expose it as a Prop-typed
hypothesis: given a relation carrier with a relation subset `R'` plus
a marker `W`, the "tagged-to-one-Hom" coding produces a single
admissible Hom-label `β_{R,W}` whose stabilizer equals the
intersection of the two stabilizer families.

The honest Lean translation packages this as a hypothesis on a witness
`β` together with the equivalence:

```
(H ∩ LabelStab β) = H ∩ LabelStab (labelOfSubset W) ∩ {k : K0 | k · CombinedLift R' = CombinedLift R'}
```

paired with admissibility of `β`. -/
def TaggedToOneHomCoding
    (RC : L.RelationCarrier) (R' : Finset RC.R) (W : Finset L.Ω0)
    (β : HomLabel BA) : Prop :=
  Admissible LD β ∧
  ∀ k : BA.K0,
    k ∈ LD.H ⊓ LabelStab β ↔
      k ∈ LD.H ∧ k ∈ LabelStab (L.labelOfSubset W) ∧
        BA.smulSet k (RC.CombinedLift R') = RC.CombinedLift R'

/-! #### M15.1: clean-private-profile-codes constructor data.

Paper sub-5 §4.2-§4.3 (noi M15.1 spec): the `TaggedToOneHomCoding`
witness is built from a **clean private profile codes** package — a
single concrete admissible Hom-label `β` together with two one-way
membership implications that together encode the stabilizer-intersection
equivalence appearing in `TaggedToOneHomCoding`. This structure makes
the constructor interface explicit so that downstream Hall / Reservoir-
Fusion (T7, paper §5) can target a concrete `CleanPrivateProfileCodes`
data object rather than the bare existential. -/

/-- **M15.1 data carrier**: a single Hom-label `β` packaged with the
admissibility and bidirectional stabilizer-intersection clauses needed
to realize `TaggedToOneHomCoding RC R' W β`.

Fields:
- `beta` : the chosen Hom-label realizing the tagged-to-one-Hom coding;
- `beta_admissible` : admissibility of `β` in `LD`;
- `stab_forward`  : the `→` direction of the stabilizer equivalence —
  `k ∈ H ∩ LabelStab β` implies `k ∈ H ∧ k ∈ LabelStab β_W ∧ k` fixes
  the combined relation lift `CombinedLift R'` setwise;
- `stab_backward` : the `←` direction — `k ∈ H`, `k ∈ LabelStab β_W`,
  and `k` fixes `CombinedLift R'` together imply
  `k ∈ H ∩ LabelStab β`.

Paper §4.2-§4.3 reads `stab_forward` as "the private-profile code is
clean: any label-stabilizer element of `β` separately fixes the marker
and the relation lift", and `stab_backward` as "the code is faithful:
joint fixation reconstructs `β`-stabilization". -/
structure CleanPrivateProfileCodes
    (RC : L.RelationCarrier) (R' : Finset RC.R) (W : Finset L.Ω0) : Type _ where
  beta : HomLabel BA
  beta_admissible : Admissible LD beta
  stab_forward :
    ∀ k : BA.K0,
      k ∈ LD.H ⊓ LabelStab beta →
        k ∈ LD.H ∧ k ∈ LabelStab (L.labelOfSubset W) ∧
          BA.smulSet k (RC.CombinedLift R') = RC.CombinedLift R'
  stab_backward :
    ∀ k : BA.K0,
      k ∈ LD.H → k ∈ LabelStab (L.labelOfSubset W) →
        BA.smulSet k (RC.CombinedLift R') = RC.CombinedLift R' →
          k ∈ LD.H ⊓ LabelStab beta

/-- **M15.1 alias**: the typed coding-data carrier referenced in
Yachiyo-Noi M15.1 spec. A `TaggedHomCodingData` is exactly a
`CleanPrivateProfileCodes` packaging — same Type, kept under a paper-
matching name so downstream callers can use either spelling without
casting. -/
abbrev TaggedHomCodingData
    (RC : L.RelationCarrier) (R' : Finset RC.R) (W : Finset L.Ω0) : Type _ :=
  CleanPrivateProfileCodes (L := L) RC R' W

/-- **M15.1 constructor** (paper sub-5 §4.2-§4.3, noi spec).

Given a `CleanPrivateProfileCodes` packaging for `RC / R' / W`, the
chosen label `β = codes.beta` satisfies `TaggedToOneHomCoding RC R' W β`.

Proof: admissibility transports directly; the stabilizer equivalence
is assembled from the two one-way implications carried by the codes
structure. -/
theorem taggedToOneHomCoding_of_cleanPrivateProfileCodes
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    (codes : CleanPrivateProfileCodes (L := L) RC R' W) :
    TaggedToOneHomCoding RC R' W codes.beta := by
  refine ⟨codes.beta_admissible, ?_⟩
  intro k
  constructor
  · intro hk
    exact codes.stab_forward k hk
  · rintro ⟨hkH, hkW, hkR⟩
    exact codes.stab_backward k hkH hkW hkR

/-- **M15.1 alias for the constructor** under the
`TaggedHomCodingData` spelling. -/
theorem taggedToOneHomCoding_of_taggedHomCodingData
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    (data : TaggedHomCodingData (L := L) RC R' W) :
    TaggedToOneHomCoding RC R' W data.beta :=
  taggedToOneHomCoding_of_cleanPrivateProfileCodes data

/-- **T6 conclusion: tagged-to-one-Hom coding yields a tier-1 cut.**

Given a TaggedToOneHomCoding witness `β` plus the (RPM) regularity
hypothesis, the single admissible Hom-label `β` cuts to `G`. -/
theorem taggedToOneHomCoding_cutsToG
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (hTag : TaggedToOneHomCoding RC R' W β)
    (lift_inj_modG :
      ∀ R₁ R₂ : Finset RC.R,
        R₁.biUnion RC.relationLift = R₂.biUnion RC.relationLift → R₁ = R₂)
    (RPM : ∀ h : LD.H, RC.AutSubset R' h → L.qSetwise h W = W → (h : BA.K0) ∈ LD.G) :
    CutsToG LD β := by
  unfold CutsToG
  apply Subgroup.ext
  intro k
  rw [hTag.2]
  exact L.relationPlusMarkerLift RC R' W lift_inj_modG RPM k

/-- **T7 statement (ReservoirFusion / HallSplitting, paper sub-5 §5 / sub-5.2).**

Per paper §5, T7 is **a finite-allocation / Hall-condition dependency**,
again not a theorem proved inside the stabilizer calculus. We expose
it as a Prop-typed hypothesis: given a relation carrier with a relation
subset `R'`, marker `W`, and a coding label `β`, the
"reservoir-fusion-Hall" coding produces a no-collision allocation
witness (encoded as `Admissible` plus the same stabilizer equivalence
as T6, but now with explicit `CleanPrivateProfileCodes` semantic
soundness).

We package T7 as the same predicate-shape as T6 with an added field
`hallCondition` recording that Hall's condition holds for the
allocation problem. -/
structure ReservoirFusionHall
    (RC : L.RelationCarrier) (R' : Finset RC.R) (W : Finset L.Ω0)
    (β : HomLabel BA) : Prop where
  tagged : TaggedToOneHomCoding RC R' W β
  /-- Hall's condition for the allocation problem: every subfamily of
  labels admits enough `F_G`-translation clones. Paper sub-5 §5. -/
  hallCondition : ∀ (J : Finset RC.R), ∃ (clones : RC.R → Finset BA.Ω),
    (∀ ℓ ∈ J, (clones ℓ).Nonempty) ∧
    (∀ ℓ ℓ', ℓ ≠ ℓ' → Disjoint (clones ℓ) (clones ℓ'))

/-- **T7 conclusion**: with a Reservoir-fusion-Hall witness plus the RPM
regularity hypothesis, the single admissible Hom-label `β` cuts to `G`
(same conclusion as T6 — the Hall data isn't used by the stabilizer
chain itself, it ensures the underlying allocation is realizable in
the reserve geometry). -/
theorem reservoirFusionHall_cutsToG
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (hRFH : ReservoirFusionHall RC R' W β)
    (lift_inj_modG :
      ∀ R₁ R₂ : Finset RC.R,
        R₁.biUnion RC.relationLift = R₂.biUnion RC.relationLift → R₁ = R₂)
    (RPM : ∀ h : LD.H, RC.AutSubset R' h → L.qSetwise h W = W → (h : BA.K0) ∈ LD.G) :
    CutsToG LD β :=
  taggedToOneHomCoding_cutsToG hRFH.tagged lift_inj_modG RPM

/-! #### M15.2: ReservoirFusionHall as `CleanPrivateProfileCodes` consumer.

Paper sub-5 §5 (noi M15.2 spec): T7 should consume a concrete
`CleanPrivateProfileCodes` package rather than the bare
`TaggedToOneHomCoding β` predicate. We add a typed package
`ReservoirFusionHallCodes` carrying the codes data + a Hall condition
hypothesis, derive the existing `ReservoirFusionHall RC R' W β` shape
via the M15.1 constructor, and expose a new `*_cutsToG_via_codes` entry
path. The old `ReservoirFusionHall` Prop and
`reservoirFusionHall_cutsToG` remain available as compatibility surface.

No Hall theorem is proved here — the Hall condition is still a
hypothesis field on the package. -/

/-- **M15.2 data package (paper sub-5 §5, noi spec)**: a concrete
`CleanPrivateProfileCodes` package for `(RC, R', W)` together with a
proof `beta_eq` that the codes' chosen label equals the target `β`,
plus the Hall-condition hypothesis. Because `CleanPrivateProfileCodes`
is `Type`-level, this carrier is also `Type`.

Fields:
- `codes`         : the concrete clean-private-profile codes package;
- `beta_eq`       : the codes label matches the target Hom-label `β`;
- `hallCondition` : Hall's condition for the allocation problem (still
  a hypothesis — Hall theorem deferred to M16).
-/
structure ReservoirFusionHallCodes
    (RC : L.RelationCarrier) (R' : Finset RC.R) (W : Finset L.Ω0)
    (β : HomLabel BA) : Type _ where
  codes : CleanPrivateProfileCodes (L := L) RC R' W
  beta_eq : codes.beta = β
  /-- Hall's condition for the allocation problem (paper sub-5 §5).
  Still a hypothesis field — proven downstream by M16 once Mathlib's
  Hall-marriage theorem is wired in. -/
  hallCondition : ∀ (J : Finset RC.R), ∃ (clones : RC.R → Finset BA.Ω),
    (∀ ℓ ∈ J, (clones ℓ).Nonempty) ∧
    (∀ ℓ ℓ', ℓ ≠ ℓ' → Disjoint (clones ℓ) (clones ℓ'))

/-- **M15.2 constructor (paper sub-5 §4-§5 assembly)**: a
`ReservoirFusionHallCodes` package yields the Prop-level
`ReservoirFusionHall` predicate. The `tagged` field is built from the
M15.1 constructor `taggedToOneHomCoding_of_cleanPrivateProfileCodes`
(rewriting along `beta_eq` to retarget the codes' inherent label onto
the user-supplied `β`); `hallCondition` transports unchanged. -/
theorem reservoirFusionHall_of_cleanPrivateProfileCodes
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (rfh : ReservoirFusionHallCodes (L := L) RC R' W β) :
    ReservoirFusionHall RC R' W β := by
  refine ⟨?_, rfh.hallCondition⟩
  -- Step 1: M15.1 constructor on the codes data yields
  -- `TaggedToOneHomCoding RC R' W rfh.codes.beta`.
  have htag : TaggedToOneHomCoding RC R' W rfh.codes.beta :=
    taggedToOneHomCoding_of_cleanPrivateProfileCodes rfh.codes
  -- Step 2: rewrite along `beta_eq` to land on the target label `β`.
  rw [rfh.beta_eq] at htag
  exact htag

/-- **M15.2 entry path (T7 via codes)**: given a
`ReservoirFusionHallCodes` package plus the RPM regularity hypothesis,
the chosen Hom-label `β` cuts to `G`. Routes through
`reservoirFusionHall_of_cleanPrivateProfileCodes` and then the existing
`reservoirFusionHall_cutsToG`. -/
theorem reservoirFusionHall_cutsToG_via_codes
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (rfh : ReservoirFusionHallCodes (L := L) RC R' W β)
    (lift_inj_modG :
      ∀ R₁ R₂ : Finset RC.R,
        R₁.biUnion RC.relationLift = R₂.biUnion RC.relationLift → R₁ = R₂)
    (RPM : ∀ h : LD.H, RC.AutSubset R' h → L.qSetwise h W = W → (h : BA.K0) ∈ LD.G) :
    CutsToG LD β :=
  reservoirFusionHall_cutsToG
    (reservoirFusionHall_of_cleanPrivateProfileCodes rfh) lift_inj_modG RPM

/-! #### M16.0: HallAllocationProblem interface (no Hall proof yet).

Paper sub-5 §5 / sub-5.2 (noi M16.0 spec): before invoking Mathlib's
Hall marriage theorem to discharge `hallCondition` in
`ReservoirFusionHallCodes`, we need the **exact bipartite object** that
the Hall lemma will run on. M16.0 adds that interface:

1. `HallAllocationProblem RC R' W` — a typed package carrying a
   `Clone` type, an `Allowed : RC.R → Finset Clone` allocation
   neighborhood, a `realize : Clone → Finset BA.Ω` realization map,
   and the structural soundness conditions on `realize` (nonempty,
   pairwise disjoint, Hall lower bound).
2. `hallCondition_of_existsSDR` — narrow theorem converting an
   injective system of distinct representatives (SDR) for `Allowed`
   into the `hallCondition` shape used by `ReservoirFusionHallCodes`.
3. `existsSDR_of_hallBound` — optional bridge from the Hall lower
   bound to the SDR, routed through Mathlib's
   `Finset.all_card_le_biUnion_card_iff_existsInjective'`.

No stabilizer calculus is changed; this layer only structures the
allocation side. The combinatorial Hall reduction (paper §5.2 raw NF +
RC → an actual `HallAllocationProblem`) is the M16+ paper-content
seam, not done here. -/

/-- **M16.0 carrier**: the bipartite allocation object on which
Hall's marriage theorem will run (paper sub-5 §5).

Fields:
- `Clone` : the type of clones / allocation slots (e.g. `F_G`-translates
  of a reserve seed in `BA.Ω`);
- `clone_fintype` / `clone_decEq` : finite, decidable carrier;
- `Allowed` : for each relation index `ℓ : RC.R`, the finite set of
  clones available to host `ℓ`'s allocation;
- `realize` : clone → finite Ω-realization (the actual Ω-region the
  clone occupies);
- `realize_nonempty` : every clone realizes a nonempty Ω-region;
- `realize_disjoint` : distinct clones realize disjoint Ω-regions;
- `hallBound` : Hall's lower-bound condition — for every subfamily of
  relation indices, the union of allowed clones is at least as big.

Note: the carrier is `Type`-level (because `Clone` is). The Hall lemma
will instantiate `Allowed`-as-finite-bipartite and discharge the
SDR existence; the SDR-to-`hallCondition` translation lives below. -/
structure HallAllocationProblem
    (RC : L.RelationCarrier) (_R' : Finset RC.R) (_W : Finset L.Ω0) :
    Type _ where
  Clone : Type _
  clone_fintype : Fintype Clone
  clone_decEq : DecidableEq Clone
  Allowed : RC.R → Finset Clone
  realize : Clone → Finset BA.Ω
  realize_nonempty : ∀ c : Clone, (realize c).Nonempty
  realize_disjoint :
    ∀ c c' : Clone, c ≠ c' → Disjoint (realize c) (realize c')
  /-- Hall's lower-bound condition (paper sub-5 §5): for every subfamily
  of relation indices, the union of allowed clones has at least as many
  elements. -/
  hallBound :
    ∀ J : Finset RC.R, J.card ≤ (J.biUnion Allowed).card

attribute [instance] HallAllocationProblem.clone_fintype HallAllocationProblem.clone_decEq

namespace HallAllocationProblem

variable {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}

/-- **M16.0 narrow theorem (SDR → hallCondition)** (noi spec).

Given an injective system of distinct representatives `sdr : RC.R →
Clone` satisfying `∀ ℓ, sdr ℓ ∈ HAP.Allowed ℓ`, we construct the exact
`hallCondition` shape used by `ReservoirFusionHallCodes`:

```
∀ J : Finset RC.R, ∃ clones : RC.R → Finset BA.Ω,
  (∀ ℓ ∈ J, (clones ℓ).Nonempty) ∧
  (∀ ℓ ℓ', ℓ ≠ ℓ' → Disjoint (clones ℓ) (clones ℓ'))
```

by taking `clones ℓ := HAP.realize (sdr ℓ)`. The pointwise nonempty /
pairwise disjoint conditions transport from `realize_nonempty` and
`realize_disjoint` via injectivity of `sdr`.

This is intentionally narrow: SDR existence is the input, Hall theorem
is not yet invoked. -/
theorem hallCondition_of_existsSDR
    (HAP : HallAllocationProblem (L := L) RC R' W)
    {sdr : RC.R → HAP.Clone}
    (sdr_inj : Function.Injective sdr)
    (sdr_mem : ∀ ℓ : RC.R, sdr ℓ ∈ HAP.Allowed ℓ) :
    ∀ (J : Finset RC.R), ∃ (clones : RC.R → Finset BA.Ω),
      (∀ ℓ ∈ J, (clones ℓ).Nonempty) ∧
      (∀ ℓ ℓ', ℓ ≠ ℓ' → Disjoint (clones ℓ) (clones ℓ')) := by
  -- `sdr_mem` is the witness that each SDR element lies in its allowed
  -- neighborhood; it is paper-content data (used by M16 to discharge
  -- the SDR existence). It is not consumed in this proof body but is
  -- recorded on the signature so callers must produce it.
  have _ : ∀ ℓ : RC.R, sdr ℓ ∈ HAP.Allowed ℓ := sdr_mem
  intro J
  refine ⟨fun ℓ => HAP.realize (sdr ℓ), ?_, ?_⟩
  · intro ℓ _
    exact HAP.realize_nonempty (sdr ℓ)
  · intro ℓ ℓ' hne
    -- `sdr` is injective, so `sdr ℓ ≠ sdr ℓ'`; then `realize_disjoint`
    -- closes the disjoint conclusion.
    exact HAP.realize_disjoint (sdr ℓ) (sdr ℓ')
      (fun h => hne (sdr_inj h))

/-- **M16.0 optional bridge (Hall bound → SDR existence)** (noi spec).

Routes through Mathlib's
`Finset.all_card_le_biUnion_card_iff_existsInjective'` (Hall's
marriage theorem for finite-domain bipartite graphs). The
`Allowed`-Hall bound recorded on the `HallAllocationProblem` package
discharges the lower-bound side of Mathlib's iff; the SDR side
delivers the injective choice function in the shape required by
`hallCondition_of_existsSDR`. -/
theorem existsSDR_of_hallBound
    (HAP : HallAllocationProblem (L := L) RC R' W) [Fintype RC.R] :
    ∃ sdr : RC.R → HAP.Clone,
      Function.Injective sdr ∧ ∀ ℓ, sdr ℓ ∈ HAP.Allowed ℓ := by
  -- Mathlib's Hall (finite ι version) takes the Hall bound on
  -- `∀ s : Finset ι, #s ≤ #(s.biUnion t)` and returns
  -- `∃ f, Injective f ∧ ∀ x, f x ∈ t x`.
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective' HAP.Allowed).mp
    HAP.hallBound

/-- **M16.0 composed entry path (Hall bound → `hallCondition`).**

Combines `existsSDR_of_hallBound` and `hallCondition_of_existsSDR`:
given a `HallAllocationProblem` package (carrying its Hall lower
bound) and `[Fintype RC.R]`, derive directly the `hallCondition`
shape used by `ReservoirFusionHallCodes`. -/
theorem hallCondition_of_hallBound
    (HAP : HallAllocationProblem (L := L) RC R' W) [Fintype RC.R] :
    ∀ (J : Finset RC.R), ∃ (clones : RC.R → Finset BA.Ω),
      (∀ ℓ ∈ J, (clones ℓ).Nonempty) ∧
      (∀ ℓ ℓ', ℓ ≠ ℓ' → Disjoint (clones ℓ) (clones ℓ')) := by
  obtain ⟨sdr, sdr_inj, sdr_mem⟩ := existsSDR_of_hallBound HAP
  exact hallCondition_of_existsSDR HAP sdr_inj sdr_mem

end HallAllocationProblem

/-! #### M16.1: HallAllocationProblem → ReservoirFusionHallCodes constructor.

Paper sub-5 §5 (noi M16.1 spec): assemble a concrete
`ReservoirFusionHallCodes RC R' W β` from a `CleanPrivateProfileCodes`
package (M15.1) plus a `HallAllocationProblem` package (M16.0). The
Hall condition field is **constructed** here via
`HAP.hallCondition_of_hallBound`, no longer a bare hypothesis.

Caveat: this composition does **not** semantically tie the
`HallAllocationProblem` to the `CleanPrivateProfileCodes`. Per noi's
M16.0 ledger nuance, the paper-content seam is: `Allowed / realize`
must eventually be linked to the clean private-profile code
construction, not just to disjoint nonempty Ω-clones. That is the
M16.2+ paper seam. -/

/-- **M16.1 constructor (paper sub-5 §5 assembly)**: build a
`ReservoirFusionHallCodes RC R' W β` from a clean private-profile
codes package + a Hall allocation problem package.

The proof: assemble the three `ReservoirFusionHallCodes` fields:
- `codes` and `beta_eq` are passed through from the inputs;
- `hallCondition` is constructed by `HAP.hallCondition_of_hallBound`,
  routing through Mathlib's Hall marriage theorem.

This is the M16.1 entry path that replaces the previous "hallCondition
as bare hypothesis" pattern with a structured construction.

Note: this is a `def` (not `theorem`), since `ReservoirFusionHallCodes`
is `Type`-level (because it carries the `Type`-level
`CleanPrivateProfileCodes` codes data). -/
def reservoirFusionHallCodes_of_hallAllocationProblem
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (codes : CleanPrivateProfileCodes (L := L) RC R' W)
    (beta_eq : codes.beta = β)
    (HAP : HallAllocationProblem (L := L) RC R' W)
    [Fintype RC.R] :
    ReservoirFusionHallCodes (L := L) RC R' W β :=
  { codes := codes
    beta_eq := beta_eq
    hallCondition := HAP.hallCondition_of_hallBound }

/-- **M16.1 composed entry path (codes + HAP → cutsToG)** (paper sub-5
§5, all of T6/T7 routing in one call).

Given a clean private-profile codes package, a `beta_eq` proof, a Hall
allocation problem package, the relation-lift injectivity hypothesis,
and the RPM regularity hypothesis, the chosen Hom-label `β` cuts to
`G`. Composition:

```text
codes + beta_eq + HAP
  ──▷ reservoirFusionHallCodes_of_hallAllocationProblem
  ──▷ ReservoirFusionHallCodes RC R' W β
  ──▷ reservoirFusionHall_cutsToG_via_codes
  ──▷ CutsToG LD β
``` -/
theorem reservoirFusionHall_cutsToG_via_hallAllocationProblem
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (codes : CleanPrivateProfileCodes (L := L) RC R' W)
    (beta_eq : codes.beta = β)
    (HAP : HallAllocationProblem (L := L) RC R' W)
    [Fintype RC.R]
    (lift_inj_modG :
      ∀ R₁ R₂ : Finset RC.R,
        R₁.biUnion RC.relationLift = R₂.biUnion RC.relationLift → R₁ = R₂)
    (RPM : ∀ h : LD.H, RC.AutSubset R' h → L.qSetwise h W = W → (h : BA.K0) ∈ LD.G) :
    CutsToG LD β :=
  reservoirFusionHall_cutsToG_via_codes
    (reservoirFusionHallCodes_of_hallAllocationProblem codes beta_eq HAP)
    lift_inj_modG RPM

/-! #### M16.2: CoordinatedHallAllocationProblem (codes-compatible HAP).

Paper sub-5 §5.2 (noi M16.2 spec): expose the semantic-tie surface
between `CleanPrivateProfileCodes` and `HallAllocationProblem` without
modifying `HallAllocationProblem`. We add a thin `Type`-level wrapper
carrying:

- an underlying `HAP : HallAllocationProblem RC R' W` (M16.0);
- a `compatible` field encoding the paper §5.2 reserve-geometry
  compatibility: every allowed clone's realization is nonempty (so it
  carries reserve mass) and disjoint from the combined relation lift
  `CombinedLift R'` (so the reserve mass is *outside* the relation
  coordinate, preserving the clean-private-profile separation that the
  codes encode).

This is **not** a Lean proof that the compatibility actually holds for
the paper's reserve construction — that is paper-content (M16.3+).
M16.2 only exposes the seam at the right interface so the M16.3
combinatorial reduction has a clean target.

The M16.2 constructor `reservoirFusionHallCodes_of_coordinated`
routes through M16.1's `_of_hallAllocationProblem` via the inner
`.HAP` field; downstream cutting paths inherit. -/

/-- **M16.2 wrapper (paper sub-5 §5.2, noi spec)**: a Hall allocation
problem packaged with a paper-level compatibility proof relative to
the clean private-profile codes' reserve-vs-relation separation.

Fields:
- `HAP` : the underlying M16.0 `HallAllocationProblem` package;
- `compatible` : for every relation index `ℓ : RC.R` and every clone
  `c ∈ HAP.Allowed ℓ`, the clone's realization `HAP.realize c` is
  nonempty and disjoint from `RC.CombinedLift R'`. This is the paper
  §5.2 "reserve mass sits outside the relation lift" clause.

The `compatible` field is **not** verified here — it is a paper-side
assertion that any concrete M16.3 construction of `HAP` from raw
reserve data must establish. M16.2 only exposes the seam. -/
structure CoordinatedHallAllocationProblem
    (RC : L.RelationCarrier) (R' : Finset RC.R) (_W : Finset L.Ω0) :
    Type _ where
  HAP : HallAllocationProblem (L := L) RC R' _W
  /-- Paper §5.2 reserve-geometry compatibility: each allowed clone
  carries reserve mass disjoint from the combined relation lift. -/
  compatible :
    ∀ (ℓ : RC.R) (c : HAP.Clone), c ∈ HAP.Allowed ℓ →
      (HAP.realize c).Nonempty ∧
        Disjoint (HAP.realize c) (RC.CombinedLift R')

/-- **M16.2 constructor (paper sub-5 §5.2 assembly)**: a coordinated
package builds the same `ReservoirFusionHallCodes` as M16.1, routing
through `.HAP`. The compatibility field is not consumed in the
construction — it lives on the wrapper for downstream M16.3+
construction work to depend on. -/
def reservoirFusionHallCodes_of_coordinated
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (codes : CleanPrivateProfileCodes (L := L) RC R' W)
    (beta_eq : codes.beta = β)
    (CHAP : CoordinatedHallAllocationProblem (L := L) RC R' W)
    [Fintype RC.R] :
    ReservoirFusionHallCodes (L := L) RC R' W β :=
  reservoirFusionHallCodes_of_hallAllocationProblem codes beta_eq CHAP.HAP

/-- **M16.2 composed entry path (coordinated + codes → cutsToG)**:
the same routing as `reservoirFusionHall_cutsToG_via_hallAllocationProblem`
but through a coordinated wrapper. The wrapper's `compatible` field
is not used in the Hall→hallCondition path itself; it is carried for
documentation / downstream paper-side proof work. -/
theorem reservoirFusionHall_cutsToG_via_coordinated
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (codes : CleanPrivateProfileCodes (L := L) RC R' W)
    (beta_eq : codes.beta = β)
    (CHAP : CoordinatedHallAllocationProblem (L := L) RC R' W)
    [Fintype RC.R]
    (lift_inj_modG :
      ∀ R₁ R₂ : Finset RC.R,
        R₁.biUnion RC.relationLift = R₂.biUnion RC.relationLift → R₁ = R₂)
    (RPM : ∀ h : LD.H, RC.AutSubset R' h → L.qSetwise h W = W → (h : BA.K0) ∈ LD.G) :
    CutsToG LD β :=
  reservoirFusionHall_cutsToG_via_hallAllocationProblem
    codes beta_eq CHAP.HAP lift_inj_modG RPM

/-! #### M16.3: RawReserveHallData (paper §5.2 reserve-Hall construction data).

Paper sub-5 §5.2 (noi M16.3 spec): expose the **concrete reserve-Hall
construction data** that a paper-level B2 reserve geometry must supply
to produce a `CoordinatedHallAllocationProblem`. This is **not** a
theorem from `LocalFactorNormalForm` alone — NF1-NF5 carry no reserve
decomposition, no clone carrier, no incidence relation, no
quantitative Hall inequality. Pretending it does would silently hide
a paper assumption.

`RawReserveHallData` names exactly the additional paper §5.2 inputs:
- abstract clone slot type (so concrete constructions can use profile
  indices / orbit reps / reservoir cells without changing M16.0-M16.2);
- `realize` map clone → Ω-region;
- `reserveRegion` — paper §5.2 "clean reserve mass" region;
- `realize_subset_reserve` — every clone realizes inside the reserve;
- `reserve_disjoint_relation` — the reserve sits outside the combined
  relation lift (paper §5.2 "reserve mass outside relation coordinate");
- `realize_nonempty`, `realize_disjoint`, `hallBound` — same structural
  conditions as M16.0 `HallAllocationProblem`.

Constructors:
- `HallAllocationProblem.of_rawReserveHallData` (M16.0 carrier);
- `CoordinatedHallAllocationProblem.of_rawReserveHallData` (M16.2
  wrapper; `compatible` proved from `realize_subset_reserve` +
  `reserve_disjoint_relation`);
- `reservoirFusionHallCodes_of_rawReserveHallData` (composed entry,
  one-step through M16.2 constructor);
- `reservoirFusionHall_cutsToG_via_rawReserveHallData` (composed cut
  path through M15.2 + M16.1 + M16.2).

**M16.3 ledger seam (per noi spec)**:
- M16.3 does **not** prove raw NF alone yields CHAP.
- M16.3 exposes the concrete reserve-Hall data required by paper §5.2.
- The remaining paper seam is deriving `RawReserveHallData` from
  actual B2 reserve geometry / certificates — that is paper-content
  work, not a Lean theorem yet.

Following noi's "Option A" preference: `RawReserveHallData` does
**not** carry `LocalFactorNormalForm LD` as a field. The name is
"raw reserve-Hall data → CHAP", not "NF alone → CHAP". -/

/-- **M16.3 paper-construction data (paper sub-5 §5.2, noi spec).**

The concrete reserve-Hall data a paper-level B2 reserve geometry must
supply. Composed of three layers:

1. **Clone carrier**: abstract finite slot type (`Clone`), with allowed
   neighborhoods `Allowed : RC.R → Finset Clone` (the bipartite
   adjacency Hall will run on) and realization map `realize : Clone →
   Finset BA.Ω` (the actual Ω-region each clone occupies).

2. **Reserve geometry**: an Ω-region `reserveRegion : Finset BA.Ω` plus
   the two paper §5.2 cleanliness facts:
   - `realize_subset_reserve : ∀ c, realize c ⊆ reserveRegion`;
   - `reserve_disjoint_relation : Disjoint reserveRegion (RC.CombinedLift R')`.

3. **Structural conditions**: `realize_nonempty`, `realize_disjoint`,
   and the Hall lower bound `hallBound`.

The `compatible` field of `CoordinatedHallAllocationProblem` is
derived from (1)+(2)+(3) by transitive subset-disjointness — the
"global reserve outside relation" hypothesis is paper-strictly
stronger than the M16.2 "allowed-clone-pair cleanliness" clause.

Per noi spec: the cardinal source of `hallBound` is paper §5.2
finite reservoir abundance / profile-counting; **not** derivable from
NF1-NF5. It lives as a field here, keeping the axiom cone standard
and the paper obligation visible. -/
structure RawReserveHallData
    (RC : L.RelationCarrier) (_R' : Finset RC.R) (_W : Finset L.Ω0) :
    Type _ where
  Clone : Type _
  clone_fintype : Fintype Clone
  clone_decEq : DecidableEq Clone
  Allowed : RC.R → Finset Clone
  realize : Clone → Finset BA.Ω
  reserveRegion : Finset BA.Ω
  realize_subset_reserve : ∀ c : Clone, realize c ⊆ reserveRegion
  reserve_disjoint_relation : Disjoint reserveRegion (RC.CombinedLift _R')
  realize_nonempty : ∀ c : Clone, (realize c).Nonempty
  realize_disjoint :
    ∀ c c' : Clone, c ≠ c' → Disjoint (realize c) (realize c')
  /-- Hall lower bound (paper §5.2 finite reservoir abundance /
  profile-counting inequality). Paper-content; not derivable from
  NF1-NF5. -/
  hallBound :
    ∀ J : Finset RC.R, J.card ≤ (J.biUnion Allowed).card

attribute [instance] RawReserveHallData.clone_fintype RawReserveHallData.clone_decEq

/-- **M16.3 constructor (M16.0 carrier extraction)**: forget the
reserve geometry, retaining only the M16.0 `HallAllocationProblem`
fields. Used by downstream M16.2 / M16.1 path. -/
def HallAllocationProblem.of_rawReserveHallData
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    (D : RawReserveHallData (L := L) RC R' W) :
    HallAllocationProblem (L := L) RC R' W :=
  { Clone := D.Clone
    clone_fintype := D.clone_fintype
    clone_decEq := D.clone_decEq
    Allowed := D.Allowed
    realize := D.realize
    realize_nonempty := D.realize_nonempty
    realize_disjoint := D.realize_disjoint
    hallBound := D.hallBound }

/-- **M16.3 constructor (M16.2 coordinated wrapper)**: lift the raw
reserve-Hall data to a `CoordinatedHallAllocationProblem`. The
`compatible` field is **proved** here from `realize_subset_reserve`
and `reserve_disjoint_relation`:

```
realize c ⊆ reserveRegion                       (realize_subset_reserve)
reserveRegion disjoint from CombinedLift R'     (reserve_disjoint_relation)
─────────────────────────────────────────────────
realize c        disjoint from CombinedLift R'
```

via `Disjoint.mono_left`. Note: `c ∈ Allowed ℓ` is **not consumed** —
the reserve cleanliness is global. That is paper-strict: global
reserve outside relation is stronger than per-allowed-pair
cleanliness, and the proof goes through unconditionally. -/
def CoordinatedHallAllocationProblem.of_rawReserveHallData
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    (D : RawReserveHallData (L := L) RC R' W) :
    CoordinatedHallAllocationProblem (L := L) RC R' W :=
  { HAP := HallAllocationProblem.of_rawReserveHallData D
    compatible := by
      intro _ℓ c _hc
      refine ⟨D.realize_nonempty c, ?_⟩
      exact D.reserve_disjoint_relation.mono_left (D.realize_subset_reserve c) }

/-- **M16.3 composed entry path (raw reserve-Hall data → RFHCodes)**.

One-step composition: builds the same `ReservoirFusionHallCodes` as
M16.1 / M16.2, routing through `of_rawReserveHallData` and
`reservoirFusionHallCodes_of_coordinated`. -/
def reservoirFusionHallCodes_of_rawReserveHallData
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (codes : CleanPrivateProfileCodes (L := L) RC R' W)
    (beta_eq : codes.beta = β)
    (D : RawReserveHallData (L := L) RC R' W)
    [Fintype RC.R] :
    ReservoirFusionHallCodes (L := L) RC R' W β :=
  reservoirFusionHallCodes_of_coordinated codes beta_eq
    (CoordinatedHallAllocationProblem.of_rawReserveHallData D)

/-- **M16.3 composed cut path (raw reserve-Hall data → CutsToG)**.

Same routing as `reservoirFusionHall_cutsToG_via_coordinated`, but
entering through `RawReserveHallData` instead of a pre-constructed
`CoordinatedHallAllocationProblem`. The remaining `lift_inj_modG`
and `RPM` hypotheses are the same M15.2-level paper inputs as
before. -/
theorem reservoirFusionHall_cutsToG_via_rawReserveHallData
    {RC : L.RelationCarrier} {R' : Finset RC.R} {W : Finset L.Ω0}
    {β : HomLabel BA}
    (codes : CleanPrivateProfileCodes (L := L) RC R' W)
    (beta_eq : codes.beta = β)
    (D : RawReserveHallData (L := L) RC R' W)
    [Fintype RC.R]
    (lift_inj_modG :
      ∀ R₁ R₂ : Finset RC.R,
        R₁.biUnion RC.relationLift = R₂.biUnion RC.relationLift → R₁ = R₂)
    (RPM : ∀ h : LD.H, RC.AutSubset R' h → L.qSetwise h W = W → (h : BA.K0) ∈ LD.G) :
    CutsToG LD β :=
  reservoirFusionHall_cutsToG_via_coordinated
    codes beta_eq
    (CoordinatedHallAllocationProblem.of_rawReserveHallData D)
    lift_inj_modG RPM

end SeparatedFirstFaithfulLayer

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

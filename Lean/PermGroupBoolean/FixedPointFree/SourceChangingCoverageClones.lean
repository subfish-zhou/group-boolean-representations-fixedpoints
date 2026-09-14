/-
# SourceChangingCoverageClones

A source-changing construction replacing the failed same-source colour route.
An edge `(x,a)` extends over the orbit of a new source `y` precisely when the
stabilizer of `y` fixes `a`.  Coverage is a separate, exact condition: equality
of the actual bad-permutation coverage sets.  The final lemmas plug such clones
directly into actual exchange and the global Venn selection compiler.
-/

import PermGroupBoolean.FixedPointFree.TransporterAugmentingReplacement

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- The `G`-orbit of a Boolean point. -/
def boolOrbit (G : Subgroup (Equiv.Perm (Fin n))) (y : BoolSeq n) : Set (BoolSeq n) :=
  {z | ∃ g : G, z = y.rightAct (g : Equiv.Perm (Fin n))}

/-- Exact point-stabilizer condition for transporting a target `a` over the
source orbit through `y`.  In conventional notation this is `G_y ≤ G_a`. -/
def SourceTargetStabilizerCompatible
    (G : Subgroup (Equiv.Perm (Fin n))) (y a : BoolSeq n) : Prop :=
  ∀ g : G, y.rightAct (g : Equiv.Perm (Fin n)) = y →
    a.rightAct (g : Equiv.Perm (Fin n)) = a

noncomputable def orbitTransporter
    (G : Subgroup (Equiv.Perm (Fin n))) (y z : BoolSeq n)
    (hz : z ∈ boolOrbit G y) : G := Classical.choose hz

noncomputable def transportedTarget
    (G : Subgroup (Equiv.Perm (Fin n))) (y a z : BoolSeq n) : BoolSeq n := by
  classical
  exact if hz : z ∈ boolOrbit G y then
    a.rightAct (orbitTransporter G y z hz : Equiv.Perm (Fin n))
  else a

@[simp] theorem transportedTarget_at_base
    (G : Subgroup (Equiv.Perm (Fin n))) (y a : BoolSeq n)
    (hcompat : SourceTargetStabilizerCompatible G y a) :
    transportedTarget G y a y = a := by
  classical
  simp only [transportedTarget]
  split_ifs with hy
  · let g := orbitTransporter G y y hy
    have hg : y = y.rightAct (g : Equiv.Perm (Fin n)) := Classical.choose_spec hy
    exact hcompat g hg.symm
  · exact (hy ⟨1, (BoolSeq.rightAct_one_perm y).symm⟩).elim

/-- The transported target is independent of transporter. -/
theorem transportedTarget_eq_of_eq_rightAct
    (G : Subgroup (Equiv.Perm (Fin n))) (y a : BoolSeq n)
    (hcompat : SourceTargetStabilizerCompatible G y a)
    (g : G) :
    transportedTarget G y a (y.rightAct (g : Equiv.Perm (Fin n))) =
      a.rightAct (g : Equiv.Perm (Fin n)) := by
  classical
  simp only [transportedTarget]
  split_ifs with hz
  · let h := orbitTransporter G y _ hz
    have hh : y.rightAct (g : Equiv.Perm (Fin n)) =
        y.rightAct (h : Equiv.Perm (Fin n)) := Classical.choose_spec hz
    have hfix : y.rightAct ((g * h⁻¹ : G) : Equiv.Perm (Fin n)) = y := by
      change y.rightAct ((g : Equiv.Perm (Fin n)) * (h : Equiv.Perm (Fin n))⁻¹) = y
      rw [BoolSeq.rightAct_mul]
      rw [hh]
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    have hafix := hcompat (g * h⁻¹) hfix
    have ha : a.rightAct (g : Equiv.Perm (Fin n)) =
        a.rightAct (h : Equiv.Perm (Fin n)) := by
      have := congrArg (fun t => t.rightAct (h : Equiv.Perm (Fin n))) hafix
      change ((a.rightAct ((g : Equiv.Perm (Fin n)) *
        (h : Equiv.Perm (Fin n))⁻¹)).rightAct (h : Equiv.Perm (Fin n))) =
        a.rightAct (h : Equiv.Perm (Fin n)) at this
      simpa [← BoolSeq.rightAct_mul] using this
    exact ha.symm
  · exact (hz ⟨g, rfl⟩).elim

/-- General source-changing surgery.  The source orbit can be unrelated to the
old one.  The only extension condition is `G_y ≤ G_a`; outside-ness, FPF and
activity are exactly the three semantic conditions that cannot be inferred
from stabilizers alone. -/
noncomputable def sourceChangingLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (y a : BoolSeq n)
    (hcompat : SourceTargetStabilizerCompatible G y a)
    (hyOutside : y ∉ fullyFixed G)
    (hya : a ≠ y) (haOutside : a ∉ fullyFixed G) :
    ActiveFixedPointFreeLabel G where
  source := boolOrbit G y
  label := transportedTarget G y a
  source_outside := by
    rintro z ⟨g, rfl⟩ hzFixed
    apply hyOutside
    have hback := fullyFixed_rightAct_mem hzFixed (G.inv_mem g.property)
    simpa [← BoolSeq.rightAct_mul] using hback
  source_invariant := by
    rintro z ⟨g, rfl⟩ σ hσ
    refine ⟨⟨(g : Equiv.Perm (Fin n)) * σ, G.mul_mem g.property hσ⟩, ?_⟩
    rw [BoolSeq.rightAct_mul]
  source_transitive := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    refine ⟨g⁻¹ * h, ?_⟩
    change y.rightAct (h : Equiv.Perm (Fin n)) =
      (y.rightAct (g : Equiv.Perm (Fin n))).rightAct
        ((g : Equiv.Perm (Fin n))⁻¹ * (h : Equiv.Perm (Fin n)))
    rw [← BoolSeq.rightAct_mul, ← mul_assoc, mul_inv_cancel,
      one_mul]
  equivariant := by
    rintro σ hσ _ ⟨g, rfl⟩
    let s : G := ⟨σ, hσ⟩
    change transportedTarget G y a (y.rightAct ((g * s : G) : Equiv.Perm (Fin n))) = _
    rw [transportedTarget_eq_of_eq_rightAct G y a hcompat]
    rw [transportedTarget_eq_of_eq_rightAct G y a hcompat]
    exact BoolSeq.rightAct_mul a _ _
  fixedPointFree := by
    rintro _ ⟨g, rfl⟩ heq
    rw [transportedTarget_eq_of_eq_rightAct G y a hcompat] at heq
    have := congrArg (fun t => t.rightAct ((g : Equiv.Perm (Fin n))⁻¹)) heq
    apply hya
    simpa [← BoolSeq.rightAct_mul] using this
  active := by
    refine ⟨y, ⟨1, (BoolSeq.rightAct_one_perm y).symm⟩, ?_⟩
    simpa [transportedTarget_at_base G y a hcompat] using haOutside

/-- The condition above is also necessary for any equivariant label carrying
`y` to `a`.  This is the precise group-theoretic obstruction to source surgery. -/
theorem sourceTargetStabilizerCompatible_of_label
    {G : Subgroup (Equiv.Perm (Fin n))}
    (β : ActiveFixedPointFreeLabel G) (y : BoolSeq n) (hy : y ∈ β.source) :
    SourceTargetStabilizerCompatible G y (β.label y) := by
  intro g hgy
  have h := β.equivariant (g : Equiv.Perm (Fin n)) g.property y hy
  rw [hgy] at h
  exact h.symm

/-- **Exact source-changing existence criterion.**  There is an active
fixed-point-free equivariant label carrying the prescribed source point `y` to
the prescribed target `a` if and only if the point stabilizer of `y` fixes
`a`, both endpoints satisfy the semantic outside conditions, and the edge is
not a loop.

This closes the label-extension part of `sourceExchange`: there is no further
coherence obstruction hidden in the orbit construction.  Equality of coverage
with an old label remains a separate global condition on bad permutations. -/
theorem sourceChangingLabel_iff_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (y a : BoolSeq n) :
    (∃ β : ActiveFixedPointFreeLabel G,
      y ∈ β.source ∧ β.label y = a) ↔
      SourceTargetStabilizerCompatible G y a ∧
      y ∉ fullyFixed G ∧ a ≠ y ∧ a ∉ fullyFixed G := by
  constructor
  · rintro ⟨β, hy, hβa⟩
    refine ⟨?_, β.source_outside hy, ?_, ?_⟩
    · simpa [hβa] using sourceTargetStabilizerCompatible_of_label β y hy
    · exact fun hay => β.fixedPointFree y hy (hβa.trans hay)
    · obtain ⟨z, hz, hzout⟩ := β.active
      obtain ⟨g, hg⟩ := β.source_transitive z hz y hy
      intro haFixed
      have haBack := fullyFixed_rightAct_mem haFixed (G.inv_mem g.property)
      have heq := β.equivariant (g : Equiv.Perm (Fin n)) g.property z hz
      have htarget : (β.label y).rightAct (g : Equiv.Perm (Fin n))⁻¹ =
          β.label z := by
        rw [← hg] at heq
        rw [heq, ← BoolSeq.rightAct_mul, mul_inv_cancel,
          BoolSeq.rightAct_one_perm]
      apply hzout
      rw [← htarget, hβa]
      exact haBack
  · rintro ⟨hcompat, hyOutside, hne, haOutside⟩
    let β := sourceChangingLabel G y a hcompat hyOutside hne haOutside
    refine ⟨β, ?_, ?_⟩
    · exact ⟨1, (BoolSeq.rightAct_one_perm y).symm⟩
    · exact transportedTarget_at_base G y a hcompat

/-! ## Genuine clones from coordinate conjugation -/

/-- `τ` normalizes the concrete coordinate action of `G`.  The symmetric
`↔` form is convenient for transporting both invariance and outside-ness. -/
def CoordinateNormalizer
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    τ * σ * τ⁻¹ ∈ G ↔ σ ∈ G

/-- `τ` centralizes the full ambient group in which actual bad permutations
live.  This is stronger than normalizing `G`, but is exactly what turns the
conjugated coverage set back into the *same* set rather than merely a
conjugate set. -/
def CentralizesOutsideStab
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)) : Prop :=
  CoordinateNormalizer G τ ∧
    ∀ σ ∈ outsideStab G, τ * σ = σ * τ

/-- Centralizing `outsideStab G` implies normalizing `G`, since `G ≤ outsideStab G`. -/
theorem coordinateNormalizer_of_centralizesOutsideStab
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (hτ : CentralizesOutsideStab G τ) : CoordinateNormalizer G τ :=
  hτ.1

/-- Coordinate conjugation transports the fully-fixed reservoir. -/
theorem rightAct_mem_fullyFixed_iff_of_normalizer
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) (x : BoolSeq n) :
    x.rightAct τ ∈ fullyFixed G ↔ x ∈ fullyFixed G := by
  constructor
  · intro hx σ hσ
    have hg : τ⁻¹ * σ * τ ∈ G := by
      apply (hτ (τ⁻¹ * σ * τ)).mp
      have heq : τ * (τ⁻¹ * σ * τ) * τ⁻¹ = σ := by
        calc
          τ * (τ⁻¹ * σ * τ) * τ⁻¹ =
              ((τ * τ⁻¹) * σ) * (τ * τ⁻¹) := by
                simp only [mul_assoc]
          _ = σ := by rw [mul_inv_cancel, one_mul, mul_one]
      rwa [heq]
    have h := hx (τ⁻¹ * σ * τ) hg
    have h' := congrArg (fun z => z.rightAct τ⁻¹) h
    simpa [← BoolSeq.rightAct_mul, mul_assoc] using h'
  · intro hx σ hσ
    have hg : τ * σ * τ⁻¹ ∈ G := (hτ σ).2 hσ
    have h := hx (τ * σ * τ⁻¹) hg
    have h' := congrArg (fun z => z.rightAct τ) h
    simpa [← BoolSeq.rightAct_mul, mul_assoc] using h'

/-- Conjugate every source and target coordinate of a label by a normalizer.
At the transported source `x^τ`, the new target is `(α x)^τ`. -/
def coordinateConjugateReplica
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (τ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) : ActiveFixedPointFreeLabel G where
  source := {z | z.rightAct τ⁻¹ ∈ α.source}
  label z := (α.label (z.rightAct τ⁻¹)).rightAct τ
  source_outside := by
    intro z hz hzFixed
    apply α.source_outside hz
    have := (rightAct_mem_fullyFixed_iff_of_normalizer G τ hτ
      (z.rightAct τ⁻¹)).mp (by
        simpa [← BoolSeq.rightAct_mul, mul_assoc] using hzFixed)
    exact this
  source_invariant := by
    intro z hz σ hσ
    change (z.rightAct σ).rightAct τ⁻¹ ∈ α.source
    have hg : τ * σ * τ⁻¹ ∈ G := (hτ σ).2 hσ
    have hi := α.source_invariant (z.rightAct τ⁻¹) hz
      (τ * σ * τ⁻¹) hg
    simpa [← BoolSeq.rightAct_mul, mul_assoc] using hi
  source_transitive := by
    intro x hx y hy
    obtain ⟨g, hg⟩ := α.source_transitive
      (x.rightAct τ⁻¹) hx (y.rightAct τ⁻¹) hy
    have hmem : τ⁻¹ * (g : Equiv.Perm (Fin n)) * τ ∈ G := by
      apply (hτ (τ⁻¹ * (g : Equiv.Perm (Fin n)) * τ)).mp
      simpa [mul_assoc] using g.property
    refine ⟨⟨τ⁻¹ * (g : Equiv.Perm (Fin n)) * τ, hmem⟩, ?_⟩
    have h := congrArg (fun z => z.rightAct τ) hg
    simpa [← BoolSeq.rightAct_mul, mul_assoc] using h
  equivariant := by
    intro σ hσ z hz
    have hg : τ * σ * τ⁻¹ ∈ G := (hτ σ).2 hσ
    have h := α.equivariant (τ * σ * τ⁻¹) hg (z.rightAct τ⁻¹) hz
    have h' := congrArg (fun w => w.rightAct τ) h
    simpa [← BoolSeq.rightAct_mul, mul_assoc] using h'
  fixedPointFree := by
    intro z hz heq
    have h := congrArg (fun w => w.rightAct τ⁻¹) heq
    exact α.fixedPointFree (z.rightAct τ⁻¹) hz (by
      simpa [← BoolSeq.rightAct_mul, mul_assoc] using h)
  active := by
    obtain ⟨x, hx, hout⟩ := α.active
    refine ⟨x.rightAct τ, ?_, ?_⟩
    · simpa [← BoolSeq.rightAct_mul, mul_assoc] using hx
    · change (α.label ((x.rightAct τ).rightAct τ⁻¹)).rightAct τ ∉ fullyFixed G
      simpa [← BoolSeq.rightAct_mul, mul_assoc,
        rightAct_mem_fullyFixed_iff_of_normalizer G τ hτ] using hout

/-- Exact transport law: coordinate conjugation conjugates the ambient
permutation tested by `preservesLabel`. -/
theorem preservesLabel_coordinateConjugateReplica_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (τ σ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) :
    preservesLabel (coordinateConjugateReplica α τ hτ) σ ↔
      preservesLabel α (τ * σ * τ⁻¹) := by
  constructor
  · rintro ⟨hs, he⟩
    constructor
    · intro x hx
      have h := hs (x.rightAct τ) (by
        simpa [coordinateConjugateReplica, ← BoolSeq.rightAct_mul, mul_assoc])
      simpa [coordinateConjugateReplica, ← BoolSeq.rightAct_mul, mul_assoc] using h
    · intro x hx
      have h := he (x.rightAct τ) (by
        simpa [coordinateConjugateReplica, ← BoolSeq.rightAct_mul, mul_assoc])
      have h' := congrArg (fun z => z.rightAct τ⁻¹) h
      simpa [coordinateConjugateReplica, ← BoolSeq.rightAct_mul, mul_assoc] using h'
  · rintro ⟨hs, he⟩
    constructor
    · intro z hz
      change ((z.rightAct σ).rightAct τ⁻¹) ∈ α.source
      simpa [← BoolSeq.rightAct_mul, mul_assoc] using hs (z.rightAct τ⁻¹) hz
    · intro z hz
      change (α.label ((z.rightAct σ).rightAct τ⁻¹)).rightAct τ =
        ((α.label (z.rightAct τ⁻¹)).rightAct τ).rightAct σ
      have h := he (z.rightAct τ⁻¹) hz
      have h' := congrArg (fun w => w.rightAct τ) h
      simpa [← BoolSeq.rightAct_mul, mul_assoc] using h'

/-- Centralization makes the transport law pointwise coverage-equivalent on
actual bad permutations. -/
theorem actualLabelCovers_coordinateConjugateReplica_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (τ : Equiv.Perm (Fin n))
    (hτ : CentralizesOutsideStab G τ) (b : BadPermutation G) :
    ActualLabelCovers (coordinateConjugateReplica α τ
      (coordinateNormalizer_of_centralizesOutsideStab G τ hτ)) b ↔
      ActualLabelCovers α b := by
  have hc := hτ.2 b.1 b.2.1
  have hconj : τ * b.1 * τ⁻¹ = b.1 := by
    calc
      τ * b.1 * τ⁻¹ = b.1 * τ * τ⁻¹ := by rw [hc]
      _ = b.1 := by simp [mul_assoc]
  change (¬ preservesLabel (coordinateConjugateReplica α τ
      (coordinateNormalizer_of_centralizesOutsideStab G τ hτ)) b.1) ↔
    ¬ preservesLabel α b.1
  rw [preservesLabel_coordinateConjugateReplica_iff, hconj]

/-- Thus the constructed clone has literally equal actual bad coverage; this is
a theorem, not a caller-supplied `CoverageEquivalent` assumption. -/
theorem actualBadCoverage_coordinateConjugateReplica
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (τ : Equiv.Perm (Fin n))
    (hτ : CentralizesOutsideStab G τ) :
    actualBadCoverage (coordinateConjugateReplica α τ
      (coordinateNormalizer_of_centralizesOutsideStab G τ hτ)) =
      actualBadCoverage α := by
  ext b
  rw [mem_actualBadCoverage, mem_actualBadCoverage]
  exact actualLabelCovers_coordinateConjugateReplica_iff α τ hτ b

/-- Replacement theorem wired directly to a centralizer conjugate.  There is
no coverage-equivalence premise: equality is discharged by the construction. -/
theorem finiteSeparating_replace_centralizerReplica
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (old : ActiveFixedPointFreeLabel G)
    (τ : Equiv.Perm (Fin n))
    (hτ : CentralizesOutsideStab G τ)
    (hFinite : FiniteSeparatingActiveLabelFamily G labels) :
    FiniteSeparatingActiveLabelFamily G
      (coordinateConjugateReplica old τ
          (coordinateNormalizer_of_centralizesOutsideStab G τ hτ) ::
        actualLabelSurvivors labels old) := by
  let clone := coordinateConjugateReplica old τ
    (coordinateNormalizer_of_centralizesOutsideStab G τ hτ)
  apply finiteSeparating_replace_of_coverage_inclusion labels old clone hFinite
  intro b hb
  apply Finset.mem_union_left
  have heq := actualBadCoverage_coordinateConjugateReplica old τ hτ
  exact heq ▸ hb

/-! ## Normalizer orbit batches

Centralizers need not move a source at all (for example the centre of a
faithful symmetric action is trivial).  Thus neither Boolean representability
nor `KActExact` can imply an unused centralizer replica hypothesis: those
properties control labels, not the centralizer of the coordinate action.  The
correct finite resource is the whole coordinate-normalizer orbit. -/

theorem coordinateNormalizer_one (G : Subgroup (Equiv.Perm (Fin n))) :
    CoordinateNormalizer G 1 := by
  intro σ
  simp

theorem coordinateNormalizer_mul
    (G : Subgroup (Equiv.Perm (Fin n))) (τ υ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) (hυ : CoordinateNormalizer G υ) :
    CoordinateNormalizer G (τ * υ) := by
  intro σ
  simpa [mul_assoc] using (hτ (υ * σ * υ⁻¹)).trans (hυ σ)

theorem coordinateNormalizer_inv
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) : CoordinateNormalizer G τ⁻¹ := by
  intro σ
  simpa [mul_assoc] using (hτ (τ⁻¹ * σ * τ)).symm

/-- All coordinate normalizers, as a finite list. -/
noncomputable def coordinateNormalizers
    (G : Subgroup (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (CoordinateNormalizer G)).toList

@[simp] theorem mem_coordinateNormalizers
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)) :
    τ ∈ coordinateNormalizers G ↔ CoordinateNormalizer G τ := by
  classical
  simp [coordinateNormalizers]

/-- The finite batch of every normalizer-conjugate of one actual label. -/
noncomputable def normalizerOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : List (ActiveFixedPointFreeLabel G) := by
  classical
  exact (coordinateNormalizers G).pmap
    (fun τ hτ => coordinateConjugateReplica α τ
      ((mem_coordinateNormalizers G τ).mp hτ))
    (by intro τ hτ; exact hτ)

theorem mem_normalizerOrbit_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G) :
    β ∈ normalizerOrbit α ↔
      ∃ (τ : Equiv.Perm (Fin n)) (hτ : CoordinateNormalizer G τ),
        β = coordinateConjugateReplica α τ hτ := by
  classical
  simp only [normalizerOrbit, List.mem_pmap]
  constructor
  · rintro ⟨τ, hmem, rfl⟩
    exact ⟨τ, (mem_coordinateNormalizers G τ).mp hmem, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, (mem_coordinateNormalizers G τ).mpr hτ, rfl⟩

/-- Labels are determined by their data fields; all remaining fields are
propositions. -/
theorem activeFixedPointFreeLabel_ext
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G)
    (hs : α.source = β.source) (hl : α.label = β.label) : α = β := by
  cases α
  cases β
  cases hs
  cases hl
  rfl

/-- The original label occurs in its normalizer batch. -/
theorem self_mem_normalizerOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : α ∈ normalizerOrbit α := by
  rw [mem_normalizerOrbit_iff]
  refine ⟨1, coordinateNormalizer_one G, ?_⟩
  apply activeFixedPointFreeLabel_ext
  · ext z
    simp [coordinateConjugateReplica]
  · funext z
    simp [coordinateConjugateReplica]

/-- Conjugation by a coordinate normalizer preserves the pointwise stabilizer
of the fully-fixed reservoir. -/
theorem mem_outsideStab_conj_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (τ σ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) :
    τ * σ * τ⁻¹ ∈ outsideStab G ↔ σ ∈ outsideStab G := by
  constructor
  · intro h x hx
    have hxτ : x.rightAct τ⁻¹ ∈ fullyFixed G :=
      (rightAct_mem_fullyFixed_iff_of_normalizer G τ⁻¹
        (coordinateNormalizer_inv G τ hτ) x).2 hx
    have hs := h (x.rightAct τ⁻¹) hxτ
    have hs' := congrArg (fun z => z.rightAct τ) hs
    simpa [← BoolSeq.rightAct_mul, mul_assoc] using hs'
  · intro h x hx
    have hx' : x.rightAct τ ∈ fullyFixed G :=
      (rightAct_mem_fullyFixed_iff_of_normalizer G τ hτ x).2 hx
    have hs := h (x.rightAct τ) hx'
    have hs' := congrArg (fun z => z.rightAct τ⁻¹) hs
    simpa [← BoolSeq.rightAct_mul, mul_assoc] using hs'

/-- Conjugation acts on actual bad permutations. -/
noncomputable def conjugateBad
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) (b : BadPermutation G) : BadPermutation G :=
  ⟨τ * b.1 * τ⁻¹,
    (mem_outsideStab_conj_iff G τ b.1 hτ).2 b.2.1,
    fun hg => b.2.2 ((hτ b.1).mp hg)⟩

/-- A single normalizer replica transports, rather than pointwise preserves,
coverage. -/
theorem actualLabelCovers_replica_iff_conjugateBad
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (τ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) (b : BadPermutation G) :
    ActualLabelCovers (coordinateConjugateReplica α τ hτ) b ↔
      ActualLabelCovers α (conjugateBad G τ hτ b) := by
  exact not_congr (preservesLabel_coordinateConjugateReplica_iff α τ b.1 hτ)

/-- Membership in batch coverage is an existential over normalizer conjugates
of the tested bad permutation. -/
theorem mem_actualBadCoverageUnion_normalizerOrbit_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (b : BadPermutation G) :
    b ∈ actualBadCoverageUnion (normalizerOrbit α) ↔
      ∃ (τ : Equiv.Perm (Fin n)) (hτ : CoordinateNormalizer G τ),
        ActualLabelCovers α (conjugateBad G τ hτ b) := by
  rw [mem_actualBadCoverageUnion]
  constructor
  · rintro ⟨β, hβ, hb⟩
    obtain ⟨τ, hτ, rfl⟩ := (mem_normalizerOrbit_iff α β).mp hβ
    exact ⟨τ, hτ, (actualLabelCovers_replica_iff_conjugateBad α τ hτ b).mp hb⟩
  · rintro ⟨τ, hτ, hb⟩
    exact ⟨coordinateConjugateReplica α τ hτ,
      (mem_normalizerOrbit_iff α _).mpr ⟨τ, hτ, rfl⟩,
      (actualLabelCovers_replica_iff_conjugateBad α τ hτ b).mpr hb⟩

/-- The raw coverage of a complete normalizer batch is invariant under
conjugation by every normalizer.  This is where orbit closure replaces the old
pointwise-centralizer requirement. -/
theorem actualBadCoverageUnion_normalizerOrbit_conjugate_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (τ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) (b : BadPermutation G) :
    conjugateBad G τ hτ b ∈ actualBadCoverageUnion (normalizerOrbit α) ↔
      b ∈ actualBadCoverageUnion (normalizerOrbit α) := by
  rw [mem_actualBadCoverageUnion_normalizerOrbit_iff,
    mem_actualBadCoverageUnion_normalizerOrbit_iff]
  constructor
  · rintro ⟨υ, hυ, hb⟩
    refine ⟨υ * τ, coordinateNormalizer_mul G υ τ hυ hτ, ?_⟩
    exact hb
  · rintro ⟨υ, hυ, hb⟩
    refine ⟨υ * τ⁻¹, coordinateNormalizer_mul G υ τ⁻¹ hυ
      (coordinateNormalizer_inv G τ hτ), ?_⟩
    convert hb using 1 <;> simp [conjugateBad, mul_assoc]

/-- The source resource made available by normalizer closure.  Its cardinal is
literally the number of distinct source replicas (duplicates are quotiented by
`Finset`). -/
noncomputable def normalizerSourceOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : Finset (Set (BoolSeq n)) := by
  classical
  exact (normalizerOrbit α).toFinset.image ActiveFixedPointFreeLabel.source

/-- There is always at least one source orbit, while its cardinal is bounded by
the number of normalizers.  Equality with the usual orbit/stabilizer index may
be recovered by counting fibres; importantly, no larger uniform lower bound is
available when every normalizer stabilizes the source. -/
theorem normalizerSourceOrbit_card_bounds
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) :
    1 ≤ (normalizerSourceOrbit α).card ∧
      (normalizerSourceOrbit α).card ≤ (coordinateNormalizers G).length := by
  classical
  constructor
  · rw [Finset.one_le_card]
    refine ⟨α.source, ?_⟩
    rw [normalizerSourceOrbit, Finset.mem_image]
    exact ⟨α, by simpa using self_mem_normalizerOrbit α, rfl⟩
  · calc
      (normalizerSourceOrbit α).card ≤ (normalizerOrbit α).toFinset.card :=
        Finset.card_image_le
      _ ≤ (normalizerOrbit α).length := List.toFinset_card_le _
      _ = (coordinateNormalizers G).length := by
        simp [normalizerOrbit]

/-- Batch augmentation retains every old bad coverage, without any
centralizer or unused-source hypothesis. -/
theorem actualBadCoverage_subset_normalizerOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) :
    actualBadCoverage α ⊆ actualBadCoverageUnion (normalizerOrbit α) := by
  intro b hb
  rw [mem_actualBadCoverageUnion]
  exact ⟨α, self_mem_normalizerOrbit α,
    (mem_actualBadCoverage α b).mp hb⟩

/-- Replacement by the complete normalizer batch preserves finite separation.
This is the batch analogue of the former centralizer single-clone theorem and
has no source-supply assumption. -/
theorem finiteSeparating_replace_normalizerOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (old : ActiveFixedPointFreeLabel G)
    (hFinite : FiniteSeparatingActiveLabelFamily G labels) :
    FiniteSeparatingActiveLabelFamily G
      (normalizerOrbit old ++ actualLabelSurvivors labels old) := by
  intro σ hσOutside hPres
  apply hFinite σ hσOutside
  intro α hα
  by_cases hEq : α = old
  · subst α
    exact hPres old (by simp [self_mem_normalizerOrbit])
  · exact hPres α (by simp [hα, hEq])

end PermGroupBoolean.FixedPointFree

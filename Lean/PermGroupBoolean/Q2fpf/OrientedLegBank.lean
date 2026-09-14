import PermGroupBoolean.Q2fpf.EndpointMarkerRelocation
import PermGroupBoolean.Q2fpf.ClassifiedLabelBank

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {ι : Type*}

/-- The decoded source leg for ordered index `(i, b)`, defined honestly as a
preimage of a `Q`-visible target locus. -/
def orderedLegSource
    (Q : BoolSeq n → BoolSeq n)
    (visibleTarget : ι → Bool → Set (BoolSeq n))
    (i : ι) (b : Bool) : Set (BoolSeq n) :=
  {x | Q x ∈ visibleTarget i b}

/-- Ordered-leg stabilizer attached to one decoded source leg. -/
def orderedLegStabilizer
    (Q : BoolSeq n → BoolSeq n)
    (visibleTarget : ι → Bool → Set (BoolSeq n))
    (i : ι) (b : Bool) : Subgroup (Equiv.Perm (Fin n)) :=
  relationStabilizer (orderedLegSource (Q := Q) visibleTarget i b)

/-- Ambient finite-index meet of all ordered-leg stabilizers. -/
def orderedLegStabilizerMeet
    (Q : BoolSeq n → BoolSeq n)
    (visibleTarget : ι → Bool → Set (BoolSeq n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  ⨅ j : ι × Bool, orderedLegStabilizer (Q := Q) visibleTarget j.1 j.2

theorem orderedLegSource_rightAct_mem_of_mem_Sym
    {Q : BoolSeq n → BoolSeq n}
    {P : Subgroup (Equiv.Perm (Fin n))}
    {visibleTarget : ι → Bool → Set (BoolSeq n)}
    (hSym_le_P : Sym Q ≤ P)
    (hVisibleTarget_invariant : ∀ i b, P ≤ relationStabilizer (visibleTarget i b))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym Q)
    {i : ι} {b : Bool} {x : BoolSeq n}
    (hx : x ∈ orderedLegSource (Q := Q) visibleTarget i b) :
    x.rightAct σ ∈ orderedLegSource (Q := Q) visibleTarget i b := by
  change Q x ∈ visibleTarget i b at hx
  change Q (x.rightAct σ) ∈ visibleTarget i b
  have hσP : σ ∈ P := hSym_le_P hσ
  have hAct :
      (Q x).rightAct σ ∈ visibleTarget i b :=
    (hVisibleTarget_invariant i b hσP (Q x)).1 hx
  simpa [hσ x] using hAct

theorem orderedLegSource_mem_iff_rightAct_of_mem_Sym
    {Q : BoolSeq n → BoolSeq n}
    {P : Subgroup (Equiv.Perm (Fin n))}
    {visibleTarget : ι → Bool → Set (BoolSeq n)}
    (hSym_le_P : Sym Q ≤ P)
    (hVisibleTarget_invariant : ∀ i b, P ≤ relationStabilizer (visibleTarget i b))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym Q)
    (i : ι) (b : Bool) (x : BoolSeq n) :
    x ∈ orderedLegSource (Q := Q) visibleTarget i b ↔
      x.rightAct σ ∈ orderedLegSource (Q := Q) visibleTarget i b := by
  constructor
  · intro hx
    exact orderedLegSource_rightAct_mem_of_mem_Sym
      hSym_le_P hVisibleTarget_invariant hσ hx
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym Q := (Sym Q).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ orderedLegSource (Q := Q) visibleTarget i b :=
      orderedLegSource_rightAct_mem_of_mem_Sym
        hSym_le_P hVisibleTarget_invariant hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem symm_le_relationStabilizer_orderedLegSource
    {Q : BoolSeq n → BoolSeq n}
    {P : Subgroup (Equiv.Perm (Fin n))}
    {visibleTarget : ι → Bool → Set (BoolSeq n)}
    (hSym_le_P : Sym Q ≤ P)
    (hVisibleTarget_invariant : ∀ i b, P ≤ relationStabilizer (visibleTarget i b))
    (i : ι) (b : Bool) :
    Sym Q ≤ relationStabilizer (orderedLegSource (Q := Q) visibleTarget i b) := by
  intro σ hσ x
  exact orderedLegSource_mem_iff_rightAct_of_mem_Sym
    hSym_le_P hVisibleTarget_invariant hσ i b x

/-- Honest endpoint package for an oriented leg-bank decoder.

This is the non-circular fallback endpoint:

1. the map itself is explicit (`Q`, with `IsGMap G Q`, endpoint swap, FPF);
2. every ordered source leg is recovered from `Q` as a preimage of a visible
   ordered target locus `visibleTarget i b`;
3. `Sym Q` is only assumed to lie in an ambient seal `P`;
4. each visible target locus is `P`-invariant, giving decoder-side
   `Sym Q ≤` each real ordered-leg stabilizer;
5. an ambient finite meet identity in `P` then forces `Sym Q = G`.
-/
structure OrientedLegBankEndpoint (n : ℕ) (ι : Type*) [Fintype ι] where
  G : Subgroup (Equiv.Perm (Fin n))
  P : Subgroup (Equiv.Perm (Fin n))
  Q : BoolSeq n → BoolSeq n
  visibleTarget : ι → Bool → Set (BoolSeq n)
  isGMap_Q : IsGMap G Q
  Q_zero : Q BoolSeq.zero = BoolSeq.one
  Q_one : Q BoolSeq.one = BoolSeq.zero
  Q_fixedPointFree : FixedPointFree Q
  visibleTarget_pairwise_disjoint :
    ∀ i b j c, (i, b) ≠ (j, c) →
      Disjoint (visibleTarget i b) (visibleTarget j c)
  visibleTarget_ambient_invariant :
    ∀ i b, P ≤ relationStabilizer (visibleTarget i b)
  symm_le_ambient : Sym Q ≤ P
  ambient_meet_eq_G :
    P ⊓ orderedLegStabilizerMeet (Q := Q) (visibleTarget := visibleTarget) = G

namespace OrientedLegBankEndpoint

variable {ι : Type*} [Fintype ι]
variable (d : OrientedLegBankEndpoint n ι)

/-- Decoded ordered source leg `(i,b)` extracted from `Q`. -/
def sourceLeg (i : ι) (b : Bool) : Set (BoolSeq n) :=
  orderedLegSource (Q := d.Q) d.visibleTarget i b

theorem sourceLeg_pairwise_disjoint :
    ∀ i b j c, (i, b) ≠ (j, c) →
      Disjoint (d.sourceLeg i b) (d.sourceLeg j c) := by
  intro i b j c hne
  refine Set.disjoint_left.2 ?_
  intro x hxib hxjc
  change d.Q x ∈ d.visibleTarget i b at hxib
  change d.Q x ∈ d.visibleTarget j c at hxjc
  exact (Set.disjoint_left.mp (d.visibleTarget_pairwise_disjoint i b j c hne)) hxib hxjc

theorem symm_le_sourceLeg_stabilizer (i : ι) (b : Bool) :
    Sym d.Q ≤ relationStabilizer (d.sourceLeg i b) := by
  simpa [sourceLeg] using
    (symm_le_relationStabilizer_orderedLegSource
      (Q := d.Q) (P := d.P) (visibleTarget := d.visibleTarget)
      d.symm_le_ambient d.visibleTarget_ambient_invariant i b)

theorem subgroup_le_sourceLeg_stabilizer (i : ι) (b : Bool) :
    d.G ≤ relationStabilizer (d.sourceLeg i b) := by
  have hG_le_Sym : d.G ≤ Sym d.Q := IsGMap.le_Sym d.isGMap_Q
  intro σ hσG
  exact d.symm_le_sourceLeg_stabilizer i b (hG_le_Sym hσG)

theorem symm_le_orderedLegStabilizerMeet :
    Sym d.Q ≤ orderedLegStabilizerMeet (Q := d.Q) (visibleTarget := d.visibleTarget) := by
  intro σ hσ
  rw [orderedLegStabilizerMeet, Subgroup.mem_iInf]
  intro j
  simpa [orderedLegStabilizer, sourceLeg] using
    (d.symm_le_sourceLeg_stabilizer j.1 j.2 hσ)

theorem symm_le_G : Sym d.Q ≤ d.G := by
  intro σ hσ
  have hσP : σ ∈ d.P := d.symm_le_ambient hσ
  have hσMeet :
      σ ∈ orderedLegStabilizerMeet (Q := d.Q) (visibleTarget := d.visibleTarget) :=
    d.symm_le_orderedLegStabilizerMeet hσ
  have hσAmbient :
      σ ∈ d.P ⊓ orderedLegStabilizerMeet (Q := d.Q) (visibleTarget := d.visibleTarget) :=
    ⟨hσP, hσMeet⟩
  rw [d.ambient_meet_eq_G] at hσAmbient
  exact hσAmbient

theorem G_le_Sym_Q : d.G ≤ Sym d.Q :=
  IsGMap.le_Sym d.isGMap_Q

theorem Sym_Q_eq_G : Sym d.Q = d.G := by
  apply le_antisymm
  · exact d.symm_le_G
  · exact d.G_le_Sym_Q

theorem toFPFRepresentable : FPFRepresentable d.G := by
  exact ⟨d.Q, d.Sym_Q_eq_G, d.Q_fixedPointFree⟩

end OrientedLegBankEndpoint

end PermGroupBoolean.Q2fpf

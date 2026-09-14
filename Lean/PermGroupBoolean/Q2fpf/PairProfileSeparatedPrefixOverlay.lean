import PermGroupBoolean.Q2fpf.PrefixXorActiveOverlay
import PermGroupBoolean.Q2fpf.Bridge2Helpers
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- Ordered ambient profile of a Boolean pair: source weight, target weight,
and common support weight. -/
structure OrderedPairProfile where
  sourceCard : ℕ
  targetCard : ℕ
  overlapCard : ℕ
  deriving DecidableEq, Repr

namespace OrderedPairProfile

@[ext] theorem ext
    {p q : OrderedPairProfile}
    (hSource : p.sourceCard = q.sourceCard)
    (hTarget : p.targetCard = q.targetCard)
    (hOverlap : p.overlapCard = q.overlapCard) :
    p = q := by
  cases p
  cases q
  simp_all

end OrderedPairProfile

/-- The ordered profile of an ambient Boolean pair. -/
def orderedPairProfile (A Y : BoolSeq n) : OrderedPairProfile where
  sourceCard := A.lambda.card
  targetCard := Y.lambda.card
  overlapCard := (A.lambda ∩ Y.lambda).card

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun z : BoolSeq n => z.rightAct σ) := by
  intro z w h
  funext i
  have := congrFun h (σ.symm i)
  simpa using this

private abbrev PairFiber
    (A Y : BoolSeq n) (ab : Bool × Bool) :=
  {i : Fin n // A i = ab.1 ∧ Y i = ab.2}

private theorem pairFiber_tt_card (A Y : BoolSeq n) :
    Fintype.card (PairFiber A Y (true, true)) = (A.lambda ∩ Y.lambda).card := by
  classical
  exact Fintype.card_of_subtype (A.lambda ∩ Y.lambda) <| by
    intro i
    simp [BoolSeq.mem_lambda]

private theorem pairFiber_tf_card (A Y : BoolSeq n) :
    Fintype.card (PairFiber A Y (true, false)) =
      A.lambda.card - (A.lambda ∩ Y.lambda).card := by
  classical
  calc
    Fintype.card (PairFiber A Y (true, false))
        = (A.lambda \ Y.lambda).card := by
            exact Fintype.card_of_subtype (A.lambda \ Y.lambda) <| by
              intro i
              simp [BoolSeq.mem_lambda]
    _ = A.lambda.card - (A.lambda ∩ Y.lambda).card := by
      simpa [Finset.inter_comm] using
        (Finset.card_sdiff (s := Y.lambda) (t := A.lambda))

private theorem pairFiber_ft_card (A Y : BoolSeq n) :
    Fintype.card (PairFiber A Y (false, true)) =
      Y.lambda.card - (A.lambda ∩ Y.lambda).card := by
  classical
  calc
    Fintype.card (PairFiber A Y (false, true))
        = (Y.lambda \ A.lambda).card := by
            exact Fintype.card_of_subtype (Y.lambda \ A.lambda) <| by
              intro i
              constructor
              · intro h
                have h' : Y i = true ∧ A i = false := by
                  simpa [BoolSeq.mem_lambda] using h
                exact ⟨h'.2, h'.1⟩
              · rintro ⟨hA, hY⟩
                have h' : Y i = true ∧ A i = false := ⟨hY, hA⟩
                simpa [BoolSeq.mem_lambda] using h'
    _ = Y.lambda.card - (A.lambda ∩ Y.lambda).card := by
      simpa [Finset.inter_comm] using
        (Finset.card_sdiff (s := A.lambda) (t := Y.lambda))

private theorem pairFiber_ff_card (A Y : BoolSeq n) :
    Fintype.card (PairFiber A Y (false, false)) =
      n - (A.lambda.card + Y.lambda.card - (A.lambda ∩ Y.lambda).card) := by
  classical
  change Fintype.card {i : Fin n | A i = false ∧ Y i = false} =
    n - (A.lambda.card + Y.lambda.card - (A.lambda ∩ Y.lambda).card)
  have hUnion :
      (A.lambda ∪ Y.lambda).card =
        A.lambda.card + Y.lambda.card - (A.lambda ∩ Y.lambda).card := by
    have hCard := Finset.card_union_add_card_inter A.lambda Y.lambda
    omega
  calc
    Fintype.card (PairFiber A Y (false, false))
        = ((A.lambda ∪ Y.lambda)ᶜ).card := by
            exact Fintype.card_of_subtype ((A.lambda ∪ Y.lambda)ᶜ) <| by
              intro i
              simp [BoolSeq.mem_lambda]
    _ = n - (A.lambda ∪ Y.lambda).card := by
      simpa using Finset.card_compl (A.lambda ∪ Y.lambda)
    _ = n - (A.lambda.card + Y.lambda.card - (A.lambda ∩ Y.lambda).card) := by
      rw [hUnion]

private theorem pairFiber_card_eq_of_profile_eq
    {A Y A' Y' : BoolSeq n}
    (hProf : orderedPairProfile A Y = orderedPairProfile A' Y')
    (ab : Bool × Bool) :
    Fintype.card (PairFiber A' Y' ab) = Fintype.card (PairFiber A Y ab) := by
  have hSource := congrArg OrderedPairProfile.sourceCard hProf
  have hTarget := congrArg OrderedPairProfile.targetCard hProf
  have hOverlap := congrArg OrderedPairProfile.overlapCard hProf
  simp [orderedPairProfile] at hSource hTarget hOverlap
  rcases ab with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [pairFiber_ff_card, pairFiber_ft_card, pairFiber_tf_card,
      pairFiber_tt_card, hSource, hTarget, hOverlap]

private noncomputable def pairFiberEquivOfProfileEq
    {A Y A' Y' : BoolSeq n}
    (hProf : orderedPairProfile A Y = orderedPairProfile A' Y')
    (ab : Bool × Bool) :
    PairFiber A' Y' ab ≃ PairFiber A Y ab :=
  Classical.choice (Fintype.card_eq.mp (pairFiber_card_eq_of_profile_eq hProf ab))

private noncomputable def pairFiberPartitionEquiv
    (A Y : BoolSeq n) :
    Fin n ≃ Σ ab : Bool × Bool, PairFiber A Y ab where
  toFun i := ⟨(A i, Y i), ⟨i, rfl, rfl⟩⟩
  invFun s := s.2.1
  left_inv i := rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, ⟨i, hA, hY⟩⟩
    cases hA
    cases hY
    rfl

/-- Profile equality produces an ambient coordinate permutation carrying one
ordered Boolean pair to the other. -/
noncomputable def pairProfilePermOfEq
    {A Y A' Y' : BoolSeq n}
    (hProf : orderedPairProfile A Y = orderedPairProfile A' Y') :
    Equiv.Perm (Fin n) :=
  (pairFiberPartitionEquiv A' Y').trans <|
    (Equiv.sigmaCongrRight (pairFiberEquivOfProfileEq hProf)).trans <|
      (pairFiberPartitionEquiv A Y).symm

@[simp] theorem pairProfilePermOfEq_apply
    {A Y A' Y' : BoolSeq n}
    (hProf : orderedPairProfile A Y = orderedPairProfile A' Y')
    (i : Fin n) :
    pairProfilePermOfEq hProf i =
      (pairFiberEquivOfProfileEq hProf (A' i, Y' i) ⟨i, rfl, rfl⟩).1 :=
  rfl

private theorem overlap_rightAct_finset
    (A Y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (A.rightAct σ).lambda ∩ (Y.rightAct σ).lambda =
      (A.lambda ∩ Y.lambda).map σ.symm.toEmbedding := by
  ext i
  simp [BoolSeq.lambda_rightAct, BoolSeq.mem_lambda]

/-- The ordered pair profile is invariant under the ambient coordinate action. -/
theorem orderedPairProfile_rightAct_invariant
    (A Y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    orderedPairProfile (A.rightAct σ) (Y.rightAct σ) = orderedPairProfile A Y := by
  refine OrderedPairProfile.ext ?_ ?_ ?_
  · simp [orderedPairProfile, BoolSeq.lambda_rightAct]
  · simp [orderedPairProfile, BoolSeq.lambda_rightAct]
  · rw [orderedPairProfile, orderedPairProfile, overlap_rightAct_finset, Finset.card_map]

/-- Two ordered Boolean pairs lie in the same full `S_n` orbit exactly when
their ordered pair profiles agree. -/
theorem orderedPairProfile_eq_iff_exists_perm
    (A Y A' Y' : BoolSeq n) :
    orderedPairProfile A Y = orderedPairProfile A' Y' ↔
      ∃ σ : Equiv.Perm (Fin n),
        A.rightAct σ = A' ∧ Y.rightAct σ = Y' := by
  constructor
  · intro hProf
    refine ⟨pairProfilePermOfEq hProf, ?_, ?_⟩
    · funext i
      change A (pairProfilePermOfEq hProf i) = A' i
      simpa [pairProfilePermOfEq_apply] using
        (pairFiberEquivOfProfileEq hProf (A' i, Y' i) ⟨i, rfl, rfl⟩).2.1
    · funext i
      change Y (pairProfilePermOfEq hProf i) = Y' i
      simpa [pairProfilePermOfEq_apply] using
        (pairFiberEquivOfProfileEq hProf (A' i, Y' i) ⟨i, rfl, rfl⟩).2.2
  · rintro ⟨σ, hA, hY⟩
    calc
      orderedPairProfile A Y
          = orderedPairProfile (A.rightAct σ) (Y.rightAct σ) :=
              (orderedPairProfile_rightAct_invariant A Y σ).symm
      _ = orderedPairProfile A' Y' := by simp [hA, hY]

namespace ActiveFPFLabel

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- A canonical source witness for the pair profile of an active label. -/
noncomputable def witness (α : ActiveFPFLabel G) : BoolSeq n :=
  Classical.choose α.active

theorem witness_mem_source (α : ActiveFPFLabel G) :
    α.witness ∈ α.source :=
  (Classical.choose_spec α.active).1

/-- The ordered pair profile realized by any source point of an active label. -/
noncomputable def canonicalPairProfile (α : ActiveFPFLabel G) : OrderedPairProfile :=
  orderedPairProfile α.witness (α.label α.witness)

theorem canonicalPairProfile_eq_of_mem_source
    (α : ActiveFPFLabel G)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    orderedPairProfile A (α.label A) = α.canonicalPairProfile := by
  obtain ⟨σ, hσEq⟩ :=
    α.source_transitive α.witness α.witness_mem_source A hA
  rw [hσEq, α.equivariant σ σ.property α.witness α.witness_mem_source]
  exact orderedPairProfile_rightAct_invariant _ _ _

end ActiveFPFLabel

private theorem canonicalStrictPrefixRelation_mem_fullyFixed
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A : BoolSeq n}
    (hA : A ∈ canonicalStrictPrefixRelation G) :
    A ∈ fullyFixed G := by
  let B := canonicalOrderedPointOrbitBlocks (G := G)
  have hA' : A ∈ B.strictPrefixRelation := by
    simpa [B, canonicalStrictPrefixRelation] using hA
  rcases hA' with ⟨k, hk1, hkLt, rfl⟩
  intro σ hσ
  have hσRelCanon : σ ∈ relationStabilizer (canonicalStrictPrefixRelation G) := by
    have hσU : σ ∈ outsideStab G := le_outsideStab G hσ
    simpa [relationStabilizer_canonicalStrictPrefixRelation (G := G)] using hσU
  have hσRel : σ ∈ relationStabilizer B.strictPrefixRelation := by
    simpa [B, canonicalStrictPrefixRelation] using hσRelCanon
  simpa [B] using
    B.prefixRow_rightAct_eq_self_of_mem_relationStabilizer hσRel hk1 hkLt

private theorem canonicalStrictPrefixRelation_mem_relationInterior
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A : BoolSeq n}
    (hA : A ∈ canonicalStrictPrefixRelation G) :
    A ∈ relationInterior (canonicalStrictPrefixRelation G) := by
  let B := canonicalOrderedPointOrbitBlocks (G := G)
  have hA' : A ∈ B.strictPrefixRelation := by
    simpa [B, canonicalStrictPrefixRelation] using hA
  rcases hA' with ⟨k, hk1, hkLt, rfl⟩
  have hkPos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk1
  refine ⟨by simpa [B, canonicalStrictPrefixRelation], ?_, ?_⟩
  · intro hZero
    have hCard :=
      B.prefixRow_card_lt_card (k := 0) (l := k) (Nat.le_of_lt hkLt) hkPos
    rw [B.prefixRow_zero_eq_zero, hZero, BoolSeq.lambda_zero,
      Finset.card_empty] at hCard
    exact Nat.lt_irrefl _ hCard
  · intro hOne
    have hCard :=
      B.prefixRow_card_lt_card (k := k) (l := B.blockCount) le_rfl hkLt
    rw [B.prefixRow_blockCount_eq_one, hOne, BoolSeq.lambda_one,
      Finset.card_univ] at hCard
    exact Nat.lt_irrefl _ hCard

private theorem relationDirectFPF_eq_zero_of_mem_canonicalStrictPrefixRelation
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A : BoolSeq n}
    (hA : A ∈ canonicalStrictPrefixRelation G) :
    relationDirectFPF (canonicalStrictPrefixRelation G) A = BoolSeq.zero := by
  have hInt :
      A ∈ relationInterior (canonicalStrictPrefixRelation G) :=
    canonicalStrictPrefixRelation_mem_relationInterior hA
  simp [relationDirectFPF, hInt]

private theorem relationDirectFPF_eq_complement_of_not_mem_canonicalStrictPrefixRelation
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A : BoolSeq n}
    (hA : A ∉ canonicalStrictPrefixRelation G) :
    relationDirectFPF (canonicalStrictPrefixRelation G) A = A.complement := by
  have hInt : A ∉ relationInterior (canonicalStrictPrefixRelation G) := by
    intro hInt
    exact hA hInt.1
  by_cases hZero : A = BoolSeq.zero
  · subst hZero
    have hNotInt :
        (BoolSeq.zero : BoolSeq n) ∉
          relationInterior (canonicalStrictPrefixRelation G) := by
      intro h
      exact h.2.1 rfl
    simp [relationDirectFPF, hNotInt]
  · simp [relationDirectFPF, hInt, hZero]

/-- Automatic local input for the pair-profile prefix/XOR overlay.  Only the
geometric separation hypotheses remain explicit. -/
structure PairProfileSeparatedPrefixOverlayData
    [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) where
  selection : PrefixXorActiveOverlaySelection (n := n) G
  mask : selection.Mask
  relocated_sources_disjoint :
    selection.RelocatedSourcesPairwiseDisjoint mask
  relocated_noncomplement :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ A ∈ α.source, α.label A ≠ A.complement
  relocated_profiles_distinct :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ β ∈ selection.relocatedSelection mask,
        α ≠ β → α.canonicalPairProfile ≠ β.canonicalPairProfile

namespace PairProfileSeparatedPrefixOverlayData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable [NeZero n]

/-- The relocated active family compiled from the selection and masks. -/
abbrev relocatedSelection
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  d.selection.relocatedSelection d.mask

/-- The final map produced by the automated pair-profile overlay. -/
abbrev compiledMap
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G) :
    BoolSeq n → BoolSeq n :=
  generalFinalMap (canonicalStrictPrefixRelation G) d.relocatedSelection

private theorem selected_disjoint
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G) :
    sourcePairwiseDisjoint d.relocatedSelection.toList :=
  d.selection.relocatedSelection_sourcePairwiseDisjoint
    d.mask d.relocated_sources_disjoint

private theorem generalOverlayLabel_on_label
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G)
    {α : ActiveFPFLabel G} (hα : α ∈ d.relocatedSelection)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    generalOverlayLabel d.relocatedSelection A = α.label A := by
  classical
  rw [generalOverlayLabel]
  split
  · next h =>
      have hc := Classical.choose_spec h
      have heq : Classical.choose h = α := by
        by_contra hne
        have hd :=
          d.selected_disjoint (Classical.choose h) (by simpa using hc.1)
            α (by simpa using hα) hne
        exact Set.disjoint_left.mp hd hc.2 hA
      simp [heq]
  · next h => exact (h ⟨α, hα, hA⟩).elim

private theorem generalFinalMap_on_label
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G)
    {α : ActiveFPFLabel G} (hα : α ∈ d.relocatedSelection)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    generalFinalMap (canonicalStrictPrefixRelation G) d.relocatedSelection A =
      α.label A := by
  have hPacket : A ∈ generalPacketSource d.relocatedSelection := ⟨α, hα, hA⟩
  simp [generalFinalMap, hPacket, d.generalOverlayLabel_on_label hα hA]

private theorem generalFinalMap_off_packet
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G)
    {A : BoolSeq n}
    (hA : A ∉ generalPacketSource d.relocatedSelection) :
    generalFinalMap (canonicalStrictPrefixRelation G) d.relocatedSelection A =
      relationDirectFPF (canonicalStrictPrefixRelation G) A := by
  simp [generalFinalMap, hA]

private theorem source_not_mem_canonicalStrictPrefixRelation
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G)
    {α : ActiveFPFLabel G} (_hα : α ∈ d.relocatedSelection)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    A ∉ canonicalStrictPrefixRelation G := by
  intro hPrefix
  exact α.source_outside hA
    (canonicalStrictPrefixRelation_mem_fullyFixed hPrefix)

private theorem canonicalPairProfile_ne_zero_background
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G)
    {α : ActiveFPFLabel G} (_hα : α ∈ d.relocatedSelection)
    {A : BoolSeq n} :
    orderedPairProfile A BoolSeq.zero ≠ α.canonicalPairProfile := by
  intro hEq
  have hOrbit :
      ∃ σ : Equiv.Perm (Fin n),
        α.witness.rightAct σ = A ∧
          (α.label α.witness).rightAct σ = BoolSeq.zero := by
    apply (orderedPairProfile_eq_iff_exists_perm
      α.witness (α.label α.witness) A BoolSeq.zero).1
    simpa [ActiveFPFLabel.canonicalPairProfile] using hEq.symm
  rcases hOrbit with ⟨σ, _hSource, hTarget⟩
  have hZero : α.label α.witness = BoolSeq.zero :=
    (rightAct_eq_zero_iff (α.label α.witness) σ).1 hTarget
  have hOutside :=
    activeFPFLabel_target_outside α α.witness_mem_source
  exact hOutside (hZero ▸ zero_in_fullyFixed G)

private theorem canonicalPairProfile_ne_complement_background
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G)
    {α : ActiveFPFLabel G} (hα : α ∈ d.relocatedSelection)
    {A : BoolSeq n} :
    orderedPairProfile A A.complement ≠ α.canonicalPairProfile := by
  intro hEq
  have hOrbit :
      ∃ σ : Equiv.Perm (Fin n),
        α.witness.rightAct σ = A ∧
          (α.label α.witness).rightAct σ = A.complement := by
    apply (orderedPairProfile_eq_iff_exists_perm
      α.witness (α.label α.witness) A A.complement).1
    simpa [ActiveFPFLabel.canonicalPairProfile] using hEq.symm
  rcases hOrbit with ⟨σ, hSource, hTarget⟩
  have hComp :
      (α.label α.witness).rightAct σ =
        α.witness.complement.rightAct σ := by
    calc
      (α.label α.witness).rightAct σ = A.complement := hTarget
      _ = (α.witness.rightAct σ).complement := by simp [hSource]
      _ = α.witness.complement.rightAct σ := (complement_rightAct α.witness σ).symm
  have hBase :
      α.label α.witness = α.witness.complement :=
    rightAct_injective σ hComp
  exact d.relocated_noncomplement α hα α.witness α.witness_mem_source hBase

private theorem finalMap_isGMap
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G) :
    IsGMap G
      (generalFinalMap (canonicalStrictPrefixRelation G) d.relocatedSelection) := by
  intro σ hσ A
  by_cases hPacket : A ∈ generalPacketSource d.relocatedSelection
  · obtain ⟨α, hα, hA⟩ := hPacket
    have hAσ : A.rightAct σ ∈ α.source :=
      α.source_invariant A hA σ hσ
    rw [d.generalFinalMap_on_label hα hAσ, d.generalFinalMap_on_label hα hA]
    exact α.equivariant σ hσ A hA
  · have hPacketσ : A.rightAct σ ∉ generalPacketSource d.relocatedSelection := by
      intro hPacketσ
      rcases hPacketσ with ⟨α, hα, hAσ⟩
      have hBack :
          A ∈ α.source := by
        have hMoved :=
          α.source_invariant (A.rightAct σ) hAσ σ⁻¹ (G.inv_mem hσ)
        simpa [← BoolSeq.rightAct_mul] using hMoved
      exact hPacket ⟨α, hα, hBack⟩
    rw [d.generalFinalMap_off_packet hPacketσ, d.generalFinalMap_off_packet hPacket]
    have hσRel : σ ∈ relationStabilizer (canonicalStrictPrefixRelation G) := by
      have hσU : σ ∈ outsideStab G := le_outsideStab G hσ
      simpa [relationStabilizer_canonicalStrictPrefixRelation (G := G)] using hσU
    exact (relationStabilizer_le_Sym_relationDirectFPF
      (canonicalStrictPrefixRelation G) hσRel) A

/-- Fully automated `PrefixXorActiveOverlayData`: the signature is pair-profile
equality against the relocated label's canonical profile, every relocated
source is forced outside the canonical prefix relation, and `membershipBit` is
therefore constantly `false`. -/
noncomputable def toPrefixXorActiveOverlayData
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G) :
    PrefixXorActiveOverlayData (n := n) G where
  selection := d.selection
  mask := d.mask
  relocated_sources_disjoint := d.relocated_sources_disjoint
  membershipBit := fun _ => false
  selected_membership := by
    intro α hα A hA
    constructor
    · intro hPrefix
      exact False.elim (d.source_not_mem_canonicalStrictPrefixRelation hα hA hPrefix)
    · intro hFalse
      cases hFalse
  signature := fun α A Y => orderedPairProfile A Y = α.canonicalPairProfile
  signature_natural := by
    intro α hα σ A Y
    constructor <;> intro hSig
    · calc
        orderedPairProfile (A.rightAct σ) (Y.rightAct σ)
            = orderedPairProfile A Y := orderedPairProfile_rightAct_invariant A Y σ
        _ = α.canonicalPairProfile := hSig
    · calc
        orderedPairProfile A Y
            = orderedPairProfile (A.rightAct σ) (Y.rightAct σ) :=
              (orderedPairProfile_rightAct_invariant A Y σ).symm
        _ = α.canonicalPairProfile := hSig
  signature_decoder := by
    intro α hα A
    constructor
    · intro hSig
      by_cases hPacket : A ∈ generalPacketSource d.relocatedSelection
      · obtain ⟨β, hβ, hAβ⟩ := hPacket
        have hβProf :
            β.canonicalPairProfile = α.canonicalPairProfile := by
          calc
            β.canonicalPairProfile = orderedPairProfile A (β.label A) :=
              (β.canonicalPairProfile_eq_of_mem_source hAβ).symm
            _ = α.canonicalPairProfile := by
              rw [d.generalFinalMap_on_label hβ hAβ] at hSig
              exact hSig
        by_cases hβα : β = α
        · subst hβα
          exact ⟨hAβ, d.generalFinalMap_on_label hα hAβ⟩
        · exact False.elim (d.relocated_profiles_distinct β hβ α hα hβα hβProf)
      · rw [d.generalFinalMap_off_packet hPacket] at hSig
        by_cases hPrefix : A ∈ canonicalStrictPrefixRelation G
        · rw [relationDirectFPF_eq_zero_of_mem_canonicalStrictPrefixRelation hPrefix] at hSig
          exact False.elim (d.canonicalPairProfile_ne_zero_background hα hSig)
        · rw [relationDirectFPF_eq_complement_of_not_mem_canonicalStrictPrefixRelation hPrefix] at hSig
          exact False.elim (d.canonicalPairProfile_ne_complement_background hα hSig)
    · rintro ⟨hA, hMap⟩
      rw [hMap]
      exact α.canonicalPairProfile_eq_of_mem_source hA
  final_isGMap := d.finalMap_isGMap

theorem compiledMap_isGMap
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G) :
    IsGMap G d.compiledMap :=
  d.finalMap_isGMap

theorem exact_symmetry
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G) :
    Sym d.compiledMap = G :=
  d.toPrefixXorActiveOverlayData.exact_symmetry

theorem fpf
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G) :
    FixedPointFree d.compiledMap :=
  d.toPrefixXorActiveOverlayData.fpf

theorem fpf_representable
    (d : PairProfileSeparatedPrefixOverlayData (n := n) G) :
    FPFRepresentable G :=
  d.toPrefixXorActiveOverlayData.fpf_representable

end PairProfileSeparatedPrefixOverlayData

end

end PermGroupBoolean.Q2fpf

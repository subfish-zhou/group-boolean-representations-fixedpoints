import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.ProtectedRelationSealOverlay
import PermGroupBoolean.Q2fpf.ComplementPairCollisionCycle
import PermGroupBoolean.Q2fpf.CharacteristicPunctureCompiler
import PermGroupBoolean.Q2fpf.CommonPunctureZeroRelocation
import PermGroupBoolean.Q2fpf.ComponentCodedSacrifice

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-- Typed outcome router for closed sufficient conditions turning an exact
representability witness `Sym f = G` into `FPFRepresentable G`. -/
inductive RepresentableFPFOutcome {n : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) : Prop where
  /-- Easy exact fixed-locus relation branch: route directly through the
  canonical relation compiler endpoint on `fixedLocus f`. -/
  | fixedLocusRelation
      (hRelation : relationStabilizer (fixedLocus f) = G) :
      RepresentableFPFOutcome G f
  /-- Protected relation overlay branch with its honest named-meet recovery
  witness. -/
  | relationOverlay
      (d : ProtectedRelationSealOverlayData (n := n) G)
      (hMeet : namedMeetRecovers G d.selected) :
      RepresentableFPFOutcome G f
  /-- Direct complement-repair branch. -/
  | noComplementPayload
      (hNoComp : NoComplementPayload f) :
      RepresentableFPFOutcome G f
  /-- Complement-pair collision-cycle branch, consumed against the caller's
  exact witness `Sym f = G`. -/
  | collisionCycle
      (d : ComplementPairCollisionCycleData (n := n) G f) :
      RepresentableFPFOutcome G f
  /-- Characteristic puncture compiler branch with its honest physical
  premises. -/
  | characteristicPuncture
      (P : BoolSeq n)
      (hPfixed : ∀ σ ∈ G, P.rightAct σ = P)
      (hPnonzero : P ≠ BoolSeq.zero)
      (hAvoid : PayloadAvoidsPuncture f P)
      (hDecoder : FinalPunctureBranchDecoderStable f P) :
      RepresentableFPFOutcome G f
  /-- Common-puncture zero-relocation branch. -/
  | zeroRelocation
      (d : ZeroRelocationTagData G (commonPunctureTransform f)) :
      RepresentableFPFOutcome G f
  /-- Common-puncture component-coded sacrifice branch, consumed in ambient
  `⊤` so the ambient bound is provided canonically by `le_top`. -/
  | componentCodedSacrifice
      (d : ComponentCodedSacrificeData G (commonPunctureTransform f))
      (visibility : ComponentVisibilityDecoder d)
      (recovery : SafeGraphRecoveryDecoder d)
      (hExact : HonestCoarseCertificateExactness d ⊤) :
      RepresentableFPFOutcome G f

/-- A caller-supplied typed sufficient-condition hypothesis for a fixed
representable group `G`: every exact witness `f` for `G` is assigned one honest
closed branch of `RepresentableFPFOutcome`. -/
def RepresentableFPFOutcomeHypothesis
    {n : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ f : BoolSeq n → BoolSeq n,
    Sym f = G → RepresentableFPFOutcome G f

/-- Consume one typed exact-witness sufficient-condition outcome. -/
theorem RepresentableFPFOutcome.toFPFRepresentable
    {n : Nat} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hOutcome : RepresentableFPFOutcome G f)
    (hSymf : Sym f = G) :
    FPFRepresentable G := by
  cases hOutcome with
  | fixedLocusRelation hRelation =>
      exact FPFRepresentable_of_relationStabilizer_eq hRelation
  | relationOverlay d hMeet =>
      exact d.fpf_representable hMeet
  | noComplementPayload hNoComp =>
      exact FPFRepresentable_of_symm_eq_of_noComplementPayload hSymf hNoComp
  | collisionCycle d =>
      exact d.toFPFRepresentable hSymf
  | characteristicPuncture P hPfixed hPnonzero hAvoid hDecoder =>
      exact FPFRepresentable_of_exactWitness_characteristicPunctureCompiler
        hSymf hPfixed hPnonzero hAvoid hDecoder
  | zeroRelocation d =>
      exact fpfRepresentable_of_commonPuncture_zeroRelocationTagData f d hSymf
  | componentCodedSacrifice d visibility recovery hExact =>
      exact fpfRepresentable_of_commonPuncture_componentCodedSacrificeConditional
        f d ⊤
        (show Sym d.compiledMap ≤ (⊤ : Subgroup (Equiv.Perm (Fin n))) from le_top)
        visibility recovery hExact

/-- Total dispatcher: extract an exact witness from `Representable G`, route it
through the caller-supplied typed sufficient-condition hypothesis, and consume
the resulting closed branch. -/
theorem fpfRepresentable_of_representableFPFDispatcher
    {n : Nat} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hOutcome : RepresentableFPFOutcomeHypothesis G)
    (hRepresentable : Representable G) :
    FPFRepresentable G := by
  rcases hRepresentable with ⟨f, hSymf⟩
  exact (hOutcome f hSymf).toFPFRepresentable hSymf

end PermGroupBoolean.Q2fpf

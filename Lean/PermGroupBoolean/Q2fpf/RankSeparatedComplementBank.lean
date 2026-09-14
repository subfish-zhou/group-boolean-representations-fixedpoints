import PermGroupBoolean.Q2fpf.ClassifiedLabelBank
import PermGroupBoolean.Q2fpf.SourceStabilizerTargetSupply
import PermGroupBoolean.Q2fpf.FixedOrbitReplacement
import PermGroupBoolean.Q2fpf.RankwiseComplementSwitch

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- Transparent encoding of an unordered pair of ranks via `min/max`. -/
def unorderedRankPair (a b : ℕ) : ℕ × ℕ :=
  (min a b, max a b)

@[simp] theorem unorderedRankPair_comm (a b : ℕ) :
    unorderedRankPair a b = unorderedRankPair b a := by
  simp [unorderedRankPair, Nat.min_comm, Nat.max_comm]

/-- The unordered rank profile of the canonical complement edge at `x`. -/
def complementRankProfile (x : BoolSeq n) : ℕ × ℕ :=
  unorderedRankPair x.lambda.card x.complement.lambda.card

/-- The unordered rank profile of a literal graph edge. -/
def literalEdgeRankProfile (p : BoolSeq n × BoolSeq n) : ℕ × ℕ :=
  unorderedRankPair p.1.lambda.card p.2.lambda.card

@[simp] theorem complementRankProfile_rightAct
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    complementRankProfile (x.rightAct σ) = complementRankProfile x := by
  simp [complementRankProfile, unorderedRankPair, complement_rightAct,
    lambda_card_rightAct]

@[simp] theorem literalEdgeRankProfile_pairRightAct
    (p : BoolSeq n × BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    literalEdgeRankProfile (pairRightAct p σ) = literalEdgeRankProfile p := by
  simp [literalEdgeRankProfile, pairRightAct, unorderedRankPair,
    lambda_card_rightAct]

@[simp] theorem literalEdgeRankProfile_of_complement
    (x : BoolSeq n) :
    literalEdgeRankProfile (x, x.complement) = complementRankProfile x := by
  simp [literalEdgeRankProfile, complementRankProfile, unorderedRankPair]

/-- One bank entry: a genuine canonical-complement active label seeded by one
outside, nonzero Boolean sequence. -/
structure ComplementBankEntry (G : Subgroup (Equiv.Perm (Fin n))) where
  sourcePoint : BoolSeq n
  sourcePoint_outside : sourcePoint ∉ fullyFixed G
  sourcePoint_ne_zero : sourcePoint ≠ BoolSeq.zero

/-- The active label carried by one bank entry. -/
noncomputable def ComplementBankEntry.toActiveLabel
    {G : Subgroup (Equiv.Perm (Fin n))} (e : ComplementBankEntry (n := n) G) :
    ActiveFPFLabel G :=
  canonicalComplementActiveFPFLabel e.sourcePoint_outside e.sourcePoint_ne_zero

/-- The unordered complement-rank profile attached to one bank entry. -/
def ComplementBankEntry.rankProfile
    {G : Subgroup (Equiv.Perm (Fin n))} (e : ComplementBankEntry (n := n) G) :
    ℕ × ℕ :=
  complementRankProfile e.sourcePoint

/-- The active-label list induced by the bank. -/
noncomputable def complementBankLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bank : List (ComplementBankEntry (n := n) G)) :
    List (ActiveFPFLabel G) :=
  bank.map ComplementBankEntry.toActiveLabel

/-- The literal union graph: direct union of the selected label graphs, with no
zero background added. This is exactly the object whose no-splicing theorem is
proved in this file. -/
def literalComplementUnionGraph
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bank : List (ComplementBankEntry (n := n) G)) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | ∃ e ∈ bank, p ∈ labelGraph e.toActiveLabel}

/-- Pairwise profile separation for the finite bank. -/
def profileSeparated
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bank : List (ComplementBankEntry (n := n) G)) : Prop :=
  bank.Pairwise fun a b => a.rankProfile ≠ b.rankProfile

@[simp] theorem ComplementBankEntry_toActiveLabel_source
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : ComplementBankEntry (n := n) G) :
    e.toActiveLabel.source = sourceOrbit G e.sourcePoint :=
  rfl

@[simp] theorem canonicalComplementOrbitFPFLabel_apply
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hx : x ≠ BoolSeq.zero) (hy : y ∈ sourceOrbit G x) :
    (canonicalComplementOrbitFPFLabel G x hx).toSourceOrbitLabel.label y =
      y.complement := by
  rcases hy with ⟨σ, rfl⟩
  simpa [complementFixedTarget, complement_rightAct] using
    (sourceOrbitLabelOfFixedTarget_apply_of_witness
      (t := complementFixedTarget G x) (σ := σ) rfl)

@[simp] theorem canonicalComplementActiveFPFLabel_apply
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hxOutside : x ∉ fullyFixed G) (hx : x ≠ BoolSeq.zero)
    (hy : y ∈ sourceOrbit G x) :
    (canonicalComplementActiveFPFLabel (G := G) (x := x) hxOutside hx).label y =
      y.complement := by
  exact canonicalComplementOrbitFPFLabel_apply (G := G) hx hy

theorem mem_labelGraph_canonicalComplementActiveFPFLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hxOutside : x ∉ fullyFixed G) (hx : x ≠ BoolSeq.zero)
    {p : BoolSeq n × BoolSeq n} :
    p ∈ labelGraph (canonicalComplementActiveFPFLabel (G := G) (x := x) hxOutside hx) ↔
      p.1 ∈ sourceOrbit G x ∧ p.2 = p.1.complement := by
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    calc
      p.2 = (canonicalComplementActiveFPFLabel (G := G) (x := x) hxOutside hx).label p.1 :=
        hp.2
      _ = p.1.complement :=
        canonicalComplementActiveFPFLabel_apply (G := G) hxOutside hx hp.1
  · rintro ⟨hpSource, hpComp⟩
    refine ⟨hpSource, ?_⟩
    calc
      p.2 = p.1.complement := hpComp
      _ = (canonicalComplementActiveFPFLabel (G := G) (x := x) hxOutside hx).label p.1 := by
        symm
        exact canonicalComplementActiveFPFLabel_apply (G := G) hxOutside hx hpSource

@[simp] theorem ComplementBankEntry_toActiveLabel_mem_labelGraph_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : ComplementBankEntry (n := n) G) {p : BoolSeq n × BoolSeq n} :
    p ∈ labelGraph e.toActiveLabel ↔
      p.1 ∈ sourceOrbit G e.sourcePoint ∧ p.2 = p.1.complement := by
  simpa [ComplementBankEntry.toActiveLabel] using
    (mem_labelGraph_canonicalComplementActiveFPFLabel_iff
      (G := G) (x := e.sourcePoint) e.sourcePoint_outside e.sourcePoint_ne_zero
      (p := p))

theorem ComplementBankEntry_rankProfile_eq_of_mem_labelGraph
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : ComplementBankEntry (n := n) G) {p : BoolSeq n × BoolSeq n}
    (hp : p ∈ labelGraph e.toActiveLabel) :
    literalEdgeRankProfile p = e.rankProfile := by
  rcases (ComplementBankEntry_toActiveLabel_mem_labelGraph_iff (G := G) e).1 hp with
    ⟨hpSource, hpComp⟩
  rcases hpSource with ⟨σ, hσ⟩
  have hProf : complementRankProfile p.1 = e.rankProfile := by
    rw [hσ]
    simp [ComplementBankEntry.rankProfile]
  simpa [literalEdgeRankProfile, complementRankProfile, unorderedRankPair, hpComp] using hProf

theorem ComplementBankEntry_rankProfile_eq_of_mem_pairSaturation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (e : ComplementBankEntry (n := n) G) {q : BoolSeq n × BoolSeq n}
    (hq : q ∈ pairSaturation (outsideStab G) (labelGraph e.toActiveLabel)) :
    literalEdgeRankProfile q = e.rankProfile := by
  rcases hq with ⟨p, hp, σ, _hσU, rfl⟩
  simpa using
    (literalEdgeRankProfile_pairRightAct p σ).trans
      (ComplementBankEntry_rankProfile_eq_of_mem_labelGraph (G := G) e hp)

theorem pairwise_profile_ne_of_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    {bank : List (ComplementBankEntry (n := n) G)}
    (hSep : profileSeparated bank)
    {a b : ComplementBankEntry (n := n) G}
    (ha : a ∈ bank) (hb : b ∈ bank) (hab : a ≠ b) :
    a.rankProfile ≠ b.rankProfile := by
  induction bank generalizing a b with
  | nil =>
      cases ha
  | cons x xs ih =>
      have hSep' :
          (∀ y ∈ xs, x.rankProfile ≠ y.rankProfile) ∧ profileSeparated xs := by
        simpa [profileSeparated] using hSep
      have ha' : a = x ∨ a ∈ xs := by
        simpa using ha
      have hb' : b = x ∨ b ∈ xs := by
        simpa using hb
      rcases ha' with rfl | ha
      · rcases hb' with hbx | hb
        · exact False.elim (hab hbx.symm)
        · exact hSep'.1 b hb
      · rcases hb' with hbx | hb
        · intro hEq
          exact (hSep'.1 a ha) (by rw [← hbx]; exact hEq.symm)
        · exact ih hSep'.2 ha hb hab

theorem eq_of_rankProfile_eq_of_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    {bank : List (ComplementBankEntry (n := n) G)}
    (hSep : profileSeparated bank)
    {a b : ComplementBankEntry (n := n) G}
    (ha : a ∈ bank) (hb : b ∈ bank)
    (hProfile : a.rankProfile = b.rankProfile) :
    a = b := by
  by_contra hab
  exact (pairwise_profile_ne_of_mem (G := G) hSep ha hb hab) hProfile

theorem literalComplementUnionGraph_eq_selectedGraph
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bank : List (ComplementBankEntry (n := n) G)) :
    literalComplementUnionGraph bank =
      selectedGraph (complementBankLabels bank) := by
  ext p
  constructor
  · rintro ⟨e, he, hp⟩
    exact ⟨e.toActiveLabel, by
        exact List.mem_map.mpr ⟨e, he, rfl⟩,
      hp⟩
  · rintro ⟨α, hα, hp⟩
    rcases List.mem_map.mp hα with ⟨e, he, rfl⟩
    exact ⟨e, he, hp⟩

/-- The rank-separated complement bank viewed as an arbitrary classified
label bank whose intrinsic classifier is the literal edge rank profile. -/
noncomputable def classifiedLabelBankOfProfileSeparated
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bank : List (ComplementBankEntry (n := n) G))
    (hSep : profileSeparated bank) :
    ClassifiedLabelBank G (ℕ × ℕ) where
  labels := complementBankLabels bank
  classifier := literalEdgeRankProfile
  classifier_pairRightAct_invariant := by
    intro σ hσU p
    simp [literalEdgeRankProfile_pairRightAct]
  component_classifier_images_separated := by
    intro α hα β hβ hneq
    rcases List.mem_map.mp hα with ⟨e, he, rfl⟩
    rcases List.mem_map.mp hβ with ⟨f, hf, rfl⟩
    refine Set.disjoint_left.2 ?_
    intro c hcE hcF
    rcases hcE with ⟨p, hp, hpC⟩
    rcases hcF with ⟨q, hq, hqC⟩
    have hpProf :
        literalEdgeRankProfile p = e.rankProfile :=
      ComplementBankEntry_rankProfile_eq_of_mem_labelGraph (G := G) e hp
    have hqProf :
        literalEdgeRankProfile q = f.rankProfile :=
      ComplementBankEntry_rankProfile_eq_of_mem_labelGraph (G := G) f hq
    have hProfileEq : e.rankProfile = f.rankProfile := by
      calc
        e.rankProfile = literalEdgeRankProfile p := hpProf.symm
        _ = c := hpC
        _ = literalEdgeRankProfile q := hqC.symm
        _ = f.rankProfile := hqProf
    have hef : e = f :=
      eq_of_rankProfile_eq_of_mem (G := G) hSep he hf hProfileEq
    cases hef
    exact hneq rfl

theorem literalComplementUnionGraph_separation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bank : List (ComplementBankEntry (n := n) G))
    (hSep : profileSeparated bank) :
    ∀ e ∈ bank,
      literalComplementUnionGraph bank ∩
        pairSaturation (outsideStab G) (labelGraph e.toActiveLabel) =
          labelGraph e.toActiveLabel := by
  intro e he
  have hLabel : e.toActiveLabel ∈ complementBankLabels bank := by
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hClassifiedSep :
      LiteralUnionSeparation (complementBankLabels bank) :=
    (classifiedLabelBankOfProfileSeparated (G := G) bank hSep).literalUnionSeparation
  rw [literalComplementUnionGraph_eq_selectedGraph (G := G) bank]
  exact hClassifiedSep e.toActiveLabel hLabel

theorem literalComplementUnionGraph_LiteralUnionSeparation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bank : List (ComplementBankEntry (n := n) G))
    (hSep : profileSeparated bank) :
    LiteralUnionSeparation (complementBankLabels bank) := by
  simpa using
    (classifiedLabelBankOfProfileSeparated (G := G) bank hSep).literalUnionSeparation

theorem graphStabIn_literalComplementUnionGraph_eq_listNamedMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bank : List (ComplementBankEntry (n := n) G))
    (hNonempty : bank ≠ [])
    (hSep : profileSeparated bank) :
    graphStabIn (outsideStab G) (literalComplementUnionGraph bank) =
      listNamedMeet (complementBankLabels bank) := by
  have hLabelsNonempty : complementBankLabels bank ≠ [] := by
    cases bank with
    | nil =>
        contradiction
    | cons head tail =>
        simp [complementBankLabels]
  rw [literalComplementUnionGraph_eq_selectedGraph (G := G) bank]
  exact
    ClassifiedLabelBank.selectedGraph_stabilizer_eq_listNamedMeet
      (B := classifiedLabelBankOfProfileSeparated (G := G) bank hSep)
      hLabelsNonempty

theorem recoverable_of_rankSeparatedComplementBank
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bank : List (ComplementBankEntry (n := n) G))
    (hNonempty : bank ≠ [])
    (hDisj : sourcePairwiseDisjoint (complementBankLabels bank))
    (hSep : profileSeparated bank)
    (hMeet : listNamedMeet (complementBankLabels bank) = G) :
    RecoverableActiveBaseSelection G := by
  have hLabelsNonempty : complementBankLabels bank ≠ [] := by
    cases bank with
    | nil =>
        contradiction
    | cons head tail =>
        simp [complementBankLabels]
  exact
    ClassifiedLabelBank.recoverable
      (B := classifiedLabelBankOfProfileSeparated (G := G) bank hSep)
      hLabelsNonempty hDisj hMeet

end

end PermGroupBoolean.Q2fpf

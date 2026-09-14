import PermGroupBoolean.Q2fpf.KActExactDischarge
import Mathlib.Data.Fintype.Pi

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

noncomputable section

/-- Although no instance is generated automatically, active labels form a finite
(type with proof-valued structure fields over finite Boolean carriers). -/
theorem finite_activeFPFLabel (G : Subgroup (Equiv.Perm (Fin n))) :
    Finite (ActiveFPFLabel G) := by
  classical
  let encode : ActiveFPFLabel G →
      (BoolSeq n → Bool) × (BoolSeq n → BoolSeq n) :=
    fun α => ((fun x => decide (x ∈ α.source)), α.label)
  apply @Finite.of_injective _ _ (inferInstance : Finite
    ((BoolSeq n → Bool) × (BoolSeq n → BoolSeq n))) encode
  intro α β h
  have hsource : α.source = β.source := by
    ext x
    have hmem := congrFun (congrArg Prod.fst h) x
    change decide (x ∈ α.source) = decide (x ∈ β.source) at hmem
    by_cases ha : x ∈ α.source <;> by_cases hb : x ∈ β.source <;> simp_all
  have hlabel : α.label = β.label := congrArg Prod.snd h
  cases α
  cases β
  simp only at hsource hlabel
  cases hsource
  cases hlabel
  rfl

/-- The subgroup attached to one active label for the meet-irredundance reduction. -/
def activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G) :
    Subgroup (Equiv.Perm (Fin n)) :=
  graphStabIn (outsideStab G) (labelGraph α)

/-- A finite named family of active-label stabilizers recovers `G` inside
`outsideStab G` if every outside permutation lying in all members of the family
already lies in `G`. -/
def namedMeetRecovers
    (G : Subgroup (Equiv.Perm (Fin n)))
    (S : Finset (ActiveFPFLabel G)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), σ ∈ outsideStab G →
    (∀ α ∈ S, σ ∈ activeLabelStab α) → σ ∈ G

/-- Every element of `G` belongs to every active-label graph stabilizer. -/
theorem le_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G) :
    G ≤ activeLabelStab α := by
  intro g hg
  refine ⟨le_outsideStab G hg, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hpSource, hpLabel⟩
    change p.1 ∈ α.source at hpSource
    change p.2 = α.label p.1 at hpLabel
    change p.1.rightAct g ∈ α.source ∧
      p.2.rightAct g = α.label (p.1.rightAct g)
    refine ⟨α.source_invariant p.1 hpSource g hg, ?_⟩
    rw [hpLabel]
    exact (α.equivariant g hg p.1 hpSource).symm
  · intro p hp
    rcases hp with ⟨hpSource, hpLabel⟩
    change p.1 ∈ α.source at hpSource
    change p.2 = α.label p.1 at hpLabel
    have hginv : g⁻¹ ∈ G := G.inv_mem hg
    change p.1.rightAct g⁻¹ ∈ α.source ∧
      p.2.rightAct g⁻¹ = α.label (p.1.rightAct g⁻¹)
    refine ⟨α.source_invariant p.1 hpSource g⁻¹ hginv, ?_⟩
    rw [hpLabel]
    exact (α.equivariant g⁻¹ hginv p.1 hpSource).symm

/-- Membership in the graph stabilizer of one label implies the one-sided
`preservesLabel` predicate used by `KActExact`. -/
theorem preservesLabel_of_mem_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ activeLabelStab α) :
    preservesLabel α σ := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hpair := hσ.2.1 (x, α.label x) (by exact ⟨hx, rfl⟩)
    exact hpair.1
  · intro x hx
    have hpair := hσ.2.1 (x, α.label x) (by exact ⟨hx, rfl⟩)
    exact hpair.2.symm

/-- `KActExact` says that the meet of all active-label stabilizers is no larger
than `G`. This is the exact input available to a Whiston meet-irredundance
argument before any orbit-separation requirement is imposed. -/
theorem mem_G_of_mem_all_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))} (hK : KActExact G)
    {σ : Equiv.Perm (Fin n)} (hσU : σ ∈ outsideStab G)
    (hσ : ∀ α : ActiveFPFLabel G, σ ∈ activeLabelStab α) :
    σ ∈ G := by
  apply hK σ hσU
  intro α
  exact preservesLabel_of_mem_activeLabelStab α (hσ α)

/-- Compactness is elementary here: because the Boolean carrier is finite,
`KActExact` has a finite named-label meet witness.  Notice that the conclusion
is deliberately a meet statement, not exactness of the uncoloured union graph. -/
theorem exists_finite_activeLabel_meet_recovers
    {G : Subgroup (Equiv.Perm (Fin n))} (hK : KActExact G) :
    ∃ S : Finset (ActiveFPFLabel G),
      namedMeetRecovers G S := by
  classical
  letI : Finite (ActiveFPFLabel G) := finite_activeFPFLabel G
  letI : Fintype (ActiveFPFLabel G) := Fintype.ofFinite _
  refine ⟨Finset.univ, ?_⟩
  intro σ hσU hσ
  exact mem_G_of_mem_all_activeLabelStab hK hσU (fun α => hσ α (Finset.mem_univ α))

/-- A cardinality-minimal finite recovering family is meet-irredundant: each
selected label has a private outsider witness which is excluded by that label
and accepted by all other selected labels. -/
theorem exists_finite_activeLabel_meet_recovers_with_private_outsiders
    {G : Subgroup (Equiv.Perm (Fin n))} (hK : KActExact G) :
    ∃ S : Finset (ActiveFPFLabel G),
      namedMeetRecovers G S ∧
      (∀ α ∈ S, ∃ σ : Equiv.Perm (Fin n),
        σ ∈ outsideStab G ∧
        σ ∉ G ∧
        σ ∉ activeLabelStab α ∧
        ∀ β ∈ S, β ≠ α → σ ∈ activeLabelStab β) := by
  classical
  have hex : ∃ k : Nat, ∃ S : Finset (ActiveFPFLabel G),
      S.card = k ∧ namedMeetRecovers G S := by
    obtain ⟨S, hS⟩ := exists_finite_activeLabel_meet_recovers hK
    exact ⟨S.card, S, rfl, hS⟩
  let k := Nat.find hex
  obtain ⟨S, hSk, hSrec⟩ := Nat.find_spec hex
  have hminimal : ∀ T : Finset (ActiveFPFLabel G),
      T.card < k → ¬ namedMeetRecovers G T := by
    intro T hT hTrec
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨T, rfl, hTrec⟩)) hT
  have hprivate : ∀ α ∈ S, ∃ σ : Equiv.Perm (Fin n),
      σ ∈ outsideStab G ∧
      σ ∉ G ∧
      σ ∉ activeLabelStab α ∧
      ∀ β ∈ S, β ≠ α → σ ∈ activeLabelStab β := by
    intro α hα
    have herasecard : (S.erase α).card < k := by
      exact (Finset.card_erase_lt_of_mem hα).trans_eq hSk
    have hnrec : ¬ namedMeetRecovers G (S.erase α) := hminimal _ herasecard
    rw [namedMeetRecovers] at hnrec
    push_neg at hnrec
    rcases hnrec with ⟨σ, hσU, hσErase, hσnotG⟩
    refine ⟨σ, hσU, hσnotG, ?_, ?_⟩
    · intro hσα
      apply hσnotG
      apply hSrec σ hσU
      intro β hβ
      by_cases hβα : β = α
      · simpa [hβα] using hσα
      · exact hσErase β (Finset.mem_erase.mpr ⟨hβα, hβ⟩)
    · intro β hβ hβα
      exact hσErase β (Finset.mem_erase.mpr ⟨hβα, hβ⟩)
  exact ⟨S, hSrec, hprivate⟩

/-- A recovering family for a genuinely proper outside stabilizer cannot be
empty: the empty meet would force every outsider back into `G`. -/
theorem namedMeetRecovers_nonempty_of_exists_outsider
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)}
    (hS : namedMeetRecovers G S)
    (hOut : ∃ σ : Equiv.Perm (Fin n), σ ∈ outsideStab G ∧ σ ∉ G) :
    S.Nonempty := by
  classical
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  obtain ⟨σ, hσU, hσnotG⟩ := hOut
  apply hσnotG
  apply hS σ hσU
  intro α hα
  exact False.elim (by simp [hEmpty] at hα)

/-- Proper payoff forces the minimal private-witness family to be nonempty. -/
theorem exists_nonempty_activeLabel_meet_recovers_with_private_outsiders_of_lt
    {G : Subgroup (Equiv.Perm (Fin n))} (hK : KActExact G)
    (hProper : G < outsideStab G) :
    ∃ S : Finset (ActiveFPFLabel G),
      S.Nonempty ∧
      namedMeetRecovers G S ∧
      (∀ α ∈ S, ∃ σ : Equiv.Perm (Fin n),
        σ ∈ outsideStab G ∧
        σ ∉ G ∧
        σ ∉ activeLabelStab α ∧
        ∀ β ∈ S, β ≠ α → σ ∈ activeLabelStab β) := by
  obtain ⟨S, hSrec, hprivate⟩ :=
    exists_finite_activeLabel_meet_recovers_with_private_outsiders hK
  have hSnonempty : S.Nonempty := by
    apply namedMeetRecovers_nonempty_of_exists_outsider hSrec
    obtain ⟨σ, hσU, hσnotG⟩ := SetLike.exists_of_lt hProper
    exact ⟨σ, hσU, hσnotG⟩
  exact ⟨S, hSnonempty, hSrec, hprivate⟩

end

#print axioms PermGroupBoolean.Q2fpf.finite_activeFPFLabel
#print axioms PermGroupBoolean.Q2fpf.le_activeLabelStab
#print axioms PermGroupBoolean.Q2fpf.preservesLabel_of_mem_activeLabelStab
#print axioms PermGroupBoolean.Q2fpf.exists_finite_activeLabel_meet_recovers
#print axioms PermGroupBoolean.Q2fpf.exists_finite_activeLabel_meet_recovers_with_private_outsiders
#print axioms PermGroupBoolean.Q2fpf.namedMeetRecovers_nonempty_of_exists_outsider
#print axioms PermGroupBoolean.Q2fpf.exists_nonempty_activeLabel_meet_recovers_with_private_outsiders_of_lt

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2nono.DanusIntransitive.ProfileCount
import PermGroupBoolean.Q2nono.DanusIntransitive.SelectedChannels

/-! Direct final assembly of the corrected intransitive argument. -/

open PermGroupBoolean
namespace BooleanQ2.DanusIntransitive
open BoolSeq

variable {n : Nat}

noncomputable local instance finalSubgroupFintype
    (H : Type*) [Group H] [Finite H] : Fintype H := Fintype.ofFinite H

private def SuffixChannelStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))} {Profile : Type}
    (channel : Profile → BoolSeq n → BoolSeq n) (S : Finset Profile)
    (k : Nat) (e : S ≃ Fin k) (t : Fin (k + 1)) :
    Subgroup (pointOrbitYoung G) where
  carrier := {τ | ∀ j : Fin k, t.val ≤ j.val →
    (τ : Equiv.Perm (Fin n)) ∈ Sym (channel (e.symm j).1)}
  one_mem' := by intro j hj; exact (Sym (channel (e.symm j).1)).one_mem
  mul_mem' := by
    intro a b ha hb j hj
    exact (Sym (channel (e.symm j).1)).mul_mem (ha j hj) (hb j hj)
  inv_mem' := by
    intro a ha j hj
    exact (Sym (channel (e.symm j).1)).inv_mem (ha j hj)

/-- Greedy finite selection, expressed without an additional certificate type.
A minimum-cardinality recovering family gives a concrete strict suffix chain. -/
private theorem exists_selected_channels_card_le_chainLength
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Profile : Type} [Fintype Profile] [DecidableEq Profile]
    (channel : Profile → BoolSeq n → BoolSeq n)
    (recoverAll : ∀ τ : Equiv.Perm (Fin n),
      τ ∈ pointOrbitYoung G → (∀ c, τ ∈ Sym (channel c)) → τ ∈ G) :
    ∃ S : Finset Profile,
      S.card ≤ subgroupChainLength (pointOrbitYoung G) ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ pointOrbitYoung G →
        (∀ c ∈ S, τ ∈ Sym (channel c)) → τ ∈ G := by
  classical
  letI : Fintype (pointOrbitYoung G) := Fintype.ofFinite _
  let Recovers : Finset Profile → Prop := fun S =>
    ∀ τ : Equiv.Perm (Fin n), τ ∈ pointOrbitYoung G →
      (∀ c ∈ S, τ ∈ Sym (channel c)) → τ ∈ G
  have hex : ∃ k : Nat, ∃ S : Finset Profile, S.card = k ∧ Recovers S := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
    intro τ hτ hall
    exact recoverAll τ hτ (fun c => hall c (Finset.mem_univ c))
  let k := Nat.find hex
  obtain ⟨S, hSk, hrecover⟩ := Nat.find_spec hex
  change S.card = k at hSk
  have hminimal : ∀ T : Finset Profile, T.card < k → ¬ Recovers T := by
    intro T hT hrec
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨T, rfl, hrec⟩)) hT
  have hcardS : Fintype.card S = k := by simpa using hSk
  let e : S ≃ Fin k := (Fintype.equivFin S).trans (finCongr hcardS)
  have hchain : HasSubgroupChain (pointOrbitYoung G) k := by
    refine ⟨fun t => SuffixChannelStabilizer channel S k e t, ?_⟩
    intro i
    let c : Profile := (e.symm i).1
    have hcS : c ∈ S := (e.symm i).2
    have herasecard : (S.erase c).card < k := by
      rw [Finset.card_erase_of_mem hcS, hSk]
      apply Nat.sub_lt
      · exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      · exact Nat.zero_lt_one
    have hnrec : ¬ Recovers (S.erase c) := hminimal _ herasecard
    simp only [Recovers] at hnrec
    push_neg at hnrec
    obtain ⟨τ, hτyoung, hτerase, hτG⟩ := hnrec
    let τY : pointOrbitYoung G := ⟨τ, hτyoung⟩
    have hmemSucc : τY ∈ SuffixChannelStabilizer channel S k e i.succ := by
      intro j hj
      apply hτerase (e.symm j).1
      apply Finset.mem_erase.mpr
      refine ⟨?_, (e.symm j).2⟩
      intro heq
      have heqsub : e.symm j = e.symm i := Subtype.ext heq
      have hji : j = i := e.symm.injective heqsub
      subst j
      simp at hj
    have hnotMem : τY ∉ SuffixChannelStabilizer channel S k e i.castSucc := by
      intro hmem
      apply hτG
      apply hrecover τ hτyoung
      intro d hdS
      by_cases hdc : d = c
      · subst d
        exact hmem i (by simp)
      · exact hτerase d (Finset.mem_erase.mpr ⟨hdc, hdS⟩)
    refine lt_of_le_of_ne ?_ ?_
    · intro ρ hρ j hj
      exact hρ j (Nat.le_trans (Nat.le_succ i.val) hj)
    · intro heq
      apply hnotMem
      change τY ∈ (fun t => SuffixChannelStabilizer channel S k e t) i.castSucc
      rw [heq]
      exact hmemSucc
  refine ⟨S, ?_, hrecover⟩
  rw [hSk]
  exact subgroup_chain_le_length (pointOrbitYoung G) hchain

/-- A boundary actual profile has exactly one row in its fibre. -/
theorem profileFiber_eq_singleton_of_boundary
    (G : Subgroup (Equiv.Perm (Fin n))) (c : RealizablePointOrbitProfile G)
    (hc : IsBoundaryProfile G c) :
    ∃ z : BoolSeq n, profileFiber G c = {z} := by
  classical
  obtain ⟨z, hz⟩ := c.property
  refine ⟨z, Set.eq_singleton_iff_unique_mem.mpr ⟨hz, ?_⟩⟩
  intro x hx
  funext i
  have value_of_profile : ∀ (y : BoolSeq n),
      pointOrbitIntersectionProfile G y = c.1 →
      y i = (if (c.1 i).val = 0 then false else true) := by
    intro y hy
    rcases hc i with hzero | hfull
    · rw [if_pos hzero]
      cases hyi : y i with
      | false => rfl
      | true =>
          exfalso
          have hi : i ∈ Finset.univ.filter
              (fun j => SamePointOrbit G i j ∧ y j = true) := by
            simp [SamePointOrbit.refl G, hyi]
          have hpos := Finset.card_pos.mpr ⟨i, hi⟩
          have hp := congrArg Fin.val (congrFun hy i)
          change (Finset.univ.filter
            (fun j => SamePointOrbit G i j ∧ y j = true)).card = (c.1 i).val at hp
          omega
    · rw [if_neg (by
          intro hzero
          have hpos : 0 < (pointOrbitFinset G i).card :=
            Finset.card_pos.mpr ⟨i, by simp [pointOrbitFinset, SamePointOrbit.refl G]⟩
          omega)]
      let A := Finset.univ.filter
        (fun j => SamePointOrbit G i j ∧ y j = true)
      let O := pointOrbitFinset G i
      have hAO : A ⊆ O := by
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        simpa [O, pointOrbitFinset] using hj'.1
      have hcard : A.card = O.card := by
        have hp := congrArg Fin.val (congrFun hy i)
        change A.card = (c.1 i).val at hp
        exact hp.trans hfull
      have hAOeq : A = O := Finset.eq_of_subset_of_card_le hAO (by omega)
      have hiO : i ∈ O := by simp [O, pointOrbitFinset, SamePointOrbit.refl G]
      have hiA : i ∈ A := hAOeq.symm ▸ hiO
      exact (Finset.mem_filter.mp hiA).2.2
  exact (value_of_profile x hx).trans (value_of_profile z hz).symm

/-- The profile of a row fixed by `G` is a boundary profile. -/
theorem isBoundaryProfile_of_fixedBy_group
    (G : Subgroup (Equiv.Perm (Fin n))) (y : BoolSeq n)
    (hy : ∀ σ : Equiv.Perm (Fin n), σ ∈ G → y.rightAct σ = y) :
    IsBoundaryProfile G
      ⟨pointOrbitIntersectionProfile G y, ⟨y, rfl⟩⟩ := by
  classical
  intro i
  cases hyi : y i with
  | false =>
      left
      change (Finset.univ.filter (fun j =>
        SamePointOrbit G i j ∧ y j = true)).card = 0
      apply Finset.card_eq_zero.mpr
      ext j
      constructor
      · intro hj
        have hj' := (Finset.mem_filter.mp hj).2
        obtain ⟨σ, hσ⟩ := hj'.1
        have hfix := congrFun (hy σ σ.property) i
        simp only [BoolSeq.rightAct_apply, hσ, hj'.2, hyi] at hfix
        cases hfix
      · intro hj
        simp at hj
  | true =>
      right
      change (Finset.univ.filter (fun j =>
        SamePointOrbit G i j ∧ y j = true)).card = (pointOrbitFinset G i).card
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        pointOrbitFinset]
      constructor
      · exact And.left
      · intro hij
        obtain ⟨σ, hσ⟩ := hij
        have hfix := congrFun (hy σ σ.property) i
        have hyj : y j = true := by
          simpa only [BoolSeq.rightAct_apply, hσ, hyi] using hfix
        exact ⟨⟨σ, hσ⟩, hyj⟩

/-- Corrected direct intransitive actual-NoNo theorem.  The exact numerical
Helfgott--Babai chain estimate is its only broad theorem parameter. -/
theorem intransitive_q2nono_of_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n] :
    G ≠ ⊥ → ActionIntransitive G → Representable G → NoNoRepresentable G := by
  classical
  intro hNontrivial hIntransitive hRepresentable
  letI : Fintype G := Fintype.ofFinite G
  rcases TailFSurgery.representable_imp_fpf_or_nono_representable hRepresentable with
    hFPF | hNoNo
  · obtain ⟨f, hSym, hfpf⟩ := hFPF
    let Nonboundary := {c : RealizablePointOrbitProfile G // ¬ IsBoundaryProfile G c}
    let channel : Nonboundary → BoolSeq n → BoolSeq n :=
      fun c => actualProfileChannel G f c.1
    have recoverAll : ∀ τ : Equiv.Perm (Fin n),
        τ ∈ pointOrbitYoung G → (∀ c, τ ∈ Sym (channel c)) → τ ∈ G := by
      intro τ hτyoung hall
      rw [← hSym]
      apply mem_Sym_of_mem_young_of_preserves_all_actual_channels G f τ hτyoung
      intro c
      by_cases hc : IsBoundaryProfile G c
      · exact singleton_actualProfileChannel_mem_Sym_of_mem_young G f hSym c
          (profileFiber_eq_singleton_of_boundary G c hc) τ hτyoung
      · exact hall ⟨c, hc⟩
    obtain ⟨S, hScard, hSrecover⟩ :=
      exists_selected_channels_card_le_chainLength channel recoverAll
    have hbudget : S.card ≤ orbitChainBudget G := hScard.trans
      (pointOrbitYoung_chainLength_le_orbitChainBudget HB G)
    let profileOf : Nonboundary → MovedProfile G := fun c =>
      movedProfileOfRealizableNonboundary G c.1 c.2
    obtain ⟨omitted, homitted⟩ :=
      exists_movedProfile_not_selected_of_card_le_orbitChainBudget
        hNontrivial hIntransitive S profileOf hbudget
    obtain ⟨seed, κG, hseed, hmove⟩ := omitted.2
    let q := anchoredOrbitMap G seed f
    have hfG : IsGMap G f := by rw [← hSym]; exact isGMap_Sym f
    have hqG : IsGMap G q := anchoredOrbitMap_isGMap G seed f hfG
    have hqSym : Sym q = G := by
      apply le_antisymm
      · intro τ hτq
        have hτyoung := anchoredOrbitMap_symmetry_mem_young G seed f τ hτq
        apply hSrecover τ hτyoung
        intro c hcS
        apply selected_actualProfileChannel_preserved G f seed omitted.1 c.1 hseed
        · intro heq
          apply homitted
          apply Finset.mem_image.mpr
          refine ⟨c, hcS, ?_⟩
          change profileOf c = omitted
          apply Subtype.ext
          change c.1 = omitted.1
          exact heq
        · intro k hk
          apply c.2
          have hb := isBoundaryProfile_of_fixedBy_group G
            (cumulativeAnchor G k.castSucc) (by
              intro σ hσ
              exact cumulativeAnchor_rightAct G k.castSucc σ
                (subgroup_le_pointOrbitYoung G hσ))
          unfold IsBoundaryProfile at hb ⊢
          intro i
          have hi := hb i
          change (pointOrbitIntersectionProfile G
            (cumulativeAnchor G k.castSucc) i).val = 0 ∨
            (pointOrbitIntersectionProfile G
              (cumulativeAnchor G k.castSucc) i).val =
              (pointOrbitFinset G i).card at hi
          change pointOrbitIntersectionProfile G
            (cumulativeAnchor G k.castSucc) = c.1.1 at hk
          rw [hk] at hi
          exact hi
        · exact hτyoung
        · exact hτq
      · exact hqG
    refine ⟨q, hqSym, ?_⟩
    refine ⟨⟨seed, (anchoredOrbitMap_fixed_iff G seed seed f hfpf κG κG.property hmove).2
      (self_mem_rightOrbit G seed)⟩, ?_⟩
    intro x hxfix
    have hxorbit := (anchoredOrbitMap_fixed_iff G seed x f hfpf κG κG.property hmove).1 hxfix
    obtain ⟨τ, hτG, hτne, hτmove⟩ :=
      rightOrbit_point_is_moved hxorbit κG.property hmove
    refine ⟨τ, ?_, hτne, hτmove⟩
    rw [hqSym]
    exact hτG
  · exact hNoNo

end BooleanQ2.DanusIntransitive

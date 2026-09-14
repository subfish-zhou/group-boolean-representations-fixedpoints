import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4TwoRankFamily
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveSubgroupChain
import PermGroupBoolean.Q2nono.DanusIntransitive.ChainLength

/-!
# Finite actual rank-distribution channels for the `d ≥ 4` branch

Unlike the old three-coordinate `ProfileIndex`, this index records every actual
rank `0,…,d`.  Consequently its fibres partition all Boolean rows for arbitrary
block size `d`, not only for two-point blocks.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open BooleanQ2.DanusIntransitive

variable {n d : Nat}

/-- A bounded vector of actual block-rank multiplicities. -/
abbrev DGe4ProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat) :=
  Fin (d + 1) → Fin (blockCount G himp + 1)

/-- Forget the finite bounds to obtain the distribution defining the relation. -/
def dGe4ProfileIndexValues
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat) :
    DGe4ProfileIndex G himp d → (Fin (d + 1) → Nat) := fun t r => t r

/-- The actual relation indexed by a bounded full rank distribution. -/
def indexedDGe4Profile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (t : DGe4ProfileIndex G himp d) : Set (BoolSeq n) :=
  DGe4RankDistributionProfile G himp d (dGe4ProfileIndexValues G himp d t)

private theorem rankCount_le_blockCount
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (x : BoolSeq n) (r : Nat) :
    (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = r).card ≤ blockCount G himp :=
  (Finset.card_filter_le _ _).trans_eq rfl

/-- The canonical full rank-distribution index of an actual row. -/
noncomputable def dGe4ProfileIndexOfRow
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (x : BoolSeq n) : DGe4ProfileIndex G himp d := fun r =>
  ⟨(Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = r.1).card,
    Nat.lt_succ_iff.mpr (rankCount_le_blockCount G himp x r.1)⟩

/-- Every row lies in its canonical actual full-rank fibre. -/
theorem mem_indexedDGe4Profile_profileIndexOfRow
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (x : BoolSeq n) :
    x ∈ indexedDGe4Profile G himp d (dGe4ProfileIndexOfRow G himp d x) := by
  intro r
  rfl

/-- `W` preserves every bounded full-rank fibre. -/
theorem mem_indexedDGe4Profile_rightAct_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ blockSystemStabilizer G himp)
    (t : DGe4ProfileIndex G himp d) (x : BoolSeq n) :
    x.rightAct σ ∈ indexedDGe4Profile G himp d t ↔
      x ∈ indexedDGe4Profile G himp d t :=
  mem_DGe4RankDistributionProfile_rightAct_iff G himp σ hσ
    (dGe4ProfileIndexValues G himp d t) x

/-- Restrict a base table to one actual full-rank fibre. -/
noncomputable def dGe4ProfileChannel
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (base : BoolSeq n → BoolSeq n) (t : DGe4ProfileIndex G himp d) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ indexedDGe4Profile G himp d t then base x else BoolSeq.zero

/-- Inside `W`, all full-rank channels recover the base table. -/
theorem mem_Sym_base_of_mem_Sym_dGe4ProfileChannels
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (base : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n))
    (hσW : σ ∈ blockSystemStabilizer G himp)
    (hchannels : ∀ t : DGe4ProfileIndex G himp d,
      σ ∈ Sym (dGe4ProfileChannel G himp d base t)) :
    σ ∈ Sym base := by
  intro x
  let t := dGe4ProfileIndexOfRow G himp d x
  have hx : x ∈ indexedDGe4Profile G himp d t :=
    mem_indexedDGe4Profile_profileIndexOfRow G himp d x
  have hxσ : x.rightAct σ ∈ indexedDGe4Profile G himp d t :=
    (mem_indexedDGe4Profile_rightAct_iff G himp σ hσW t x).2 hx
  have h := hchannels t x
  simpa [dGe4ProfileChannel, hx, hxσ] using h

/-- A base symmetry in `W` preserves each full-rank channel. -/
theorem mem_Sym_dGe4ProfileChannel_of_mem_Sym_base
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (base : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n))
    (hσW : σ ∈ blockSystemStabilizer G himp) (hσbase : σ ∈ Sym base)
    (t : DGe4ProfileIndex G himp d) :
    σ ∈ Sym (dGe4ProfileChannel G himp d base t) := by
  intro x
  have hm := mem_indexedDGe4Profile_rightAct_iff G himp σ hσW t x
  by_cases hx : x ∈ indexedDGe4Profile G himp d t
  · have hxσ := hm.2 hx
    simp [dGe4ProfileChannel, hx, hxσ, hσbase x]
  · have hxσ : x.rightAct σ ∉ indexedDGe4Profile G himp d t := fun h => hx (hm.1 h)
    simp only [dGe4ProfileChannel, if_neg hxσ, if_neg hx]
    funext i
    rfl

/-- The complete finite family of actual full-rank channels recovers `G` in `W`. -/
theorem all_dGe4ProfileChannels_recover_inside_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (σ : Equiv.Perm (Fin n)) (hσW : σ ∈ blockSystemStabilizer G himp) :
    (∀ t : DGe4ProfileIndex G himp d,
      σ ∈ Sym (dGe4ProfileChannel G himp d base t)) ↔ σ ∈ G := by
  constructor
  · intro h
    rw [← hexact]
    exact mem_Sym_base_of_mem_Sym_dGe4ProfileChannels G himp d base σ hσW h
  · intro hσ t
    apply mem_Sym_dGe4ProfileChannel_of_mem_Sym_base G himp d base σ hσW
    rw [hexact]
    exact hσ

noncomputable local instance dGe4BlockSystemStabilizerFintype'
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (blockSystemStabilizer G himp) := Fintype.ofFinite _

private def DGe4SuffixProfileStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))} (himp : ImprimitiveOn G) (d : Nat)
    (base : BoolSeq n → BoolSeq n) (S : Finset (DGe4ProfileIndex G himp d))
    (k : Nat) (e : S ≃ Fin k) (t : Fin (k + 1)) :
    Subgroup (blockSystemStabilizer G himp) where
  carrier := {τ | ∀ j : Fin k, t.val ≤ j.val →
    (τ : Equiv.Perm (Fin n)) ∈
      PermGroupBoolean.Sym (dGe4ProfileChannel G himp d base (e.symm j).1)}
  one_mem' := by intro j _; exact (PermGroupBoolean.Sym _).one_mem
  mul_mem' := by intro a b ha hb j hj; exact (PermGroupBoolean.Sym _).mul_mem (ha j hj) (hb j hj)
  inv_mem' := by intro a ha j hj; exact (PermGroupBoolean.Sym _).inv_mem (ha j hj)

/-- A minimum recovering subfamily of actual full-rank channels is bounded by
`subgroupChainLength W`. -/
theorem exists_selected_dGe4ProfileChannels_card_le_chainLength
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card ≤ subgroupChainLength (blockSystemStabilizer G himp) ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base t)) → τ ∈ G := by
  classical
  let W := blockSystemStabilizer G himp
  let Recovers : Finset (DGe4ProfileIndex G himp d) → Prop := fun S =>
    ∀ τ : Equiv.Perm (Fin n), τ ∈ W →
      (∀ t ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base t)) → τ ∈ G
  have hex : ∃ k : Nat, ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card = k ∧ Recovers S := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
    intro τ hτ hall
    exact (all_dGe4ProfileChannels_recover_inside_blockSystemStabilizer
      G himp d base hexact τ hτ).1 (fun t => hall t (Finset.mem_univ t))
  let k := Nat.find hex
  obtain ⟨S, hSk, hrecover⟩ := Nat.find_spec hex
  change S.card = k at hSk
  have hminimal : ∀ T : Finset (DGe4ProfileIndex G himp d),
      T.card < k → ¬ Recovers T := by
    intro T hT hrec
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨T, rfl, hrec⟩)) hT
  have hcardS : Fintype.card S = k := by simpa using hSk
  let e : S ≃ Fin k := (Fintype.equivFin S).trans (finCongr hcardS)
  have hchain : HasSubgroupChain W k := by
    refine ⟨fun t => DGe4SuffixProfileStabilizer himp d base S k e t, ?_⟩
    intro i
    let c : DGe4ProfileIndex G himp d := (e.symm i).1
    have hcS : c ∈ S := (e.symm i).2
    have herasecard : (S.erase c).card < k := by
      rw [Finset.card_erase_of_mem hcS, hSk]
      exact Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) Nat.zero_lt_one
    have hnrec : ¬ Recovers (S.erase c) := hminimal _ herasecard
    simp only [Recovers] at hnrec
    push_neg at hnrec
    obtain ⟨τ, hτW, hτerase, hτG⟩ := hnrec
    let τW : W := ⟨τ, hτW⟩
    have hmemSucc : τW ∈ DGe4SuffixProfileStabilizer himp d base S k e i.succ := by
      intro j hj
      apply hτerase (e.symm j).1
      apply Finset.mem_erase.mpr
      refine ⟨?_, (e.symm j).2⟩
      intro heq
      have hji : j = i := e.symm.injective (Subtype.ext heq)
      subst j
      simp at hj
    have hnotMem : τW ∉ DGe4SuffixProfileStabilizer himp d base S k e i.castSucc := by
      intro hmem
      apply hτG
      apply hrecover τ hτW
      intro u huS
      by_cases huc : u = c
      · subst u; exact hmem i (by simp)
      · exact hτerase u (Finset.mem_erase.mpr ⟨huc, huS⟩)
    refine lt_of_le_of_ne ?_ ?_
    · intro ρ hρ j hj
      exact hρ j (Nat.le_trans (Nat.le_succ i.val) hj)
    · intro heq
      apply hnotMem
      change τW ∈ (fun t => DGe4SuffixProfileStabilizer himp d base S k e t) i.castSucc
      rw [heq]
      exact hmemSucc
  refine ⟨S, ?_, hrecover⟩
  rw [hSk]
  exact subgroup_chain_le_length W hchain

/-- Minimal selection retains any strict chain already present in `G`: the
recovering suffix starts exactly at the image of `G`, rather than at the
trivial subgroup. -/
theorem exists_selected_dGe4ProfileChannels_card_add_two_le_chainLength
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (hd : (minimalBlock G himp).ncard = d) (hd2 : 2 ≤ d)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card + 2 ≤ subgroupChainLength (blockSystemStabilizer G himp) ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base t)) → τ ∈ G := by
  classical
  let W := blockSystemStabilizer G himp
  let Recovers : Finset (DGe4ProfileIndex G himp d) → Prop := fun S =>
    ∀ τ : Equiv.Perm (Fin n), τ ∈ W →
      (∀ t ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base t)) → τ ∈ G
  have hex : ∃ k : Nat, ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card = k ∧ Recovers S := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
    intro τ hτ hall
    exact (all_dGe4ProfileChannels_recover_inside_blockSystemStabilizer
      G himp d base hexact τ hτ).1 (fun t => hall t (Finset.mem_univ t))
  let k := Nat.find hex
  obtain ⟨S, hSk, hrecover⟩ := Nat.find_spec hex
  change S.card = k at hSk
  have hminimal : ∀ T : Finset (DGe4ProfileIndex G himp d),
      T.card < k → ¬ Recovers T := by
    intro T hT hrec
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨T, rfl, hrec⟩)) hT
  have hcardS : Fintype.card S = k := by simpa using hSk
  let e : S ≃ Fin k := (Fintype.equivFin S).trans (finCongr hcardS)
  let C : Fin (k + 1) → Subgroup W :=
    fun t => DGe4SuffixProfileStabilizer himp d base S k e t
  have hchain : ∀ i : Fin k, C i.castSucc < C i.succ := by
    intro i
    let c : DGe4ProfileIndex G himp d := (e.symm i).1
    have hcS : c ∈ S := (e.symm i).2
    have herasecard : (S.erase c).card < k := by
      rw [Finset.card_erase_of_mem hcS, hSk]
      exact Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) Nat.zero_lt_one
    have hnrec : ¬ Recovers (S.erase c) := hminimal _ herasecard
    simp only [Recovers] at hnrec
    push_neg at hnrec
    obtain ⟨τ, hτW, hτerase, hτG⟩ := hnrec
    let τW : W := ⟨τ, hτW⟩
    have hmemSucc : τW ∈ C i.succ := by
      intro j hj
      apply hτerase (e.symm j).1
      apply Finset.mem_erase.mpr
      refine ⟨?_, (e.symm j).2⟩
      intro heq
      have hji : j = i := e.symm.injective (Subtype.ext heq)
      subst j
      simp at hj
    have hnotMem : τW ∉ C i.castSucc := by
      intro hmem
      apply hτG
      apply hrecover τ hτW
      intro u huS
      by_cases huc : u = c
      · subst u; exact hmem i (by simp)
      · exact hτerase u (Finset.mem_erase.mpr ⟨huc, huS⟩)
    refine lt_of_le_of_ne ?_ ?_
    · intro ρ hρ j hj
      exact hρ j (Nat.le_trans (Nat.le_succ i.val) hj)
    · intro heq
      apply hnotMem
      rw [heq]
      exact hmemSucc
  let f : G →* W := Subgroup.inclusion (le_blockSystemStabilizer G himp)
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : W => (z : Equiv.Perm (Fin n))) h)
  have hzero : C ⟨0, Nat.zero_lt_succ k⟩ = (⊤ : Subgroup G).map f := by
    apply SetLike.ext
    intro τ
    constructor
    · intro hτ
      have hτG : (τ : Equiv.Perm (Fin n)) ∈ G := by
        apply hrecover τ τ.property
        intro u huS
        let j : Fin k := e ⟨u, huS⟩
        have hj : (e.symm j).1 = u := congrArg Subtype.val (e.symm_apply_apply ⟨u, huS⟩)
        rw [← hj]
        exact hτ j (Nat.zero_le _)
      exact ⟨⟨τ, hτG⟩, by simp, rfl⟩
    · rintro ⟨g, _hg, rfl⟩
      intro j _hj
      apply mem_Sym_dGe4ProfileChannel_of_mem_Sym_base G himp d base
      · exact (f g).property
      · rw [hexact]
        exact g.property
  have hadd : 2 + k ≤ subgroupChainLength W :=
    subgroupChainLength_ge_add_of_suffix f hf
      (imprimitive_hasSubgroupChain_two G himp (by omega)) C hchain hzero
  refine ⟨S, ?_, hrecover⟩
  rw [hSk]
  simpa [Nat.add_comm] using hadd

/-- For two minimal blocks, the two genuine subgroup steps in `G` sharpen the
selected-channel budget from `4*d-3` to `4*d-5`. -/
theorem exists_selected_dGe4ProfileChannels_card_le_four_mul_d_sub_five
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs2 : blockCount G himp = 2)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card ≤ 4 * d - 5 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base t)) → τ ∈ G := by
  obtain ⟨S, hS, hr⟩ :=
    exists_selected_dGe4ProfileChannels_card_add_two_le_chainLength
      G himp d hd (by omega) base hexact
  have hchain := blockSystemStabilizer_chainLength_le_two_mul_d_mul_blockCount_sub_three
    HB G himp hd hd4
  rw [hs2] at hchain
  refine ⟨S, ?_, hr⟩
  omega

/-- Greedy selection with the honest `2*d*s-3` budget. -/
theorem exists_selected_dGe4ProfileChannels_card_le_budget
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card ≤ 2 * d * blockCount G himp - 3 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base t)) → τ ∈ G := by
  obtain ⟨S, hS, hr⟩ :=
    exists_selected_dGe4ProfileChannels_card_le_chainLength G himp d base hexact
  exact ⟨S, hS.trans
    (blockSystemStabilizer_chainLength_le_two_mul_d_mul_blockCount_sub_three
      HB G himp hd hd4), hr⟩

end BooleanQ2.DanusTransitive

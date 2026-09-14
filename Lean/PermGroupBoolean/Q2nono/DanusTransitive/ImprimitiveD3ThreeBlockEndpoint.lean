import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3FourBlockEndpoint

/-!
# Three-block endpoint profiles for D3

The guarded endpoint family has seven members at three blocks. The actual `S₃`
quotient and the three actual `S₃` kernel factors bound the wreath-chain length
by eight. Removing the two genuine bottom steps leaves at most six selected
exhaustive channels, so an endpoint profile is omitted.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open BooleanQ2.DanusIntransitive

variable {n : Nat}

/-- Exactly seven moved three-block profiles have guarded, nondegenerate
endpoint incidence. -/
theorem card_endpointGoodProfileIndexD3_of_blockCount_eq_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) :
    Fintype.card (EndpointGoodProfileIndexD3 G himp) = 7 := by
  rw [Fintype.card_congr (endpointGoodProfileIndexD3EquivPure G himp 3 hs)]
  rw [Fintype.card_congr (pureEndpointGoodProfileIndexD3EquivStructural 3
    (by omega) (by omega))]
  rw [card_smallEndpointStructuralAdmissibleD3_of_ne_five 3 (by omega)]
  norm_num [SmallEndpointStructuralIndexD3, Fintype.card_sigma, Fin.sum_univ_succ]

/-- The exact wreath bound and the two actual bottom steps leave at most six
selected channels, hence omit one of the seven guarded endpoint profiles. -/
theorem exists_selected_channels_and_omitted_endpointProfileD3_blockCount_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 3)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 6 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : EndpointGoodProfileIndexD3 G himp, t.channelIndex G himp ∉ S := by
  classical
  obtain ⟨S, hS, hr⟩ :=
    exists_selected_profileChannels_d3_card_add_two_le_chainLength
      G himp h3 base hexact
  have hW := blockSystemStabilizer_chainLength_le_eight_d3_blockCount_three
    G himp h3 hs
  have hS6 : S.card ≤ 6 := by omega
  refine ⟨S, hS6, hr, ?_⟩
  by_contra h
  push_neg at h
  let f : EndpointGoodProfileIndexD3 G himp → S :=
    fun t => ⟨t.channelIndex G himp, h t⟩
  have hle : Fintype.card (EndpointGoodProfileIndexD3 G himp) ≤ S.card := by
    simpa using Fintype.card_le_of_injective f (fun x y hxy =>
      EndpointGoodProfileIndexD3.channelIndex_injective G himp
        (congrArg (fun z : S => z.1) hxy))
  rw [card_endpointGoodProfileIndexD3_of_blockCount_eq_three G himp hs] at hle
  omega

/-- Actual three-block D3 terminal from an exact fixed-point-free base. -/
theorem imprimitive_d3_noNo_of_exact_fpf_base_blockCount_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 3)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσ
    exact (show σ ∈ Sym base by simpa [hexact] using hσ)
  obtain ⟨S, _hS, hr, t, htS⟩ :=
    exists_selected_channels_and_omitted_endpointProfileD3_blockCount_three
      G himp h3 hs base hexact
  let q := endpointProfileD3IdentityInsertion G himp base t
  have hqG := endpointProfileD3IdentityInsertion_isGMap G himp base hbase t
  have hfix (x : BoolSeq n) : q x = x ↔
      x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 :=
    endpointProfileD3IdentityInsertion_fixed_iff G himp base hfpf t x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτR : τ ∈ relationStabilizer
        (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) := by
      have hh := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact hh x
    have hτW := endpointGoodProfileD3_stabilizer_le G himp h3 t hτR
    apply hr τ hτW
    intro u hu
    exact mem_Sym_profileChannel_of_endpoint_d3_insertion G himp base t u
      (fun h => htS (h ▸ hu)) τ hτW hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q, hSym, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := endpointGoodProfileD3_nonempty G himp h3 t
    exact ⟨x, (hfix x).2 hx⟩
  · intro x hx
    have hp := (hfix x).1 hx
    obtain ⟨σ, hσ, hne, hm⟩ := endpointGoodProfileD3_every_row_moved G himp h3 t x hp
    exact ⟨σ, by simpa [hSym] using hσ, hne, hm⟩

/-- Actual representable three-block D3 terminal. -/
theorem imprimitive_d3_noNo_of_representable_blockCount_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 3)
    (_hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G := G) hrep with hFPF | hNoNo
  · obtain ⟨base, hexact, hfpf⟩ := hFPF
    exact imprimitive_d3_noNo_of_exact_fpf_base_blockCount_three
      G himp h3 hs base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive

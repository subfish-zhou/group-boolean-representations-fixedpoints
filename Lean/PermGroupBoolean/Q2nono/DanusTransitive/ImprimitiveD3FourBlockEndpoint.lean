import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3FiveBlockEndpoint

/-!
# Four-block endpoint profiles for D3

At four blocks the endpoint-guarded incidence family has twelve members.  The
true `S₄` quotient chain bound gives ambient wreath-chain length at most twelve;
after the two genuine bottom steps, at most ten exhaustive channels are needed.
Thus one endpoint profile is omitted, yielding the actual NoNo terminal.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open BooleanQ2.DanusIntransitive

variable {n : Nat}

/-- Exactly twelve moved four-block profiles have guarded, nondegenerate endpoint
incidence.  This is the finite cardinal checkpoint for the endpoint family. -/
theorem card_endpointGoodProfileIndexD3_of_blockCount_eq_four
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 4) :
    Fintype.card (EndpointGoodProfileIndexD3 G himp) = 12 := by
  rw [Fintype.card_congr (endpointGoodProfileIndexD3EquivPure G himp 4 hs)]
  rw [Fintype.card_congr (pureEndpointGoodProfileIndexD3EquivStructural 4
    (by omega) (by omega))]
  rw [card_smallEndpointStructuralAdmissibleD3_of_ne_five 4 (by omega)]
  norm_num [SmallEndpointStructuralIndexD3, Fintype.card_sigma, Fin.sum_univ_succ]

/-- The exact `S₄` quotient bound and the two bottom chain steps leave at most ten
selected channels, so one of the twelve endpoint profiles is omitted. -/
theorem exists_selected_channels_and_omitted_endpointProfileD3_blockCount_four
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 4)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 10 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : EndpointGoodProfileIndexD3 G himp, t.channelIndex G himp ∉ S := by
  classical
  obtain ⟨S, hS, hr⟩ :=
    exists_selected_profileChannels_d3_card_add_two_le_chainLength
      G himp h3 base hexact
  have hW := blockSystemStabilizer_chainLength_le_twelve_d3_blockCount_four
    G himp h3 hs
  have hS10 : S.card ≤ 10 := by omega
  refine ⟨S, hS10, hr, ?_⟩
  by_contra h
  push_neg at h
  let f : EndpointGoodProfileIndexD3 G himp → S :=
    fun t => ⟨t.channelIndex G himp, h t⟩
  have hle : Fintype.card (EndpointGoodProfileIndexD3 G himp) ≤ S.card := by
    simpa using Fintype.card_le_of_injective f (fun x y hxy =>
      EndpointGoodProfileIndexD3.channelIndex_injective G himp
        (congrArg (fun z : S => z.1) hxy))
  rw [card_endpointGoodProfileIndexD3_of_blockCount_eq_four G himp hs] at hle
  omega

/-- Actual four-block D3 terminal from an exact fixed-point-free base. -/
theorem imprimitive_d3_noNo_of_exact_fpf_base_blockCount_four
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 4)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσ
    exact (show σ ∈ Sym base by simpa [hexact] using hσ)
  obtain ⟨S, _hS, hr, t, htS⟩ :=
    exists_selected_channels_and_omitted_endpointProfileD3_blockCount_four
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

/-- Actual representable four-block D3 terminal. -/
theorem imprimitive_d3_noNo_of_representable_blockCount_four
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 4)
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
    exact imprimitive_d3_noNo_of_exact_fpf_base_blockCount_four
      G himp h3 hs base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive

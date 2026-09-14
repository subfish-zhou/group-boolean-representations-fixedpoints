import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3TwoBlockEndpoint

/-! # Uniform large-block-count D3 terminal -/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open D3Incidence
open BooleanQ2.DanusIntransitive

variable {n : Nat}

/-- A uniform `7s-29` family of nondegenerate profiles, enough for the faithful
`4s-3` channel budget as soon as `s ≥ 9`. -/
def LargePureGoodProfileIndexD3 (s : Nat) :=
  Fin (s - 2) ⊕ (Σ b : Fin 6, Fin (s - (b : Nat) - 2))

noncomputable instance largePureGoodProfileIndexD3Fintype (s : Nat) :
    Fintype (LargePureGoodProfileIndexD3 s) := by
  unfold LargePureGoodProfileIndexD3
  infer_instance

private def largePureGoodProfileIndexD3Embedding (s : Nat) (hs : 9 ≤ s) :
    LargePureGoodProfileIndexD3 s ↪ PureGoodProfileIndexD3 s := by
  let f : LargePureGoodProfileIndexD3 s → PureGoodProfileIndexD3 s := fun u => by
    rcases u with i | u
    · let a : Nat := (i : Nat) + 2
      let c : Nat := s - a
      have hi := i.isLt
      have hs2 : s - 2 + 2 = s := by omega
      refine ⟨(⟨a, by omega⟩, ⟨0, by omega⟩,
        ⟨c, Nat.lt_succ_of_le (Nat.sub_le s a)⟩), ?_⟩
      exact ⟨by dsimp [a, c]; omega, Or.inr ⟨by dsimp [a]; omega, by dsimp [a, c]; omega⟩,
        incidenceNondegenerateD3_of_two_le_of_b_le_six s a 0 (by omega) (by omega)
          (by omega) (by omega)⟩
    · let a : Nat := (u.2 : Nat) + 2
      let b : Nat := (u.1 : Nat) + 1
      let c : Nat := s - a - b
      refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩), ?_⟩
      exact ⟨by dsimp [c]; omega, Or.inl (by dsimp [b]; omega),
        incidenceNondegenerateD3_of_two_le_of_b_le_six s a b (by omega) (by omega)
          (by omega) (by omega)⟩
  refine ⟨f, ?_⟩
  intro x y h
  rcases x with i | u <;> rcases y with j | v
  · apply congrArg Sum.inl
    apply Fin.ext
    have ha := congrArg Fin.val (congrArg (fun z : PureGoodProfileIndexD3 s => z.1.1) h)
    simpa [f] using ha
  · have hb := congrArg Fin.val (congrArg (fun z : PureGoodProfileIndexD3 s => z.1.2.1) h)
    simp [f] at hb
  · have hb := congrArg Fin.val (congrArg (fun z : PureGoodProfileIndexD3 s => z.1.2.1) h)
    simp [f] at hb
  · apply congrArg Sum.inr
    rcases u with ⟨bu, iu⟩
    rcases v with ⟨bv, iv⟩
    have hbval := congrArg Fin.val
      (congrArg (fun z : PureGoodProfileIndexD3 s => z.1.2.1) h)
    have hb : bu = bv := by
      apply Fin.ext
      simpa [f] using hbval
    subst bv
    congr 1
    apply Fin.ext
    have ha := congrArg Fin.val
      (congrArg (fun z : PureGoodProfileIndexD3 s => z.1.1) h)
    simpa [f] using ha

private theorem card_largePureGoodProfileIndexD3 (s : Nat) (hs : 9 ≤ s) :
    Fintype.card (LargePureGoodProfileIndexD3 s) = 7 * s - 29 := by
  simp only [LargePureGoodProfileIndexD3, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma]
  norm_num [Fin.sum_univ_succ]
  omega

/-- General cardinal lower bound for every block count at least nine. -/
theorem four_mul_sub_three_lt_card_pureGoodProfileIndexD3
    (s : Nat) (hs : 9 ≤ s) :
    4 * s - 3 < Fintype.card (PureGoodProfileIndexD3 s) := by
  have hle := Fintype.card_le_of_injective
    (largePureGoodProfileIndexD3Embedding s hs)
    (largePureGoodProfileIndexD3Embedding s hs).injective
  rw [card_largePureGoodProfileIndexD3 s hs] at hle
  omega

/-- The actual good-profile family beats the channel budget for every
imprimitive D3 action with at least nine blocks. -/
theorem four_mul_blockCount_sub_three_lt_card_goodProfileIndexD3_of_ge_nine
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : 9 ≤ blockCount G himp) :
    4 * blockCount G himp - 3 < Fintype.card (GoodProfileIndexD3 G himp) := by
  rw [Fintype.card_congr (goodProfileIndexD3EquivPure G himp _ rfl)]
  exact four_mul_sub_three_lt_card_pureGoodProfileIndexD3 _ hs

/-- Actual representable D3 terminal at every block count at least nine. -/
theorem imprimitive_d3_noNo_of_representable_blockCount_ge_nine
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : 9 ≤ blockCount G himp)
    (hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G :=
  imprimitive_d3_noNo_of_large_good_family_HB HB G himp h3
    (four_mul_blockCount_sub_three_lt_card_goodProfileIndexD3_of_ge_nine G himp hs)
    hne hrep

/-- Uniform D3 dispatcher for every imprimitive action (whose block count is
necessarily at least two). -/
theorem imprimitive_d3_noNo_of_representable
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G := by
  have hs : 2 ≤ blockCount G himp := by
    have hproper := (minimalBlock_spec G himp).2.1
    have hground := ground_card_eq_three_mul_blockCount G himp h3
    have hcardle : (minimalBlock G himp).ncard ≤ n := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (minimalBlock G himp))
    by_contra h
    have hsle : blockCount G himp ≤ 1 := by omega
    have hBn : (minimalBlock G himp).ncard = n := by omega
    apply hproper
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hBn])
  rcases lt_or_ge (blockCount G himp) 9 with hlt | hlarge
  · have hcases : blockCount G himp = 2 ∨ blockCount G himp = 3 ∨
        blockCount G himp = 4 ∨ blockCount G himp = 5 ∨
        blockCount G himp = 6 ∨ blockCount G himp = 7 ∨
        blockCount G himp = 8 := by omega
    rcases hcases with h2 | h3c | h4 | h5 | h6 | h7 | h8
    · exact imprimitive_d3_noNo_of_representable_blockCount_two G himp h3 h2 hne hrep
    · exact imprimitive_d3_noNo_of_representable_blockCount_three G himp h3 h3c hne hrep
    · exact imprimitive_d3_noNo_of_representable_blockCount_four G himp h3 h4 hne hrep
    · exact imprimitive_d3_noNo_of_representable_blockCount_five_HB HB G himp h3 h5 hne hrep
    · exact imprimitive_d3_noNo_of_representable_blockCount_six_HB HB G himp h3 h6 hne hrep
    · exact imprimitive_d3_noNo_of_representable_blockCount_seven_HB HB G himp h3 h7 hne hrep
    · exact imprimitive_d3_noNo_of_representable_blockCount_eight_HB HB G himp h3 h8 hne hrep
  · exact imprimitive_d3_noNo_of_representable_blockCount_ge_nine
      HB G himp h3 hlarge hne hrep

end BooleanQ2.DanusTransitive

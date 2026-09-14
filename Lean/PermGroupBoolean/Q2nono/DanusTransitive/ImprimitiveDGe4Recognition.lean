import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4Profile
import Mathlib.Tactic
open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
variable {n d : Nat}

abbrev DGe4OtherBlocks (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (Cp Cq : MinimalBlockIndex G himp) :=
  {C : MinimalBlockIndex G himp // C ≠ Cp ∧ C ≠ Cq}

noncomputable def extendDGe4PairState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (Cp Cq : MinimalBlockIndex G himp)
    (vp vq : Fin d) (r : DGe4OtherBlocks G himp Cp Cq → Fin d) :
    DGe4BlockState G himp d := fun C =>
  if hCp : C = Cp then vp
  else if hCq : C = Cq then vq
  else r ⟨C, hCp, hCq⟩

noncomputable def dGe4PairRowsEquivOtherStates
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    {x : BoolSeq n // x ∈ DGe4ActualProfile G himp ∧ x p = true ∧ x q = true} ≃
      (DGe4OtherBlocks G himp (minimalBlockOf G himp p)
        (minimalBlockOf G himp q) → Fin d) := by
  classical
  let Cp := minimalBlockOf G himp p
  let Cq := minimalBlockOf G himp q
  let vp := dGe4EndpointEquiv G himp hd Cp
    ⟨p, mem_minimalBlockOf G himp p⟩
  let vq := dGe4EndpointEquiv G himp hd Cq
    ⟨q, mem_minimalBlockOf G himp q⟩
  let extend := extendDGe4PairState G himp d Cp Cq vp vq
  have hdiff' : Cq ≠ Cp := by simpa [Cp, Cq] using hdiff.symm
  refine
    { toFun := fun x C => encodeDGe4ActualProfile G himp hd ⟨x.1, x.2.1⟩ C.1
      invFun := fun r => ⟨decodeDGe4BlockState G himp hd (extend r), ?_, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact decodeDGe4BlockState_mem G himp hd (extend r)
  · apply (decodeDGe4BlockState_eq_true_iff G himp hd (extend r) Cp p
      (mem_minimalBlockOf G himp p)).2
    simp [extend, extendDGe4PairState, vp]
  · apply (decodeDGe4BlockState_eq_true_iff G himp hd (extend r) Cq q
      (mem_minimalBlockOf G himp q)).2
    simp [extend, extendDGe4PairState, vq, hdiff']
  · intro x
    apply Subtype.ext
    change decodeDGe4BlockState G himp hd (extend (fun C =>
      encodeDGe4ActualProfile G himp hd ⟨x.1, x.2.1⟩ C.1)) = x.1
    have hstate : extend (fun C =>
        encodeDGe4ActualProfile G himp hd ⟨x.1, x.2.1⟩ C.1) =
        encodeDGe4ActualProfile G himp hd ⟨x.1, x.2.1⟩ := by
      funext C
      by_cases hCp : C = Cp
      · subst C
        have hptrue := x.2.2.1
        have hend := eq_singletonEndpoint_of_true x.1 Cp.1 (x.2.1 Cp)
          ⟨p, mem_minimalBlockOf G himp p⟩ hptrue
        simp [extend, extendDGe4PairState, vp, encodeDGe4ActualProfile, hend]
      · by_cases hCq : C = Cq
        · subst C
          have hqtrue := x.2.2.2
          have hend := eq_singletonEndpoint_of_true x.1 Cq.1 (x.2.1 Cq)
            ⟨q, mem_minimalBlockOf G himp q⟩ hqtrue
          simp [extend, extendDGe4PairState, vq, encodeDGe4ActualProfile,
            hdiff', hend]
        · simp [extend, extendDGe4PairState, hCp, hCq]
    rw [hstate]
    exact decode_encodeDGe4ActualProfile G himp hd ⟨x.1, x.2.1⟩
  · intro r
    funext C
    change encodeDGe4ActualProfile G himp hd
      ⟨decodeDGe4BlockState G himp hd (extend r), _⟩ C.1 = r C
    rw [encode_decodeDGe4BlockState G himp hd (extend r)]
    have hCp : C.1 ≠ Cp := by simpa [Cp] using C.2.1
    have hCq : C.1 ≠ Cq := by simpa [Cq] using C.2.2
    simp [extend, extendDGe4PairState, hCp, hCq]

private lemma ncard_set_eq_natCard {α : Type} [Fintype α] (s : Set α) :
    s.ncard = Nat.card s := by
  classical
  calc
    s.ncard = (Set.univ : Set s).ncard := by
      apply Set.ncard_congr (fun x hx => ⟨x, hx⟩)
      · simp
      · intro x y _ _ h; exact congrArg Subtype.val h
      · intro x _; exact ⟨x.1, x.2, rfl⟩
    _ = Nat.card s := Set.ncard_univ s

theorem card_DGe4OtherBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (Cp Cq : MinimalBlockIndex G himp) (hdiff : Cp ≠ Cq) :
    Fintype.card (DGe4OtherBlocks G himp Cp Cq) = blockCount G himp - 2 := by
  classical
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      C ≠ Cp ∧ C ≠ Cq) = (Finset.univ.erase Cp).erase Cq := by
    ext C
    simp [and_comm]
  rw [hfilter]
  have hqmem : Cq ∈ (Finset.univ : Finset (MinimalBlockIndex G himp)).erase Cp := by
    simp [hdiff.symm]
  rw [Finset.card_erase_of_mem hqmem,
    Finset.card_erase_of_mem (Finset.mem_univ Cp), Finset.card_univ]
  rfl

theorem pairIncidenceCount_DGe4ActualProfile_different
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (p q : Fin n)
    (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    pairIncidenceCount (DGe4ActualProfile G himp) p q =
      d ^ (blockCount G himp - 2) := by
  classical
  let S : Set (BoolSeq n) :=
    {x | x ∈ DGe4ActualProfile G himp ∧ x p = true ∧ x q = true}
  letI : Fintype S := Fintype.ofFinite S
  calc
    pairIncidenceCount (DGe4ActualProfile G himp) p q = S.ncard := rfl
    _ = Nat.card S := ncard_set_eq_natCard S
    _ = Fintype.card S := Nat.card_eq_fintype_card
    _ = Fintype.card (DGe4OtherBlocks G himp (minimalBlockOf G himp p)
        (minimalBlockOf G himp q) → Fin d) :=
      Fintype.card_congr (dGe4PairRowsEquivOtherStates G himp hd p q hdiff)
    _ = d ^ Fintype.card (DGe4OtherBlocks G himp (minimalBlockOf G himp p)
        (minimalBlockOf G himp q)) := by rw [Fintype.card_fun, Fintype.card_fin]
    _ = d ^ (blockCount G himp - 2) := by rw [card_DGe4OtherBlocks G himp _ _ hdiff]

theorem pairIncidenceCount_DGe4ActualProfile_same
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (p q : Fin n) (hpq : p ≠ q)
    (hsame : minimalBlockOf G himp p = minimalBlockOf G himp q) :
    pairIncidenceCount (DGe4ActualProfile G himp) p q = 0 := by
  classical
  rw [pairIncidenceCount, Set.ncard_eq_zero]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, hp, hq⟩
  let C := minimalBlockOf G himp p
  have hqC : q ∈ C.1 := by
    dsimp [C]
    rw [hsame]
    exact mem_minimalBlockOf G himp q
  have hep := eq_singletonEndpoint_of_true x C.1 (hx C)
    ⟨p, mem_minimalBlockOf G himp p⟩ hp
  have heq := eq_singletonEndpoint_of_true x C.1 (hx C) ⟨q, hqC⟩ hq
  exact hpq (congrArg Subtype.val (hep.trans heq.symm))

/-- Same-block is equality of the unique indexed blocks containing the two
coordinates. -/
theorem sameMinimalBlock_iff_minimalBlockOf_eq_dGe4
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (p q : Fin n) :
    sameMinimalBlock G himp p q ↔
      minimalBlockOf G himp p = minimalBlockOf G himp q := by
  constructor
  · rintro ⟨C, hC, hpC, hqC⟩
    exact (minimalBlockOf_eq_of_mem G himp p ⟨C, hC⟩ hpC).trans
      (minimalBlockOf_eq_of_mem G himp q ⟨C, hC⟩ hqC).symm
  · intro heq
    refine ⟨(minimalBlockOf G himp p).1, (minimalBlockOf G himp p).2,
      mem_minimalBlockOf G himp p, ?_⟩
    rw [heq]
    exact mem_minimalBlockOf G himp q

/-- For distinct coordinates, zero incidence is exactly the same-block
relation of the actual minimal-block partition. -/
theorem pairIncidenceCount_DGe4ActualProfile_eq_zero_iff_sameMinimalBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (p q : Fin n) (hpq : p ≠ q) :
    pairIncidenceCount (DGe4ActualProfile G himp) p q = 0 ↔
      sameMinimalBlock G himp p q := by
  rw [sameMinimalBlock_iff_minimalBlockOf_eq_dGe4]
  constructor
  · intro hzero
    by_contra hdiff
    have hcount := pairIncidenceCount_DGe4ActualProfile_different
      G himp hd p q hdiff
    rw [hzero] at hcount
    have hpos : 0 < d ^ (blockCount G himp - 2) := pow_pos (by omega) _
    omega
  · exact pairIncidenceCount_DGe4ActualProfile_same G himp p q hpq

/-- A permutation preserving same-block pairs sends inverse images of actual
blocks to actual blocks, for every `d ≥ 4`. -/
theorem inv_image_mem_blockOrbit_of_preserves_sameMinimalBlock_dGe4
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ p q, sameMinimalBlock G himp (σ p) (σ q) ↔
      sameMinimalBlock G himp p q)
    (C : Set (Fin n)) (hC : C ∈ blockOrbit G (minimalBlock G himp)) :
    (⇑σ⁻¹) '' C ∈ blockOrbit G (minimalBlock G himp) := by
  classical
  have hCd : C.ncard = d := minimalBlockIndex_ncard_eq_d G himp hd ⟨C, hC⟩
  have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro he
    rw [he] at hCd
    simp at hCd
    omega)
  obtain ⟨p, hpC⟩ := hCne
  let D := minimalBlockOf G himp (σ⁻¹ p)
  have hsub : (⇑σ⁻¹) '' C ⊆ D.1 := by
    rintro z ⟨c, hcC, rfl⟩
    have hcpsame : sameMinimalBlock G himp c p := ⟨C, hC, hcC, hpC⟩
    have hinvsame : sameMinimalBlock G himp (σ⁻¹ c) (σ⁻¹ p) := by
      apply (hσ (σ⁻¹ c) (σ⁻¹ p)).mp
      simpa using hcpsame
    have heq := (sameMinimalBlock_iff_minimalBlockOf_eq_dGe4 G himp _ _).1 hinvsame
    have hmem := mem_minimalBlockOf G himp (σ⁻¹ c)
    rw [heq] at hmem
    exact hmem
  have himaged : ((⇑σ⁻¹) '' C).ncard = d := by
    rw [Set.ncard_image_of_injective _ σ⁻¹.injective, hCd]
  have hDd : D.1.ncard = d := minimalBlockIndex_ncard_eq_d G himp hd D
  have heq : (⇑σ⁻¹) '' C = D.1 :=
    Set.eq_of_subset_of_ncard_le hsub (by omega)
  rw [heq]
  exact D.2

/-- Preservation of same-block is membership in the actual block-system
stabilizer. -/
theorem mem_blockSystemStabilizer_of_preserves_sameMinimalBlock_dGe4
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ p q, sameMinimalBlock G himp (σ p) (σ q) ↔
      sameMinimalBlock G himp p q) :
    σ ∈ blockSystemStabilizer G himp := by
  classical
  change ∀ x : BoolSeq n, x.rightAct σ ∈ blockRelation G himp ↔
    x ∈ blockRelation G himp
  intro x
  constructor
  · rintro ⟨C, hC, hx⟩
    have hσinv : ∀ p q, sameMinimalBlock G himp (σ⁻¹ p) (σ⁻¹ q) ↔
        sameMinimalBlock G himp p q := by
      intro p q
      simpa using (hσ (σ⁻¹ p) (σ⁻¹ q)).symm
    have hpost := inv_image_mem_blockOrbit_of_preserves_sameMinimalBlock_dGe4
      G himp hd hd4 σ⁻¹ hσinv C hC
    refine ⟨(⇑(σ⁻¹)⁻¹) '' C, hpost, ?_⟩
    have hx' := congrArg (fun y => y.rightAct σ⁻¹) hx
    calc
      x = (incidenceRow C).rightAct σ⁻¹ := by
        funext i
        have hi := congrFun hx' i
        simpa [BoolSeq.rightAct_apply] using hi
      _ = incidenceRow ((⇑(σ⁻¹)⁻¹) '' C) := incidenceRow_rightAct C σ⁻¹
  · rintro ⟨C, hC, rfl⟩
    exact ⟨(⇑σ⁻¹) '' C,
      inv_image_mem_blockOrbit_of_preserves_sameMinimalBlock_dGe4
        G himp hd hd4 σ hσ C hC,
      incidenceRow_rightAct C σ⟩

/-- The actual singleton-per-block profile stabilizer lies in the full
stabilizer of the original minimal-block system. -/
theorem relationStabilizer_DGe4ActualProfile_le_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d) :
    relationStabilizer (DGe4ActualProfile G himp) ≤
      blockSystemStabilizer G himp := by
  intro σ hσ
  apply mem_blockSystemStabilizer_of_preserves_sameMinimalBlock_dGe4
    G himp hd hd4 σ
  intro p q
  by_cases hpq : p = q
  · subst q
    simp only [sameMinimalBlock_refl]
  · have hσpq : σ p ≠ σ q := fun h => hpq (σ.injective h)
    rw [← pairIncidenceCount_DGe4ActualProfile_eq_zero_iff_sameMinimalBlock
      G himp hd hd4 (σ p) (σ q) hσpq,
      ← pairIncidenceCount_DGe4ActualProfile_eq_zero_iff_sameMinimalBlock
      G himp hd hd4 p q hpq]
    rw [pairIncidenceCount_eq_of_mem_relationStabilizer
      (DGe4ActualProfile G himp) σ hσ p q]

end BooleanQ2.DanusTransitive

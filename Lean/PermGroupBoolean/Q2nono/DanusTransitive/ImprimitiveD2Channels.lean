import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Recognition

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n : Nat}

/-- The original group preserves its actual minimal-block system. -/
theorem le_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    G ≤ blockSystemStabilizer G himp := by
  classical
  intro σ hσG
  change ∀ x : BoolSeq n, x.rightAct σ ∈ blockRelation G himp ↔
    x ∈ blockRelation G himp
  intro x
  constructor
  · rintro ⟨C, ⟨ρ, hρG, hC⟩, hx⟩
    have hx' := congrArg (fun y => y.rightAct σ⁻¹) hx
    refine ⟨σ '' C, ?_, ?_⟩
    · refine ⟨σ * ρ, G.mul_mem hσG hρG, ?_⟩
      rw [hC]
      ext i
      constructor
      · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨k, hk, by simp⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨ρ j, ⟨j, hj, rfl⟩, by simp⟩
    · calc
        x = (x.rightAct σ).rightAct σ⁻¹ := by
          rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
        _ = (incidenceRow C).rightAct σ⁻¹ := hx'
        _ = incidenceRow ((⇑(σ⁻¹)⁻¹) '' C) := incidenceRow_rightAct C σ⁻¹
        _ = incidenceRow (σ '' C) := by simp
  · rintro ⟨C, hC, rfl⟩
    rw [incidenceRow_rightAct]
    refine ⟨(⇑σ⁻¹) '' C, ?_, rfl⟩
    obtain ⟨ρ, hρG, rfl⟩ := hC
    refine ⟨σ⁻¹ * ρ, G.mul_mem (G.inv_mem hσG) hρG, ?_⟩
    ext i
    constructor
    · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨ρ j, ⟨j, hj, rfl⟩, by simp⟩

/-- Incidence rows remember their underlying subsets. -/
theorem incidenceRow_injective : Function.Injective (incidenceRow : Set (Fin n) → BoolSeq n) := by
  intro C D h
  ext i
  rw [← incidenceRow_apply_eq_true_iff, ← incidenceRow_apply_eq_true_iff, h]

/-- A member of the full block-system stabilizer sends inverse images of actual
minimal blocks to actual minimal blocks. -/
theorem inv_image_mem_blockOrbit_of_mem_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ blockSystemStabilizer G himp)
    (C : Set (Fin n)) (hC : C ∈ blockOrbit G (minimalBlock G himp)) :
    (⇑σ⁻¹) '' C ∈ blockOrbit G (minimalBlock G himp) := by
  have hmem : (incidenceRow C).rightAct σ ∈ blockRelation G himp :=
    (hσ (incidenceRow C)).2 ⟨C, hC, rfl⟩
  rw [incidenceRow_rightAct] at hmem
  obtain ⟨D, hD, heq⟩ := hmem
  have hsets : (⇑σ⁻¹) '' C = D := incidenceRow_injective heq
  rwa [hsets]

/-- A member of the full block-system stabilizer also sends direct images of
actual minimal blocks to actual minimal blocks. -/
theorem image_mem_blockOrbit_of_mem_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ blockSystemStabilizer G himp)
    (C : Set (Fin n)) (hC : C ∈ blockOrbit G (minimalBlock G himp)) :
    σ '' C ∈ blockOrbit G (minimalBlock G himp) := by
  have hinv : σ⁻¹ ∈ blockSystemStabilizer G himp :=
    (blockSystemStabilizer G himp).inv_mem hσ
  simpa using inv_image_mem_blockOrbit_of_mem_blockSystemStabilizer
    G himp σ⁻¹ hinv C hC

/-- Acting on a row and directly transporting a block preserve its number of
true endpoints. -/
theorem onesInBlock_rightAct_image
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) (C : Set (Fin n)) :
    onesInBlock (x.rightAct σ) C = onesInBlock x (σ '' C) := by
  classical
  unfold onesInBlock
  apply Set.ncard_congr (fun i _ => σ i)
  · rintro i ⟨hiC, hxi⟩
    exact ⟨⟨i, hiC, rfl⟩, hxi⟩
  · intro i j _ _ hij
    exact σ.injective hij
  · rintro j ⟨⟨i, hiC, rfl⟩, hxi⟩
    exact ⟨i, ⟨hiC, hxi⟩, rfl⟩

/-- The number of blocks in any fixed endpoint-count class is invariant under
`W`, on the original `Fin n`. -/
theorem ncard_blockClass_rightAct_eq
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ blockSystemStabilizer G himp)
    (x : BoolSeq n) (k : Nat) :
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧
      onesInBlock (x.rightAct σ) C = k} =
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧
      onesInBlock x C = k} := by
  classical
  apply Set.ncard_congr (fun C _ => σ '' C)
  · intro C hC
    exact ⟨image_mem_blockOrbit_of_mem_blockSystemStabilizer G himp σ hσ C hC.1,
      (onesInBlock_rightAct_image x σ C).symm.trans hC.2⟩
  · intro C D _ _ hCD
    ext i
    constructor
    · intro hi
      have : σ i ∈ σ '' C := ⟨i, hi, rfl⟩
      rw [hCD] at this
      obtain ⟨j, hj, hji⟩ := this
      exact (σ.injective hji).symm ▸ hj
    · intro hi
      have : σ i ∈ σ '' D := ⟨i, hi, rfl⟩
      rw [← hCD] at this
      obtain ⟨j, hj, hji⟩ := this
      exact (σ.injective hji).symm ▸ hj
  · intro D hD
    let C : Set (Fin n) := (⇑σ⁻¹) '' D
    have hCmem : C ∈ blockOrbit G (minimalBlock G himp) :=
      inv_image_mem_blockOrbit_of_mem_blockSystemStabilizer G himp σ hσ D hD.1
    have himage : σ '' C = D := by
      ext i
      simp [C]
    refine ⟨C, ⟨hCmem, ?_⟩, himage⟩
    rw [onesInBlock_rightAct_image, himage]
    exact hD.2

/-- Every element of the full actual block-system stabilizer preserves every
actual block-count profile. -/
theorem mem_Profile_rightAct_iff_of_mem_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ blockSystemStabilizer G himp)
    (x : BoolSeq n) (a b c : Nat) :
    x.rightAct σ ∈ Profile G himp a b c ↔ x ∈ Profile G himp a b c := by
  rw [mem_Profile_iff, mem_Profile_iff]
  rw [ncard_blockClass_rightAct_eq G himp σ hσ x 0,
    ncard_blockClass_rightAct_eq G himp σ hσ x 1,
    ncard_blockClass_rightAct_eq G himp σ hσ x 2]

/-! ## A concrete finite profile index -/

/-- All bounded triples of actual block counts.  The bounds make this a concrete
finite type rather than an unrestricted copy of `Nat³`. -/
abbrev ProfileIndex (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) :=
  Fin (blockCount G himp + 1) ×
    Fin (blockCount G himp + 1) × Fin (blockCount G himp + 1)

/-- The profile relation selected by a bounded profile index. -/
def indexedProfile (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (t : ProfileIndex G himp) : Set (BoolSeq n) :=
  Profile G himp t.1 t.2.1 t.2.2

private theorem profileCount_le_blockCount
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (x : BoolSeq n) (k : Nat) :
    Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧
      onesInBlock x C = k} ≤ blockCount G himp := by
  classical
  rw [← card_filter_onesInBlock G himp x k]
  exact (Finset.card_filter_le _ _).trans_eq rfl

/-- The canonical bounded index of the actual profile of a Boolean row. -/
noncomputable def profileIndexOfRow
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (x : BoolSeq n) : ProfileIndex G himp :=
  (⟨Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 0},
      Nat.lt_succ_iff.mpr (profileCount_le_blockCount G himp x 0)⟩,
   ⟨Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 1},
      Nat.lt_succ_iff.mpr (profileCount_le_blockCount G himp x 1)⟩,
   ⟨Set.ncard {C | C ∈ blockOrbit G (minimalBlock G himp) ∧ onesInBlock x C = 2},
      Nat.lt_succ_iff.mpr (profileCount_le_blockCount G himp x 2)⟩)

/-- Every row belongs to the profile selected by its canonical finite index. -/
theorem mem_indexedProfile_profileIndexOfRow
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (x : BoolSeq n) :
    x ∈ indexedProfile G himp (profileIndexOfRow G himp x) := by
  exact ⟨rfl, rfl, rfl⟩

/-- `W` preserves membership in every finitely indexed profile. -/
theorem mem_indexedProfile_rightAct_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ blockSystemStabilizer G himp)
    (t : ProfileIndex G himp) (x : BoolSeq n) :
    x.rightAct σ ∈ indexedProfile G himp t ↔ x ∈ indexedProfile G himp t :=
  mem_Profile_rightAct_iff_of_mem_blockSystemStabilizer G himp σ hσ x _ _ _

/-! ## Concrete profile channels -/

/-- Restrict an exact base table to one actual profile, using the equivariant
all-zero row away from that profile. -/
noncomputable def profileChannel
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (t : ProfileIndex G himp) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ indexedProfile G himp t then base x else BoolSeq.zero

/-- Inside `W`, preserving every concrete profile channel forces preservation
of the original exact base table. -/
theorem mem_Sym_base_of_mem_Sym_profileChannels
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n))
    (hσW : σ ∈ blockSystemStabilizer G himp)
    (hchannels : ∀ t : ProfileIndex G himp,
      σ ∈ Sym (profileChannel G himp base t)) :
    σ ∈ Sym base := by
  intro x
  let t := profileIndexOfRow G himp x
  have hx : x ∈ indexedProfile G himp t :=
    mem_indexedProfile_profileIndexOfRow G himp x
  have hxσ : x.rightAct σ ∈ indexedProfile G himp t :=
    (mem_indexedProfile_rightAct_iff G himp σ hσW t x).2 hx
  have h := hchannels t x
  simpa [profileChannel, hx, hxσ] using h

/-- Conversely, a symmetry of the base which lies in `W` preserves every
concrete profile channel. -/
theorem mem_Sym_profileChannel_of_mem_Sym_base
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n))
    (hσW : σ ∈ blockSystemStabilizer G himp) (hσbase : σ ∈ Sym base)
    (t : ProfileIndex G himp) :
    σ ∈ Sym (profileChannel G himp base t) := by
  intro x
  have hmem := mem_indexedProfile_rightAct_iff G himp σ hσW t x
  by_cases hx : x ∈ indexedProfile G himp t
  · have hxσ := hmem.2 hx
    simp [profileChannel, hx, hxσ, hσbase x]
  · have hxσ : x.rightAct σ ∉ indexedProfile G himp t := fun h => hx (hmem.1 h)
    simp only [profileChannel, if_neg hxσ, if_neg hx]
    funext i
    rfl

/-- If the base has exact symmetry `G`, then, among permutations in `W`, the
full finite family of actual profile channels recovers exactly `G`. -/
theorem all_profileChannels_recover_inside_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (σ : Equiv.Perm (Fin n)) (hσW : σ ∈ blockSystemStabilizer G himp) :
    (∀ t : ProfileIndex G himp, σ ∈ Sym (profileChannel G himp base t)) ↔
      σ ∈ G := by
  constructor
  · intro h
    rw [← hexact]
    exact mem_Sym_base_of_mem_Sym_profileChannels G himp base σ hσW h
  · intro hσG t
    apply mem_Sym_profileChannel_of_mem_Sym_base G himp base σ hσW
    rw [hexact]
    exact hσG

end BooleanQ2.DanusTransitive

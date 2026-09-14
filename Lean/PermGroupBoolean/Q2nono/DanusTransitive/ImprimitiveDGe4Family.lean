import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4Recognition
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Greedy

/-!
# Finite actual profile families in the `d ≥ 4` imprimitive branch

This file records two pieces which are independent of the two-point decoder.
First, the degree is exactly `d` times the number of actual minimal blocks, and
hence the Helfgott--Babai chain budget is `2*d*s-3`.  Second, it packages the
concrete sparse `(s-b,b,0)` fibres of `Profile` as a finite family of actual
Boolean relations.  These are genuine subsets of `BoolSeq n` and are preserved
by the full actual block-system stabilizer; no packet or replacement action is
used.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open BooleanQ2.DanusIntransitive

variable {n d : Nat}

noncomputable local instance dGe4BlockSystemStabilizerFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (blockSystemStabilizer G himp) := Fintype.ofFinite _

/-- If every actual minimal block has cardinality `d`, the original degree is
`d` times the number of blocks. -/
theorem ground_card_eq_mul_blockCount
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) :
    n = d * blockCount G himp := by
  classical
  have hcard := Fintype.card_congr (finEquivSigmaMinimalBlock G himp)
  rw [Fintype.card_fin, Fintype.card_sigma] at hcard
  have hblock : ∀ C : MinimalBlockIndex G himp, Fintype.card C.1 = d := by
    intro C
    simpa using Fintype.card_congr (dGe4EndpointEquiv G himp hd C)
  simp_rw [hblock] at hcard
  simpa [blockCount, Nat.mul_comm] using hcard

set_option maxHeartbeats 0 in
/-- The ambient symmetric-group estimate gives the honest chain budget used by
all finite actual profile-channel families in degree `d*s`. -/
theorem blockSystemStabilizer_chainLength_le_two_mul_d_mul_blockCount_sub_three
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤
      2 * d * blockCount G himp - 3 := by
  classical
  have hground := ground_card_eq_mul_blockCount G himp hd
  have hsne : Nonempty (MinimalBlockIndex G himp) :=
    ⟨⟨minimalBlock G himp, ⟨1, G.one_mem, by simp⟩⟩⟩
  have hspos : 0 < blockCount G himp := by
    unfold blockCount
    exact Fintype.card_pos_iff.mpr hsne
  have hn : 2 ≤ n := by
    rw [hground]
    exact (show 2 ≤ d by omega).trans (Nat.le_mul_of_pos_right d hspos)
  calc
    subgroupChainLength (blockSystemStabilizer G himp) ≤
        subgroupChainLength (Equiv.Perm (Fin n)) :=
      subgroupChainLength_mono_injective
        (Subgroup.subtype (blockSystemStabilizer G himp))
        (Subgroup.subtype_injective (blockSystemStabilizer G himp))
    _ ≤ 2 * n - 3 := subgroupChainLength_perm_fin_le_of_HB HB n hn
    _ = 2 * d * blockCount G himp - 3 := by
      have hmul : 2 * n = 2 * d * blockCount G himp := by
        calc
          2 * n = 2 * (d * blockCount G himp) := congrArg (fun z => 2 * z) hground
          _ = 2 * d * blockCount G himp := by ac_rfl
      exact congrArg (fun z : Nat => z - 3) hmul

/-- Sparse profile parameters.  The endpoint count `b` is positive and leaves
at least one empty block. -/
def DGe4SparseProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :=
  {b : Fin (blockCount G himp + 1) // 0 < (b : Nat) ∧ (b : Nat) < blockCount G himp}

noncomputable instance dGe4SparseProfileIndexFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (DGe4SparseProfileIndex G himp) := by
  classical
  unfold DGe4SparseProfileIndex
  exact Fintype.ofInjective Subtype.val Subtype.val_injective

/-- The bounded concrete profile index `(s-b,b,0)`. -/
noncomputable def dGe4SparseProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (b : DGe4SparseProfileIndex G himp) : ProfileIndex G himp :=
  (⟨blockCount G himp - b.1, by omega⟩, b.1, ⟨0, by omega⟩)

/-- The corresponding actual Boolean relation on the original ground set. -/
def DGe4SparseProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (b : DGe4SparseProfileIndex G himp) : Set (BoolSeq n) :=
  indexedProfile G himp (dGe4SparseProfileIndex G himp b)

/-- Distinct sparse parameters give distinct bounded profile indices. -/
theorem dGe4SparseProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Function.Injective (dGe4SparseProfileIndex G himp) := by
  intro b c h
  apply Subtype.ext
  have hbc := congrArg (fun t : ProfileIndex G himp => t.2.1.1) h
  apply Fin.ext
  exact hbc

/-- Every sparse actual profile is invariant under the full actual block-system
stabilizer. -/
theorem mem_DGe4SparseProfile_rightAct_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ blockSystemStabilizer G himp)
    (b : DGe4SparseProfileIndex G himp) (x : BoolSeq n) :
    x.rightAct σ ∈ DGe4SparseProfile G himp b ↔
      x ∈ DGe4SparseProfile G himp b :=
  mem_indexedProfile_rightAct_iff G himp σ hσ
    (dGe4SparseProfileIndex G himp b) x

/-- Exact number of sparse parameters: one for every `b=1,...,s-1`. -/
private noncomputable def dGe4SparseProfileIndexEquivFin
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    DGe4SparseProfileIndex G himp ≃ Fin (blockCount G himp - 1) where
  toFun b := ⟨b.1.1 - 1, by
    have hb := b.2
    omega⟩
  invFun k := by
    have hsne : Nonempty (MinimalBlockIndex G himp) :=
      ⟨⟨minimalBlock G himp, ⟨1, G.one_mem, by simp⟩⟩⟩
    have hspos : 0 < blockCount G himp := by
      unfold blockCount
      exact Fintype.card_pos_iff.mpr hsne
    have hk := k.isLt
    have hk_le : k.1 + 1 ≤ blockCount G himp - 1 := Nat.succ_le_iff.mpr hk
    have hpred : blockCount G himp - 1 < blockCount G himp :=
      Nat.sub_lt hspos (by decide)
    have hks : k.1 + 1 < blockCount G himp := hk_le.trans_lt hpred
    exact ⟨⟨k.1 + 1, hks.trans (Nat.lt_succ_self _)⟩,
      Nat.zero_lt_succ _, hks⟩
  left_inv b := by
    apply Subtype.ext
    apply Fin.ext
    dsimp
    have hb := b.2
    omega
  right_inv k := by
    apply Fin.ext
    simp

theorem card_DGe4SparseProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype.card (DGe4SparseProfileIndex G himp) = blockCount G himp - 1 := by
  classical
  rw [Fintype.card_congr (dGe4SparseProfileIndexEquivFin G himp),
    Fintype.card_fin]

end BooleanQ2.DanusTransitive

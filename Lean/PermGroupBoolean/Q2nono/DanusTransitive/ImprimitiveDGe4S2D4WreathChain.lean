import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4Channels

set_option maxHeartbeats 800000

/-! # The faithful `S₄ wr S₂` chain bound for two four-point blocks -/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BooleanQ2.DanusIntransitive

variable {n : Nat}

noncomputable local instance finiteSubgroupFintype
    {A : Type*} [Group A] [Finite A] (K : Subgroup A) : Fintype K :=
  Fintype.ofFinite K

section HomChain

variable {A Q : Type*} [Group A] [Fintype A] [Group Q] [Fintype Q]

private def homChainImage (f : A →* Q) (K : Subgroup A) : Subgroup Q := K.map f

private def homChainKernel (f : A →* Q) (K : Subgroup A) : Subgroup (MonoidHom.ker f) :=
  K.comap (Subgroup.subtype (MonoidHom.ker f))

private theorem subgroup_eq_of_le_of_hom_image_eq_of_kernel_eq
    (f : A →* Q) {K L : Subgroup A} (hKL : K ≤ L)
    (hi : homChainImage f K = homChainImage f L)
    (hk : homChainKernel f K = homChainKernel f L) : K = L := by
  apply le_antisymm hKL
  intro x hxL
  have hfxL : f x ∈ homChainImage f L := ⟨x, hxL, rfl⟩
  have hfxK : f x ∈ homChainImage f K := hi ▸ hfxL
  obtain ⟨y, hyK, hyfx⟩ := hfxK
  have hker : y⁻¹ * x ∈ MonoidHom.ker f := by
    rw [MonoidHom.mem_ker]
    simp [hyfx]
  let z : MonoidHom.ker f := ⟨y⁻¹ * x, hker⟩
  have hzL : z ∈ homChainKernel f L := by
    exact L.mul_mem (L.inv_mem (hKL hyK)) hxL
  have hzK : z ∈ homChainKernel f K := hk ▸ hzL
  have hzK' : y⁻¹ * x ∈ K := hzK
  have := K.mul_mem hyK hzK'
  simpa using this

private theorem hom_image_lt_or_kernel_lt_of_lt
    (f : A →* Q) {K L : Subgroup A} (hKL : K < L) :
    homChainImage f K < homChainImage f L ∨
      homChainKernel f K < homChainKernel f L := by
  have hi_le : homChainImage f K ≤ homChainImage f L := Subgroup.map_mono hKL.le
  have hk_le : homChainKernel f K ≤ homChainKernel f L := Subgroup.comap_mono hKL.le
  by_cases hi : homChainImage f K = homChainImage f L
  · right
    exact lt_of_le_of_ne hk_le fun hk =>
      hKL.ne (subgroup_eq_of_le_of_hom_image_eq_of_kernel_eq f hKL.le hi hk)
  · left
    exact lt_of_le_of_ne hi_le hi

/-- Kernel and target detect every strict step in a subgroup chain. -/
theorem subgroupChainLength_le_kernel_add_target (f : A →* Q) :
    subgroupChainLength A ≤
      subgroupChainLength (MonoidHom.ker f) + subgroupChainLength Q := by
  letI : Fintype (MonoidHom.ker f) := Fintype.ofFinite _
  letI instSubA (K : Subgroup A) : Fintype K := Fintype.ofFinite _
  letI instSubQ (K : Subgroup Q) : Fintype K := Fintype.ofFinite _
  letI instSubKer (K : Subgroup (MonoidHom.ker f)) : Fintype K := Fintype.ofFinite _
  let k := subgroupChainLength A
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength A
  let r : Fin (k + 1) → Nat := fun i =>
    subgroupChainLength (homChainKernel f (C i)) +
      subgroupChainLength (homChainImage f (C i))
  have hrstep : ∀ i : Fin k, r i.castSucc < r i.succ := by
    intro i
    rcases hom_image_lt_or_kernel_lt_of_lt f (hC i) with hi | hk
    · exact Nat.add_lt_add_of_le_of_lt
        (subgroupChainLength_mono_injective
          (Subgroup.inclusion (Subgroup.comap_mono (hC i).le))
          (Subgroup.inclusion_injective _))
        (subgroupChainLength_lt_of_lt _ _ hi)
    · exact Nat.add_lt_add_of_lt_of_le
        (subgroupChainLength_lt_of_lt _ _ hk)
        (subgroupChainLength_mono_injective
          (Subgroup.inclusion (Subgroup.map_mono (hC i).le))
          (Subgroup.inclusion_injective _))
  have hr : StrictMono r := Fin.strictMono_iff_lt_succ.mpr hrstep
  let B := subgroupChainLength (MonoidHom.ker f) + subgroupChainLength Q
  have hrB : ∀ i, r i ≤ B := by
    intro i
    exact Nat.add_le_add
      (subgroupChainLength_mono_injective
        (Subgroup.subtype (homChainKernel f (C i)))
        (Subgroup.subtype_injective _))
      (subgroupChainLength_mono_injective
        (Subgroup.subtype (homChainImage f (C i)))
        (Subgroup.subtype_injective _))
  let e : Fin (k + 1) → Fin (B + 1) := fun i => ⟨r i, Nat.lt_succ_of_le (hrB i)⟩
  have he : Function.Injective e := fun i j hij => hr.injective (Fin.mk.inj hij)
  have hc := Fintype.card_le_of_injective e he
  simpa [k, B] using hc

end HomChain

/-- The actual action of `W` on its actual minimal blocks. -/
def dGe4BlockActionHom
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    blockSystemStabilizer G himp →* Equiv.Perm (MinimalBlockIndex G himp) where
  toFun τ := {
    toFun := fun C => ⟨τ.1 '' C.1,
      image_mem_blockOrbit_of_mem_blockSystemStabilizer G himp τ.1 τ.2 C.1 C.2⟩
    invFun := fun C => ⟨(τ.1⁻¹ : Equiv.Perm (Fin n)) '' C.1,
      image_mem_blockOrbit_of_mem_blockSystemStabilizer G himp τ.1⁻¹
        ((blockSystemStabilizer G himp).inv_mem τ.2) C.1 C.2⟩
    left_inv := by intro C; apply Subtype.ext; ext x; simp
    right_inv := by intro C; apply Subtype.ext; ext x; simp }
  map_one' := by apply Equiv.ext; intro C; apply Subtype.ext; simp
  map_mul' τ σ := by
    apply Equiv.ext
    intro C
    apply Subtype.ext
    change (⇑(τ.1 * σ.1) : Fin n → Fin n) '' C.1 =
      (τ.1 : Fin n → Fin n) '' ((σ.1 : Fin n → Fin n) '' C.1)
    rw [Set.image_image]
    rfl

/-- Restrict a block-kernel permutation to each actual block. -/
def dGe4BlockKernelRestrictionHom
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    MonoidHom.ker (dGe4BlockActionHom G himp) →*
      ((C : MinimalBlockIndex G himp) → Equiv.Perm C.1) where
  toFun τ C := Equiv.Perm.subtypePerm τ.1.1 (fun i => by
    have hact := DFunLike.congr_fun (MonoidHom.mem_ker.mp τ.2) C
    have hset : τ.1.1 '' C.1 = C.1 := congrArg Subtype.val hact
    constructor
    · intro hi
      have himg : τ.1.1 i ∈ τ.1.1 '' C.1 := by rwa [hset]
      obtain ⟨j, hj, hji⟩ := himg
      exact (τ.1.1.injective hji).symm ▸ hj
    · intro hi
      rw [← hset]
      exact ⟨i, hi, rfl⟩)
  map_one' := by funext C; apply Equiv.ext; intro x; rfl
  map_mul' τ σ := by funext C; apply Equiv.ext; intro x; rfl

/-- The two-coordinate restriction of the block-action kernel is faithful. -/
theorem dGe4BlockKernelRestrictionHom_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Function.Injective (dGe4BlockKernelRestrictionHom G himp) := by
  intro τ σ h
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  let C := minimalBlockOf G himp i
  let x : C.1 := ⟨i, mem_minimalBlockOf G himp i⟩
  have hC := congrFun h C
  have hx := DFunLike.congr_fun hC x
  exact congrArg Subtype.val hx

/-- A strict subgroup chain doubles cardinality at each step. -/
theorem two_pow_subgroupChainLength_le_card (A : Type*) [Group A] [Fintype A] :
    2 ^ subgroupChainLength A ≤ Fintype.card A := by
  letI instSub (K : Subgroup A) : Fintype K := Fintype.ofFinite _
  let k := subgroupChainLength A
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength A
  have hstep : ∀ i : Fin k, 2 * Fintype.card (C i.castSucc) ≤ Fintype.card (C i.succ) := by
    intro i
    have hdvd : Fintype.card (C i.castSucc) ∣ Fintype.card (C i.succ) := by
      simpa only [Nat.card_eq_fintype_card] using
        Subgroup.card_dvd_of_le (hC i).le
    obtain ⟨q, hq⟩ := hdvd
    have hcard (K : Subgroup A) : Fintype.card K = K.carrier.ncard := by
      exact ((Set.ncard_eq_toFinset_card K.carrier).trans
        (Set.toFinset_card K.carrier)).symm
    have hlt : Fintype.card (C i.castSucc) < Fintype.card (C i.succ) := by
      rw [hcard, hcard]
      exact Set.ncard_lt_ncard (hC i)
    have hpos : 0 < Fintype.card (C i.castSucc) := Fintype.card_pos
    have hq0 : q ≠ 0 := by
      intro hzero
      rw [hzero] at hq
      simp at hq
    have hq1 : q ≠ 1 := by
      intro hone
      rw [hone, Nat.mul_one] at hq
      omega
    have hq2 : 2 ≤ q := by omega
    rw [hq]
    simpa [Nat.mul_comm] using
      Nat.mul_le_mul_left (Fintype.card (C i.castSucc)) hq2
  have hind : ∀ j : Nat, (hj : j ≤ k) →
      2 ^ j * Fintype.card (C ⟨0, Nat.zero_lt_succ k⟩) ≤
        Fintype.card (C ⟨j, Nat.lt_succ_iff.mpr hj⟩) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjk : j < k := Nat.lt_of_succ_le hj
      let i : Fin k := ⟨j, hjk⟩
      have hs := hstep i
      have hi := ih (Nat.le_of_lt hjk)
      have hidx0 : i.castSucc = ⟨j, Nat.lt_succ_iff.mpr (Nat.le_of_lt hjk)⟩ := Fin.ext rfl
      have hidx1 : i.succ = ⟨j + 1, Nat.lt_succ_iff.mpr hj⟩ := Fin.ext rfl
      rw [hidx0, hidx1] at hs
      rw [pow_succ]
      nlinarith
  have hfirst : 0 < Fintype.card (C ⟨0, Nat.zero_lt_succ k⟩) := Fintype.card_pos
  have hk := hind k le_rfl
  have hlast : Fintype.card (C ⟨k, Nat.lt_succ_self k⟩) ≤ Fintype.card A :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have : 2 ^ k ≤ Fintype.card (C ⟨k, Nat.lt_succ_self k⟩) := by nlinarith
  exact this.trans hlast

/-- No subgroup enumeration: strict divisibility chains in a group of order
`4! = 24` have at most four steps. -/
theorem subgroupChainLength_perm_fin_four_le_four :
    subgroupChainLength (Equiv.Perm (Fin 4)) ≤ 4 := by
  have hp := two_pow_subgroupChainLength_le_card (Equiv.Perm (Fin 4))
  rw [Fintype.card_perm] at hp
  norm_num at hp ⊢
  exact (Nat.pow_le_iff_le_log (by omega) (by omega)).mp hp

theorem subgroupChainLength_perm_fin_two_le_one :
    subgroupChainLength (Equiv.Perm (Fin 2)) ≤ 1 := by
  have hp := two_pow_subgroupChainLength_le_card (Equiv.Perm (Fin 2))
  rw [Fintype.card_perm] at hp
  norm_num at hp ⊢
  exact (Nat.pow_le_iff_le_log (by omega) (by omega)).mp hp

/-- Number the two actual blocks. -/
noncomputable def dGe4TwoBlockEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs2 : blockCount G himp = 2) : MinimalBlockIndex G himp ≃ Fin 2 :=
  Fintype.equivFinOfCardEq hs2

/-- Number the four actual points of an actual block. -/
noncomputable def dGe4FourPointEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4) (C : MinimalBlockIndex G himp) :
    C.1 ≃ Fin 4 := by
  classical
  letI : Fintype C.1 := Fintype.ofFinite _
  apply Fintype.equivFinOfCardEq
  calc
    Fintype.card C.1 = C.1.toFinset.card := (Set.toFinset_card C.1).symm
    _ = C.1.ncard := (Set.ncard_eq_toFinset_card C.1).symm
    _ = 4 := minimalBlockIndex_ncard_eq_d G himp hd4 C

/-- The kernel restriction in two uniformly numbered `S₄` coordinates. -/
noncomputable def dGe4NormalizedKernelRestrictionHom
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4) (hs2 : blockCount G himp = 2) :
    MonoidHom.ker (dGe4BlockActionHom G himp) →*
      (Fin 2 → Equiv.Perm (Fin 4)) where
  toFun τ j :=
    let C := (dGe4TwoBlockEquiv G himp hs2).symm j
    permCongrHom (dGe4FourPointEquiv G himp hd4 C)
      (dGe4BlockKernelRestrictionHom G himp τ C)
  map_one' := by
    funext j
    exact (permCongrHom
      (dGe4FourPointEquiv G himp hd4 ((dGe4TwoBlockEquiv G himp hs2).symm j))).map_one
  map_mul' τ σ := by
    funext j
    dsimp
    change (permCongrHom
      (dGe4FourPointEquiv G himp hd4 ((dGe4TwoBlockEquiv G himp hs2).symm j)))
        ((dGe4BlockKernelRestrictionHom G himp τ
          ((dGe4TwoBlockEquiv G himp hs2).symm j)) *
         (dGe4BlockKernelRestrictionHom G himp σ
          ((dGe4TwoBlockEquiv G himp hs2).symm j))) = _
    exact (permCongrHom
      (dGe4FourPointEquiv G himp hd4 ((dGe4TwoBlockEquiv G himp hs2).symm j))).map_mul _ _

 theorem dGe4NormalizedKernelRestrictionHom_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4) (hs2 : blockCount G himp = 2) :
    Function.Injective (dGe4NormalizedKernelRestrictionHom G himp hd4 hs2) := by
  intro τ σ h
  apply dGe4BlockKernelRestrictionHom_injective G himp
  funext C
  let e := dGe4TwoBlockEquiv G himp hs2
  let C' := e.symm (e C)
  have hj := congrFun h (e C)
  change (permCongrHom (dGe4FourPointEquiv G himp hd4 C'))
      (dGe4BlockKernelRestrictionHom G himp τ C') =
    (permCongrHom (dGe4FourPointEquiv G himp hd4 C'))
      (dGe4BlockKernelRestrictionHom G himp σ C') at hj
  have hC' : C' = C := e.symm_apply_apply C
  rw [hC'] at hj
  exact permCongrHom_injective (dGe4FourPointEquiv G himp hd4 C) hj

/-- The actual block kernel embeds in the two actual `S₄` coordinates. -/
theorem dGe4BlockKernel_chainLength_le_eight
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4) (hs2 : blockCount G himp = 2) :
    subgroupChainLength (MonoidHom.ker (dGe4BlockActionHom G himp)) ≤ 8 := by
  classical
  letI : Fintype (MonoidHom.ker (dGe4BlockActionHom G himp)) := Fintype.ofFinite _
  calc
    subgroupChainLength (MonoidHom.ker (dGe4BlockActionHom G himp)) ≤
        subgroupChainLength (Fin 2 → Equiv.Perm (Fin 4)) :=
      subgroupChainLength_mono_injective
        (dGe4NormalizedKernelRestrictionHom G himp hd4 hs2)
        (dGe4NormalizedKernelRestrictionHom_injective G himp hd4 hs2)
    _ ≤ ∑ _j : Fin 2, subgroupChainLength (Equiv.Perm (Fin 4)) :=
      subgroupChainLength_piFin_le 2 (fun _ => Equiv.Perm (Fin 4))
    _ ≤ 8 := by
      simpa [two_mul] using Nat.add_le_add subgroupChainLength_perm_fin_four_le_four
        subgroupChainLength_perm_fin_four_le_four

/-- The real `S₄ wr S₂` bound: kernel at most eight, block quotient at most one. -/
theorem blockSystemStabilizer_chainLength_le_nine_s2d4
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4) (hs2 : blockCount G himp = 2) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤ 9 := by
  classical
  letI : Fintype (blockSystemStabilizer G himp) := Fintype.ofFinite _
  letI : Fintype (MonoidHom.ker (dGe4BlockActionHom G himp)) := Fintype.ofFinite _
  refine (subgroupChainLength_le_kernel_add_target (dGe4BlockActionHom G himp)).trans ?_
  have hker := dGe4BlockKernel_chainLength_le_eight G himp hd4 hs2
  have htarget : subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤ 1 := by
    refine (subgroupChainLength_perm_le_fin (MinimalBlockIndex G himp)).trans ?_
    rw [show Fintype.card (MinimalBlockIndex G himp) = 2 from hs2]
    exact subgroupChainLength_perm_fin_two_le_one
  omega

/-- Combining the faithful wreath bound with the two genuine bottom steps gives
at most seven selected channels. -/
theorem exists_selected_dGe4ProfileChannels_card_le_seven_s2d4
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd4 : (minimalBlock G himp).ncard = 4) (hs2 : blockCount G himp = 2)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (DGe4ProfileIndex G himp 4), S.card ≤ 7 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp 4 base t)) → τ ∈ G := by
  obtain ⟨S, hS, hr⟩ :=
    exists_selected_dGe4ProfileChannels_card_add_two_le_chainLength
      G himp 4 hd4 (by omega) base hexact
  have hW := blockSystemStabilizer_chainLength_le_nine_s2d4 G himp hd4 hs2
  exact ⟨S, by omega, hr⟩

end BooleanQ2.DanusTransitive

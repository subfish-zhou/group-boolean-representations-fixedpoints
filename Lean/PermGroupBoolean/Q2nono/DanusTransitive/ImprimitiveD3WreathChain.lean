import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3DifferentCount
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Final

/-!
# Faithful wreath coordinates for the three-point block stabilizer

The maps in this file are the actual actions of `blockSystemStabilizer` on the
actual minimal blocks and, in the kernel, on every actual block.  In particular
no abstract wreath-product packet is assumed.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusIntransitive

noncomputable local instance subgroupElementFintypeWreath
    (G : Type*) [Group G] [Fintype G] (K : Subgroup G) : Fintype K :=
  Fintype.ofFinite K

/-- Intersect a subgroup with the kernel of a homomorphism. -/
def subgroupKerPart {A B : Type*} [Group A] [Group B]
    (f : A →* B) (C : Subgroup A) : Subgroup A := C ⊓ f.ker

private theorem subgroup_eq_of_le_of_map_eq_of_kerPart_eq
    {A B : Type*} [Group A] [Group B] (f : A →* B)
    {C D : Subgroup A} (hCD : C ≤ D) (hm : C.map f = D.map f)
    (hk : subgroupKerPart f C = subgroupKerPart f D) : C = D := by
  apply le_antisymm hCD
  intro x hxD
  have hfx : f x ∈ D.map f := ⟨x, hxD, rfl⟩
  rw [← hm] at hfx
  obtain ⟨y, hyC, hy⟩ := hfx
  have hzD : y⁻¹ * x ∈ D := D.mul_mem (D.inv_mem (hCD hyC)) hxD
  have hzker : y⁻¹ * x ∈ f.ker := by
    change f (y⁻¹ * x) = 1
    simp [hy]
  have hzC : y⁻¹ * x ∈ C := by
    have : y⁻¹ * x ∈ subgroupKerPart f D := ⟨hzD, hzker⟩
    rw [← hk] at this
    exact this.1
  have hmemb := C.mul_mem hyC hzC
  simpa using hmemb

private theorem map_lt_or_kerPart_lt_of_lt
    {A B : Type*} [Group A] [Group B] (f : A →* B)
    {C D : Subgroup A} (hCD : C < D) :
    C.map f < D.map f ∨ subgroupKerPart f C < subgroupKerPart f D := by
  have hmle : C.map f ≤ D.map f := Subgroup.map_mono hCD.le
  have hkle : subgroupKerPart f C ≤ subgroupKerPart f D :=
    inf_le_inf_right _ hCD.le
  by_cases hm : C.map f = D.map f
  · right
    exact lt_of_le_of_ne hkle (fun hk => hCD.ne
      (subgroup_eq_of_le_of_map_eq_of_kerPart_eq f hCD.le hm hk))
  · exact Or.inl (lt_of_le_of_ne hmle hm)

/-- The concrete chain length of a finite group is bounded by the chain lengths
of the kernel and target of any homomorphism. -/
theorem subgroupChainLength_le_ker_add_target
    {A B : Type*} [Group A] [Fintype A] [Group B] [Fintype B]
    (f : A →* B) :
    subgroupChainLength A ≤ subgroupChainLength f.ker + subgroupChainLength B := by
  let k := subgroupChainLength A
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength A
  let r : Fin (k + 1) → Nat := fun i =>
    subgroupChainLength (subgroupKerPart f (C i)) +
      subgroupChainLength ((C i).map f)
  have hrstep : ∀ i : Fin k, r i.castSucc < r i.succ := by
    intro i
    rcases map_lt_or_kerPart_lt_of_lt f (hC i) with hm | hk
    · exact Nat.add_lt_add_of_le_of_lt
        (subgroupChainLength_mono_injective
          (Subgroup.inclusion (inf_le_inf_right f.ker (hC i).le))
          (Subgroup.inclusion_injective _))
        (subgroupChainLength_lt_of_lt _ _ hm)
    · exact Nat.add_lt_add_of_lt_of_le
        (subgroupChainLength_lt_of_lt _ _ hk)
        (subgroupChainLength_mono_injective
          (Subgroup.inclusion (Subgroup.map_mono (hC i).le))
          (Subgroup.inclusion_injective _))
  have hr : StrictMono r := Fin.strictMono_iff_lt_succ.mpr hrstep
  let M := subgroupChainLength f.ker + subgroupChainLength B
  have hrM : ∀ i, r i ≤ M := by
    intro i
    exact Nat.add_le_add
      (subgroupChainLength_mono_injective
        (Subgroup.inclusion (show subgroupKerPart f (C i) ≤ f.ker from inf_le_right))
        (Subgroup.inclusion_injective _))
      (subgroupChainLength_mono_injective
        (Subgroup.subtype ((C i).map f)) (Subgroup.subtype_injective _))
  let e : Fin (k + 1) → Fin (M + 1) :=
    fun i => ⟨r i, Nat.lt_succ_of_le (hrM i)⟩
  have he : Function.Injective e := fun i j hij => hr.injective (Fin.mk.inj hij)
  have hc := Fintype.card_le_of_injective e he
  simpa [k, M] using hc

private theorem card_lt_of_subgroup_lt {A : Type*} [Group A] [Fintype A]
    (C D : Subgroup A) (h : C < D) : Fintype.card C < Fintype.card D := by
  let f : C → D := fun x => ⟨x.1, h.le x.2⟩
  apply Fintype.card_lt_of_injective_not_surjective f
  · intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : D => (z : A)) hxy
  · obtain ⟨x, hxD, hxC⟩ := SetLike.exists_of_lt h
    intro hs
    obtain ⟨y, hy⟩ := hs ⟨x, hxD⟩
    apply hxC
    have hv : (y : A) = x := congrArg Subtype.val hy
    rw [← hv]
    exact y.2

/-- A strict inclusion of finite subgroups at least doubles cardinality. -/
private theorem two_mul_card_le_of_subgroup_lt {A : Type*} [Group A] [Fintype A]
    (C D : Subgroup A) (h : C < D) :
    2 * Fintype.card C ≤ Fintype.card D := by
  have hdvd : Fintype.card C ∣ Fintype.card D := by
    simpa using Subgroup.card_dvd_of_le h.le
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < Fintype.card C := Fintype.card_pos
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp at hk
    exact (card_lt_of_subgroup_lt C D h).ne hk.symm
  have hk2 : 2 ≤ k := by omega
  calc
    2 * Fintype.card C ≤ k * Fintype.card C := Nat.mul_le_mul_right _ hk2
    _ = Fintype.card D := by simpa [Nat.mul_comm] using hk.symm

/-- The symmetric group on three letters has exactly enough room for two strict
subgroup inclusions.  This proof uses subgroup cardinal divisibility, not a
truth-table computation. -/
theorem subgroupChainLength_perm_fin3_le_two :
    subgroupChainLength (Equiv.Perm (Fin 3)) ≤ 2 := by
  by_contra h
  have hk : 3 ≤ subgroupChainLength (Equiv.Perm (Fin 3)) := by omega
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength (Equiv.Perm (Fin 3))
  let D : Fin 4 → Subgroup (Equiv.Perm (Fin 3)) := fun i => C ⟨i, by omega⟩
  have hD01 : D 0 < D 1 := hC ⟨0, by omega⟩
  have hD12 : D 1 < D 2 := hC ⟨1, by omega⟩
  have hD23 : D 2 < D 3 := hC ⟨2, by omega⟩
  let c0 := Fintype.card (D 0)
  let c1 := Fintype.card (D 1)
  let c2 := Fintype.card (D 2)
  let c3 := Fintype.card (D 3)
  have h01 : c0 < c1 := card_lt_of_subgroup_lt _ _ hD01
  have h12 : c1 < c2 := card_lt_of_subgroup_lt _ _ hD12
  have h23 : c2 < c3 := card_lt_of_subgroup_lt _ _ hD23
  have hc0 : 0 < c0 := Fintype.card_pos
  have hc3le : c3 ≤ 6 := by
    have := Fintype.card_le_of_injective (fun x : D 3 => x.1) Subtype.val_injective
    simpa [Fintype.card_perm] using this
  have hc2dvd6 : c2 ∣ 6 := by
    simpa [c2, Fintype.card_perm] using Subgroup.card_subgroup_dvd_card (D 2)
  have hc1dvd2 : c1 ∣ c2 := by
    simpa [c1, c2] using Subgroup.card_dvd_of_le hD12.le
  have hc2range : c2 = 3 ∨ c2 = 4 ∨ c2 = 5 ∨ c2 = 6 := by omega
  rcases hc2range with h3 | h4 | h5 | h6
  · have hc1 : c1 = 2 := by omega
    rw [hc1, h3] at hc1dvd2
    norm_num at hc1dvd2
  · rw [h4] at hc2dvd6
    norm_num at hc2dvd6
  · rw [h5] at hc2dvd6
    norm_num at hc2dvd6
  · omega

/-- The symmetric group on two letters has a single strict subgroup step. -/
theorem subgroupChainLength_perm_fin2_le_one :
    subgroupChainLength (Equiv.Perm (Fin 2)) ≤ 1 := by
  by_contra h
  have hk : 2 ≤ subgroupChainLength (Equiv.Perm (Fin 2)) := by omega
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength (Equiv.Perm (Fin 2))
  let D : Fin 3 → Subgroup (Equiv.Perm (Fin 2)) := fun i => C ⟨i, by omega⟩
  have h01 := two_mul_card_le_of_subgroup_lt (D 0) (D 1) (hC ⟨0, by omega⟩)
  have h12 := two_mul_card_le_of_subgroup_lt (D 1) (D 2) (hC ⟨1, by omega⟩)
  have hc0 : 0 < Fintype.card (D 0) := Fintype.card_pos
  have hc2le : Fintype.card (D 2) ≤ 2 := by
    have hi := Fintype.card_le_of_injective (fun x : D 2 => x.1) Subtype.val_injective
    simpa [Fintype.card_perm] using hi
  omega

/-- The symmetric group on four letters has no strict subgroup chain of length
five: every strict step at least doubles cardinality, while `|S₄| = 24 < 32`.
No subgroup classification or enumeration is used. -/
theorem subgroupChainLength_perm_fin4_le_four :
    subgroupChainLength (Equiv.Perm (Fin 4)) ≤ 4 := by
  by_contra h
  have hk : 5 ≤ subgroupChainLength (Equiv.Perm (Fin 4)) := by omega
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength (Equiv.Perm (Fin 4))
  let D : Fin 6 → Subgroup (Equiv.Perm (Fin 4)) := fun i => C ⟨i, by omega⟩
  have h01 := two_mul_card_le_of_subgroup_lt (D 0) (D 1) (hC ⟨0, by omega⟩)
  have h12 := two_mul_card_le_of_subgroup_lt (D 1) (D 2) (hC ⟨1, by omega⟩)
  have h23 := two_mul_card_le_of_subgroup_lt (D 2) (D 3) (hC ⟨2, by omega⟩)
  have h34 := two_mul_card_le_of_subgroup_lt (D 3) (D 4) (hC ⟨3, by omega⟩)
  have h45 := two_mul_card_le_of_subgroup_lt (D 4) (D 5) (hC ⟨4, by omega⟩)
  have hc0 : 0 < Fintype.card (D 0) := Fintype.card_pos
  have hc5le : Fintype.card (D 5) ≤ 24 := by
    have hi := Fintype.card_le_of_injective (fun x : D 5 => x.1) Subtype.val_injective
    simpa [Fintype.card_perm] using hi
  omega

end BooleanQ2.DanusIntransitive

namespace BooleanQ2.DanusTransitive

open BooleanQ2.DanusIntransitive

variable {n : Nat}

/-- The stabilizer in the genuine group of its chosen minimal block. -/
def minimalBlockStabilizerInGroup
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) : Subgroup G where
  carrier := {σ | σ.1 '' minimalBlock G himp = minimalBlock G himp}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ
    simpa [Set.image_image] using congrArg (fun B => σ.1 '' B) hτ |>.trans hσ
  inv_mem' := by
    intro σ hσ
    change σ.1 '' minimalBlock G himp = minimalBlock G himp at hσ
    change (⇑(σ.1)⁻¹) '' minimalBlock G himp = minimalBlock G himp
    apply_fun (fun B => (⇑(σ.1)⁻¹) '' B) at hσ
    simpa [Set.image_image] using hσ.symm


noncomputable local instance subgroupElementFintypeWreathD3
    (A : Type*) [Group A] [Fintype A] (K : Subgroup A) : Fintype K :=
  Fintype.ofFinite K

noncomputable local instance blockSystemStabilizerFintypeWreath
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (blockSystemStabilizer G himp) := Fintype.ofFinite _

/-- In degree three per block, the ground degree is `3s`. -/
theorem ground_card_eq_three_mul_blockCount
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) :
    n = 3 * blockCount G himp := by
  classical
  have hcard := Fintype.card_congr (finEquivSigmaMinimalBlock G himp)
  rw [Fintype.card_fin, Fintype.card_sigma] at hcard
  have hb : ∀ C : MinimalBlockIndex G himp, Fintype.card C.1 = 3 := by
    intro C
    simpa using Fintype.card_congr (minimalBlockEndpointEquiv3 G himp h3 C)
  simp_rw [hb] at hcard
  simpa [blockCount, Nat.mul_comm] using hcard

/-- The actual permutation induced on the actual minimal blocks. -/
noncomputable def minimalBlockActionEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : blockSystemStabilizer G himp) : Equiv.Perm (MinimalBlockIndex G himp) where
  toFun C := ⟨σ.1 '' C.1,
    image_mem_blockOrbit_of_mem_blockSystemStabilizer G himp σ.1 σ.2 C.1 C.2⟩
  invFun C := ⟨σ.val.symm '' C.1,
    image_mem_blockOrbit_of_mem_blockSystemStabilizer G himp
      σ.val.symm
      ((blockSystemStabilizer G himp).inv_mem σ.2) C.1 C.2⟩
  left_inv C := by
    apply Subtype.ext
    ext i
    simp
  right_inv C := by
    apply Subtype.ext
    ext i
    simp

/-- The genuine block action homomorphism of the actual block-system
stabilizer. -/
noncomputable def minimalBlockActionHom
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    blockSystemStabilizer G himp →* Equiv.Perm (MinimalBlockIndex G himp) where
  toFun := minimalBlockActionEquiv G himp
  map_one' := by
    apply Equiv.ext
    intro C
    apply Subtype.ext
    simp [minimalBlockActionEquiv]
  map_mul' σ τ := by
    apply Equiv.ext
    intro C
    apply Subtype.ext
    ext i
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨τ.1 j, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, rfl⟩

/-- An element in the kernel of the block action restricts to a permutation of
each actual block. -/
noncomputable def blockKernelRestrictionHom
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    (minimalBlockActionHom G himp).ker →*
      ((C : MinimalBlockIndex G himp) → Equiv.Perm C.1) where
  toFun σ C := Equiv.Perm.subtypePerm σ.1.1 (fun i => by
    have ha : (minimalBlockActionEquiv G himp σ.1) C = C := by
      have hz := congrArg (fun e : Equiv.Perm (MinimalBlockIndex G himp) => e C) σ.2
      simpa [minimalBlockActionHom] using hz
    have hset : σ.1.1 '' C.1 = C.1 := congrArg Subtype.val ha
    constructor
    · intro hi
      rw [← hset] at hi
      obtain ⟨j, hj, hji⟩ := hi
      have hji' : j = i := σ.1.1.injective hji
      simpa [hji'] using hj
    · intro hi
      rw [← hset]
      exact ⟨i, hi, rfl⟩)
  map_one' := by
    funext C
    apply Equiv.ext
    intro x
    rfl
  map_mul' σ τ := by
    funext C
    apply Equiv.ext
    intro x
    rfl

/-- Simultaneous restriction of a block-kernel element to all actual blocks is
faithful on the original ground action. -/
theorem blockKernelRestrictionHom_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Function.Injective (blockKernelRestrictionHom G himp) := by
  intro σ τ h
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  let C := minimalBlockOf G himp i
  let x : C.1 := ⟨i, mem_minimalBlockOf G himp i⟩
  have hC := congrFun h C
  have hx := DFunLike.congr_fun hC x
  exact congrArg Subtype.val hx

/-- The actual block-action kernel has chain length at most `2s`: each actual
three-point block contributes the true `S₃` chain length two. -/
theorem blockActionKernel_chainLength_le_two_mul_blockCount
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) :
    subgroupChainLength (minimalBlockActionHom G himp).ker ≤
      2 * blockCount G himp := by
  classical
  calc
    subgroupChainLength (minimalBlockActionHom G himp).ker ≤
        subgroupChainLength ((C : MinimalBlockIndex G himp) → Equiv.Perm C.1) :=
      subgroupChainLength_mono_injective (blockKernelRestrictionHom G himp)
        (blockKernelRestrictionHom_injective G himp)
    _ ≤ ∑ C : MinimalBlockIndex G himp, subgroupChainLength (Equiv.Perm C.1) :=
      subgroupChainLength_pi_le _ _
    _ ≤ ∑ _C : MinimalBlockIndex G himp, 2 := by
      apply Finset.sum_le_sum
      intro C _
      exact subgroupChainLength_mono_injective
        (permCongrHom (minimalBlockEndpointEquiv3 G himp h3 C))
        (permCongrHom_injective (minimalBlockEndpointEquiv3 G himp h3 C)) |>.trans
          subgroupChainLength_perm_fin3_le_two
    _ = 2 * blockCount G himp := by simp [blockCount, Nat.mul_comm]

/-- Faithful wreath-chain bound for the actual block-system stabilizer. -/
theorem blockSystemStabilizer_chainLength_le_four_mul_blockCount_sub_three_d3
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤
      4 * blockCount G himp - 3 := by
  classical
  have hs2 : 2 ≤ blockCount G himp := by
    have hproper : minimalBlock G himp ≠ Set.univ := (minimalBlock_spec G himp).2.1
    have hground := ground_card_eq_three_mul_blockCount G himp h3
    have hcardle : (minimalBlock G himp).ncard ≤ n := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (minimalBlock G himp))
    by_contra hs
    have hsle : blockCount G himp ≤ 1 := by omega
    have hBn : (minimalBlock G himp).ncard = n := by omega
    apply hproper
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hBn])
  calc
    subgroupChainLength (blockSystemStabilizer G himp) ≤
        subgroupChainLength (minimalBlockActionHom G himp).ker +
          subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) :=
      subgroupChainLength_le_ker_add_target (minimalBlockActionHom G himp)
    _ ≤ 2 * blockCount G himp + (2 * blockCount G himp - 3) :=
      Nat.add_le_add (blockActionKernel_chainLength_le_two_mul_blockCount G himp h3)
        ((subgroupChainLength_perm_le_fin (MinimalBlockIndex G himp)).trans (by
          simpa [blockCount] using
            subgroupChainLength_perm_fin_le_of_HB HB (blockCount G himp) hs2))
    _ = 4 * blockCount G himp - 3 := by omega

/-- At exactly four blocks the quotient is genuinely a subgroup of `S₄`, whose
chain length is at most four.  Together with the `2s` kernel bound this gives the
exact wreath budget twelve, improving the generic HB bound thirteen. -/
theorem blockSystemStabilizer_chainLength_le_twelve_d3_blockCount_four
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 4) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤ 12 := by
  classical
  have hs' : Fintype.card (MinimalBlockIndex G himp) = 4 := by
    simpa [blockCount] using hs
  have hquot : subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤ 4 := by
    calc
      subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤
          subgroupChainLength (Equiv.Perm (Fin (Fintype.card (MinimalBlockIndex G himp)))) :=
        subgroupChainLength_perm_le_fin (MinimalBlockIndex G himp)
      _ ≤ 4 := by
        rw [hs']
        exact subgroupChainLength_perm_fin4_le_four
  calc
    subgroupChainLength (blockSystemStabilizer G himp) ≤
        subgroupChainLength (minimalBlockActionHom G himp).ker +
          subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) :=
      subgroupChainLength_le_ker_add_target (minimalBlockActionHom G himp)
    _ ≤ 2 * blockCount G himp + 4 :=
      Nat.add_le_add (blockActionKernel_chainLength_le_two_mul_blockCount G himp h3) hquot
    _ = 12 := by omega

/-- At exactly three blocks both sides of the faithful wreath coordinate have
 their true `S₃` bound: the block-action kernel contributes at most six and the
 quotient contributes at most two. -/
theorem blockSystemStabilizer_chainLength_le_eight_d3_blockCount_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 3) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤ 8 := by
  classical
  have hs' : Fintype.card (MinimalBlockIndex G himp) = 3 := by
    simpa [blockCount] using hs
  have hquot : subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤ 2 := by
    calc
      subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤
          subgroupChainLength (Equiv.Perm (Fin (Fintype.card (MinimalBlockIndex G himp)))) :=
        subgroupChainLength_perm_le_fin (MinimalBlockIndex G himp)
      _ ≤ 2 := by
        rw [hs']
        exact subgroupChainLength_perm_fin3_le_two
  calc
    subgroupChainLength (blockSystemStabilizer G himp) ≤
        subgroupChainLength (minimalBlockActionHom G himp).ker +
          subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) :=
      subgroupChainLength_le_ker_add_target (minimalBlockActionHom G himp)
    _ ≤ 2 * blockCount G himp + 2 :=
      Nat.add_le_add (blockActionKernel_chainLength_le_two_mul_blockCount G himp h3) hquot
    _ = 8 := by omega

/-- At two blocks the actual quotient is a subgroup of `S₂` (chain length one),
while the two actual `S₃` kernel factors contribute at most four. -/
theorem blockSystemStabilizer_chainLength_le_five_d3_blockCount_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 2) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤ 5 := by
  classical
  have hs' : Fintype.card (MinimalBlockIndex G himp) = 2 := by
    simpa [blockCount] using hs
  have hquot : subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤ 1 := by
    calc
      subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤
          subgroupChainLength (Equiv.Perm (Fin (Fintype.card (MinimalBlockIndex G himp)))) :=
        subgroupChainLength_perm_le_fin (MinimalBlockIndex G himp)
      _ ≤ 1 := by
        rw [hs']
        exact subgroupChainLength_perm_fin2_le_one
  calc
    subgroupChainLength (blockSystemStabilizer G himp) ≤
        subgroupChainLength (minimalBlockActionHom G himp).ker +
          subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) :=
      subgroupChainLength_le_ker_add_target (minimalBlockActionHom G himp)
    _ ≤ 2 * blockCount G himp + 1 :=
      Nat.add_le_add (blockActionKernel_chainLength_le_two_mul_blockCount G himp h3) hquot
    _ = 5 := by omega

end BooleanQ2.DanusTransitive

import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Channels
import PermGroupBoolean.Q2nono.DanusIntransitive.ChainLength

/-!
# Faithful wreath coordinates for the actual two-point block stabilizer

The block action is a genuine homomorphism.  Its kernel fixes every block, so
restriction to the canonically numbered endpoints gives a faithful homomorphism
into the base `(S₂)^s`.  This is the extension form of the usual faithful wreath
coordinates; it avoids incorrectly treating the semidirect product as a direct
product.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BooleanQ2.DanusIntransitive

variable {n : Nat}

noncomputable local instance wreathBlockSystemStabilizerFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (blockSystemStabilizer G himp) := Fintype.ofFinite _

noncomputable local instance subgroupElementFintype
    (A : Type*) [Group A] [Fintype A] (K : Subgroup A) : Fintype K :=
  Fintype.ofFinite K

/-- The genuine permutation action of the full stabilizer on the actual block
set.  This is the top coordinate of the wreath action. -/
noncomputable def blockActionHom
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    blockSystemStabilizer G himp →* Equiv.Perm (MinimalBlockIndex G himp) where
  toFun σ :=
    { toFun := fun C => ⟨σ.1 '' C.1,
        image_mem_blockOrbit_of_mem_blockSystemStabilizer G himp σ.1 σ.2 C.1 C.2⟩
      invFun := fun C => ⟨(⇑σ.1⁻¹) '' C.1,
        inv_image_mem_blockOrbit_of_mem_blockSystemStabilizer G himp σ.1 σ.2 C.1 C.2⟩
      left_inv := by
        intro C
        apply Subtype.ext
        ext i
        simp
      right_inv := by
        intro C
        apply Subtype.ext
        ext i
        simp }
  map_one' := by
    apply Equiv.ext
    intro C
    apply Subtype.ext
    ext i
    simp
  map_mul' := by
    intro σ τ
    apply Equiv.ext
    intro C
    apply Subtype.ext
    ext i
    constructor
    · rintro ⟨x, hx, heq⟩
      simpa [← heq] using hx
    · intro hi
      have hi' : τ.1⁻¹ (σ.1⁻¹ i) ∈ C.1 := by simpa using hi
      exact ⟨τ.1⁻¹ (σ.1⁻¹ i), hi', by simp⟩

/-- An element in the kernel of the block action preserves each individual
block setwise. -/
theorem blockActionHom_ker_preserves
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : (blockActionHom G himp).ker) (C : MinimalBlockIndex G himp) (i : Fin n) :
    i ∈ C.1 ↔ σ.1.1 i ∈ C.1 := by
  have hC := DFunLike.congr_fun (show blockActionHom G himp σ.1 = 1 from σ.2) C
  have hset : σ.1.1 '' C.1 = C.1 := congrArg Subtype.val hC
  constructor
  · intro hi
    rw [← hset]
    exact ⟨i, hi, rfl⟩
  · intro hi
    have : σ.1.1 i ∈ σ.1.1 '' C.1 := by rw [hset]; exact hi
    obtain ⟨j, hj, hji⟩ := this
    exact (σ.1.1.injective hji).symm ▸ hj

/-- Faithful base coordinates on the kernel of the top action.  Canonical
endpoint identifications turn every setwise block restriction into `S₂`. -/
noncomputable def blockActionKernelBaseHom
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) :
    (blockActionHom G himp).ker →*
      (MinimalBlockIndex G himp → Equiv.Perm (Fin 2)) where
  toFun σ C := Equiv.permCongr (minimalBlockEndpointEquiv G himp h2 C)
    (Equiv.Perm.subtypePerm σ.1.1
      (fun i => (blockActionHom_ker_preserves G himp σ C i).symm))
  map_one' := by
    funext C
    apply Equiv.ext
    intro i
    simp [Equiv.permCongr, Equiv.equivCongr]
  map_mul' := by
    intro σ τ
    funext C
    apply Equiv.ext
    intro i
    simp [Equiv.permCongr, Equiv.equivCongr]

/-- The base coordinates are faithful: the blocks cover all original
coordinates. -/
theorem blockActionKernelBaseHom_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) :
    Function.Injective (blockActionKernelBaseHom G himp h2) := by
  intro σ τ h
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  let C : MinimalBlockIndex G himp := minimalBlockOf G himp i
  let x : C.1 := ⟨i, mem_minimalBlockOf G himp i⟩
  let e := minimalBlockEndpointEquiv G himp h2 C
  have hC := congrFun h C
  have hx := DFunLike.congr_fun hC (e x)
  simpa [blockActionKernelBaseHom, e, x] using
    congrArg (fun y => (e.symm y).1) hx

/-- If a subgroup inclusion has unchanged image and unchanged intersection with
the kernel, it was equality already. -/
theorem subgroup_eq_of_le_of_map_eq_of_inf_ker_eq {A B : Type*}
    [Group A] [Group B] (f : A →* B) {K L : Subgroup A} (hKL : K ≤ L)
    (hm : K.map f = L.map f) (hk : K ⊓ f.ker = L ⊓ f.ker) : K = L := by
  apply le_antisymm hKL
  intro x hxL
  have hfxL : f x ∈ L.map f := ⟨x, hxL, rfl⟩
  have hfxK : f x ∈ K.map f := by rw [hm]; exact hfxL
  obtain ⟨y, hyK, hy⟩ := hfxK
  have hzL : y⁻¹ * x ∈ L := L.mul_mem (L.inv_mem (hKL hyK)) hxL
  have hzker : y⁻¹ * x ∈ f.ker := by
    change f (y⁻¹ * x) = 1
    rw [map_mul, map_inv, hy]
    simp
  have hzK : y⁻¹ * x ∈ K := by
    have : y⁻¹ * x ∈ L ⊓ f.ker := ⟨hzL, hzker⟩
    rw [← hk] at this
    exact this.1
  have := K.mul_mem hyK hzK
  simpa using this

/-- The concrete subgroup-chain length of an extension is bounded by the chain
lengths of its image ambient group and its kernel. -/
theorem subgroupChainLength_le_codomain_add_ker {A B : Type*}
    [Group A] [Fintype A] [Group B] [Fintype B] (f : A →* B) :
    subgroupChainLength A ≤ subgroupChainLength B + subgroupChainLength f.ker := by
  let k := subgroupChainLength A
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength A
  let r : Fin (k + 1) → Nat := fun i =>
    subgroupChainLength ((C i).map f) + subgroupChainLength ↥((C i) ⊓ f.ker)
  have hrstep : ∀ i : Fin k, r i.castSucc < r i.succ := by
    intro i
    have hmle : (C i.castSucc).map f ≤ (C i.succ).map f := Subgroup.map_mono (hC i).le
    have hkle : C i.castSucc ⊓ f.ker ≤ C i.succ ⊓ f.ker := inf_le_inf_right _ (hC i).le
    dsimp [r]
    by_cases hm : (C i.castSucc).map f = (C i.succ).map f
    · have hk : C i.castSucc ⊓ f.ker < C i.succ ⊓ f.ker := by
        refine lt_of_le_of_ne hkle ?_
        intro he
        exact (hC i).ne (subgroup_eq_of_le_of_map_eq_of_inf_ker_eq f (hC i).le hm he)
      exact Nat.add_lt_add_of_le_of_lt
        (subgroupChainLength_mono_injective (Subgroup.inclusion hmle)
          (Subgroup.inclusion_injective _))
        (subgroupChainLength_lt_of_lt _ _ hk)
    · have hmlt : (C i.castSucc).map f < (C i.succ).map f := lt_of_le_of_ne hmle hm
      exact Nat.add_lt_add_of_lt_of_le (subgroupChainLength_lt_of_lt _ _ hmlt)
        (subgroupChainLength_mono_injective (Subgroup.inclusion hkle)
          (Subgroup.inclusion_injective _))
  have hr : StrictMono r := Fin.strictMono_iff_lt_succ.mpr hrstep
  let bound := subgroupChainLength B + subgroupChainLength f.ker
  have hrbound : ∀ i, r i ≤ bound := by
    intro i
    exact Nat.add_le_add
      (subgroupChainLength_mono_injective (Subgroup.subtype ((C i).map f))
        (Subgroup.subtype_injective _))
      (subgroupChainLength_mono_injective
        (Subgroup.inclusion (inf_le_right : C i ⊓ f.ker ≤ f.ker))
        (Subgroup.inclusion_injective _))
  let e : Fin (k + 1) → Fin (bound + 1) := fun i => ⟨r i, Nat.lt_succ_of_le (hrbound i)⟩
  have he : Function.Injective e := fun i j hij => hr.injective (Fin.mk.inj hij)
  have hc := Fintype.card_le_of_injective e he
  simpa [k, bound] using hc

/-- The elementary base `(S₂)^s` has chain length at most `s`. -/
theorem blockActionKernel_chainLength_le_blockCount
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) :
    subgroupChainLength (blockActionHom G himp).ker ≤ blockCount G himp := by
  classical
  calc
    subgroupChainLength (blockActionHom G himp).ker ≤
        subgroupChainLength (MinimalBlockIndex G himp → Equiv.Perm (Fin 2)) :=
      subgroupChainLength_mono_injective (blockActionKernelBaseHom G himp h2)
        (blockActionKernelBaseHom_injective G himp h2)
    _ ≤ ∑ _C : MinimalBlockIndex G himp, subgroupChainLength (Equiv.Perm (Fin 2)) :=
      subgroupChainLength_pi_le _ _
    _ ≤ ∑ _C : MinimalBlockIndex G himp, 1 := by
      apply Finset.sum_le_sum
      intro C _
      simpa using subgroupChainLength_perm_fin_le_of_HB HB 2 (by decide)
    _ = blockCount G himp := by simp [blockCount]

/-- Sharper wreath-extension bound for the actual two-point block stabilizer. -/
theorem blockSystemStabilizer_chainLength_le_three_mul_blockCount_sub_three
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 2 ≤ blockCount G himp) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤
      3 * blockCount G himp - 3 := by
  classical
  have htop : subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤
      2 * blockCount G himp - 3 := by
    exact (subgroupChainLength_perm_le_fin (MinimalBlockIndex G himp)).trans
      (by simpa [blockCount] using
        subgroupChainLength_perm_fin_le_of_HB HB (blockCount G himp) hs)
  have hext := subgroupChainLength_le_codomain_add_ker (blockActionHom G himp)
  have hbase := blockActionKernel_chainLength_le_blockCount HB G himp h2
  omega

end BooleanQ2.DanusTransitive

import PermGroupBoolean.Q2nono.DanusIntransitive.SelectedChannels
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Sigma

/-!
# Concrete subgroup-chain length

`subgroupChainLength G` is the maximum number of strict inclusions in a chain
of subgroups of the finite group `G`.  Thus a chain with `k` strict steps is
indexed by `Fin (k+1)`.  This file deliberately does not introduce an abstract
paper-side `Chain` oracle.
-/

namespace BooleanQ2.DanusIntransitive

/-- Finite groups have only finitely many subgroups. -/
noncomputable local instance subgroupFintype
    (G : Type*) [Group G] [Fintype G] : Fintype (Subgroup G) := by
  classical
  exact Fintype.ofInjective
    (fun H : Subgroup G => H.carrier.toFinset)
    (by
      intro A B h
      apply SetLike.ext
      intro x
      have hx := Finset.ext_iff.mp h x
      simpa using hx)

/-- A concrete subgroup chain with exactly `k` strict inclusions. -/
def HasSubgroupChain (G : Type*) [Group G] (k : Nat) : Prop :=
  ∃ C : Fin (k + 1) → Subgroup G,
    ∀ i : Fin k, C i.castSucc < C i.succ

noncomputable instance (G : Type*) [Group G] (k : Nat) :
    Decidable (HasSubgroupChain G k) := Classical.propDecidable _

/-- The maximum number of strict inclusions in a subgroup chain. -/
noncomputable def subgroupChainLength (G : Type*) [Group G] [Fintype G] : Nat := by
  exact Nat.findGreatest (HasSubgroupChain G) (Fintype.card (Subgroup G))

@[simp] theorem hasSubgroupChain_zero (G : Type*) [Group G] :
    HasSubgroupChain G 0 := by
  refine ⟨fun _ => ⊥, ?_⟩
  intro i
  exact Fin.elim0 i

/-- A strict finite chain cannot contain more terms than there are subgroups. -/
theorem subgroup_chain_succ_le_card
    (G : Type*) [Group G] [Fintype G] {k : Nat}
    (h : HasSubgroupChain G k) :
    k + 1 ≤ Fintype.card (Subgroup G) := by
  obtain ⟨C, hC⟩ := h
  have hmono : StrictMono C := Fin.strictMono_iff_lt_succ.mpr hC
  simpa using Fintype.card_le_of_injective C hmono.injective

/-- Every concrete chain is bounded by the maximum chain length. -/
theorem subgroup_chain_le_length
    (G : Type*) [Group G] [Fintype G] {k : Nat}
    (h : HasSubgroupChain G k) :
    k ≤ subgroupChainLength G := by
  apply Nat.le_findGreatest
  · exact Nat.le_trans (Nat.le_add_right k 1)
      (subgroup_chain_succ_le_card G h)
  · exact h

/-- The maximum is attained by an actual strict subgroup chain. -/
theorem hasSubgroupChain_subgroupChainLength
    (G : Type*) [Group G] [Fintype G] :
    HasSubgroupChain G (subgroupChainLength G) := by
  unfold subgroupChainLength
  apply Nat.findGreatest_spec
  · exact Nat.zero_le _
  · exact hasSubgroupChain_zero G

/-- Universal characterization of the concrete maximum. -/
theorem hasSubgroupChain_iff_le_length
    (G : Type*) [Group G] [Fintype G] {k : Nat} :
    HasSubgroupChain G k → k ≤ subgroupChainLength G :=
  subgroup_chain_le_length G

noncomputable local instance subgroupElementFintype
    (G : Type*) [Group G] [Fintype G] (K : Subgroup G) : Fintype K :=
  Fintype.ofFinite K

noncomputable local instance finiteTypeDecidableEq
    (A : Type*) [Fintype A] : DecidableEq A := Classical.decEq _

/-- Injective homomorphisms induce injective maps on subgroup lattices. -/
theorem subgroup_map_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) :
    Function.Injective (fun K : Subgroup G => K.map f) := by
  intro A B h
  change A.map f = B.map f at h
  apply le_antisymm
  · intro x hx
    have hm : f x ∈ A.map f := ⟨x, hx, rfl⟩
    have hx' : f x ∈ B.map f := by rw [← h]; exact hm
    obtain ⟨y, hy, he⟩ := hx'
    have hyx : y = x := hf he
    simpa [hyx] using hy
  · intro x hx
    have hm : f x ∈ B.map f := ⟨x, hx, rfl⟩
    have hx' : f x ∈ A.map f := by rw [h]; exact hm
    obtain ⟨y, hy, he⟩ := hx'
    have hyx : y = x := hf he
    simpa [hyx] using hy

/-- An injective homomorphism transports every concrete subgroup chain. -/
theorem hasSubgroupChain_map {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) {k : Nat}
    (h : HasSubgroupChain G k) : HasSubgroupChain H k := by
  obtain ⟨C, hC⟩ := h
  refine ⟨fun i => (C i).map f, ?_⟩
  intro i
  have hle : (C i.castSucc).map f ≤ (C i.succ).map f :=
    Subgroup.map_mono (hC i).le
  refine lt_of_le_of_ne hle ?_
  intro he
  exact (hC i).ne (subgroup_map_injective f hf he)

/-- Concrete chain length is monotone under group embeddings. -/
theorem subgroupChainLength_mono_injective {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    (f : G →* H) (hf : Function.Injective f) :
    subgroupChainLength G ≤ subgroupChainLength H := by
  exact subgroup_chain_le_length H
    (hasSubgroupChain_map f hf (hasSubgroupChain_subgroupChainLength G))

/-- Proper subgroup inclusion strictly increases concrete chain length. -/
theorem subgroupChainLength_lt_of_lt {G : Type*} [Group G]
    (K L : Subgroup G) [Fintype K] [Fintype L] (hKL : K < L) :
    subgroupChainLength K < subgroupChainLength L := by
  let k := subgroupChainLength K
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength K
  let f : K →* L := Subgroup.inclusion hKL.le
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : L => (z : G)) h
  let D : Fin (k + 2) → Subgroup L :=
    Fin.lastCases ⊤ (fun i : Fin (k + 1) => (C i).map f)
  have hchain : HasSubgroupChain L (k + 1) := by
    refine ⟨D, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [D, Fin.lastCases_castSucc]
      have hs : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
      rw [hs, Fin.lastCases_last]
      refine lt_top_iff_ne_top.mpr ?_
      intro he
      obtain ⟨x, hxL, hxK⟩ := SetLike.exists_of_lt hKL
      have hxTop : (⟨x, hxL⟩ : L) ∈ (⊤ : Subgroup L) := trivial
      rw [← he] at hxTop
      obtain ⟨y, _hyC, hy⟩ := hxTop
      apply hxK
      have heq := congrArg (fun z : L => (z : G)) hy
      change (y : G) = x at heq
      rw [← heq]
      exact y.property
    · simp only [D, Fin.lastCases_castSucc]
      have hs : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [hs, Fin.lastCases_castSucc]
      have hle : (C j.castSucc).map f ≤ (C j.succ).map f :=
        Subgroup.map_mono (hC j).le
      exact lt_of_le_of_ne hle
        (fun he => (hC j).ne (subgroup_map_injective f hf he))
  exact Nat.lt_of_succ_le (subgroup_chain_le_length L hchain)

/-- A strict suffix starting at `K` can be appended to a longest chain inside
`K`.  This is the additive form needed when a recovering-channel chain has a
known nontrivial bottom subgroup. -/
theorem subgroupChainLength_ge_add_of_suffix {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [Fintype K] {k : Nat}
    (C : Fin (k + 1) → Subgroup G)
    (hC : ∀ i : Fin k, C i.castSucc < C i.succ) (hC0 : C 0 = K) :
    subgroupChainLength K + k ≤ subgroupChainLength G := by
  let m := subgroupChainLength K
  obtain ⟨A, hA⟩ := hasSubgroupChain_subgroupChainLength K
  let f : K →* G := Subgroup.subtype K
  let D : Fin ((m + 1) + k) → Subgroup G :=
    Fin.addCases (fun i => (A i).map f) (fun j => C j.succ)
  have hAmono : StrictMono A := Fin.strictMono_iff_lt_succ.mpr hA
  have hCmono : StrictMono C := Fin.strictMono_iff_lt_succ.mpr hC
  have hDmono : StrictMono D := by
    intro i j hij
    refine Fin.addCases (motive := fun i => ∀ j, i < j → D i < D j) ?_ ?_ i j hij
    · intro a
      refine Fin.addCases ?_ ?_
      · intro b hab
        simp only [D, Fin.addCases_left]
        have hab' : a < b := by simpa using hab
        have hlt := hAmono hab'
        exact lt_of_le_of_ne (Subgroup.map_mono hlt.le)
          (fun he => hlt.ne (subgroup_map_injective f (Subgroup.subtype_injective K) he))
      · intro b _
        simp only [D, Fin.addCases_left, Fin.addCases_right]
        have hmaple : (A a).map f ≤ K := by
          rintro _ ⟨x, _hx, rfl⟩
          exact x.property
        have hKlt : K < C b.succ := by
          rw [← hC0]
          exact hCmono (show (0 : Fin (k + 1)) < b.succ by simp)
        exact hmaple.trans_lt hKlt
    · intro a
      refine Fin.addCases ?_ ?_
      · intro b hab
        exfalso
        change m + 1 + a.val < b.val at hab
        omega
      · intro b hab
        simp only [D, Fin.addCases_right]
        have hab' : a < b := by simpa using hab
        exact hCmono (Fin.succ_lt_succ_iff.mpr hab')
  let e : Fin (m + k + 1) ≃o Fin ((m + 1) + k) :=
    Fin.castOrderIso (by omega)
  have hchain : HasSubgroupChain G (m + k) := by
    refine ⟨fun i => D (e i), ?_⟩
    exact Fin.strictMono_iff_lt_succ.mp (hDmono.comp e.strictMono)
  simpa [m] using subgroup_chain_le_length G hchain

section Product

variable (G H : Type*) [Group G] [Group H]

/-- First projection of a subgroup of a direct product. -/
def subgroupProdProjection (K : Subgroup (G × H)) : Subgroup G :=
  K.map (MonoidHom.fst G H)

/-- Kernel of first projection, identified with a subgroup of the second
factor via `h ↦ (1,h)`. -/
def subgroupProdKernel (K : Subgroup (G × H)) : Subgroup H :=
  K.comap (MonoidHom.inr G H)

 theorem subgroupProdProjection_mono :
    Monotone (subgroupProdProjection G H) := by
  intro K L hKL
  exact Subgroup.map_mono hKL

 theorem subgroupProdKernel_mono :
    Monotone (subgroupProdKernel G H) := by
  intro K L hKL
  exact Subgroup.comap_mono hKL

/-- Projection and projection-kernel determine a subgroup once an ambient
inclusion is known. -/
theorem subgroup_eq_of_le_of_projection_eq_of_kernel_eq
    {K L : Subgroup (G × H)} (hKL : K ≤ L)
    (hp : subgroupProdProjection G H K = subgroupProdProjection G H L)
    (hk : subgroupProdKernel G H K = subgroupProdKernel G H L) : K = L := by
  apply le_antisymm hKL
  intro x hxL
  have hxprojL : x.1 ∈ subgroupProdProjection G H L := ⟨x, hxL, rfl⟩
  have hxprojK : x.1 ∈ subgroupProdProjection G H K := by
    rw [hp]
    exact hxprojL
  obtain ⟨y, hyK, hyfst⟩ := hxprojK
  have hzL : (1, y.2⁻¹ * x.2) ∈ L := by
    have hyL : y ∈ L := hKL hyK
    have hm : y⁻¹ * x ∈ L := L.mul_mem (L.inv_mem hyL) hxL
    have he : y⁻¹ * x = (1, y.2⁻¹ * x.2) := by
      apply Prod.ext
      · change y.1⁻¹ * x.1 = 1
        have hyfst' : y.1 = x.1 := hyfst
        rw [hyfst']
        simp
      · rfl
    rw [← he]
    exact hm
  have hzkerL : y.2⁻¹ * x.2 ∈ subgroupProdKernel G H L := hzL
  have hzkerK : y.2⁻¹ * x.2 ∈ subgroupProdKernel G H K := by
    rw [hk]
    exact hzkerL
  have hzK : (1, y.2⁻¹ * x.2) ∈ K := hzkerK
  have hmul := K.mul_mem hyK hzK
  have heq : y * (1, y.2⁻¹ * x.2) = x := by
    apply Prod.ext
    · simpa using hyfst
    · simp
  rw [← heq]
  exact hmul

/-- Every strict inclusion in a product subgroup chain is detected either by
the first projection or by its kernel in the second factor. -/
theorem projection_lt_or_kernel_lt_of_lt
    {K L : Subgroup (G × H)} (hKL : K < L) :
    subgroupProdProjection G H K < subgroupProdProjection G H L ∨
      subgroupProdKernel G H K < subgroupProdKernel G H L := by
  have hp_le := subgroupProdProjection_mono G H hKL.le
  have hk_le := subgroupProdKernel_mono G H hKL.le
  by_cases hp : subgroupProdProjection G H K = subgroupProdProjection G H L
  · right
    refine lt_of_le_of_ne hk_le ?_
    intro hk
    exact hKL.ne (subgroup_eq_of_le_of_projection_eq_of_kernel_eq G H hKL.le hp hk)
  · left
    exact lt_of_le_of_ne hp_le hp

end Product

/-- Subgroup-chain length is subadditive on direct products.  Projection and
kernel detect every strict step; their own chain lengths supply a strictly
increasing rank bounded by the sum of the two ambient lengths. -/
theorem subgroupChainLength_prod_le (G H : Type*)
    [Group G] [Fintype G] [Group H] [Fintype H] :
    subgroupChainLength (G × H) ≤ subgroupChainLength G + subgroupChainLength H := by
  let k := subgroupChainLength (G × H)
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength (G × H)
  let r : Fin (k + 1) → Nat := fun i =>
    subgroupChainLength (subgroupProdProjection G H (C i)) +
      subgroupChainLength (subgroupProdKernel G H (C i))
  have hrstep : ∀ i : Fin k, r i.castSucc < r i.succ := by
    intro i
    rcases projection_lt_or_kernel_lt_of_lt G H (hC i) with hp | hk
    · exact Nat.add_lt_add_of_lt_of_le
        (subgroupChainLength_lt_of_lt _ _ hp)
        (subgroupChainLength_mono_injective
          (Subgroup.inclusion (subgroupProdKernel_mono G H (hC i).le))
          (Subgroup.inclusion_injective _))
    · exact Nat.add_lt_add_of_le_of_lt
        (subgroupChainLength_mono_injective
          (Subgroup.inclusion (subgroupProdProjection_mono G H (hC i).le))
          (Subgroup.inclusion_injective _))
        (subgroupChainLength_lt_of_lt _ _ hk)
  have hr : StrictMono r := Fin.strictMono_iff_lt_succ.mpr hrstep
  let B := subgroupChainLength G + subgroupChainLength H
  have hrB : ∀ i, r i ≤ B := by
    intro i
    exact Nat.add_le_add
      (subgroupChainLength_mono_injective
        (Subgroup.subtype (subgroupProdProjection G H (C i)))
        (Subgroup.subtype_injective _))
      (subgroupChainLength_mono_injective
        (Subgroup.subtype (subgroupProdKernel G H (C i)))
        (Subgroup.subtype_injective _))
  let e : Fin (k + 1) → Fin (B + 1) :=
    fun i => ⟨r i, Nat.lt_succ_of_le (hrB i)⟩
  have he : Function.Injective e := by
    intro i j hij
    apply hr.injective
    exact Fin.mk.inj hij
  have hc := Fintype.card_le_of_injective e he
  simpa [k, B] using hc

/-- The actual coordinate orbit represented by a quotient class. -/
def actualPointOrbit (G : Subgroup (Equiv.Perm (Fin n)))
    (c : PointOrbitClass G) :=
  {i : Fin n // Quotient.mk (pointOrbitSetoid G) i = c}

noncomputable instance actualPointOrbitFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (c : PointOrbitClass G) :
    Fintype (actualPointOrbit G c) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

/-- The size of an actual coordinate orbit. -/
noncomputable def actualPointOrbitSize
    (G : Subgroup (Equiv.Perm (Fin n))) (c : PointOrbitClass G) : Nat :=
  Fintype.card (actualPointOrbit G c)

/-- Restriction of a Young-subgroup permutation to every actual orbit. -/
def pointOrbitYoungRestrictionHom
    (G : Subgroup (Equiv.Perm (Fin n))) :
    pointOrbitYoung G →*
      ((c : PointOrbitClass G) → Equiv.Perm (actualPointOrbit G c)) where
  toFun τ c := Equiv.Perm.subtypePerm τ.1 (fun i => by
    have hi : Quotient.mk (pointOrbitSetoid G) i =
        Quotient.mk (pointOrbitSetoid G) (τ.1 i) := Quotient.sound (τ.2 i)
    constructor
    · intro h
      exact hi.trans h
    · intro h
      exact hi.symm.trans h)
  map_one' := by
    funext c
    apply Equiv.ext
    intro x
    rfl
  map_mul' τ σ := by
    funext c
    apply Equiv.ext
    intro x
    rfl

/-- The simultaneous restriction to actual orbits is faithful. -/
theorem pointOrbitYoungRestrictionHom_injective
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Function.Injective (pointOrbitYoungRestrictionHom G) := by
  intro τ σ h
  apply Subtype.ext
  apply Equiv.ext
  intro i
  let c : PointOrbitClass G := Quotient.mk (pointOrbitSetoid G) i
  let x : actualPointOrbit G c := ⟨i, rfl⟩
  have hc := congrFun h c
  have hx := DFunLike.congr_fun hc x
  exact congrArg Subtype.val hx

/-- Coordinates are the disjoint union of their actual quotient orbits. -/
noncomputable def finEquivSigmaActualPointOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fin n ≃ Σ c : PointOrbitClass G, actualPointOrbit G c where
  toFun i := ⟨Quotient.mk (pointOrbitSetoid G) i, ⟨i, rfl⟩⟩
  invFun z := z.2.1
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨c, i, hi⟩
    cases hi.symm
    rfl

/-- Actual orbit sizes partition all `n` coordinates. -/
theorem sum_actualPointOrbitSize
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (∑ c : PointOrbitClass G, actualPointOrbitSize G c) = n := by
  classical
  have hcard : Fintype.card (Σ c : PointOrbitClass G, actualPointOrbit G c) = n := by
    simpa using (Fintype.card_congr (finEquivSigmaActualPointOrbit G)).symm
  change (Finset.univ.sigma
    (fun c : PointOrbitClass G => (Finset.univ : Finset (actualPointOrbit G c)))).card = n at hcard
  have hsigma :
      (Finset.univ.sigma
        (fun c : PointOrbitClass G => (Finset.univ : Finset (actualPointOrbit G c)))).card =
        ∑ c : PointOrbitClass G, actualPointOrbitSize G c := by
    change ((Finset.univ : Finset (PointOrbitClass G)).1.sigma
      (fun c => (Finset.univ : Finset (actualPointOrbit G c)).1)).card = _
    rw [Multiset.card_sigma]
    rfl
  exact hsigma.symm.trans hcard

/-- A subsingleton finite group has no strict subgroup inclusion. -/
theorem subgroupChainLength_eq_zero_of_subsingleton (G : Type*)
    [Group G] [Fintype G] [Subsingleton G] : subgroupChainLength G = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  have hchain := hasSubgroupChain_subgroupChainLength G
  obtain ⟨C, hC⟩ := hchain
  let i : Fin (subgroupChainLength G) := ⟨0, hpos⟩
  have hlt := hC i
  have hsub : C i.castSucc = C i.succ := by
    apply Subgroup.ext
    intro x
    constructor <;> intro _ <;> exact Subsingleton.elim x 1 ▸ Subgroup.one_mem _
  exact hlt.ne hsub

/-- Splitting off the zeroth coordinate gives the product decomposition used in
finite-product induction. -/
def finSuccPiSplitHom {m : Nat} (G : Fin (m + 1) → Type*)
    [(i : Fin (m + 1)) → Group (G i)] :
    ((i : Fin (m + 1)) → G i) →*
      (G 0 × ((i : Fin m) → G i.succ)) where
  toFun f := (f 0, fun i => f i.succ)
  map_one' := rfl
  map_mul' _ _ := rfl

 theorem finSuccPiSplitHom_injective {m : Nat} (G : Fin (m + 1) → Type*)
    [(i : Fin (m + 1)) → Group (G i)] :
    Function.Injective (finSuccPiSplitHom G) := by
  intro f g h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg Prod.fst h
  · exact congrFun (congrArg Prod.snd h) j

/-- `Fin (m+1)` split into its zeroth point and successors. -/
def finSuccEquivOption (m : Nat) : Fin (m + 1) ≃ Option (Fin m) where
  toFun := Fin.cases none some
  invFun := fun o => o.elim 0 Fin.succ
  left_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv o := by cases o <;> rfl

/-- Subgroup-chain length is subadditive on every finite dependent direct
product.  This is the finite indexed generalization of
`subgroupChainLength_prod_le`; no abstract chain oracle is used. -/
theorem subgroupChainLength_piFin_le : ∀ (m : Nat)
    (G : Fin m → Type*) [(i : Fin m) → Group (G i)]
    [(i : Fin m) → Fintype (G i)],
    subgroupChainLength ((i : Fin m) → G i) ≤
      ∑ i, subgroupChainLength (G i) := by
  intro m
  induction m with
  | zero =>
      intro G _ _
      haveI : Subsingleton ((i : Fin 0) → G i) := inferInstance
      simp [subgroupChainLength_eq_zero_of_subsingleton]
  | succ m ih =>
      intro G _ _
      calc
        subgroupChainLength ((i : Fin (m + 1)) → G i) ≤
            subgroupChainLength (G 0 × ((i : Fin m) → G i.succ)) :=
          subgroupChainLength_mono_injective (finSuccPiSplitHom G)
            (finSuccPiSplitHom_injective G)
        _ ≤ subgroupChainLength (G 0) +
            subgroupChainLength ((i : Fin m) → G i.succ) :=
          subgroupChainLength_prod_le _ _
        _ ≤ subgroupChainLength (G 0) +
            ∑ i : Fin m, subgroupChainLength (G i.succ) :=
          Nat.add_le_add_left (ih (fun i => G i.succ)) _
        _ = ∑ i : Fin (m + 1), subgroupChainLength (G i) := by
          let f : Option (Fin m) → Nat := fun o =>
            o.elim (subgroupChainLength (G 0))
              (fun i => subgroupChainLength (G i.succ))
          have hsum := Equiv.sum_comp (finSuccEquivOption m) f
          have hopt : (∑ o : Option (Fin m), f o) =
              subgroupChainLength (G 0) +
                ∑ i : Fin m, subgroupChainLength (G i.succ) := by
            change (∑ o ∈ Finset.insertNone Finset.univ, f o) = _
            simpa [f] using Finset.sum_insertNone f (Finset.univ : Finset (Fin m))
          have hfin : (∑ i : Fin (m + 1), f (finSuccEquivOption m i)) =
              ∑ i : Fin (m + 1), subgroupChainLength (G i) := by
            apply Finset.sum_congr rfl
            intro i _
            refine Fin.cases ?_ (fun j => ?_) i <;> rfl
          exact hopt.symm.trans (hsum.symm.trans hfin)

/-- The finite-product chain bound with an arbitrary finite index type. -/
theorem subgroupChainLength_pi_le (ι : Type*) [Fintype ι]
    (G : ι → Type*) [(i : ι) → Group (G i)]
    [(i : ι) → Fintype (G i)] :
    subgroupChainLength ((i : ι) → G i) ≤
      ∑ i, subgroupChainLength (G i) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let reindex : ((i : ι) → G i) →*
      ((j : Fin (Fintype.card ι)) → G (e.symm j)) :=
    { toFun := (Equiv.piCongrLeft G e.symm).symm
      map_one' := by rfl
      map_mul' := by intro _ _; rfl }
  have hreindex : Function.Injective reindex := by
    exact (Equiv.piCongrLeft G e.symm).symm.injective
  calc
    subgroupChainLength ((i : ι) → G i) ≤
        subgroupChainLength ((j : Fin (Fintype.card ι)) → G (e.symm j)) :=
      subgroupChainLength_mono_injective reindex hreindex
    _ ≤ ∑ j : Fin (Fintype.card ι), subgroupChainLength (G (e.symm j)) :=
      subgroupChainLength_piFin_le _ _
    _ = ∑ i : ι, subgroupChainLength (G i) :=
      Equiv.sum_comp e.symm (fun i => subgroupChainLength (G i))

/-- The faithful restriction to the actual point orbits transfers the concrete
chain length of the Young subgroup to the product of the orbit symmetric
groups. -/
theorem pointOrbitYoung_chainLength_le_sum
    (G : Subgroup (Equiv.Perm (Fin n))) :
    subgroupChainLength (pointOrbitYoung G) ≤
      ∑ c : PointOrbitClass G,
        subgroupChainLength (Equiv.Perm (actualPointOrbit G c)) := by
  classical
  calc
    subgroupChainLength (pointOrbitYoung G) ≤
        subgroupChainLength
          ((c : PointOrbitClass G) → Equiv.Perm (actualPointOrbit G c)) :=
      subgroupChainLength_mono_injective
        (pointOrbitYoungRestrictionHom G)
        (pointOrbitYoungRestrictionHom_injective G)
    _ ≤ ∑ c : PointOrbitClass G,
        subgroupChainLength (Equiv.Perm (actualPointOrbit G c)) :=
      subgroupChainLength_pi_le _ _

/-- Conjugating permutations along an equivalence is an injective homomorphism. -/
def permCongrHom {A B : Type*} (e : A ≃ B) :
    Equiv.Perm A →* Equiv.Perm B where
  toFun := Equiv.permCongr e
  map_one' := by ext x; simp [Equiv.permCongr, Equiv.equivCongr]
  map_mul' := by
    intro σ τ
    ext x
    simp [Equiv.permCongr, Equiv.equivCongr]

theorem permCongrHom_injective {A B : Type*} (e : A ≃ B) :
    Function.Injective (permCongrHom e) :=
  (Equiv.permCongr e).injective

/-- Chain length is invariantly bounded after replacing a finite permutation
carrier by `Fin` of its cardinality. -/
theorem subgroupChainLength_perm_le_fin (A : Type*) [Fintype A] :
    subgroupChainLength (Equiv.Perm A) ≤
      subgroupChainLength (Equiv.Perm (Fin (Fintype.card A))) :=
  subgroupChainLength_mono_injective
    (permCongrHom (Fintype.equivFin A))
    (permCongrHom_injective (Fintype.equivFin A))

/-- Every actual point orbit is inhabited. -/
theorem actualPointOrbit_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (c : PointOrbitClass G) :
    Nonempty (actualPointOrbit G c) := by
  obtain ⟨i, hi⟩ := Quotient.exists_rep c
  exact ⟨⟨i, hi⟩⟩

/-- The sole permitted external input, stated on the project-owned strict-chain
predicate: every chain of `k` strict subgroup inclusions in `Sym(d)` has
`k ≤ 2*d-3`.  This is a theorem parameter, not a project axiom. -/
def HelfgottBabaiSymmetricChainBound : Prop :=
  ∀ d : Nat, 2 ≤ d → ∀ {k : Nat},
    HasSubgroupChain (Equiv.Perm (Fin d)) k → k ≤ 2 * d - 3

/-- The published bound on concrete strict chains bounds the project-defined
maximum chain length. -/
theorem subgroupChainLength_perm_fin_le_of_HB
    (HB : HelfgottBabaiSymmetricChainBound) (d : Nat) (hd : 2 ≤ d) :
    subgroupChainLength (Equiv.Perm (Fin d)) ≤ 2 * d - 3 :=
  HB d hd (hasSubgroupChain_subgroupChainLength (Equiv.Perm (Fin d)))

/-- Orbit-by-orbit exact numerical budget (singleton factors contribute zero). -/
noncomputable def orbitChainBudget
    (G : Subgroup (Equiv.Perm (Fin n))) : Nat :=
  ∑ c : PointOrbitClass G,
    if 2 ≤ actualPointOrbitSize G c then
      2 * actualPointOrbitSize G c - 3 else 0

/-- Total excess of the actual point-orbit sizes over singleton orbits. -/
noncomputable def orbitExcess
    (G : Subgroup (Equiv.Perm (Fin n))) : Nat :=
  ∑ c : PointOrbitClass G, (actualPointOrbitSize G c - 1)

/-- Number of actual point orbits having at least two coordinates. -/
noncomputable def nonSingletonOrbitCount
    (G : Subgroup (Equiv.Perm (Fin n))) : Nat :=
  ∑ c : PointOrbitClass G,
    if 2 ≤ actualPointOrbitSize G c then 1 else 0

/-- The exact numerical orbit budget: every non-singleton orbit contributes
`2(d-1)-1`, while singleton orbits contribute zero. -/
theorem orbitChainBudget_eq
    (G : Subgroup (Equiv.Perm (Fin n))) :
    orbitChainBudget G = 2 * orbitExcess G - nonSingletonOrbitCount G := by
  classical
  unfold orbitChainBudget orbitExcess nonSingletonOrbitCount
  generalize hs : (Finset.univ : Finset (PointOrbitClass G)) = s
  clear hs
  have hboth :
      (∑ c ∈ s, if 2 ≤ actualPointOrbitSize G c then
          2 * actualPointOrbitSize G c - 3 else 0) =
          2 * (∑ c ∈ s, (actualPointOrbitSize G c - 1)) -
            ∑ c ∈ s, (if 2 ≤ actualPointOrbitSize G c then 1 else 0) ∧
      (∑ c ∈ s, (if 2 ≤ actualPointOrbitSize G c then 1 else 0)) ≤
          ∑ c ∈ s, (actualPointOrbitSize G c - 1) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert c s hc ih =>
        have hpos : 0 < actualPointOrbitSize G c :=
          Fintype.card_pos_iff.mpr (actualPointOrbit_nonempty G c)
        by_cases htwo : 2 ≤ actualPointOrbitSize G c
        · simp [hc, htwo]
          constructor <;> omega
        · have hone : actualPointOrbitSize G c = 1 := by omega
          simp [hc, htwo, hone]
          exact ih
  exact hboth.1

/-- A nontrivial permutation subgroup has a non-singleton coordinate orbit. -/
theorem exists_nonSingleton_actualPointOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) :
    ∃ c : PointOrbitClass G, 2 ≤ actualPointOrbitSize G c := by
  classical
  have hlt : (⊥ : Subgroup (Equiv.Perm (Fin n))) < G := bot_lt_iff_ne_bot.mpr hG
  obtain ⟨σ, hσG, hσbot⟩ := SetLike.exists_of_lt hlt
  have hσne : σ ≠ 1 := by simpa using hσbot
  obtain ⟨i, hi⟩ : ∃ i : Fin n, σ i ≠ i := by
    by_contra h
    push_neg at h
    apply hσne
    exact Equiv.ext h
  let c : PointOrbitClass G := Quotient.mk (pointOrbitSetoid G) i
  let e : Fin 2 → actualPointOrbit G c := fun b =>
    if b = 0 then ⟨i, rfl⟩ else
      ⟨σ i, by
        change Quotient.mk (pointOrbitSetoid G) (σ i) =
          Quotient.mk (pointOrbitSetoid G) i
        exact (Quotient.sound
          (show SamePointOrbit G i (σ i) from ⟨⟨σ, hσG⟩, rfl⟩)).symm⟩
  have he : Function.Injective e := by
    intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simpa [ha, hb]
    · exfalso
      have hv := congrArg Subtype.val hab
      simp [e, ha, hb] at hv
      exact hi hv.symm
    · exfalso
      have hv := congrArg Subtype.val hab
      simp [e, ha, hb] at hv
      exact hi hv
    · apply Fin.ext
      omega
  refine ⟨c, ?_⟩
  simpa [actualPointOrbitSize] using Fintype.card_le_of_injective e he

/-- Every non-singleton orbit contributes at least one to orbit excess. -/
theorem nonSingletonOrbitCount_le_orbitExcess
    (G : Subgroup (Equiv.Perm (Fin n))) :
    nonSingletonOrbitCount G ≤ orbitExcess G := by
  classical
  unfold nonSingletonOrbitCount orbitExcess
  generalize hs : (Finset.univ : Finset (PointOrbitClass G)) = s
  clear hs
  induction s using Finset.induction with
  | empty => simp
  | @insert c s hc ih =>
      by_cases htwo : 2 ≤ actualPointOrbitSize G c
      · simp [hc, htwo]
        omega
      · simp [hc, htwo]
        exact ih.trans (Nat.le_add_left _ _)

/-- For a nontrivial subgroup the exact budget is strictly below twice the
total orbit excess. -/
theorem orbitChainBudget_lt_two_mul_orbitExcess
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) :
    orbitChainBudget G < 2 * orbitExcess G := by
  classical
  rw [orbitChainBudget_eq]
  obtain ⟨c, hc⟩ := exists_nonSingleton_actualPointOrbit G hG
  have hcount : 0 < nonSingletonOrbitCount G := by
    unfold nonSingletonOrbitCount
    rw [← Finset.sum_erase_add Finset.univ
      (fun d : PointOrbitClass G =>
        if 2 ≤ actualPointOrbitSize G d then 1 else 0) (Finset.mem_univ c)]
    simp [hc]
  have hle : nonSingletonOrbitCount G ≤ 2 * orbitExcess G := by
    exact (nonSingletonOrbitCount_le_orbitExcess G).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  omega

/-- Exact Helfgott--Babai applied only to non-singleton factors.  Singleton
orbit factors are the trivial permutation group and have chain length zero. -/
theorem pointOrbitYoung_chainLength_le_orbitChainBudget
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    subgroupChainLength (pointOrbitYoung G) ≤ orbitChainBudget G := by
  classical
  refine (pointOrbitYoung_chainLength_le_sum G).trans ?_
  unfold orbitChainBudget
  have hpoint : ∀ c : PointOrbitClass G,
      subgroupChainLength (Equiv.Perm (actualPointOrbit G c)) ≤
        (if 2 ≤ actualPointOrbitSize G c then
          2 * actualPointOrbitSize G c - 3 else 0) := by
    intro c
    by_cases htwo : 2 ≤ actualPointOrbitSize G c
    · rw [if_pos htwo]
      exact (subgroupChainLength_perm_le_fin (actualPointOrbit G c)).trans
        (subgroupChainLength_perm_fin_le_of_HB HB
          (actualPointOrbitSize G c) htwo)
    · rw [if_neg htwo]
      have hpos : 0 < actualPointOrbitSize G c :=
        Fintype.card_pos_iff.mpr (actualPointOrbit_nonempty G c)
      have hone : actualPointOrbitSize G c = 1 := by omega
      have hcardle : Fintype.card (actualPointOrbit G c) ≤ 1 := by
        simpa [actualPointOrbitSize] using (Nat.le_of_eq hone)
      haveI : Subsingleton (actualPointOrbit G c) :=
        Fintype.card_le_one_iff_subsingleton.mp hcardle
      haveI : Subsingleton (Equiv.Perm (actualPointOrbit G c)) :=
        ⟨fun σ τ => Equiv.ext (fun x => Subsingleton.elim _ _)⟩
      exact Nat.le_zero.mpr
        (subgroupChainLength_eq_zero_of_subsingleton
          (Equiv.Perm (actualPointOrbit G c)))
  generalize hs : (Finset.univ : Finset (PointOrbitClass G)) = s
  clear hs
  induction s using Finset.induction with
  | empty => simp
  | @insert c s hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc]
      exact Nat.add_le_add (hpoint c) ih

end BooleanQ2.DanusIntransitive

import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4AssemblyCore

/-!
# Actual finite unions of full rank profiles

This file supplies the set-theoretic and insertion layer needed to pass from a
single rank orbit to honest unions of rank orbits.  The rows are still Boolean
rows on the original `Fin n`, and every component is an existing actual
`indexedDGe4Profile`; no replacement action is introduced.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq

variable {n d : Nat}

/-- An honest finite union of actual full-rank profile fibres. -/
def indexedDGe4ProfileUnion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (T : Finset (DGe4ProfileIndex G himp d)) : Set (BoolSeq n) :=
  {x | ∃ t ∈ T, x ∈ indexedDGe4Profile G himp d t}

@[simp] theorem mem_indexedDGe4ProfileUnion_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (T : Finset (DGe4ProfileIndex G himp d)) (x : BoolSeq n) :
    x ∈ indexedDGe4ProfileUnion G himp d T ↔
      ∃ t ∈ T, x ∈ indexedDGe4Profile G himp d t := Iff.rfl

/-- The union is invariant under the actual block-system stabilizer. -/
theorem mem_indexedDGe4ProfileUnion_rightAct_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ blockSystemStabilizer G himp)
    (T : Finset (DGe4ProfileIndex G himp d)) (x : BoolSeq n) :
    x.rightAct σ ∈ indexedDGe4ProfileUnion G himp d T ↔
      x ∈ indexedDGe4ProfileUnion G himp d T := by
  constructor
  · rintro ⟨t, ht, hxt⟩
    exact ⟨t, ht, (mem_indexedDGe4Profile_rightAct_iff G himp σ hσ t x).1 hxt⟩
  · rintro ⟨t, ht, hxt⟩
    exact ⟨t, ht, (mem_indexedDGe4Profile_rightAct_iff G himp σ hσ t x).2 hxt⟩

/-- Distinct full-rank fibres are disjoint, stated in the form useful for
finite-union arguments. -/
theorem indexedDGe4Profile_disjoint_of_ne
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    {u v : DGe4ProfileIndex G himp d} (huv : u ≠ v) :
    Disjoint (indexedDGe4Profile G himp d u)
      (indexedDGe4Profile G himp d v) := by
  rw [Set.disjoint_left]
  intro x hxu hxv
  exact huv (indexedDGe4Profile_eq_index_of_mem G himp hxu hxv)

/-- The two-component anchor/tag union used by the low-degree construction. -/
def anchoredIndexedDGe4ProfileUnion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (a t : DGe4ProfileIndex G himp d) : Set (BoolSeq n) :=
  indexedDGe4ProfileUnion G himp d {a, t}

/-- Different nonempty tag fibres give different honest unions with a fixed
anchor.  This is the structural replacement for counting only single rank
orbits. -/
theorem anchoredIndexedDGe4ProfileUnion_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (a : DGe4ProfileIndex G himp d)
    (hne : ∀ t : DGe4ProfileIndex G himp d,
      (indexedDGe4Profile G himp d t).Nonempty) :
    Function.Injective (fun t : {t : DGe4ProfileIndex G himp d // t ≠ a} =>
      anchoredIndexedDGe4ProfileUnion G himp d a t.1) := by
  intro u v huv
  apply Subtype.ext
  obtain ⟨x, hxu⟩ := hne u.1
  have hxleft : x ∈ anchoredIndexedDGe4ProfileUnion G himp d a u.1 :=
    ⟨u.1, by simp, hxu⟩
  have hxright : x ∈ anchoredIndexedDGe4ProfileUnion G himp d a v.1 := by
    exact Eq.mp (congrArg (fun S : Set (BoolSeq n) => x ∈ S) huv) hxleft
  rcases hxright with ⟨t, ht, hxt⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact False.elim (u.2 (indexedDGe4Profile_eq_index_of_mem G himp hxu hxt))
  · exact indexedDGe4Profile_eq_index_of_mem G himp hxu hxt

/-- A nonempty component makes the actual union nonempty. -/
theorem indexedDGe4ProfileUnion_nonempty_of_component
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (T : Finset (DGe4ProfileIndex G himp d))
    {t : DGe4ProfileIndex G himp d} (ht : t ∈ T)
    (hne : (indexedDGe4Profile G himp d t).Nonempty) :
    (indexedDGe4ProfileUnion G himp d T).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, t, ht, hx⟩

/-- Motion is inherited componentwise; in particular a union cannot hide a
row by moving it to an empty or artificial component. -/
theorem indexedDGe4ProfileUnion_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (T : Finset (DGe4ProfileIndex G himp d))
    (hmove : ∀ t ∈ T, ∀ x ∈ indexedDGe4Profile G himp d t,
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) :
    ∀ x ∈ indexedDGe4ProfileUnion G himp d T,
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  rintro x ⟨t, ht, hxt⟩
  exact hmove t ht x hxt

/-- A permutation-invariant separator that cuts one anchor component out of a
union forces every union stabilizer to stabilize that anchor.  Typical
separators are total Boolean weight (components with different first moments).
This avoids any demand that a union stabilizer preserve components a priori. -/
theorem relationStabilizer_indexedDGe4ProfileUnion_le_anchor
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (T : Finset (DGe4ProfileIndex G himp d))
    (a : DGe4ProfileIndex G himp d) (ha : a ∈ T)
    (P : BoolSeq n → Prop)
    (hPinv : ∀ σ : Equiv.Perm (Fin n), ∀ x, P (x.rightAct σ) ↔ P x)
    (hcut : ∀ x ∈ indexedDGe4ProfileUnion G himp d T,
      (P x ↔ x ∈ indexedDGe4Profile G himp d a)) :
    relationStabilizer (indexedDGe4ProfileUnion G himp d T) ≤
      relationStabilizer (indexedDGe4Profile G himp d a) := by
  intro σ hσ x
  have hU : x ∈ indexedDGe4Profile G himp d a →
      x ∈ indexedDGe4ProfileUnion G himp d T := fun hxa => ⟨a, ha, hxa⟩
  have hUσ : x.rightAct σ ∈ indexedDGe4ProfileUnion G himp d T ↔
      x ∈ indexedDGe4ProfileUnion G himp d T := hσ x
  constructor
  · intro hxaσ
    have hxUσ : x.rightAct σ ∈ indexedDGe4ProfileUnion G himp d T :=
      ⟨a, ha, hxaσ⟩
    have hxU := hUσ.mp hxUσ
    exact (hcut x hxU).mp ((hPinv σ x).mp ((hcut (x.rightAct σ) hxUσ).mpr hxaσ))
  · intro hxa
    have hxU := hU hxa
    have hxUσ := hUσ.mpr hxU
    exact (hcut (x.rightAct σ) hxUσ).mp
      ((hPinv σ x).mpr ((hcut x hxU).mpr hxa))

/-- Recognition of one separated anchor passes through to the whole union. -/
theorem relationStabilizer_indexedDGe4ProfileUnion_le_blockSystem_of_anchor
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (T : Finset (DGe4ProfileIndex G himp d))
    (a : DGe4ProfileIndex G himp d) (ha : a ∈ T)
    (P : BoolSeq n → Prop)
    (hPinv : ∀ σ : Equiv.Perm (Fin n), ∀ x, P (x.rightAct σ) ↔ P x)
    (hcut : ∀ x ∈ indexedDGe4ProfileUnion G himp d T,
      (P x ↔ x ∈ indexedDGe4Profile G himp d a))
    (hanchor : relationStabilizer (indexedDGe4Profile G himp d a) ≤
      blockSystemStabilizer G himp) :
    relationStabilizer (indexedDGe4ProfileUnion G himp d T) ≤
      blockSystemStabilizer G himp :=
  (relationStabilizer_indexedDGe4ProfileUnion_le_anchor
    G himp T a ha P hPinv hcut).trans hanchor

/-- Insert the identity on a finite union of actual profile fibres. -/
noncomputable def dGe4ProfileUnionIdentityInsertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (d : Nat)
    (base : BoolSeq n → BoolSeq n)
    (T : Finset (DGe4ProfileIndex G himp d)) : BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ indexedDGe4ProfileUnion G himp d T then x else base x

/-- Union insertion remains a genuine `G`-map. -/
theorem dGe4ProfileUnionIdentityInsertion_isGMap
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hbase : IsGMap G base)
    (T : Finset (DGe4ProfileIndex G himp d)) :
    IsGMap G (dGe4ProfileUnionIdentityInsertion G himp d base T) := by
  classical
  intro σ hσG x
  have hσW : σ ∈ blockSystemStabilizer G himp :=
    le_blockSystemStabilizer G himp hσG
  have hm := mem_indexedDGe4ProfileUnion_rightAct_iff G himp σ hσW T x
  by_cases hx : x ∈ indexedDGe4ProfileUnion G himp d T
  · have hxσ := hm.2 hx
    simp [dGe4ProfileUnionIdentityInsertion, hx, hxσ]
  · have hxσ : x.rightAct σ ∉ indexedDGe4ProfileUnion G himp d T :=
      fun h => hx (hm.1 h)
    simp [dGe4ProfileUnionIdentityInsertion, hx, hxσ, hbase σ hσG x]

/-- With an FPF base, the fixed rows are exactly the honest union. -/
theorem dGe4ProfileUnionIdentityInsertion_fixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hfpf : FixedPointFree base)
    (T : Finset (DGe4ProfileIndex G himp d)) (x : BoolSeq n) :
    dGe4ProfileUnionIdentityInsertion G himp d base T x = x ↔
      x ∈ indexedDGe4ProfileUnion G himp d T := by
  classical
  by_cases hx : x ∈ indexedDGe4ProfileUnion G himp d T
  · simp [dGe4ProfileUnionIdentityInsertion, hx]
  · simp [dGe4ProfileUnionIdentityInsertion, hx, hfpf x]

/-- Every selected channel whose index is outside the inserted union is still
recoverable from a symmetry of the union insertion. -/
theorem mem_Sym_dGe4ProfileChannel_of_unionInsertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n)
    (T : Finset (DGe4ProfileIndex G himp d))
    (u : DGe4ProfileIndex G himp d) (huT : u ∉ T)
    (τ : Equiv.Perm (Fin n)) (hτW : τ ∈ blockSystemStabilizer G himp)
    (hτq : τ ∈ Sym (dGe4ProfileUnionIdentityInsertion G himp d base T)) :
    τ ∈ Sym (dGe4ProfileChannel G himp d base u) := by
  classical
  intro x
  have hu := mem_indexedDGe4Profile_rightAct_iff G himp τ hτW u x
  have hT := mem_indexedDGe4ProfileUnion_rightAct_iff G himp τ hτW T x
  by_cases hxu : x ∈ indexedDGe4Profile G himp d u
  · have hxuτ := hu.2 hxu
    have hxT : x ∉ indexedDGe4ProfileUnion G himp d T := by
      rintro ⟨t, ht, hxt⟩
      exact huT ((indexedDGe4Profile_eq_index_of_mem G himp hxu hxt).symm ▸ ht)
    have hxTτ : x.rightAct τ ∉ indexedDGe4ProfileUnion G himp d T :=
      fun h => hxT (hT.1 h)
    simpa [dGe4ProfileChannel, dGe4ProfileUnionIdentityInsertion,
      hxu, hxuτ, hxT, hxTτ] using hτq x
  · have hxuτ : x.rightAct τ ∉ indexedDGe4Profile G himp d u :=
      fun h => hxu (hu.1 h)
    simp only [dGe4ProfileChannel, if_neg hxuτ, if_neg hxu]
    funext i
    rfl

end BooleanQ2.DanusTransitive

/-
# Faithful singleton support and regular-subset target freedom

The deleted-grid obstruction for a general action uses a non-trivial kernel.
That mechanism is unavailable for the natural `S_n` action on the Boolean
cube: the singleton layer is faithful.  This file records that compensation,
the exact description of targets fixed by a singleton stabilizer, and the
unconditional target-freedom supplied by a regular Boolean subset.

No enumeration and no external exact-orbital-graph hypothesis is used.
-/

import PermGroupBoolean.FixedPointFree.Definitions

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-! ## The singleton layer is faithful -/

/-- Singleton Boolean states distinguish their underlying points. -/
theorem indicator_injective : Function.Injective (indicator : Fin n → BoolSeq n) := by
  intro i j hij
  by_contra hne
  have h := congrFun hij i
  simp [indicator, hne] at h

/-- Every nonidentity coordinate permutation moves a singleton Boolean state.
This is the precise faithfulness compensation absent from the general-action
counterexample. -/
theorem exists_singleton_moved (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∃ i : Fin n, BoolSeq.rightAct (indicator i : BoolSeq n) σ ≠ indicator i := by
  by_contra h
  push_neg at h
  apply hσ
  apply Equiv.ext
  intro i
  have hi := h (σ i)
  rw [indicator_rightAct] at hi
  have heq : σ⁻¹ (σ i) = σ i := indicator_injective hi
  simpa using heq.symm

/-- Pointwise stabilizing the singleton layer forces the identity. -/
theorem eq_one_of_fixes_all_singletons (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, BoolSeq.rightAct (indicator i : BoolSeq n) σ = indicator i) :
    σ = 1 := by
  by_contra hne
  obtain ⟨i, hi⟩ := exists_singleton_moved σ hne
  exact hi (hσ i)

/-- The pointwise stabilizer of the singleton layer in `S_n` is exactly bottom.
Thus no kernel-type new symmetry can survive all singleton-source coordinates. -/
theorem stabPointwise_singletonLayer :
    stabPointwise (Set.range (indicator : Fin n → BoolSeq n)) = ⊥ := by
  apply le_antisymm
  · intro σ hσ
    have hs : σ = 1 := eq_one_of_fixes_all_singletons σ (fun i =>
      hσ (indicator i) ⟨i, rfl⟩)
    simp [hs]
  · exact bot_le

/-! ## Targets allowed by a singleton stabilizer -/

/-- Two coordinates are in the same orbit under the stabilizer in `G` of the
point `a`. -/
def SameSingletonStabilizerOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (a i j : Fin n) : Prop :=
  ∃ g : G, (g : Equiv.Perm (Fin n)) a = a ∧
    (g : Equiv.Perm (Fin n)) i = j

/-- A Boolean target is fixed by the stabilizer of the singleton `a` exactly
when it is constant on every point orbit of that stabilizer.  In powerset
language, the fixed-target space is the powerset of the set of point orbits. -/
theorem fixedBy_singletonStabilizer_iff_constant_on_orbits
    (G : Subgroup (Equiv.Perm (Fin n))) (a : Fin n) (y : BoolSeq n) :
    (∀ g : G, (g : Equiv.Perm (Fin n)) a = a →
      y.rightAct (g : Equiv.Perm (Fin n)) = y) ↔
      ∀ i j, SameSingletonStabilizerOrbit G a i j → y i = y j := by
  constructor
  · intro h i j ⟨g, hga, hgij⟩
    have hy := congrFun (h g hga) i
    simpa [hgij] using hy.symm
  · intro h g hga
    funext i
    exact (h i ((g : Equiv.Perm (Fin n)) i) ⟨g, hga, rfl⟩).symm

/-! ## A regular Boolean subset supplies an unrestricted target coordinate -/

/-- `A` is a regular Boolean subset for `G`: its stabilizer in `G` is trivial. -/
def IsRegularSubset (G : Subgroup (Equiv.Perm (Fin n))) (A : BoolSeq n) : Prop :=
  ∀ g : G, A.rightAct (g : Equiv.Perm (Fin n)) = A → g = 1

/-- On a regular source, every Boolean state is an admissible equivariant target:
the stabilizer preorder imposes no restriction at all. -/
theorem regularSubset_le_every_target
    (G : Subgroup (Equiv.Perm (Fin n))) {A : BoolSeq n}
    (hA : IsRegularSubset G A) (y : BoolSeq n) :
    BoolSeq.le G A y := by
  rw [BoolSeq.le_iff_rightAct]
  intro g hAg
  have hg : g = 1 := hA g hAg
  subst g
  simp

/-- Orbit coordinates of a regular subset are unique. -/
theorem regularSubset_orbit_coordinate_unique
    (G : Subgroup (Equiv.Perm (Fin n))) {A : BoolSeq n}
    (hA : IsRegularSubset G A) {g h : G}
    (heq : A.rightAct (g : Equiv.Perm (Fin n)) =
      A.rightAct (h : Equiv.Perm (Fin n))) :
    g = h := by
  have hfix : A.rightAct ((g * h⁻¹ : G) : Equiv.Perm (Fin n)) = A := by
    rw [show ((g * h⁻¹ : G) : Equiv.Perm (Fin n)) =
      (g : Equiv.Perm (Fin n)) * (h : Equiv.Perm (Fin n))⁻¹ by rfl]
    rw [BoolSeq.rightAct_mul, heq, ← BoolSeq.rightAct_mul]
    simp
  have hone := hA (g * h⁻¹) hfix
  exact (mul_inv_eq_one.mp hone)

/-- Transport an arbitrary target `y` over the regular orbit of `A`.  Outside
that orbit the value is irrelevant and is set to zero. -/
noncomputable def regularOrbitLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (A y : BoolSeq n) :
    BoolSeq n → BoolSeq n := fun z => by
  classical
  exact
  if hz : z ∈ BoolSeq.RightOrbit G A then
    y.rightAct ((Classical.choose hz : G) : Equiv.Perm (Fin n))
  else BoolSeq.zero

/-- The regular-orbit label really takes the prescribed transported value;
regularity removes all dependence on the chosen orbit coordinate. -/
theorem regularOrbitLabel_apply
    (G : Subgroup (Equiv.Perm (Fin n))) {A : BoolSeq n}
    (hA : IsRegularSubset G A) (y : BoolSeq n) (g : G) :
    regularOrbitLabel G A y (A.rightAct (g : Equiv.Perm (Fin n))) =
      y.rightAct (g : Equiv.Perm (Fin n)) := by
  let hz : A.rightAct (g : Equiv.Perm (Fin n)) ∈ BoolSeq.RightOrbit G A := ⟨g, rfl⟩
  rw [regularOrbitLabel, dif_pos hz]
  have hc := Classical.choose_spec hz
  have hcoord : (Classical.choose hz : G) = g :=
    regularSubset_orbit_coordinate_unique G hA hc.symm
  rw [hcoord]

/-- Arbitrary target choice on a regular orbit extends equivariantly along that
orbit. -/
theorem regularOrbitLabel_equivariant
    (G : Subgroup (Equiv.Perm (Fin n))) {A : BoolSeq n}
    (hA : IsRegularSubset G A) (y : BoolSeq n) (g h : G) :
    regularOrbitLabel G A y
        ((A.rightAct (g : Equiv.Perm (Fin n))).rightAct (h : Equiv.Perm (Fin n))) =
      (regularOrbitLabel G A y (A.rightAct (g : Equiv.Perm (Fin n)))).rightAct
        (h : Equiv.Perm (Fin n)) := by
  rw [← BoolSeq.rightAct_mul]
  rw [show (g : Equiv.Perm (Fin n)) * (h : Equiv.Perm (Fin n)) =
    ((g * h : G) : Equiv.Perm (Fin n)) by rfl]
  rw [regularOrbitLabel_apply G hA y (g * h), regularOrbitLabel_apply G hA y g]
  exact BoolSeq.rightAct_mul y (g : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin n))

/-- Choosing `y ≠ A` makes the whole transported regular-orbit component
fixed-point-free. -/
theorem regularOrbitLabel_fixedPointFree
    (G : Subgroup (Equiv.Perm (Fin n))) {A y : BoolSeq n}
    (hA : IsRegularSubset G A) (hy : y ≠ A) (g : G) :
    regularOrbitLabel G A y (A.rightAct (g : Equiv.Perm (Fin n))) ≠
      A.rightAct (g : Equiv.Perm (Fin n)) := by
  rw [regularOrbitLabel_apply G hA y g]
  intro heq
  apply hy
  have h := congrArg (fun z => z.rightAct ((g⁻¹ : G) : Equiv.Perm (Fin n))) heq
  simpa [← BoolSeq.rightAct_mul] using h

/-- A regular subset and any distinct active target give an actual active
fixed-point-free label component.  This is the direct interface to the
recoverability pipeline; no orbital-graph exactness or marker supply is
assumed. -/
noncomputable def activeLabelOfRegularSubset
    (G : Subgroup (Equiv.Perm (Fin n))) (A y : BoolSeq n)
    (hA : IsRegularSubset G A) (hAout : A ∉ fullyFixed G)
    (hyout : y ∉ fullyFixed G) (hy : y ≠ A) :
    ActiveFixedPointFreeLabel G where
  source := BoolSeq.RightOrbit G A
  label := regularOrbitLabel G A y
  source_outside := by
    rintro z ⟨g, rfl⟩ hzfixed
    apply hAout
    have hzback : (A.rightAct (g : Equiv.Perm (Fin n))).rightAct
        ((g⁻¹ : G) : Equiv.Perm (Fin n)) ∈ fullyFixed G := by
      intro τ hτ
      have hginv : ((g⁻¹ : G) : Equiv.Perm (Fin n)) ∈ G := (g⁻¹).property
      have hprod : ((g⁻¹ : G) : Equiv.Perm (Fin n)) * τ ∈ G :=
        G.mul_mem hginv hτ
      rw [← BoolSeq.rightAct_mul, hzfixed _ hprod, hzfixed _ hginv]
    simpa [← BoolSeq.rightAct_mul] using hzback
  source_invariant := by
    rintro z ⟨g, rfl⟩ σ hσ
    refine ⟨g * ⟨σ, hσ⟩, ?_⟩
    rw [show ((g * ⟨σ, hσ⟩ : G) : Equiv.Perm (Fin n)) =
      (g : Equiv.Perm (Fin n)) * σ by rfl]
    exact BoolSeq.rightAct_mul A (g : Equiv.Perm (Fin n)) σ
  source_transitive := by
    rintro x ⟨g, rfl⟩ z ⟨h, rfl⟩
    refine ⟨g⁻¹ * h, ?_⟩
    rw [show ((g⁻¹ * h : G) : Equiv.Perm (Fin n)) =
      (g : Equiv.Perm (Fin n))⁻¹ * (h : Equiv.Perm (Fin n)) by rfl]
    simp [← BoolSeq.rightAct_mul]
  equivariant := by
    rintro σ hσ z ⟨g, rfl⟩
    exact regularOrbitLabel_equivariant G hA y g ⟨σ, hσ⟩
  fixedPointFree := by
    rintro z ⟨g, rfl⟩
    exact regularOrbitLabel_fixedPointFree G hA hy g
  active := by
    refine ⟨A, BoolSeq.self_mem_rightOrbit G A, ?_⟩
    have hlabel := regularOrbitLabel_apply G hA y (1 : G)
    simp at hlabel
    rw [hlabel]
    exact hyout

end PermGroupBoolean.FixedPointFree

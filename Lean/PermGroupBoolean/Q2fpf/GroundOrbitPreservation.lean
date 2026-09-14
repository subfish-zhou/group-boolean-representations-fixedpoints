import PermGroupBoolean.Q2fpf.GroundOrbitBlocks
import PermGroupBoolean.Q2fpf.SourceOrbitRelationCut

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- `σ` preserves the ground `G`-orbit of every coordinate of `Fin n`. -/
def PreservesGroundOrbits (G : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  preservesGroundOrbitBlocks G σ

theorem preservesGroundOrbits_iff_mem_outsideStab
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    PreservesGroundOrbits G σ ↔ σ ∈ outsideStab G := by
  simpa [PreservesGroundOrbits] using
    (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ).symm

theorem mem_outsideStab_iff_preservesGroundOrbits
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    σ ∈ outsideStab G ↔ PreservesGroundOrbits G σ := by
  simpa [PreservesGroundOrbits] using
    mem_outsideStab_iff_preservesGroundOrbitBlocks G σ

theorem preservesGroundOrbits_iff_forall_mem_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    PreservesGroundOrbits G σ ↔ ∀ x ∈ fullyFixed G, x.rightAct σ = x := by
  rw [preservesGroundOrbits_iff_mem_outsideStab]
  rfl

/-- The Boolean row of the singleton subset `{i}` of `Fin n`. -/
def groundSingletonRow (i : Fin n) : BoolSeq n := fun j => decide (j = i)

@[simp] theorem groundSingletonRow_apply (i j : Fin n) :
    groundSingletonRow i j = decide (j = i) := rfl

theorem groundSingletonRow_injective : Function.Injective (@groundSingletonRow n) := by
  intro i j hij
  have h := congrFun hij j
  simpa [groundSingletonRow, eq_comm] using h

theorem groundSingletonRow_rightAct
    (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (groundSingletonRow i).rightAct σ = groundSingletonRow (σ⁻¹ i) := by
  funext j
  by_cases h : j = σ⁻¹ i
  · subst h
    simp [groundSingletonRow, BoolSeq.rightAct_apply]
  · have hσ : σ j ≠ i := by
      intro hEq
      apply h
      simpa using congrArg σ.symm hEq
    have hInv : j ≠ (Equiv.symm σ) i := by
      simpa using h
    simp [groundSingletonRow, BoolSeq.rightAct_apply, hInv, hσ]

@[simp] theorem groundSingletonRow_rightAct_image
    (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (groundSingletonRow (σ i)).rightAct σ = groundSingletonRow i := by
  simpa using groundSingletonRow_rightAct (σ i) σ

theorem sameGOrbit_groundSingletonRow_iff_groundOrbitRel
    (G : Subgroup (Equiv.Perm (Fin n))) (i j : Fin n) :
    SameGOrbit G (groundSingletonRow i) (groundSingletonRow j) ↔
      groundOrbitRel G i j := by
  constructor
  · rintro ⟨g, hg⟩
    have hIndex : ((g : Equiv.Perm (Fin n))⁻¹) i = j := by
      apply groundSingletonRow_injective
      simpa [groundSingletonRow_rightAct] using hg
    exact ⟨g⁻¹, hIndex⟩
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    rw [groundSingletonRow_rightAct]
    simp [hg]

theorem mem_sourceOrbit_groundSingletonRow_iff_groundOrbitRel
    (G : Subgroup (Equiv.Perm (Fin n))) (i j : Fin n) :
    groundSingletonRow j ∈ sourceOrbit G (groundSingletonRow i) ↔
      groundOrbitRel G i j := by
  exact
    (mem_sourceOrbit_iff_sameGOrbit G (groundSingletonRow i) (groundSingletonRow j)).trans
      (sameGOrbit_groundSingletonRow_iff_groundOrbitRel G i j)

theorem exists_groundOrbit_failure_of_not_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∉ outsideStab G) :
    ∃ i : Fin n, ¬ groundOrbitRel G i (σ i) := by
  classical
  by_contra hNo
  apply hσ
  rw [mem_outsideStab_iff_preservesGroundOrbits]
  intro i
  by_contra hi
  exact hNo ⟨i, hi⟩

theorem not_sameGOrbit_groundSingletonRow_rightAct_of_groundOrbit_failure
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hFail : ¬ groundOrbitRel G i (σ i)) :
    ¬ SameGOrbit G (groundSingletonRow (σ i))
      ((groundSingletonRow (σ i)).rightAct σ) := by
  intro hSame
  have hMem :
      (groundSingletonRow (σ i)).rightAct σ ∈
        sourceOrbit G (groundSingletonRow (σ i)) :=
    (mem_sourceOrbit_iff_sameGOrbit G
      (groundSingletonRow (σ i))
      ((groundSingletonRow (σ i)).rightAct σ)).2 hSame
  have hRel : groundOrbitRel G (σ i) i := by
    rw [groundSingletonRow_rightAct_image] at hMem
    exact (mem_sourceOrbit_groundSingletonRow_iff_groundOrbitRel G (σ i) i).1 hMem
  exact hFail (groundOrbitRel_symm hRel)

theorem rightAct_not_mem_sourceOrbit_groundSingletonRow_of_groundOrbit_failure
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hFail : ¬ groundOrbitRel G i (σ i)) :
    (groundSingletonRow (σ i)).rightAct σ ∉
      sourceOrbit G (groundSingletonRow (σ i)) := by
  intro hMem
  exact
    not_sameGOrbit_groundSingletonRow_rightAct_of_groundOrbit_failure
      (G := G) (σ := σ) (i := i) hFail
      ((mem_sourceOrbit_iff_sameGOrbit G
        (groundSingletonRow (σ i))
        ((groundSingletonRow (σ i)).rightAct σ)).1 hMem)

theorem not_mem_sourceOrbitRelationStabilizer_groundSingletonRow_of_groundOrbit_failure
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hFail : ¬ groundOrbitRel G i (σ i)) :
    σ ∉ sourceOrbitRelationStabilizer G (groundSingletonRow (σ i)) := by
  exact
    not_mem_sourceOrbitRelationStabilizer_of_not_sameGOrbit_rightAct
      (G := G) (x := groundSingletonRow (σ i)) (σ := σ)
      (not_sameGOrbit_groundSingletonRow_rightAct_of_groundOrbit_failure
        (G := G) (σ := σ) (i := i) hFail)

theorem exists_groundSingletonRow_move_out_and_relation_cut_of_not_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∉ outsideStab G) :
    ∃ i : Fin n, ∃ x : BoolSeq n,
      x = groundSingletonRow (σ i) ∧
      ¬ groundOrbitRel G i (σ i) ∧
      x.rightAct σ = groundSingletonRow i ∧
      ¬ SameGOrbit G x (x.rightAct σ) ∧
      x.rightAct σ ∉ sourceOrbit G x ∧
      σ ∉ sourceOrbitRelationStabilizer G x := by
  rcases exists_groundOrbit_failure_of_not_mem_outsideStab (G := G) (σ := σ) hσ with
    ⟨i, hFail⟩
  refine ⟨i, groundSingletonRow (σ i), rfl, hFail, ?_, ?_, ?_, ?_⟩
  · exact groundSingletonRow_rightAct_image i σ
  · exact
      not_sameGOrbit_groundSingletonRow_rightAct_of_groundOrbit_failure
        (G := G) (σ := σ) (i := i) hFail
  · exact
      rightAct_not_mem_sourceOrbit_groundSingletonRow_of_groundOrbit_failure
        (G := G) (σ := σ) (i := i) hFail
  · exact
      not_mem_sourceOrbitRelationStabilizer_groundSingletonRow_of_groundOrbit_failure
        (G := G) (σ := σ) (i := i) hFail

end PermGroupBoolean.Q2fpf

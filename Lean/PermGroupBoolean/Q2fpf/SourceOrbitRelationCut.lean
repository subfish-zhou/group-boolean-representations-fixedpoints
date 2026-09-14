import PermGroupBoolean.Q2fpf.SourceOrbitIntertwining
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The ordinary relation stabilizer of the concrete source orbit `Gx`. -/
def sourceOrbitRelationStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  relationStabilizer (sourceOrbit G x)

@[simp] theorem mem_sourceOrbitRelationStabilizer_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ sourceOrbitRelationStabilizer G x ↔
      ∀ A : BoolSeq n, A ∈ sourceOrbit G x ↔ A.rightAct σ ∈ sourceOrbit G x :=
  Iff.rfl

/-- Every group element stabilizes its own source orbit as an ordinary
relation. -/
theorem subgroup_le_sourceOrbitRelationStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    G ≤ sourceOrbitRelationStabilizer G x := by
  intro σ hσ A
  constructor
  · intro hA
    exact sourceOrbit_rightAct_mem (G := G) (x := x) (y := A) hA hσ
  · intro hAσ
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    have hBack :
        (A.rightAct σ).rightAct σ⁻¹ ∈ sourceOrbit G x :=
      sourceOrbit_rightAct_mem (G := G) (x := x) (y := A.rightAct σ) hAσ hσinv
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem sameGOrbit_rightAct_of_mem_sourceOrbitRelationStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sourceOrbitRelationStabilizer G x) :
    SameGOrbit G x (x.rightAct σ) := by
  exact (mem_sourceOrbit_iff_sameGOrbit G x (x.rightAct σ)).1
    ((hσ x).1 (self_mem_sourceOrbit G x))

theorem not_mem_sourceOrbitRelationStabilizer_of_rightAct_not_mem_sourceOrbit
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hMove : x.rightAct σ ∉ sourceOrbit G x) :
    σ ∉ sourceOrbitRelationStabilizer G x := by
  intro hσ
  exact hMove ((hσ x).1 (self_mem_sourceOrbit G x))

theorem not_mem_sourceOrbitRelationStabilizer_of_not_sameGOrbit_rightAct
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hMove : ¬ SameGOrbit G x (x.rightAct σ)) :
    σ ∉ sourceOrbitRelationStabilizer G x := by
  apply not_mem_sourceOrbitRelationStabilizer_of_rightAct_not_mem_sourceOrbit
  intro hxσ
  exact hMove ((mem_sourceOrbit_iff_sameGOrbit G x (x.rightAct σ)).1 hxσ)

/-- Honest witness decomposition of a failed orbit-partition intertwining: one
direction of the defining iff fails for some explicit pair. -/
theorem exists_orbitPartitionFailureWitness_of_not_OrbitPartitionDescends
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hDesc : ¬ OrbitPartitionDescends G σ) :
    ∃ x y : BoolSeq n,
      (SameGOrbit G (x.rightAct σ) (y.rightAct σ) ∧ ¬ SameGOrbit G x y) ∨
        (SameGOrbit G x y ∧ ¬ SameGOrbit G (x.rightAct σ) (y.rightAct σ)) := by
  classical
  by_contra hNo
  apply hDesc
  intro x y
  by_cases hMoved : SameGOrbit G (x.rightAct σ) (y.rightAct σ)
  · by_cases hBase : SameGOrbit G x y
    · exact iff_of_true hMoved hBase
    · exfalso
      exact hNo ⟨x, y, Or.inl ⟨hMoved, hBase⟩⟩
  · by_cases hBase : SameGOrbit G x y
    · exfalso
      exact hNo ⟨x, y, Or.inr ⟨hBase, hMoved⟩⟩
    · exact iff_of_false hMoved hBase

theorem not_mem_sourceOrbitRelationStabilizer_of_orbitPartitionFailure
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hFail :
      (SameGOrbit G (x.rightAct σ) (y.rightAct σ) ∧ ¬ SameGOrbit G x y) ∨
        (SameGOrbit G x y ∧ ¬ SameGOrbit G (x.rightAct σ) (y.rightAct σ))) :
    σ ∉ sourceOrbitRelationStabilizer G x := by
  intro hσ
  have hxσ : SameGOrbit G x (x.rightAct σ) :=
    sameGOrbit_rightAct_of_mem_sourceOrbitRelationStabilizer hσ
  rcases hFail with hMoved | hMoved
  · rcases hMoved with ⟨hxyσ, hNotXY⟩
    have hyσ : SameGOrbit G x (y.rightAct σ) :=
      sameGOrbit_trans hxσ hxyσ
    have hyσMem : y.rightAct σ ∈ sourceOrbit G x :=
      (mem_sourceOrbit_iff_sameGOrbit G x (y.rightAct σ)).2 hyσ
    have hyMem : y ∈ sourceOrbit G x := (hσ y).2 hyσMem
    exact hNotXY ((mem_sourceOrbit_iff_sameGOrbit G x y).1 hyMem)
  · rcases hMoved with ⟨hxy, hNotXYσ⟩
    have hyMem : y ∈ sourceOrbit G x :=
      (mem_sourceOrbit_iff_sameGOrbit G x y).2 hxy
    have hyσMem : y.rightAct σ ∈ sourceOrbit G x := (hσ y).1 hyMem
    have hyσ : SameGOrbit G x (y.rightAct σ) :=
      (mem_sourceOrbit_iff_sameGOrbit G x (y.rightAct σ)).1 hyσMem
    have hxyσ : SameGOrbit G (x.rightAct σ) (y.rightAct σ) :=
      sameGOrbit_trans (sameGOrbit_symm hxσ) hyσ
    exact hNotXYσ hxyσ

theorem orbitPartitionDescends_of_forall_mem_sourceOrbitRelationStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hAll : ∀ x : BoolSeq n, σ ∈ sourceOrbitRelationStabilizer G x) :
    OrbitPartitionDescends G σ := by
  intro x y
  have hxσ : SameGOrbit G x (x.rightAct σ) :=
    sameGOrbit_rightAct_of_mem_sourceOrbitRelationStabilizer (hAll x)
  have hyσ : SameGOrbit G y (y.rightAct σ) :=
    sameGOrbit_rightAct_of_mem_sourceOrbitRelationStabilizer (hAll y)
  constructor
  · intro hxyσ
    exact sameGOrbit_trans hxσ
      (sameGOrbit_trans hxyσ (sameGOrbit_symm hyσ))
  · intro hxy
    exact sameGOrbit_trans (sameGOrbit_symm hxσ)
      (sameGOrbit_trans hxy hyσ)

/-- From a failed orbit-partition intertwining, extract an explicit pair
`x y` witnessing the failed iff together with the concrete orbit relation cut
at `sourceOrbit G x`. -/
theorem exists_sourceOrbitRelationCut_of_not_OrbitPartitionDescends
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hDesc : ¬ OrbitPartitionDescends G σ) :
    ∃ x y : BoolSeq n,
      ((SameGOrbit G (x.rightAct σ) (y.rightAct σ) ∧ ¬ SameGOrbit G x y) ∨
        (SameGOrbit G x y ∧ ¬ SameGOrbit G (x.rightAct σ) (y.rightAct σ))) ∧
      σ ∉ sourceOrbitRelationStabilizer G x := by
  rcases exists_orbitPartitionFailureWitness_of_not_OrbitPartitionDescends hDesc with
    ⟨x, y, hFail⟩
  exact ⟨x, y, hFail,
    not_mem_sourceOrbitRelationStabilizer_of_orbitPartitionFailure hFail⟩

theorem exists_not_mem_sourceOrbitRelationStabilizer_of_not_OrbitPartitionDescends
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hDesc : ¬ OrbitPartitionDescends G σ) :
    ∃ x : BoolSeq n, σ ∉ sourceOrbitRelationStabilizer G x := by
  rcases exists_sourceOrbitRelationCut_of_not_OrbitPartitionDescends hDesc with
    ⟨x, y, hFail, hCut⟩
  exact ⟨x, hCut⟩

theorem sourceOrbit_eq_of_sameGOrbit
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) :
    sourceOrbit G x = sourceOrbit G y := by
  ext z
  rw [mem_sourceOrbit_iff_sameGOrbit, mem_sourceOrbit_iff_sameGOrbit]
  constructor
  · intro hz
    exact sameGOrbit_trans (sameGOrbit_symm hxy) hz
  · intro hz
    exact sameGOrbit_trans hxy hz

theorem sourceOrbit_eq_sourceOrbit_complement_of_sameGOrbit_complement
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hxComp : SameGOrbit G x x.complement) :
    sourceOrbit G x = sourceOrbit G x.complement :=
  sourceOrbit_eq_of_sameGOrbit hxComp

theorem mem_sourceOrbit_iff_mem_sourceOrbit_complement_of_sameGOrbit_complement
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hxComp : SameGOrbit G x x.complement) (y : BoolSeq n) :
    y ∈ sourceOrbit G x ↔ y.complement ∈ sourceOrbit G x := by
  calc
    y ∈ sourceOrbit G x ↔ y ∈ sourceOrbit G x.complement := by
      rw [sourceOrbit_eq_sourceOrbit_complement_of_sameGOrbit_complement hxComp]
    _ ↔ y.complement ∈ sourceOrbit G x := by
      simpa using (mem_sourceOrbit_complement_iff G x y)

/-- A self-complementary source orbit is closed under pointwise complement. -/
theorem sourceOrbit_complement_closed_of_sameGOrbit_complement
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hxComp : SameGOrbit G x x.complement) :
    BoolSeq.complement '' sourceOrbit G x = sourceOrbit G x := by
  calc
    BoolSeq.complement '' sourceOrbit G x = sourceOrbit G x.complement := by
      symm
      exact sourceOrbit_complement_image G x
    _ = sourceOrbit G x := by
      simpa using
        (sourceOrbit_eq_sourceOrbit_complement_of_sameGOrbit_complement
          (G := G) (x := x) hxComp).symm

/-- Exact ordinary source-orbit relation stabilizers feed directly into the
existing primitive relation compiler endpoint. -/
theorem FPFRepresentable_of_sourceOrbitRelationStabilizer_eq
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hExact : sourceOrbitRelationStabilizer G x = G) :
    FPFRepresentable G := by
  simpa [sourceOrbitRelationStabilizer] using
    (FPFRepresentable_of_relationStabilizer_eq (G := G)
      (R := sourceOrbit G x) hExact)

end PermGroupBoolean.Q2fpf

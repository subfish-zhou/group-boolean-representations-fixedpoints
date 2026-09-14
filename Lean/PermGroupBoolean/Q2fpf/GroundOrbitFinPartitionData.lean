import Mathlib.Data.Fintype.EquivFin
import PermGroupBoolean.Q2fpf.GroundOrbitBlocks

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Setoid on `Fin n` induced by the existing ground-orbit relation. -/
def groundOrbitSetoid (G : Subgroup (Equiv.Perm (Fin n))) : Setoid (Fin n) where
  r := groundOrbitRel G
  iseqv := ⟨groundOrbitRel_refl G, @groundOrbitRel_symm _ G, @groundOrbitRel_trans _ G⟩

/-- Quotient of ground coordinates by `G`-orbits. -/
abbrev GroundOrbitQuotient (G : Subgroup (Equiv.Perm (Fin n))) :=
  Quotient (groundOrbitSetoid G)

noncomputable instance groundOrbitQuotientFintype
    (G : Subgroup (Equiv.Perm (Fin n))) : Fintype (GroundOrbitQuotient G) := by
  classical
  exact Fintype.ofFinite _

/-- Standard finite numbering of the ground-orbit quotient. -/
noncomputable def groundOrbitQuotientEquivFin
    (G : Subgroup (Equiv.Perm (Fin n))) :
    GroundOrbitQuotient G ≃ Fin (Fintype.card (GroundOrbitQuotient G)) :=
  Fintype.equivFin (GroundOrbitQuotient G)

/-- Canonical block index of a coordinate, obtained from the finite numbering of
the ground-orbit quotient. -/
noncomputable def groundOrbitBlockIndex
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fin n → Fin (Fintype.card (GroundOrbitQuotient G)) :=
  fun i => groundOrbitQuotientEquivFin G ⟦i⟧

/-- The indexed block attached to a finite ground-orbit quotient label. -/
def groundOrbitIndexedBlock
    (G : Subgroup (Equiv.Perm (Fin n)))
    (b : Fin (Fintype.card (GroundOrbitQuotient G))) : Set (Fin n) :=
  {i | groundOrbitBlockIndex G i = b}

theorem groundOrbitQuotient_eq_iff_groundOrbitRel
    (G : Subgroup (Equiv.Perm (Fin n))) {i j : Fin n} :
    ((⟦i⟧ : GroundOrbitQuotient G) = ⟦j⟧) ↔ groundOrbitRel G i j := by
  constructor
  · intro hij
    exact Quotient.exact hij
  · intro hij
    exact Quotient.sound hij

theorem groundOrbitBlockIndex_eq_iff_groundOrbitRel
    (G : Subgroup (Equiv.Perm (Fin n))) {i j : Fin n} :
    groundOrbitBlockIndex G i = groundOrbitBlockIndex G j ↔ groundOrbitRel G i j := by
  classical
  let e := groundOrbitQuotientEquivFin G
  change e ⟦i⟧ = e ⟦j⟧ ↔ groundOrbitRel G i j
  constructor
  · intro hij
    exact Quotient.exact (e.injective hij)
  · intro hij
    exact congrArg e (Quotient.sound hij)

theorem mem_groundOrbitIndexedBlock_iff_groundOrbitRel
    (G : Subgroup (Equiv.Perm (Fin n)))
    {i j : Fin n} :
    i ∈ groundOrbitIndexedBlock G (groundOrbitBlockIndex G j) ↔ groundOrbitRel G i j := by
  change groundOrbitBlockIndex G i = groundOrbitBlockIndex G j ↔ groundOrbitRel G i j
  exact groundOrbitBlockIndex_eq_iff_groundOrbitRel G

theorem groundOrbitIndexedBlock_eq_groundOrbitBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    groundOrbitIndexedBlock G (groundOrbitBlockIndex G i) = groundOrbitBlock G i := by
  ext j
  constructor
  · intro hj
    exact groundOrbitRel_symm <|
      (groundOrbitBlockIndex_eq_iff_groundOrbitRel G).1 hj
  · intro hij
    exact (groundOrbitBlockIndex_eq_iff_groundOrbitRel G).2 <|
      groundOrbitRel_symm hij

/-- Finite partition data extracted from the quotient of `Fin n` by
`groundOrbitRel G`. The structure is independent from later hooked-seal
packaging, but already exposes the precise orbit/block correspondence. -/
structure GroundOrbitFinPartitionData
    (G : Subgroup (Equiv.Perm (Fin n))) where
  m : ℕ
  block : Fin m → Set (Fin n)
  blockIndex : Fin n → Fin m
  mem_block_iff : ∀ b i, i ∈ block b ↔ blockIndex i = b
  blockIndex_eq_iff_groundOrbitRel :
    ∀ i j, blockIndex i = blockIndex j ↔ groundOrbitRel G i j
  block_nonempty : ∀ b, Set.Nonempty (block b)
  block_stable : ∀ σ ∈ G, ∀ i, blockIndex (σ i) = blockIndex i
  blockPreserving_mem_outsideStab :
    ∀ σ : Equiv.Perm (Fin n),
      (∀ i, blockIndex (σ i) = blockIndex i) → σ ∈ outsideStab G

namespace GroundOrbitFinPartitionData

theorem block_eq_groundOrbitBlock
    {G : Subgroup (Equiv.Perm (Fin n))}
    (d : GroundOrbitFinPartitionData G) (i : Fin n) :
    d.block (d.blockIndex i) = groundOrbitBlock G i := by
  ext j
  constructor
  · intro hj
    exact groundOrbitRel_symm <|
      (d.blockIndex_eq_iff_groundOrbitRel j i).1 <|
        (d.mem_block_iff (d.blockIndex i) j).1 hj
  · intro hij
    exact (d.mem_block_iff (d.blockIndex i) j).2 <|
      (d.blockIndex_eq_iff_groundOrbitRel j i).2 <|
        groundOrbitRel_symm hij

end GroundOrbitFinPartitionData

/-- Canonical finite partition data attached to the ground-orbit quotient. -/
noncomputable def groundOrbitFinPartitionData
    (G : Subgroup (Equiv.Perm (Fin n))) :
    GroundOrbitFinPartitionData G := by
  classical
  let e := groundOrbitQuotientEquivFin G
  refine
    { m := Fintype.card (GroundOrbitQuotient G)
      block := groundOrbitIndexedBlock G
      blockIndex := groundOrbitBlockIndex G
      mem_block_iff := ?_
      blockIndex_eq_iff_groundOrbitRel := ?_
      block_nonempty := ?_
      block_stable := ?_
      blockPreserving_mem_outsideStab := ?_ }
  · intro b i
    rfl
  · intro i j
    exact groundOrbitBlockIndex_eq_iff_groundOrbitRel G
  · intro b
    let q : GroundOrbitQuotient G := e.symm b
    refine ⟨q.out, ?_⟩
    change e ⟦q.out⟧ = b
    rw [Quotient.out_eq, e.apply_symm_apply]
  · intro σ hσ i
    exact (groundOrbitBlockIndex_eq_iff_groundOrbitRel G).2 <|
      groundOrbitRel_symm ⟨⟨σ, hσ⟩, rfl⟩
  · intro σ hσ
    rw [mem_outsideStab_iff_preservesGroundOrbitBlocks]
    intro i
    exact groundOrbitRel_symm <|
      (groundOrbitBlockIndex_eq_iff_groundOrbitRel G).1 (hσ i)

theorem groundOrbitFinPartitionData_blockIndex_eq_iff_groundOrbitRel
    (G : Subgroup (Equiv.Perm (Fin n))) {i j : Fin n} :
    (groundOrbitFinPartitionData G).blockIndex i =
        (groundOrbitFinPartitionData G).blockIndex j ↔
      groundOrbitRel G i j :=
  (groundOrbitFinPartitionData G).blockIndex_eq_iff_groundOrbitRel i j

theorem groundOrbitFinPartitionData_block_stable
    (G : Subgroup (Equiv.Perm (Fin n))) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ G) (i : Fin n) :
    (groundOrbitFinPartitionData G).blockIndex (σ i) =
      (groundOrbitFinPartitionData G).blockIndex i :=
  (groundOrbitFinPartitionData G).block_stable σ hσ i

theorem groundOrbitFinPartitionData_blockPreserving_mem_outsideStab
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, (groundOrbitFinPartitionData G).blockIndex (σ i) =
      (groundOrbitFinPartitionData G).blockIndex i) :
    σ ∈ outsideStab G :=
  (groundOrbitFinPartitionData G).blockPreserving_mem_outsideStab σ hσ

theorem exists_GroundOrbitFinPartitionData
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Nonempty (GroundOrbitFinPartitionData G) :=
  ⟨groundOrbitFinPartitionData G⟩

end PermGroupBoolean.Q2fpf

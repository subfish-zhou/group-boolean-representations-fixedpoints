import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set
import PermGroupBoolean.Q2fpf.BlockDiagonalGoursatProducer
import PermGroupBoolean.Q2fpf.LiteralConjugacyTransport

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false

abbrev CoordinatePerm (n : ℕ) := Equiv.Perm (Fin n)

variable {N : ℕ}

/-- The left side of the invariant binary partition. -/
abbrev LeftSubtype (U : Set (Fin N)) := U

/-- The right side of the invariant binary partition, written as the complement
subtype so it matches `Set.sumCompl`. -/
abbrev RightSubtype (U : Set (Fin N)) := {x // x ∉ U}

noncomputable instance leftSubtypeFintype (U : Set (Fin N)) :
    Fintype (LeftSubtype U) :=
  Fintype.ofFinite _

noncomputable instance rightSubtypeFintype (U : Set (Fin N)) :
    Fintype (RightSubtype U) :=
  Fintype.ofFinite _

/-- The cardinality of the invariant left block. -/
noncomputable def leftCard (U : Set (Fin N)) : ℕ :=
  Fintype.card (LeftSubtype U)

/-- The cardinality of the invariant right block. -/
noncomputable def rightCard (U : Set (Fin N)) : ℕ :=
  Fintype.card (RightSubtype U)

theorem leftCard_eq_natCard (U : Set (Fin N)) :
    leftCard U = Nat.card {x // x ∈ U} := by
  classical
  rw [leftCard, Nat.card_eq_fintype_card]

theorem rightCard_eq_natCard (U : Set (Fin N)) :
    rightCard U = Nat.card {x // x ∉ U} := by
  classical
  rw [rightCard, Nat.card_eq_fintype_card]

/-- A finite coordinate chart for the left block. -/
noncomputable def leftChart (U : Set (Fin N)) :
    LeftSubtype U ≃ Fin (leftCard U) :=
  Fintype.equivFin (LeftSubtype U)

/-- A finite coordinate chart for the right block. -/
noncomputable def rightChart (U : Set (Fin N)) :
    RightSubtype U ≃ Fin (rightCard U) :=
  Fintype.equivFin (RightSubtype U)

/-- The combined chart obtained by splitting `Fin N` into `U ⊕ Uᶜ`,
numbering both halves, and then reassembling them as `Fin (m + n)`. -/
noncomputable def combinedChart (U : Set (Fin N)) :
    Fin N ≃ Fin (leftCard U + rightCard U) := by
  classical
  exact
    (Equiv.Set.sumCompl U).symm.trans
      ((Equiv.sumCongr (leftChart U) (rightChart U)).trans
        (finSumFinEquiv (m := leftCard U) (n := rightCard U)))

theorem combinedChart_apply_of_mem
    (U : Set (Fin N)) {x : Fin N} (hx : x ∈ U) :
    combinedChart U x =
      Fin.castAdd (rightCard U) (leftChart U ⟨x, hx⟩) := by
  classical
  change
    finSumFinEquiv
        (((leftChart U).sumCongr (rightChart U))
          ((Equiv.Set.sumCompl U).symm x)) =
      Fin.castAdd (rightCard U) (leftChart U ⟨x, hx⟩)
  rw [Equiv.Set.sumCompl_symm_apply_of_mem hx]
  simp [finSumFinEquiv_apply_left]

theorem combinedChart_apply_of_notMem
    (U : Set (Fin N)) {x : Fin N} (hx : x ∉ U) :
    combinedChart U x =
      Fin.natAdd (leftCard U) (rightChart U ⟨x, hx⟩) := by
  classical
  change
    finSumFinEquiv
        (((leftChart U).sumCongr (rightChart U))
          ((Equiv.Set.sumCompl U).symm x)) =
      Fin.natAdd (leftCard U) (rightChart U ⟨x, hx⟩)
  rw [Equiv.Set.sumCompl_symm_apply_of_notMem hx]
  simp [finSumFinEquiv_apply_right]

theorem combinedChart_symm_apply_castAdd
    (U : Set (Fin N)) (i : Fin (leftCard U)) :
    (combinedChart U).symm (Fin.castAdd (rightCard U) i) =
      ((leftChart U).symm i : Fin N) := by
  apply (combinedChart U).injective
  simp [combinedChart_apply_of_mem, ((leftChart U).symm i).2]

theorem combinedChart_symm_apply_natAdd
    (U : Set (Fin N)) (j : Fin (rightCard U)) :
    (combinedChart U).symm (Fin.natAdd (leftCard U) j) =
      ((rightChart U).symm j : Fin N) := by
  apply (combinedChart U).injective
  simp [combinedChart_apply_of_notMem, ((rightChart U).symm j).2]

theorem combinedChart_symm_apply_castAdd_mem
    (U : Set (Fin N)) (i : Fin (leftCard U)) :
    (combinedChart U).symm (Fin.castAdd (rightCard U) i) ∈ U := by
  rw [combinedChart_symm_apply_castAdd (U := U) i]
  exact ((leftChart U).symm i).2

theorem combinedChart_symm_apply_natAdd_notMem
    (U : Set (Fin N)) (j : Fin (rightCard U)) :
    (combinedChart U).symm (Fin.natAdd (leftCard U) j) ∉ U := by
  rw [combinedChart_symm_apply_natAdd (U := U) j]
  exact ((rightChart U).symm j).2

theorem combinedChart_apply_mem_leftBlock_iff
    (U : Set (Fin N)) (x : Fin N) :
    (∃ i : Fin (leftCard U),
      combinedChart U x = Fin.castAdd (rightCard U) i) ↔ x ∈ U := by
  constructor
  · rintro ⟨i, hi⟩
    have hx' : x = (combinedChart U).symm (Fin.castAdd (rightCard U) i) := by
      simpa using congrArg (combinedChart U).symm hi
    simpa [hx'] using combinedChart_symm_apply_castAdd_mem U i
  · intro hx
    exact ⟨leftChart U ⟨x, hx⟩, combinedChart_apply_of_mem U hx⟩

theorem combinedChart_apply_mem_rightBlock_iff
    (U : Set (Fin N)) (x : Fin N) :
    (∃ j : Fin (rightCard U),
      combinedChart U x = Fin.natAdd (leftCard U) j) ↔ x ∉ U := by
  constructor
  · rintro ⟨j, hj⟩
    have hx' : x = (combinedChart U).symm (Fin.natAdd (leftCard U) j) := by
      simpa using congrArg (combinedChart U).symm hj
    simpa [hx'] using combinedChart_symm_apply_natAdd_notMem U j
  · intro hx
    exact ⟨rightChart U ⟨x, hx⟩, combinedChart_apply_of_notMem U hx⟩

/-- Setwise stability of `U` under the actual action of `G`, rewritten in the
direction expected by `Equiv.Perm.subtypePerm`. -/
theorem leftStable_apply_iff
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (g : G) (x : Fin N) :
    g.1 x ∈ U ↔ x ∈ U :=
  (hU g x).symm

theorem rightStable_apply_iff
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (g : G) (x : Fin N) :
    g.1 x ∉ U ↔ x ∉ U := by
  simpa using (not_congr (hU g x)).symm

/-- The actual permutation of the left subtype induced by an element of `G`. -/
noncomputable def leftSubtypePerm
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (g : G) : Equiv.Perm (LeftSubtype U) :=
  g.1.subtypePerm (leftStable_apply_iff G U hU g)

/-- The actual permutation of the right subtype induced by an element of `G`. -/
noncomputable def rightSubtypePerm
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (g : G) : Equiv.Perm (RightSubtype U) :=
  g.1.subtypePerm (rightStable_apply_iff G U hU g)

noncomputable def leftSubtypeHom
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    G →* Equiv.Perm (LeftSubtype U) where
  toFun := leftSubtypePerm G U hU
  map_one' := by
    simp [leftSubtypePerm]
  map_mul' g h := by
    simp [leftSubtypePerm]

noncomputable def rightSubtypeHom
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    G →* Equiv.Perm (RightSubtype U) where
  toFun := rightSubtypePerm G U hU
  map_one' := by
    simp [rightSubtypePerm]
  map_mul' g h := by
    simp [rightSubtypePerm]

/-- The coordinate action on the left block. -/
noncomputable def leftRestrictionHom
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    G →* CoordinatePerm (leftCard U) :=
  (leftChart U).permCongrHom.toMonoidHom.comp (leftSubtypeHom G U hU)

/-- The coordinate action on the right block. -/
noncomputable def rightRestrictionHom
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    G →* CoordinatePerm (rightCard U) :=
  (rightChart U).permCongrHom.toMonoidHom.comp (rightSubtypeHom G U hU)

/-- The left coordinate image subgroup `A`. -/
noncomputable def A
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    Subgroup (CoordinatePerm (leftCard U)) :=
  MonoidHom.range (leftRestrictionHom G U hU)

/-- The right coordinate image subgroup `B`. -/
noncomputable def B
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    Subgroup (CoordinatePerm (rightCard U)) :=
  MonoidHom.range (rightRestrictionHom G U hU)

/-- The relabeled ambient action on `Fin (m + n)`. -/
noncomputable def jointRelabelHom
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (_hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    G →* CoordinatePerm (leftCard U + rightCard U) :=
  (combinedChart U).permCongrHom.toMonoidHom.comp G.subtype

/-- The relabeled image subgroup `S`. -/
noncomputable def S
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    Subgroup (CoordinatePerm (leftCard U + rightCard U)) :=
  MonoidHom.range (jointRelabelHom G U hU)

/-- The genuine coordinate subgroup of `A × B` cut out by `S`. -/
noncomputable def coordinateSubgroup
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    Subgroup (A G U hU × B G U hU) :=
  blockDiagonalCoordinateSubgroup (A G U hU) (B G U hU) (S G U hU)

theorem jointRelabelHom_apply_eq_blockDiagPerm
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (g : G) :
    jointRelabelHom G U hU g =
      blockDiagPerm
        (leftRestrictionHom G U hU g)
        (rightRestrictionHom G U hU g) := by
  classical
  apply blockDiagPerm_ext
  · intro i
    have hgi :
        g.1 (((leftChart U).symm i : LeftSubtype U) : Fin N) ∈ U :=
      (hU g ((leftChart U).symm i : Fin N)).1 ((leftChart U).symm i).2
    calc
      jointRelabelHom G U hU g (Fin.castAdd (rightCard U) i)
          = combinedChart U
              (g.1 ((combinedChart U).symm (Fin.castAdd (rightCard U) i))) := by
              simp [jointRelabelHom]
      _ = combinedChart U (g.1 ((leftChart U).symm i)) := by
            rw [combinedChart_symm_apply_castAdd]
      _ = Fin.castAdd (rightCard U) (leftChart U ⟨g.1 ((leftChart U).symm i), hgi⟩) := by
            exact combinedChart_apply_of_mem U hgi
      _ = Fin.castAdd (rightCard U) (leftRestrictionHom G U hU g i) := by
            simp [leftRestrictionHom, leftSubtypeHom, leftSubtypePerm]
  · intro j
    have hgj :
        g.1 (((rightChart U).symm j : RightSubtype U) : Fin N) ∉ U :=
      (hU g ((rightChart U).symm j : Fin N)).not.1 ((rightChart U).symm j).2
    calc
      jointRelabelHom G U hU g (Fin.natAdd (leftCard U) j)
          = combinedChart U
              (g.1 ((combinedChart U).symm (Fin.natAdd (leftCard U) j))) := by
              simp [jointRelabelHom]
      _ = combinedChart U (g.1 ((rightChart U).symm j)) := by
            rw [combinedChart_symm_apply_natAdd]
      _ = Fin.natAdd (leftCard U) (rightChart U ⟨g.1 ((rightChart U).symm j), hgj⟩) := by
            exact combinedChart_apply_of_notMem U hgj
      _ = Fin.natAdd (leftCard U) (rightRestrictionHom G U hU g j) := by
            simp [rightRestrictionHom, rightSubtypeHom, rightSubtypePerm]

theorem S_le_blockDiag
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    S G U hU ≤ (A G U hU).blockDiag (B G U hU) := by
  intro σ hσ
  rcases hσ with ⟨g, rfl⟩
  rw [mem_blockDiag_iff]
  refine ⟨leftRestrictionHom G U hU g, ⟨g, rfl⟩,
    rightRestrictionHom G U hU g, ⟨g, rfl⟩, ?_⟩
  simpa using jointRelabelHom_apply_eq_blockDiagPerm G U hU g

theorem leftProjection_surjective
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    Surjective (Prod.fst ∘ (coordinateSubgroup G U hU).subtype) := by
  intro a
  rcases a.2 with ⟨g, hg⟩
  refine ⟨⟨(a, ⟨rightRestrictionHom G U hU g, ⟨g, rfl⟩⟩), ?_⟩, rfl⟩
  change blockDiagPerm (a : CoordinatePerm (leftCard U))
      (rightRestrictionHom G U hU g) ∈ S G U hU
  exact ⟨g, by
    simpa [hg] using jointRelabelHom_apply_eq_blockDiagPerm G U hU g⟩

theorem rightProjection_surjective
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    Surjective (Prod.snd ∘ (coordinateSubgroup G U hU).subtype) := by
  intro b
  rcases b.2 with ⟨g, hg⟩
  refine ⟨⟨(⟨leftRestrictionHom G U hU g, ⟨g, rfl⟩⟩, b), ?_⟩, rfl⟩
  change blockDiagPerm (leftRestrictionHom G U hU g)
      (b : CoordinatePerm (rightCard U)) ∈ S G U hU
  exact ⟨g, by
    simpa [hg] using jointRelabelHom_apply_eq_blockDiagPerm G U hU g⟩

/-- The literal relabel subgroup produced by the ambient chart conjugation. -/
noncomputable def actualRelabelSubgroup
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N)) :
    Subgroup (CoordinatePerm (leftCard U + rightCard U)) :=
  G.map (combinedChart U).permCongrHom.toMonoidHom

theorem actualRelabelSubgroup_eq_S
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    actualRelabelSubgroup G U = S G U hU := by
  ext σ
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, g.2, rfl⟩

/-- The full coordinate package as an existing block-diagonal Goursat
producer. -/
noncomputable def invariantBinaryPartitionCoordinates
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U) :
    BlockDiagonalGoursatProducer (A G U hU) (B G U hU) (S G U hU) :=
  blockDiagonalGoursatProducer
    (A G U hU) (B G U hU) (S G U hU)
    (S_le_blockDiag G U hU)
    (leftProjection_surjective G U hU)
    (rightProjection_surjective G U hU)

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.FullWreathImprimitiveRecovery
import PermGroupBoolean.Q2fpf.PartialBlockRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-- The canonical same-block Setoid on the flattened full-wreath coordinates. -/
def canonicalWreathBlockSetoid (b t : ℕ) : Setoid (Fin (b * t)) where
  r := sameBlock (b := b) (t := t)
  iseqv := {
    refl := sameBlock_refl
    symm := fun h => (sameBlock_symm (b := b) (t := t)).mp h
    trans := fun hpq hqu => Eq.trans hpq hqu
  }

@[simp] theorem canonicalWreathBlockSetoid_rel
    {b t : ℕ} (p q : Fin (b * t)) :
    (canonicalWreathBlockSetoid b t).r p q ↔
      sameBlock (b := b) (t := t) p q :=
  Iff.rfl

/-- The stabilizer of the canonical flattened Setoid is the literal full
imprimitive wreath subgroup. -/
theorem blockStabilizer_canonicalWreathBlockSetoid_eq_fullWreathSubgroup
    (b t : ℕ) :
    blockStabilizer (canonicalWreathBlockSetoid b t) =
      fullWreathSubgroup b t := by
  ext σ
  constructor
  · intro hσ p q
    exact (hσ p q).symm
  · intro hσ p q
    exact (hσ p q).symm

/-- The actual full-domain direct map. Its partial family is literally empty,
so every input takes the closure-then-complement branch. -/
noncomputable def fullWreathDirectMap (b t : ℕ) :
    BoolSeq (b * t) → BoolSeq (b * t) :=
  partialBlockRelationMap
    (canonicalWreathBlockSetoid b t) (∅ : Set (BoolSeq (b * t)))

/-- Literal function equality for the actual full-domain map. -/
theorem fullWreathDirectMap_eq_blockClosureThenComplement (b t : ℕ) :
    fullWreathDirectMap b t =
      blockClosureThenComplement (canonicalWreathBlockSetoid b t) := by
  funext x
  simp [fullWreathDirectMap, partialBlockRelationMap,
    replaceFixedOrbitWithTarget]

private theorem empty_headerAvoiding {n : ℕ} :
    HeaderAvoiding (∅ : Set (BoolSeq n)) := by
  intro i hi
  exact hi

private theorem empty_genuinePartialBlockFamily {n : ℕ}
    (r : Setoid (Fin n)) :
    GenuinePartialBlockFamily r (∅ : Set (BoolSeq n)) := by
  intro x hx
  exact hx.elim

private theorem relationStabilizer_empty_eq_top {n : ℕ} :
    relationStabilizer (∅ : Set (BoolSeq n)) = ⊤ := by
  ext σ
  simp [relationStabilizer]

/-- Exact symmetry first at the canonical block-stabilizer interface. -/
theorem Sym_fullWreathDirectMap_eq_blockStabilizer (b t : ℕ) :
    Sym (fullWreathDirectMap b t) =
      blockStabilizer (canonicalWreathBlockSetoid b t) := by
  rw [fullWreathDirectMap]
  calc
    Sym (partialBlockRelationMap
          (canonicalWreathBlockSetoid b t) (∅ : Set (BoolSeq (b * t)))) =
        blockStabilizer (canonicalWreathBlockSetoid b t) ⊓
          relationStabilizer (∅ : Set (BoolSeq (b * t))) :=
      Sym_partialBlockRelationMap_eq
        (empty_headerAvoiding (n := b * t))
        (empty_genuinePartialBlockFamily (canonicalWreathBlockSetoid b t))
    _ = blockStabilizer (canonicalWreathBlockSetoid b t) := by
      rw [relationStabilizer_empty_eq_top, inf_top_eq]

/-- Exact symmetry of the literal full-wreath direct map. -/
theorem Sym_fullWreathDirectMap_eq_fullWreathSubgroup (b t : ℕ) :
    Sym (fullWreathDirectMap b t) = fullWreathSubgroup b t := by
  rw [Sym_fullWreathDirectMap_eq_blockStabilizer,
    blockStabilizer_canonicalWreathBlockSetoid_eq_fullWreathSubgroup]

/-- The full-wreath direct map is fixed-point-free on every nonempty
flattened coordinate type. -/
theorem fullWreathDirectMap_fixedPointFree (b t : ℕ) [NeZero (b * t)] :
    FixedPointFree (fullWreathDirectMap b t) := by
  exact partialBlockRelationMap_fixedPointFree
    (canonicalWreathBlockSetoid b t) (∅ : Set (BoolSeq (b * t)))

/-- Bundled exact-symmetry and fixed-point-free specification. -/
theorem fullWreathDirectMap_spec (b t : ℕ) [NeZero (b * t)] :
    Sym (fullWreathDirectMap b t) = fullWreathSubgroup b t ∧
      FixedPointFree (fullWreathDirectMap b t) :=
  ⟨Sym_fullWreathDirectMap_eq_fullWreathSubgroup b t,
    fullWreathDirectMap_fixedPointFree b t⟩

/-- Direct fixed-point-free representability of the literal full wreath
subgroup, with no recoverability or certificate route. -/
theorem fullWreathDirect_fpfRepresentable (b t : ℕ) [NeZero (b * t)] :
    FPFRepresentable (fullWreathSubgroup b t) := by
  exact ⟨fullWreathDirectMap b t,
    Sym_fullWreathDirectMap_eq_fullWreathSubgroup b t,
    fullWreathDirectMap_fixedPointFree b t⟩

/-- Publication-facing direct full-wreath branch of the Q2 contract. The Q2
premises are retained at the boundary; the construction itself needs only a
nonempty flattened coordinate type. -/
theorem fullWreathDirect_q2fpf (b t : ℕ) [NeZero (b * t)] :
    fullWreathSubgroup b t ≠ ⊥ ∧ Representable (fullWreathSubgroup b t) →
      FPFRepresentable (fullWreathSubgroup b t) := by
  intro _
  exact fullWreathDirect_fpfRepresentable b t

end PermGroupBoolean.Q2fpf

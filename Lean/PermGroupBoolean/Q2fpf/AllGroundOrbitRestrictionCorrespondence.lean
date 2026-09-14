import PermGroupBoolean.Q2fpf.AllGroundOrbitRegularPrefix

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {N : ℕ}

/-- Ground orbits of the left restriction image are exactly the original
`G`-orbits, read through the canonical left chart. -/
theorem groundOrbitRel_A_iff
    (G : Subgroup (GroundPerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (i j : Fin (leftCard U)) :
    groundOrbitRel (A G U hU) i j ↔
      groundOrbitRel G ((leftChart U).symm i) ((leftChart U).symm j) := by
  constructor
  · rintro ⟨a, ha⟩
    rcases a.2 with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have ha' : leftRestrictionHom G U hU g i = j := by
      rw [hg]
      exact ha
    have hv := congrArg (fun z => ((leftChart U).symm z : Fin N)) ha'
    simpa [leftRestrictionHom, leftSubtypeHom, leftSubtypePerm] using hv
  · rintro ⟨g, hg⟩
    refine ⟨⟨leftRestrictionHom G U hU g, ⟨g, rfl⟩⟩, ?_⟩
    change leftRestrictionHom G U hU g i = j
    apply (leftChart U).symm.injective
    apply Subtype.ext
    simpa [leftRestrictionHom, leftSubtypeHom, leftSubtypePerm] using hg

/-- The original canonical quotient label of a coordinate in a prefix,
reindexed as a member of `Fin k`. -/
noncomputable def leftPrefixOrbitLabel
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (i : Fin (leftCard (groundOrbitPrefix G k))) : Fin k := by
  let x := (leftChart (groundOrbitPrefix G k)).symm i
  exact ⟨((groundOrbitFinPartitionData G).blockIndex x).val,
    x.2⟩

/-- Equality of prefix labels is exactly the ground-orbit relation of the left
restriction image. -/
theorem leftPrefixOrbitLabel_eq_iff
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (i j : Fin (leftCard (groundOrbitPrefix G k))) :
    leftPrefixOrbitLabel G k i = leftPrefixOrbitLabel G k j ↔
      groundOrbitRel
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) i j := by
  rw [groundOrbitRel_A_iff]
  rw [← (groundOrbitFinPartitionData G).blockIndex_eq_iff_groundOrbitRel]
  simp only [leftPrefixOrbitLabel, Fin.ext_iff]

/-- Every label below `k` occurs in the `k`-prefix, provided `k` is bounded by
the total number of canonical ground orbits. -/
theorem leftPrefixOrbitLabel_surjective
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (hk : k ≤ (groundOrbitFinPartitionData G).m) :
    Surjective (leftPrefixOrbitLabel G k) := by
  intro b
  let b' : Fin (groundOrbitFinPartitionData G).m :=
    ⟨b.val, lt_of_lt_of_le b.isLt hk⟩
  rcases (groundOrbitFinPartitionData G).block_nonempty b' with ⟨x, hx⟩
  have hindex : (groundOrbitFinPartitionData G).blockIndex x = b' :=
    ((groundOrbitFinPartitionData G).mem_block_iff b' x).1 hx
  have hxprefix : x ∈ groundOrbitPrefix G k := by
    change ((groundOrbitFinPartitionData G).blockIndex x).val < k
    rw [hindex]
    exact b.isLt
  let i := leftChart (groundOrbitPrefix G k) ⟨x, hxprefix⟩
  refine ⟨i, ?_⟩
  apply Fin.ext
  change ((groundOrbitFinPartitionData G).blockIndex
    ((leftChart (groundOrbitPrefix G k)).symm i)).val = b.val
  simpa [i, hindex, b']

/-- A surjective classifier whose fibres are exactly a setoid's classes
identifies the quotient with the classifier codomain. -/
noncomputable def quotientEquivOfSurjectiveClassifier
    {α β : Type*} (s : Setoid α) (f : α → β)
    (hsurj : Surjective f)
    (hf : ∀ x y, f x = f y ↔ s.r x y) :
    Quotient s ≃ β where
  toFun := Quotient.lift f (fun _ _ h => (hf _ _).2 h)
  invFun := fun b => Quotient.mk s (Classical.choose (hsurj b))
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    apply Quotient.sound
    apply (hf _ _).1
    exact Classical.choose_spec (hsurj (f x))
  right_inv := by
    intro b
    exact Classical.choose_spec (hsurj b)

/-- The left restriction to the first `k` canonical orbits has exactly `k`
ground orbits.  This is the cardinal-decrement leaf used at `k = m - 1`. -/
theorem leftPrefix_groundOrbitQuotient_card
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (hk : k ≤ (groundOrbitFinPartitionData G).m) :
    Fintype.card (GroundOrbitQuotient
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))) = k := by
  let Apre := A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)
  let e : GroundOrbitQuotient Apre ≃ Fin k :=
    quotientEquivOfSurjectiveClassifier
      (groundOrbitSetoid Apre)
      (leftPrefixOrbitLabel G k)
      (leftPrefixOrbitLabel_surjective G k hk)
      (leftPrefixOrbitLabel_eq_iff G k)
  simpa using Fintype.card_congr e

/-- In particular, splitting off the last orbit decrements the quotient count
by one. -/
theorem leftPredPrefix_groundOrbitQuotient_card [NeZero N]
    (G : Subgroup (GroundPerm N)) :
    Fintype.card (GroundOrbitQuotient
      (A G
        (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1))
        (groundOrbitPrefix_stable G _))) =
      (groundOrbitFinPartitionData G).m - 1 := by
  apply leftPrefix_groundOrbitQuotient_card
  omega

end

end PermGroupBoolean.Q2fpf

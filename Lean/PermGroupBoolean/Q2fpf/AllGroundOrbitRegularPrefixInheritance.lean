import PermGroupBoolean.Q2fpf.AllGroundOrbitRestrictionCorrespondence

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {N : ℕ}

/-- Regularity of a permutation image transports along an actual
intertwining equivalence of its carriers. -/
theorem isRegular_range_of_equivariant
    {K : Type*} [Group K] {n₁ n₂ : ℕ}
    (φ : K →* Equiv.Perm (Fin n₁))
    (ψ : K →* Equiv.Perm (Fin n₂))
    (e : Fin n₁ ≃ Fin n₂)
    (he : ∀ g x, e (φ g x) = ψ g (e x))
    (hreg : IsRegularPermutationSubgroup ψ.range) :
    IsRegularPermutationSubgroup φ.range := by
  rcases hreg with ⟨r, hr⟩
  refine ⟨e.symm r, ?_⟩
  intro i
  rcases hr (e i) with ⟨h, hh, huniq⟩
  rcases h.2 with ⟨g, hg⟩
  have hhg : ψ g r = e i := by
    rw [hg]
    exact hh
  let p : φ.range := ⟨φ g, ⟨g, rfl⟩⟩
  refine ⟨p, ?_, ?_⟩
  · change φ g (e.symm r) = i
    apply e.injective
    rw [he, e.apply_symm_apply]
    exact hhg
  · intro p' hp'
    rcases p'.2 with ⟨g', hg'⟩
    let h' : ψ.range := ⟨ψ g', ⟨g', rfl⟩⟩
    have hh' : (h' : Equiv.Perm (Fin n₂)) r = e i := by
      change ψ g' r = e i
      calc
        ψ g' r = ψ g' (e (e.symm r)) := by rw [e.apply_symm_apply]
        _ = e (φ g' (e.symm r)) := (he g' (e.symm r)).symm
        _ = e ((p' : Equiv.Perm (Fin n₁)) (e.symm r)) := by rw [hg']
        _ = e i := congrArg e hp'
    have h'eq : h' = ⟨ψ g, ⟨g, rfl⟩⟩ := by
      calc
        h' = h := huniq h' hh'
        _ = ⟨ψ g, ⟨g, rfl⟩⟩ := Subtype.ext hg.symm
    apply Subtype.ext
    change (p' : Equiv.Perm (Fin n₁)) = φ g
    apply Equiv.ext
    intro x
    apply e.injective
    calc
      e ((p' : Equiv.Perm (Fin n₁)) x) = e (φ g' x) := by rw [hg']
      _ = ψ g' (e x) := he g' x
      _ = ψ g (e x) := by
        have hv : ψ g' = ψ g := congrArg Subtype.val h'eq
        rw [hv]
      _ = e (φ g x) := (he g x).symm

/-- The classifier equivalence for the ground orbits of a canonical prefix. -/
noncomputable def leftPrefixOrbitClassifierEquiv
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (hk : k ≤ (groundOrbitFinPartitionData G).m) :
    GroundOrbitQuotient
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) ≃
      Fin k :=
  quotientEquivOfSurjectiveClassifier
    (groundOrbitSetoid
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)))
    (leftPrefixOrbitLabel G k)
    (leftPrefixOrbitLabel_surjective G k hk)
    (leftPrefixOrbitLabel_eq_iff G k)

/-- A point in a canonical ground orbit of the prefix image. -/
noncomputable def leftPrefixGroundOrbitRepresentative
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (b : Fin (groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).m) :
    Fin (leftCard (groundOrbitPrefix G k)) :=
  Classical.choose
    ((groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).block_nonempty b)

theorem leftPrefixGroundOrbitRepresentative_mem
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (b : Fin (groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).m) :
    leftPrefixGroundOrbitRepresentative G k b ∈
      canonicalGroundOrbit
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b :=
  Classical.choose_spec
    ((groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).block_nonempty b)

/-- The original `G`-orbit corresponding, through the quotient classifier, to
a canonical ground orbit of the prefix image. -/
noncomputable def leftPrefixGroundOrbitOriginalLabel
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (hk : k ≤ (groundOrbitFinPartitionData G).m)
    (b : Fin (groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).m) :
    Fin (groundOrbitFinPartitionData G).m := by
  let r := leftPrefixGroundOrbitRepresentative G k b
  let c := leftPrefixOrbitClassifierEquiv G k hk
    (⟦r⟧ : GroundOrbitQuotient
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)))
  exact ⟨c.val, lt_of_lt_of_le c.isLt hk⟩

theorem leftPrefixGroundOrbitOriginalLabel_eq_blockIndex
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (hk : k ≤ (groundOrbitFinPartitionData G).m)
    (b : Fin (groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).m) :
    leftPrefixGroundOrbitOriginalLabel G k hk b =
      (groundOrbitFinPartitionData G).blockIndex
        ((leftChart (groundOrbitPrefix G k)).symm
          (leftPrefixGroundOrbitRepresentative G k b)) := by
  apply Fin.ext
  rfl

/-- The classifier-selected prefix orbit is literally the corresponding
original orbit after undoing the outer left chart. -/
theorem mem_leftPrefix_canonicalGroundOrbit_iff
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (hk : k ≤ (groundOrbitFinPartitionData G).m)
    (b : Fin (groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).m)
    (i : Fin (leftCard (groundOrbitPrefix G k))) :
    i ∈ canonicalGroundOrbit
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b ↔
      ((leftChart (groundOrbitPrefix G k)).symm i : Fin N) ∈
        canonicalGroundOrbit G
          (leftPrefixGroundOrbitOriginalLabel G k hk b) := by
  let Apre := A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)
  let r := leftPrefixGroundOrbitRepresentative G k b
  have hr :
      (groundOrbitFinPartitionData Apre).blockIndex r = b :=
    ((groundOrbitFinPartitionData Apre).mem_block_iff b r).1
      (leftPrefixGroundOrbitRepresentative_mem G k b)
  change
    (groundOrbitFinPartitionData Apre).blockIndex i = b ↔
      (groundOrbitFinPartitionData G).blockIndex
          ((leftChart (groundOrbitPrefix G k)).symm i) =
        leftPrefixGroundOrbitOriginalLabel G k hk b
  calc
    (groundOrbitFinPartitionData Apre).blockIndex i = b ↔
        (groundOrbitFinPartitionData Apre).blockIndex i =
          (groundOrbitFinPartitionData Apre).blockIndex r := by rw [hr]
    _ ↔ groundOrbitRel Apre i r :=
      (groundOrbitFinPartitionData Apre).blockIndex_eq_iff_groundOrbitRel i r
    _ ↔ leftPrefixOrbitLabel G k i = leftPrefixOrbitLabel G k r :=
      (leftPrefixOrbitLabel_eq_iff G k i r).symm
    _ ↔
        (groundOrbitFinPartitionData G).blockIndex
            ((leftChart (groundOrbitPrefix G k)).symm i) =
          (groundOrbitFinPartitionData G).blockIndex
            ((leftChart (groundOrbitPrefix G k)).symm r) := by
      simp only [leftPrefixOrbitLabel, Fin.ext_iff]
    _ ↔
        (groundOrbitFinPartitionData G).blockIndex
            ((leftChart (groundOrbitPrefix G k)).symm i) =
          leftPrefixGroundOrbitOriginalLabel G k hk b := by
      rw [leftPrefixGroundOrbitOriginalLabel_eq_blockIndex G k hk b]

/-- Equivalence between the actual orbit subtypes used by the nested prefix
restriction and by the corresponding original restriction. -/
noncomputable def leftPrefixRestrictionOrbitEquiv
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (hk : k ≤ (groundOrbitFinPartitionData G).m)
    (b : Fin (groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).m) :
    RightSubtype
        (canonicalGroundOrbit
          (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)ᶜ ≃
      RightSubtype
        (canonicalGroundOrbit G
          (leftPrefixGroundOrbitOriginalLabel G k hk b))ᶜ where
  toFun x := by
    let i : Fin (leftCard (groundOrbitPrefix G k)) := x
    let y := (leftChart (groundOrbitPrefix G k)).symm i
    refine ⟨y, ?_⟩
    have hi :
        i ∈ canonicalGroundOrbit
          (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b := by
      simpa only [Set.mem_compl_iff, not_not] using x.2
    have hy :=
      (mem_leftPrefix_canonicalGroundOrbit_iff G k hk b i).1 hi
    simpa only [Set.mem_compl_iff, not_not] using hy
  invFun y := by
    have hy :
        (y : Fin N) ∈ canonicalGroundOrbit G
          (leftPrefixGroundOrbitOriginalLabel G k hk b) := by
      simpa only [Set.mem_compl_iff, not_not] using y.2
    have hyPrefix : (y : Fin N) ∈ groundOrbitPrefix G k := by
      change (groundOrbitFinPartitionData G).blockIndex y < k
      have hlabel :=
        ((groundOrbitFinPartitionData G).mem_block_iff
          (leftPrefixGroundOrbitOriginalLabel G k hk b) y).1 hy
      rw [hlabel]
      exact (leftPrefixOrbitClassifierEquiv G k hk
        (⟦leftPrefixGroundOrbitRepresentative G k b⟧ :
          GroundOrbitQuotient
            (A G (groundOrbitPrefix G k)
              (groundOrbitPrefix_stable G k)))).isLt
    let i := leftChart (groundOrbitPrefix G k) ⟨y, hyPrefix⟩
    refine ⟨i, ?_⟩
    have hi :=
      (mem_leftPrefix_canonicalGroundOrbit_iff G k hk b i).2 (by
        simpa [i] using hy)
    simpa only [Set.mem_compl_iff, not_not] using hi
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

/-- The finite-coordinate equivalence on which the two actual orbit
restriction images are compared. -/
noncomputable def leftPrefixGroundOrbitRestrictionCarrierEquiv
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (hk : k ≤ (groundOrbitFinPartitionData G).m)
    (b : Fin (groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).m) :
    Fin (rightCard
      (canonicalGroundOrbit
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)ᶜ) ≃
    Fin (rightCard
      (canonicalGroundOrbit G
        (leftPrefixGroundOrbitOriginalLabel G k hk b))ᶜ) :=
  (rightChart
      (canonicalGroundOrbit
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)ᶜ).symm.trans
    ((leftPrefixRestrictionOrbitEquiv G k hk b).trans
      (rightChart
        (canonicalGroundOrbit G
          (leftPrefixGroundOrbitOriginalLabel G k hk b))ᶜ))

/-- Restricting an outer left restriction to one of its classifier-selected
orbits agrees pointwise, after the explicit carrier equivalence, with
restricting the original action to the corresponding original orbit. -/
theorem leftPrefix_groundOrbitRestrictionHom_intertwines
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (hk : k ≤ (groundOrbitFinPartitionData G).m)
    (b : Fin (groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).m)
    (g : G)
    (i : Fin (rightCard
      (canonicalGroundOrbit
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)ᶜ)) :
    leftPrefixGroundOrbitRestrictionCarrierEquiv G k hk b
        (rightRestrictionHom
          (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))
          (canonicalGroundOrbit
            (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)ᶜ
          (canonicalGroundOrbit_compl_stable
            (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)
          ((leftRestrictionHom G (groundOrbitPrefix G k)
            (groundOrbitPrefix_stable G k)).rangeRestrict g) i) =
      rightRestrictionHom G
        (canonicalGroundOrbit G
          (leftPrefixGroundOrbitOriginalLabel G k hk b))ᶜ
        (canonicalGroundOrbit_compl_stable G
          (leftPrefixGroundOrbitOriginalLabel G k hk b))
        g
        (leftPrefixGroundOrbitRestrictionCarrierEquiv G k hk b i) := by
  apply (rightChart
    (canonicalGroundOrbit G
      (leftPrefixGroundOrbitOriginalLabel G k hk b))ᶜ).symm.injective
  simp [leftPrefixGroundOrbitRestrictionCarrierEquiv,
    leftPrefixRestrictionOrbitEquiv, rightRestrictionHom,
    rightSubtypeHom, rightSubtypePerm, leftRestrictionHom,
    leftSubtypeHom, leftSubtypePerm]

/-- The nested restriction image is the range of the corresponding composite
hom from the original group. -/
theorem leftPrefix_groundOrbitRestrictionImage_eq_range_comp
    (G : Subgroup (GroundPerm N)) (k : ℕ)
    (b : Fin (groundOrbitFinPartitionData
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))).m) :
    groundOrbitRestrictionImage
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b =
      MonoidHom.range
        ((rightRestrictionHom
          (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))
          (canonicalGroundOrbit
            (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)ᶜ
          (canonicalGroundOrbit_compl_stable
            (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)).comp
          (leftRestrictionHom G (groundOrbitPrefix G k)
            (groundOrbitPrefix_stable G k)).rangeRestrict) := by
  ext σ
  constructor
  · rintro ⟨a, rfl⟩
    rcases (leftRestrictionHom G (groundOrbitPrefix G k)
      (groundOrbitPrefix_stable G k)).rangeRestrict_surjective a with ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(leftRestrictionHom G (groundOrbitPrefix G k)
      (groundOrbitPrefix_stable G k)).rangeRestrict g, rfl⟩

/-- Every canonical prefix inherits regularity of all of its actual
ground-orbit restriction images. -/
theorem leftPrefix_allGroundOrbitRestrictionsRegular
    (G : Subgroup (GroundPerm N))
    (hreg : AllGroundOrbitRestrictionsRegular G)
    (k : ℕ) (hk : k ≤ (groundOrbitFinPartitionData G).m) :
    AllGroundOrbitRestrictionsRegular
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) := by
  intro b
  rw [leftPrefix_groundOrbitRestrictionImage_eq_range_comp G k b]
  apply isRegular_range_of_equivariant
    (((rightRestrictionHom
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))
      (canonicalGroundOrbit
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)ᶜ
      (canonicalGroundOrbit_compl_stable
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)).comp
      (leftRestrictionHom G (groundOrbitPrefix G k)
        (groundOrbitPrefix_stable G k)).rangeRestrict))
    (rightRestrictionHom G
      (canonicalGroundOrbit G
        (leftPrefixGroundOrbitOriginalLabel G k hk b))ᶜ
      (canonicalGroundOrbit_compl_stable G
        (leftPrefixGroundOrbitOriginalLabel G k hk b)))
    (leftPrefixGroundOrbitRestrictionCarrierEquiv G k hk b)
    (leftPrefix_groundOrbitRestrictionHom_intertwines G k hk b)
  exact hreg (leftPrefixGroundOrbitOriginalLabel G k hk b)

/-- In particular, the canonical prefix before the last ground orbit inherits
regularity of all of its actual ground-orbit restriction images. -/
theorem leftPredPrefix_allGroundOrbitRestrictionsRegular [NeZero N]
    (G : Subgroup (GroundPerm N))
    (hreg : AllGroundOrbitRestrictionsRegular G) :
    AllGroundOrbitRestrictionsRegular
      (A G
        (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1))
        (groundOrbitPrefix_stable G _)) := by
  apply leftPrefix_allGroundOrbitRestrictionsRegular G hreg
  omega

end

end PermGroupBoolean.Q2fpf

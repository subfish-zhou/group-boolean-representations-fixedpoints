import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.CommonPunctureOrbitParametrization

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable instance subgroupPermDecidableEq :
    DecidableEq (Subgroup (Equiv.Perm (Fin n))) :=
  Classical.decEq _

noncomputable instance subgroupPermFinite :
    Finite (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  exact Finite.of_injective
    (fun H : Subgroup (Equiv.Perm (Fin n)) => (H : Set (Equiv.Perm (Fin n))))
    SetLike.coe_injective

noncomputable instance subgroupPermFintype :
    Fintype (Subgroup (Equiv.Perm (Fin n))) :=
  Fintype.ofFinite _

noncomputable instance nowhereZeroGMapDecidableEq
    (G : Subgroup (Equiv.Perm (Fin n))) :
    DecidableEq (NowhereZeroGMap G) :=
  Classical.decEq _

/-- A nowhere-zero `G`-map whose full symmetry group is exactly `G`. -/
structure ExactNowhereZeroGMap (G : Subgroup (Equiv.Perm (Fin n))) where
  toNowhereZeroGMap : NowhereZeroGMap G
  exactSymmetry : Sym toNowhereZeroGMap.toFun = G

instance (G : Subgroup (Equiv.Perm (Fin n))) :
    Coe (ExactNowhereZeroGMap G) (NowhereZeroGMap G) where
  coe t := t.toNowhereZeroGMap

instance (G : Subgroup (Equiv.Perm (Fin n))) :
    CoeFun (ExactNowhereZeroGMap G) (fun _ => BoolSeq n → BoolSeq n) where
  coe t := t.toNowhereZeroGMap.toFun

@[simp] theorem exactNowhereZeroGMap_symm
    {G : Subgroup (Equiv.Perm (Fin n))} (t : ExactNowhereZeroGMap G) :
    Sym t.toNowhereZeroGMap.toFun = G :=
  t.exactSymmetry

theorem nonempty_exactNowhereZeroGMap_iff
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Nonempty (ExactNowhereZeroGMap G) ↔
      ∃ t : NowhereZeroGMap G, Sym t.toFun = G := by
  constructor
  · rintro ⟨t⟩
    exact ⟨t.toNowhereZeroGMap, t.exactSymmetry⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨t, ht⟩⟩

/-- Reformulation of the common puncture endpoint using the exact bundled type. -/
theorem fpfRepresentable_iff_nonempty_exactNowhereZeroGMap
    (G : Subgroup (Equiv.Perm (Fin n))) :
    BooleanQ2.FPFRepresentable G ↔ Nonempty (ExactNowhereZeroGMap G) := by
  rw [nonempty_exactNowhereZeroGMap_iff, fpfRepresentable_iff_exists_exact_nowhereZeroGMap]

/-- `H` is a proper overgroup of `G`. -/
def IsProperOvergroup
    (G H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  G < H

/-- `H` is a minimal proper overgroup of `G`: there is no strict subgroup
strictly between `G` and `H`. -/
def IsMinimalProperOvergroup
    (G H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  G < H ∧ ∀ ⦃K : Subgroup (Equiv.Perm (Fin n))⦄, G < K → K ≤ H → H ≤ K

noncomputable def properOvergroupsFinset
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Finset (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  exact Finset.univ.filter fun H => IsProperOvergroup G H

noncomputable def minimalProperOvergroupsFinset
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Finset (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  exact Finset.univ.filter fun H => IsMinimalProperOvergroup G H

@[simp] theorem mem_properOvergroupsFinset_iff
    {G H : Subgroup (Equiv.Perm (Fin n))} :
    H ∈ properOvergroupsFinset (n := n) G ↔ IsProperOvergroup G H := by
  classical
  simp [properOvergroupsFinset, IsProperOvergroup]

@[simp] theorem mem_minimalProperOvergroupsFinset_iff
    {G H : Subgroup (Equiv.Perm (Fin n))} :
    H ∈ minimalProperOvergroupsFinset (n := n) G ↔ IsMinimalProperOvergroup G H := by
  classical
  simp [minimalProperOvergroupsFinset, IsMinimalProperOvergroup]

/-- The overgroup event as a finset inside the finite ambient type
`NowhereZeroGMap G`. -/
noncomputable def overgroupEventFinset
    {G : Subgroup (Equiv.Perm (Fin n))}
    (H : Subgroup (Equiv.Perm (Fin n))) :
    Finset (NowhereZeroGMap G) := by
  classical
  exact Finset.univ.filter fun t => t ∈ overgroupEvent (G := G) H

@[simp] theorem mem_overgroupEventFinset_iff
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G} :
    t ∈ overgroupEventFinset (n := n) (G := G) H ↔
      t ∈ overgroupEvent (G := G) H := by
  classical
  simp [overgroupEventFinset]

/-- The union of overgroup events indexed by a subgroup family. -/
def overgroupFamilyEventUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Set (Subgroup (Equiv.Perm (Fin n)))) :
    Set (NowhereZeroGMap G) :=
  {t | ∃ H ∈ S, t ∈ overgroupEvent (G := G) H}

/-- The same union, but as a finset in the finite ambient type. -/
noncomputable def overgroupFamilyEventUnionFinset
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (Subgroup (Equiv.Perm (Fin n)))) :
    Finset (NowhereZeroGMap G) := by
  classical
  exact Finset.univ.filter fun t => ∃ H ∈ S, t ∈ overgroupEvent (G := G) H

@[simp] theorem mem_overgroupFamilyEventUnion_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Set (Subgroup (Equiv.Perm (Fin n)))}
    {t : NowhereZeroGMap G} :
    t ∈ overgroupFamilyEventUnion (n := n) (G := G) S ↔
      ∃ H ∈ S, t ∈ overgroupEvent (G := G) H :=
  Iff.rfl

@[simp] theorem mem_overgroupFamilyEventUnionFinset_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (Subgroup (Equiv.Perm (Fin n)))}
    {t : NowhereZeroGMap G} :
    t ∈ overgroupFamilyEventUnionFinset (n := n) (G := G) S ↔
      ∃ H ∈ S, t ∈ overgroupEvent (G := G) H := by
  classical
  simp [overgroupFamilyEventUnionFinset]

/-- Union of all proper-overgroup events over `G`. -/
def properOvergroupEventUnion
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (NowhereZeroGMap G) :=
  overgroupFamilyEventUnion (n := n) (G := G) {H | IsProperOvergroup G H}

/-- Union of all minimal proper-overgroup events over `G`. -/
def minimalProperOvergroupEventUnion
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (NowhereZeroGMap G) :=
  overgroupFamilyEventUnion (n := n) (G := G) {H | IsMinimalProperOvergroup G H}

/-- Finset form of the proper-overgroup event union. -/
noncomputable def properOvergroupEventUnionFinset
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Finset (NowhereZeroGMap G) :=
  overgroupFamilyEventUnionFinset (n := n) (G := G) (properOvergroupsFinset (n := n) G)

/-- Finset form of the minimal proper-overgroup event union. -/
noncomputable def minimalProperOvergroupEventUnionFinset
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Finset (NowhereZeroGMap G) :=
  overgroupFamilyEventUnionFinset (n := n) (G := G) (minimalProperOvergroupsFinset (n := n) G)

@[simp] theorem mem_properOvergroupEventUnion_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G} :
    t ∈ properOvergroupEventUnion (n := n) G ↔
      ∃ H, IsProperOvergroup G H ∧ t ∈ overgroupEvent (G := G) H := by
  simp [properOvergroupEventUnion, IsProperOvergroup]

@[simp] theorem mem_minimalProperOvergroupEventUnion_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G} :
    t ∈ minimalProperOvergroupEventUnion (n := n) G ↔
      ∃ H, IsMinimalProperOvergroup G H ∧ t ∈ overgroupEvent (G := G) H := by
  simp [minimalProperOvergroupEventUnion, IsMinimalProperOvergroup]

@[simp] theorem mem_properOvergroupEventUnionFinset_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G} :
    t ∈ properOvergroupEventUnionFinset (n := n) G ↔
      t ∈ properOvergroupEventUnion (n := n) G := by
  classical
  simp [properOvergroupEventUnionFinset, properOvergroupEventUnion]

@[simp] theorem mem_minimalProperOvergroupEventUnionFinset_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G} :
    t ∈ minimalProperOvergroupEventUnionFinset (n := n) G ↔
      t ∈ minimalProperOvergroupEventUnion (n := n) G := by
  classical
  simp [minimalProperOvergroupEventUnionFinset, minimalProperOvergroupEventUnion]

theorem isGMap_of_le_Sym
    {H : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hH : H ≤ Sym f) :
    IsGMap H f := by
  intro σ hσ x
  exact hH hσ x

/-- Any strict overgroup contains a minimal proper overgroup above `G`. -/
theorem exists_minimalProperOvergroup_le_of_lt
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (hGK : G < K) :
    ∃ H, IsMinimalProperOvergroup G H ∧ H ≤ K := by
  classical
  let s : Set (Subgroup (Equiv.Perm (Fin n))) := {H | G < H}
  have hs : s.Finite := Set.toFinite s
  have hK : K ∈ s := hGK
  obtain ⟨H, hHK, hHmin⟩ := hs.exists_le_minimal hK
  refine ⟨H, ?_, hHK⟩
  refine ⟨hHmin.1, ?_⟩
  intro J hGJ hJH
  exact hHmin.2 hGJ hJH

theorem overgroupEventFinset_eq_image_restrict
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) :
    overgroupEventFinset (n := n) (G := G) H =
      Finset.univ.image (restrictNowhereZeroGMap (n := n) hGH) := by
  classical
  ext t
  constructor
  · intro ht
    have ht' : t ∈ Set.range (restrictNowhereZeroGMap (n := n) hGH) := by
      simpa [range_restrictNowhereZeroGMap (n := n) hGH] using
        (mem_overgroupEventFinset_iff (n := n) (G := G) (H := H) (t := t)).1 ht
    rcases ht' with ⟨u, rfl⟩
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  · intro ht
    rcases Finset.mem_image.mp ht with ⟨u, -, rfl⟩
    exact (mem_overgroupEventFinset_iff (n := n) (G := G) (H := H) (t := _)).2 u.isGMap

/-- The overgroup event cardinality equals the number of nowhere-zero `H`-maps. -/
theorem card_overgroupEventFinset
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) :
    (overgroupEventFinset (n := n) (G := G) H).card =
      Fintype.card (NowhereZeroGMap H) := by
  classical
  calc
    (overgroupEventFinset (n := n) (G := G) H).card
        = (Finset.univ.image (restrictNowhereZeroGMap (n := n) hGH)).card := by
            rw [overgroupEventFinset_eq_image_restrict (n := n) hGH]
    _ = (Finset.univ : Finset (NowhereZeroGMap H)).card := by
          exact Finset.card_image_of_injective _ (restrictNowhereZeroGMap (n := n) hGH).injective
    _ = Fintype.card (NowhereZeroGMap H) := by
          simp

theorem overgroupEventFinset_inter_eq_overgroupEventFinset_sup
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (hGJ : G ≤ J) :
    overgroupEventFinset (n := n) (G := G) H ∩
        overgroupEventFinset (n := n) (G := G) J =
      overgroupEventFinset (n := n) (G := G) (H ⊔ J) := by
  classical
  ext t
  rw [Finset.mem_inter, mem_overgroupEventFinset_iff, mem_overgroupEventFinset_iff,
    mem_overgroupEventFinset_iff, ← Set.mem_inter_iff]
  rw [overgroupEvent_inter_eq_overgroupEvent_sup (n := n) (G := G) hGH hGJ]

/-- Exact inclusion-exclusion in additive form for two overgroup events. -/
theorem card_overgroupEventFinset_union_add_card_sup
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (hGJ : G ≤ J) :
    (overgroupEventFinset (n := n) (G := G) H ∪
        overgroupEventFinset (n := n) (G := G) J).card +
      Fintype.card (NowhereZeroGMap (H ⊔ J)) =
    Fintype.card (NowhereZeroGMap H) + Fintype.card (NowhereZeroGMap J) := by
  have hGsup : G ≤ H ⊔ J := by
    exact hGH.trans le_sup_left
  rw [← card_overgroupEventFinset (n := n) hGH,
    ← card_overgroupEventFinset (n := n) hGJ,
    ← card_overgroupEventFinset (n := n) hGsup,
    ← overgroupEventFinset_inter_eq_overgroupEventFinset_sup (n := n) hGH hGJ,
    Finset.card_union_add_card_inter]

/-- Exact inclusion-exclusion for two overgroup events. -/
theorem card_overgroupEventFinset_union
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (hGJ : G ≤ J) :
    (overgroupEventFinset (n := n) (G := G) H ∪
        overgroupEventFinset (n := n) (G := G) J).card =
      Fintype.card (NowhereZeroGMap H) +
        Fintype.card (NowhereZeroGMap J) -
        Fintype.card (NowhereZeroGMap (H ⊔ J)) := by
  have hadd := card_overgroupEventFinset_union_add_card_sup (n := n) (G := G) hGH hGJ
  omega

theorem overgroupFamilyEventUnionFinset_singleton
    {G H : Subgroup (Equiv.Perm (Fin n))} :
    overgroupFamilyEventUnionFinset (n := n) (G := G) ({H} : Finset (Subgroup (Equiv.Perm (Fin n)))) =
      overgroupEventFinset (n := n) (G := G) H := by
  classical
  ext t
  rw [mem_overgroupFamilyEventUnionFinset_iff, mem_overgroupEventFinset_iff]
  simp

theorem overgroupFamilyEventUnionFinset_pair
    {G H J : Subgroup (Equiv.Perm (Fin n))} :
    overgroupFamilyEventUnionFinset (n := n) (G := G) ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))) =
      overgroupEventFinset (n := n) (G := G) H ∪
        overgroupEventFinset (n := n) (G := G) J := by
  classical
  ext t
  rw [mem_overgroupFamilyEventUnionFinset_iff, Finset.mem_union, mem_overgroupEventFinset_iff,
    mem_overgroupEventFinset_iff]
  simp

theorem mem_minimalProperOvergroupEventUnion_of_symm_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G}
    (hGt : G < Sym t.toFun) :
    t ∈ minimalProperOvergroupEventUnion (n := n) G := by
  obtain ⟨H, hHmin, hHSym⟩ :=
    exists_minimalProperOvergroup_le_of_lt (n := n) (G := G) (K := Sym t.toFun) hGt
  refine ⟨H, hHmin, ?_⟩
  exact isGMap_of_le_Sym hHSym

theorem mem_minimalProperOvergroupEventUnionFinset_of_symm_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G}
    (hGt : G < Sym t.toFun) :
    t ∈ minimalProperOvergroupEventUnionFinset (n := n) G := by
  simpa using
    mem_minimalProperOvergroupEventUnion_of_symm_lt (n := n) (G := G) (t := t) hGt

/-- If exact witnesses do not exist, every nowhere-zero `G`-map lies in a proper
overgroup event. -/
theorem mem_properOvergroupEventUnion_of_not_exact
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hNo : ¬ Nonempty (ExactNowhereZeroGMap G))
    (t : NowhereZeroGMap G) :
    t ∈ properOvergroupEventUnion (n := n) G := by
  have hGle : G ≤ Sym t.toFun := IsGMap.le_Sym t.isGMap
  have hNe : Sym t.toFun ≠ G := by
    intro hEq
    exact hNo ⟨⟨t, hEq⟩⟩
  refine ⟨Sym t.toFun, ?_, isGMap_Sym t.toFun⟩
  exact lt_of_le_of_ne hGle fun hEq => hNe hEq.symm

/-- If exact witnesses do not exist, every nowhere-zero `G`-map already lies in
some minimal proper overgroup event. -/
theorem mem_minimalProperOvergroupEventUnion_of_not_exact
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hNo : ¬ Nonempty (ExactNowhereZeroGMap G))
    (t : NowhereZeroGMap G) :
    t ∈ minimalProperOvergroupEventUnion (n := n) G := by
  have hGle : G ≤ Sym t.toFun := IsGMap.le_Sym t.isGMap
  have hNe : Sym t.toFun ≠ G := by
    intro hEq
    exact hNo ⟨⟨t, hEq⟩⟩
  exact mem_minimalProperOvergroupEventUnion_of_symm_lt (n := n) (G := G) (t := t)
    (lt_of_le_of_ne hGle fun hEq => hNe hEq.symm)

theorem univ_subset_properOvergroupEventUnion_of_not_exact
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hNo : ¬ Nonempty (ExactNowhereZeroGMap G)) :
    (Set.univ : Set (NowhereZeroGMap G)) ⊆ properOvergroupEventUnion (n := n) G := by
  intro t _
  exact mem_properOvergroupEventUnion_of_not_exact (n := n) hNo t

theorem univ_subset_minimalProperOvergroupEventUnion_of_not_exact
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hNo : ¬ Nonempty (ExactNowhereZeroGMap G)) :
    (Set.univ : Set (NowhereZeroGMap G)) ⊆ minimalProperOvergroupEventUnion (n := n) G := by
  intro t _
  exact mem_minimalProperOvergroupEventUnion_of_not_exact (n := n) hNo t

/-- Outside the minimal proper-overgroup event union, the symmetry group drops to
exactly `G`. -/
theorem symm_eq_of_not_mem_minimalProperOvergroupEventUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G}
    (ht : t ∉ minimalProperOvergroupEventUnion (n := n) G) :
    Sym t.toFun = G := by
  have hGle : G ≤ Sym t.toFun := IsGMap.le_Sym t.isGMap
  by_contra hNe
  have hLt : G < Sym t.toFun := by
    exact lt_of_le_of_ne hGle fun hEq => hNe hEq.symm
  exact ht (mem_minimalProperOvergroupEventUnion_of_symm_lt (n := n) (G := G) (t := t) hLt)

@[simp] theorem not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G} :
    t ∉ minimalProperOvergroupEventUnion (n := n) G ↔
      Sym t.toFun = G := by
  constructor
  · exact symm_eq_of_not_mem_minimalProperOvergroupEventUnion (n := n)
  · intro hSym ht
    rcases mem_minimalProperOvergroupEventUnion_iff (n := n) (G := G) (t := t) |>.1 ht with
      ⟨H, hH, htH⟩
    have hProper : G < H := hH.1
    have hHle : H ≤ Sym t.toFun := IsGMap.le_Sym htH
    have : H ≤ G := by simpa [hSym] using hHle
    exact hProper.not_ge this

@[simp] theorem not_mem_minimalProperOvergroupEventUnionFinset_iff_symm_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G} :
    t ∉ minimalProperOvergroupEventUnionFinset (n := n) G ↔
      Sym t.toFun = G := by
  simpa [mem_minimalProperOvergroupEventUnionFinset_iff] using
    (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq (n := n) (G := G) (t := t))

/-- Bundled exact witness extracted from a map outside the minimal event union. -/
def exactNowhereZeroGMapOfNotMemMinimalProperOvergroupEventUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G}
    (ht : t ∉ minimalProperOvergroupEventUnion (n := n) G) :
    ExactNowhereZeroGMap G where
  toNowhereZeroGMap := t
  exactSymmetry := symm_eq_of_not_mem_minimalProperOvergroupEventUnion (n := n) ht

/-- Finset-form extraction of a bundled exact witness outside the minimal event
union. -/
def exactNowhereZeroGMapOfNotMemMinimalProperOvergroupEventUnionFinset
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G}
    (ht : t ∉ minimalProperOvergroupEventUnionFinset (n := n) G) :
    ExactNowhereZeroGMap G :=
  exactNowhereZeroGMapOfNotMemMinimalProperOvergroupEventUnion
    (n := n) (t := t) (by
      intro hmem
      exact ht ((mem_minimalProperOvergroupEventUnionFinset_iff (n := n) (G := G) (t := t)).2 hmem))

/-- A map outside the minimal proper-overgroup event union yields an FPF
representation of `G`. -/
theorem fpfRepresentable_of_not_mem_minimalProperOvergroupEventUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G}
    (ht : t ∉ minimalProperOvergroupEventUnion (n := n) G) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact ⟨exactNowhereZeroGMapOfNotMemMinimalProperOvergroupEventUnion (n := n) ht⟩

theorem fpfRepresentable_of_not_mem_minimalProperOvergroupEventUnionFinset
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G}
    (ht : t ∉ minimalProperOvergroupEventUnionFinset (n := n) G) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact ⟨exactNowhereZeroGMapOfNotMemMinimalProperOvergroupEventUnionFinset (n := n) ht⟩

/-- Strictly subfull minimal-event union cardinality forces an exact witness. -/
theorem exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hcard :
      (minimalProperOvergroupEventUnionFinset (n := n) G).card <
        Fintype.card (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  classical
  obtain ⟨t, -, ht⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (s := minimalProperOvergroupEventUnionFinset (n := n) G)
      (t := (Finset.univ : Finset (NowhereZeroGMap G))) (by simpa using hcard)
  exact ⟨exactNowhereZeroGMapOfNotMemMinimalProperOvergroupEventUnionFinset (n := n) ht⟩

/-- Strictly subfull minimal-event union cardinality forces FPF-representability. -/
theorem fpfRepresentable_of_minimalProperOvergroupEventUnion_card_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hcard :
      (minimalProperOvergroupEventUnionFinset (n := n) G).card <
        Fintype.card (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt (n := n) hcard

theorem card_minimalProperOvergroupEventUnionFinset_eq_singleton
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G = ({H} : Finset (Subgroup (Equiv.Perm (Fin n))))) :
    (minimalProperOvergroupEventUnionFinset (n := n) G).card =
      Fintype.card (NowhereZeroGMap H) := by
  have hHmem : H ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    simp
  have hGH : G ≤ H :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).1 hHmem |>.1.le
  simpa [minimalProperOvergroupEventUnionFinset, hEnum,
      overgroupFamilyEventUnionFinset_singleton (n := n) (G := G) (H := H)] using
    card_overgroupEventFinset (n := n) (G := G) (H := H) hGH

theorem card_minimalProperOvergroupEventUnionFinset_eq_pair
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n))))) :
    (minimalProperOvergroupEventUnionFinset (n := n) G).card =
      Fintype.card (NowhereZeroGMap H) +
        Fintype.card (NowhereZeroGMap J) -
        Fintype.card (NowhereZeroGMap (H ⊔ J)) := by
  have hHmem : H ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    simp
  have hJmem : J ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    simp
  have hGH : G ≤ H :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).1 hHmem |>.1.le
  have hGJ : G ≤ J :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := J)).1 hJmem |>.1.le
  simpa [minimalProperOvergroupEventUnionFinset, hEnum,
      overgroupFamilyEventUnionFinset_pair (n := n) (G := G) (H := H) (J := J)] using
    card_overgroupEventFinset_union (n := n) (G := G) (H := H) (J := J) hGH hGJ

/-- If there are no minimal proper overgroups and at least one nowhere-zero
`G`-map, then that map is already exact. -/
theorem exists_exactNowhereZeroGMap_of_no_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hEmpty : minimalProperOvergroupsFinset (n := n) G = ∅)
    (hNonempty : Nonempty (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  rcases hNonempty with ⟨t⟩
  refine ⟨exactNowhereZeroGMapOfNotMemMinimalProperOvergroupEventUnionFinset (n := n) (t := t) ?_⟩
  simp [minimalProperOvergroupEventUnionFinset, overgroupFamilyEventUnionFinset, hEmpty]

/-- Singleton minimal-overgroup criterion. -/
theorem exists_exactNowhereZeroGMap_of_singleton_minimalProperOvergroups_card_lt
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hCard : Fintype.card (NowhereZeroGMap H) <
      Fintype.card (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  have hUnionCard :=
    card_minimalProperOvergroupEventUnionFinset_eq_singleton (n := n) (G := G) (H := H) hEnum
  apply exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt (n := n) (G := G)
  rw [hUnionCard]
  exact hCard

/-- Two-minimal-overgroup criterion via exact inclusion-exclusion. -/
theorem exists_exactNowhereZeroGMap_of_pair_minimalProperOvergroups_card_lt
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hCard :
      Fintype.card (NowhereZeroGMap H) +
        Fintype.card (NowhereZeroGMap J) -
        Fintype.card (NowhereZeroGMap (H ⊔ J)) <
      Fintype.card (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  have hUnionCard :=
    card_minimalProperOvergroupEventUnionFinset_eq_pair (n := n) (G := G) (H := H) (J := J) hEnum
  apply exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt (n := n) (G := G)
  rw [hUnionCard]
  exact hCard

/-- In the `≤ 2` minimal-overgroup regime, the honest endpoint is still the
strict union-card inequality. -/
theorem exists_exactNowhereZeroGMap_of_minimalProperOvergroups_card_le_two_and_union_card_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    (_hCount : (minimalProperOvergroupsFinset (n := n) G).card ≤ 2)
    (hCard :
      (minimalProperOvergroupEventUnionFinset (n := n) G).card <
        Fintype.card (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) :=
  exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt (n := n) hCard

/-- FPF endpoint in the `≤ 2` minimal-overgroup regime, assuming the honest
strict union-card inequality. -/
theorem fpfRepresentable_of_minimalProperOvergroups_card_le_two_and_union_card_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hCount : (minimalProperOvergroupsFinset (n := n) G).card ≤ 2)
    (hCard :
      (minimalProperOvergroupEventUnionFinset (n := n) G).card <
        Fintype.card (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_minimalProperOvergroups_card_le_two_and_union_card_lt
    (n := n) hCount hCard

/-- Two-minimal-overgroup FPF endpoint via exact inclusion-exclusion. -/
theorem fpfRepresentable_of_pair_minimalProperOvergroups_card_lt
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hCard :
      Fintype.card (NowhereZeroGMap H) +
        Fintype.card (NowhereZeroGMap J) -
        Fintype.card (NowhereZeroGMap (H ⊔ J)) <
      Fintype.card (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_pair_minimalProperOvergroups_card_lt
    (n := n) hEnum hCard

end PermGroupBoolean.Q2fpf

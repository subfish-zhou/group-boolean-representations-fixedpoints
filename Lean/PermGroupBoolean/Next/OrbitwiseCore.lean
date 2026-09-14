import PermGroupBoolean.Next.OrbitwiseColouring

namespace Orbitwise.Core

open RelativeColouring

universe u

variable {X : Type u} [Fintype X]

def core (H G : Subgroup (Equiv.Perm X)) : Subgroup H :=
  (G.subgroupOf H).normalCore

instance core_normal (H G : Subgroup (Equiv.Perm X)) : (core H G).Normal :=
  Subgroup.normalCore_normal _

omit [Fintype X] in
theorem core_le (H G : Subgroup (Equiv.Perm X)) : core H G ≤ G.subgroupOf H :=
  Subgroup.normalCore_le _

omit [Fintype X] in
theorem core_source_le (H G : Subgroup (Equiv.Perm X)) :
    (core H G).map H.subtype ≤ G := by
  rintro _ ⟨a, ha, rfl⟩
  exact core_le H G ha

abbrev Domain (H G : Subgroup (Equiv.Perm X)) := OrbitQuotient H.subtype (core H G)

def action (H G : Subgroup (Equiv.Perm X)) : H →* Equiv.Perm (Domain H G) :=
  quotientAction H.subtype (core H G)

def imageH (H G : Subgroup (Equiv.Perm X)) : Subgroup (Equiv.Perm (Domain H G)) :=
  (action H G).range

def imageG (H G : Subgroup (Equiv.Perm X)) : Subgroup (Equiv.Perm (Domain H G)) :=
  (G.subgroupOf H).map (action H G)

omit [Fintype X] in
theorem imageG_le_imageH (H G : Subgroup (Equiv.Perm X)) :
    imageG H G ≤ imageH H G := Subgroup.map_le_range _ _

omit [Fintype X] in
@[simp] theorem action_class (H G : Subgroup (Equiv.Perm X)) (h : H) (x : X) :
    action H G h (orbitClass H.subtype (core H G) x) =
      orbitClass H.subtype (core H G) (h.val x) := rfl

theorem compression (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hclosed : OrbitClosed H G) :
    (action H G).ker ≤ G.subgroupOf H ∧
      OrbitClosed (imageH H G) (imageG H G) ∧
      ∀ k, ExactColouring k H G ↔ ExactColouring k (imageH H G) (imageG H G) :=
  normal_compression_perm H G hGH (core H G) (core_le H G) hclosed

theorem kernel_le (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hclosed : OrbitClosed H G) : (action H G).ker ≤ G.subgroupOf H :=
  (compression H G hGH hclosed).1

theorem image_orbitClosed (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hclosed : OrbitClosed H G) : OrbitClosed (imageH H G) (imageG H G) :=
  (compression H G hGH hclosed).2.1

theorem exact_iff (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hclosed : OrbitClosed H G) (k : ℕ) :
    ExactColouring k H G ↔ ExactColouring k (imageH H G) (imageG H G) :=
  (compression H G hGH hclosed).2.2 k

def Structure (H G : Subgroup (Equiv.Perm X)) : Prop :=
  OrbitwiseStructure (imageH H G)

theorem quotient_exists_three (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hclosed : OrbitClosed H G) (hs : Structure H G) :
    ExactColouring 3 (imageH H G) (imageG H G) :=
  Orbitwise.exists_three (imageH H G) (imageG H G) (imageG_le_imageH H G)
    (image_orbitClosed H G hGH hclosed) hs

theorem exists_three (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hclosed : OrbitClosed H G) (hs : Structure H G) : ExactColouring 3 H G :=
  (exact_iff H G hGH hclosed 3).mpr (quotient_exists_three H G hGH hclosed hs)

end Orbitwise.Core

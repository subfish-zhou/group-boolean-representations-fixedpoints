import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Nilpotent

namespace NormalizerEscape

variable {A B : Type*} [Group A] [Group B]

theorem comap_isSubnormal {S : Subgroup B} (hS : S.IsSubnormal) (f : A →* B) :
    (S.comap f).IsSubnormal := by
  induction hS with
  | top => simp
  | step S T hST _ hN ih =>
    refine Subgroup.IsSubnormal.step _ _ (Subgroup.comap_mono hST) ih ?_
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer
      (Subgroup.comap_mono hST)).mpr
    exact (Subgroup.comap_mono
      ((Subgroup.normal_subgroupOf_iff_le_normalizer hST).mp hN)).trans
      (Subgroup.le_normalizer_comap f)

theorem subnormal_eq_top_of_self_normalizing {S : Subgroup A}
    (hS : S.IsSubnormal) (hself : S.normalizer = S) : S = ⊤ := by
  induction hS with
  | top => rfl
  | step S T hST _ hN ih =>
    have hTS : T ≤ S :=
      ((Subgroup.normal_subgroupOf_iff_le_normalizer hST).mp hN).trans hself.le
    have heq : S = T := le_antisymm hST hTS
    subst T
    exact ih hself

theorem subnormal_lt_normalizer {S : Subgroup A}
    (hS : S.IsSubnormal) (hproper : S < ⊤) : S < S.normalizer := by
  refine lt_of_le_of_ne Subgroup.le_normalizer ?_
  intro heq
  exact hproper.ne (subnormal_eq_top_of_self_normalizing hS heq.symm)

theorem restrict_isSubnormal {S L H : Subgroup A} (hLH : L ≤ H)
    (hS : (S.subgroupOf H).IsSubnormal) : (S.subgroupOf L).IsSubnormal :=
  comap_isSubnormal hS (Subgroup.inclusion hLH)

theorem self_normalizing_of_intersection {S L H : Subgroup A}
    (hSL : S ≤ L) (hLH : L ≤ H)
    (hinter : L ⊓ (H ⊓ S.normalizer) = S) :
    (S.subgroupOf L).normalizer = S.subgroupOf L := by
  rw [← Subgroup.subgroupOf_normalizer_eq hSL]
  ext x
  constructor
  · intro hx
    have hx' : x.val ∈ L ⊓ (H ⊓ S.normalizer) :=
      ⟨x.property, hLH x.property, hx⟩
    exact hinter ▸ hx'
  · intro hx
    exact Subgroup.le_normalizer hx

theorem eq_of_subnormal_intersection {S L H : Subgroup A}
    (hSL : S ≤ L) (hLH : L ≤ H)
    (hS : (S.subgroupOf H).IsSubnormal)
    (hinter : L ⊓ (H ⊓ S.normalizer) = S) : L = S := by
  have htop := subnormal_eq_top_of_self_normalizing
    (restrict_isSubnormal hLH hS) (self_normalizing_of_intersection hSL hLH hinter)
  apply le_antisymm _ hSL
  intro x hx
  have : (⟨x, hx⟩ : L) ∈ S.subgroupOf L := by rw [htop]; trivial
  exact this

theorem nilpotent_of_le {L H : Subgroup A} (hLH : L ≤ H)
    [Group.IsNilpotent H] : Group.IsNilpotent L :=
  nilpotent_of_surjective (Subgroup.subgroupOfEquivOfLe hLH).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hLH).surjective

theorem eq_of_nilpotent_intersection {S L H : Subgroup A}
    (hSL : S ≤ L) (hLH : L ≤ H) [Group.IsNilpotent H]
    (hinter : L ⊓ (H ⊓ S.normalizer) = S) : L = S := by
  letI : Group.IsNilpotent L := nilpotent_of_le hLH
  have htop :=
    normalizerCondition_iff_only_full_group_self_normalizing.mp
      (normalizerCondition_of_isNilpotent (G := L)) (S.subgroupOf L)
      (self_normalizing_of_intersection hSL hLH hinter)
  apply le_antisymm _ hSL
  intro x hx
  have : (⟨x, hx⟩ : L) ∈ S.subgroupOf L := by rw [htop]; trivial
  exact this

end NormalizerEscape

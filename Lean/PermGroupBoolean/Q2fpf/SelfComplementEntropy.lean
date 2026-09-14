import PermGroupBoolean.Q2fpf.NonzeroFixedTargetCount
import Mathlib.Data.Fintype.Card

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

private theorem groundOrbitRel_of_sourceStabilizerGroundOrbitRel
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n} {i j : Fin n}
    (h : sourceStabilizerGroundOrbitRel G x i j) :
    groundOrbitRel G i j := by
  rcases h with ⟨σ, hσ⟩
  exact ⟨⟨σ, σ.property.1⟩, hσ⟩

private theorem source_coordinate_eq_of_sourceStabilizerGroundOrbitRel
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n} {i j : Fin n}
    (h : sourceStabilizerGroundOrbitRel G x i j) :
    x i = x j := by
  exact
    (fixedTargets_iff_orbit_constant (G := G) (x := x) (t := x)).1
      (by
        intro σ hσ
        exact hσ.2) h

private theorem selfComplement_coordinate_flip
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    {g : G} (hComp : x.rightAct (g : Equiv.Perm (Fin n)) = x.complement)
    (i : Fin n) :
    x ((g : Equiv.Perm (Fin n)) i) = !(x i) := by
  simpa [BoolSeq.rightAct_apply, BoolSeq.complement] using congrFun hComp i

private theorem not_sourceStabilizerGroundOrbitRel_image_of_selfComplement
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    {g : G} (hComp : x.rightAct (g : Equiv.Perm (Fin n)) = x.complement)
    (i : Fin n) :
    ¬ sourceStabilizerGroundOrbitRel G x i ((g : Equiv.Perm (Fin n)) i) := by
  intro hij
  have hConst : x i = x ((g : Equiv.Perm (Fin n)) i) :=
    source_coordinate_eq_of_sourceStabilizerGroundOrbitRel hij
  have hFlip : x ((g : Equiv.Perm (Fin n)) i) = !(x i) :=
    selfComplement_coordinate_flip hComp i
  have hEq : x i = !(x i) := hConst.trans hFlip
  cases hxi : x i <;> simp [hxi] at hEq

private theorem not_sourceStabilizerGroundOrbitRel_of_not_groundOrbitRel
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n} {i j : Fin n}
    (h : ¬ groundOrbitRel G i j) :
    ¬ sourceStabilizerGroundOrbitRel G x i j := by
  intro hij
  exact h (groundOrbitRel_of_sourceStabilizerGroundOrbitRel hij)

private theorem groundOrbitRel_image
    {G : Subgroup (Equiv.Perm (Fin n))} (g : G) (i : Fin n) :
    groundOrbitRel G i ((g : Equiv.Perm (Fin n)) i) :=
  ⟨g, rfl⟩

private theorem not_groundOrbitRel_image_left_of_not_groundOrbitRel
    {G : Subgroup (Equiv.Perm (Fin n))} {i j : Fin n}
    (g : G) (h : ¬ groundOrbitRel G i j) :
    ¬ groundOrbitRel G ((g : Equiv.Perm (Fin n)) i) j := by
  intro hij
  exact h (groundOrbitRel_trans (groundOrbitRel_image g i) hij)

private theorem not_groundOrbitRel_image_right_of_not_groundOrbitRel
    {G : Subgroup (Equiv.Perm (Fin n))} {i j : Fin n}
    (g : G) (h : ¬ groundOrbitRel G i j) :
    ¬ groundOrbitRel G i ((g : Equiv.Perm (Fin n)) j) := by
  intro hij
  exact h
    (groundOrbitRel_trans hij (groundOrbitRel_symm (groundOrbitRel_image g j)))

private theorem not_groundOrbitRel_image_image_of_not_groundOrbitRel
    {G : Subgroup (Equiv.Perm (Fin n))} {i j : Fin n}
    (g : G) (h : ¬ groundOrbitRel G i j) :
    ¬ groundOrbitRel G ((g : Equiv.Perm (Fin n)) i) ((g : Equiv.Perm (Fin n)) j) := by
  intro hij
  exact h
    (groundOrbitRel_trans
      (groundOrbitRel_trans (groundOrbitRel_image g i) hij)
      (groundOrbitRel_symm (groundOrbitRel_image g j)))

private theorem quotient_mk_ne_of_not_sourceStabilizerGroundOrbitRel
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n} {i j : Fin n}
    (h : ¬ sourceStabilizerGroundOrbitRel G x i j) :
    (⟦i⟧ : SourceStabilizerGroundOrbitQuotient G x) ≠ ⟦j⟧ := by
  intro hij
  exact h (Quotient.exact hij)

private def selfComplementOrbitClassGet
    {G : Subgroup (Equiv.Perm (Fin n))} (x : BoolSeq n)
    (g : G) (i j : Fin n) :
    Fin 4 → SourceStabilizerGroundOrbitQuotient G x :=
  fun a =>
    if a = 0 then ⟦i⟧ else
      if a = 1 then ⟦((g : Equiv.Perm (Fin n)) i)⟧ else
        if a = 2 then ⟦j⟧ else ⟦((g : Equiv.Perm (Fin n)) j)⟧

private theorem selfComplementOrbitClassGet_injective
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (g : G)
    (hComp : x.rightAct (g : Equiv.Perm (Fin n)) = x.complement)
    {i j : Fin n} (h : ¬ groundOrbitRel G i j) :
    Function.Injective (selfComplementOrbitClassGet x g i j) := by
  have h01 :
      (⟦i⟧ : SourceStabilizerGroundOrbitQuotient G x) ≠
        ⟦((g : Equiv.Perm (Fin n)) i)⟧ :=
    quotient_mk_ne_of_not_sourceStabilizerGroundOrbitRel
      (not_sourceStabilizerGroundOrbitRel_image_of_selfComplement hComp i)
  have h02 :
      (⟦i⟧ : SourceStabilizerGroundOrbitQuotient G x) ≠ ⟦j⟧ :=
    quotient_mk_ne_of_not_sourceStabilizerGroundOrbitRel
      (not_sourceStabilizerGroundOrbitRel_of_not_groundOrbitRel h)
  have h03 :
      (⟦i⟧ : SourceStabilizerGroundOrbitQuotient G x) ≠
        ⟦((g : Equiv.Perm (Fin n)) j)⟧ :=
    quotient_mk_ne_of_not_sourceStabilizerGroundOrbitRel
      (not_sourceStabilizerGroundOrbitRel_of_not_groundOrbitRel
        (not_groundOrbitRel_image_right_of_not_groundOrbitRel g h))
  have h12 :
      (⟦((g : Equiv.Perm (Fin n)) i)⟧ : SourceStabilizerGroundOrbitQuotient G x) ≠
        ⟦j⟧ :=
    quotient_mk_ne_of_not_sourceStabilizerGroundOrbitRel
      (not_sourceStabilizerGroundOrbitRel_of_not_groundOrbitRel
        (not_groundOrbitRel_image_left_of_not_groundOrbitRel g h))
  have h13 :
      (⟦((g : Equiv.Perm (Fin n)) i)⟧ : SourceStabilizerGroundOrbitQuotient G x) ≠
        ⟦((g : Equiv.Perm (Fin n)) j)⟧ :=
    quotient_mk_ne_of_not_sourceStabilizerGroundOrbitRel
      (not_sourceStabilizerGroundOrbitRel_of_not_groundOrbitRel
        (not_groundOrbitRel_image_image_of_not_groundOrbitRel g h))
  have h23 :
      (⟦j⟧ : SourceStabilizerGroundOrbitQuotient G x) ≠
        ⟦((g : Equiv.Perm (Fin n)) j)⟧ :=
    quotient_mk_ne_of_not_sourceStabilizerGroundOrbitRel
      (not_sourceStabilizerGroundOrbitRel_image_of_selfComplement hComp j)
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [selfComplementOrbitClassGet] at hab ⊢
  all_goals
    first
    | exact h01 hab
    | exact h01 hab.symm
    | exact h02 hab
    | exact h02 hab.symm
    | exact h03 hab
    | exact h03 hab.symm
    | exact h12 hab
    | exact h12 hab.symm
    | exact h13 hab
    | exact h13 hab.symm
    | exact h23 hab
    | exact h23 hab.symm

private noncomputable def fourEmbedding_sourceStabilizerGroundOrbitQuotient_of_selfComplement_aux
    {G : Subgroup (Equiv.Perm (Fin n))} (x : BoolSeq n)
    (g : G)
    (hComp : x.rightAct (g : Equiv.Perm (Fin n)) = x.complement)
    {i j : Fin n} (h : ¬ groundOrbitRel G i j) :
    Fin 4 ↪ SourceStabilizerGroundOrbitQuotient G x where
  toFun := selfComplementOrbitClassGet x g i j
  inj' := selfComplementOrbitClassGet_injective g hComp h

noncomputable def fourEmbedding_sourceStabilizerGroundOrbitQuotient_of_selfComplement
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hSelfComplement :
      ∃ g : G, x.rightAct (g : Equiv.Perm (Fin n)) = x.complement)
    (hDistinctGroundOrbits :
      ∃ i j : Fin n, ¬ groundOrbitRel G i j) :
    Fin 4 ↪ SourceStabilizerGroundOrbitQuotient G x := by
  classical
  let g : G := Classical.choose hSelfComplement
  have hg : x.rightAct (g : Equiv.Perm (Fin n)) = x.complement :=
    Classical.choose_spec hSelfComplement
  let i : Fin n := Classical.choose hDistinctGroundOrbits
  let j : Fin n := Classical.choose (Classical.choose_spec hDistinctGroundOrbits)
  have hij : ¬ groundOrbitRel G i j :=
    Classical.choose_spec (Classical.choose_spec hDistinctGroundOrbits)
  exact
    fourEmbedding_sourceStabilizerGroundOrbitQuotient_of_selfComplement_aux
      x g hg hij

theorem four_le_card_sourceStabilizerGroundOrbitQuotient_of_selfComplement
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hSelfComplement :
      ∃ g : G, x.rightAct (g : Equiv.Perm (Fin n)) = x.complement)
    (hDistinctGroundOrbits :
      ∃ i j : Fin n, ¬ groundOrbitRel G i j) :
    4 ≤ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) := by
  let f :=
    fourEmbedding_sourceStabilizerGroundOrbitQuotient_of_selfComplement
      G x hSelfComplement hDistinctGroundOrbits
  simpa using Fintype.card_le_of_injective f f.injective

theorem fifteen_le_card_nonzeroFixedTargets_of_selfComplement
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hSelfComplement :
      ∃ g : G, x.rightAct (g : Equiv.Perm (Fin n)) = x.complement)
    (hDistinctGroundOrbits :
      ∃ i j : Fin n, ¬ groundOrbitRel G i j) :
    15 ≤ Fintype.card (NonzeroFixedTargets G x) := by
  have hFour :
      4 ≤ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) :=
    four_le_card_sourceStabilizerGroundOrbitQuotient_of_selfComplement
      G x hSelfComplement hDistinctGroundOrbits
  rw [card_nonzeroFixedTargets]
  have hPow :
      2 ^ 4 ≤ 2 ^ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) :=
    pow_right_monotone (by omega) hFour
  have hSixteen :
      16 ≤ 2 ^ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) := by
    simpa using hPow
  omega

end PermGroupBoolean.Q2fpf

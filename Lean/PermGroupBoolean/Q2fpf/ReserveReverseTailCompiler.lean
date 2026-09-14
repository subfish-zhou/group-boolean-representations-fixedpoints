/-
Copyright (c) 2026 Ziyu Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Zhou
-/
import PermGroupBoolean.Q2nono.Q2StrongerNoNoBuilder
import PermGroupBoolean.Q2fpf.ReverseTailCompiler

/-!
# Reserve data to a fixed-point-free representative

This file closes the interface between the reserve/graph stabilizer packet and
`ReverseTailCompiler`.  In particular, `OutsideExactIn` is proved here from the
reserve hypotheses; it is not an input to the final compiler.
-/

open PermGroupBoolean

namespace PermGroupBoolean.ReserveReverseTailCompiler

open BoolSeq
open BooleanQ2
open BooleanQ2.TailFSurgery
open XorTwist
open ReverseTailCompiler
open Q2nono.Q2StrongerNoNoBuilder

variable {n : Nat}
noncomputable section

/-- The reserve outside map: identity on `A`, the graph label on `R`, and the
fixed sink `z0` everywhere else.  The order of the tests is intentional. -/
noncomputable def reserveOutside
    (A R : Set (BoolSeq n)) (α : BoolSeq n → BoolSeq n) (z0 : BoolSeq n) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ A then x else if x ∈ R then α x else z0

@[simp] theorem reserveOutside_apply_A
    {A R : Set (BoolSeq n)} {α : BoolSeq n → BoolSeq n} {z0 x : BoolSeq n}
    (hx : x ∈ A) : reserveOutside A R α z0 x = x := by
  simp [reserveOutside, hx]

@[simp] theorem reserveOutside_apply_R
    {A R : Set (BoolSeq n)} {α : BoolSeq n → BoolSeq n} {z0 x : BoolSeq n}
    (hdisj : Disjoint R A) (hx : x ∈ R) :
    reserveOutside A R α z0 x = α x := by
  have hxA : x ∉ A := Set.disjoint_left.mp hdisj hx
  simp [reserveOutside, hx, hxA]

@[simp] theorem reserveOutside_apply_sink
    {A R : Set (BoolSeq n)} {α : BoolSeq n → BoolSeq n} {z0 x : BoolSeq n}
    (hxA : x ∉ A) (hxR : x ∉ R) :
    reserveOutside A R α z0 x = z0 := by
  simp [reserveOutside, hxA, hxR]

/-- The fully explicit `F / A / R / sink` map used before the XOR twist. -/
noncomputable def reserveTailMap
    (F A R : Set (BoolSeq n)) (α : BoolSeq n → BoolSeq n)
    (z0 : BoolSeq n) (tail : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  spliceOnF F tail (reserveOutside A R α z0)

/-- Reserve data prove exactness of the outside packet inside the pointwise
stabilizer of `F`.  This is the key bridge which replaces a caller-supplied
`OutsideExactIn` assumption.

`hfix_mem` and `hmem_fix` say that `U` is exactly the pointwise stabilizer of
`F`, in the two directions actually used by the proof. -/
theorem reserveOutside_exact
    (G U : Subgroup (Equiv.Perm (Fin n)))
    (F C A R : Set (BoolSeq n))
    (α : BoolSeq n → BoolSeq n) (z0 : BoolSeq n)
    (hCF : C = Fᶜ)
    (hA_out : A ⊆ C) (hR_out : R ⊆ C)
    (hRA_disj : Disjoint R A)
    (hα_out : ∀ r ∈ R, α r ∈ C)
    (hα_ne : ∀ r ∈ R, α r ≠ r)
    (hz0F : z0 ∈ F)
    (hfix_mem : ∀ σ : Equiv.Perm (Fin n),
      (∀ x ∈ F, x.rightAct σ = x) → σ ∈ U)
    (hmem_fix : ∀ σ : Equiv.Perm (Fin n), σ ∈ U →
      ∀ x ∈ F, x.rightAct σ = x)
    (h_exact : Q2nono.Q2StrongerNoNo.stabSet U A ⊓
      Q2nono.Q2StrongerNoNo.stabGraph U R α = G) :
    OutsideExactIn G F (reserveOutside A R α z0) := by
  let o := reserveOutside A R α z0
  have hGsub : G ≤ Q2nono.Q2StrongerNoNo.stabSet U A ⊓
      Q2nono.Q2StrongerNoNo.stabGraph U R α := by
    rw [h_exact]
  have ho_spec : PieceSpec o A R C α z0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact reserveOutside_apply_A hx
    · intro x hx
      exact reserveOutside_apply_R hRA_disj hx
    · intro x _ hxA hxR
      exact reserveOutside_apply_sink hxA hxR
  have hnonfix : ∀ x, x ∈ C → x ∉ A → o x ≠ x := by
    intro x hxC hxA
    by_cases hxR : x ∈ R
    · rw [ho_spec.on_R x hxR]
      exact hα_ne x hxR
    · rw [ho_spec.on_sink x hxC hxA hxR]
      intro heq
      have hxnotF : x ∉ F := by
        rw [hCF] at hxC
        exact hxC
      exact hxnotF (heq ▸ hz0F)
  have hoG : IsGMap G o := by
    intro σ hσ x
    have hs := hGsub hσ
    have hsA : σ ∈ Q2nono.Q2StrongerNoNo.stabSet U A := (Subgroup.mem_inf.mp hs).1
    have hsR : σ ∈ Q2nono.Q2StrongerNoNo.stabGraph U R α := (Subgroup.mem_inf.mp hs).2
    by_cases hxA : x ∈ A
    · have hxσA : x.rightAct σ ∈ A := (hsA.2 x).mp hxA
      rw [ho_spec.on_A x hxA, ho_spec.on_A _ hxσA]
    · have hxσA : x.rightAct σ ∉ A := fun h => hxA ((hsA.2 x).mpr h)
      by_cases hxR : x ∈ R
      · have hxσR : x.rightAct σ ∈ R := (hsR.2.1 x).mp hxR
        rw [ho_spec.on_R x hxR, ho_spec.on_R _ hxσR]
        exact hsR.2.2 x hxR
      · have hxσR : x.rightAct σ ∉ R := fun h => hxR ((hsR.2.1 x).mpr h)
        change reserveOutside A R α z0 (x.rightAct σ) =
          (reserveOutside A R α z0 x).rightAct σ
        rw [reserveOutside_apply_sink hxA hxR,
          reserveOutside_apply_sink hxσA hxσR]
        exact (hmem_fix σ hsA.1 z0 hz0F).symm
  refine ⟨hoG, ?_⟩
  intro σ hσfix hσG
  have hσU : σ ∈ U := hfix_mem σ hσfix
  have hbreak : ∃ x : BoolSeq n, o (x.rightAct σ) ≠ (o x).rightAct σ := by
    by_cases hσA : σ ∈ Q2nono.Q2StrongerNoNo.stabSet U A
    · have hσGraph : σ ∉ Q2nono.Q2StrongerNoNo.stabGraph U R α := by
        intro hg
        apply hσG
        rw [← h_exact]
        exact Subgroup.mem_inf.mpr ⟨hσA, hg⟩
      exact break_graph (G := G) hCF hRA_disj hα_out hR_out hz0F
        ho_spec hmem_fix σ hσU hσA hσGraph
    · exact break_reserve (G := G) hCF hA_out ho_spec hmem_fix hnonfix
        σ hσU hσA
  obtain ⟨x, hxbreak⟩ := hbreak
  have hxnotF : x ∉ F := by
    intro hxF
    have hxeq : x.rightAct σ = x := hσfix x hxF
    have hzfix : z0.rightAct σ = z0 := hσfix z0 hz0F
    apply hxbreak
    rw [hxeq]
    have hxA : x ∉ A := fun hx => (show x ∉ F from by
      rw [hCF] at hA_out
      exact hA_out hx) hxF
    have hxR : x ∉ R := fun hx => (show x ∉ F from by
      rw [hCF] at hR_out
      exact hR_out hx) hxF
    change reserveOutside A R α z0 x =
      (reserveOutside A R α z0 x).rightAct σ
    rw [reserveOutside_apply_sink hxA hxR, hzfix]
  have hxσnotF : x.rightAct σ ∉ F := by
    intro hxσF
    have hfix := hσfix (x.rightAct σ) hxσF
    have hc := congrArg (fun y => y.rightAct σ⁻¹) hfix
    simp only [← BoolSeq.rightAct_mul] at hc
    simp [mul_assoc, BoolSeq.rightAct_one_perm] at hc
    exact hxnotF (hc ▸ hxσF)
  exact ⟨x, hxnotF, hxσnotF, hxbreak⟩

/-- The reserve outside map avoids `one` off `F`. -/
theorem reserveOutside_avoids_one
    (F C A R : Set (BoolSeq n))
    (α : BoolSeq n → BoolSeq n) (z0 : BoolSeq n)
    (hCF : C = Fᶜ)
    (hRA_disj : Disjoint R A)
    (hα_out : ∀ r ∈ R, α r ∈ C)
    (honeF : BoolSeq.one ∈ F) (hz0_ne_one : z0 ≠ BoolSeq.one) :
    ∀ x, x ∉ F → reserveOutside A R α z0 x ≠ BoolSeq.one := by
  intro x hxF
  by_cases hxA : x ∈ A
  · rw [reserveOutside_apply_A hxA]
    exact fun h => hxF (h ▸ honeF)
  · by_cases hxR : x ∈ R
    · rw [reserveOutside_apply_R hRA_disj hxR]
      intro h
      have hαC := hα_out x hxR
      rw [hCF] at hαC
      exact hαC (h ▸ honeF)
    · rw [reserveOutside_apply_sink hxA hxR]
      exact hz0_ne_one

/-- Complete reserve-to-FPF compiler.  Tail enumeration is deliberately exposed
through its semantic consequences (`hmaps`, `hrigid`, `horbit`, `htailAvoid`),
so this theorem can consume either `exists_reverseTail_of_card_ge_two` or any
other concrete reverse-tail enumeration.

The result contains the exact pre-twist symmetry, global avoidance of `one`,
and the exact fixed-point-free XOR representative. -/
theorem reserve_reverseTail_xor_compiler
    (G U : Subgroup (Equiv.Perm (Fin n)))
    (F C A R : Set (BoolSeq n))
    (α : BoolSeq n → BoolSeq n) (z0 : BoolSeq n)
    (tail : BoolSeq n → BoolSeq n)
    (hCF : C = Fᶜ)
    (hA_out : A ⊆ C) (hR_out : R ⊆ C)
    (hRA_disj : Disjoint R A)
    (hα_out : ∀ r ∈ R, α r ∈ C)
    (hα_ne : ∀ r ∈ R, α r ≠ r)
    (hz0F : z0 ∈ F) (hz0_ne_one : z0 ≠ BoolSeq.one)
    (hfix_mem : ∀ σ : Equiv.Perm (Fin n),
      (∀ x ∈ F, x.rightAct σ = x) → σ ∈ U)
    (hmem_fix : ∀ σ : Equiv.Perm (Fin n), σ ∈ U →
      ∀ x ∈ F, x.rightAct σ = x)
    (h_exact : Q2nono.Q2StrongerNoNo.stabSet U A ⊓
      Q2nono.Q2StrongerNoNo.stabGraph U R α = G)
    (htail_maps : ∀ x ∈ F, tail x ∈ F)
    (htail_avoid : ∀ x, tail x ≠ BoolSeq.one)
    (htail_rigid : ∀ τ : Equiv.Perm (Fin n),
      (∀ x ∈ F, x.rightAct τ ∈ F) →
      (∀ x ∈ F, tail (x.rightAct τ) = (tail x).rightAct τ) →
      (∀ x ∈ F, x.rightAct τ = x))
    (htail_orbit : ∀ y ∈ F, ∃ k, tail^[k] BoolSeq.one = y)
    (honeF : BoolSeq.one ∈ F) :
    let h := reserveTailMap F A R α z0 tail
    Sym h = G ∧ (∀ x, h x ≠ BoolSeq.one) ∧
      Sym (twist h) = G ∧ FixedPointFree (twist h) := by
  have hout := reserveOutside_exact G U F C A R α z0 hCF hA_out hR_out
    hRA_disj hα_out hα_ne hz0F hfix_mem hmem_fix h_exact
  have hGfix : ∀ σ ∈ G, ∀ x ∈ F, x.rightAct σ = x := by
    intro σ hσ
    have hs : σ ∈ Q2nono.Q2StrongerNoNo.stabSet U A ⊓
        Q2nono.Q2StrongerNoNo.stabGraph U R α := by
      rw [h_exact]
      exact hσ
    exact hmem_fix σ (Subgroup.mem_inf.mp hs).1.1
  have hoAvoid := reserveOutside_avoids_one F C A R α z0 hCF hRA_disj
    hα_out honeF hz0_ne_one
  simpa [reserveTailMap] using
    (reverseTail_xor_compiler G F (reserveOutside A R α z0) tail hGfix hout
      hoAvoid htail_maps htail_avoid htail_rigid htail_orbit honeF)

end

end PermGroupBoolean.ReserveReverseTailCompiler

/-
Copyright (c) 2026 Ziyu Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Zhou
-/
import PermGroupBoolean.Q2fpf.ReserveReverseTailCompiler

/-!
# Concrete reserve compiler for mode `10`

The pre-twist map fixes `one`.  On `F \ {one}` it follows a rigid forward path
starting at `zero` and ending in a fixed root; outside `F` it is the same
`A / R / sink` reserve map as in `ReserveReverseTailCompiler`.  Its fibre over
`one` is exactly `{one}`.  XOR twisting therefore gives an exact representative
whose unique fixed point is `one` (and hence no fixed point lies outside `F`).
-/

open PermGroupBoolean

namespace PermGroupBoolean.ReserveMode10Compiler

open BoolSeq
open BooleanQ2
open BooleanQ2.TailFSurgery
open XorTwist
open ReverseTailCompiler
open ReserveReverseTailCompiler
open Q2nono.Q2StrongerNoNoBuilder

variable {n m : Nat}
noncomputable section

/-! ## A nonempty finite path -/

/-- The path `0 → 1 → ... → m-1 ↺`; unlike the FPF tail, `m = 1` is allowed. -/
def positivePathFin (_hm : 1 ≤ m) (i : Fin m) : Fin m :=
  if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else i

@[simp] theorem positivePathFin_of_lt (hm : 1 ≤ m) (i : Fin m)
    (h : i.val + 1 < m) :
    positivePathFin hm i = ⟨i.val + 1, h⟩ := by
  simp [positivePathFin, h]

/-- Iteration from index zero reaches every index. -/
theorem positivePathFin_iter_zero (hm : 1 ≤ m) (k : Nat) (hk : k < m) :
    (positivePathFin hm)^[k] ⟨0, by omega⟩ = ⟨k, hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k < m := by omega
      rw [Function.iterate_succ', Function.comp_apply, ih hk']
      rw [positivePathFin_of_lt hm]

/-- The forward orbit of zero covers the nonempty path. -/
theorem positivePathFin_orbit_covers (hm : 1 ≤ m) (v : Fin m) :
    ∃ k, (positivePathFin hm)^[k] ⟨0, by omega⟩ = v := by
  refine ⟨v.val, (positivePathFin_iter_zero hm v.val v.isLt).trans ?_⟩
  exact Fin.ext rfl

/-- Transport the path along an enumeration of a finite set. -/
noncomputable def buildPositivePath (hm : 1 ≤ m) (S : Finset (BoolSeq n))
    (φ : Fin m ≃ S) : BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if hx : x ∈ S then (φ (positivePathFin hm (φ.symm ⟨x, hx⟩))).val else x

@[simp] theorem buildPositivePath_apply_mem (hm : 1 ≤ m) (S : Finset (BoolSeq n))
    (φ : Fin m ≃ S) {x : BoolSeq n} (hx : x ∈ S) :
    buildPositivePath hm S φ x =
      (φ (positivePathFin hm (φ.symm ⟨x, hx⟩))).val := by
  simp [buildPositivePath, hx]

/-! ## Concrete reduced reverse tail -/

/-- A finite `F` containing distinct `zero` and `one` admits the mode-10 tail:
`one` is fixed, while the orbit from `zero` covers `F \ {one}`.  The final
rigidity clause is stated directly for coordinate permutations, which already
fix both constant Boolean words. -/
theorem exists_mode10Tail
    (F : Finset (BoolSeq n))
    (hone : BoolSeq.one ∈ F) (hzero : BoolSeq.zero ∈ F)
    (hzero_ne_one : BoolSeq.zero ≠ (BoolSeq.one : BoolSeq n)) :
    ∃ tail : BoolSeq n → BoolSeq n,
      (∀ x ∈ F, tail x ∈ F) ∧
      (∀ x, tail x = BoolSeq.one ↔ x = BoolSeq.one) ∧
      (∀ τ : Equiv.Perm (Fin n),
        (∀ x ∈ F, x.rightAct τ ∈ F) →
        (∀ x ∈ F, tail (x.rightAct τ) = (tail x).rightAct τ) →
        (∀ x ∈ F, x.rightAct τ = x)) ∧
      (∀ y ∈ F, y ≠ BoolSeq.one → ∃ k, tail^[k] BoolSeq.zero = y) := by
  classical
  let S := F.erase BoolSeq.one
  have hzeroS : BoolSeq.zero ∈ S := by
    simp [S, hzero, hzero_ne_one]
  let mm := S.card
  have hm : 1 ≤ mm := by
    simpa [mm] using Finset.card_pos.mpr ⟨BoolSeq.zero, hzeroS⟩
  let φ0 : Fin mm ≃ S := S.equivFin.symm
  let j : Fin mm := φ0.symm ⟨BoolSeq.zero, hzeroS⟩
  let sw : Equiv.Perm (Fin mm) := Equiv.swap j ⟨0, by omega⟩
  let φ : Fin mm ≃ S := sw.trans φ0
  let path := buildPositivePath hm S φ
  let tail : BoolSeq n → BoolSeq n := fun x =>
    if x = BoolSeq.one then BoolSeq.one else path x
  have hφzero : φ ⟨0, by omega⟩ = ⟨BoolSeq.zero, hzeroS⟩ := by
    simp [φ, sw, j]
  have htransport : ∀ i, tail (φ i).val = (φ (positivePathFin hm i)).val := by
    intro i
    have hne : (φ i).val ≠ BoolSeq.one := by
      exact (Finset.mem_erase.mp (φ i).property).1
    simp only [tail, hne, ↓reduceIte]
    rw [show path = buildPositivePath hm S φ by rfl,
      buildPositivePath_apply_mem hm S φ (φ i).property]
    have he : (⟨(φ i).val, (φ i).property⟩ : S) = φ i := Subtype.ext rfl
    rw [he, Equiv.symm_apply_apply]
  have horbit : ∀ y ∈ F, y ≠ BoolSeq.one →
      ∃ k, tail^[k] BoolSeq.zero = y := by
    intro y hy hyne
    have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyne, hy⟩
    obtain ⟨k, hk⟩ := positivePathFin_orbit_covers hm (φ.symm ⟨y, hyS⟩)
    refine ⟨k, ?_⟩
    have hi : ∀ r, tail^[r] BoolSeq.zero =
        (φ ((positivePathFin hm)^[r] ⟨0, by omega⟩)).val := by
      intro r
      induction r with
      | zero => simpa using congrArg Subtype.val hφzero.symm
      | succ r ih =>
          rw [Function.iterate_succ', Function.comp_apply, ih, htransport,
            Function.iterate_succ', Function.comp_apply]
    rw [hi, hk, Equiv.apply_symm_apply]
  refine ⟨tail, ?_, ?_, ?_, horbit⟩
  · intro x hx
    by_cases hxo : x = BoolSeq.one
    · simpa [tail, hxo] using hone
    · have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxo, hx⟩
      simp only [tail, hxo, ↓reduceIte]
      rw [show path = buildPositivePath hm S φ by rfl,
        buildPositivePath_apply_mem hm S φ hxS]
      exact Finset.mem_of_mem_erase (φ _).property
  · intro x
    constructor
    · intro hx
      by_cases hxo : x = BoolSeq.one
      · exact hxo
      · simp only [tail, hxo, ↓reduceIte] at hx
        by_cases hxS : x ∈ S
        · rw [show path = buildPositivePath hm S φ by rfl,
            buildPositivePath_apply_mem hm S φ hxS] at hx
          exact False.elim ((Finset.mem_erase.mp (φ _).property).1 hx)
        · rw [show path = buildPositivePath hm S φ by rfl] at hx
          simp [buildPositivePath, hxS] at hx
          exact False.elim (hxo hx)
    · intro hx
      simp [tail, hx]
  · intro τ _hpres hcomm x hx
    have hmaps' : ∀ y ∈ F, tail y ∈ F := by
      intro y hy
      by_cases hyo : y = BoolSeq.one
      · simpa [tail, hyo] using hone
      · have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyo, hy⟩
        simp only [tail, hyo, ↓reduceIte]
        rw [show path = buildPositivePath hm S φ by rfl,
          buildPositivePath_apply_mem hm S φ hyS]
        exact Finset.mem_of_mem_erase (φ _).property
    have hiter_mem : ∀ r y, y ∈ F → tail^[r] y ∈ F := by
      intro r y hy
      induction r with
      | zero => exact hy
      | succ r ih =>
          rw [Function.iterate_succ', Function.comp_apply]
          exact hmaps' _ ih
    have hiterate : ∀ r y, y ∈ F →
        (tail^[r] y).rightAct τ = tail^[r] (y.rightAct τ) := by
      intro r y hy
      induction r with
      | zero => rfl
      | succ r ih =>
          simp only [Function.iterate_succ', Function.comp_apply]
          rw [← hcomm _ (hiter_mem r y hy), ih]
    by_cases hxo : x = BoolSeq.one
    · subst x
      funext i
      rfl
    · obtain ⟨k, hk⟩ := horbit x hx hxo
      have hzeroact : BoolSeq.zero.rightAct τ = BoolSeq.zero := by
        funext i
        rfl
      have hi := hiterate k BoolSeq.zero hzero
      rw [hzeroact] at hi
      calc
        x.rightAct τ = (tail^[k] BoolSeq.zero).rightAct τ :=
          congrArg (fun y => y.rightAct τ) hk.symm
        _ = tail^[k] BoolSeq.zero := hi
        _ = x := hk

/-! ## Reduced-orbit splice exactness -/

/-- The splice exactness theorem with `one` fixed and only `F \ {one}` covered
by the orbit from `zero`.  This is the leakage argument needed for mode `10`. -/
theorem sym_splice_mode10Tail
    (G : Subgroup (Equiv.Perm (Fin n))) (F : Set (BoolSeq n))
    (o tail : BoolSeq n → BoolSeq n)
    (hGfix : ∀ σ ∈ G, ∀ x ∈ F, x.rightAct σ = x)
    (hout : OutsideExactIn G F o)
    (hmaps : ∀ x ∈ F, tail x ∈ F)
    (hrigid : ∀ τ : Equiv.Perm (Fin n),
      (∀ x ∈ F, x.rightAct τ ∈ F) →
      (∀ x ∈ F, tail (x.rightAct τ) = (tail x).rightAct τ) →
      (∀ x ∈ F, x.rightAct τ = x))
    (horbit : ∀ y ∈ F, y ≠ BoolSeq.one →
      ∃ k, tail^[k] BoolSeq.zero = y)
    (hzeroF : BoolSeq.zero ∈ F) :
    Sym (spliceOnF F tail o) = G := by
  let f := spliceOnF F tail o
  have hfG : IsGMap G f := by
    intro σ hσ x
    by_cases hx : x ∈ F
    · have hxfix := hGfix σ hσ x hx
      have hxσ : x.rightAct σ ∈ F := by rw [hxfix]; exact hx
      rw [show f = spliceOnF F tail o by rfl, spliceOnF_apply_mem hxσ,
        spliceOnF_apply_mem hx, hxfix]
      exact (hGfix σ hσ (tail x) (hmaps x hx)).symm
    · have hxσ : x.rightAct σ ∉ F :=
        rightAct_not_mem_of_fixes_F_ptwise (hGfix σ hσ) hx
      rw [show f = spliceOnF F tail o by rfl, spliceOnF_apply_not_mem hxσ,
        spliceOnF_apply_not_mem hx]
      exact hout.1 σ hσ x
  apply le_antisymm
  · intro σ hσ
    by_contra hnG
    by_cases hpt : ∀ x ∈ F, x.rightAct σ = x
    · obtain ⟨x, hx, hxσ, hbreak⟩ := hout.2 σ hpt hnG
      apply hbreak
      simpa [f, spliceOnF_apply_not_mem hx, spliceOnF_apply_not_mem hxσ] using hσ x
    · by_cases hset : ∀ x ∈ F, x.rightAct σ ∈ F
      · push Not at hpt
        obtain ⟨x, hx, hmove⟩ := hpt
        apply hmove
        apply hrigid σ hset (fun y hy => by
          simpa [spliceOnF_apply_mem hy, spliceOnF_apply_mem (hset y hy)] using hσ y) x hx
      · push Not at hset
        obtain ⟨z, hzF, hzleak⟩ := hset
        have hzone : z ≠ BoolSeq.one := by
          intro hz
          subst z
          apply hzleak
          have honeact : BoolSeq.one.rightAct σ = BoolSeq.one := by
            funext i
            rfl
          rw [honeact]
          exact hzF
        let P : Set (BoolSeq n) := {x | x ∈ F ∧ x.rightAct σ ∈ F}
        have hzeroP : BoolSeq.zero ∈ P := by
          refine ⟨hzeroF, ?_⟩
          have hzeroact : BoolSeq.zero.rightAct σ = BoolSeq.zero := by
            funext i
            rfl
          rw [hzeroact]
          exact hzeroF
        have hznotP : z ∉ P := fun hz => hzleak hz.2
        have hstep : ∃ x, x ∈ P ∧ tail x ∉ P := by
          by_contra hnone
          push Not at hnone
          have hit : ∀ k, tail^[k] BoolSeq.zero ∈ P := by
            intro k
            induction k with
            | zero => exact hzeroP
            | succ k ih =>
                rw [Function.iterate_succ', Function.comp_apply]
                exact hnone _ ih
          obtain ⟨k, hk⟩ := horbit z hzF hzone
          exact hznotP (hk ▸ hit k)
        obtain ⟨x, hxP, hhxP⟩ := hstep
        have hhxF := hmaps x hxP.1
        have hhxσ : (tail x).rightAct σ ∉ F := by
          intro e
          exact hhxP ⟨hhxF, e⟩
        have hs := hσ x
        rw [spliceOnF_apply_mem hxP.1, spliceOnF_apply_mem hxP.2] at hs
        exact hhxσ (hs ▸ hmaps _ hxP.2)
  · exact IsGMap.le_Sym hfG

/-! ## Reserve packet to exact mode `10` -/

/-- Complete concrete compiler from the same reserve packet used for the FPF
compiler.  The returned pre-twist map has exact fibre `{one}` over `one`; its XOR
twist has exact symmetry `G`, unique fixed point `one`, and no outside fixed
point. -/
theorem reserve_mode10_compiler
    (G U : Subgroup (Equiv.Perm (Fin n)))
    (Ffin : Finset (BoolSeq n)) (C A R : Set (BoolSeq n))
    (α : BoolSeq n → BoolSeq n) (z0 : BoolSeq n)
    (hCF : C = (↑Ffin : Set (BoolSeq n))ᶜ)
    (hA_out : A ⊆ C) (hR_out : R ⊆ C)
    (hRA_disj : Disjoint R A)
    (hα_out : ∀ r ∈ R, α r ∈ C)
    (hα_ne : ∀ r ∈ R, α r ≠ r)
    (hz0F : z0 ∈ Ffin) (hz0_ne_one : z0 ≠ BoolSeq.one)
    (hfix_mem : ∀ σ : Equiv.Perm (Fin n),
      (∀ x ∈ (↑Ffin : Set (BoolSeq n)), x.rightAct σ = x) → σ ∈ U)
    (hmem_fix : ∀ σ : Equiv.Perm (Fin n), σ ∈ U →
      ∀ x ∈ (↑Ffin : Set (BoolSeq n)), x.rightAct σ = x)
    (h_exact : Q2nono.Q2StrongerNoNo.stabSet U A ⊓
      Q2nono.Q2StrongerNoNo.stabGraph U R α = G)
    (honeF : BoolSeq.one ∈ Ffin) (hzeroF : BoolSeq.zero ∈ Ffin)
    (hzero_ne_one : BoolSeq.zero ≠ (BoolSeq.one : BoolSeq n)) :
    ∃ h g : BoolSeq n → BoolSeq n,
      Sym h = G ∧
      (∀ x, h x = BoolSeq.one ↔ x = BoolSeq.one) ∧
      h BoolSeq.one = BoolSeq.one ∧
      g = twist h ∧ Sym g = G ∧
      (∀ x, g x = x ↔ x = BoolSeq.one) ∧
      (∀ x, x ∉ (↑Ffin : Set (BoolSeq n)) → g x ≠ x) := by
  obtain ⟨tail, hmaps, hfibre, hrigid, horbit⟩ :=
    exists_mode10Tail Ffin honeF hzeroF hzero_ne_one
  let F : Set (BoolSeq n) := ↑Ffin
  let o := reserveOutside A R α z0
  let h := spliceOnF F tail o
  let g := twist h
  have hout : OutsideExactIn G F o :=
    reserveOutside_exact G U F C A R α z0 hCF hA_out hR_out hRA_disj
      hα_out hα_ne hz0F hfix_mem hmem_fix h_exact
  have hGfix : ∀ σ ∈ G, ∀ x ∈ F, x.rightAct σ = x := by
    intro σ hσ
    have hs : σ ∈ Q2nono.Q2StrongerNoNo.stabSet U A ⊓
        Q2nono.Q2StrongerNoNo.stabGraph U R α := by
      rw [h_exact]
      exact hσ
    exact hmem_fix σ (Subgroup.mem_inf.mp hs).1.1
  have hsym : Sym h = G :=
    sym_splice_mode10Tail G F o tail hGfix hout hmaps hrigid horbit hzeroF
  have hoAvoid := reserveOutside_avoids_one F C A R α z0 hCF hRA_disj
    hα_out honeF hz0_ne_one
  have hhfibre : ∀ x, h x = BoolSeq.one ↔ x = BoolSeq.one := by
    intro x
    by_cases hx : x ∈ F
    · simpa [h, spliceOnF_apply_mem hx] using hfibre x
    · constructor
      · intro he
        exact False.elim (hoAvoid x hx (by
          simpa [h, spliceOnF_apply_not_mem hx] using he))
      · intro he
        subst x
        exact False.elim (hx honeF)
  have hgfibre : ∀ x, g x = x ↔ x = BoolSeq.one := by
    intro x
    rw [show g = twist h by rfl, twist_eq_self_iff, hhfibre]
  refine ⟨h, g, hsym, hhfibre, (hhfibre BoolSeq.one).2 rfl, rfl,
    ?_, hgfibre, ?_⟩
  · simpa [g] using (Sym_twist h).trans hsym
  · intro x hx hfix
    exact hx ((hgfibre x).mp hfix ▸ honeF)

end

end PermGroupBoolean.ReserveMode10Compiler

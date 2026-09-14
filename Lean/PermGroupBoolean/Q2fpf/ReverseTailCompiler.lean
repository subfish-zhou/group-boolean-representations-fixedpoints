/-
Copyright (c) 2026 Ziyu Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Zhou
-/
import PermGroupBoolean.Q2.TailFSurgeryMain
import PermGroupBoolean.XorTwistGeneralProbe

/-!
# Reverse-tail compiler

A reverse tail starts at a distinguished point (eventually `BoolSeq.one`) and
runs through a finite set towards a fixed root.  Thus the distinguished point
has no preimage.  The functional digraph is rigid, its forward orbit covers the
set, and its image avoids the distinguished point.

The second half is a generic splice compiler.  The outside map need only be
exact among coordinate permutations fixing `F` pointwise; the reverse tail
breaks permutations which move or leak `F`.  If both branches avoid `one`, the
XOR twist is an exact fixed-point-free representative.
-/

open PermGroupBoolean

namespace PermGroupBoolean.ReverseTailCompiler

open BoolSeq
open BooleanQ2
open BooleanQ2.TailFSurgery
open XorTwist

variable {n m : Nat}

/-! ## Finite reverse-tail core -/

/-- The rooted reverse tail `0 → 1 → ... → m-1 ↺`. -/
def reverseTailFin (_hm : 2 ≤ m) (i : Fin m) : Fin m :=
  if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else i

@[simp] theorem reverseTailFin_of_lt (hm : 2 ≤ m) (i : Fin m)
    (h : i.val + 1 < m) :
    reverseTailFin hm i = ⟨i.val + 1, h⟩ := by
  simp [reverseTailFin, h]

@[simp] theorem reverseTailFin_top (hm : 2 ≤ m) :
    reverseTailFin hm ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
  simp only [reverseTailFin]
  split_ifs with h
  · exfalso
    have hv : (⟨m - 1, by omega⟩ : Fin m).val = m - 1 := rfl
    omega
  · rfl

/-- The distinguished vertex `0` is avoided by the whole image. -/
theorem reverseTailFin_ne_zero (hm : 2 ≤ m) (i : Fin m) :
    reverseTailFin hm i ≠ ⟨0, by omega⟩ := by
  unfold reverseTailFin
  split_ifs with h
  · intro e
    have := congrArg Fin.val e
    simp at this
  · intro e
    have hi0 : i.val = 0 := by
      simpa using congrArg Fin.val e
    omega

/-- Every nonzero vertex has the evident predecessor. -/
theorem reverseTailFin_preimage_of_ne_zero (hm : 2 ≤ m) (v : Fin m)
    (hv : v ≠ ⟨0, by omega⟩) :
    ∃ i, reverseTailFin hm i = v := by
  have hvpos : 0 < v.val := by
    by_contra h
    have : v.val = 0 := by omega
    exact hv (Fin.ext this)
  let i : Fin m := ⟨v.val - 1, by omega⟩
  have hi : i.val + 1 < m := by
    dsimp [i]
    omega
  refine ⟨i, ?_⟩
  rw [reverseTailFin_of_lt hm i hi]
  apply Fin.ext
  simp [i]
  omega

/-- Iteration from `0` reaches index `k` at time `k`. -/
theorem reverseTailFin_iter_zero (hm : 2 ≤ m) (k : Nat) (hk : k < m) :
    (reverseTailFin hm)^[k] ⟨0, by omega⟩ = ⟨k, hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k < m := by omega
      rw [Function.iterate_succ', Function.comp_apply, ih hk']
      rw [reverseTailFin_of_lt hm]

/-- The forward orbit from `0` covers `Fin m`. -/
theorem reverseTailFin_orbit_covers (hm : 2 ≤ m) (v : Fin m) :
    ∃ k, (reverseTailFin hm)^[k] ⟨0, by omega⟩ = v := by
  refine ⟨v.val, (reverseTailFin_iter_zero hm v.val v.isLt).trans ?_⟩
  exact Fin.ext rfl

/-- Any permutation commuting with the reverse tail is pointwise trivial. -/
theorem reverseTailFin_rigid (hm : 2 ≤ m) (τ : Fin m ≃ Fin m)
    (hcomm : ∀ i, τ (reverseTailFin hm i) = reverseTailFin hm (τ i)) :
    ∀ i, τ i = i := by
  have hzero : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    by_contra hne
    obtain ⟨i, hi⟩ := reverseTailFin_preimage_of_ne_zero hm _ hne
    have hzpre : reverseTailFin hm (τ.symm i) = ⟨0, by omega⟩ := by
      apply τ.injective
      rw [hcomm, Equiv.apply_symm_apply, hi]
    exact reverseTailFin_ne_zero hm _ hzpre
  have hiterate : ∀ k x, τ ((reverseTailFin hm)^[k] x) =
      (reverseTailFin hm)^[k] (τ x) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [Function.iterate_succ', Function.comp_apply]
        rw [hcomm, ih]
  intro v
  obtain ⟨k, hk⟩ := reverseTailFin_orbit_covers hm v
  have hiter := hiterate k ⟨0, by omega⟩
  rw [hk, hzero] at hiter
  exact hiter.trans hk

/-! ## Transport to a finite set -/

/-- Transport a reverse tail along an enumeration of a finite set. -/
noncomputable def buildReverseTail (hm : 2 ≤ m) (F : Finset (BoolSeq n))
    (φ : Fin m ≃ F) : BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if hx : x ∈ F then (φ (reverseTailFin hm (φ.symm ⟨x, hx⟩))).val else x

@[simp] theorem buildReverseTail_apply_mem (hm : 2 ≤ m) (F : Finset (BoolSeq n))
    (φ : Fin m ≃ F) {x : BoolSeq n} (hx : x ∈ F) :
    buildReverseTail hm F φ x = (φ (reverseTailFin hm (φ.symm ⟨x, hx⟩))).val := by
  simp [buildReverseTail, hx]

/-- A finite set of size at least two containing `one` admits a rigid reverse
 tail whose orbit starts at `one` and whose image avoids `one`. -/
theorem exists_reverseTail_of_card_ge_two
    (F : Finset (BoolSeq n))
    (hone : BoolSeq.one ∈ F) (hcard : 2 ≤ F.card) :
    ∃ h : BoolSeq n → BoolSeq n,
      (∀ x ∈ F, h x ∈ F) ∧
      (∀ x, h x ≠ BoolSeq.one) ∧
      (∀ τ : Equiv.Perm (Fin n),
        (∀ x ∈ F, x.rightAct τ ∈ F) →
        (∀ x ∈ F, h (x.rightAct τ) = (h x).rightAct τ) →
        (∀ x ∈ F, x.rightAct τ = x)) ∧
      (∀ y ∈ F, ∃ k, h^[k] BoolSeq.one = y) := by
  classical
  let mm := F.card
  have hm : 2 ≤ mm := hcard
  let φ0 : Fin mm ≃ F := F.equivFin.symm
  let j : Fin mm := φ0.symm ⟨BoolSeq.one, hone⟩
  let sw : Equiv.Perm (Fin mm) := Equiv.swap j ⟨0, by omega⟩
  let φ : Fin mm ≃ F := sw.trans φ0
  let h := buildReverseTail hm F φ
  have hφzero : φ ⟨0, by omega⟩ = ⟨BoolSeq.one, hone⟩ := by
    simp [φ, sw, j]
  have htransport : ∀ i, h (φ i).val = (φ (reverseTailFin hm i)).val := by
    intro i
    rw [show h = buildReverseTail hm F φ by rfl,
      buildReverseTail_apply_mem hm F φ (φ i).property]
    have he : (⟨(φ i).val, (φ i).property⟩ : F) = φ i := Subtype.ext rfl
    rw [he, Equiv.symm_apply_apply]
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [show h = buildReverseTail hm F φ by rfl,
      buildReverseTail_apply_mem hm F φ hx]
    exact (φ _).property
  · intro x heq
    by_cases hx : x ∈ F
    · rw [show h = buildReverseTail hm F φ by rfl,
        buildReverseTail_apply_mem hm F φ hx] at heq
      have heq' : φ (reverseTailFin hm (φ.symm ⟨x, hx⟩)) = φ ⟨0, by omega⟩ := by
        apply Subtype.ext
        simpa [hφzero] using heq
      exact reverseTailFin_ne_zero hm _ (φ.injective heq')
    · rw [show h = buildReverseTail hm F φ by rfl] at heq
      simp [buildReverseTail, hx] at heq
      exact hx (heq ▸ hone)
  · intro τ hpres hcomm
    have hmem : ∀ a : F, a.val.rightAct τ ∈ F := fun a => hpres a.val a.property
    let g : F → F := fun a => ⟨a.val.rightAct τ, hmem a⟩
    have ginj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      funext i
      have e := congrFun (congrArg Subtype.val hab) (τ.symm i)
      simpa [g, BoolSeq.rightAct] using e
    let ψ : F ≃ F := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
    let τfin : Fin mm ≃ Fin mm := φ.trans (ψ.trans φ.symm)
    have hτval : ∀ i, (φ (τfin i)).val = (φ i).val.rightAct τ := by
      intro i
      simp [τfin, ψ, g]
    have hc : ∀ i, τfin (reverseTailFin hm i) = reverseTailFin hm (τfin i) := by
      intro i
      apply φ.injective
      apply Subtype.ext
      rw [hτval (reverseTailFin hm i), ← htransport i,
        ← htransport (τfin i), hτval i]
      exact (hcomm _ (φ i).property).symm
    have hr := reverseTailFin_rigid hm τfin hc
    intro x hx
    let i := φ.symm ⟨x, hx⟩
    have := congrArg (fun z => (φ z).val) (hr i)
    change (φ (τfin i)).val = (φ i).val at this
    rw [hτval] at this
    simpa [i] using this
  · intro y hy
    obtain ⟨k, hk⟩ := reverseTailFin_orbit_covers hm (φ.symm ⟨y, hy⟩)
    refine ⟨k, ?_⟩
    have hi : ∀ k, h^[k] BoolSeq.one = (φ ((reverseTailFin hm)^[k] ⟨0, by omega⟩)).val := by
      intro r
      induction r with
      | zero => simpa using congrArg Subtype.val hφzero.symm
      | succ r ih =>
          rw [Function.iterate_succ', Function.comp_apply, ih, htransport,
            Function.iterate_succ', Function.comp_apply]
    rw [hi, hk, Equiv.apply_symm_apply]

/-! ## Exact outside packet and splice compiler -/

/-- `o` is exact relative to the pointwise stabilizer of `F`: it is a `G`-map,
and every coordinate permutation fixing `F` pointwise but outside `G` is
witnessed to fail equivariance entirely outside `F`. -/
def OutsideExactIn (G : Subgroup (Equiv.Perm (Fin n))) (F : Set (BoolSeq n))
    (o : BoolSeq n → BoolSeq n) : Prop :=
  IsGMap G o ∧ ∀ σ : Equiv.Perm (Fin n),
    (∀ x ∈ F, x.rightAct σ = x) → σ ∉ G →
      ∃ x, x ∉ F ∧ x.rightAct σ ∉ F ∧
        o (x.rightAct σ) ≠ (o x).rightAct σ

/-- Generic reverse-tail splice theorem. -/
theorem sym_splice_reverseTail
    (G : Subgroup (Equiv.Perm (Fin n))) (F : Set (BoolSeq n))
    (o h : BoolSeq n → BoolSeq n)
    (hGfix : ∀ σ ∈ G, ∀ x ∈ F, x.rightAct σ = x)
    (hout : OutsideExactIn G F o)
    (hmaps : ∀ x ∈ F, h x ∈ F)
    (hrigid : ∀ τ : Equiv.Perm (Fin n),
      (∀ x ∈ F, x.rightAct τ ∈ F) →
      (∀ x ∈ F, h (x.rightAct τ) = (h x).rightAct τ) →
      (∀ x ∈ F, x.rightAct τ = x))
    (horbit : ∀ y ∈ F, ∃ k, h^[k] BoolSeq.one = y)
    (honeF : BoolSeq.one ∈ F) :
    Sym (spliceOnF F h o) = G := by
  let f := spliceOnF F h o
  have hfG : IsGMap G f := by
    intro σ hσ x
    by_cases hx : x ∈ F
    · have hxfix := hGfix σ hσ x hx
      have hxσ : x.rightAct σ ∈ F := by rw [hxfix]; exact hx
      rw [show f = spliceOnF F h o by rfl, spliceOnF_apply_mem hxσ,
        spliceOnF_apply_mem hx, hxfix]
      exact (hGfix σ hσ (h x) (hmaps x hx)).symm
    · have hxσ : x.rightAct σ ∉ F :=
        rightAct_not_mem_of_fixes_F_ptwise (hGfix σ hσ) hx
      rw [show f = spliceOnF F h o by rfl, spliceOnF_apply_not_mem hxσ,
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
        let P : Set (BoolSeq n) := {x | x ∈ F ∧ x.rightAct σ ∈ F}
        have honeP : BoolSeq.one ∈ P := by
          refine ⟨honeF, ?_⟩
          have honeact : BoolSeq.one.rightAct σ = BoolSeq.one := by
            funext i
            rfl
          rw [honeact]
          exact honeF
        have hznotP : z ∉ P := fun hz => hzleak hz.2
        have hstep : ∃ x, x ∈ P ∧ h x ∉ P := by
          by_contra hnone
          push Not at hnone
          have hit : ∀ k, h^[k] BoolSeq.one ∈ P := by
            intro k
            induction k with
            | zero => exact honeP
            | succ k ih =>
                rw [Function.iterate_succ', Function.comp_apply]
                exact hnone _ ih
          obtain ⟨k, hk⟩ := horbit z hzF
          exact hznotP (hk ▸ hit k)
        obtain ⟨x, hxP, hhxP⟩ := hstep
        have hhxF := hmaps x hxP.1
        have hhxσ : (h x).rightAct σ ∉ F := by
          intro e
          exact hhxP ⟨hhxF, e⟩
        have hxσF := hxP.2
        have hs := hσ x
        rw [spliceOnF_apply_mem hxP.1,
          spliceOnF_apply_mem hxσF] at hs
        exact hhxσ (hs ▸ hmaps _ hxσF)
  · exact IsGMap.le_Sym hfG

/-- End-to-end compiler: an exact-in-the-pointwise-stabilizer outside packet and
a one-avoiding rigid reverse tail splice to an exact one-avoiding map; XOR then
makes it fixed-point-free without changing its exact symmetry group. -/
theorem reverseTail_xor_compiler
    (G : Subgroup (Equiv.Perm (Fin n))) (F : Set (BoolSeq n))
    (o h : BoolSeq n → BoolSeq n)
    (hGfix : ∀ σ ∈ G, ∀ x ∈ F, x.rightAct σ = x)
    (hout : OutsideExactIn G F o)
    (hoAvoid : ∀ x, x ∉ F → o x ≠ BoolSeq.one)
    (hmaps : ∀ x ∈ F, h x ∈ F)
    (hhAvoid : ∀ x, h x ≠ BoolSeq.one)
    (hrigid : ∀ τ : Equiv.Perm (Fin n),
      (∀ x ∈ F, x.rightAct τ ∈ F) →
      (∀ x ∈ F, h (x.rightAct τ) = (h x).rightAct τ) →
      (∀ x ∈ F, x.rightAct τ = x))
    (horbit : ∀ y ∈ F, ∃ k, h^[k] BoolSeq.one = y)
    (honeF : BoolSeq.one ∈ F) :
    let f := spliceOnF F h o
    Sym f = G ∧ (∀ x, f x ≠ BoolSeq.one) ∧
      Sym (twist f) = G ∧ FixedPointFree (twist f) := by
  let f := spliceOnF F h o
  have hsym : Sym f = G :=
    sym_splice_reverseTail G F o h hGfix hout hmaps hrigid horbit honeF
  have hav : ∀ x, f x ≠ BoolSeq.one := by
    intro x
    by_cases hx : x ∈ F
    · simpa [f, spliceOnF_apply_mem hx] using hhAvoid x
    · simpa [f, spliceOnF_apply_not_mem hx] using hoAvoid x hx
  exact ⟨hsym, hav, Sym_twist f ▸ hsym, fixedPointFree_twist f hav⟩

end PermGroupBoolean.ReverseTailCompiler

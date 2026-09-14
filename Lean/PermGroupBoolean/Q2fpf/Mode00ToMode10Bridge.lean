/-
Copyright (c) 2026 Ziyu Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Zhou
-/
import PermGroupBoolean.Q2fpf.ReserveMode10Compiler
import PermGroupBoolean.Q2.TailFSurgeryAssemble

/-!
# Exact bridge from mode `00` to mode `10`

There are two distinct bridges.

* `patchOne` is the cheap endpoint bridge.  It applies when the old output at
  `one` is fixed by every ambient coordinate permutation.  In particular,
  `f one = zero` suffices.  No tail or reserve packet is needed.
* `mode00_to_mode10` applies to every exact fixed-point-free representative in
  positive degree.  It inverse-twists the representative and installs the
  reduced rooted tail on `fullyFixed G`.  This is the general bridge; it does
  not assume transitivity and does not reuse reserve data.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Mode00ToMode10Bridge

open BoolSeq
open BooleanQ2
open BooleanQ2.TailFSurgery
open XorTwist
open ReverseTailCompiler
open ReserveMode10Compiler

variable {n : Nat}
noncomputable section

/-! ## Cheap one-row endpoint bridge -/

/-- Replace only the `one` row by `one ↦ one`. -/
def patchOne (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => if x = BoolSeq.one then BoolSeq.one else f x

@[simp] theorem patchOne_at_one (f : BoolSeq n → BoolSeq n) :
    patchOne f BoolSeq.one = BoolSeq.one := by
  simp [patchOne]

@[simp] theorem patchOne_off_one (f : BoolSeq n → BoolSeq n)
    {x : BoolSeq n} (hx : x ≠ BoolSeq.one) :
    patchOne f x = f x := by
  simp [patchOne, hx]

/-- Coordinate permutations preserve the singleton `{one}`. -/
theorem rightAct_eq_one_iff (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = BoolSeq.one ↔ x = BoolSeq.one := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa [BoolSeq.rightAct, BoolSeq.one] using hi
  · rintro rfl
    funext i
    rfl

/-- Exact local criterion for the cheap endpoint proof: if the old value at
`one` is fixed by every ambient coordinate permutation, changing that row to
`one` preserves, permutation by permutation, the commutation predicate.

The familiar hypothesis `f one = zero` is only a convenient sufficient
condition for `hOld`; it is not the minimal interface needed by the proof. -/
theorem mem_Sym_patchOne_iff
    (f : BoolSeq n → BoolSeq n)
    (hOld : ∀ σ : Equiv.Perm (Fin n),
      (f BoolSeq.one).rightAct σ = f BoolSeq.one)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ Sym (patchOne f) ↔ σ ∈ Sym f := by
  constructor
  · intro h x
    by_cases hx : x = BoolSeq.one
    · subst x
      change f BoolSeq.one = (f BoolSeq.one).rightAct σ
      exact (hOld σ).symm
    · have hxσ : x.rightAct σ ≠ BoolSeq.one :=
        (not_congr (rightAct_eq_one_iff x σ)).mpr hx
      simpa [patchOne, hx, hxσ] using h x
  · intro h x
    by_cases hx : x = BoolSeq.one
    · subst x
      have hone : (BoolSeq.one : BoolSeq n).rightAct σ = BoolSeq.one := by
        funext i
        rfl
      rw [hone, patchOne_at_one]
      exact hone.symm
    · have hxσ : x.rightAct σ ≠ BoolSeq.one :=
        (not_congr (rightAct_eq_one_iff x σ)).mpr hx
      simpa [patchOne, hx, hxσ] using h x

/-- The cheap endpoint bridge preserves the exact symmetry group. -/
theorem Sym_patchOne
    (f : BoolSeq n → BoolSeq n)
    (hOld : ∀ σ : Equiv.Perm (Fin n),
      (f BoolSeq.one).rightAct σ = f BoolSeq.one) :
    Sym (patchOne f) = Sym f := by
  ext σ
  exact mem_Sym_patchOne_iff f hOld σ

/-- Patching an FPF map creates exactly the fixed point `one`. -/
theorem patchOne_fixed_iff
    (f : BoolSeq n → BoolSeq n) (hfpf : FixedPointFree f)
    (x : BoolSeq n) :
    patchOne f x = x ↔ x = BoolSeq.one := by
  constructor
  · intro hx
    by_contra hne
    exact hfpf x (by simpa [patchOne, hne] using hx)
  · rintro rfl
    exact patchOne_at_one f

/-- Reusable cheap `00 → 10` interface.  This is the theorem to use when an
existing producer already controls the `one` endpoint (for example
`f one = zero`). -/
theorem endpoint_mode00_to_mode10
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n)
    (hSym : Sym f = G) (hfpf : FixedPointFree f)
    (hOld : ∀ σ : Equiv.Perm (Fin n),
      (f BoolSeq.one).rightAct σ = f BoolSeq.one) :
    Sym (patchOne f) = G ∧
      (∀ x, patchOne f x = x ↔ x = BoolSeq.one) := by
  exact ⟨(Sym_patchOne f hOld).trans hSym, patchOne_fixed_iff f hfpf⟩

/-! ## General bridge from an arbitrary exact FPF witness -/

/-- An exact representative, restricted outside its fully-fixed set, is already
an `OutsideExactIn` packet.  This packages the Case-I argument and prevents
reserve-specific exactness proofs from being repeated in the general bridge. -/
theorem outsideExactIn_of_exact
    (G : Subgroup (Equiv.Perm (Fin n)))
    (o : BoolSeq n → BoolSeq n) (hSym : Sym o = G) :
    OutsideExactIn G (fullyFixed G) o := by
  have hoG : IsGMap G o := by
    intro σ hσ
    have hs : σ ∈ Sym o := by
      rw [hSym]
      exact hσ
    exact hs
  refine ⟨hoG, ?_⟩
  intro σ hfix hnG
  have hnSym : σ ∉ Sym o := by
    rw [hSym]
    exact hnG
  change ¬ (∀ x, o (x.rightAct σ) = (o x).rightAct σ) at hnSym
  push_neg at hnSym
  obtain ⟨x, hxbreak⟩ := hnSym
  have hxout : x ∉ fullyFixed G := by
    intro hxF
    apply hxbreak
    have hxfix := hfix x hxF
    have hoxF : o x ∈ fullyFixed G :=
      isGMap_image_fullyFixed_subset_fullyFixed hoG hxF
    rw [hxfix, hfix (o x) hoxF]
  have hxσout : x.rightAct σ ∉ fullyFixed G :=
    rightAct_not_mem_of_fixes_F_ptwise hfix hxout
  exact ⟨x, hxout, hxσout, hxbreak⟩

/-- Every exact fixed-point-free representative in positive degree yields an
exact representative with exactly one fixed point, namely `one`.

No transitivity hypothesis is used.  The construction only reuses the given
function through its inverse twist on the complement of `fullyFixed G`; it does
not require the producer's reserve packet or pre-twist map. -/
theorem mode00_to_mode10 [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n)
    (hSym : Sym f = G) (hfpf : FixedPointFree f) :
    ∃ g : BoolSeq n → BoolSeq n,
      Sym g = G ∧
      (∀ x, g x = x ↔ x = BoolSeq.one) := by
  classical
  letI : Fintype (BoolSeq n) := Fintype.ofFinite _
  let Ffin : Finset (BoolSeq n) :=
    (Finset.univ : Finset (BoolSeq n)).filter (· ∈ fullyFixed G)
  have hmem : ∀ x, x ∈ Ffin ↔ x ∈ fullyFixed G := by
    intro x
    simp [Ffin]
  have honeF : BoolSeq.one ∈ Ffin := by
    rw [hmem]
    intro σ _
    funext i
    rfl
  have hzeroF : BoolSeq.zero ∈ Ffin := by
    rw [hmem]
    exact zero_mem_fullyFixed
  have hzero_ne_one : (BoolSeq.zero : BoolSeq n) ≠ BoolSeq.one :=
    by
      intro he
      have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      have hi := congrFun he ⟨0, hnpos⟩
      exact Bool.noConfusion hi
  obtain ⟨tail, hmapsFin, hfibre, hrigidFin, horbitFin⟩ :=
    exists_mode10Tail Ffin honeF hzeroF hzero_ne_one
  let F : Set (BoolSeq n) := fullyFixed G
  let o : BoolSeq n → BoolSeq n := twist f
  let h : BoolSeq n → BoolSeq n := spliceOnF F tail o
  let g : BoolSeq n → BoolSeq n := twist h
  have hoSym : Sym o = G := by
    simpa [o] using (Sym_twist f).trans hSym
  have hout : OutsideExactIn G F o := by
    simpa [F] using outsideExactIn_of_exact G o hoSym
  have hoAvoid : ∀ x, o x ≠ BoolSeq.one := by
    intro x hx
    apply hfpf x
    funext i
    have hi := congrFun hx i
    cases hxi : x i <;>
      simp [o, twist, xorSeq, BoolSeq.complement, BoolSeq.one, hxi] at hi ⊢
    · exact hi
    · exact hi
  have hmaps : ∀ x ∈ F, tail x ∈ F := by
    intro x hx
    rw [← hmem] at hx ⊢
    exact hmapsFin x hx
  have hrigid : ∀ τ : Equiv.Perm (Fin n),
      (∀ x ∈ F, x.rightAct τ ∈ F) →
      (∀ x ∈ F, tail (x.rightAct τ) = (tail x).rightAct τ) →
      (∀ x ∈ F, x.rightAct τ = x) := by
    intro τ hpres hcomm x hx
    apply hrigidFin τ
    · intro y hy
      exact (hmem _).2 (hpres y ((hmem y).1 hy))
    · intro y hy
      exact hcomm y ((hmem y).1 hy)
    · exact (hmem x).2 hx
  have horbit : ∀ y ∈ F, y ≠ BoolSeq.one →
      ∃ k, tail^[k] BoolSeq.zero = y := by
    intro y hy hyone
    apply horbitFin y
    · rwa [hmem]
    · exact hyone
  have hGfix : ∀ σ ∈ G, ∀ x ∈ F, x.rightAct σ = x := by
    intro σ hσ x hx
    exact hx σ hσ
  have hzeroSet : BoolSeq.zero ∈ F := by
    exact zero_mem_fullyFixed
  have hsym : Sym h = G := by
    simpa [h] using
      sym_splice_mode10Tail G F o tail hGfix hout hmaps hrigid horbit hzeroSet
  have hhfibre : ∀ x, h x = BoolSeq.one ↔ x = BoolSeq.one := by
    intro x
    by_cases hx : x ∈ F
    · have hxFin : x ∈ Ffin := (hmem x).2 hx
      simpa [h, spliceOnF_apply_mem hx] using hfibre x
    · constructor
      · intro he
        exact False.elim (hoAvoid x (by
          simpa [h, spliceOnF_apply_not_mem hx] using he))
      · intro he
        subst x
        exact False.elim (hx (by
          intro σ _
          funext i
          rfl))
  refine ⟨g, ?_, ?_⟩
  · simpa [g] using (Sym_twist h).trans hsym
  · intro x
    rw [show g = twist h by rfl, twist_eq_self_iff, hhfibre]

end

end PermGroupBoolean.Mode00ToMode10Bridge

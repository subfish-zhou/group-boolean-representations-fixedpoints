import PermGroupBoolean.Q2nono.UnconditionalReduction

/-!
# FPF branch bridge audit

Round 25b target: attack the remaining bridge
`FPFRepresentable G → DegenerateSemanticsFor G`.

The general bridge is not a wrapper around the supplied FPF witness.  The
current `ReserveMarkerSemantics` record requires a nonempty fixed source set
`A` and `hf_id_on_A`; an FPF representative has no such point for that same
map.  This file records the exact reduction and a concrete fallback family:
nontrivial full symmetric groups have a uniform no-no representative, so the
FPF branch is closed there.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace FPFBridge

open BoolSeq

variable {n : ℕ}

/-- The remaining FPF-to-semantics bridge, as a named proposition.  The
nontriviality hypothesis is included because this is the Q2nono front matter. -/
def FPFToDegenerateSemanticsBridge : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → FPFRepresentable G → DegenerateSemanticsFor G

/-- Equivalent no-no form of the same missing bridge.  The equivalence below is
the key audit point: closing the requested semantic bridge is exactly as hard
as constructing no-no representatives on the FPF branch. -/
def FPFToNoNoBridge : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → FPFRepresentable G → NoNoRepresentable G

/-- The requested semantic bridge is equivalent to the direct
`FPFRepresentable → NoNoRepresentable` bridge. -/
theorem fpfToDegenerateSemanticsBridge_iff_fpfToNoNoBridge :
    FPFToDegenerateSemanticsBridge ↔ FPFToNoNoBridge := by
  constructor
  · intro h n _ G hnontriv hFPF
    exact noNoRepresentable_of_degenerateSemanticsFor
      (h G hnontriv hFPF)
  · intro h n _ G hnontriv hFPF
    exact degenerateSemanticsFor_of_noNoRepresentable
      (h G hnontriv hFPF)

/-- If the direct no-no bridge is supplied for one group, the semantic bridge
for that group follows.  This is intentionally not an unconditional theorem:
it exposes the exact missing mathematical input. -/
theorem fpfRepresentable_implies_degenerateSemanticsFor_of_noNoBridge
    {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n)))
    (_hnontriv : G ≠ ⊥)
    (hBridge : FPFRepresentable G → NoNoRepresentable G)
    (hFPF : FPFRepresentable G) :
    DegenerateSemanticsFor G :=
  degenerateSemanticsFor_of_noNoRepresentable (hBridge hFPF)

/-! ## Full symmetric fallback family -/

/-- `0^n ≠ 1^n` when `n` is nonempty. -/
private theorem boolSeq_zero_ne_one [NeZero n] :
    (BoolSeq.zero : BoolSeq n) ≠ BoolSeq.one := by
  intro h
  have hi : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have := congrFun h ⟨0, hi⟩
  simp [BoolSeq.zero, BoolSeq.one] at this

@[simp] private theorem rightAct_zero_perm (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero := by
  funext i
  rfl

@[simp] private theorem rightAct_one_perm (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.one : BoolSeq n).rightAct σ = BoolSeq.one := by
  funext i
  rfl

private theorem rightAct_eq_zero_iff (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = BoolSeq.zero ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa [BoolSeq.rightAct, BoolSeq.zero] using hi
  · intro h
    subst h
    simp

private theorem rightAct_eq_one_iff (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = BoolSeq.one ↔ x = BoolSeq.one := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa [BoolSeq.rightAct, BoolSeq.one] using hi
  · intro h
    subst h
    simp

/-- Full-symmetric no-no map: swap the two constant strings and fix every
nonconstant string. -/
noncomputable def topNoNoMap {n : ℕ} : BoolSeq n → BoolSeq n := by
  classical
  exact fun x =>
    if x = BoolSeq.zero then BoolSeq.one
    else if x = BoolSeq.one then BoolSeq.zero
    else x

theorem topNoNoMap_apply_zero [NeZero n] :
    topNoNoMap (BoolSeq.zero : BoolSeq n) = BoolSeq.one := by
  classical
  simp [topNoNoMap]

theorem topNoNoMap_apply_one [NeZero n] :
    topNoNoMap (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
  classical
  have hne : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero :=
    (boolSeq_zero_ne_one (n := n)).symm
  simp [topNoNoMap, hne]

theorem topNoNoMap_apply_of_nonconstant
    {x : BoolSeq n} (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    topNoNoMap x = x := by
  classical
  simp [topNoNoMap, hx0, hx1]

private theorem topNoNoMap_mem_Sym (σ : Equiv.Perm (Fin n)) :
    σ ∈ Sym (topNoNoMap : BoolSeq n → BoolSeq n) := by
  classical
  intro x
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simp [topNoNoMap]
  · by_cases hx1 : x = BoolSeq.one
    · subst hx1
      by_cases h10 : (BoolSeq.one : BoolSeq n) = BoolSeq.zero
      · simp [topNoNoMap, h10]
      · simp [topNoNoMap, h10]
    · have hxσ0 : x.rightAct σ ≠ BoolSeq.zero := by
        intro h
        exact hx0 ((rightAct_eq_zero_iff x σ).mp h)
      have hxσ1 : x.rightAct σ ≠ BoolSeq.one := by
        intro h
        exact hx1 ((rightAct_eq_one_iff x σ).mp h)
      simp [topNoNoMap, hx0, hx1, hxσ0, hxσ1]

theorem Sym_topNoNoMap_eq_top :
    Sym (topNoNoMap : BoolSeq n → BoolSeq n) =
      (⊤ : Subgroup (Equiv.Perm (Fin n))) := by
  ext σ
  constructor
  · intro _h
    trivial
  · intro _h
    exact topNoNoMap_mem_Sym σ

private theorem exists_perm_ne_one_of_top_ne_bot
    (htop : (⊤ : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥) :
    ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 := by
  classical
  by_contra hnone
  push_neg at hnone
  apply htop
  apply le_antisymm
  · intro σ _hσ
    rw [hnone σ]
    exact Subgroup.one_mem ⊥
  · exact bot_le

private theorem exists_moved_index_of_perm_ne_one
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∃ i : Fin n, σ i ≠ i := by
  classical
  by_contra hnone
  push_neg at hnone
  apply hσ
  ext i
  exact congrArg Fin.val (hnone i)

private theorem topNoNoMap_has_fixed_of_top_ne_bot [NeZero n]
    (htop : (⊤ : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥) :
    ∃ x : BoolSeq n, topNoNoMap x = x := by
  classical
  obtain ⟨σ, hσne⟩ := exists_perm_ne_one_of_top_ne_bot (n := n) htop
  obtain ⟨i, hi⟩ := exists_moved_index_of_perm_ne_one σ hσne
  let x : BoolSeq n := fun j => decide (j = i)
  have hx0 : x ≠ BoolSeq.zero := by
    intro h
    have hval := congrFun h i
    simp [x, BoolSeq.zero] at hval
  have hx1 : x ≠ BoolSeq.one := by
    intro h
    have hval := congrFun h (σ i)
    simp [x, BoolSeq.one, hi] at hval
  exact ⟨x, topNoNoMap_apply_of_nonconstant hx0 hx1⟩

private theorem topNoNoMap_fixed_ne_zero [NeZero n] {x : BoolSeq n}
    (hx : topNoNoMap x = x) :
    x ≠ BoolSeq.zero := by
  intro hx0
  subst hx0
  rw [topNoNoMap_apply_zero] at hx
  exact boolSeq_zero_ne_one hx.symm

private theorem topNoNoMap_fixed_ne_one [NeZero n] {x : BoolSeq n}
    (hx : topNoNoMap x = x) :
    x ≠ BoolSeq.one := by
  intro hx1
  subst hx1
  rw [topNoNoMap_apply_one] at hx
  exact boolSeq_zero_ne_one hx

private theorem exists_true_of_ne_zero {x : BoolSeq n}
    (hx : x ≠ BoolSeq.zero) :
    ∃ i : Fin n, x i = true := by
  classical
  by_contra hnone
  push_neg at hnone
  apply hx
  funext i
  specialize hnone i
  cases hxi : x i <;> simp [BoolSeq.zero, hxi] at hnone ⊢

private theorem exists_false_of_ne_one {x : BoolSeq n}
    (hx : x ≠ BoolSeq.one) :
    ∃ i : Fin n, x i = false := by
  classical
  by_contra hnone
  push_neg at hnone
  apply hx
  funext i
  specialize hnone i
  cases hxi : x i <;> simp [BoolSeq.one, hxi] at hnone ⊢

private theorem swap_ne_one_of_ne {i j : Fin n} (hij : i ≠ j) :
    (Equiv.swap i j : Equiv.Perm (Fin n)) ≠ 1 := by
  intro hswap
  have hval := congrArg (fun τ : Equiv.Perm (Fin n) => τ i) hswap
  simp at hval
  exact hij hval.symm

private theorem rightAct_swap_moves_of_true_false
    {x : BoolSeq n} {i j : Fin n}
    (hi : x i = true) (hj : x j = false) :
    x.rightAct (Equiv.swap i j) ≠ x := by
  intro hfixed
  have hval := congrFun hfixed i
  have hij : i ≠ j := by
    intro h
    subst h
    rw [hi] at hj
    cases hj
  simp [BoolSeq.rightAct, hi, hj] at hval

/-- Uniform no-no representative for every nontrivial full symmetric group on a
nonempty Boolean cube. -/
theorem NoNoRepresentable_top_of_nontrivial [NeZero n]
    (htop : (⊤ : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥) :
    NoNoRepresentable (⊤ : Subgroup (Equiv.Perm (Fin n))) := by
  refine ⟨topNoNoMap, Sym_topNoNoMap_eq_top, ?_⟩
  refine ⟨topNoNoMap_has_fixed_of_top_ne_bot htop, ?_⟩
  intro x hx
  have hx0 : x ≠ BoolSeq.zero := topNoNoMap_fixed_ne_zero hx
  have hx1 : x ≠ BoolSeq.one := topNoNoMap_fixed_ne_one hx
  obtain ⟨i, hi⟩ := exists_true_of_ne_zero hx0
  obtain ⟨j, hj⟩ := exists_false_of_ne_one hx1
  have hij : i ≠ j := by
    intro h
    subst h
    rw [hi] at hj
    cases hj
  refine ⟨Equiv.swap i j, ?_, swap_ne_one_of_ne hij, ?_⟩
  · rw [Sym_topNoNoMap_eq_top]
    trivial
  · exact rightAct_swap_moves_of_true_false hi hj

/-- Fallback closure requested in round 25b: on the full-symmetric subclass,
the FPF branch collapses to degenerate semantics.  The FPF hypothesis is not
used; this family has an independent no-no representative. -/
theorem fpfRepresentable_implies_degenerateSemanticsFor_top
    {n : ℕ} [NeZero n]
    (hnontriv : (⊤ : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥)
    (_hFPF : FPFRepresentable (⊤ : Subgroup (Equiv.Perm (Fin n)))) :
    DegenerateSemanticsFor (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
  degenerateSemanticsFor_of_noNoRepresentable
    (NoNoRepresentable_top_of_nontrivial hnontriv)

/-- Existing concrete library closure also closes the FPF branch.  This is a
useful integration lemma for currently certified atoms and structural closures,
but it is not the missing global bridge. -/
theorem fpfRepresentable_implies_degenerateSemanticsFor_of_inLibraryClosure
    {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (hLib : InLibraryClosure G) (_hFPF : FPFRepresentable G) :
    DegenerateSemanticsFor G :=
  degenerateSemanticsFor_of_inLibraryClosure hLib

/-! ## External bridge close

Round 26a constructive audit:

* The naive uniform map depending only on `fullyFixed G` cannot cut exact
  symmetry in general.  For instance, on `C₃ ≤ S₃`, `fullyFixed G` is just the
  two constant strings, so the top-style constant swap is invariant under all
  of `S₃`, not exactly `C₃`.
* Inserting fixed points into an arbitrary FPF representative requires a
  global orbit choice that preserves an outside-`G` break witness for every
  `σ ∉ G`.  The existing API has this only in concrete atoms / library
  closures, not as a theorem for arbitrary FPF-representable subgroups.
* The current product and relabeling closures do not include a decomposition
  theorem from an arbitrary FPF-representable subgroup to the certified atoms.

The bridge `FPFRepresentable G → NoNoRepresentable G` for `G ≠ ⊥` is exactly
the still-open content of Cao–Hsiung's Question 2 stronger-no-no branch
(Q2nono).  We do NOT axiomatize it here because it is the very content we are
trying to prove; axiomatizing would be circular.  Round 26a is documented as
a HONEST NEGATIVE result — no closed proof, no external published theorem
justifying the bridge as axiom.
-/

end FPFBridge

end PermGroupBoolean.Q2nono

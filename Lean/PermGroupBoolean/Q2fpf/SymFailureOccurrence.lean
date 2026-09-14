import PermGroupBoolean.Q2fpf.SourceOrbitRelationCut

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

/-- A concrete failure of the covariance equation at one source point forces the
transport permutation out of `Sym h`. -/
theorem not_mem_Sym_of_covariance_failure
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)} {x : BoolSeq n}
    (hFail : h (x.rightAct σ) ≠ (h x).rightAct σ) :
    σ ∉ Sym h := by
  intro hσ
  exact hFail (hσ x)

/-- If `σ` is not a symmetry of `h`, then the failure occurs at some explicit
Boolean source point. -/
theorem exists_failure_source_of_not_mem_Sym
    {h : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσNotSym : σ ∉ Sym h) :
    ∃ x : BoolSeq n, h (x.rightAct σ) ≠ (h x).rightAct σ := by
  classical
  simpa [Sym] using (not_forall.mp hσNotSym)

/-- A proper overgroup contains an explicit permutation outside the base
subgroup. -/
theorem exists_mem_not_mem_of_le_ne
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (hne : G ≠ H) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ H ∧ σ ∉ G := by
  classical
  by_contra hNo
  apply hne
  apply le_antisymm hGH
  intro σ hσH
  by_contra hσG
  exact hNo ⟨σ, hσH, hσG⟩

/-- Equal concrete source-orbit sets force the two endpoints to lie in the same
`G`-orbit. -/
theorem sameGOrbit_of_sourceOrbit_eq
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hEq : sourceOrbit G x = sourceOrbit G y) :
    SameGOrbit G x y := by
  have hy : y ∈ sourceOrbit G x := by
    rw [hEq]
    exact self_mem_sourceOrbit G y
  exact (mem_sourceOrbit_iff_sameGOrbit G x y).1 hy

/-- Two Boolean sources lie in the same `G`-orbit exactly when their concrete
`sourceOrbit` sets agree. -/
theorem sameGOrbit_iff_sourceOrbit_eq
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n} :
    SameGOrbit G x y ↔ sourceOrbit G x = sourceOrbit G y := by
  constructor
  · exact sourceOrbit_eq_of_sameGOrbit
  · exact sameGOrbit_of_sourceOrbit_eq

/-- Honest target-side orbit separation: if the two endpoints are not in the
same `G`-orbit, then their concrete `sourceOrbit` sets differ. -/
theorem sourceOrbit_ne_of_not_sameGOrbit
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hxy : ¬ SameGOrbit G x y) :
    sourceOrbit G x ≠ sourceOrbit G y := by
  intro hEq
  exact hxy (sameGOrbit_of_sourceOrbit_eq hEq)

/-- Honest dichotomy for the two target endpoints of a failed covariance
occurrence. `loop` stays inside one `G`-orbit; `orbitCut` records the stronger
certificate that the concrete target orbit sets differ. -/
inductive BinaryOccurrenceTargetDichotomy
    (G : Subgroup (Equiv.Perm (Fin n))) (left right : BoolSeq n) : Prop where
  | loop (hLoop : SameGOrbit G left right) :
      BinaryOccurrenceTargetDichotomy G left right
  | orbitCut (hCut : sourceOrbit G left ≠ sourceOrbit G right) :
      BinaryOccurrenceTargetDichotomy G left right

/-- Concrete occurrence packet for an exact-symmetry failure along a chosen
overgroup element.

This package is deliberately group/action-level only. It does not fabricate
owner packets, colour charts, or `HasColourTransportWitness`; any future
colour-level adapter must supply those extra hypotheses explicitly. -/
structure SymFailureOccurrence
    (G H : Subgroup (Equiv.Perm (Fin n))) (h : BoolSeq n → BoolSeq n) where
  σ : Equiv.Perm (Fin n)
  σ_mem_overgroup : σ ∈ H
  σ_not_mem_exactSymmetry : σ ∉ G
  source : BoolSeq n
  covariance_failure :
    h (source.rightAct σ) ≠ (h source).rightAct σ

/-- Backward-compatible alias emphasizing the concrete binary occurrence
witness carried by `SymFailureOccurrence`. -/
abbrev BinaryOccurrenceWitness
    (G H : Subgroup (Equiv.Perm (Fin n))) (h : BoolSeq n → BoolSeq n) :=
  SymFailureOccurrence G H h

namespace SymFailureOccurrence

variable {G H : Subgroup (Equiv.Perm (Fin n))} {h : BoolSeq n → BoolSeq n}

/-- The transported source endpoint `y = x.rightAct σ`. -/
def transportedSource (w : SymFailureOccurrence G H h) : BoolSeq n :=
  w.source.rightAct w.σ

/-- Left target endpoint of the failed covariance equation. -/
def left (w : SymFailureOccurrence G H h) : BoolSeq n :=
  h w.transportedSource

/-- Right target endpoint of the failed covariance equation. -/
def right (w : SymFailureOccurrence G H h) : BoolSeq n :=
  (h w.source).rightAct w.σ

@[simp] theorem transportedSource_eq
    (w : SymFailureOccurrence G H h) :
    w.transportedSource = w.source.rightAct w.σ := rfl

@[simp] theorem left_eq
    (w : SymFailureOccurrence G H h) :
    w.left = h (w.source.rightAct w.σ) := rfl

@[simp] theorem right_eq
    (w : SymFailureOccurrence G H h) :
    w.right = (h w.source).rightAct w.σ := rfl

/-- The source relation runs through the ambient overgroup `H`, not through the
exact symmetry subgroup `G`. We intentionally do not claim `SameGOrbit G`
between the source endpoints: `σ ∉ G` only rules out this chosen transport from
lying in `G`, not all possible `G`-orbit witnesses. -/
theorem sameHOrbit_source_target
    (w : SymFailureOccurrence G H h) :
    SameGOrbit H w.source w.transportedSource := by
  exact sameGOrbit_rightAct_self w.source w.σ_mem_overgroup

/-- The recorded failed occurrence already proves that the transport
permutation is not a genuine symmetry of `h`. -/
theorem σ_not_mem_Sym
    (w : SymFailureOccurrence G H h) :
    w.σ ∉ Sym h :=
  not_mem_Sym_of_covariance_failure w.covariance_failure

theorem left_ne_right
    (w : SymFailureOccurrence G H h) :
    w.left ≠ w.right := by
  simpa [left, right, transportedSource] using w.covariance_failure

/-- Honest target-side dichotomy for the two covariance endpoints: either they
remain in one `G`-orbit (`loop`), or the concrete target orbits are genuinely
different (`orbitCut`). -/
theorem targetOrbitDichotomy
    (w : SymFailureOccurrence G H h) :
    BinaryOccurrenceTargetDichotomy G w.left w.right := by
  classical
  by_cases hLoop : SameGOrbit G w.left w.right
  · exact .loop hLoop
  · exact .orbitCut (sourceOrbit_ne_of_not_sameGOrbit hLoop)

/-- Package a concrete failed occurrence once an ambient overgroup element is
known to lie outside both `G` and `Sym h`. -/
noncomputable def of_mem_overgroup_of_not_mem_Sym
    {σ : Equiv.Perm (Fin n)}
    (hσH : σ ∈ H)
    (hσNotG : σ ∉ G)
    (hσNotSym : σ ∉ Sym h) :
    SymFailureOccurrence G H h := by
  classical
  let hx : ∃ x : BoolSeq n, h (x.rightAct σ) ≠ (h x).rightAct σ :=
    exists_failure_source_of_not_mem_Sym (h := h) hσNotSym
  exact
    { σ := σ
      σ_mem_overgroup := hσH
      σ_not_mem_exactSymmetry := hσNotG
      source := Classical.choose hx
      covariance_failure := Classical.choose_spec hx }

end SymFailureOccurrence

/-- Exact symmetry plus a genuinely larger overgroup yields a concrete failed
binary occurrence witness. The `IsGMap` hypothesis is retained explicitly for
API compatibility with callers that already track equivariance separately. -/
noncomputable def symFailureOccurrenceOfSymEqOfLeOfNe
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {h : BoolSeq n → BoolSeq n}
    (hGMap : IsGMap G h)
    (hSym : Sym h = G)
    (hGH : G ≤ H)
    (hne : G ≠ H) :
    SymFailureOccurrence G H h := by
  have _hCompat : G ≤ Sym h := IsGMap.le_Sym hGMap
  let hσ : ∃ σ : Equiv.Perm (Fin n), σ ∈ H ∧ σ ∉ G :=
    exists_mem_not_mem_of_le_ne (G := G) (H := H) hGH hne
  have hσH : Classical.choose hσ ∈ H :=
    (Classical.choose_spec hσ).1
  have hσNotG : Classical.choose hσ ∉ G :=
    (Classical.choose_spec hσ).2
  exact SymFailureOccurrence.of_mem_overgroup_of_not_mem_Sym
    (G := G) (H := H) (h := h)
    hσH hσNotG
    (by
      simpa [hSym] using hσNotG)

/-- Thin wrapper around `symFailureOccurrenceOfSymEqOfLeOfNe` for strict
overgroups packaged as `G < H`. -/
noncomputable def symFailureOccurrenceOfSymEqOfLt
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {h : BoolSeq n → BoolSeq n}
    (hGMap : IsGMap G h)
    (hSym : Sym h = G)
    (hProper : G < H) :
    SymFailureOccurrence G H h :=
  symFailureOccurrenceOfSymEqOfLeOfNe
    (G := G) (H := H) (h := h)
    hGMap hSym (le_of_lt hProper) (ne_of_lt hProper)

end PermGroupBoolean.Q2fpf

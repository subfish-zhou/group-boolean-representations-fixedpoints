/-
# KActFiniteCompactness — the honest finite consequence of `KActExact`

This module extracts one offending active label for each element of the finite
set `outsideStab G \ G`.  It deliberately does not identify preservation of
all selected labels with preservation of their union graph.
-/

import PermGroupBoolean.FixedPointFree.KActExactDischarge

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- A finite list of active labels separates `G` inside `outsideStab G` when
preserving every label in the list forces membership in `G`. -/
def FiniteSeparatingActiveLabelFamily
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), σ ∈ outsideStab G →
    (∀ α ∈ labels, preservesLabel α σ) → σ ∈ G

/-- The reusable finite-compactness consequence.  Finiteness is used only for
`Equiv.Perm (Fin n)`: for every bad permutation choose one label that it fails,
and list those finitely many choices. -/
theorem KActExact.exists_finiteSeparatingActiveLabelFamily
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hK : KActExact G) :
    ∃ labels : List (ActiveFixedPointFreeLabel G),
      FiniteSeparatingActiveLabelFamily G labels := by
  classical
  let Bad := {σ : Equiv.Perm (Fin n) // σ ∈ outsideStab G ∧ σ ∉ G}
  letI : Fintype Bad := Fintype.ofFinite Bad
  have hWitness : ∀ b : Bad, ∃ α : ActiveFixedPointFreeLabel G,
      ¬ preservesLabel α b.1 := by
    intro b
    by_contra h
    push_neg at h
    exact b.2.2 (hK b.1 b.2.1 h)
  choose witness hwitness using hWitness
  refine ⟨(Finset.univ.toList.map witness), ?_⟩
  intro σ hσU hPres
  by_contra hσG
  let b : Bad := ⟨σ, hσU, hσG⟩
  have hb : b ∈ (Finset.univ : Finset Bad).toList := by simp
  have hmem : witness b ∈ (Finset.univ : Finset Bad).toList.map witness :=
    List.mem_map.mpr ⟨b, hb, rfl⟩
  exact hwitness b (hPres (witness b) hmem)

/-- Bitwise complement commutes with the paper right action. -/
@[simp] theorem complement_rightAct
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.complement.rightAct σ = (x.rightAct σ).complement := by
  rfl

/-- A nontrivial subgroup has at least one active fixed-point-free label.

Take a Boolean point not fixed by a nonidentity element, use its `G`-orbit as
source, and bitwise complement as label.  This proves that the nonempty-family
requirement is not an additional assumption when `G ≠ ⊥`. -/
theorem nonempty_activeFixedPointFreeLabel_of_ne_bot
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) :
    Nonempty (ActiveFixedPointFreeLabel G) := by
  classical
  letI : Nontrivial G := (Subgroup.nontrivial_iff_ne_bot G).mpr hG
  obtain ⟨s, hs⟩ := exists_ne (1 : G)
  have hsmove : ∃ i : Fin n, (s : Equiv.Perm (Fin n)) i ≠ i := by
    by_contra h
    push_neg at h
    apply hs
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact h i
  obtain ⟨i, hi⟩ := hsmove
  let x : BoolSeq n := indicator i
  have hxmove : x.rightAct (s : Equiv.Perm (Fin n)) ≠ x := by
    intro h
    have hiEq := congrFun h i
    simp only [BoolSeq.rightAct_apply, x, indicator_apply] at hiEq
    simp [hi] at hiEq
  have hxOutside : x ∉ fullyFixed G := by
    intro hx
    exact hxmove (hx (s : Equiv.Perm (Fin n)) s.property)
  let O : Set (BoolSeq n) :=
    {y | ∃ τ : G, y = x.rightAct (τ : Equiv.Perm (Fin n))}
  refine ⟨{
    source := O
    label := BoolSeq.complement
    source_outside := ?_
    source_invariant := ?_
    source_transitive := ?_
    equivariant := ?_
    fixedPointFree := ?_
    active := ?_
  }⟩
  · intro y hy
    rw [Set.mem_compl_iff]
    rintro hyFixed
    obtain ⟨τ, rfl⟩ := hy
    have hback : (x.rightAct (τ : Equiv.Perm (Fin n))).rightAct
        (τ⁻¹ : G) = x := by
      rw [← BoolSeq.rightAct_mul]
      simp
    have hfixedBack := hyFixed (τ⁻¹ : G) (τ⁻¹).property
    have hxEq : x = x.rightAct (τ : Equiv.Perm (Fin n)) :=
      hback.symm.trans hfixedBack
    apply hxOutside
    rw [hxEq]
    exact hyFixed
  · intro y hy σ hσ
    obtain ⟨τ, rfl⟩ := hy
    refine ⟨τ * ⟨σ, hσ⟩, ?_⟩
    exact (BoolSeq.rightAct_mul x (τ : Equiv.Perm (Fin n)) σ).symm
  · intro y hy z hz
    obtain ⟨τ, rfl⟩ := hy
    obtain ⟨ρ, rfl⟩ := hz
    refine ⟨τ⁻¹ * ρ, ?_⟩
    rw [← BoolSeq.rightAct_mul]
    simp
  · intro σ hσ y hy
    exact complement_rightAct y σ
  · intro y hy hEq
    have := congrFun hEq i
    exact (Bool.not_eq_self (y i)).mp this
  · refine ⟨x, ⟨1, by simp⟩, ?_⟩
    intro hCompFixed
    apply hxOutside
    intro σ hσ
    have h := hCompFixed σ hσ
    rw [complement_rightAct] at h
    have h' := congrArg BoolSeq.complement h
    simpa using h'

/-- Prepending labels cannot destroy the separation property. -/
theorem finiteSeparatingActiveLabelFamily_cons
    (G : Subgroup (Equiv.Perm (Fin n)))
    {labels : List (ActiveFixedPointFreeLabel G)}
    (α : ActiveFixedPointFreeLabel G)
    (h : FiniteSeparatingActiveLabelFamily G labels) :
    FiniteSeparatingActiveLabelFamily G (α :: labels) := by
  intro σ hσU hPres
  exact h σ hσU (fun β hβ => hPres β (by simp [hβ]))

/-- For `G ≠ ⊥`, compactness can be witnessed by a genuinely nonempty list.
The extra label is constructed above; no existence assumption is passed in. -/
theorem KActExact.exists_nonempty_finiteSeparatingActiveLabelFamily
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hK : KActExact G) :
    ∃ labels : List (ActiveFixedPointFreeLabel G),
      labels ≠ [] ∧ FiniteSeparatingActiveLabelFamily G labels := by
  obtain ⟨labels, hSep⟩ := hK.exists_finiteSeparatingActiveLabelFamily G
  obtain ⟨α⟩ := nonempty_activeFixedPointFreeLabel_of_ne_bot G hG
  exact ⟨α :: labels, by simp,
    finiteSeparatingActiveLabelFamily_cons G α hSep⟩

/-- The precise extra obligations needed to compile a particular finite label
family into the existing recoverability object.  Separation is retained as a
field so Route B can transform a compactness witness without losing its point. -/
def ResidualExactOrbitCompilation
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  FiniteSeparatingActiveLabelFamily G labels ∧
  labels ≠ [] ∧
  sourceOrbitSeparated labels ∧
  graphStabIn (outsideStab G) (residualGraphOf labels) = G

/-- Route-B-facing compiler interface.  It says precisely that a nonempty
finite separating family can be replaced by one with no source-orbit conflict
and with exact actual residual union graph.  Compactness alone does not
produce an inhabitant of this predicate. -/
def SeparatingFamilyCompiler
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ labels : List (ActiveFixedPointFreeLabel G),
    labels ≠ [] → FiniteSeparatingActiveLabelFamily G labels →
    ∃ compiled : List (ActiveFixedPointFreeLabel G),
      ResidualExactOrbitCompilation G compiled

/-- Once orbit conflicts and actual residual-union exactness have been solved
for a separating family, recoverability follows.  This theorem does not infer
either obligation from compactness. -/
theorem recoverableActiveBaseSelection_of_residualExactOrbitCompilation
    (G : Subgroup (Equiv.Perm (Fin n)))
    {labels : List (ActiveFixedPointFreeLabel G)}
    (h : ResidualExactOrbitCompilation G labels) :
    RecoverableActiveBaseSelection G := by
  exact (recoverableActiveBaseSelection_iff_orbitSeparated G).mpr
    ⟨labels, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Clean hand-off: finite compactness plus a genuine orbit/union compiler
closes recoverability.  The compiler remains an explicit mathematical gap. -/
theorem KActExact.recoverableActiveBaseSelection_of_compiler
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hK : KActExact G)
    (hCompile : SeparatingFamilyCompiler G) :
    RecoverableActiveBaseSelection G := by
  obtain ⟨labels, hNonempty, hSep⟩ :=
    hK.exists_nonempty_finiteSeparatingActiveLabelFamily G hG
  obtain ⟨compiled, hCompiled⟩ := hCompile labels hNonempty hSep
  exact recoverableActiveBaseSelection_of_residualExactOrbitCompilation
    G hCompiled

end PermGroupBoolean.FixedPointFree

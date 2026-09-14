/-
# ExactRepresentationNormalizationObstruction

A definitional endpoint obstruction to the proposed unconditional implication
`Representable G → RecoverableActiveBaseSelection G` under only `[NeZero n]`.

For the bottom group every Boolean sequence is fully fixed.  Consequently an
`ActiveFixedPointFreeLabel ⊥` cannot exist: its `active` target would have to
lie outside the entire Boolean cube.  Since recoverability requires a nonempty
list of such labels, `⊥` is never recoverable.  In degree one the ambient
permutation group is itself bottom, while every function has bottom symmetry;
in particular `id` witnesses representability.  Thus the requested
unconditional endpoint is false in the current definitions.
-/
import PermGroupBoolean.FixedPointFree.Definitions

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

/-- Every Boolean sequence is fully fixed by the bottom group. -/
theorem fullyFixed_bot_all {n : ℕ} (x : BoolSeq n) :
    x ∈ fullyFixed (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
  intro σ hσ
  have hσ1 : σ = 1 := by simpa using hσ
  rw [hσ1, BoolSeq.rightAct_one_perm]

/-- There is no active label for the bottom group, because its outside region
is empty. -/
theorem no_active_label_bot {n : ℕ} :
    IsEmpty (ActiveFixedPointFreeLabel
      (⊥ : Subgroup (Equiv.Perm (Fin n)))) := by
  constructor
  intro α
  obtain ⟨x, _hx, htarget⟩ := α.active
  exact htarget (fullyFixed_bot_all (α.label x))

/-- The nonempty-label requirement makes the bottom group unrecoverable in
all degrees. -/
theorem not_recoverable_bot {n : ℕ} :
    ¬ RecoverableActiveBaseSelection
      (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
  rintro ⟨labels, hne, _hdisj, _hexact⟩
  cases labels with
  | nil => exact hne rfl
  | cons α _ =>
      obtain ⟨x, _hx, htarget⟩ := α.active
      exact htarget (fullyFixed_bot_all (α.label x))

/-- In degree one the bottom group is representable (indeed it is the whole
ambient permutation group). -/
theorem representable_bot_fin_one :
    Representable (⊥ : Subgroup (Equiv.Perm (Fin 1))) := by
  refine ⟨id, ?_⟩
  apply le_antisymm
  · intro σ _hσ
    have hσ1 : σ = 1 := Subsingleton.elim _ _
    simp [hσ1]
  · exact bot_le

/-- Formal negation of the requested hard endpoint.  The counterexample is
`n = 1`, `G = ⊥`; the available `NeZero 1` instance is inferred. -/
theorem representable_recoverableActiveBaseSelection_unconditional_false :
    ¬ (∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      Representable G → RecoverableActiveBaseSelection G) := by
  intro h
  exact not_recoverable_bot
    (h (⊥ : Subgroup (Equiv.Perm (Fin 1))) representable_bot_fin_one)

end PermGroupBoolean.FixedPointFree

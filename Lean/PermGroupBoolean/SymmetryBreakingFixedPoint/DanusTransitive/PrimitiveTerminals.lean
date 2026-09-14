import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.RelationTerminal

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

open BoolSeq

variable {n : Nat}

/-- The constant-free part of a same-ground defining relation. -/
def movingPart (R : Set (BoolSeq n)) : Set (BoolSeq n) :=
  {x | x ∈ R ∧ x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one}

private theorem rightAct_eq_zero_iff (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = BoolSeq.zero ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    have h' := congrArg (fun y => y.rightAct σ⁻¹) h
    simpa [← BoolSeq.rightAct_mul] using h'
  · rintro rfl
    rfl

private theorem rightAct_eq_one_iff (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = BoolSeq.one ↔ x = BoolSeq.one := by
  constructor
  · intro h
    have h' := congrArg (fun y => y.rightAct σ⁻¹) h
    simpa [← BoolSeq.rightAct_mul] using h'
  · rintro rfl
    rfl

/-- Deleting the two rows fixed by every permutation does not alter the full
setwise stabilizer.  This is the rigorous replacement for the false claim that
an arbitrary defining relation already consists entirely of moved rows. -/
theorem relationStabilizer_movingPart (R : Set (BoolSeq n)) :
    relationStabilizer (movingPart R) = relationStabilizer R := by
  classical
  ext σ
  constructor
  · intro h x
    by_cases hx0 : x = BoolSeq.zero
    · subst x
      rfl
    · by_cases hx1 : x = BoolSeq.one
      · subst x
        rfl
      · have hxσ0 : x.rightAct σ ≠ BoolSeq.zero :=
          (rightAct_eq_zero_iff x σ).not.mpr hx0
        have hxσ1 : x.rightAct σ ≠ BoolSeq.one :=
          (rightAct_eq_one_iff x σ).not.mpr hx1
        simpa [relationStabilizer, movingPart, hx0, hx1, hxσ0, hxσ1] using h x
  · intro h x
    change
      (x.rightAct σ ∈ R ∧ x.rightAct σ ≠ BoolSeq.zero ∧
        x.rightAct σ ≠ BoolSeq.one) ↔
      (x ∈ R ∧ x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one)
    have hR : x.rightAct σ ∈ R ↔ x ∈ R := h x
    have hx0 := rightAct_eq_zero_iff x σ
    have hx1 := rightAct_eq_one_iff x σ
    constructor
    · rintro ⟨hxR, hx0', hx1'⟩
      exact ⟨hR.mp hxR, hx0.not.mp hx0', hx1.not.mp hx1'⟩
    · rintro ⟨hxR, hx0', hx1'⟩
      exact ⟨hR.mpr hxR, hx0.not.mpr hx0', hx1.not.mpr hx1'⟩

/-- A same-ground defining relation for a transitive nontrivial group is already
an actual symmetry-breaking fixed-point terminal.  Removing the constant rows leaves only moved rows.
If that moving part is empty, its stabilizer calculation forces the group to
be the full symmetric group, whose uniform symmetry-breaking fixed-point witness is already proved. -/
theorem symmetryBreakingFixedPointRepresentable_of_transitive_relation [Nonempty (Fin n)]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ i j, ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ i = j)
    (hne : G ≠ ⊥) (R : Set (BoolSeq n))
    (hstab : relationStabilizer R = G) :
    SymmetryBreakingFixedPointRepresentable G := by
  classical
  have moved_of_member (S : Set (BoolSeq n)) :
      ∀ x ∈ movingPart S, ∃ σ : Equiv.Perm (Fin n),
        σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
    intro x hx
    rcases hx with ⟨_hxS, hx0, hx1⟩
    have hi : ∃ i, x i = false := by
      by_contra h
      apply hx1
      funext i
      simpa using not_exists.mp h i
    have hj : ∃ j, x j = true := by
      by_contra h
      apply hx0
      funext j
      simpa using not_exists.mp h j
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    obtain ⟨σ, hσG, hσij⟩ := htrans i j
    refine ⟨σ, hσG, ?_, ?_⟩
    · intro hσ
      subst σ
      simp at hσij
      subst j
      rw [hi] at hj
      cases hj
    · intro hfixed
      have hval := congrFun hfixed i
      change x (σ i) = x i at hval
      rw [hσij, hj, hi] at hval
      cases hval
  by_cases hmoving : (movingPart R).Nonempty
  · exact symmetryBreakingFixedPointRepresentable_of_moving_relation G (movingPart R)
      ((relationStabilizer_movingPart R).trans hstab) hmoving
      (moved_of_member R)
  · have hmoving_empty : movingPart R = ∅ := Set.not_nonempty_iff_eq_empty.mp hmoving
    have htop : G = ⊤ := by
      rw [← hstab, ← relationStabilizer_movingPart R, hmoving_empty]
      ext σ
      simp [relationStabilizer]
    have htop_ne : (⊤ : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥ := by
      simpa [htop] using hne
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 := by
      by_contra hall
      apply htop_ne
      ext τ
      constructor
      · intro _
        show τ = 1
        exact of_not_not (not_exists.mp hall τ)
      · intro _
        trivial
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra hfix
      apply hσ
      apply Equiv.ext
      intro i
      change σ i = i
      exact of_not_not (not_exists.mp hfix i)
    let x : BoolSeq n := fun k => decide (k = i)
    have hx : x ∈ movingPart (Set.univ : Set (BoolSeq n)) := by
      refine ⟨Set.mem_univ x, ?_, ?_⟩
      · intro hx0
        have hxi : x i = true := by simp [x]
        rw [hx0] at hxi
        change false = true at hxi
        exact Bool.noConfusion hxi
      · intro hx1
        have hxi : x (σ i) = false := by simp [x, hi]
        rw [hx1] at hxi
        change true = false at hxi
        exact Bool.noConfusion hxi
    rw [htop]
    apply symmetryBreakingFixedPointRepresentable_of_moving_relation ⊤
      (movingPart (Set.univ : Set (BoolSeq n)))
    · rw [relationStabilizer_movingPart]
      ext τ
      simp [relationStabilizer]
    · exact ⟨x, hx⟩
    · intro y hy
      obtain ⟨τ, hτG, hτne, hτy⟩ := moved_of_member Set.univ y hy
      exact ⟨τ, by trivial, hτne, hτy⟩

end BooleanFixedPointSymmetry.DanusTransitive

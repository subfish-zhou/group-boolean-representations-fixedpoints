import PermGroupBoolean.Q2.TailFSurgeryAssemble
import PermGroupBoolean.Q2nono.Q2NonoDirect_hDegenerateLibraryClosure

/-!
# Q2nono direct dichotomy consumer

This file adds a small Q2nono-facing consumer for the closed Q2 dichotomy:
once `FPFRepresentable G` is ruled out, the `NoNoRepresentable G` branch is
forced.

It also exposes `InLibraryClosure_via_Q2Dichotomy`, a widened direct-closure
predicate: either `G` is already covered by the concrete no-no library closure,
or `G` is representable and has a certified obstruction to the fpf branch.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-- If the fpf branch of the closed Q2 dichotomy is impossible, the no-no
branch follows immediately.

The `G ≠ ⊥` hypothesis is retained to match the Q2nono front matter, even
though the closed Q2 dichotomy itself does not need it. -/
theorem NoNoRepresentable_of_not_FPFRepresentable {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (_hnontriv : G ≠ ⊥) (hRep : Representable G)
    (hnotFPF : ¬ FPFRepresentable G) :
    NoNoRepresentable G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rcases
      BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
        (G := G) hRep with hFPF | hNoNo
  · exact False.elim (hnotFPF hFPF)
  · exact hNoNo

/-- Direct Q2nono closure enlarged by the closed Q2 dichotomy.

The first branch is the existing concrete `InLibraryClosure`.  The second
branch records exactly the extra data needed to force the no-no conclusion from
the Q2 dichotomy: nontriviality, representability, and obstruction of the fpf
branch. -/
def InLibraryClosure_via_Q2Dichotomy {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  InLibraryClosure G ∨
    (G ≠ ⊥ ∧ Representable G ∧ ¬ FPFRepresentable G)

/-- Existing concrete library closure embeds into the dichotomy-augmented
closure. -/
theorem inLibraryClosure_via_Q2Dichotomy_of_inLibraryClosure {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : InLibraryClosure G) :
    InLibraryClosure_via_Q2Dichotomy G :=
  Or.inl hG

/-- A non-fpf representable group is in the dichotomy-augmented closure. -/
theorem inLibraryClosure_via_Q2Dichotomy_of_not_FPFRepresentable {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hnontriv : G ≠ ⊥) (hRep : Representable G)
    (hnotFPF : ¬ FPFRepresentable G) :
    InLibraryClosure_via_Q2Dichotomy G :=
  Or.inr ⟨hnontriv, hRep, hnotFPF⟩

/-- Every group in the dichotomy-augmented direct closure has a no-no
representative. -/
theorem noNoRepresentable_of_InLibraryClosure_via_Q2Dichotomy {n : ℕ}
    [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : InLibraryClosure_via_Q2Dichotomy G) :
    NoNoRepresentable G := by
  rcases hG with hLib | ⟨hnontriv, hRep, hnotFPF⟩
  · exact noNoRepresentable_of_inLibraryClosure hLib
  · exact NoNoRepresentable_of_not_FPFRepresentable G hnontriv hRep hnotFPF

/-- Q2nono-front-matter wrapper for the dichotomy-augmented direct closure. -/
theorem Q2NonoConjecture_for_InLibraryClosure_via_Q2Dichotomy {n : ℕ}
    [NeZero n] (G : Subgroup (Equiv.Perm (Fin n)))
    (h : InLibraryClosure_via_Q2Dichotomy G)
    (_hnontriv : G ≠ ⊥) (_hRep : Representable G) :
    NoNoRepresentable G :=
  noNoRepresentable_of_InLibraryClosure_via_Q2Dichotomy h

end PermGroupBoolean.Q2nono

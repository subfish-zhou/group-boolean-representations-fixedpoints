import PermGroupBoolean.Q2nono.Q2NonoDirect_hDegenerateLibraryClosure

/-!
# Q2nono over the concrete library closure

This file exposes the round-19c closure result as an active restricted
`Q2NonoConjecture` theorem: any subgroup covered by `InLibraryClosure` satisfies
the no-no conclusion under the usual Q2nono front matter.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-- Active Q2nono statement for every subgroup in the concrete library closure.

The assumptions `G ≠ ⊥` and `Representable G` are part of the Q2nono interface;
the proof only needs the structural-library closure certificate. -/
theorem Q2NonoConjecture_for_InLibraryClosure {n : ℕ} [Fact (0 < n)]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (h : InLibraryClosure G)
    (hnontriv : G ≠ ⊥)
    (hRep : Representable G) :
    NoNoRepresentable G := by
  exact (fun _ _ => noNoRepresentable_of_inLibraryClosure h) hnontriv hRep

end PermGroupBoolean.Q2nono

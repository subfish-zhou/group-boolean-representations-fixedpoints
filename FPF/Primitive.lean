import FPF.Parity
import FPF.Models

/-!
# The external primitive classification and its application

The single literature input is Dalla Volta and Siemons, *Orbit equivalence
and permutation groups defined by unordered relations*, J. Algebraic
Combin. 35 (2012), 547–564, Theorems 2.6 and 4.2. We use only the
exhaustion of the primitive groups not containing the alternating group
which are not stabilizers of set families. The ten permutation actions
are specified by coordinate formulas up to relabeling in FPF.Models.
No conclusion about pointed orbits is part of DVS.

DVS is an explicit premise, not a new axiom. The proof of the induction
and the checks of all ten entries are included here and in the imports.
-/

open scoped Pointwise
open Equiv MulAction

namespace FPF
universe u

def FamilyGroup {X : Type u} (H : Subgroup (Perm X)) : Prop :=
  ∃ R : Set (Set X), ∀ σ : Perm X, (∀ S : Set X, σ • S ∈ R ↔ S ∈ R) ↔ σ ∈ H

/-- The part of the published classification used in this development. -/
def DVS : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] (H : Subgroup (Perm X)),
    IsPreprimitive H X → ¬alternatingGroup X ≤ H → FamilyGroup H ∨ Actions.Listed H

variable {V : Type u} {G : Subgroup (Perm V)}

theorem FamilyGroup.binary (h : FamilyGroup G) : Binary G := by
  obtain ⟨R,hR⟩ := h
  exact binary_of_family R hR

theorem primitive_binary [Finite V] (dvs : DVS.{u}) (hp : IsPreprimitive G V)
    (hc : Closed G) : Binary G := by
  classical
  let _ := Fintype.ofFinite V
  by_cases h : alternatingGroup V ≤ G
  · exact binary_of_alternating h hc
  rcases dvs G hp h with hR | e
  · exact hR.binary
  · exact ((listed_iff_exceptional.mp e).many hc).binary (by positivity)

/-- All finite actions, including those not closed on positions. -/
theorem tests [Finite V] (dvs : DVS.{u}) (G : Subgroup (Perm V)) : Tests G :=
  tests_of_primitive_step (fun _ _ hp hc => primitive_binary dvs hp hc)

/-- Every closed group is the exact stabilizer of a single binary coloring
on the original pointed subsets. -/
theorem Closed.binary [Finite V] (dvs : DVS.{u}) (hc : Closed G) : Binary G :=
  (tests dvs G).binary hc

theorem binary_iff_closed [Finite V] (dvs : DVS.{u}) : Binary G ↔ Closed G :=
  ⟨Binary.closed, Closed.binary dvs⟩

theorem extensive_iff_closed [Finite V] (dvs : DVS.{u}) : Extensive G ↔ Closed G :=
  binary_iff_extensive.symm.trans (binary_iff_closed dvs)

end FPF

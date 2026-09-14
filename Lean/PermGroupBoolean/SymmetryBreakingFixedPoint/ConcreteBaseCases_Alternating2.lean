import PermGroupBoolean.SymmetryBreakingFixedPoint.ConcreteBaseCases_NonCyclic

/-!
# Natural alternating subgroup declarations

This file records the natural alternating subgroups requested for the second
batch of concrete base cases.

No `SymmetryBreakingFixedPointRepresentable_A_n` theorem is asserted here.  A finite orbit-assignment
audit for `n = 4, 5, 6` shows that every `A_n`-equivariant Boolean transition
map on `BoolSeq n` also commutes with the odd transposition `(0 1)`, hence has
symmetry at least `S_n`.  Therefore an exact natural-degree `A_n` witness cannot
be produced by the concrete Boolean-map pattern used in these base-case files.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

def finThreeCycle {n : Nat} (a b c : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap a b * Equiv.swap b c

def A_4_subgroup : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.closure
    ({finThreeCycle (0 : Fin 4) 1 2,
      finThreeCycle (0 : Fin 4) 1 3} : Set (Equiv.Perm (Fin 4)))

def A_5_subgroup : Subgroup (Equiv.Perm (Fin 5)) :=
  Subgroup.closure
    ({finRotate 5,
      finThreeCycle (0 : Fin 5) 1 2,
      finThreeCycle (0 : Fin 5) 1 3,
      finThreeCycle (0 : Fin 5) 1 4} : Set (Equiv.Perm (Fin 5)))

def A_6_subgroup : Subgroup (Equiv.Perm (Fin 6)) :=
  Subgroup.closure
    ({finThreeCycle (0 : Fin 6) 1 2,
      finThreeCycle (0 : Fin 6) 1 3,
      finThreeCycle (0 : Fin 6) 1 4,
      finThreeCycle (0 : Fin 6) 1 5} : Set (Equiv.Perm (Fin 6)))

end BooleanFixedPointSymmetry

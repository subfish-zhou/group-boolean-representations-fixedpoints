import PermGroupBoolean.SymmetryBreakingFixedPoint.StructuralComposition_Product
example {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin m))) (H : Subgroup (Equiv.Perm (Fin n))) :
    G.blockDiag H =
      (G.prod H).map (BooleanFixedPointSymmetry.StructuralProduct.blockDiagHom m n) := rfl

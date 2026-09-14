import PermGroupBoolean.Q2fpf.FiniteActiveHittingFamily

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Final compiler input whose finite active hitting family recovers the target
group from the symmetries of a fixed-point-free compiled map. -/
structure FiniteActiveHittingCompilerData
    (G : Subgroup (Equiv.Perm (Fin n))) where
  family : FiniteActiveHittingFamily G
  compiledMap : BoolSeq n → BoolSeq n
  compiledMap_fixedPointFree : FixedPointFree compiledMap
  isGMap_compiledMap : IsGMap G compiledMap
  symm_le_outsideStab : Sym compiledMap ≤ outsideStab G
  readout :
    ∀ σ ∈ Sym compiledMap, ∀ ι : OutsiderIndex (G := G),
      preservesLabel (family.selectedLabel ι) σ

namespace FiniteActiveHittingCompilerData

variable (d : FiniteActiveHittingCompilerData G)

/-- The compiler's symmetry group is exactly its recovered target group. -/
theorem sym_eq : Sym d.compiledMap = G := by
  apply le_antisymm
  · intro σ hσ
    exact d.family.recovers (d.symm_le_outsideStab hσ) (fun ι => d.readout σ hσ ι)
  · exact IsGMap.le_Sym d.isGMap_compiledMap

/-- The compiled map witnesses fixed-point-free representability of the target. -/
theorem fpfRepresentable (d : FiniteActiveHittingCompilerData G) : FPFRepresentable G :=
  ⟨d.compiledMap, sym_eq d, d.compiledMap_fixedPointFree⟩

end FiniteActiveHittingCompilerData

/-- Direct `KActExact` input for the final compiler endpoint.  Its readout is
stated over the selected canonical finite hitting family and is routed unchanged
to `FiniteActiveHittingCompilerData`. -/
structure KActExactCompilerData
    (G : Subgroup (Equiv.Perm (Fin n))) where
  hK : KActExact G
  compiledMap : BoolSeq n → BoolSeq n
  compiledMap_fixedPointFree : FixedPointFree compiledMap
  isGMap_compiledMap : IsGMap G compiledMap
  symm_le_outsideStab : Sym compiledMap ≤ outsideStab G
  readout :
    ∀ σ ∈ Sym compiledMap, ∀ ι : OutsiderIndex (G := G),
      preservesLabel
        ((finiteActiveHittingFamilyOfKActExact (G := G) hK).selectedLabel ι) σ

namespace KActExactCompilerData

variable (d : KActExactCompilerData G)

/-- Route direct exact action data through its canonical finite active hitting
family without changing the readout condition. -/
noncomputable def toFiniteActiveHittingCompilerData :
    FiniteActiveHittingCompilerData G where
  family := finiteActiveHittingFamilyOfKActExact (G := G) d.hK
  compiledMap := d.compiledMap
  compiledMap_fixedPointFree := d.compiledMap_fixedPointFree
  isGMap_compiledMap := d.isGMap_compiledMap
  symm_le_outsideStab := d.symm_le_outsideStab
  readout := d.readout

/-- The direct endpoint inherits exact symmetry through the canonical family. -/
theorem sym_eq : Sym d.compiledMap = G :=
  d.toFiniteActiveHittingCompilerData.sym_eq

/-- The direct endpoint inherits fixed-point-free representability through the
canonical family endpoint. -/
theorem fpfRepresentable (d : KActExactCompilerData G) : FPFRepresentable G :=
  FiniteActiveHittingCompilerData.fpfRepresentable d.toFiniteActiveHittingCompilerData

end KActExactCompilerData

end PermGroupBoolean.Q2fpf

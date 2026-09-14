import PermGroupBoolean.Q2nono.DanusSemanticGuard

/-!
# Corrected imprimitive compiler

This file splits the corrected imprimitive construction into compiler-sized Lean
pieces.  The carrier may be the orbit of a block row (or any invariant family).
Unlike the paper-side moved-to-empty endpoint, the compiled map is the identity
on the carrier.  Its fixed-point set is proved to be exactly that carrier, so the
endpoint is the genuine Lean `NoNoType`.

Exact symmetry is protected by an explicit disjoint control family containing a
surviving equivariance failure for every permutation outside the target group.
-/

open PermGroupBoolean

namespace BooleanQ2

open BoolSeq

variable {n : Nat}

/-- Concrete inputs to the corrected imprimitive compiler.

`carrier` is the family on which identity values are installed.  In the
imprimitive application it is normally an orbit of block rows.  `control` is a
disjoint family on which the old exact FPF table still detects every outsider. -/
structure ImprimitiveCompilerPieces
    (G : Subgroup (Equiv.Perm (Fin n))) where
  base : BoolSeq n → BoolSeq n
  carrier : Set (BoolSeq n)
  control : Set (BoolSeq n)
  base_exact : Sym base = G
  base_fpf : FixedPointFree base
  carrier_nonempty : carrier.Nonempty
  control_disjoint : Disjoint control carrier
  carrier_invariant : ∀ σ ∈ G, ∀ x,
    x ∈ carrier ↔ x.rightAct σ ∈ carrier
  carrier_moved : ∀ x ∈ carrier, ∃ σ : Equiv.Perm (Fin n),
    σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
  control_breaks_outside : BreaksOutside G base control

/-- The total Boolean map produced by the compiler. -/
noncomputable def ImprimitiveCompilerPieces.compiled
    {G : Subgroup (Equiv.Perm (Fin n))}
    (P : ImprimitiveCompilerPieces G) : BoolSeq n → BoolSeq n :=
  insertIdentityOn P.carrier P.base

@[simp] theorem ImprimitiveCompilerPieces.compiled_on_carrier
    {G : Subgroup (Equiv.Perm (Fin n))}
    (P : ImprimitiveCompilerPieces G) {x : BoolSeq n}
    (hx : x ∈ P.carrier) : P.compiled x = x := by
  simp [ImprimitiveCompilerPieces.compiled, insertIdentityOn, hx]

@[simp] theorem ImprimitiveCompilerPieces.compiled_off_carrier
    {G : Subgroup (Equiv.Perm (Fin n))}
    (P : ImprimitiveCompilerPieces G) {x : BoolSeq n}
    (hx : x ∉ P.carrier) : P.compiled x = P.base x := by
  simp [ImprimitiveCompilerPieces.compiled, insertIdentityOn, hx]

/-- Every target-group element remains a symmetry after identity insertion. -/
theorem ImprimitiveCompilerPieces.le_sym_compiled
    {G : Subgroup (Equiv.Perm (Fin n))}
    (P : ImprimitiveCompilerPieces G) : G ≤ Sym P.compiled := by
  intro σ hσ x
  by_cases hx : x ∈ P.carrier
  · have hxσ : x.rightAct σ ∈ P.carrier :=
      (P.carrier_invariant σ hσ x).mp hx
    rw [P.compiled_on_carrier hxσ, P.compiled_on_carrier hx]
  · have hxσ : x.rightAct σ ∉ P.carrier := by
      intro hxσ
      exact hx ((P.carrier_invariant σ hσ x).mpr hxσ)
    rw [P.compiled_off_carrier hxσ, P.compiled_off_carrier hx]
    have hbase : σ ∈ Sym P.base := by rw [P.base_exact]; exact hσ
    exact hbase x

/-- A symmetry of the compiled map cannot be an outsider: its control breaker
survives because the control and carrier families are disjoint. -/
theorem ImprimitiveCompilerPieces.sym_compiled_le
    {G : Subgroup (Equiv.Perm (Fin n))}
    (P : ImprimitiveCompilerPieces G) : Sym P.compiled ≤ G := by
  intro σ hσ
  by_contra hnot
  obtain ⟨x, hxC, hxσC, hbreak⟩ := P.control_breaks_outside σ hnot
  have hxO : x ∉ P.carrier :=
    fun hx => Set.disjoint_left.1 P.control_disjoint hxC hx
  have hxσO : x.rightAct σ ∉ P.carrier :=
    fun hx => Set.disjoint_left.1 P.control_disjoint hxσC hx
  have hcov := hσ x
  rw [P.compiled_off_carrier hxσO, P.compiled_off_carrier hxO] at hcov
  exact hbreak hcov

/-- The compiler preserves exact symmetry, not merely target equivariance. -/
theorem ImprimitiveCompilerPieces.sym_compiled
    {G : Subgroup (Equiv.Perm (Fin n))}
    (P : ImprimitiveCompilerPieces G) : Sym P.compiled = G :=
  le_antisymm P.sym_compiled_le P.le_sym_compiled

/-- The fixed-point set of the compiled map is exactly the inserted carrier.
This is the key correction over a moved-to-empty construction. -/
theorem ImprimitiveCompilerPieces.fixed_iff_mem_carrier
    {G : Subgroup (Equiv.Perm (Fin n))}
    (P : ImprimitiveCompilerPieces G) (x : BoolSeq n) :
    P.compiled x = x ↔ x ∈ P.carrier := by
  constructor
  · intro hfix
    by_contra hx
    apply P.base_fpf x
    simpa [P.compiled_off_carrier hx] using hfix
  · exact P.compiled_on_carrier

/-- The corrected compiler returns a genuine witness-level `NoNoType`: it has a
fixed point, and every one of its fixed points is moved by a nonidentity symmetry
of the same compiled map. -/
theorem ImprimitiveCompilerPieces.noNoType_compiled
    {G : Subgroup (Equiv.Perm (Fin n))}
    (P : ImprimitiveCompilerPieces G) : NoNoType P.compiled := by
  constructor
  · obtain ⟨x, hx⟩ := P.carrier_nonempty
    exact ⟨x, P.compiled_on_carrier hx⟩
  · intro x hfix
    have hx : x ∈ P.carrier := (P.fixed_iff_mem_carrier x).mp hfix
    obtain ⟨σ, hσG, hσne, hxmove⟩ := P.carrier_moved x hx
    refine ⟨σ, ?_, hσne, hxmove⟩
    rw [P.sym_compiled]
    exact hσG

/-- Group-level endpoint of the corrected imprimitive compiler. -/
theorem ImprimitiveCompilerPieces.compile
    {G : Subgroup (Equiv.Perm (Fin n))}
    (P : ImprimitiveCompilerPieces G) : NoNoRepresentable G :=
  ⟨P.compiled, P.sym_compiled, P.noNoType_compiled⟩

/-- The usual block-orbit front end.  A single moved block row generates the
invariant carrier and conjugation supplies motion at every carrier row. -/
noncomputable def imprimitivePiecesOfMovedOrbit
    (G : Subgroup (Equiv.Perm (Fin n)))
    (base : BoolSeq n → BoolSeq n) (blockRow : BoolSeq n)
    (ρ : Equiv.Perm (Fin n)) (control : Set (BoolSeq n))
    (hρG : ρ ∈ G) (hρmove : blockRow.rightAct ρ ≠ blockRow)
    (hbaseExact : Sym base = G) (hbaseFPF : FixedPointFree base)
    (hdisjoint : Disjoint control (rowOrbit G blockRow))
    (hbreak : BreaksOutside G base control) :
    ImprimitiveCompilerPieces G where
  base := base
  carrier := rowOrbit G blockRow
  control := control
  base_exact := hbaseExact
  base_fpf := hbaseFPF
  carrier_nonempty := ⟨blockRow, mem_rowOrbit_self G blockRow⟩
  control_disjoint := hdisjoint
  carrier_invariant := rowOrbit_invariant G blockRow
  carrier_moved := rowOrbit_moved G blockRow ρ hρG hρmove
  control_breaks_outside := hbreak

/-- End-to-end block-orbit compiler, exposing precisely the old-table control
obligation and returning the real Lean `NoNoRepresentable` conclusion. -/
theorem noNoRepresentable_of_imprimitive_orbit_pieces
    (G : Subgroup (Equiv.Perm (Fin n)))
    (base : BoolSeq n → BoolSeq n) (blockRow : BoolSeq n)
    (ρ : Equiv.Perm (Fin n)) (control : Set (BoolSeq n))
    (hρG : ρ ∈ G) (hρmove : blockRow.rightAct ρ ≠ blockRow)
    (hbaseExact : Sym base = G) (hbaseFPF : FixedPointFree base)
    (hdisjoint : Disjoint control (rowOrbit G blockRow))
    (hbreak : BreaksOutside G base control) :
    NoNoRepresentable G :=
  (imprimitivePiecesOfMovedOrbit G base blockRow ρ control hρG hρmove
    hbaseExact hbaseFPF hdisjoint hbreak).compile

end BooleanQ2

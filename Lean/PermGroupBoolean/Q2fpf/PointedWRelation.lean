import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import PermGroupBoolean.Q2fpf.StrictPointedRelationCompiler

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- A literal strict pointed edge `(A, i)` with explicit endpoint exclusions:
`A ≠ 0`, `A ≠ 1`, and `i ∉ A` encoded as `A i = false`. -/
structure StrictPointedEdge (n : ℕ) where
  row : BoolSeq n
  point : Fin n
  row_ne_zero : row ≠ BoolSeq.zero
  row_ne_one : row ≠ BoolSeq.one
  point_not_mem : row point = false

namespace StrictPointedEdge

@[ext] theorem ext {e₁ e₂ : StrictPointedEdge n}
    (hrow : e₁.row = e₂.row) (hpoint : e₁.point = e₂.point) :
    e₁ = e₂ := by
  cases e₁
  cases e₂
  cases hrow
  cases hpoint
  simp

instance : MulAction (Equiv.Perm (Fin n)) (StrictPointedEdge n) where
  smul σ e :=
    { row := e.row.rightAct σ⁻¹
      point := σ e.point
      row_ne_zero := by
        intro h0
        exact e.row_ne_zero ((rightAct_eq_zero_iff e.row σ⁻¹).1 h0)
      row_ne_one := by
        intro h1
        exact e.row_ne_one ((rightAct_eq_one_iff e.row σ⁻¹).1 h1)
      point_not_mem := by
        simpa [BoolSeq.rightAct] using e.point_not_mem }
  one_smul e := by
    apply StrictPointedEdge.ext
    · change e.row.rightAct (1 : Equiv.Perm (Fin n))⁻¹ = e.row
      simp
    · change (1 : Equiv.Perm (Fin n)) e.point = e.point
      simp
  mul_smul σ τ e := by
    apply StrictPointedEdge.ext
    · change e.row.rightAct (σ * τ)⁻¹ = (e.row.rightAct τ⁻¹).rightAct σ⁻¹
      simp [BoolSeq.rightAct_mul]
    · change (σ * τ) e.point = σ (τ e.point)
      rfl

@[simp] theorem row_smul (σ : Equiv.Perm (Fin n)) (e : StrictPointedEdge n) :
    (σ • e).row = e.row.rightAct σ⁻¹ :=
  rfl

@[simp] theorem point_smul (σ : Equiv.Perm (Fin n)) (e : StrictPointedEdge n) :
    (σ • e).point = σ e.point :=
  rfl

@[simp] theorem row_smul_apply
    (σ : Equiv.Perm (Fin n)) (e : StrictPointedEdge n) (j : Fin n) :
    (σ • e).row j = e.row (σ⁻¹ j) :=
  rfl

@[simp] theorem point_not_mem_smul
    (σ : Equiv.Perm (Fin n)) (e : StrictPointedEdge n) :
    (σ • e).row (σ e.point) = false := by
  simpa using (σ • e).point_not_mem

end StrictPointedEdge

/-- A strict pointed relation is a literal edge set in `(A, i)` form. -/
abbrev StrictPointedRelation (n : ℕ) := Set (StrictPointedEdge n)

/-- Concrete `G`-orbit of a pointed edge. -/
def strictPointedEdgeOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (e : StrictPointedEdge n) :
    Set (StrictPointedEdge n) :=
  MulAction.orbit G e

@[simp] theorem mem_strictPointedEdgeOrbit_iff
    (G : Subgroup (Equiv.Perm (Fin n)))
    (e₀ e : StrictPointedEdge n) :
    e ∈ strictPointedEdgeOrbit G e₀ ↔ ∃ σ : G, σ • e₀ = e := by
  simpa [strictPointedEdgeOrbit] using
    (MulAction.mem_orbit_iff : e ∈ MulAction.orbit G e₀ ↔ ∃ σ : G, σ • e₀ = e)

/-- Setoid induced by concrete pointed-edge `G`-orbit equivalence. -/
def strictPointedEdgeOrbitSetoid
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Setoid (StrictPointedEdge n) where
  r e₁ e₂ := ∃ σ : G, σ • e₁ = e₂
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro e
      exact ⟨1, by simp⟩
    · intro e₁ e₂ h
      rcases h with ⟨σ, hσ⟩
      refine ⟨σ⁻¹, ?_⟩
      have hσ' := congrArg (fun t => (σ⁻¹ : G) • t) hσ
      simpa [smul_smul] using hσ'.symm
    · intro e₁ e₂ e₃ h12 h23
      rcases h12 with ⟨σ, hσ⟩
      rcases h23 with ⟨τ, hτ⟩
      refine ⟨τ * σ, ?_⟩
      calc
        (τ * σ) • e₁ = τ • (σ • e₁) := by simp [mul_smul]
        _ = τ • e₂ := by rw [hσ]
        _ = e₃ := hτ

/-- Finite quotient of pointed edges by concrete `G`-orbits. -/
abbrev StrictPointedEdgeOrbitQuotient
    (G : Subgroup (Equiv.Perm (Fin n))) :=
  Quotient (strictPointedEdgeOrbitSetoid (n := n) G)

instance strictPointedEdge_finite : Finite (StrictPointedEdge n) := by
  refine Finite.of_injective (fun e : StrictPointedEdge n => (e.row, e.point)) ?_
  intro e₁ e₂ h
  exact StrictPointedEdge.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance strictPointedEdge_fintype : Fintype (StrictPointedEdge n) := by
  classical
  exact Fintype.ofFinite _

instance strictPointedEdgeOrbitQuotient_finite
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Finite (StrictPointedEdgeOrbitQuotient (n := n) G) := by
  infer_instance

noncomputable instance strictPointedEdgeOrbitQuotient_fintype
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (StrictPointedEdgeOrbitQuotient (n := n) G) := by
  classical
  exact Fintype.ofFinite _

/-- Orbit-count interface: number of concrete pointed-edge `G`-orbits
(equivalence classes of the orbit quotient). -/
noncomputable def strictPointedEdgeOrbitCount
    (G : Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  Fintype.card (StrictPointedEdgeOrbitQuotient (n := n) G)

/-- `G`-invariance of a strict pointed relation under the literal edge action. -/
def IsInvariantStrictPointedRelation
    (G : Subgroup (Equiv.Perm (Fin n))) (R : StrictPointedRelation n) : Prop :=
  ∀ σ ∈ G, ∀ e : StrictPointedEdge n, e ∈ R ↔ (σ • e) ∈ R

/-- Row selector induced by a strict pointed relation:
the bit at `(A, i)` is `true` exactly when the literal edge is legal and lies in `R`. -/
noncomputable def rowOfStrictPointedRelation (R : StrictPointedRelation n) :
    BoolSeq n → BoolSeq n := by
  classical
  intro A i
  by_cases hA0 : A = BoolSeq.zero
  · exact false
  · by_cases hA1 : A = BoolSeq.one
    · exact false
    · by_cases hAi : A i = false
      · exact decide ((⟨A, i, hA0, hA1, hAi⟩ : StrictPointedEdge n) ∈ R)
      · exact false

theorem rowOfStrictPointedRelation_apply_eq_true_iff
    (R : StrictPointedRelation n)
    {A : BoolSeq n} {i : Fin n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one) (hAi : A i = false) :
    rowOfStrictPointedRelation R A i = true ↔
      ((⟨A, i, hA0, hA1, hAi⟩ : StrictPointedEdge n) ∈ R) := by
  classical
  simp [rowOfStrictPointedRelation, hA0, hA1, hAi]

theorem rowOfStrictPointedRelation_apply_edge_eq_true_iff
    (R : StrictPointedRelation n)
    (e : StrictPointedEdge n) :
    rowOfStrictPointedRelation R e.row e.point = true ↔ e ∈ R := by
  classical
  simpa using rowOfStrictPointedRelation_apply_eq_true_iff
    (R := R) e.row_ne_zero e.row_ne_one e.point_not_mem

theorem isStrictPointedRowMap_rowOfStrictPointedRelation
    (R : StrictPointedRelation n) :
    IsStrictPointedRowMap (rowOfStrictPointedRelation R) := by
  refine ⟨?_, ?_⟩
  · funext i
    simp [rowOfStrictPointedRelation, BoolSeq.zero]
  · intro x p hx
    by_cases hx0 : x = BoolSeq.zero
    · simp [rowOfStrictPointedRelation, hx0] at hx
    by_cases hx1 : x = BoolSeq.one
    · simp [rowOfStrictPointedRelation, hx1] at hx
    by_cases hxp : x p = false
    · exact hxp
    · simp [rowOfStrictPointedRelation, hx0, hx1, hxp] at hx

theorem rowOfStrictPointedRelation_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R : StrictPointedRelation n}
    (hR : IsInvariantStrictPointedRelation G R) :
    IsGMap G (rowOfStrictPointedRelation R) := by
  classical
  intro σ hσ x
  funext i
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simp [rowOfStrictPointedRelation, BoolSeq.rightAct]
  by_cases hx1 : x = BoolSeq.one
  · subst hx1
    simp [rowOfStrictPointedRelation, BoolSeq.rightAct]
  by_cases hxi : x (σ i) = false
  · have hxσ0 : x.rightAct σ ≠ BoolSeq.zero := by
      intro h0
      exact hx0 ((rightAct_eq_zero_iff x σ).1 h0)
    have hxσ1 : x.rightAct σ ≠ BoolSeq.one := by
      intro h1
      exact hx1 ((rightAct_eq_one_iff x σ).1 h1)
    have hxi' : (x.rightAct σ) i = false := by
      simpa [BoolSeq.rightAct] using hxi
    let e : StrictPointedEdge n := ⟨x, σ i, hx0, hx1, hxi⟩
    let eσ : StrictPointedEdge n := ⟨x.rightAct σ, i, hxσ0, hxσ1, hxi'⟩
    have heσ : eσ = σ⁻¹ • e := by
      ext <;> simp [e, eσ, BoolSeq.rightAct]
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    have hmem : eσ ∈ R ↔ e ∈ R := by
      calc
        eσ ∈ R ↔ (σ⁻¹ • e) ∈ R := by simpa [heσ]
        _ ↔ e ∈ R := (hR σ⁻¹ hσinv e).symm
    by_cases he : e ∈ R
    · have heσ : eσ ∈ R := hmem.mpr he
      simp [rowOfStrictPointedRelation, BoolSeq.rightAct, hx0, hx1, hxσ0, hxσ1,
        hxi, e, eσ, he, heσ]
    · have heσ : eσ ∉ R := by
        intro heσ
        exact he (hmem.mp heσ)
      simp [rowOfStrictPointedRelation, BoolSeq.rightAct, hx0, hx1, hxσ0, hxσ1,
        hxi, e, eσ, he, heσ]
  · simp [rowOfStrictPointedRelation, BoolSeq.rightAct, hx0, hx1, hxi]

instance : MulAction (Equiv.Perm (Fin n)) (StrictPointedRelation n) where
  smul σ R := {e | (σ⁻¹ • e) ∈ R}
  one_smul R := by
    ext e
    constructor <;> intro h <;> simpa using h
  mul_smul σ τ R := by
    ext e
    constructor <;> intro h <;> simpa [mul_smul] using h

@[simp] theorem mem_smul_strictPointedRelation_iff
    (σ : Equiv.Perm (Fin n)) (R : StrictPointedRelation n) (e : StrictPointedEdge n) :
    e ∈ σ • R ↔ (σ⁻¹ • e) ∈ R :=
  Iff.rfl

/-- The true stabilizer of a strict pointed relation: `MulAction.stabilizer` on
literal edge sets. -/
abbrev strictPointedRelationStabilizer
    (R : StrictPointedRelation n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  MulAction.stabilizer (Equiv.Perm (Fin n)) R

theorem mem_strictPointedRelationStabilizer_iff
    (R : StrictPointedRelation n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ strictPointedRelationStabilizer R ↔
      ∀ e : StrictPointedEdge n, e ∈ R ↔ (σ • e) ∈ R := by
  constructor
  · intro hσ e
    have hσinv : σ⁻¹ ∈ strictPointedRelationStabilizer R :=
      (strictPointedRelationStabilizer R).inv_mem hσ
    have hσinvSet : σ⁻¹ • R = R := (MulAction.mem_stabilizer_iff.mp hσinv)
    have hiff : e ∈ R ↔ e ∈ σ⁻¹ • R := by simpa [hσinvSet]
    simpa [mem_smul_strictPointedRelation_iff] using hiff
  · intro hInv
    rw [MulAction.mem_stabilizer_iff]
    ext e
    have hiff := hInv (σ⁻¹ • e)
    simpa [mem_smul_strictPointedRelation_iff, smul_smul] using hiff

theorem invariant_of_le_strictPointedRelationStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R : StrictPointedRelation n}
    (hG : G ≤ strictPointedRelationStabilizer R) :
    IsInvariantStrictPointedRelation G R := by
  intro σ hσ e
  exact (mem_strictPointedRelationStabilizer_iff R σ).1 (hG hσ) e

theorem strictPointedRelationStabilizer_le_Sym_rowOfStrictPointedRelation
    (R : StrictPointedRelation n) :
    strictPointedRelationStabilizer R ≤ Sym (rowOfStrictPointedRelation R) := by
  have hInv :
      IsInvariantStrictPointedRelation
        (strictPointedRelationStabilizer R) R :=
    invariant_of_le_strictPointedRelationStabilizer (R := R) (le_rfl)
  exact IsGMap.le_Sym (rowOfStrictPointedRelation_isGMap hInv)

theorem Sym_rowOfStrictPointedRelation_le_strictPointedRelationStabilizer
    (R : StrictPointedRelation n) :
    Sym (rowOfStrictPointedRelation R) ≤ strictPointedRelationStabilizer R := by
  intro σ hσ
  refine (mem_strictPointedRelationStabilizer_iff R σ).2 ?_
  intro e
  have hσinv : σ⁻¹ ∈ Sym (rowOfStrictPointedRelation R) :=
    (Sym (rowOfStrictPointedRelation R)).inv_mem hσ
  have hEval :
      rowOfStrictPointedRelation R (e.row.rightAct σ⁻¹) (σ e.point) =
        (rowOfStrictPointedRelation R e.row).rightAct σ⁻¹ (σ e.point) :=
    congrFun (hσinv e.row) (σ e.point)
  have hRow :
      rowOfStrictPointedRelation R (σ • e).row (σ • e).point =
        rowOfStrictPointedRelation R e.row e.point := by
    simpa [BoolSeq.rightAct] using hEval
  constructor
  · intro he
    have hRight : rowOfStrictPointedRelation R e.row e.point = true :=
      (rowOfStrictPointedRelation_apply_edge_eq_true_iff (R := R) e).2 he
    have hLeft : rowOfStrictPointedRelation R (σ • e).row (σ • e).point = true := by
      rwa [hRow]
    exact (rowOfStrictPointedRelation_apply_edge_eq_true_iff (R := R) (σ • e)).1 hLeft
  · intro heσ
    have hLeft : rowOfStrictPointedRelation R (σ • e).row (σ • e).point = true :=
      (rowOfStrictPointedRelation_apply_edge_eq_true_iff (R := R) (σ • e)).2 heσ
    have hRight : rowOfStrictPointedRelation R e.row e.point = true := by
      rwa [← hRow]
    exact (rowOfStrictPointedRelation_apply_edge_eq_true_iff (R := R) e).1 hRight

theorem strictPointedRelationStabilizer_eq_Sym_rowOfStrictPointedRelation
    (R : StrictPointedRelation n) :
    strictPointedRelationStabilizer R = Sym (rowOfStrictPointedRelation R) := by
  exact le_antisymm
    (strictPointedRelationStabilizer_le_Sym_rowOfStrictPointedRelation R)
    (Sym_rowOfStrictPointedRelation_le_strictPointedRelationStabilizer R)

theorem Sym_rowOfStrictPointedRelation_eq_of_stabilizer_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R : StrictPointedRelation n}
    (hStab : strictPointedRelationStabilizer R = G) :
    Sym (rowOfStrictPointedRelation R) = G := by
  calc
    Sym (rowOfStrictPointedRelation R)
        = strictPointedRelationStabilizer R := by
            symm
            exact strictPointedRelationStabilizer_eq_Sym_rowOfStrictPointedRelation R
    _ = G := hStab

/-- Exact pointed-relation endpoint: if a literal strict pointed relation has
exact stabilizer `G`, then `G` is FPF-representable via selector row-map plus
the existing strict compiler. -/
theorem fpfRepresentable_of_exactStrictPointedRelation [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R : StrictPointedRelation n}
    (hStab : strictPointedRelationStabilizer R = G) :
    FPFRepresentable G := by
  let Z : BoolSeq n → BoolSeq n := rowOfStrictPointedRelation R
  have hZstrict : IsStrictPointedRowMap Z :=
    isStrictPointedRowMap_rowOfStrictPointedRelation R
  have hSym : Sym Z = G := by
    simpa [Z] using
      (Sym_rowOfStrictPointedRelation_eq_of_stabilizer_eq
        (R := R) hStab)
  exact strictPointedRelationCompiler_fpfRepresentable_of_symm_eq hZstrict hSym

/-! ## Pointed W-closure via strict pointed-edge orbits -/

/-- A permutation preserves strict pointed `G`-orbits when it preserves every
orbit class of the strict pointed-edge action setwise. -/
def preservesStrictPointedOrbits
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ e₀ e : StrictPointedEdge n,
    e ∈ strictPointedEdgeOrbit G e₀ ↔ (σ • e) ∈ strictPointedEdgeOrbit G e₀

theorem preservesStrictPointedOrbits_of_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    preservesStrictPointedOrbits G σ := by
  intro e₀ e
  constructor
  · intro he
    rcases (mem_strictPointedEdgeOrbit_iff (G := G) (e₀ := e₀) (e := e)).1 he with
      ⟨τ, hτ⟩
    refine (mem_strictPointedEdgeOrbit_iff (G := G) (e₀ := e₀) (e := σ • e)).2 ?_
    refine ⟨⟨σ * (τ : Equiv.Perm (Fin n)), G.mul_mem hσ τ.property⟩, ?_⟩
    change (σ * (τ : Equiv.Perm (Fin n))) • e₀ = σ • e
    simpa [mul_smul] using congrArg (fun t => σ • t) hτ
  · intro heσ
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    rcases (mem_strictPointedEdgeOrbit_iff (G := G) (e₀ := e₀) (e := σ • e)).1 heσ with
      ⟨τ, hτ⟩
    refine (mem_strictPointedEdgeOrbit_iff (G := G) (e₀ := e₀) (e := e)).2 ?_
    refine ⟨⟨σ⁻¹ * (τ : Equiv.Perm (Fin n)), G.mul_mem hσinv τ.property⟩, ?_⟩
    have hτ' : σ⁻¹ • (τ • e₀) = σ⁻¹ • (σ • e) :=
      congrArg (fun t => σ⁻¹ • t) hτ
    simpa [mul_smul, smul_smul] using hτ'

/-- Subgroup of permutations preserving all strict pointed `G`-orbit classes. -/
def strictPointedOrbitClosure
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | preservesStrictPointedOrbits G σ}
  one_mem' := by
    intro e₀ e
    simpa using (Iff.rfl : e ∈ strictPointedEdgeOrbit G e₀ ↔ e ∈ strictPointedEdgeOrbit G e₀)
  mul_mem' := by
    intro σ τ hσ hτ e₀ e
    calc
      e ∈ strictPointedEdgeOrbit G e₀
          ↔ (τ • e) ∈ strictPointedEdgeOrbit G e₀ := hτ e₀ e
      _ ↔ (σ • (τ • e)) ∈ strictPointedEdgeOrbit G e₀ := hσ e₀ (τ • e)
      _ ↔ ((σ * τ) • e) ∈ strictPointedEdgeOrbit G e₀ := by
            simp [mul_smul]
  inv_mem' := by
    intro σ hσ e₀ e
    constructor
    · intro he
      have hImg : σ • (σ⁻¹ • e) ∈ strictPointedEdgeOrbit G e₀ := by
        simpa [smul_smul] using he
      exact (hσ e₀ (σ⁻¹ • e)).2 hImg
    · intro heInv
      have hImg : σ • (σ⁻¹ • e) ∈ strictPointedEdgeOrbit G e₀ :=
        (hσ e₀ (σ⁻¹ • e)).1 heInv
      simpa [smul_smul] using hImg

theorem le_strictPointedOrbitClosure
    (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≤ strictPointedOrbitClosure G := by
  intro σ hσ
  exact preservesStrictPointedOrbits_of_mem (G := G) hσ

/-- Pointed W-closure: permutations preserving every strict pointed-edge
`G`-orbit setwise. -/
abbrev pointedWClosure
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) :=
  strictPointedOrbitClosure G

theorem le_pointedWClosure
    (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≤ pointedWClosure G := by
  intro σ hσ
  exact le_strictPointedOrbitClosure G hσ

private theorem zero_mem_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.zero : BoolSeq n) ∈ fullyFixed G := by
  intro τ hτ
  simpa [BoolSeq.zero, BoolSeq.rightAct]

private theorem one_mem_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.one : BoolSeq n) ∈ fullyFixed G := by
  intro τ hτ
  simpa [BoolSeq.one, BoolSeq.rightAct]

private theorem exists_false_coordinate_of_ne_one
    {x : BoolSeq n} (hx1 : x ≠ BoolSeq.one) :
    ∃ i : Fin n, x i = false := by
  by_contra hNo
  apply hx1
  funext i
  cases hxi : x i with
  | false =>
      exact False.elim (hNo ⟨i, hxi⟩)
  | true =>
      rfl

private theorem exists_group_row_match_and_point_of_mem_pointedWClosure
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ pointedWClosure G)
    {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (i : Fin n) (hxσi : x (σ i) = false) :
    ∃ g : G,
      x.rightAct σ = x.rightAct (g : Equiv.Perm (Fin n)) ∧
      (g : Equiv.Perm (Fin n)) i = σ i := by
  let p : Fin n := σ i
  let e : StrictPointedEdge n := ⟨x, p, hx0, hx1, hxσi⟩
  have hSelf : e ∈ strictPointedEdgeOrbit G e := by
    exact (mem_strictPointedEdgeOrbit_iff (G := G) (e₀ := e) (e := e)).2 ⟨1, by simp⟩
  have hInvMem : (σ⁻¹ • e) ∈ strictPointedEdgeOrbit G e :=
    (hσ e (σ⁻¹ • e)).2 (by simpa [smul_smul] using hSelf)
  rcases (mem_strictPointedEdgeOrbit_iff (G := G) (e₀ := e) (e := σ⁻¹ • e)).1 hInvMem with
    ⟨h, hh⟩
  let g : G := h⁻¹
  have hRow' : x.rightAct (g : Equiv.Perm (Fin n)) = x.rightAct σ := by
    simpa [e, p, g] using congrArg StrictPointedEdge.row hh
  have hPoint : ((h : G) : Equiv.Perm (Fin n)) p = i := by
    simpa [e, p] using congrArg StrictPointedEdge.point hh
  have hgi_p : (g : Equiv.Perm (Fin n)) i = p := by
    have hInv := congrArg (fun j => (((h : G) : Equiv.Perm (Fin n))⁻¹ j)) hPoint
    simpa [g] using hInv.symm
  refine ⟨g, hRow'.symm, ?_⟩
  simpa [p] using hgi_p

private theorem exists_group_row_match_of_mem_pointedWClosure
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ pointedWClosure G)
    {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    {p : Fin n} (hxp : x p = false) :
    ∃ g : G, x.rightAct σ = x.rightAct (g : Equiv.Perm (Fin n)) := by
  let i : Fin n := σ⁻¹ p
  have hxσi : x (σ i) = false := by
    simpa [i] using hxp
  rcases exists_group_row_match_and_point_of_mem_pointedWClosure
      (G := G) (σ := σ) hσ hx0 hx1 i hxσi with ⟨g, hRow, hPoint⟩
  exact ⟨g, hRow⟩

private theorem rightAct_eq_of_complement_rightAct_eq
    {x : BoolSeq n}
    {σ τ : Equiv.Perm (Fin n)}
    (h : x.complement.rightAct σ = x.complement.rightAct τ) :
    x.rightAct σ = x.rightAct τ := by
  have hComp := congrArg BoolSeq.complement h
  simpa [complement_rightAct] using hComp

private theorem exists_group_row_match_and_point_any_of_mem_pointedWClosure
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ pointedWClosure G)
    {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (i : Fin n) :
    ∃ g : G,
      x.rightAct σ = x.rightAct (g : Equiv.Perm (Fin n)) ∧
      (g : Equiv.Perm (Fin n)) i = σ i := by
  by_cases hxσi : x (σ i) = false
  · exact exists_group_row_match_and_point_of_mem_pointedWClosure
      (G := G) (σ := σ) hσ hx0 hx1 i hxσi
  · have hxσi_true : x (σ i) = true := by
      cases hxi : x (σ i) with
      | false => exact False.elim (hxσi hxi)
      | true => rfl
    have hxcσi : x.complement (σ i) = false := by
      simp [BoolSeq.complement, hxσi_true]
    have hxc0 : x.complement ≠ BoolSeq.zero := by
      intro hxc0eq
      exact hx1 ((complement_eq_zero_iff x).1 hxc0eq)
    have hxc1 : x.complement ≠ BoolSeq.one := by
      intro hxc1eq
      have h : x = BoolSeq.zero := by
        simpa [BoolSeq.complement] using congrArg BoolSeq.complement hxc1eq
      exact hx0 h
    rcases exists_group_row_match_and_point_of_mem_pointedWClosure
      (G := G) (σ := σ) hσ hxc0 hxc1 i hxcσi with ⟨g, hxcRow, hgi⟩
    have hRow : x.rightAct σ = x.rightAct (g : Equiv.Perm (Fin n)) :=
      rightAct_eq_of_complement_rightAct_eq hxcRow
    exact ⟨g, hRow, hgi⟩

theorem mem_outsideStab_of_mem_pointedWClosure
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ pointedWClosure G) :
    σ ∈ outsideStab G := by
  intro x hxF
  by_cases hx0 : x = BoolSeq.zero
  · simpa [hx0] using (zero_rightAct σ)
  by_cases hx1 : x = BoolSeq.one
  · simpa [hx1] using (one_rightAct σ)
  rcases exists_false_coordinate_of_ne_one hx1 with ⟨p, hp⟩
  rcases exists_group_row_match_of_mem_pointedWClosure
      (G := G) (σ := σ) hσ hx0 hx1 hp with ⟨g, hRow⟩
  have hFixg : x.rightAct (g : Equiv.Perm (Fin n)) = x := hxF g g.property
  exact hRow.trans hFixg

theorem preservesLabel_of_mem_pointedWClosure
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ pointedWClosure G)
    (α : ActiveFPFLabel G) :
    preservesLabel α σ := by
  refine ⟨?_, ?_⟩
  · intro x hxSource
    have hxOut : x ∉ fullyFixed G := α.source_outside hxSource
    have hx0 : x ≠ BoolSeq.zero := by
      intro hx
      exact hxOut (hx ▸ zero_mem_fullyFixed G)
    have hx1 : x ≠ BoolSeq.one := by
      intro hx
      exact hxOut (hx ▸ one_mem_fullyFixed G)
    rcases exists_false_coordinate_of_ne_one hx1 with ⟨p, hp⟩
    rcases exists_group_row_match_of_mem_pointedWClosure
        (G := G) (σ := σ) hσ hx0 hx1 hp with ⟨g, hRow⟩
    have hxg : x.rightAct (g : Equiv.Perm (Fin n)) ∈ α.source :=
      α.source_invariant x hxSource g g.property
    simpa [hRow] using hxg
  · intro x hxSource
    funext i
    have hxOut : x ∉ fullyFixed G := α.source_outside hxSource
    have hx0 : x ≠ BoolSeq.zero := by
      intro hx
      exact hxOut (hx ▸ zero_mem_fullyFixed G)
    have hx1 : x ≠ BoolSeq.one := by
      intro hx
      exact hxOut (hx ▸ one_mem_fullyFixed G)
    rcases exists_group_row_match_and_point_any_of_mem_pointedWClosure
        (G := G) (σ := σ) hσ hx0 hx1 i with ⟨g, hRow, hgi⟩
    have hEval :
        α.label (x.rightAct σ) = (α.label x).rightAct (g : Equiv.Perm (Fin n)) := by
      calc
        α.label (x.rightAct σ)
            = α.label (x.rightAct (g : Equiv.Perm (Fin n))) := by simpa [hRow]
        _ = (α.label x).rightAct (g : Equiv.Perm (Fin n)) :=
              α.equivariant g g.property x hxSource
    calc
      α.label (x.rightAct σ) i
          = ((α.label x).rightAct (g : Equiv.Perm (Fin n))) i :=
            congrArg (fun y => y i) hEval
      _ = α.label x ((g : Equiv.Perm (Fin n)) i) := rfl
      _ = α.label x (σ i) := by rw [hgi]
      _ = ((α.label x).rightAct σ) i := rfl

theorem pointedWClosure_eq_of_kActExact
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G) :
    pointedWClosure G = G := by
  apply le_antisymm
  · intro σ hσ
    have hσU : σ ∈ outsideStab G := mem_outsideStab_of_mem_pointedWClosure hσ
    exact hK σ hσU (fun α => preservesLabel_of_mem_pointedWClosure hσ α)
  · exact le_pointedWClosure G

end PermGroupBoolean.Q2fpf

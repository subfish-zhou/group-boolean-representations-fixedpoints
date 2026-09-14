import PermGroupBoolean.Q2fpf.Definitions

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The ground orbit relation: `j` lies in the orbit of `i` precisely when
some element of `G` sends `i` to `j`. -/
def groundOrbitRel (G : Subgroup (Equiv.Perm (Fin n))) (i j : Fin n) : Prop :=
  ∃ g : G, (g : Equiv.Perm (Fin n)) i = j

/-- The ground `G`-orbit block containing `i`. -/
def groundOrbitBlock (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    Set (Fin n) :=
  {j | groundOrbitRel G i j}

theorem groundOrbitRel_refl (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    groundOrbitRel G i i :=
  ⟨1, by simp⟩

theorem groundOrbitRel_symm {G : Subgroup (Equiv.Perm (Fin n))} {i j : Fin n}
    (h : groundOrbitRel G i j) : groundOrbitRel G j i := by
  rcases h with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  rw [← hg]
  exact Equiv.symm_apply_apply _ _

theorem groundOrbitRel_trans {G : Subgroup (Equiv.Perm (Fin n))}
    {i j k : Fin n} (hij : groundOrbitRel G i j)
    (hjk : groundOrbitRel G j k) : groundOrbitRel G i k := by
  rcases hij with ⟨g, hg⟩
  rcases hjk with ⟨h, hh⟩
  refine ⟨h * g, ?_⟩
  change (h : Equiv.Perm (Fin n)) ((g : Equiv.Perm (Fin n)) i) = k
  rw [hg, hh]

/-- A permutation preserves every ground block when it sends each coordinate
to its own `G`-orbit. -/
def preservesGroundOrbitBlocks (G : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, groundOrbitRel G i (σ i)

private theorem groundOrbitRel_apply_iff {G : Subgroup (Equiv.Perm (Fin n))}
    (i j : Fin n) (g : G) :
    groundOrbitRel G i ((g : Equiv.Perm (Fin n)) j) ↔ groundOrbitRel G i j := by
  constructor
  · intro h
    rcases h with ⟨h, hh⟩
    refine ⟨g⁻¹ * h, ?_⟩
    change (g : Equiv.Perm (Fin n))⁻¹ ((h : Equiv.Perm (Fin n)) i) = j
    rw [hh]
    exact Equiv.apply_symm_apply _ _
  · intro h
    rcases h with ⟨h, hh⟩
    refine ⟨g * h, ?_⟩
    change (g : Equiv.Perm (Fin n)) ((h : Equiv.Perm (Fin n)) i) =
      (g : Equiv.Perm (Fin n)) j
    rw [hh]

/-- The characteristic Boolean row of a ground orbit is fixed by `G`. -/
noncomputable def groundOrbitRow (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) : BoolSeq n := by
  classical
  exact fun j => decide (groundOrbitRel G i j)

theorem groundOrbitRow_mem_fullyFixed (G : Subgroup (Equiv.Perm (Fin n)))
    (i : Fin n) : groundOrbitRow G i ∈ fullyFixed G := by
  classical
  intro g hg
  funext j
  change decide (groundOrbitRel G i ((g : Equiv.Perm (Fin n)) j)) =
    decide (groundOrbitRel G i j)
  exact decide_eq_decide.mpr (groundOrbitRel_apply_iff i j ⟨g, hg⟩)

private theorem fullyFixed_eq_of_groundOrbitRel
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n} (hx : x ∈ fullyFixed G)
    {i j : Fin n} (hij : groundOrbitRel G i j) : x i = x j := by
  rcases hij with ⟨g, hg⟩
  have hfixed := hx g g.property
  have happly := congrFun hfixed i
  rw [BoolSeq.rightAct_apply, hg] at happly
  exact happly.symm

/-- `outsideStab G` is exactly the block product of the ground `G`-orbits:
its elements preserve every ground orbit block. -/
theorem mem_outsideStab_iff_preservesGroundOrbitBlocks
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    σ ∈ outsideStab G ↔ preservesGroundOrbitBlocks G σ := by
  classical
  constructor
  · intro hσ i
    have hrow := hσ (groundOrbitRow G i) (groundOrbitRow_mem_fullyFixed G i)
    have happly := congrFun hrow i
    change decide (groundOrbitRel G i (σ i)) =
      decide (groundOrbitRel G i i) at happly
    have hi : groundOrbitRow G i i = true := by
      change decide (groundOrbitRel G i i) = true
      exact decide_eq_true (groundOrbitRel_refl G i)
    change decide (groundOrbitRel G i i) = true at hi
    rw [hi] at happly
    exact of_decide_eq_true happly
  · intro hσ x hx
    funext j
    apply fullyFixed_eq_of_groundOrbitRel hx
    exact groundOrbitRel_symm (hσ j)

end PermGroupBoolean.Q2fpf

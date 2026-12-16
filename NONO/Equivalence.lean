import NONO.FreeRank
import NONO.Antichain
import FPF.Primitive

/-!
# Exact criteria on the original coordinates

All general results below take the published classification DVS explicitly.
The main criteria require no group-specific coloring or FPF hypothesis.
The earlier implications from a given witness are available independently
of the classification.
-/

open scoped Pointwise
open BooleanFixedPointSymmetry PermGroupBoolean

namespace BooleanFixedPointSymmetry
variable {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}

/-- The uniform version uses the passage from exact ordinary to exact FPF
representations. Its converse and the pointwise version are unconditional. -/
theorem nono_iff_of_fpf (toFPF : Representable G → FixedPointFreeRepresentable G) :
    SymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Representable G :=
  ⟨fun h => pointwise_nono_iff.mp (strong_implies_pointwise h),
   fun h => fpf_to_nono h.1 (toFPF h.2)⟩

end BooleanFixedPointSymmetry

namespace FPF
variable {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}

omit [NeZero n] in
theorem closed_of_fpf (h : FixedPointFreeRepresentable G) : Closed G := by
  obtain ⟨f, hf, -⟩ := h
  exact closed_of_representable ⟨f, hf⟩

theorem closed_of_pointwise_nono (h : PointwiseSymmetryBreakingFixedPointRepresentable G) :
    G ≠ ⊥ ∧ Closed G :=
  ⟨(pointwise_nono_iff.mp h).1, closed_of_representable (pointwise_nono_iff.mp h).2⟩

theorem closed_of_nono (h : SymmetryBreakingFixedPointRepresentable G) :
    G ≠ ⊥ ∧ Closed G :=
  closed_of_pointwise_nono (strong_implies_pointwise h)

/-- An exact three-coloring suffices for the strong uniform-mover criterion. -/
theorem criteria_of_coloring (pack : Closed G → Ternary G) :
    (Representable G ↔ Closed G) ∧
    (FixedPointFreeRepresentable G ↔ Closed G) ∧
    (SymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Closed G) := by
  have step (hc : Closed G) : FixedPointFreeRepresentable G := ternary_to_fpf (pack hc)
  have rep : Representable G ↔ Closed G := by
    refine ⟨closed_of_representable, fun hc => ?_⟩
    obtain ⟨f,hf,-⟩ := step hc
    exact ⟨f,hf⟩
  exact ⟨rep, ⟨closed_of_fpf, step⟩,
    (nono_iff_of_fpf (fun h => step (rep.mp h))).trans (and_congr_right fun _ => rep)⟩

/-- All new equivalences and the uniform FPF count, with just the binary
existence implication for the specified group as input. -/
theorem criteria_of_binary (pack : Closed G → Binary G) :
    (Binary G ↔ Closed G) ∧
    (Extensive G ↔ Closed G) ∧
    (Representable G ↔ Closed G) ∧
    (FixedPointFreeRepresentable G ↔ Closed G) ∧
    (SymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Closed G) ∧
    (PointwiseSymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Closed G) ∧
    (∀ k, FreeRank G k ↔ Closed G) ∧
    (Closed G → ManyTables G (3^(n-1))) := by
  have bc : Binary G ↔ Closed G := ⟨Binary.closed, pack⟩
  obtain ⟨rep, fpf, strong⟩ := criteria_of_coloring (fun hc => (pack hc).ternary)
  exact ⟨bc, binary_iff_extensive.symm.trans bc, rep, fpf, strong,
    pointwise_nono_iff.trans (and_congr_right fun _ => rep),
    fun k => ⟨FreeRank.closed, fun hc => (pack hc).freeRank k⟩,
    fun hc => (pack hc).sharp_count⟩

/-- A single exact binary coloring supplies all the constructions. -/
theorem Binary.consequences (b : Binary G) :
    FixedPointFreeRepresentable G ∧
    ManyTables G (3^(n-1)) ∧ (∀ k, FreeRank G k) ∧
    (G ≠ ⊥ → SymmetryBreakingFixedPointRepresentable G) :=
  ⟨b.fpf, b.sharp_count, b.freeRank, fun hg => fpf_to_nono hg b.fpf⟩

/-- This includes regular groups and does not require transitivity. -/
theorem free_point_consequences (a : Fin n) (ha : ∀ g ∈ G, g a = a → g = 1) :
    FixedPointFreeRepresentable G ∧
    ManyTables G (3^(n-1)) ∧ (∀ k, FreeRank G k) ∧
    (G ≠ ⊥ → SymmetryBreakingFixedPointRepresentable G) :=
  (binary_of_free_point a ha).consequences

/-- Fully proved for any given stabilizer of an ordinary set family. -/
theorem family_consequences (R : Set (Set (Fin n)))
    (hR : ∀ σ : Equiv.Perm (Fin n), (∀ S : Set (Fin n), σ • S ∈ R ↔ S ∈ R) ↔ σ ∈ G) :
    FixedPointFreeRepresentable G ∧
    ManyTables G (3^(n-1)) ∧ (∀ k, FreeRank G k) ∧
    (G ≠ ⊥ → SymmetryBreakingFixedPointRepresentable G) :=
  (binary_of_family R hR).consequences

end FPF

namespace FPF
open BooleanFixedPointSymmetry.SetModel MulAction
universe u

section Arbitrary
variable {V : Type u} {G : Subgroup (Equiv.Perm V)}

theorem Ternary.closed (h : Ternary G) : Closed G := by
  obtain ⟨c,hc⟩ := h
  exact closed_of_table (u := encode c) (by ext σ; rw [aut_encode,hc])

theorem ternary_iff_closed [Finite V] (dvs : DVS.{u}) : Ternary G ↔ Closed G :=
  ⟨Ternary.closed,fun hc => (hc.binary dvs).ternary⟩

theorem freeRank_iff_closed [Finite V] [Nonempty V] (dvs : DVS.{u}) (k : ℕ) :
    FreeRank G k ↔ Closed G :=
  ⟨FreeRank.closed,fun hc => (hc.binary dvs).freeRank k⟩

theorem Closed.fixed_antichain [Finite V] [Nonempty V] (dvs : DVS.{u}) (hc : Closed G)
    {F : Set (Set V)} (ha : IsAntichain (· ≤ ·) F) :
    ∃ f : Set V → Set V, (∀ A, f A = A ↔ A ∈ F) ∧
      ∀ σ, σ ∈ Aut f ↔ σ ∈ G ∧ ∀ A, σ • A ∈ F ↔ A ∈ F :=
  (hc.binary dvs).fixed_antichain ha

end Arbitrary

variable {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}

omit [NeZero n] in
/-- The sharp uniform bound on three-colorings, for arbitrary closed groups. -/
theorem three_colors (dvs : DVS.{0}) (hc : Closed G) : ManyColors G (3^n) :=
  (hc.binary dvs).many_colors

theorem representable_iff_closed (dvs : DVS.{0}) : Representable G ↔ Closed G :=
  (criteria_of_coloring (G := G) (ternary_iff_closed dvs).mpr).1

theorem fpf_iff_closed (dvs : DVS.{0}) : FixedPointFreeRepresentable G ↔ Closed G :=
  ⟨closed_of_fpf, fun hc => (hc.binary dvs).fpf⟩

theorem fpf_iff_representable (dvs : DVS.{0}) :
    FixedPointFreeRepresentable G ↔ Representable G :=
  (fpf_iff_closed dvs).trans (representable_iff_closed dvs).symm

theorem fpf_count (dvs : DVS.{0}) (h : Representable G) : ManyTables G (3^(n-1)) :=
  ((closed_of_representable h).binary dvs).sharp_count

/-- Any specified nontrivial state orbit can be the full fixed-point set.
A single group element moves all its points. -/
theorem prescribed_nono (dvs : DVS.{0}) (h : Representable G) (a : Set (Fin n))
    (ha : a ∉ Full G) :
    ∃ f : BoolSeq n → BoolSeq n, Sym f = G ∧ SymmetryBreakingFixedPointType f ∧
      ∀ x, f x = x ↔ stateSetEquiv x ∈ orbit G a :=
  (((closed_of_representable h).binary dvs).freeRank _).nono_orbit a ha

theorem minimum_nono (dvs : DVS.{0}) (h : Representable G) {a : Set (Fin n)}
    (ha : Shortest G a) :
    ∃ f : BoolSeq n → BoolSeq n, Sym f = G ∧ SymmetryBreakingFixedPointType f ∧
      (∀ x, f x = x ↔ stateSetEquiv x ∈ orbit G a) ∧
      Nat.card {x // f x = x} = Nat.card (orbit G a) :=
  shortest_nono ((fpf_iff_representable dvs).mpr h) ha

/-- All the criteria at once, with the sole literature input spelled out. -/
theorem criteria (dvs : DVS.{0}) :
    (Binary G ↔ Closed G) ∧
    (Ternary G ↔ Closed G) ∧
    (Extensive G ↔ Closed G) ∧
    (Representable G ↔ Closed G) ∧
    (FixedPointFreeRepresentable G ↔ Closed G) ∧
    (SymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Closed G) ∧
    (PointwiseSymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Closed G) ∧
    (∀ k, FreeRank G k ↔ Closed G) ∧
    (Closed G → ManyColors G (3^n) ∧ ManyTables G (3^(n-1))) := by
  obtain ⟨b,e,r,f,s,p,k,t⟩ := criteria_of_binary (G := G) (Closed.binary dvs)
  exact ⟨b,ternary_iff_closed dvs,e,r,f,s,p,k,fun h => ⟨three_colors dvs h,t h⟩⟩

end FPF

namespace BooleanFixedPointSymmetry
variable {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}

/-- The uniform mover has the same criterion as the pointwise version. -/
theorem nono_iff (dvs : FPF.DVS.{0}) :
    SymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Representable G :=
  nono_iff_of_fpf (FPF.fpf_iff_representable dvs).mpr

theorem strong_iff_pointwise (dvs : FPF.DVS.{0}) :
    SymmetryBreakingFixedPointRepresentable G ↔
    PointwiseSymmetryBreakingFixedPointRepresentable G :=
  (nono_iff dvs).trans pointwise_nono_iff.symm

end BooleanFixedPointSymmetry

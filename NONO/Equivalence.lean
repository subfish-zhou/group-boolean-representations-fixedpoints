import NONO.FreeRank
import FPF.Point

/-!
# Exact criteria on the original coordinates

The bridge from closure to an exact coloring for every group is proved
in the paper. The statements below keep that input explicit. For a
given binary coloring, none of the constructions need a group-theoretic
hypothesis. The elementary pointwise criterion lives in NONO.Main.
-/

open scoped Pointwise
open BooleanFixedPointSymmetry PermGroupBoolean

namespace BooleanFixedPointSymmetry
variable {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}

/-- The uniform version uses the passage from exact ordinary to exact FPF
representations. Its converse and the pointwise version are unconditional. -/
theorem nono_iff (toFPF : Representable G → FixedPointFreeRepresentable G) :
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
    (nono_iff (fun h => step (rep.mp h))).trans (and_congr_right fun _ => rep)⟩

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

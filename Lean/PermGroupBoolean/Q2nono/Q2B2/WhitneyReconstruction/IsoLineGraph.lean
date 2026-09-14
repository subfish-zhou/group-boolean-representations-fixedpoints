/-
Copyright (c) 2026 PermGroupBoolean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Forward functoriality for line graphs, used in the formalization of the
Whitney line-graph reconstruction theorem following:

H. A. Jung, "Zu einem Isomorphiesatz von H. Whitney für Graphen",
Mathematische Annalen 164 (1966), 270--271.
-/

import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace SimpleGraph

namespace Iso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph isomorphism induces an isomorphism of line graphs.  On vertices of the
line graph, this is just the existing edge-set equivalence `Iso.mapEdgeSet`. -/
@[simps! apply]
def lineGraph (f : G ≃g H) : G.lineGraph ≃g H.lineGraph where
  toEquiv := f.mapEdgeSet
  map_rel_iff' := by
    intro e₁ e₂
    rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, ⟨w, hw₁, hw₂⟩⟩
      constructor
      · intro heq
        exact hne (congrArg f.mapEdgeSet heq)
      · rcases Sym2.mem_map.mp hw₁ with ⟨v₁, hv₁, rfl⟩
        rcases Sym2.mem_map.mp hw₂ with ⟨v₂, hv₂, hfv₂⟩
        exact ⟨v₁, hv₁, by simpa [f.injective hfv₂.symm] using hv₂⟩
    · rintro ⟨hne, ⟨v, hv₁, hv₂⟩⟩
      constructor
      · intro heq
        exact hne (f.mapEdgeSet.injective heq)
      · exact ⟨f v, Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩,
          Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩⟩

@[simp]
theorem lineGraph_apply_coe (f : G ≃g H) (e : G.edgeSet) :
    ((f.lineGraph e : H.edgeSet) : Sym2 W) = Sym2.map f (e : Sym2 V) :=
  rfl

@[simp]
theorem lineGraph_symm (f : G ≃g H) :
    f.lineGraph.symm = f.symm.lineGraph := by
  ext e
  simp [lineGraph]

end Iso

end SimpleGraph

import Mathlib.Data.Set.Basic
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.VariableZeroPatch

open Set

namespace PermGroupBoolean.Q2fpf

variable {ι : Type _} {F : ι → Type _}

/-- The full slab for a dependent product at coordinate `q` taking value `a`. -/
def full_slab (q : ι) (a : F q) : Set (∀ i, F i) := { x | x q = a }

theorem mem_full_slab {q : ι} {a : F q} {x : ∀ i, F i} : x ∈ full_slab q a ↔ x q = a := by
  rfl

/-- Different values give disjoint slabs. -/
theorem full_slab_disjoint {q : ι} {a b : F q} (ha : a ≠ b) :
  Disjoint (full_slab q a) (full_slab q b) := by
  simp [disjoint_iff]
  ext x
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩
    have h1' := mem_full_slab.1 h1
    have h2' := mem_full_slab.1 h2
    exact ha (h1'.symm.trans h2')
  · intro _; trivial

/-- The family of slabs (for a fixed coordinate) partitions the whole product. -/
theorem union_full_slabs_eq_univ (q : ι) : (⋃ a, full_slab q a) = (Set.univ : Set (∀ i, F i)) := by
  ext x
  constructor
  · intro _; exact Set.mem_univ x
  · intro _; apply Set.mem_iUnion.2; use x q; simp [full_slab]

/-- If each actual event `E a` sits inside `slab q a`, and the family covers
the whole product, then every `E a` equals the corresponding slab. -/
theorem events_cover_implies_eq {q : ι} {E : ∀ a : F q, Set (∀ i, F i)}
    (hsub : ∀ a, E a ⊆ full_slab q a)
    (hcover : (⋃ a, E a) = (Set.univ : Set (∀ i, F i))) :
  ∀ a, E a = full_slab q a := by
  intro a
  apply Set.ext; intro x
  constructor
  · intro hx; exact hsub a hx
  · intro hx
    have hx_union := hcover.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.1 hx_union with ⟨b, hb⟩
    have hb_slab := hsub b hb
    have hxb := mem_full_slab.1 hb_slab
    have hxa := mem_full_slab.1 hx
    have : b = a := by simpa using hxb.symm.trans hxa
    subst this
    exact hb

/-- If some actual event is a strict subset of its slab, there is an explicit
witness inside that slab that belongs to no indexed event (an escape). -/
theorem strict_event_escape {q : ι} {E : ∀ a : F q, Set (∀ i, F i)}
    (hsub : ∀ a, E a ⊆ full_slab q a) {a : F q}
    (hstr : E a ⊂ full_slab q a) :
  ∃ x, x ∈ full_slab q a ∧ ∀ b, x ∉ E b := by
  -- first extract a point in the strict difference full_slab q a \ E a
  have hdiff : ∃ x, x ∈ full_slab q a ∧ x ∉ E a := by
    by_contra hneg
    push_neg at hneg
    have hsubA : E a ⊆ full_slab q a := hsub a
    have full_subset : full_slab q a ⊆ E a := fun x hx => hneg x hx
    have heq := Set.eq_of_subset_of_subset hsubA full_subset
    have ⟨hle, hne⟩ := lt_iff_le_and_ne.1 hstr
    exact hne heq
  rcases hdiff with ⟨x, hx_slab, hx_not_in_a⟩
  -- now upgrade that witness to avoid every same-coordinate indexed event
  refine ⟨x, hx_slab, fun b hb => ?_⟩
  -- if x ∈ E b then x ∈ full_slab q b, so x q = b; but x q = a, contradiction
  have hb_slab := hsub b hb
  have hxb := mem_full_slab.1 hb_slab
  have hxa := mem_full_slab.1 hx_slab
  have : b = a := by simpa using hxb.symm.trans hxa
  subst this
  exact hx_not_in_a hb

/-- The residual inside a full-slab after removing the corresponding actual
indexed event. -/
def conditional_full_slab_residual (q : ι) (a : F q) (E : ∀ (a' : F q), Set (∀ i, F i)) :
  Set (∀ i, F i) := full_slab q a \ E a

/-- Nonemptiness of the residual follows from strict inclusion. -/
theorem residual_nonempty_of_strict {q : ι} {E : ∀ a : F q, Set (∀ i, F i)}
    (hsub : ∀ a, E a ⊆ full_slab q a) {a : F q} (hstr : E a ⊂ full_slab q a) :
  ∃ x, x ∈ conditional_full_slab_residual q a E := by
  have hdiff : ∃ x, x ∈ full_slab q a ∧ x ∉ E a := by
    by_contra hneg
    push_neg at hneg
    have hsubA : E a ⊆ full_slab q a := hstr.1
    have full_subset : full_slab q a ⊆ E a := fun x hx => hneg x hx
    have heq := Set.eq_of_subset_of_subset hsubA full_subset
    have ⟨hle, hne⟩ := lt_iff_le_and_ne.1 hstr
    exact hne heq
  rcases hdiff with ⟨x, hx_slab, hx_not_in_a⟩
  use x
  simp [conditional_full_slab_residual, full_slab]
  exact ⟨hx_slab, hx_not_in_a⟩

/-- Any point in a residual is an explicit escape from every same-coordinate
indexed actual event. -/
theorem residual_escape_witness {q : ι} {E : ∀ a : F q, Set (∀ i, F i)} {a : F q}
    (hsub : ∀ a, E a ⊆ full_slab q a) {x : ∀ i, F i}
    (hx : x ∈ conditional_full_slab_residual q a E) :
  ∀ b, x ∉ E b := by
  rcases hx with ⟨hx_slab, hx_not_in_a⟩
  intro b hb
  have hb_slab := hsub b hb
  have hxb := mem_full_slab.1 hb_slab
  have hxa := mem_full_slab.1 hx_slab
  have : b = a := by simpa using hxb.symm.trans hxa
  subst this
  exact hx_not_in_a hb

/-- Coverage of the product by the indexed actual-events family is equivalent
to emptiness of every conditional residual. -/
theorem cover_iff_all_residual_empty {q : ι} {E : ∀ a : F q, Set (∀ i, F i)}
    (hsub : ∀ a, E a ⊆ full_slab q a) :
  (⋃ a, E a) = (Set.univ : Set (∀ i, F i)) ↔ ∀ a, (conditional_full_slab_residual q a E) = ∅ := by
  constructor
  · intro hcover a
    have heq := events_cover_implies_eq (hsub := hsub) (hcover := hcover) a
    simp [conditional_full_slab_residual, heq]
  · intro halls
    have full_subset_E : ∀ a, full_slab q a ⊆ E a := by
      intro a
      intro x hx
      by_contra hnin
      have xdiff : x ∈ conditional_full_slab_residual q a E := by
        simp [conditional_full_slab_residual, full_slab]; exact ⟨hx, hnin⟩
      rw [halls a] at xdiff
      cases xdiff
    have hunion_sub : (⋃ a, full_slab q a) ⊆ (⋃ a, E a) := by
      intro x hx
      let a0 := x q
      have hxa0 : x ∈ full_slab q a0 := mem_full_slab.2 rfl
      have inE := (full_subset_E a0) hxa0
      exact Set.mem_iUnion.2 ⟨a0, inE⟩
    have hleft : (Set.univ : Set (∀ i, F i)) ⊆ (⋃ a, E a) := by
      rw [←union_full_slabs_eq_univ q]
      exact hunion_sub
    have hright : (⋃ a, E a) ⊆ (Set.univ : Set (∀ i, F i)) := by simp
    exact (Eq.symm (Set.eq_of_subset_of_subset hleft hright))

/- Specialization: VariableZeroPatch selection space as a product -/

variable {n : ℕ}

/-- Slab in the `VariableZeroPatchData` space obtained by fixing the chosen
local-factor at a zero-orbit coordinate `q`.  Requires `ht : IsGMap G t` to use
the explicit parametrization. -/
noncomputable def variableZeroPatchSlabAt
    {G : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : LocalFactor (n := n) G q.1) :
    Set (VariableZeroPatchData (n := n) G t) :=
  { D | (variableZeroPatchDataEquivZeroOrbitFamily (n := n) (G := G) (t := t) ht).toFun D q = a }

/-- The existing `variableZeroPatchBoundaryPinnedPatchEvent` is the same slab
as the transported `full_slab` under the canonical parametrization. -/
theorem variableZeroPatchBoundaryPinnedPatchEvent_eq_slab
    {G H : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (ht : IsGMap G t)
    (c : VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w) :
  variableZeroPatchBoundaryPinnedPatchEvent c =
    variableZeroPatchSlabAt ht (c.zeroOrbit) (c.pinned) := by
  ext D
  simp [variableZeroPatchSlabAt, variableZeroPatchBoundaryPinnedPatchEvent,
    variableZeroPatchDataEquivZeroOrbitFamily]
  rfl

/-- Disjointness of two concrete slabs at the same zero-orbit coordinate. -/
theorem variableZeroPatchSlab_disjoint
    {G : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    {a b : LocalFactor (n := n) G q.1} (hab : a ≠ b) :
  Disjoint (variableZeroPatchSlabAt ht q a) (variableZeroPatchSlabAt ht q b) := by
  simp [disjoint_iff]
  ext D
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩
    simp [variableZeroPatchSlabAt] at h1 h2
    have h1' := h1
    have h2' := h2
    exact hab (h1'.symm.trans h2')
  · intro _; trivial

/-- The slabs at a fixed zero-orbit coordinate partition the whole
`VariableZeroPatchData` space (when parametrized by `ht`). -/
theorem variableZeroPatchSlabs_union_univ
    {G : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) :
  (⋃ (a : LocalFactor (n := n) G q.1), variableZeroPatchSlabAt ht q a) =
    (Set.univ : Set (VariableZeroPatchData (n := n) G t)) := by
  ext D
  constructor
  · intro _; exact Set.mem_univ D
  · intro _
    let a0 := (variableZeroPatchDataEquivZeroOrbitFamily (n := n) (G := G) (t := t) ht).toFun D q
    apply Set.mem_iUnion.2
    use a0
    simp [variableZeroPatchSlabAt]
    rfl

/-- If each actual event `E a` sits inside the corresponding transported slab, and
the family covers the whole `VariableZeroPatchData` space, then every `E a`
equals the corresponding slab. -/
theorem variableZeroPatchEventsCover_implies_eq
    {G : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    {E : ∀ a : LocalFactor (n := n) G q.1, Set (VariableZeroPatchData (n := n) G t)}
    (hsub : ∀ a, E a ⊆ variableZeroPatchSlabAt ht q a)
    (hcover : (⋃ a, E a) = (Set.univ : Set (VariableZeroPatchData (n := n) G t))) :
  ∀ a, E a = variableZeroPatchSlabAt ht q a := by
  intro a
  apply Set.ext; intro D
  constructor
  · intro h; exact hsub a h
  · intro h
    have h_univ : D ∈ (Set.univ : Set (VariableZeroPatchData (n := n) G t)) := by simp
    have h_mem := (hcover.symm ▸ h_univ)
    rcases Set.mem_iUnion.1 h_mem with ⟨b, hb⟩
    have hb_slab := hsub b hb
    simp [variableZeroPatchSlabAt] at hb_slab
    simp [variableZeroPatchSlabAt] at h
    -- extract the transported-values equality and conclude b = a
    let e := variableZeroPatchDataEquivZeroOrbitFamily (n := n) (G := G) (t := t) ht
    have h_b : e.toFun D q = b := hb_slab
    have h_a : e.toFun D q = a := h
    have : b = a := by simpa using h_b.symm.trans h_a
    subst this
    exact hb

/-- If some actual event is a strict subset of its transported slab, there is an
explicit witness inside that slab that belongs to no indexed event (an escape).
-/
theorem variableZeroPatchStrictEvent_escape
    {G : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    {E : ∀ a : LocalFactor (n := n) G q.1, Set (VariableZeroPatchData (n := n) G t)}
    (hsub : ∀ a, E a ⊆ variableZeroPatchSlabAt ht q a)
    {a : LocalFactor (n := n) G q.1}
    (hstr : E a ⊂ variableZeroPatchSlabAt ht q a) :
  ∃ D, D ∈ variableZeroPatchSlabAt ht q a ∧ ∀ b, D ∉ E b := by
  -- witness in the strict difference
  have hdiff : ∃ D, D ∈ variableZeroPatchSlabAt ht q a ∧ D ∉ E a := by
    by_contra hneg
    push_neg at hneg
    have hsubA : E a ⊆ variableZeroPatchSlabAt ht q a := hsub a
    have full_subset : variableZeroPatchSlabAt ht q a ⊆ E a := fun x hx => hneg x hx
    have heq := Set.eq_of_subset_of_subset hsubA full_subset
    have ⟨hle, hne⟩ := lt_iff_le_and_ne.1 hstr
    exact hne heq
  rcases hdiff with ⟨D, hD_slab, hD_not_in_a⟩
  refine ⟨D, hD_slab, fun b hb => ?_⟩
  -- if D ∈ E b then D ∈ slab b; compare with slab a equality
  have hb_slab := hsub b hb
  simp [variableZeroPatchSlabAt] at hb_slab
  simp [variableZeroPatchSlabAt] at hD_slab
  let e := variableZeroPatchDataEquivZeroOrbitFamily (n := n) (G := G) (t := t) ht
  have hdb : e.toFun D q = b := hb_slab
  have hda : e.toFun D q = a := hD_slab
  have : b = a := by simpa using hdb.symm.trans hda
  subst this
  exact hD_not_in_a hb

/-- The conditional residual inside a transported slab after removing the
corresponding actual indexed event. -/
noncomputable def variableZeroPatchConditionalFullSlabResidual
    {G : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : LocalFactor (n := n) G q.1)
    (E : ∀ a' : LocalFactor (n := n) G q.1, Set (VariableZeroPatchData (n := n) G t)) :
  Set (VariableZeroPatchData (n := n) G t) :=
  variableZeroPatchSlabAt ht q a \ E a

/-- Nonemptiness of the specialized residual follows from strict inclusion. -/
theorem variableZeroPatchResidual_nonempty_of_strict
    {G : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    {E : ∀ a : LocalFactor (n := n) G q.1, Set (VariableZeroPatchData (n := n) G t)}
    (hsub : ∀ a, E a ⊆ variableZeroPatchSlabAt ht q a)
    {a : LocalFactor (n := n) G q.1} (hstr : E a ⊂ variableZeroPatchSlabAt ht q a) :
  ∃ D, D ∈ variableZeroPatchConditionalFullSlabResidual ht q a E := by
  have hdiff : ∃ D, D ∈ variableZeroPatchSlabAt ht q a ∧ D ∉ E a := by
    by_contra hneg
    push_neg at hneg
    have hsubA : E a ⊆ variableZeroPatchSlabAt ht q a := hsub a
    have full_subset : variableZeroPatchSlabAt ht q a ⊆ E a := fun x hx => hneg x hx
    have heq := Set.eq_of_subset_of_subset hsubA full_subset
    have ⟨hle, hne⟩ := lt_iff_le_and_ne.1 hstr
    exact hne heq
  rcases hdiff with ⟨D, hD_slab, hD_not_in_a⟩
  use D
  simp [variableZeroPatchConditionalFullSlabResidual, variableZeroPatchSlabAt]
  exact ⟨hD_slab, hD_not_in_a⟩

/-- Any point in a specialized residual is an explicit escape from every
same-coordinate indexed actual event. -/
theorem variableZeroPatchResidual_escape_witness
    {G : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    {E : ∀ a : LocalFactor (n := n) G q.1, Set (VariableZeroPatchData (n := n) G t)}
    (hsub : ∀ a, E a ⊆ variableZeroPatchSlabAt ht q a)
    {a : LocalFactor (n := n) G q.1}
    {D : VariableZeroPatchData (n := n) G t}
    (hx : D ∈ variableZeroPatchConditionalFullSlabResidual ht q a E) :
  ∀ b, D ∉ E b := by
  rcases hx with ⟨hx_slab, hx_not_in_a⟩
  intro b hb
  have hb_slab := hsub b hb
  simp [variableZeroPatchSlabAt] at hb_slab
  simp [variableZeroPatchSlabAt] at hx_slab
  let e := variableZeroPatchDataEquivZeroOrbitFamily (n := n) (G := G) (t := t) ht
  have hdb : e.toFun D q = b := hb_slab
  have hda : e.toFun D q = a := hx_slab
  have : b = a := by simpa using hdb.symm.trans hda
  subst this
  exact hx_not_in_a hb

/-- Coverage of the `VariableZeroPatchData` space by the indexed actual-events
family is equivalent to emptiness of every specialized conditional residual. -/
theorem variableZeroPatchCover_iff_all_residual_empty
    {G : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    {E : ∀ a : LocalFactor (n := n) G q.1, Set (VariableZeroPatchData (n := n) G t)}
    (hsub : ∀ a, E a ⊆ variableZeroPatchSlabAt ht q a) :
  (⋃ a, E a) = (Set.univ : Set (VariableZeroPatchData (n := n) G t)) ↔
    ∀ a, (variableZeroPatchConditionalFullSlabResidual ht q a E) = ∅ := by
  constructor
  · intro hcover a
    have heq := variableZeroPatchEventsCover_implies_eq ht q (E := E) (hsub := hsub) (hcover := hcover) a
    simp [variableZeroPatchConditionalFullSlabResidual, heq]
  · intro halls
    have full_subset_E : ∀ a, variableZeroPatchSlabAt ht q a ⊆ E a := by
      intro a
      intro x hx
      by_contra hnin
      have xdiff : x ∈ variableZeroPatchConditionalFullSlabResidual ht q a E := by
        simp [variableZeroPatchConditionalFullSlabResidual, variableZeroPatchSlabAt]; exact ⟨hx, hnin⟩
      rw [halls a] at xdiff
      cases xdiff
    have hunion_sub : (⋃ a, variableZeroPatchSlabAt ht q a) ⊆ (⋃ a, E a) := by
      intro x hx
      let a0 := (variableZeroPatchDataEquivZeroOrbitFamily (n := n) (G := G) (t := t) ht).toFun x q
      have hxa0 : x ∈ variableZeroPatchSlabAt ht q a0 := by simp [variableZeroPatchSlabAt]; rfl
      have inE := (full_subset_E a0) hxa0
      exact Set.mem_iUnion.2 ⟨a0, inE⟩
    have hleft : (Set.univ : Set (VariableZeroPatchData (n := n) G t)) ⊆ (⋃ a, E a) := by
      rw [←variableZeroPatchSlabs_union_univ ht q]
      exact hunion_sub
    have hright : (⋃ a, E a) ⊆ (Set.univ : Set (VariableZeroPatchData (n := n) G t)) := by simp
    exact (Eq.symm (Set.eq_of_subset_of_subset hleft hright))

/-- The actual event trace is a subset of the corresponding transported slab. -/
theorem variableZeroPatchEventTrace_subset_slab
    {G H : Subgroup (Equiv.Perm (Fin n))} {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (c : VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w) :
  variableZeroPatchEventTrace (n := n) (G := G) t H ⊆
    variableZeroPatchSlabAt ht (c.zeroOrbit) (c.pinned) := by
  intro D h
  have hsub := variableZeroPatchEventTrace_subset_boundaryPinnedPatchEvent (n := n) (c := c) h
  rw [variableZeroPatchBoundaryPinnedPatchEvent_eq_slab ht c] at hsub
  exact hsub

end PermGroupBoolean.Q2fpf

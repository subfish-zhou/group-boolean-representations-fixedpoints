import PermGroupBoolean.Q2fpf.PrefixXorActiveOverlay
import PermGroupBoolean.Q2fpf.KActExactDischarge

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Fully-fixed XOR masks for `G`. -/
abbrev FixedXorMask
    (G : Subgroup (Equiv.Perm (Fin n))) :=
  {z : BoolSeq n // z ∈ fullyFixed G}

/-- The zero fully-fixed XOR mask. -/
def fixedXorMaskZero
    (G : Subgroup (Equiv.Perm (Fin n))) :
    FixedXorMask (n := n) G :=
  ⟨BoolSeq.zero, by
    intro σ hσ
    funext i
    simp [BoolSeq.zero, BoolSeq.rightAct]⟩

/-- XOR of fully-fixed masks stays fully-fixed. -/
def fixedXorMaskXor
    {G : Subgroup (Equiv.Perm (Fin n))}
    (z w : FixedXorMask (n := n) G) :
    FixedXorMask (n := n) G :=
  ⟨BoolSeq.xor z.1 w.1, BoolSeq.xor_mem_fullyFixed z.2 w.2⟩

@[simp] theorem fixedXorMaskZero_val
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (fixedXorMaskZero (n := n) G).1 = BoolSeq.zero := rfl

@[simp] theorem fixedXorMaskXor_val
    {G : Subgroup (Equiv.Perm (Fin n))}
    (z w : FixedXorMask (n := n) G) :
    (fixedXorMaskXor z w).1 = BoolSeq.xor z.1 w.1 := rfl

/-- Two active-label sources lie in the same fixed-XOR component when one is a
fully-fixed XOR relocation of the other. -/
def sameFixedXorSourceComponent
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G) : Prop :=
  ∃ z : FixedXorMask (n := n) G, xorOffsetSource α z.1 = β.source

/-- Re-express a source equality after composing the component witness with one
more fully-fixed XOR mask. -/
theorem xorOffsetSource_fixedXorMaskXor_eq_of_source_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {α β : ActiveFPFLabel G}
    (z w : FixedXorMask (n := n) G)
    (hβ : xorOffsetSource α z.1 = β.source) :
    xorOffsetSource α (fixedXorMaskXor z w).1 = xorOffsetSource β w.1 := by
  ext x
  change BoolSeq.xor x (fixedXorMaskXor z w).1 ∈ α.source ↔
    BoolSeq.xor x w.1 ∈ β.source
  rw [← hβ]
  constructor
  · intro hx
    change BoolSeq.xor (BoolSeq.xor x w.1) z.1 ∈ α.source
    rw [show BoolSeq.xor (BoolSeq.xor x w.1) z.1 =
        BoolSeq.xor x (BoolSeq.xor z.1 w.1) by
          calc
            BoolSeq.xor (BoolSeq.xor x w.1) z.1
                = BoolSeq.xor x (BoolSeq.xor w.1 z.1) :=
                    BoolSeq.xor_assoc x w.1 z.1
            _ = BoolSeq.xor x (BoolSeq.xor z.1 w.1) := by
                  rw [BoolSeq.xor_comm w.1 z.1]]
    exact hx
  · intro hx
    change BoolSeq.xor (BoolSeq.xor x w.1) z.1 ∈ α.source at hx
    rw [show BoolSeq.xor (BoolSeq.xor x w.1) z.1 =
        BoolSeq.xor x (BoolSeq.xor z.1 w.1) by
          calc
            BoolSeq.xor (BoolSeq.xor x w.1) z.1
                = BoolSeq.xor x (BoolSeq.xor w.1 z.1) :=
                    BoolSeq.xor_assoc x w.1 z.1
            _ = BoolSeq.xor x (BoolSeq.xor z.1 w.1) := by
                  rw [BoolSeq.xor_comm w.1 z.1]] at hx
    exact hx

theorem sameFixedXorSourceComponent_refl
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    sameFixedXorSourceComponent α α := by
  refine ⟨fixedXorMaskZero (n := n) G, ?_⟩
  simp [fixedXorMaskZero]

theorem sameFixedXorSourceComponent_of_source_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {α β : ActiveFPFLabel G}
    (hSource : α.source = β.source) :
    sameFixedXorSourceComponent α β := by
  refine ⟨fixedXorMaskZero (n := n) G, ?_⟩
  simpa [fixedXorMaskZero] using hSource

theorem sameFixedXorSourceComponent_symm
    {G : Subgroup (Equiv.Perm (Fin n))}
    {α β : ActiveFPFLabel G} :
    sameFixedXorSourceComponent α β →
      sameFixedXorSourceComponent β α := by
  rintro ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have hSource :=
    xorOffsetSource_fixedXorMaskXor_eq_of_source_eq
      (α := α) (β := β) z z hz
  simpa [fixedXorMaskXor, BoolSeq.xor_self, xorOffsetSource_zero] using hSource.symm

theorem sameFixedXorSourceComponent_trans
    {G : Subgroup (Equiv.Perm (Fin n))}
    {α β γ : ActiveFPFLabel G} :
    sameFixedXorSourceComponent α β →
      sameFixedXorSourceComponent β γ →
      sameFixedXorSourceComponent α γ := by
  rintro ⟨z, hz⟩ ⟨w, hw⟩
  refine ⟨fixedXorMaskXor z w, ?_⟩
  exact (xorOffsetSource_fixedXorMaskXor_eq_of_source_eq
      (α := α) (β := β) z w hz).trans hw

/-- Setoid of fixed-XOR source components. -/
def fixedXorSourceComponentSetoid
    {G : Subgroup (Equiv.Perm (Fin n))} :
    Setoid (ActiveFPFLabel G) where
  r := sameFixedXorSourceComponent
  iseqv := ⟨sameFixedXorSourceComponent_refl,
    sameFixedXorSourceComponent_symm,
    sameFixedXorSourceComponent_trans⟩

/-- Fully-fixed masks that preserve the source of `α`. -/
def sourceCollisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    Set (FixedXorMask (n := n) G) :=
  {z | xorOffsetSource α z.1 = α.source}

@[simp] theorem mem_sourceCollisionSubgroup_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (z : FixedXorMask (n := n) G) :
    z ∈ sourceCollisionSubgroup α ↔ xorOffsetSource α z.1 = α.source :=
  Iff.rfl

theorem fixedXorMaskZero_mem_sourceCollisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    fixedXorMaskZero (n := n) G ∈ sourceCollisionSubgroup α := by
  simp [sourceCollisionSubgroup, fixedXorMaskZero]

theorem fixedXorMaskXor_mem_sourceCollisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {z w : FixedXorMask (n := n) G}
    (hz : z ∈ sourceCollisionSubgroup α)
    (hw : w ∈ sourceCollisionSubgroup α) :
    fixedXorMaskXor z w ∈ sourceCollisionSubgroup α := by
  have hzRaw : z.1 ∈ xorOffsetSourceCollisionSubgroup α := ⟨z.2, hz⟩
  have hwRaw : w.1 ∈ xorOffsetSourceCollisionSubgroup α := ⟨w.2, hw⟩
  simpa [sourceCollisionSubgroup, fixedXorMaskXor] using
    (xor_mem_xorOffsetSourceCollisionSubgroup α hzRaw hwRaw).2

/-- Equality of relocated sources for two labels equipped with fully-fixed
XOR masks. -/
def relocatedSourceEquivalent
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G)
    (z w : FixedXorMask (n := n) G) : Prop :=
  xorOffsetSource α z.1 = xorOffsetSource β w.1

/-- Slot-equivalence inside one fixed-XOR component. -/
abbrev sourceMaskSlotEquivalent
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (z w : FixedXorMask (n := n) G) : Prop :=
  relocatedSourceEquivalent α α z w

theorem sourceMaskSlotEquivalent_refl
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (z : FixedXorMask (n := n) G) :
    sourceMaskSlotEquivalent α z z := rfl

theorem sourceMaskSlotEquivalent_symm
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {z w : FixedXorMask (n := n) G} :
    sourceMaskSlotEquivalent α z w →
      sourceMaskSlotEquivalent α w z := by
  intro h
  exact h.symm

theorem sourceMaskSlotEquivalent_trans
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {z w u : FixedXorMask (n := n) G} :
    sourceMaskSlotEquivalent α z w →
      sourceMaskSlotEquivalent α w u →
      sourceMaskSlotEquivalent α z u := by
  intro hzw hwu
  exact hzw.trans hwu

/-- Setoid of fully-fixed masks modulo equality of relocated sources. -/
def sourceMaskSlotSetoid
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    Setoid (FixedXorMask (n := n) G) where
  r := sourceMaskSlotEquivalent α
  iseqv := ⟨sourceMaskSlotEquivalent_refl α,
    sourceMaskSlotEquivalent_symm α,
    sourceMaskSlotEquivalent_trans α⟩

/-- Quotient of fully-fixed masks by source-preserving collisions. -/
abbrev SourceMaskSlot
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :=
  Quotient (sourceMaskSlotSetoid α)

theorem sourceMaskSlotEquivalent_iff_xor_mem_sourceCollisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (z w : FixedXorMask (n := n) G) :
    sourceMaskSlotEquivalent α z w ↔
      fixedXorMaskXor z w ∈ sourceCollisionSubgroup α := by
  constructor
  · intro h
    exact
      ((xorOffsetSource_eq_iff_xor_mem_collisionSubgroup α z.2 w.2).1 h).2
  · intro h
    exact
      (xorOffsetSource_eq_iff_xor_mem_collisionSubgroup α z.2 w.2).2
        ⟨(fixedXorMaskXor z w).2, h⟩

theorem sameFixedXorSourceComponent_xorOffsetActiveLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (z : FixedXorMask (n := n) G) :
    sameFixedXorSourceComponent α (xorOffsetActiveLabel α z.1 z.2) := by
  exact ⟨z, by simp [xorOffsetActiveLabel_source]⟩

/-- If two labels have already been located inside one fixed-XOR component of a
common representative, then equality of their relocated sources is exactly slot
equivalence of the representative masks. -/
theorem relocatedSourceEquivalent_iff_sourceMaskSlotEquivalent_of_component
    {G : Subgroup (Equiv.Perm (Fin n))}
    (base β γ : ActiveFPFLabel G)
    (componentβ componentγ : FixedXorMask (n := n) G)
    (hβ : xorOffsetSource base componentβ.1 = β.source)
    (hγ : xorOffsetSource base componentγ.1 = γ.source)
    (maskβ maskγ : FixedXorMask (n := n) G) :
    relocatedSourceEquivalent β γ maskβ maskγ ↔
      sourceMaskSlotEquivalent base
        (fixedXorMaskXor componentβ maskβ)
        (fixedXorMaskXor componentγ maskγ) := by
  constructor
  · intro hReloc
    calc
      xorOffsetSource base (fixedXorMaskXor componentβ maskβ).1
          = xorOffsetSource β maskβ.1 :=
            xorOffsetSource_fixedXorMaskXor_eq_of_source_eq
              (α := base) (β := β) componentβ maskβ hβ
      _ = xorOffsetSource γ maskγ.1 := hReloc
      _ = xorOffsetSource base (fixedXorMaskXor componentγ maskγ).1 := by
            symm
            exact xorOffsetSource_fixedXorMaskXor_eq_of_source_eq
              (α := base) (β := γ) componentγ maskγ hγ
  · intro hSlot
    calc
      xorOffsetSource β maskβ.1
          = xorOffsetSource base (fixedXorMaskXor componentβ maskβ).1 := by
            symm
            exact xorOffsetSource_fixedXorMaskXor_eq_of_source_eq
              (α := base) (β := β) componentβ maskβ hβ
      _ = xorOffsetSource base (fixedXorMaskXor componentγ maskγ).1 := hSlot
      _ = xorOffsetSource γ maskγ.1 :=
            xorOffsetSource_fixedXorMaskXor_eq_of_source_eq
              (α := base) (β := γ) componentγ maskγ hγ

/-- Different fixed-XOR source components stay disjoint after arbitrary
fully-fixed XOR relocations. -/
theorem disjoint_xorOffsetSource_of_not_sameFixedXorSourceComponent
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G)
    (z w : FixedXorMask (n := n) G)
    (hComp : ¬ sameFixedXorSourceComponent α β) :
    Disjoint (xorOffsetSource α z.1) (xorOffsetSource β w.1) := by
  cases activeFPFLabel_source_disjoint_or_eq
      (xorOffsetActiveLabel α z.1 z.2)
      (xorOffsetActiveLabel β w.1 w.2) with
  | inl hDisj =>
      simpa [xorOffsetActiveLabel_source] using hDisj
  | inr hEq =>
      exfalso
      apply hComp
      have hLeft :
          sameFixedXorSourceComponent α (xorOffsetActiveLabel α z.1 z.2) :=
        sameFixedXorSourceComponent_xorOffsetActiveLabel α z
      have hMid :
          sameFixedXorSourceComponent
            (xorOffsetActiveLabel α z.1 z.2)
            (xorOffsetActiveLabel β w.1 w.2) :=
        sameFixedXorSourceComponent_of_source_eq hEq
      have hRight :
          sameFixedXorSourceComponent β (xorOffsetActiveLabel β w.1 w.2) :=
        sameFixedXorSourceComponent_xorOffsetActiveLabel β w
      exact sameFixedXorSourceComponent_trans hLeft
        (sameFixedXorSourceComponent_trans hMid
          (sameFixedXorSourceComponent_symm hRight))

/-- Inside one chosen component representative, pairwise slot separation forces
pairwise disjointness of the relocated sources. -/
theorem pairwiseDisjoint_xorOffsetSources_of_componentSlotInjective
    {G : Subgroup (Equiv.Perm (Fin n))} {ι : Type*}
    (base : ActiveFPFLabel G)
    (labels : ι → ActiveFPFLabel G)
    (componentMask : ι → FixedXorMask (n := n) G)
    (hComponent : ∀ i, xorOffsetSource base (componentMask i).1 = (labels i).source)
    (mask : ι → FixedXorMask (n := n) G)
    (hSlotInjective :
      Pairwise fun i j =>
        ¬ sourceMaskSlotEquivalent base
          (fixedXorMaskXor (componentMask i) (mask i))
          (fixedXorMaskXor (componentMask j) (mask j))) :
    Pairwise fun i j =>
      Disjoint (xorOffsetSource (labels i) (mask i).1)
        (xorOffsetSource (labels j) (mask j).1) := by
  intro i j hij
  cases activeFPFLabel_source_disjoint_or_eq
      (xorOffsetActiveLabel (labels i) (mask i).1 (mask i).2)
      (xorOffsetActiveLabel (labels j) (mask j).1 (mask j).2) with
  | inl hDisj =>
      simpa [xorOffsetActiveLabel_source] using hDisj
  | inr hEq =>
      have hReloc :
          relocatedSourceEquivalent (labels i) (labels j) (mask i) (mask j) := by
        simpa [relocatedSourceEquivalent, xorOffsetActiveLabel_source] using hEq
      have hSlot :
          sourceMaskSlotEquivalent base
            (fixedXorMaskXor (componentMask i) (mask i))
            (fixedXorMaskXor (componentMask j) (mask j)) :=
        (relocatedSourceEquivalent_iff_sourceMaskSlotEquivalent_of_component
          base (labels i) (labels j)
          (componentMask i) (componentMask j)
          (hComponent i) (hComponent j)
          (mask i) (mask j)).1 hReloc
      exact False.elim (hSlotInjective hij hSlot)

/-- Component-classified slot separation implies pairwise disjoint relocated
sources: equal classifier values are handled by caller-supplied slot
inequivalence, while unequal classifier values are separated automatically by
the component theorem above. -/
theorem pairwiseDisjoint_xorOffsetSources_of_componentClassifier
    {G : Subgroup (Equiv.Perm (Fin n))} {ι κ : Type*}
    (labels : ι → ActiveFPFLabel G)
    (mask : ι → FixedXorMask (n := n) G)
    (component : ι → κ)
    (hComponent :
      ∀ i j, component i = component j ↔
        sameFixedXorSourceComponent (labels i) (labels j))
    (hSameComponent :
      ∀ i j, i ≠ j → component i = component j →
        ¬ relocatedSourceEquivalent (labels i) (labels j) (mask i) (mask j)) :
    Pairwise fun i j =>
      Disjoint (xorOffsetSource (labels i) (mask i).1)
        (xorOffsetSource (labels j) (mask j).1) := by
  classical
  intro i j hij
  by_cases hCompEq : component i = component j
  · cases activeFPFLabel_source_disjoint_or_eq
        (xorOffsetActiveLabel (labels i) (mask i).1 (mask i).2)
        (xorOffsetActiveLabel (labels j) (mask j).1 (mask j).2) with
    | inl hDisj =>
        simpa [xorOffsetActiveLabel_source] using hDisj
    | inr hEq =>
        have hReloc :
            relocatedSourceEquivalent (labels i) (labels j) (mask i) (mask j) := by
          simpa [relocatedSourceEquivalent, xorOffsetActiveLabel_source] using hEq
        exact False.elim (hSameComponent i j hij hCompEq hReloc)
  · have hNotSame : ¬ sameFixedXorSourceComponent (labels i) (labels j) := by
      intro hSame
      exact hCompEq ((hComponent i j).2 hSame)
    exact disjoint_xorOffsetSource_of_not_sameFixedXorSourceComponent
      (labels i) (labels j) (mask i) (mask j) hNotSame

namespace PrefixXorActiveOverlaySelection

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- Helper for `RelocatedSourcesPairwiseDisjoint`: callers classify indices by
fixed-XOR component, prove slot inequivalence only inside one classifier cell,
and obtain full pairwise disjointness automatically. -/
theorem relocatedSourcesPairwiseDisjoint_of_componentClassifier
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (mask : s.Mask)
    {κ : Type*}
    (component : s.Index → κ)
    (hComponent :
      ∀ i j, component i = component j ↔
        sameFixedXorSourceComponent i.1 j.1)
    (hSameComponent :
      ∀ i j, i ≠ j → component i = component j →
        ¬ relocatedSourceEquivalent i.1 j.1 (mask i) (mask j)) :
    s.RelocatedSourcesPairwiseDisjoint mask := by
  have hPairwise :=
    pairwiseDisjoint_xorOffsetSources_of_componentClassifier
      (labels := fun i : s.Index => i.1)
      (mask := mask)
      (component := component)
      hComponent hSameComponent
  intro i j hij
  simpa [PrefixXorActiveOverlaySelection.relocatedLabel, xorOffsetActiveLabel_source]
    using hPairwise hij

end PrefixXorActiveOverlaySelection

end PermGroupBoolean.Q2fpf

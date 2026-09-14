/-
# FixedTargetActiveRichObstruction

A sharp same-ground-set obstruction to orbitwise elimination of fixed-target
colours.  For the natural Klein four action, the middle source orbit has only
one possible active fixed-point-free equivariant target orbit: complement.
Thus the three original classes fixed-zero, fixed-one and diagonal necessarily
collapse on that source layer under every active normalization; XOR codes,
ordered-pair/Venn incidence, and cross-orbit bookkeeping cannot create a second
actual Boolean target there.

This does not refute existence of a different global recoverable certificate
(V4 has one).  It refutes the stronger proposed normalization that retains an
arbitrary exact representative orbit-by-orbit while replacing every inactive
or diagonal component by one active FPF label on the same source orbit.
-/
import PermGroupBoolean.FixedPointFree.FiniteCerts.V4
import PermGroupBoolean.FixedPointFree.RepresentationCoherentNormalization
import PermGroupBoolean.FixedPointFree.ActualComponentSwap

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry
open FiniteCerts

/-- The weight-two V4 orbit through `0011` is fixed by `klein_a`.  Among targets
fixed by that source stabilizer, after excluding fully-fixed targets and the
source itself, only its complement remains.  The proof classifies four Boolean
coordinate patterns, not functions or catalog labels. -/
theorem v4_middleOrbit_unique_activeFPFTarget : ∀ y : BoolSeq 4,
    y ∉ fullyFixed V4_group → y ≠ X2_v4 →
    y.rightAct klein_a = y → y = X2_v4.complement := by
  intro y hyF hyX hyFix
  have h01 : y 1 = y 0 := congrFun hyFix 0
  have h23 : y 3 = y 2 := congrFun hyFix 2
  by_cases h0 : y 0
  · by_cases h2 : y 2
    · exfalso
      apply hyF
      intro g hg
      funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl | rfl <;>
          have hg' := (mem_V4_iff g).mp hg <;>
          rcases hg' with rfl | rfl | rfl | rfl <;>
          simp_all [BoolSeq.rightAct, klein_a, klein_b, klein_c]
    · exfalso
      apply hyX
      funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl | rfl <;> simp_all [X2_v4]
  · by_cases h2 : y 2
    · funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp_all [X2_v4, BoolSeq.complement]
    · exfalso
      apply hyF
      intro g hg
      funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl | rfl <;>
          have hg' := (mem_V4_iff g).mp hg <;>
          rcases hg' with rfl | rfl | rfl | rfl <;>
          simp_all [BoolSeq.rightAct, klein_a, klein_b, klein_c]

/-- Bundle-level form: every actual active FPF V4 label whose source contains
`X2_v4` has the forced complement edge at that point.  Hence no choice of
fully-fixed XOR code or incidence descriptor can distinguish two such labels
by their actual edge on this source orbit. -/
theorem v4_middleOrbit_activeLabel_edge_forced
    (α : ActiveFixedPointFreeLabel V4_group) (hx : X2_v4 ∈ α.source) :
    α.label X2_v4 = X2_v4.complement := by
  apply v4_middleOrbit_unique_activeFPFTarget (α.label X2_v4)
  · obtain ⟨z, hz, hzout⟩ := α.active
    obtain ⟨g, hg⟩ := α.source_transitive z hz X2_v4 hx
    intro hfixed
    have heq := α.equivariant (g : Equiv.Perm (Fin 4)) g.property z hz
    rw [← hg] at heq
    apply hzout
    have hback := fullyFixed_rightAct_mem hfixed
      (V4_group.inv_mem g.property)
    have hcancel : (α.label X2_v4).rightAct (g : Equiv.Perm (Fin 4))⁻¹ =
        α.label z := by
      rw [heq, ← BoolSeq.rightAct_mul, mul_inv_cancel,
        BoolSeq.rightAct_one_perm]
    rwa [hcancel] at hback
  · exact α.fixedPointFree X2_v4 hx
  · have hsource : X2_v4.rightAct klein_a = X2_v4 := by
      funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp [X2_v4, BoolSeq.rightAct, klein_a]
    have heq := α.equivariant klein_a klein_a_mem_V4 X2_v4 hx
    rw [hsource] at heq
    exact heq.symm

/-- Two active FPF labels on the middle orbit cannot carry different remnants
of fixed-target colour: their actual targets agree at `X2_v4`. -/
theorem v4_middleOrbit_no_two_active_colors
    (α β : ActiveFixedPointFreeLabel V4_group)
    (hα : X2_v4 ∈ α.source) (hβ : X2_v4 ∈ β.source) :
    α.label X2_v4 = β.label X2_v4 := by
  rw [v4_middleOrbit_activeLabel_edge_forced α hα,
    v4_middleOrbit_activeLabel_edge_forced β hβ]

/-- Same-ground-set failure of the proposed intrinsic tag, at complete-component
rather than one-edge resolution.  Any two active FPF labels meeting the V4
middle orbit have identical complete components, so the identity permutation
transports one to the other.  Consequently a second real label (including the
complement choice) cannot supply a binary tag on this orbit. -/
theorem v4_middleOrbit_all_completeComponents_identical
    (α β : ActiveFixedPointFreeLabel V4_group)
    (hα : X2_v4 ∈ α.source) (hβ : X2_v4 ∈ β.source) :
    TransportsLabelComponent α β 1 := by
  have hsource : α.source = β.source :=
    activeFixedPointFreeLabel_source_eq_of_mem_mem α β hα hβ
  apply (transportsLabelComponent_iff_source_intertwining α β 1).mpr
  constructor
  · intro x
    simpa [BoolSeq.rightAct_one_perm, hsource]
  · intro x hx
    obtain ⟨g, hg⟩ := α.source_transitive X2_v4 hα x hx
    have hxβ : x ∈ β.source := by simpa [← hsource] using hx
    have hαeq := α.equivariant (g : Equiv.Perm (Fin 4)) g.property X2_v4 hα
    have hβeq := β.equivariant (g : Equiv.Perm (Fin 4)) g.property X2_v4 hβ
    rw [← hg] at hαeq hβeq
    rw [BoolSeq.rightAct_one_perm]
    calc
      α.label x = (α.label X2_v4).rightAct (g : Equiv.Perm (Fin 4)) := hαeq
      _ = (β.label X2_v4).rightAct (g : Equiv.Perm (Fin 4)) := by
        rw [v4_middleOrbit_no_two_active_colors α β hα hβ]
      _ = β.label x := hβeq.symm

/-- Corrected usable conclusion: the failed representation-coherent
normalization must be replaced by an independent active certificate.  Such a
certificate really exists for this sharp obstruction, and its actual selected
union is exact (proved by `V4_graphStab_exact`). -/
theorem v4_fixedTargetObstruction_still_recoverable :
    RecoverableActiveBaseSelection V4_group :=
  V4_recoverable

end PermGroupBoolean.FixedPointFree

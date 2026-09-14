import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.FourColourOwnerEscape
import PermGroupBoolean.Q2fpf.SymFailureOccurrence

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {ι : Type*} {n : ℕ}

/-- Any symmetry of the middle-incidence map survives into the exact meet of
the two relation stabilizers. This is a thin wrapper around the established
incidence exact-inclusion theorem. -/
theorem mem_relationStabilizer_inf_of_mem_Sym_incidenceTwoRelationMap
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    (hσ : σ ∈ Sym (incidenceTwoRelationMap (n := n) m R0 R1)) :
    σ ∈ relationStabilizer R0 ⊓ relationStabilizer R1 :=
  Sym_incidenceTwoRelationMap_le_relationStabilizer_inf_relationStabilizer
    (n := n) (m := m) (R0 := R0) (R1 := R1)
    hn hm hMid0 hMid1 hσ

/-- Colour-packet specialization of
`mem_relationStabilizer_inf_of_mem_Sym_incidenceTwoRelationMap`. -/
theorem mem_colourBitRoots_relationStabilizer_inf_of_mem_Sym_incidenceTwoRelationMap
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hσ : σ ∈ Sym
      (incidenceTwoRelationMap (n := n) m
        (colourBit0Root O c) (colourBit1Root O c))) :
    σ ∈ relationStabilizer (colourBit0Root O c) ⊓
      relationStabilizer (colourBit1Root O c) :=
  mem_relationStabilizer_inf_of_mem_Sym_incidenceTwoRelationMap
    (n := n) (m := m)
    (R0 := colourBit0Root O c) (R1 := colourBit1Root O c)
    hn hm
    (middleRank_colourBit0Root (c := c) hMiddle)
    (middleRank_colourBit1Root (c := c) hMiddle)
    hσ

/-- Any incidence symmetry for the colour roots preserves the first literal-bit
root. -/
theorem mem_relationStabilizer_colourBit0Root_of_mem_Sym_incidenceTwoRelationMap
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hσ : σ ∈ Sym
      (incidenceTwoRelationMap (n := n) m
        (colourBit0Root O c) (colourBit1Root O c))) :
    σ ∈ relationStabilizer (colourBit0Root O c) :=
  (mem_colourBitRoots_relationStabilizer_inf_of_mem_Sym_incidenceTwoRelationMap
    (n := n) (m := m) (O := O) (c := c) hn hm hMiddle hσ).1

/-- Any incidence symmetry for the colour roots preserves the second literal-bit
root. -/
theorem mem_relationStabilizer_colourBit1Root_of_mem_Sym_incidenceTwoRelationMap
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hσ : σ ∈ Sym
      (incidenceTwoRelationMap (n := n) m
        (colourBit0Root O c) (colourBit1Root O c))) :
    σ ∈ relationStabilizer (colourBit1Root O c) :=
  (mem_colourBitRoots_relationStabilizer_inf_of_mem_Sym_incidenceTwoRelationMap
    (n := n) (m := m) (O := O) (c := c) hn hm hMiddle hσ).2

/-- Subgroups of the incidence symmetry group survive into the exact meet of
the two root stabilizers. -/
theorem le_relationStabilizer_inf_of_le_Sym_incidenceTwoRelationMap
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {H : Subgroup (Equiv.Perm (Fin n))}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    (hH : H ≤ Sym (incidenceTwoRelationMap (n := n) m R0 R1)) :
    H ≤ relationStabilizer R0 ⊓ relationStabilizer R1 := by
  intro σ hσ
  exact mem_relationStabilizer_inf_of_mem_Sym_incidenceTwoRelationMap
    (n := n) (m := m) (R0 := R0) (R1 := R1)
    hn hm hMid0 hMid1 (hH hσ)

/-- If the stabilizer meet is known exactly, every subgroup surviving the
incidence map lands in that named subgroup. -/
theorem le_of_relationStabilizer_inf_eq_of_le_Sym_incidenceTwoRelationMap
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {H K : Subgroup (Equiv.Perm (Fin n))}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    (hH : H ≤ Sym (incidenceTwoRelationMap (n := n) m R0 R1))
    (hExact : relationStabilizer R0 ⊓ relationStabilizer R1 = K) :
    H ≤ K := by
  simpa [hExact] using
    (le_relationStabilizer_inf_of_le_Sym_incidenceTwoRelationMap
      (n := n) (m := m) (R0 := R0) (R1 := R1)
      hn hm hMid0 hMid1 hH)

/-- Colour-packet subgroup specialization of
`le_relationStabilizer_inf_of_le_Sym_incidenceTwoRelationMap`. -/
theorem le_colourBitRoots_relationStabilizer_inf_of_le_Sym_incidenceTwoRelationMap
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {H : Subgroup (Equiv.Perm (Fin n))}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hH : H ≤ Sym
      (incidenceTwoRelationMap (n := n) m
        (colourBit0Root O c) (colourBit1Root O c))) :
    H ≤ relationStabilizer (colourBit0Root O c) ⊓
      relationStabilizer (colourBit1Root O c) := by
  exact le_relationStabilizer_inf_of_le_Sym_incidenceTwoRelationMap
    (n := n) (m := m)
    (R0 := colourBit0Root O c) (R1 := colourBit1Root O c)
    hn hm
    (middleRank_colourBit0Root (c := c) hMiddle)
    (middleRank_colourBit1Root (c := c) hMiddle)
    hH

/-- Exact-meet colour-packet specialization of
`le_of_relationStabilizer_inf_eq_of_le_Sym_incidenceTwoRelationMap`. -/
theorem le_of_colourBitRoots_relationStabilizer_inf_eq_of_le_Sym_incidenceTwoRelationMap
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {H K : Subgroup (Equiv.Perm (Fin n))}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hH : H ≤ Sym
      (incidenceTwoRelationMap (n := n) m
        (colourBit0Root O c) (colourBit1Root O c)))
    (hExact :
      relationStabilizer (colourBit0Root O c) ⊓
        relationStabilizer (colourBit1Root O c) = K) :
    H ≤ K := by
  simpa [hExact] using
    (le_colourBitRoots_relationStabilizer_inf_of_le_Sym_incidenceTwoRelationMap
      (n := n) (m := m) (O := O) (c := c) hn hm hMiddle hH)

/-- A concrete covariance-failure witness for `h` whose transport permutation
survives as a symmetry of the incidence map built from `R0, R1`. -/
structure IncidenceSymFailureSurvivor
    (m : ℕ) (R0 R1 : Set (BoolSeq n))
    (G K : Subgroup (Equiv.Perm (Fin n))) (h : BoolSeq n → BoolSeq n) where
  occurrence : SymFailureOccurrence G K h
  incidence_survival : occurrence.σ ∈ Sym (incidenceTwoRelationMap (n := n) m R0 R1)

namespace IncidenceSymFailureSurvivor

variable {m : ℕ} {R0 R1 : Set (BoolSeq n)}
variable {G K : Subgroup (Equiv.Perm (Fin n))} {h : BoolSeq n → BoolSeq n}

@[simp] theorem σ_mem_incidenceSym
    (w : IncidenceSymFailureSurvivor (n := n) m R0 R1 G K h) :
    w.occurrence.σ ∈ Sym (incidenceTwoRelationMap (n := n) m R0 R1) :=
  w.incidence_survival

@[simp] theorem σ_mem_relationStabilizer_inf
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    (w : IncidenceSymFailureSurvivor (n := n) m R0 R1 G K h) :
    w.occurrence.σ ∈ relationStabilizer R0 ⊓ relationStabilizer R1 :=
  mem_relationStabilizer_inf_of_mem_Sym_incidenceTwoRelationMap
    (n := n) (m := m) (R0 := R0) (R1 := R1)
    hn hm hMid0 hMid1 w.incidence_survival

end IncidenceSymFailureSurvivor

/-- Proper containment `G < K`, together with an exact symmetry witness for a
binary map `h`, yields a concrete covariance-failure witness whose transport
permutation survives the incidence map for `(R0, R1)`. -/
noncomputable def incidenceSymFailureSurvivorOfSymEqOfLt
    {m : ℕ} {R0 R1 : Set (BoolSeq n)}
    {G K : Subgroup (Equiv.Perm (Fin n))}
    {h : BoolSeq n → BoolSeq n}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMid0 : ∀ x : BoolSeq n, x ∈ R0 → rank x = m)
    (hMid1 : ∀ x : BoolSeq n, x ∈ R1 → rank x = m)
    (hExact : relationStabilizer R0 ⊓ relationStabilizer R1 = K)
    (hGMap : IsGMap G h)
    (hSym : Sym h = G)
    (hProper : G < K) :
    IncidenceSymFailureSurvivor (n := n) m R0 R1 G K h := by
  let occurrence :=
    symFailureOccurrenceOfSymEqOfLt
      (G := G) (H := K) (h := h)
      hGMap hSym hProper
  have hSymInc :
      Sym (incidenceTwoRelationMap (n := n) m R0 R1) = K := by
    rw [Sym_incidenceTwoRelationMap_eq_relationStabilizer_inf_relationStabilizer
      (n := n) (m := m) (R0 := R0) (R1 := R1) hn hm hMid0 hMid1, hExact]
  refine
    { occurrence := occurrence
      incidence_survival := ?_ }
  simpa [hSymInc] using occurrence.σ_mem_overgroup

/-- Colour-packet specialization of `incidenceSymFailureSurvivorOfSymEqOfLt`. -/
noncomputable def colourIncidenceSymFailureSurvivorOfSymEqOfLt
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {G K : Subgroup (Equiv.Perm (Fin n))}
    {h : BoolSeq n → BoolSeq n}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hExact :
      relationStabilizer (colourBit0Root O c) ⊓
        relationStabilizer (colourBit1Root O c) = K)
    (hGMap : IsGMap G h)
    (hSym : Sym h = G)
    (hProper : G < K) :
    IncidenceSymFailureSurvivor
      (n := n) m (colourBit0Root O c) (colourBit1Root O c) G K h :=
  incidenceSymFailureSurvivorOfSymEqOfLt
    (n := n) (m := m)
    (R0 := colourBit0Root O c) (R1 := colourBit1Root O c)
    hn hm
    (middleRank_colourBit0Root (c := c) hMiddle)
    (middleRank_colourBit1Root (c := c) hMiddle)
    hExact hGMap hSym hProper

end PermGroupBoolean.Q2fpf

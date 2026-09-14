import PermGroupBoolean.Q2fpf.FunctionalOrbitGraphFPF
import PermGroupBoolean.Q2fpf.Bridge2Helpers
import PermGroupBoolean.Q2fpf.ClassifiedLabelBank
import PermGroupBoolean.Q2fpf.KActExactCutChain

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- Honest payload built from the selected part of a finite active-label family.
Its value is only semantically constrained on `selectedSource labels`; outside
that domain we reuse `residualValue`. -/
def sourceDisjointCutPayload
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) :
    MarkerCompatiblePayload (n := n) where
  source := selectedSource labels
  value := residualValue labels

@[simp] theorem sourceDisjointCutPayload_source
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) :
    (sourceDisjointCutPayload (n := n) labels).source = selectedSource labels :=
  rfl

@[simp] theorem sourceDisjointCutPayload_value
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) :
    (sourceDisjointCutPayload (n := n) labels).value = residualValue labels :=
  rfl

/-- Source-disjointness is the load-bearing hypothesis making the packed payload
single-valued: every selected edge agrees with the chosen residual value. -/
theorem sourceDisjointCutPayload_literalGraph_eq_selectedGraph
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hDisj : sourcePairwiseDisjoint labels) :
    (sourceDisjointCutPayload (n := n) labels).literalGraph = selectedGraph labels := by
  ext p
  rcases p with ⟨x, y⟩
  change
    (x ∈ selectedSource labels ∧ y = residualValue labels x) ↔
      (x, y) ∈ selectedGraph labels
  constructor
  · rintro ⟨hxSource, hy⟩
    cases hy
    exact selected_value_mem_graph labels hxSource
  · intro hxy
    have hxSource : x ∈ selectedSource labels := by
      rcases hxy with ⟨α, hα, hxSource, _hyValue⟩
      exact ⟨α, hα, hxSource⟩
    have hPacked : (x, residualValue labels x) ∈ selectedGraph labels :=
      selected_value_mem_graph labels hxSource
    have hy : y = residualValue labels x :=
      selected_graph_functional hDisj hxy hPacked
    exact ⟨hxSource, hy⟩

/-- Core transparent adapter: pack a source-disjoint selected literal graph
into `FunctionalOrbitGraphFPFData` using an exact disjoint zero seal. The final
ambient graph exactness is derived from the payload/selected-graph equality. -/
def sourceDisjointCutPacketsFunctionalOrbitGraphFPFData
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hDisj : sourcePairwiseDisjoint labels)
    (hTargetNonzero :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.zero)
    (hTargetNonone :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.one)
    (hTargetNonloop :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1)
    (hTargetNoncomplement :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1.complement)
    (hExact :
      graphStabIn (outsideStab G) (selectedGraph labels) = G)
    (Z : Set (BoolSeq n))
    (hZeroSeal :
      relationStabilizer Z = outsideStab G)
    (hZeroDisjoint :
      Disjoint Z (selectedSource labels))
    (hZeroNotMem : (BoolSeq.zero : BoolSeq n) ∉ Z)
    (hOneMem : (BoolSeq.one : BoolSeq n) ∈ Z) :
    FunctionalOrbitGraphFPFData (n := n) G := by
  refine
    { W := outsideStab G
      subgroup_le_ambient := le_outsideStab G
      payload := sourceDisjointCutPayload (n := n) labels
      ambient_payloadGraphStabilizer_eq := ?_
      Z := Z
      zeroSeal_stabilizer_eq := hZeroSeal
      zero_source_disjoint := hZeroDisjoint
      zero_not_mem := hZeroNotMem
      one_mem := hOneMem
      payload_nonzero := ?_
      payload_nonone := ?_
      payload_nonloop := ?_
      payload_noncomplement := ?_ }
  · simpa [sourceDisjointCutPayload_literalGraph_eq_selectedGraph
      (n := n) labels hDisj] using hExact
  · intro x hxSource
    exact hTargetNonzero (x, residualValue labels x)
      (selected_value_mem_graph labels hxSource)
  · intro x hxSource
    exact hTargetNonone (x, residualValue labels x)
      (selected_value_mem_graph labels hxSource)
  · intro x hxSource
    exact hTargetNonloop (x, residualValue labels x)
      (selected_value_mem_graph labels hxSource)
  · intro x hxSource
    exact hTargetNoncomplement (x, residualValue labels x)
      (selected_value_mem_graph labels hxSource)

/-- Literal endpoint theorem: build the `FunctionalOrbitGraphFPFData` package
from source-disjoint cut packets and then invoke the honest compiler. -/
theorem sourceDisjointCutPackets_fpfRepresentable
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    (labels : List (ActiveFPFLabel G))
    (hDisj : sourcePairwiseDisjoint labels)
    (hTargetNonzero :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.zero)
    (hTargetNonone :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.one)
    (hTargetNonloop :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1)
    (hTargetNoncomplement :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1.complement)
    (hExact :
      graphStabIn (outsideStab G) (selectedGraph labels) = G)
    (Z : Set (BoolSeq n))
    (hZeroSeal :
      relationStabilizer Z = outsideStab G)
    (hZeroDisjoint :
      Disjoint Z (selectedSource labels))
    (hZeroNotMem : (BoolSeq.zero : BoolSeq n) ∉ Z)
    (hOneMem : (BoolSeq.one : BoolSeq n) ∈ Z) :
    FPFRepresentable G := by
  exact
    (sourceDisjointCutPacketsFunctionalOrbitGraphFPFData
      (n := n) (G := G) labels hDisj
      hTargetNonzero hTargetNonone hTargetNonloop hTargetNoncomplement
      hExact Z hZeroSeal hZeroDisjoint hZeroNotMem hOneMem).toFPFRepresentable

/-- Thin convenience wrapper reusing the existing literal-union / named-meet
API to obtain the selected-graph exactness premise required by the core
adapter. This theorem intentionally keeps source-disjointness and zero-seal
exactness explicit. -/
def sourceDisjointCutPacketsFunctionalOrbitGraphFPFData_of_listNamedMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (hNonempty : labels ≠ [])
    (hDisj : sourcePairwiseDisjoint labels)
    (hSep : LiteralUnionSeparation (G := G) labels)
    (hMeet : listNamedMeet labels = G)
    (hTargetNonzero :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.zero)
    (hTargetNonone :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.one)
    (hTargetNonloop :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1)
    (hTargetNoncomplement :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1.complement)
    (Z : Set (BoolSeq n))
    (hZeroSeal :
      relationStabilizer Z = outsideStab G)
    (hZeroDisjoint :
      Disjoint Z (selectedSource labels))
    (hZeroNotMem : (BoolSeq.zero : BoolSeq n) ∉ Z)
    (hOneMem : (BoolSeq.one : BoolSeq n) ∈ Z) :
    FunctionalOrbitGraphFPFData (n := n) G := by
  refine sourceDisjointCutPacketsFunctionalOrbitGraphFPFData
    (n := n) (G := G) labels hDisj
    hTargetNonzero hTargetNonone hTargetNonloop hTargetNoncomplement
    ?_ Z hZeroSeal hZeroDisjoint hZeroNotMem hOneMem
  rw [graphStabIn_selectedGraph_eq_listNamedMeet
    (G := G) labels hNonempty hSep]
  exact hMeet

/-- Named-meet variant of the literal endpoint theorem. -/
theorem sourceDisjointCutPackets_fpfRepresentable_of_listNamedMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    (labels : List (ActiveFPFLabel G))
    (hNonempty : labels ≠ [])
    (hDisj : sourcePairwiseDisjoint labels)
    (hSep : LiteralUnionSeparation (G := G) labels)
    (hMeet : listNamedMeet labels = G)
    (hTargetNonzero :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.zero)
    (hTargetNonone :
      ∀ p ∈ selectedGraph labels, p.2 ≠ BoolSeq.one)
    (hTargetNonloop :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1)
    (hTargetNoncomplement :
      ∀ p ∈ selectedGraph labels, p.2 ≠ p.1.complement)
    (Z : Set (BoolSeq n))
    (hZeroSeal :
      relationStabilizer Z = outsideStab G)
    (hZeroDisjoint :
      Disjoint Z (selectedSource labels))
    (hZeroNotMem : (BoolSeq.zero : BoolSeq n) ∉ Z)
    (hOneMem : (BoolSeq.one : BoolSeq n) ∈ Z) :
    FPFRepresentable G := by
  exact
    (sourceDisjointCutPacketsFunctionalOrbitGraphFPFData_of_listNamedMeet
      (n := n) (G := G) labels hNonempty hDisj hSep hMeet
      hTargetNonzero hTargetNonone hTargetNonloop hTargetNoncomplement
      Z hZeroSeal hZeroDisjoint hZeroNotMem hOneMem).toFPFRepresentable

namespace KActExactCutChain

/-- The explicit active-label list carried by a `KActExactCutChain`. -/
def selectedLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (c : KActExactCutChain (n := n) G) :
    List (ActiveFPFLabel G) :=
  List.ofFn c.label

@[simp] theorem length_selectedLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (c : KActExactCutChain (n := n) G) :
    c.selectedLabels.length = c.m := by
  simp [selectedLabels]

/-- Thin chain-to-adapter wrapper. The chain contributes the concrete active
labels; the caller still supplies the genuinely extra hypotheses that the chain
does not entail, namely source-disjointness, selected-graph exactness, and the
exact disjoint zero seal. -/
def toFunctionalOrbitGraphFPFData_of_selectedLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (c : KActExactCutChain (n := n) G)
    (hDisj : sourcePairwiseDisjoint c.selectedLabels)
    (hTargetNonzero :
      ∀ p ∈ selectedGraph c.selectedLabels, p.2 ≠ BoolSeq.zero)
    (hTargetNonone :
      ∀ p ∈ selectedGraph c.selectedLabels, p.2 ≠ BoolSeq.one)
    (hTargetNonloop :
      ∀ p ∈ selectedGraph c.selectedLabels, p.2 ≠ p.1)
    (hTargetNoncomplement :
      ∀ p ∈ selectedGraph c.selectedLabels, p.2 ≠ p.1.complement)
    (hExact :
      graphStabIn (outsideStab G) (selectedGraph c.selectedLabels) = G)
    (Z : Set (BoolSeq n))
    (hZeroSeal :
      relationStabilizer Z = outsideStab G)
    (hZeroDisjoint :
      Disjoint Z (selectedSource c.selectedLabels))
    (hZeroNotMem : (BoolSeq.zero : BoolSeq n) ∉ Z)
    (hOneMem : (BoolSeq.one : BoolSeq n) ∈ Z) :
    FunctionalOrbitGraphFPFData (n := n) G :=
  sourceDisjointCutPacketsFunctionalOrbitGraphFPFData
    (n := n) (G := G) c.selectedLabels hDisj
    hTargetNonzero hTargetNonone hTargetNonloop hTargetNoncomplement
    hExact Z hZeroSeal hZeroDisjoint hZeroNotMem hOneMem

/-- Literal FPF endpoint for the selected-label list extracted from a
`KActExactCutChain`. -/
theorem toFPFRepresentable_of_selectedLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    (c : KActExactCutChain (n := n) G)
    (hDisj : sourcePairwiseDisjoint c.selectedLabels)
    (hTargetNonzero :
      ∀ p ∈ selectedGraph c.selectedLabels, p.2 ≠ BoolSeq.zero)
    (hTargetNonone :
      ∀ p ∈ selectedGraph c.selectedLabels, p.2 ≠ BoolSeq.one)
    (hTargetNonloop :
      ∀ p ∈ selectedGraph c.selectedLabels, p.2 ≠ p.1)
    (hTargetNoncomplement :
      ∀ p ∈ selectedGraph c.selectedLabels, p.2 ≠ p.1.complement)
    (hExact :
      graphStabIn (outsideStab G) (selectedGraph c.selectedLabels) = G)
    (Z : Set (BoolSeq n))
    (hZeroSeal :
      relationStabilizer Z = outsideStab G)
    (hZeroDisjoint :
      Disjoint Z (selectedSource c.selectedLabels))
    (hZeroNotMem : (BoolSeq.zero : BoolSeq n) ∉ Z)
    (hOneMem : (BoolSeq.one : BoolSeq n) ∈ Z) :
    FPFRepresentable G := by
  exact
    (c.toFunctionalOrbitGraphFPFData_of_selectedLabels hDisj
      hTargetNonzero hTargetNonone hTargetNonloop hTargetNoncomplement
      hExact Z hZeroSeal hZeroDisjoint hZeroNotMem hOneMem).toFPFRepresentable

end KActExactCutChain

end

end PermGroupBoolean.Q2fpf

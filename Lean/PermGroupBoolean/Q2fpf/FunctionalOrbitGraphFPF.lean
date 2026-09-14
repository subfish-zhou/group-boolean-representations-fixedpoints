import PermGroupBoolean.Q2fpf.MarkerCompatibleOvergroupIntersection
import PermGroupBoolean.Q2fpf.NormalOrbitPairTotalFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open NormalOrbitPairTotalFPFData

variable {n : ℕ}

namespace MarkerCompatiblePayload

theorem source_mem_of_mem_graphStabIn
    {U : Subgroup (Equiv.Perm (Fin n))}
    {p : MarkerCompatiblePayload (n := n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn U p.literalGraph) {x : BoolSeq n}
    (hx : x ∈ p.source) :
    x.rightAct σ ∈ p.source := by
  have hForward := (graphStabIn_mem_iff U p.literalGraph σ).1 hσ |>.2.1
  have hMem : (x, p.value x) ∈ p.literalGraph := by
    exact ⟨hx, rfl⟩
  exact (hForward (x, p.value x) hMem).1

theorem value_rightAct_of_mem_graphStabIn
    {U : Subgroup (Equiv.Perm (Fin n))}
    {p : MarkerCompatiblePayload (n := n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn U p.literalGraph) {x : BoolSeq n}
    (hx : x ∈ p.source) :
    p.value (x.rightAct σ) = (p.value x).rightAct σ := by
  have hForward := (graphStabIn_mem_iff U p.literalGraph σ).1 hσ |>.2.1
  have hMem : (x, p.value x) ∈ p.literalGraph := by
    exact ⟨hx, rfl⟩
  exact (hForward (x, p.value x) hMem).2.symm

theorem source_mem_iff_rightAct_mem_of_mem_graphStabIn
    {U : Subgroup (Equiv.Perm (Fin n))}
    {p : MarkerCompatiblePayload (n := n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn U p.literalGraph) (x : BoolSeq n) :
    x ∈ p.source ↔ x.rightAct σ ∈ p.source := by
  constructor
  · exact source_mem_of_mem_graphStabIn hσ
  · intro hxσ
    have hBackward := (graphStabIn_mem_iff U p.literalGraph σ).1 hσ |>.2.2
    have hMem : (x.rightAct σ, p.value (x.rightAct σ)) ∈ p.literalGraph := by
      exact ⟨hxσ, rfl⟩
    have hBack :
        ((x.rightAct σ).rightAct σ⁻¹,
          (p.value (x.rightAct σ)).rightAct σ⁻¹) ∈ p.literalGraph :=
      hBackward (x.rightAct σ, p.value (x.rightAct σ)) hMem
    simpa [← BoolSeq.rightAct_mul] using hBack.1

end MarkerCompatiblePayload

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa [BoolSeq.rightAct] using h

/-- Honest total compiler from an exact payload graph inside an ambient
overgroup `W`, cut down by an exact zero seal. The final exact symmetry
theorem is derived, never assumed. -/
structure FunctionalOrbitGraphFPFData
    (G : Subgroup (Equiv.Perm (Fin n))) where
  W : Subgroup (Equiv.Perm (Fin n))
  subgroup_le_ambient : G ≤ W
  payload : MarkerCompatiblePayload (n := n)
  ambient_payloadGraphStabilizer_eq :
    graphStabIn W payload.literalGraph = G
  Z : Set (BoolSeq n)
  zeroSeal_stabilizer_eq : relationStabilizer Z = W
  zero_source_disjoint : Disjoint Z payload.source
  zero_not_mem : (BoolSeq.zero : BoolSeq n) ∉ Z
  one_mem : (BoolSeq.one : BoolSeq n) ∈ Z
  payload_nonzero : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.zero
  payload_nonone : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.one
  payload_nonloop : ∀ x ∈ payload.source, payload.value x ≠ x
  payload_noncomplement : ∀ x ∈ payload.source, payload.value x ≠ x.complement

namespace FunctionalOrbitGraphFPFData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable (d : FunctionalOrbitGraphFPFData (n := n) G)

noncomputable def compiledMap : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hxZ : x ∈ d.Z then BoolSeq.zero
    else if hxS : x ∈ d.payload.source then d.payload.value x
    else endpointComplement x

@[simp] theorem compiledMap_of_mem_Z {x : BoolSeq n} (hxZ : x ∈ d.Z) :
    d.compiledMap x = BoolSeq.zero := by
  simp [compiledMap, hxZ]

@[simp] theorem compiledMap_of_not_mem_Z_of_mem_source {x : BoolSeq n}
    (hxZ : x ∉ d.Z) (hxS : x ∈ d.payload.source) :
    d.compiledMap x = d.payload.value x := by
  simp [compiledMap, hxZ, hxS]

@[simp] theorem compiledMap_of_not_mem_Z_of_not_mem_source {x : BoolSeq n}
    (hxZ : x ∉ d.Z) (hxS : x ∉ d.payload.source) :
    d.compiledMap x = endpointComplement x := by
  simp [compiledMap, hxZ, hxS]

theorem source_not_mem_zeroSeal {x : BoolSeq n} (hxS : x ∈ d.payload.source) :
    x ∉ d.Z := by
  intro hxZ
  exact (Set.disjoint_left.mp d.zero_source_disjoint hxZ hxS).elim

theorem zeroSeal_not_mem_source {x : BoolSeq n} (hxZ : x ∈ d.Z) :
    x ∉ d.payload.source := by
  exact Set.disjoint_left.mp d.zero_source_disjoint hxZ

theorem subgroup_le_payloadGraphStabilizerInAmbient :
    G ≤ graphStabIn d.W d.payload.literalGraph := by
  intro σ hσ
  rw [d.ambient_payloadGraphStabilizer_eq]
  exact hσ

theorem subgroup_le_relationStabilizer_zeroSeal :
    G ≤ relationStabilizer d.Z := by
  intro σ hσ
  rw [d.zeroSeal_stabilizer_eq]
  exact d.subgroup_le_ambient hσ

theorem payload_source_mem_of_mem_subgroup
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) {x : BoolSeq n}
    (hx : x ∈ d.payload.source) :
    x.rightAct σ ∈ d.payload.source := by
  exact MarkerCompatiblePayload.source_mem_of_mem_graphStabIn
    (d.subgroup_le_payloadGraphStabilizerInAmbient hσ) hx

theorem payload_value_rightAct_of_mem_subgroup
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) {x : BoolSeq n}
    (hx : x ∈ d.payload.source) :
    d.payload.value (x.rightAct σ) = (d.payload.value x).rightAct σ := by
  exact MarkerCompatiblePayload.value_rightAct_of_mem_graphStabIn
    (d.subgroup_le_payloadGraphStabilizerInAmbient hσ) hx

theorem payload_source_mem_iff_rightAct_mem_of_mem_subgroup
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (x : BoolSeq n) :
    x ∈ d.payload.source ↔ x.rightAct σ ∈ d.payload.source := by
  exact MarkerCompatiblePayload.source_mem_iff_rightAct_mem_of_mem_graphStabIn
    (d.subgroup_le_payloadGraphStabilizerInAmbient hσ) x

theorem compiledMap_G_equivariant
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (x : BoolSeq n) :
    d.compiledMap (x.rightAct σ) = (d.compiledMap x).rightAct σ := by
  have hσZ : σ ∈ relationStabilizer d.Z :=
    d.subgroup_le_relationStabilizer_zeroSeal hσ
  have hZiff : x ∈ d.Z ↔ x.rightAct σ ∈ d.Z := hσZ x
  have hSiff : x ∈ d.payload.source ↔ x.rightAct σ ∈ d.payload.source :=
    d.payload_source_mem_iff_rightAct_mem_of_mem_subgroup hσ x
  by_cases hxZ : x ∈ d.Z
  · have hxσZ : x.rightAct σ ∈ d.Z := hZiff.1 hxZ
    simp [d.compiledMap_of_mem_Z hxZ, d.compiledMap_of_mem_Z hxσZ]
  · by_cases hxS : x ∈ d.payload.source
    · have hxσZ : x.rightAct σ ∉ d.Z := by
        intro hxσZ
        exact hxZ (hZiff.2 hxσZ)
      have hxσS : x.rightAct σ ∈ d.payload.source := hSiff.1 hxS
      calc
        d.compiledMap (x.rightAct σ)
            = d.payload.value (x.rightAct σ) := by
                simp [d.compiledMap_of_not_mem_Z_of_mem_source hxσZ hxσS]
        _ = (d.payload.value x).rightAct σ :=
              d.payload_value_rightAct_of_mem_subgroup hσ hxS
        _ = (d.compiledMap x).rightAct σ := by
              simp [d.compiledMap_of_not_mem_Z_of_mem_source hxZ hxS]
    · have hxσZ : x.rightAct σ ∉ d.Z := by
        intro hxσZ
        exact hxZ (hZiff.2 hxσZ)
      have hxσS : x.rightAct σ ∉ d.payload.source := by
        intro hxσS
        exact hxS (hSiff.2 hxσS)
      calc
        d.compiledMap (x.rightAct σ)
            = endpointComplement (x.rightAct σ) := by
                simp [d.compiledMap_of_not_mem_Z_of_not_mem_source hxσZ hxσS]
        _ = (endpointComplement x).rightAct σ := endpointComplement_rightAct x σ
        _ = (d.compiledMap x).rightAct σ := by
              simp [d.compiledMap_of_not_mem_Z_of_not_mem_source hxZ hxS]

theorem subgroup_le_Sym_compiledMap :
    G ≤ Sym d.compiledMap := by
  intro σ hσ
  exact d.compiledMap_G_equivariant hσ

theorem compiledMap_fixedPointFree [NeZero n] :
    FixedPointFree d.compiledMap := by
  intro x
  by_cases hxZ : x ∈ d.Z
  · have hx0 : x ≠ BoolSeq.zero := by
      intro hx0
      exact d.zero_not_mem (hx0 ▸ hxZ)
    simpa [d.compiledMap_of_mem_Z hxZ, eq_comm] using hx0
  · by_cases hxS : x ∈ d.payload.source
    · rw [d.compiledMap_of_not_mem_Z_of_mem_source hxZ hxS]
      exact d.payload_nonloop x hxS
    · rw [d.compiledMap_of_not_mem_Z_of_not_mem_source hxZ hxS]
      exact endpointComplement_ne_self (n := n) x

theorem zeroFibre_compiledMap_eq [NeZero n] :
    zeroFibre d.compiledMap = d.Z := by
  ext x
  constructor
  · intro hx0
    rw [zeroFibre] at hx0
    by_cases hxZ : x ∈ d.Z
    · exact hxZ
    · by_cases hxS : x ∈ d.payload.source
      · exact False.elim <| d.payload_nonzero x hxS <|
          by simpa [d.compiledMap_of_not_mem_Z_of_mem_source hxZ hxS] using hx0
      · have hBg : endpointComplement x = BoolSeq.zero := by
          simpa [d.compiledMap_of_not_mem_Z_of_not_mem_source hxZ hxS] using hx0
        have hOne : x = BoolSeq.one := (endpointComplement_eq_zero_iff (n := n)).1 hBg
        exact False.elim (hxZ (hOne ▸ d.one_mem))
  · intro hxZ
    rw [zeroFibre]
    exact d.compiledMap_of_mem_Z hxZ

theorem relationStabilizer_zeroFibre_eq_ambient [NeZero n] :
    relationStabilizer (zeroFibre d.compiledMap) = d.W := by
  rw [d.zeroFibre_compiledMap_eq, d.zeroSeal_stabilizer_eq]

theorem Sym_compiledMap_le_ambient [NeZero n] :
    Sym d.compiledMap ≤ d.W := by
  intro σ hσ
  have hZero :
      σ ∈ relationStabilizer (zeroFibre d.compiledMap) :=
    (Sym_le_relationStabilizer_zeroFibre d.compiledMap) hσ
  rw [d.relationStabilizer_zeroFibre_eq_ambient] at hZero
  exact hZero

theorem visibleGraph_compiledMap_eq_literalGraph :
    discrepancyGraph d.compiledMap = d.payload.literalGraph := by
  ext q
  constructor
  · rintro ⟨hEval, hNonzero, hNonloop, hNoncomp⟩
    by_cases hqZ : q.1 ∈ d.Z
    · have hq2zero : q.2 = BoolSeq.zero := hEval.symm.trans (d.compiledMap_of_mem_Z hqZ)
      exact False.elim (hNonzero hq2zero)
    · by_cases hqS : q.1 ∈ d.payload.source
      · exact ⟨hqS, hEval.symm.trans (d.compiledMap_of_not_mem_Z_of_mem_source hqZ hqS)⟩
      · by_cases hq0 : q.1 = BoolSeq.zero
        · have hq2comp : q.2 = q.1.complement := by
            have h0Z : (BoolSeq.zero : BoolSeq n) ∉ d.Z := by
              simpa [hq0] using hqZ
            have h0S : (BoolSeq.zero : BoolSeq n) ∉ d.payload.source := by
              simpa [hq0] using hqS
            have hq2one : q.2 = BoolSeq.one := by
              rw [hq0] at hEval
              rw [d.compiledMap_of_not_mem_Z_of_not_mem_source h0Z h0S] at hEval
              simpa using hEval.symm
            rw [hq0]
            simpa using hq2one
          exact False.elim (hNoncomp hq2comp)
        · have hq2comp : q.2 = q.1.complement := by
            rw [d.compiledMap_of_not_mem_Z_of_not_mem_source hqZ hqS,
              endpointComplement_of_ne_zero hq0] at hEval
            exact hEval.symm
          exact False.elim (hNoncomp hq2comp)
  · rintro ⟨hqSource, hqValue⟩
    have hqZ : q.1 ∉ d.Z := d.source_not_mem_zeroSeal hqSource
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (d.compiledMap_of_not_mem_Z_of_mem_source hqZ hqSource).trans hqValue.symm
    · simpa [hqValue] using d.payload_nonzero q.1 hqSource
    · simpa [hqValue] using d.payload_nonloop q.1 hqSource
    · simpa [hqValue] using d.payload_noncomplement q.1 hqSource

theorem Sym_compiledMap_eq [NeZero n] :
    Sym d.compiledMap = G := by
  apply le_antisymm
  · intro σ hσ
    have hσW : σ ∈ d.W := d.Sym_compiledMap_le_ambient hσ
    have hForward :
        preservesPairwise d.payload.literalGraph σ := by
      simpa [d.visibleGraph_compiledMap_eq_literalGraph] using
        (preservesPairwise_discrepancyGraph_of_mem_Sym hσ)
    have hBackward :
        preservesPairwise d.payload.literalGraph σ⁻¹ := by
      have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
      simpa [d.visibleGraph_compiledMap_eq_literalGraph] using
        (preservesPairwise_discrepancyGraph_of_mem_Sym hσinv)
    have hGraph : σ ∈ graphStabIn d.W d.payload.literalGraph :=
      ⟨hσW, hForward, hBackward⟩
    rw [d.ambient_payloadGraphStabilizer_eq] at hGraph
    exact hGraph
  · exact d.subgroup_le_Sym_compiledMap

theorem toFPFRepresentable [NeZero n]
    (d : FunctionalOrbitGraphFPFData (n := n) G) :
    FPFRepresentable G := by
  exact ⟨
    FunctionalOrbitGraphFPFData.compiledMap d,
    FunctionalOrbitGraphFPFData.Sym_compiledMap_eq d,
    FunctionalOrbitGraphFPFData.compiledMap_fixedPointFree d⟩

end FunctionalOrbitGraphFPFData

end PermGroupBoolean.Q2fpf

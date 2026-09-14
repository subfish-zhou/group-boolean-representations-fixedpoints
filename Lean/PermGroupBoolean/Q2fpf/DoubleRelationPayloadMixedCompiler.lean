import PermGroupBoolean.Q2fpf.FunctionalOrbitGraphFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open NormalOrbitPairTotalFPFData

variable {n : ℕ}

def nonOneDiscrepancyGraph (f : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {q | q ∈ discrepancyGraph f ∧ q.2 ≠ BoolSeq.one}

@[simp] theorem mem_nonOneDiscrepancyGraph {f : BoolSeq n → BoolSeq n}
    {x y : BoolSeq n} :
    (x, y) ∈ nonOneDiscrepancyGraph f ↔
      (x, y) ∈ discrepancyGraph f ∧ y ≠ BoolSeq.one := Iff.rfl

theorem preservesPairwise_nonOneDiscrepancyGraph_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) :
    preservesPairwise (nonOneDiscrepancyGraph f) σ := by
  intro q hq
  refine ⟨preservesPairwise_discrepancyGraph_of_mem_Sym hσ q hq.1, ?_⟩
  intro hOne
  exact hq.2 ((rightAct_eq_one_iff q.2 σ).1 hOne)

structure DoubleRelationPayloadMixedCompilerData where
  Z0 : Set (BoolSeq n)
  Z1 : Set (BoolSeq n)
  payload : MarkerCompatiblePayload (n := n)
  H : Subgroup (Equiv.Perm (Fin n))
  G : Subgroup (Equiv.Perm (Fin n))
  zero_not_mem_Z0 : (BoolSeq.zero : BoolSeq n) ∉ Z0
  one_mem_Z0 : (BoolSeq.one : BoolSeq n) ∈ Z0
  zero_mem_Z1 : (BoolSeq.zero : BoolSeq n) ∈ Z1
  one_not_mem_Z1 : (BoolSeq.one : BoolSeq n) ∉ Z1
  Z0Z1_disjoint : Disjoint Z0 Z1
  Z0_payload_disjoint : Disjoint Z0 payload.source
  Z1_payload_disjoint : Disjoint Z1 payload.source
  payload_nonzero : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.zero
  payload_nonone : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.one
  payload_nonloop : ∀ x ∈ payload.source, payload.value x ≠ x
  payload_noncomplement : ∀ x ∈ payload.source, payload.value x ≠ x.complement
  relation_pair_le_H :
    relationStabilizer Z0 ⊓ relationStabilizer Z1 ≤ H
  G_le_relationStabilizer_Z0 : G ≤ relationStabilizer Z0
  G_le_relationStabilizer_Z1 : G ≤ relationStabilizer Z1
  G_le_graphStabIn_payload :
    G ≤ graphStabIn H payload.literalGraph

namespace DoubleRelationPayloadMixedCompilerData

variable (d : DoubleRelationPayloadMixedCompilerData (n := n))

theorem neZero (d : DoubleRelationPayloadMixedCompilerData (n := n)) : NeZero n := by
  refine ⟨?_⟩
  intro hn0
  cases hn0
  have h01 : (BoolSeq.zero : BoolSeq 0) = BoolSeq.one := by
    funext i
    exact False.elim (Fin.elim0 i)
  have hOneZ1 : (BoolSeq.one : BoolSeq 0) ∈ d.Z1 := by
    simpa [h01] using d.zero_mem_Z1
  exact (Set.disjoint_left.mp d.Z0Z1_disjoint d.one_mem_Z0 hOneZ1).elim

noncomputable def finalMap : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx0 : x ∈ d.Z0 then BoolSeq.zero
    else if hx1 : x ∈ d.Z1 then BoolSeq.one
    else if hxS : x ∈ d.payload.source then d.payload.value x
    else endpointComplement x

@[simp] theorem finalMap_of_mem_Z0 {x : BoolSeq n} (hx0 : x ∈ d.Z0) :
    d.finalMap x = BoolSeq.zero := by
  simp [finalMap, hx0]

@[simp] theorem finalMap_of_not_mem_Z0_of_mem_Z1 {x : BoolSeq n}
    (hx0 : x ∉ d.Z0) (hx1 : x ∈ d.Z1) :
    d.finalMap x = BoolSeq.one := by
  simp [finalMap, hx0, hx1]

@[simp] theorem finalMap_of_not_mem_Z0_of_not_mem_Z1_of_mem_source {x : BoolSeq n}
    (hx0 : x ∉ d.Z0) (hx1 : x ∉ d.Z1) (hxS : x ∈ d.payload.source) :
    d.finalMap x = d.payload.value x := by
  simp [finalMap, hx0, hx1, hxS]

@[simp] theorem finalMap_of_not_mem_Z0_of_not_mem_Z1_of_not_mem_source
    {x : BoolSeq n} (hx0 : x ∉ d.Z0) (hx1 : x ∉ d.Z1) (hxS : x ∉ d.payload.source) :
    d.finalMap x = endpointComplement x := by
  simp [finalMap, hx0, hx1, hxS]

theorem Z0_not_mem_Z1 {x : BoolSeq n} (hx0 : x ∈ d.Z0) : x ∉ d.Z1 := by
  exact (Set.disjoint_left.mp d.Z0Z1_disjoint hx0)

theorem Z1_not_mem_Z0 {x : BoolSeq n} (hx1 : x ∈ d.Z1) : x ∉ d.Z0 := by
  intro hx0
  exact (Set.disjoint_left.mp d.Z0Z1_disjoint hx0 hx1).elim

theorem Z0_not_mem_source {x : BoolSeq n} (hx0 : x ∈ d.Z0) : x ∉ d.payload.source := by
  exact (Set.disjoint_left.mp d.Z0_payload_disjoint hx0)

theorem Z1_not_mem_source {x : BoolSeq n} (hx1 : x ∈ d.Z1) : x ∉ d.payload.source := by
  exact (Set.disjoint_left.mp d.Z1_payload_disjoint hx1)

theorem source_not_mem_Z0 {x : BoolSeq n} (hxS : x ∈ d.payload.source) : x ∉ d.Z0 := by
  intro hx0
  exact (Set.disjoint_left.mp d.Z0_payload_disjoint hx0 hxS).elim

theorem source_not_mem_Z1 {x : BoolSeq n} (hxS : x ∈ d.payload.source) : x ∉ d.Z1 := by
  intro hx1
  exact (Set.disjoint_left.mp d.Z1_payload_disjoint hx1 hxS).elim

theorem zero_not_mem_source : (BoolSeq.zero : BoolSeq n) ∉ d.payload.source := by
  exact d.Z1_not_mem_source d.zero_mem_Z1

theorem one_not_mem_source : (BoolSeq.one : BoolSeq n) ∉ d.payload.source := by
  exact d.Z0_not_mem_source d.one_mem_Z0

@[simp] theorem finalMap_zero :
    d.finalMap (BoolSeq.zero : BoolSeq n) = BoolSeq.one := by
  simp [finalMap, d.zero_not_mem_Z0, d.zero_mem_Z1]

@[simp] theorem finalMap_one :
    d.finalMap (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
  simp [finalMap, d.one_mem_Z0]

theorem finalMap_eq_zero_iff {x : BoolSeq n} :
    d.finalMap x = BoolSeq.zero ↔ x ∈ d.Z0 := by
  letI : NeZero n := d.neZero
  constructor
  · intro hx
    by_cases hx0 : x ∈ d.Z0
    · exact hx0
    · by_cases hx1 : x ∈ d.Z1
      · have honezero : (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
          simpa [d.finalMap_of_not_mem_Z0_of_mem_Z1 hx0 hx1] using hx
        exact False.elim ((one_ne_zero (n := n)) honezero)
      · by_cases hxS : x ∈ d.payload.source
        · exact False.elim ((d.payload_nonzero x hxS)
            (by
              simpa [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_mem_source hx0 hx1 hxS]
                using hx))
        · have hBg : endpointComplement x = BoolSeq.zero := by
            simpa [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_not_mem_source hx0 hx1 hxS]
              using hx
          have hxOne : x = BoolSeq.one := (endpointComplement_eq_zero_iff (n := n)).1 hBg
          exact False.elim (hx0 (hxOne ▸ d.one_mem_Z0))
  · intro hx0
    exact d.finalMap_of_mem_Z0 hx0

theorem finalMap_eq_one_iff {x : BoolSeq n} :
    d.finalMap x = BoolSeq.one ↔ x ∈ d.Z1 := by
  letI : NeZero n := d.neZero
  constructor
  · intro hx
    by_cases hx0 : x ∈ d.Z0
    · have hzeroone : (BoolSeq.zero : BoolSeq n) = BoolSeq.one := by
        simpa [d.finalMap_of_mem_Z0 hx0] using hx
      exact False.elim ((one_ne_zero (n := n)) hzeroone.symm)
    · by_cases hx1 : x ∈ d.Z1
      · exact hx1
      · by_cases hxS : x ∈ d.payload.source
        · exact False.elim ((d.payload_nonone x hxS)
            (by
              simpa [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_mem_source hx0 hx1 hxS]
                using hx))
        · have hBg : endpointComplement x = BoolSeq.one := by
            simpa [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_not_mem_source hx0 hx1 hxS]
              using hx
          have hxZero : x = BoolSeq.zero := (endpointComplement_eq_one_iff).1 hBg
          exact False.elim (hx1 (hxZero ▸ d.zero_mem_Z1))
  · intro hx1
    exact d.finalMap_of_not_mem_Z0_of_mem_Z1 (d.Z1_not_mem_Z0 hx1) hx1

theorem finalMap_fixedPointFree :
    FixedPointFree d.finalMap := by
  letI : NeZero n := d.neZero
  intro x
  by_cases hx0 : x ∈ d.Z0
  · have hxne : x ≠ BoolSeq.zero := by
      intro hxZero
      exact d.zero_not_mem_Z0 (hxZero ▸ hx0)
    simpa [d.finalMap_of_mem_Z0 hx0, eq_comm] using hxne
  · by_cases hx1 : x ∈ d.Z1
    · have hxne : x ≠ BoolSeq.one := by
        intro hxOne
        exact d.one_not_mem_Z1 (hxOne ▸ hx1)
      simpa [d.finalMap_of_not_mem_Z0_of_mem_Z1 hx0 hx1, eq_comm] using hxne
    · by_cases hxS : x ∈ d.payload.source
      · rw [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_mem_source hx0 hx1 hxS]
        exact d.payload_nonloop x hxS
      · rw [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_not_mem_source hx0 hx1 hxS]
        exact endpointComplement_ne_self (n := n) x

theorem finalMap_isGMap_of_le
    {K : Subgroup (Equiv.Perm (Fin n))}
    (hK0 : K ≤ relationStabilizer d.Z0)
    (hK1 : K ≤ relationStabilizer d.Z1)
    (hKPayload : K ≤ graphStabIn d.H d.payload.literalGraph) :
    IsGMap K d.finalMap := by
  intro σ hσ x
  have hσ0 : σ ∈ relationStabilizer d.Z0 := hK0 hσ
  have hσ1 : σ ∈ relationStabilizer d.Z1 := hK1 hσ
  have hσPayload : σ ∈ graphStabIn d.H d.payload.literalGraph := hKPayload hσ
  have h0iff : x ∈ d.Z0 ↔ x.rightAct σ ∈ d.Z0 := hσ0 x
  have h1iff : x ∈ d.Z1 ↔ x.rightAct σ ∈ d.Z1 := hσ1 x
  have hSiff :
      x ∈ d.payload.source ↔ x.rightAct σ ∈ d.payload.source :=
    MarkerCompatiblePayload.source_mem_iff_rightAct_mem_of_mem_graphStabIn hσPayload x
  by_cases hx0 : x ∈ d.Z0
  · have hxσ0 : x.rightAct σ ∈ d.Z0 := h0iff.1 hx0
    simp [d.finalMap_of_mem_Z0 hx0, d.finalMap_of_mem_Z0 hxσ0]
  · by_cases hx1 : x ∈ d.Z1
    · have hxσ0 : x.rightAct σ ∉ d.Z0 := by
        intro hxσ0
        exact hx0 (h0iff.2 hxσ0)
      have hxσ1 : x.rightAct σ ∈ d.Z1 := h1iff.1 hx1
      simp [d.finalMap_of_not_mem_Z0_of_mem_Z1 hx0 hx1,
        d.finalMap_of_not_mem_Z0_of_mem_Z1 hxσ0 hxσ1]
    · by_cases hxS : x ∈ d.payload.source
      · have hxσ0 : x.rightAct σ ∉ d.Z0 := by
          intro hxσ0
          exact hx0 (h0iff.2 hxσ0)
        have hxσ1 : x.rightAct σ ∉ d.Z1 := by
          intro hxσ1
          exact hx1 (h1iff.2 hxσ1)
        have hxσS : x.rightAct σ ∈ d.payload.source := hSiff.1 hxS
        calc
          d.finalMap (x.rightAct σ)
              = d.payload.value (x.rightAct σ) := by
                  simp [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_mem_source
                    hxσ0 hxσ1 hxσS]
          _ = (d.payload.value x).rightAct σ :=
                MarkerCompatiblePayload.value_rightAct_of_mem_graphStabIn hσPayload hxS
          _ = (d.finalMap x).rightAct σ := by
                simp [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_mem_source hx0 hx1 hxS]
      · have hxσ0 : x.rightAct σ ∉ d.Z0 := by
          intro hxσ0
          exact hx0 (h0iff.2 hxσ0)
        have hxσ1 : x.rightAct σ ∉ d.Z1 := by
          intro hxσ1
          exact hx1 (h1iff.2 hxσ1)
        have hxσS : x.rightAct σ ∉ d.payload.source := by
          intro hxσS
          exact hxS (hSiff.2 hxσS)
        calc
          d.finalMap (x.rightAct σ)
              = endpointComplement (x.rightAct σ) := by
                  simp [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_not_mem_source
                    hxσ0 hxσ1 hxσS]
          _ = (endpointComplement x).rightAct σ := endpointComplement_rightAct x σ
          _ = (d.finalMap x).rightAct σ := by
                simp [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_not_mem_source hx0 hx1 hxS]

theorem finalMap_isGMap :
    IsGMap d.G d.finalMap := by
  exact d.finalMap_isGMap_of_le
    d.G_le_relationStabilizer_Z0
    d.G_le_relationStabilizer_Z1
    d.G_le_graphStabIn_payload

theorem zeroFibre_finalMap_eq :
    zeroFibre d.finalMap = d.Z0 := by
  ext x
  rw [zeroFibre]
  exact d.finalMap_eq_zero_iff

theorem oneFibre_finalMap_eq :
    {x : BoolSeq n | d.finalMap x = BoolSeq.one} = d.Z1 := by
  ext x
  exact d.finalMap_eq_one_iff

theorem mem_Z0_rightAct_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap) {x : BoolSeq n}
    (hx0 : x ∈ d.Z0) :
    x.rightAct σ ∈ d.Z0 := by
  have hxEval : d.finalMap x = BoolSeq.zero := (d.finalMap_eq_zero_iff).2 hx0
  have hxσEval : d.finalMap (x.rightAct σ) = BoolSeq.zero := by
    calc
      d.finalMap (x.rightAct σ)
          = (d.finalMap x).rightAct σ := hσ x
      _ = BoolSeq.zero := by simp [hxEval]
  exact (d.finalMap_eq_zero_iff).1 hxσEval

theorem mem_Z1_rightAct_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap) {x : BoolSeq n}
    (hx1 : x ∈ d.Z1) :
    x.rightAct σ ∈ d.Z1 := by
  have hxEval : d.finalMap x = BoolSeq.one := (d.finalMap_eq_one_iff).2 hx1
  have hxσEval : d.finalMap (x.rightAct σ) = BoolSeq.one := by
    calc
      d.finalMap (x.rightAct σ)
          = (d.finalMap x).rightAct σ := hσ x
      _ = BoolSeq.one := by simp [hxEval]
  exact (d.finalMap_eq_one_iff).1 hxσEval

theorem symm_le_relationStabilizer_Z0
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap) :
    σ ∈ relationStabilizer d.Z0 := by
  intro x
  constructor
  · exact d.mem_Z0_rightAct_of_mem_Sym hσ
  · intro hxσ0
    have hσinv : σ⁻¹ ∈ Sym d.finalMap := (Sym d.finalMap).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ d.Z0 :=
      d.mem_Z0_rightAct_of_mem_Sym hσinv hxσ0
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem symm_le_relationStabilizer_Z1
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap) :
    σ ∈ relationStabilizer d.Z1 := by
  intro x
  constructor
  · exact d.mem_Z1_rightAct_of_mem_Sym hσ
  · intro hxσ1
    have hσinv : σ⁻¹ ∈ Sym d.finalMap := (Sym d.finalMap).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ d.Z1 :=
      d.mem_Z1_rightAct_of_mem_Sym hσinv hxσ1
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem nonOneDiscrepancyGraph_finalMap_eq_literalGraph :
    nonOneDiscrepancyGraph d.finalMap = d.payload.literalGraph := by
  letI : NeZero n := d.neZero
  ext q
  constructor
  · rintro ⟨⟨hEval, hNonzero, hNonloop, hNoncomp⟩, hNonone⟩
    by_cases hq0 : q.1 ∈ d.Z0
    · have hq2zero : q.2 = BoolSeq.zero := hEval.symm.trans (d.finalMap_of_mem_Z0 hq0)
      exact False.elim (hNonzero hq2zero)
    · by_cases hq1 : q.1 ∈ d.Z1
      · have hq2one : q.2 = BoolSeq.one := by
          exact hEval.symm.trans (d.finalMap_of_not_mem_Z0_of_mem_Z1 hq0 hq1)
        exact False.elim (hNonone hq2one)
      · by_cases hqS : q.1 ∈ d.payload.source
        · exact ⟨hqS,
            hEval.symm.trans
              (d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_mem_source hq0 hq1 hqS)⟩
        · have hq10 : q.1 ≠ BoolSeq.zero := by
            intro hZero
            exact hq1 (hZero ▸ d.zero_mem_Z1)
          have hq2comp : q.2 = q.1.complement := by
            rw [d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_not_mem_source hq0 hq1 hqS] at hEval
            rw [endpointComplement_of_ne_zero hq10] at hEval
            exact hEval.symm
          exact False.elim (hNoncomp hq2comp)
  · rintro ⟨hqS, hqValue⟩
    have hq0 : q.1 ∉ d.Z0 := d.source_not_mem_Z0 hqS
    have hq1 : q.1 ∉ d.Z1 := d.source_not_mem_Z1 hqS
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact
        (d.finalMap_of_not_mem_Z0_of_not_mem_Z1_of_mem_source hq0 hq1 hqS).trans hqValue.symm
    · simpa [hqValue] using d.payload_nonzero q.1 hqS
    · simpa [hqValue] using d.payload_nonloop q.1 hqS
    · simpa [hqValue] using d.payload_noncomplement q.1 hqS
    · simpa [hqValue] using d.payload_nonone q.1 hqS

theorem symm_le_graphStabIn_payload
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap) :
    σ ∈ graphStabIn d.H d.payload.literalGraph := by
  have hσPair : σ ∈ relationStabilizer d.Z0 ⊓ relationStabilizer d.Z1 := by
    exact ⟨d.symm_le_relationStabilizer_Z0 hσ, d.symm_le_relationStabilizer_Z1 hσ⟩
  have hσH : σ ∈ d.H := d.relation_pair_le_H hσPair
  have hForward : preservesPairwise d.payload.literalGraph σ := by
    simpa [d.nonOneDiscrepancyGraph_finalMap_eq_literalGraph] using
      (preservesPairwise_nonOneDiscrepancyGraph_of_mem_Sym hσ)
  have hBackward : preservesPairwise d.payload.literalGraph σ⁻¹ := by
    have hσinv : σ⁻¹ ∈ Sym d.finalMap := (Sym d.finalMap).inv_mem hσ
    simpa [d.nonOneDiscrepancyGraph_finalMap_eq_literalGraph] using
      (preservesPairwise_nonOneDiscrepancyGraph_of_mem_Sym hσinv)
  exact (graphStabIn_mem_iff d.H d.payload.literalGraph σ).2
    ⟨hσH, hForward, hBackward⟩

theorem Sym_finalMap_le_tripleMeet :
    Sym d.finalMap ≤
      ((relationStabilizer d.Z0 ⊓ relationStabilizer d.Z1) ⊓
        graphStabIn d.H d.payload.literalGraph) := by
  intro σ hσ
  exact ⟨⟨d.symm_le_relationStabilizer_Z0 hσ, d.symm_le_relationStabilizer_Z1 hσ⟩,
    d.symm_le_graphStabIn_payload hσ⟩

theorem tripleMeet_le_Sym_finalMap :
    ((relationStabilizer d.Z0 ⊓ relationStabilizer d.Z1) ⊓
      graphStabIn d.H d.payload.literalGraph) ≤
      Sym d.finalMap := by
  have hMap :
      IsGMap
        ((relationStabilizer d.Z0 ⊓ relationStabilizer d.Z1) ⊓
          graphStabIn d.H d.payload.literalGraph)
        d.finalMap :=
    d.finalMap_isGMap_of_le
      (by intro σ hσ; exact hσ.1.1)
      (by intro σ hσ; exact hσ.1.2)
      (by intro σ hσ; exact hσ.2)
  exact IsGMap.le_Sym hMap

theorem Sym_finalMap_eq_tripleMeet :
    Sym d.finalMap =
      ((relationStabilizer d.Z0 ⊓ relationStabilizer d.Z1) ⊓
        graphStabIn d.H d.payload.literalGraph) := by
  exact le_antisymm d.Sym_finalMap_le_tripleMeet d.tripleMeet_le_Sym_finalMap

theorem Sym_finalMap_eq_of_exactTripleMeet
    (hExact :
      ((relationStabilizer d.Z0 ⊓ relationStabilizer d.Z1) ⊓
        graphStabIn d.H d.payload.literalGraph) = d.G) :
    Sym d.finalMap = d.G := by
  rw [d.Sym_finalMap_eq_tripleMeet, hExact]

theorem FPFRepresentable_of_exactTripleMeet
    (hExact :
      ((relationStabilizer d.Z0 ⊓ relationStabilizer d.Z1) ⊓
        graphStabIn d.H d.payload.literalGraph) = d.G) :
    FPFRepresentable d.G := by
  exact ⟨d.finalMap, d.Sym_finalMap_eq_of_exactTripleMeet hExact, d.finalMap_fixedPointFree⟩

end DoubleRelationPayloadMixedCompilerData

end PermGroupBoolean.Q2fpf

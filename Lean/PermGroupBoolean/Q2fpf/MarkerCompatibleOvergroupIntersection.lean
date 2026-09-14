import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa [BoolSeq.rightAct] using h

/-- 透明部分 payload：source 上给出 literal 值，source 外不承诺任何语义。 -/
structure MarkerCompatiblePayload where
  source : Set (BoolSeq n)
  value : BoolSeq n → BoolSeq n

namespace MarkerCompatiblePayload

def literalGraph (p : MarkerCompatiblePayload (n := n)) : Set (BoolSeq n × BoolSeq n) :=
  {q | q.1 ∈ p.source ∧ q.2 = p.value q.1}

def literalGraphStabilizer (p : MarkerCompatiblePayload (n := n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  graphStabIn ⊤ p.literalGraph

@[simp] theorem mem_literalGraph {p : MarkerCompatiblePayload (n := n)} {x y : BoolSeq n} :
    (x, y) ∈ p.literalGraph ↔ x ∈ p.source ∧ y = p.value x := Iff.rfl

@[simp] theorem mem_literalGraphStabilizer {p : MarkerCompatiblePayload (n := n)}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ p.literalGraphStabilizer ↔
      preservesPairwise p.literalGraph σ ∧
        preservesPairwise p.literalGraph σ⁻¹ := by
  simp [literalGraphStabilizer, graphStabIn]

theorem source_mem_of_mem_literalGraphStabilizer
    {p : MarkerCompatiblePayload (n := n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ p.literalGraphStabilizer) {x : BoolSeq n}
    (hx : x ∈ p.source) :
    x.rightAct σ ∈ p.source := by
  have hForward := (mem_literalGraphStabilizer (p := p) (σ := σ)).1 hσ |>.1
  have hMem : (x, p.value x) ∈ p.literalGraph := by
    exact ⟨hx, rfl⟩
  exact (hForward (x, p.value x) hMem).1

theorem value_rightAct_of_mem_literalGraphStabilizer
    {p : MarkerCompatiblePayload (n := n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ p.literalGraphStabilizer) {x : BoolSeq n}
    (hx : x ∈ p.source) :
    p.value (x.rightAct σ) = (p.value x).rightAct σ := by
  have hForward := (mem_literalGraphStabilizer (p := p) (σ := σ)).1 hσ |>.1
  have hMem : (x, p.value x) ∈ p.literalGraph := by
    exact ⟨hx, rfl⟩
  exact (hForward (x, p.value x) hMem).2.symm

theorem source_mem_iff_rightAct_mem_of_mem_literalGraphStabilizer
    {p : MarkerCompatiblePayload (n := n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ p.literalGraphStabilizer) (x : BoolSeq n) :
    x ∈ p.source ↔ x.rightAct σ ∈ p.source := by
  constructor
  · exact source_mem_of_mem_literalGraphStabilizer hσ
  · intro hxσ
    have hBackward := (mem_literalGraphStabilizer (p := p) (σ := σ)).1 hσ |>.2
    have hMem : (x.rightAct σ, p.value (x.rightAct σ)) ∈ p.literalGraph := by
      exact ⟨hxσ, rfl⟩
    have hBack : ((x.rightAct σ).rightAct σ⁻¹,
        (p.value (x.rightAct σ)).rightAct σ⁻¹) ∈ p.literalGraph :=
      hBackward (x.rightAct σ, p.value (x.rightAct σ)) hMem
    simpa [← BoolSeq.rightAct_mul] using hBack.1

end MarkerCompatiblePayload

/-- 背景通道：`0` 送到 `1`，其余送到 complement。 -/
noncomputable def endpointComplement : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact if hx0 : x = BoolSeq.zero then BoolSeq.one else x.complement

@[simp] theorem endpointComplement_zero :
    endpointComplement (BoolSeq.zero : BoolSeq n) = BoolSeq.one := by
  simp [endpointComplement]

@[simp] theorem endpointComplement_of_ne_zero {x : BoolSeq n} (hx0 : x ≠ BoolSeq.zero) :
    endpointComplement x = x.complement := by
  simp [endpointComplement, hx0]

theorem endpointComplement_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    endpointComplement (x.rightAct σ) = (endpointComplement x).rightAct σ := by
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simp [endpointComplement]
  · have hxσ0 : x.rightAct σ ≠ BoolSeq.zero := by
      intro hZero
      exact hx0 ((rightAct_eq_zero_iff x σ).1 hZero)
    simp [endpointComplement, hx0, hxσ0, complement_rightAct]

theorem complement_eq_one_iff (x : BoolSeq n) :
    x.complement = BoolSeq.one ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    have h' := congrArg BoolSeq.complement h
    simpa using h'
  · intro h
    simp [h]

theorem endpointComplement_eq_one_iff {x : BoolSeq n} :
    endpointComplement x = BoolSeq.one ↔ x = BoolSeq.zero := by
  by_cases hx0 : x = BoolSeq.zero
  · simp [endpointComplement, hx0]
  · simp [endpointComplement, hx0, complement_eq_one_iff]

theorem endpointComplement_eq_zero_iff [NeZero n] {x : BoolSeq n} :
    endpointComplement x = BoolSeq.zero ↔ x = BoolSeq.one := by
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    have hne : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero := one_ne_zero (n := n)
    simp [endpointComplement, hne, hne.symm]
  · simp [endpointComplement, hx0, complement_eq_zero_iff]

theorem endpointComplement_ne_self [NeZero n] (x : BoolSeq n) :
    endpointComplement x ≠ x := by
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simpa [endpointComplement] using (one_ne_zero (n := n))
  · rw [endpointComplement_of_ne_zero hx0]
    exact complement_ne_self (n := n) x

/-- marker-compatible overgroup intersection compiler 的全部显式输入。 -/
structure MarkerCompatibleOvergroupIntersectionData where
  Z : Set (BoolSeq n)
  payload : MarkerCompatiblePayload (n := n)
  M : Set (BoolSeq n)
  G : Subgroup (Equiv.Perm (Fin n))
  K : Subgroup (Equiv.Perm (Fin n))
  payload_stabilizer_eq_K : payload.literalGraphStabilizer = K
  exact_intersection : K ⊓ relationStabilizer M = G
  zero_invariant : G ≤ relationStabilizer Z
  zero_marker_disjoint : Disjoint Z M
  zero_payload_disjoint : Disjoint Z payload.source
  marker_payload_disjoint : Disjoint M payload.source
  zero_nonendpoint : ∀ x ∈ Z, x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one
  marker_nonendpoint : ∀ x ∈ M, x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one
  payload_nonzero : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.zero
  payload_nonone : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.one
  payload_nonloop : ∀ x ∈ payload.source, payload.value x ≠ x
  payload_noncomplement : ∀ x ∈ payload.source, payload.value x ≠ x.complement

namespace MarkerCompatibleOvergroupIntersectionData

variable (d : MarkerCompatibleOvergroupIntersectionData (n := n))

noncomputable def compiledMap : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hxZ : x ∈ d.Z then BoolSeq.zero
    else if hxM : x ∈ d.M then BoolSeq.one
    else if hxS : x ∈ d.payload.source then d.payload.value x
    else endpointComplement x

def zeroVisible : Set (BoolSeq n) :=
  {x | d.compiledMap x = BoolSeq.zero ∧ x ≠ BoolSeq.one}

def markerVisible : Set (BoolSeq n) :=
  {x | d.compiledMap x = BoolSeq.one ∧ x ≠ BoolSeq.zero}

def payloadVisibleSource : Set (BoolSeq n) :=
  {x | d.compiledMap x ≠ BoolSeq.zero ∧
      d.compiledMap x ≠ BoolSeq.one ∧
      d.compiledMap x ≠ x.complement}

def payloadVisibleGraph : Set (BoolSeq n × BoolSeq n) :=
  {q | q.1 ∈ d.payloadVisibleSource ∧ d.compiledMap q.1 = q.2}

@[simp] theorem compiledMap_of_mem_Z {x : BoolSeq n} (hxZ : x ∈ d.Z) :
    d.compiledMap x = BoolSeq.zero := by
  simp [compiledMap, hxZ]

@[simp] theorem compiledMap_of_not_mem_Z_of_mem_M {x : BoolSeq n}
    (hxZ : x ∉ d.Z) (hxM : x ∈ d.M) :
    d.compiledMap x = BoolSeq.one := by
  simp [compiledMap, hxZ, hxM]

@[simp] theorem compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source {x : BoolSeq n}
    (hxZ : x ∉ d.Z) (hxM : x ∉ d.M) (hxS : x ∈ d.payload.source) :
    d.compiledMap x = d.payload.value x := by
  simp [compiledMap, hxZ, hxM, hxS]

@[simp] theorem compiledMap_of_not_mem_Z_of_not_mem_M_of_not_mem_source {x : BoolSeq n}
    (hxZ : x ∉ d.Z) (hxM : x ∉ d.M) (hxS : x ∉ d.payload.source) :
    d.compiledMap x = endpointComplement x := by
  simp [compiledMap, hxZ, hxM, hxS]

theorem zero_not_mem_M {x : BoolSeq n} (hxZ : x ∈ d.Z) : x ∉ d.M := by
  exact (Set.disjoint_left.mp d.zero_marker_disjoint hxZ)

theorem zero_not_mem_source {x : BoolSeq n} (hxZ : x ∈ d.Z) : x ∉ d.payload.source := by
  exact (Set.disjoint_left.mp d.zero_payload_disjoint hxZ)

theorem marker_not_mem_Z {x : BoolSeq n} (hxM : x ∈ d.M) : x ∉ d.Z := by
  intro hxZ
  exact (Set.disjoint_left.mp d.zero_marker_disjoint hxZ hxM).elim

theorem marker_not_mem_source {x : BoolSeq n} (hxM : x ∈ d.M) : x ∉ d.payload.source := by
  exact (Set.disjoint_left.mp d.marker_payload_disjoint hxM)

theorem source_not_mem_Z {x : BoolSeq n} (hxS : x ∈ d.payload.source) : x ∉ d.Z := by
  intro hxZ
  exact (Set.disjoint_left.mp d.zero_payload_disjoint hxZ hxS).elim

theorem source_not_mem_M {x : BoolSeq n} (hxS : x ∈ d.payload.source) : x ∉ d.M := by
  intro hxM
  exact (Set.disjoint_left.mp d.marker_payload_disjoint hxM hxS).elim

theorem zeroVisible_compiledMap_eq [NeZero n] :
    d.zeroVisible = d.Z := by
  ext x
  constructor
  · rintro ⟨hx0, hx1⟩
    by_cases hxZ : x ∈ d.Z
    · exact hxZ
    · by_cases hxM : x ∈ d.M
      · have : d.compiledMap x = BoolSeq.one :=
          d.compiledMap_of_not_mem_Z_of_mem_M hxZ hxM
        have honezero : (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
          simpa [this] using hx0
        exact False.elim ((one_ne_zero (n := n)) honezero)
      · by_cases hxS : x ∈ d.payload.source
        · exact False.elim ((d.payload_nonzero x hxS)
            (by simpa [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hxZ hxM hxS] using hx0))
        · have hBg : endpointComplement x = BoolSeq.zero := by
            simpa [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_not_mem_source hxZ hxM hxS] using hx0
          have hxOne : x = BoolSeq.one := (endpointComplement_eq_zero_iff (n := n)).1 hBg
          exact False.elim (hx1 hxOne)
  · intro hxZ
    refine ⟨d.compiledMap_of_mem_Z hxZ, (d.zero_nonendpoint x hxZ).2⟩

theorem markerVisible_compiledMap_eq [NeZero n] :
    d.markerVisible = d.M := by
  ext x
  constructor
  · rintro ⟨hx1, hx0⟩
    by_cases hxZ : x ∈ d.Z
    · have hzero : d.compiledMap x = BoolSeq.zero := d.compiledMap_of_mem_Z hxZ
      have hzeroone : (BoolSeq.zero : BoolSeq n) = BoolSeq.one := by
        simpa [hzero] using hx1
      exact False.elim ((one_ne_zero (n := n)) hzeroone.symm)
    · by_cases hxM : x ∈ d.M
      · exact hxM
      · by_cases hxS : x ∈ d.payload.source
        · exact False.elim ((d.payload_nonone x hxS)
            (by simpa [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hxZ hxM hxS] using hx1))
        · have hBg : endpointComplement x = BoolSeq.one := by
            simpa [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_not_mem_source hxZ hxM hxS] using hx1
          have hxZero : x = BoolSeq.zero := (endpointComplement_eq_one_iff).1 hBg
          exact False.elim (hx0 hxZero)
  · intro hxM
    refine ⟨?_, (d.marker_nonendpoint x hxM).1⟩
    exact d.compiledMap_of_not_mem_Z_of_mem_M (d.marker_not_mem_Z hxM) hxM

theorem payloadVisibleSource_compiledMap_eq :
    d.payloadVisibleSource = d.payload.source := by
  ext x
  constructor
  · rintro ⟨hx0, hx1, hxComp⟩
    by_cases hxZ : x ∈ d.Z
    · exact False.elim (hx0 (d.compiledMap_of_mem_Z hxZ))
    · by_cases hxM : x ∈ d.M
      · exact False.elim (hx1 (d.compiledMap_of_not_mem_Z_of_mem_M hxZ hxM))
      · by_cases hxS : x ∈ d.payload.source
        · exact hxS
        · by_cases hxZero : x = BoolSeq.zero
          · have : d.compiledMap x = BoolSeq.one := by
              calc
                d.compiledMap x = endpointComplement x :=
                  d.compiledMap_of_not_mem_Z_of_not_mem_M_of_not_mem_source hxZ hxM hxS
                _ = BoolSeq.one := by simp [endpointComplement, hxZero]
            exact False.elim (hx1 this)
          · have : d.compiledMap x = x.complement := by
              simp [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_not_mem_source hxZ hxM hxS,
                endpointComplement, hxZero]
            exact False.elim (hxComp this)
  · intro hxS
    refine ⟨?_, ?_, ?_⟩
    · have hxZ : x ∉ d.Z := d.source_not_mem_Z hxS
      have hxM : x ∉ d.M := d.source_not_mem_M hxS
      simpa [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hxZ hxM hxS] using
        d.payload_nonzero x hxS
    · have hxZ : x ∉ d.Z := d.source_not_mem_Z hxS
      have hxM : x ∉ d.M := d.source_not_mem_M hxS
      simpa [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hxZ hxM hxS] using
        d.payload_nonone x hxS
    · have hxZ : x ∉ d.Z := d.source_not_mem_Z hxS
      have hxM : x ∉ d.M := d.source_not_mem_M hxS
      simpa [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hxZ hxM hxS] using
        d.payload_noncomplement x hxS

theorem payloadVisibleGraph_compiledMap_eq :
    d.payloadVisibleGraph = d.payload.literalGraph := by
  ext q
  constructor
  · rintro ⟨hqVis, hqEval⟩
    have hqSource : q.1 ∈ d.payload.source := by
      rw [← d.payloadVisibleSource_compiledMap_eq]
      exact hqVis
    have hqZ : q.1 ∉ d.Z := d.source_not_mem_Z hqSource
    have hqM : q.1 ∉ d.M := d.source_not_mem_M hqSource
    have hSourceEval :
        d.compiledMap q.1 = d.payload.value q.1 :=
      d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hqZ hqM hqSource
    exact ⟨hqSource, hqEval.symm.trans hSourceEval⟩
  · rintro ⟨hqSource, hqValue⟩
    refine ⟨?_, ?_⟩
    · rw [d.payloadVisibleSource_compiledMap_eq]
      exact hqSource
    · have hxZ : q.1 ∉ d.Z := d.source_not_mem_Z hqSource
      have hxM : q.1 ∉ d.M := d.source_not_mem_M hqSource
      exact (d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hxZ hxM hqSource).trans
        hqValue.symm

theorem payload_mem_iff_compiledMap_visible {x : BoolSeq n} :
    x ∈ d.payload.source ↔ x ∈ d.payloadVisibleSource := by
  rw [d.payloadVisibleSource_compiledMap_eq]

theorem marker_mem_iff_compiledMap_visible [NeZero n] {x : BoolSeq n} :
    x ∈ d.M ↔ x ∈ d.markerVisible := by
  rw [d.markerVisible_compiledMap_eq]

theorem zero_mem_iff_compiledMap_visible [NeZero n] {x : BoolSeq n} :
    x ∈ d.Z ↔ x ∈ d.zeroVisible := by
  rw [← d.zeroVisible_compiledMap_eq]

theorem compiledMap_fixedPointFree [NeZero n] :
    FixedPointFree d.compiledMap := by
  intro x
  by_cases hxZ : x ∈ d.Z
  · have hneq := (d.zero_nonendpoint x hxZ).1
    simpa [d.compiledMap_of_mem_Z hxZ, eq_comm] using hneq
  · by_cases hxM : x ∈ d.M
    · have hneq := (d.marker_nonendpoint x hxM).2
      simpa [d.compiledMap_of_not_mem_Z_of_mem_M hxZ hxM, eq_comm] using hneq
    · by_cases hxS : x ∈ d.payload.source
      · have hxEq :
            d.compiledMap x = d.payload.value x :=
          d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hxZ hxM hxS
        rw [hxEq]
        exact d.payload_nonloop x hxS
      · rw [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_not_mem_source hxZ hxM hxS]
        exact endpointComplement_ne_self (n := n) x

theorem markerVisible_rightAct_mem_of_mem_Sym [NeZero n]
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) {x : BoolSeq n}
    (hx : x ∈ d.markerVisible) :
    x.rightAct σ ∈ d.markerVisible := by
  rcases hx with ⟨hx1, hx0⟩
  refine ⟨?_, ?_⟩
  · calc
      d.compiledMap (x.rightAct σ)
          = (d.compiledMap x).rightAct σ := hσ x
      _ = BoolSeq.one := by simp [hx1]
  · intro hZero
    exact hx0 ((rightAct_eq_zero_iff x σ).1 hZero)

theorem markerVisible_mem_iff_rightAct_of_mem_Sym [NeZero n]
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) (x : BoolSeq n) :
    x ∈ d.markerVisible ↔ x.rightAct σ ∈ d.markerVisible := by
  constructor
  · exact markerVisible_rightAct_mem_of_mem_Sym (d := d) hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ d.markerVisible :=
      markerVisible_rightAct_mem_of_mem_Sym (d := d) hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem payloadVisibleSource_rightAct_mem_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) {x : BoolSeq n}
    (hx : x ∈ d.payloadVisibleSource) :
    x.rightAct σ ∈ d.payloadVisibleSource := by
  rcases hx with ⟨hx0, hx1, hxComp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hZero
    have hZero' : (d.compiledMap x).rightAct σ = BoolSeq.zero := by
      simpa [hσ x] using hZero
    exact hx0 ((rightAct_eq_zero_iff (d.compiledMap x) σ).1 hZero')
  · intro hOne
    have hOne' : (d.compiledMap x).rightAct σ = BoolSeq.one := by
      simpa [hσ x] using hOne
    exact hx1 ((rightAct_eq_one_iff (d.compiledMap x) σ).1 hOne')
  · intro hComp
    apply hxComp
    apply rightAct_injective σ
    calc
      (d.compiledMap x).rightAct σ = d.compiledMap (x.rightAct σ) := (hσ x).symm
      _ = (x.rightAct σ).complement := hComp
      _ = x.complement.rightAct σ := complement_rightAct x σ

theorem payloadVisibleSource_mem_iff_rightAct_of_mem_Sym
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) (x : BoolSeq n) :
    x ∈ d.payloadVisibleSource ↔ x.rightAct σ ∈ d.payloadVisibleSource := by
  constructor
  · exact payloadVisibleSource_rightAct_mem_of_mem_Sym (d := d) hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ d.payloadVisibleSource :=
      payloadVisibleSource_rightAct_mem_of_mem_Sym (d := d) hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem subgroup_le_Sym_compiledMap :
    d.G ≤ Sym d.compiledMap := by
  intro σ hσG
  have hσZ : σ ∈ relationStabilizer d.Z := d.zero_invariant hσG
  have hσKM : σ ∈ d.K ⊓ relationStabilizer d.M := by
    rw [d.exact_intersection]
    exact hσG
  have hσM : σ ∈ relationStabilizer d.M := hσKM.2
  have hσPayload : σ ∈ d.payload.literalGraphStabilizer := by
    rw [d.payload_stabilizer_eq_K]
    exact hσKM.1
  intro x
  have hZiff : x ∈ d.Z ↔ x.rightAct σ ∈ d.Z := hσZ x
  have hMiff : x ∈ d.M ↔ x.rightAct σ ∈ d.M := hσM x
  have hSiff :
      x ∈ d.payload.source ↔ x.rightAct σ ∈ d.payload.source :=
    d.payload.source_mem_iff_rightAct_mem_of_mem_literalGraphStabilizer hσPayload x
  by_cases hxZ : x ∈ d.Z
  · have hxσZ : x.rightAct σ ∈ d.Z := hZiff.1 hxZ
    simp [d.compiledMap_of_mem_Z hxσZ, d.compiledMap_of_mem_Z hxZ]
  · by_cases hxM : x ∈ d.M
    · have hxσZ : x.rightAct σ ∉ d.Z := by
        intro hxσZ
        exact hxZ (hZiff.2 hxσZ)
      have hxσM : x.rightAct σ ∈ d.M := hMiff.1 hxM
      simp [d.compiledMap_of_not_mem_Z_of_mem_M hxσZ hxσM,
        d.compiledMap_of_not_mem_Z_of_mem_M hxZ hxM]
    · by_cases hxS : x ∈ d.payload.source
      · have hxσZ : x.rightAct σ ∉ d.Z := by
          intro hxσZ
          exact hxZ (hZiff.2 hxσZ)
        have hxσM : x.rightAct σ ∉ d.M := by
          intro hxσM
          exact hxM (hMiff.2 hxσM)
        have hxσS : x.rightAct σ ∈ d.payload.source := hSiff.1 hxS
        calc
          d.compiledMap (x.rightAct σ)
              = d.payload.value (x.rightAct σ) := by
                  simp [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hxσZ hxσM hxσS]
          _ = (d.payload.value x).rightAct σ :=
                d.payload.value_rightAct_of_mem_literalGraphStabilizer hσPayload hxS
          _ = (d.compiledMap x).rightAct σ := by
                simp [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hxZ hxM hxS]
      · have hxσZ : x.rightAct σ ∉ d.Z := by
          intro hxσZ
          exact hxZ (hZiff.2 hxσZ)
        have hxσM : x.rightAct σ ∉ d.M := by
          intro hxσM
          exact hxM (hMiff.2 hxσM)
        have hxσS : x.rightAct σ ∉ d.payload.source := by
          intro hxσS
          exact hxS (hSiff.2 hxσS)
        calc
          d.compiledMap (x.rightAct σ)
              = endpointComplement (x.rightAct σ) := by
                  simp [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_not_mem_source hxσZ hxσM hxσS]
          _ = (endpointComplement x).rightAct σ := endpointComplement_rightAct x σ
          _ = (d.compiledMap x).rightAct σ := by
                simp [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_not_mem_source hxZ hxM hxS]

theorem symm_le_marker_relationStabilizer [NeZero n]
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ relationStabilizer d.M := by
  intro x
  constructor
  · intro hxM
    rw [d.marker_mem_iff_compiledMap_visible]
    exact (markerVisible_mem_iff_rightAct_of_mem_Sym (d := d) hσ x).1
      ((d.marker_mem_iff_compiledMap_visible (x := x)).1 hxM)
  · intro hxσM
    rw [d.marker_mem_iff_compiledMap_visible] at hxσM ⊢
    exact (markerVisible_mem_iff_rightAct_of_mem_Sym (d := d) hσ x).2 hxσM

theorem symm_le_payload_literalGraphStabilizer
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ d.payload.literalGraphStabilizer := by
  have hForward : preservesPairwise d.payload.literalGraph σ := by
    intro q hq
    rcases hq with ⟨hqSource, hqValue⟩
    have hqVis : q.1 ∈ d.payloadVisibleSource := by
      rw [d.payloadVisibleSource_compiledMap_eq]
      exact hqSource
    have hqσSource : q.1.rightAct σ ∈ d.payload.source := by
      rw [← d.payloadVisibleSource_compiledMap_eq]
      exact (payloadVisibleSource_mem_iff_rightAct_of_mem_Sym (d := d) hσ q.1).1 hqVis
    refine ⟨hqσSource, ?_⟩
    calc
      q.2.rightAct σ
          = (d.payload.value q.1).rightAct σ := by simp [hqValue]
      _ = (d.compiledMap q.1).rightAct σ := by
            have hqZ : q.1 ∉ d.Z := d.source_not_mem_Z hqSource
            have hqM : q.1 ∉ d.M := d.source_not_mem_M hqSource
            simp [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hqZ hqM hqSource]
      _ = d.compiledMap (q.1.rightAct σ) := (hσ q.1).symm
      _ = d.payload.value (q.1.rightAct σ) := by
            have hqσVis : q.1.rightAct σ ∈ d.payloadVisibleSource := by
              exact (payloadVisibleSource_mem_iff_rightAct_of_mem_Sym (d := d) hσ q.1).1 hqVis
            rw [d.payloadVisibleSource_compiledMap_eq] at hqσVis
            have hqσZ : q.1.rightAct σ ∉ d.Z := d.source_not_mem_Z hqσVis
            have hqσM : q.1.rightAct σ ∉ d.M := d.source_not_mem_M hqσVis
            simp [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hqσZ hqσM hqσVis]
  have hBackward : preservesPairwise d.payload.literalGraph σ⁻¹ := by
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    intro q hq
    rcases hq with ⟨hqSource, hqValue⟩
    have hqVis : q.1 ∈ d.payloadVisibleSource := by
      rw [d.payloadVisibleSource_compiledMap_eq]
      exact hqSource
    have hqσSource : q.1.rightAct σ⁻¹ ∈ d.payload.source := by
      rw [← d.payloadVisibleSource_compiledMap_eq]
      exact (payloadVisibleSource_mem_iff_rightAct_of_mem_Sym (d := d) hσinv q.1).1 hqVis
    refine ⟨hqσSource, ?_⟩
    calc
      q.2.rightAct σ⁻¹
          = (d.payload.value q.1).rightAct σ⁻¹ := by simp [hqValue]
      _ = (d.compiledMap q.1).rightAct σ⁻¹ := by
            have hqZ : q.1 ∉ d.Z := d.source_not_mem_Z hqSource
            have hqM : q.1 ∉ d.M := d.source_not_mem_M hqSource
            simp [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hqZ hqM hqSource]
      _ = d.compiledMap (q.1.rightAct σ⁻¹) := (hσinv q.1).symm
      _ = d.payload.value (q.1.rightAct σ⁻¹) := by
            have hqσVis : q.1.rightAct σ⁻¹ ∈ d.payloadVisibleSource := by
              exact (payloadVisibleSource_mem_iff_rightAct_of_mem_Sym (d := d) hσinv q.1).1 hqVis
            rw [d.payloadVisibleSource_compiledMap_eq] at hqσVis
            have hqσZ : q.1.rightAct σ⁻¹ ∉ d.Z := d.source_not_mem_Z hqσVis
            have hqσM : q.1.rightAct σ⁻¹ ∉ d.M := d.source_not_mem_M hqσVis
            simp [d.compiledMap_of_not_mem_Z_of_not_mem_M_of_mem_source hqσZ hqσM hqσVis]
  exact (MarkerCompatiblePayload.mem_literalGraphStabilizer (p := d.payload) (σ := σ)).2
    ⟨hForward, hBackward⟩

theorem Sym_compiledMap_eq [NeZero n] :
    Sym d.compiledMap = d.G := by
  apply le_antisymm
  · intro σ hσ
    have hσK : σ ∈ d.K := by
      rw [← d.payload_stabilizer_eq_K]
      exact d.symm_le_payload_literalGraphStabilizer hσ
    have hσM : σ ∈ relationStabilizer d.M := d.symm_le_marker_relationStabilizer hσ
    have hσKM : σ ∈ d.K ⊓ relationStabilizer d.M := ⟨hσK, hσM⟩
    rw [d.exact_intersection] at hσKM
    exact hσKM
  · exact d.subgroup_le_Sym_compiledMap

theorem toFPFRepresentable [NeZero n] :
    FPFRepresentable d.G := by
  exact ⟨d.compiledMap, d.Sym_compiledMap_eq, d.compiledMap_fixedPointFree⟩

end MarkerCompatibleOvergroupIntersectionData

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.CommonPunctureTransform
import PermGroupBoolean.Q2fpf.DoubleRelationPayloadMixedCompiler

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open NormalOrbitPairTotalFPFData

variable {n : ℕ}

namespace BoolSeq

@[simp] theorem xor_one_right (x : BoolSeq n) :
    xor x BoolSeq.one = x.complement := by
  funext i
  cases h : x i <;> simp [xor, BoolSeq.one, BoolSeq.complement, h]

@[simp] theorem xor_one_left (x : BoolSeq n) :
    xor BoolSeq.one x = x.complement := by
  simp [xor_comm, xor_one_right]

@[simp] theorem xor_complement_right (x : BoolSeq n) :
    xor x x.complement = BoolSeq.one := by
  funext i
  cases h : x i <;> simp [xor, BoolSeq.one, BoolSeq.complement, h]

theorem xor_eq_one_iff_eq_complement (x y : BoolSeq n) :
    xor x y = BoolSeq.one ↔ y = x.complement := by
  constructor
  · intro hxy
    have hxy' : xor x y = xor x x.complement := by
      simpa using hxy.trans (xor_complement_right x).symm
    exact (xor_left_eq_iff x y x.complement).1 hxy'
  · intro hy
    simp [hy]

end BoolSeq

/-- Honest zero/top collision codec data.

`actual` is the real Boolean transition map.
`discrepancy` is always recovered as `A ↦ A △ actual A`, never conflated with
actual zero/top fibres. -/
structure ZeroTopCollisionCodecData (n : ℕ) where
  actual : BoolSeq n → BoolSeq n
  actual_zero : actual BoolSeq.zero = BoolSeq.one
  actual_one : actual BoolSeq.one = BoolSeq.zero
  actual_fpf : FixedPointFree actual

namespace ZeroTopCollisionCodecData

def fromActual
    (actual : BoolSeq n → BoolSeq n)
    (actual_zero : actual BoolSeq.zero = BoolSeq.one)
    (actual_one : actual BoolSeq.one = BoolSeq.zero)
    (actual_fpf : FixedPointFree actual) :
    ZeroTopCollisionCodecData n :=
  ⟨actual, actual_zero, actual_one, actual_fpf⟩

def fromDiscrepancy
    (t : BoolSeq n → BoolSeq n)
    (t_zero : t BoolSeq.zero = BoolSeq.one)
    (t_one : t BoolSeq.one = BoolSeq.one)
    (t_nowhereZero : ∀ A, t A ≠ BoolSeq.zero) :
    ZeroTopCollisionCodecData n :=
  fromActual
    (commonPunctureTransform t)
    (by simpa [commonPunctureTransform_apply] using t_zero)
    (by
      calc
        commonPunctureTransform t BoolSeq.one
            = BoolSeq.xor BoolSeq.one (t BoolSeq.one) := rfl
        _ = (t BoolSeq.one).complement := BoolSeq.xor_one_left (t BoolSeq.one)
        _ = BoolSeq.zero := by simp [t_one])
    ((fixedPointFree_commonPunctureTransform_iff t).2 t_nowhereZero)

variable (d : ZeroTopCollisionCodecData n)

/-- Discrepancy map recovered from the actual map. -/
def discrepancy : BoolSeq n → BoolSeq n :=
  commonPunctureTransform d.actual

theorem actual_eq_commonPunctureTransform_discrepancy :
    d.actual = commonPunctureTransform d.discrepancy := by
  funext A
  simp [discrepancy]

theorem discrepancy_eq_commonPunctureTransform_actual :
    d.discrepancy = commonPunctureTransform d.actual := rfl

theorem Sym_discrepancy_eq_Sym_actual :
    Sym d.discrepancy = Sym d.actual := by
  simpa [discrepancy] using (Sym_commonPunctureTransform d.actual)

@[simp] theorem discrepancy_zero :
    d.discrepancy BoolSeq.zero = BoolSeq.one := by
  simp [discrepancy, d.actual_zero]

@[simp] theorem discrepancy_one :
    d.discrepancy BoolSeq.one = BoolSeq.one := by
  simp [discrepancy, d.actual_one]

def actualZeroFibre : Set (BoolSeq n) :=
  {A | d.actual A = BoolSeq.zero}

def actualTopFibre : Set (BoolSeq n) :=
  {A | d.actual A = BoolSeq.one}

@[simp] theorem mem_actualZeroFibre {A : BoolSeq n} :
    A ∈ d.actualZeroFibre ↔ d.actual A = BoolSeq.zero := Iff.rfl

@[simp] theorem mem_actualTopFibre {A : BoolSeq n} :
    A ∈ d.actualTopFibre ↔ d.actual A = BoolSeq.one := Iff.rfl

/-- Explicit loop-collision lane on the actual map. -/
def loopCollisionTag : Set (BoolSeq n) :=
  {A | d.actual A = A}

/-- Explicit complement-collision lane on the actual map. -/
def complementCollisionTag : Set (BoolSeq n) :=
  {A | d.actual A = A.complement}

@[simp] theorem mem_loopCollisionTag {A : BoolSeq n} :
    A ∈ d.loopCollisionTag ↔ d.actual A = A := Iff.rfl

@[simp] theorem mem_complementCollisionTag {A : BoolSeq n} :
    A ∈ d.complementCollisionTag ↔ d.actual A = A.complement := Iff.rfl

/-- Honest safe payload source:
keep only rows whose actual output is neither endpoint, nor loop, nor
complement-background. -/
def safePayloadSource : Set (BoolSeq n) :=
  {A | d.actual A ≠ BoolSeq.zero ∧ d.actual A ≠ BoolSeq.one ∧
      d.actual A ≠ A ∧ d.actual A ≠ A.complement}

@[simp] theorem mem_safePayloadSource {A : BoolSeq n} :
    A ∈ d.safePayloadSource ↔
      d.actual A ≠ BoolSeq.zero ∧ d.actual A ≠ BoolSeq.one ∧
      d.actual A ≠ A ∧ d.actual A ≠ A.complement := Iff.rfl

def safePayload : MarkerCompatiblePayload (n := n) where
  source := d.safePayloadSource
  value := d.actual

def safeLiteralGraph : Set (BoolSeq n × BoolSeq n) :=
  d.safePayload.literalGraph

theorem discrepancy_eq_zero_iff_mem_loopCollisionTag (A : BoolSeq n) :
    d.discrepancy A = BoolSeq.zero ↔ A ∈ d.loopCollisionTag := by
  simpa [discrepancy, loopCollisionTag] using
    (commonPunctureTransform_eq_zero_iff d.actual A)

theorem mem_loopCollisionTag_iff_discrepancy_eq_zero (A : BoolSeq n) :
    A ∈ d.loopCollisionTag ↔ d.discrepancy A = BoolSeq.zero := by
  exact (d.discrepancy_eq_zero_iff_mem_loopCollisionTag A).symm

theorem discrepancy_eq_one_iff_mem_complementCollisionTag (A : BoolSeq n) :
    d.discrepancy A = BoolSeq.one ↔ A ∈ d.complementCollisionTag := by
  simpa [discrepancy, complementCollisionTag, commonPunctureTransform] using
    (BoolSeq.xor_eq_one_iff_eq_complement A (d.actual A))

theorem mem_complementCollisionTag_iff_discrepancy_eq_one (A : BoolSeq n) :
    A ∈ d.complementCollisionTag ↔ d.discrepancy A = BoolSeq.one := by
  exact (d.discrepancy_eq_one_iff_mem_complementCollisionTag A).symm

theorem loopCollisionTag_eq_empty :
    d.loopCollisionTag = ∅ := by
  ext A
  constructor
  · intro hA
    exact False.elim (d.actual_fpf A (by simpa [loopCollisionTag] using hA))
  · intro hA
    exact False.elim hA

theorem actual_eq_loop_or_complement_of_not_mem_safePayloadSource
    {A : BoolSeq n}
    (hA0 : d.actual A ≠ BoolSeq.zero)
    (hA1 : d.actual A ≠ BoolSeq.one)
    (hSafe : A ∉ d.safePayloadSource) :
    d.actual A = A ∨ d.actual A = A.complement := by
  by_contra hNo
  apply hSafe
  refine ⟨hA0, hA1, ?_, ?_⟩
  · intro hLoop
    exact hNo (Or.inl hLoop)
  · intro hComp
    exact hNo (Or.inr hComp)

theorem mem_loop_or_complementCollisionTag_of_not_mem_safePayloadSource
    {A : BoolSeq n}
    (hA0 : d.actual A ≠ BoolSeq.zero)
    (hA1 : d.actual A ≠ BoolSeq.one)
    (hSafe : A ∉ d.safePayloadSource) :
    A ∈ d.loopCollisionTag ∨ A ∈ d.complementCollisionTag := by
  simpa [loopCollisionTag, complementCollisionTag] using
    d.actual_eq_loop_or_complement_of_not_mem_safePayloadSource hA0 hA1 hSafe

theorem mem_complementCollisionTag_of_not_mem_safePayloadSource
    {A : BoolSeq n}
    (hA0 : d.actual A ≠ BoolSeq.zero)
    (hA1 : d.actual A ≠ BoolSeq.one)
    (hSafe : A ∉ d.safePayloadSource) :
    A ∈ d.complementCollisionTag := by
  rcases d.mem_loop_or_complementCollisionTag_of_not_mem_safePayloadSource hA0 hA1 hSafe with
    hLoop | hComp
  · exact False.elim (d.actual_fpf A (by simpa [loopCollisionTag] using hLoop))
  · exact hComp

def literalStabilizerMeet : Subgroup (Equiv.Perm (Fin n)) :=
  ((relationStabilizer d.actualZeroFibre ⊓ relationStabilizer d.actualTopFibre) ⊓
    graphStabIn
      (relationStabilizer d.actualZeroFibre ⊓ relationStabilizer d.actualTopFibre)
      d.safeLiteralGraph)

noncomputable def toDoubleRelationPayloadMixedCompilerData :
    DoubleRelationPayloadMixedCompilerData (n := n) where
  Z0 := d.actualZeroFibre
  Z1 := d.actualTopFibre
  payload := d.safePayload
  H := relationStabilizer d.actualZeroFibre ⊓ relationStabilizer d.actualTopFibre
  G := d.literalStabilizerMeet
  zero_not_mem_Z0 := by
    intro hZero
    exact d.actual_fpf BoolSeq.zero (by simpa [actualZeroFibre] using hZero)
  one_mem_Z0 := by
    simpa [actualZeroFibre] using d.actual_one
  zero_mem_Z1 := by
    simpa [actualTopFibre] using d.actual_zero
  one_not_mem_Z1 := by
    intro hOne
    exact d.actual_fpf BoolSeq.one (by simpa [actualTopFibre] using hOne)
  Z0Z1_disjoint := by
    refine Set.disjoint_left.2 ?_
    intro A hA0 hA1
    have hOneNeZero : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero := by
      simpa [d.actual_zero] using (d.actual_fpf BoolSeq.zero)
    have hA0Eq : d.actual A = BoolSeq.zero := by
      simpa [actualZeroFibre] using hA0
    have hA1Eq : d.actual A = BoolSeq.one := by
      simpa [actualTopFibre] using hA1
    have hZeroEqOne : (BoolSeq.zero : BoolSeq n) = BoolSeq.one :=
      hA0Eq.symm.trans hA1Eq
    exact (hOneNeZero hZeroEqOne.symm).elim
  Z0_payload_disjoint := by
    refine Set.disjoint_left.2 ?_
    intro A hA0 hASafe
    exact hASafe.1 (by simpa [actualZeroFibre] using hA0)
  Z1_payload_disjoint := by
    refine Set.disjoint_left.2 ?_
    intro A hA1 hASafe
    exact hASafe.2.1 (by simpa [actualTopFibre] using hA1)
  payload_nonzero := by
    intro A hASafe
    exact hASafe.1
  payload_nonone := by
    intro A hASafe
    exact hASafe.2.1
  payload_nonloop := by
    intro A hASafe
    exact hASafe.2.2.1
  payload_noncomplement := by
    intro A hASafe
    exact hASafe.2.2.2
  relation_pair_le_H := by
    intro σ hσ
    exact hσ
  G_le_relationStabilizer_Z0 := by
    intro σ hσ
    exact hσ.1.1
  G_le_relationStabilizer_Z1 := by
    intro σ hσ
    exact hσ.1.2
  G_le_graphStabIn_payload := by
    intro σ hσ
    exact hσ.2

noncomputable def compiledMap : BoolSeq n → BoolSeq n :=
  d.toDoubleRelationPayloadMixedCompilerData.finalMap

theorem compiledMap_fixedPointFree :
    FixedPointFree d.compiledMap := by
  simpa [compiledMap] using
    d.toDoubleRelationPayloadMixedCompilerData.finalMap_fixedPointFree

theorem compiledMap_isGMap_literalStabilizerMeet :
    IsGMap d.literalStabilizerMeet d.compiledMap := by
  simpa [compiledMap] using
    d.toDoubleRelationPayloadMixedCompilerData.finalMap_isGMap

theorem Sym_compiledMap_eq_literalStabilizerMeet :
    Sym d.compiledMap = d.literalStabilizerMeet := by
  simpa [compiledMap, literalStabilizerMeet, safeLiteralGraph] using
    d.toDoubleRelationPayloadMixedCompilerData.Sym_finalMap_eq_tripleMeet

theorem zeroFibre_compiledMap_eq_actualZeroFibre :
    zeroFibre d.compiledMap = d.actualZeroFibre := by
  simpa [compiledMap] using
    d.toDoubleRelationPayloadMixedCompilerData.zeroFibre_finalMap_eq

theorem oneFibre_compiledMap_eq_actualTopFibre :
    {A : BoolSeq n | d.compiledMap A = BoolSeq.one} = d.actualTopFibre := by
  simpa [compiledMap] using
    d.toDoubleRelationPayloadMixedCompilerData.oneFibre_finalMap_eq

theorem nonOneDiscrepancyGraph_compiledMap_eq_safeLiteralGraph :
    nonOneDiscrepancyGraph d.compiledMap = d.safeLiteralGraph := by
  simpa [compiledMap, safeLiteralGraph] using
    d.toDoubleRelationPayloadMixedCompilerData.nonOneDiscrepancyGraph_finalMap_eq_literalGraph

theorem compiledMap_eq_actual :
    d.compiledMap = d.actual := by
  funext A
  by_cases hA0 : d.actual A = BoolSeq.zero
  · have hAZ0 : A ∈ d.actualZeroFibre := by
      simpa [actualZeroFibre] using hA0
    calc
      d.compiledMap A
          = BoolSeq.zero := by
              simpa [compiledMap] using
                d.toDoubleRelationPayloadMixedCompilerData.finalMap_of_mem_Z0 hAZ0
      _ = d.actual A := hA0.symm
  · by_cases hA1 : d.actual A = BoolSeq.one
    · have hANotZ0 : A ∉ d.actualZeroFibre := by
        simpa [actualZeroFibre] using hA0
      have hAT : A ∈ d.actualTopFibre := by
        simpa [actualTopFibre] using hA1
      calc
        d.compiledMap A
            = BoolSeq.one := by
                simpa [compiledMap] using
                  d.toDoubleRelationPayloadMixedCompilerData.finalMap_of_not_mem_Z0_of_mem_Z1
                    hANotZ0 hAT
        _ = d.actual A := hA1.symm
    · by_cases hSafe : A ∈ d.safePayloadSource
      · have hASource : A ∈ d.safePayload.source := by
          simpa [safePayload] using hSafe
        have hANotZ0 : A ∉ d.actualZeroFibre := by
          simpa [actualZeroFibre] using hA0
        have hANotT : A ∉ d.actualTopFibre := by
          simpa [actualTopFibre] using hA1
        simpa [compiledMap, safePayload] using
          (d.toDoubleRelationPayloadMixedCompilerData).finalMap_of_not_mem_Z0_of_not_mem_Z1_of_mem_source
            hANotZ0 hANotT hASource
      · have hANotSource : A ∉ d.safePayload.source := by
          simpa [safePayload] using hSafe
        have hANotZ0 : A ∉ d.actualZeroFibre := by
          simpa [actualZeroFibre] using hA0
        have hANotT : A ∉ d.actualTopFibre := by
          simpa [actualTopFibre] using hA1
        have hAComp : d.actual A = A.complement := by
          simpa [complementCollisionTag] using
            d.mem_complementCollisionTag_of_not_mem_safePayloadSource hA0 hA1 hSafe
        have hANeZero : A ≠ BoolSeq.zero := by
          intro hZero
          apply hA1
          simp [hZero, d.actual_zero]
        calc
          d.compiledMap A
              = endpointComplement A := by
                  simpa [compiledMap] using
                    (d.toDoubleRelationPayloadMixedCompilerData).finalMap_of_not_mem_Z0_of_not_mem_Z1_of_not_mem_source
                      hANotZ0 hANotT hANotSource
          _ = A.complement := endpointComplement_of_ne_zero hANeZero
          _ = d.actual A := hAComp.symm

theorem Sym_actual_eq_literalStabilizerMeet :
    Sym d.actual = d.literalStabilizerMeet := by
  calc
    Sym d.actual = Sym d.compiledMap := by
      simp [d.compiledMap_eq_actual]
    _ = d.literalStabilizerMeet := d.Sym_compiledMap_eq_literalStabilizerMeet

theorem toFPFRepresentable_of_literalStabilizerMeet_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hMeet : d.literalStabilizerMeet = G) :
    FPFRepresentable G := by
  refine ⟨d.compiledMap, ?_, d.compiledMap_fixedPointFree⟩
  rw [← hMeet]
  exact d.Sym_compiledMap_eq_literalStabilizerMeet

@[simp] theorem actual_fromDiscrepancy
    (t : BoolSeq n → BoolSeq n)
    (t_zero : t BoolSeq.zero = BoolSeq.one)
    (t_one : t BoolSeq.one = BoolSeq.one)
    (t_nowhereZero : ∀ A, t A ≠ BoolSeq.zero) :
    (fromDiscrepancy (n := n) t t_zero t_one t_nowhereZero).actual =
      commonPunctureTransform t := rfl

theorem discrepancy_fromDiscrepancy_eq
    (t : BoolSeq n → BoolSeq n)
    (t_zero : t BoolSeq.zero = BoolSeq.one)
    (t_one : t BoolSeq.one = BoolSeq.one)
    (t_nowhereZero : ∀ A, t A ≠ BoolSeq.zero) :
    (fromDiscrepancy (n := n) t t_zero t_one t_nowhereZero).discrepancy = t := by
  simpa [fromDiscrepancy, discrepancy] using
    (commonPunctureTransform_involutive t)

theorem fromDiscrepancy_reconstruction
    (t : BoolSeq n → BoolSeq n)
    (t_zero : t BoolSeq.zero = BoolSeq.one)
    (t_one : t BoolSeq.one = BoolSeq.one)
    (t_nowhereZero : ∀ A, t A ≠ BoolSeq.zero) :
    commonPunctureTransform
        ((fromDiscrepancy (n := n) t t_zero t_one t_nowhereZero).discrepancy) =
      (fromDiscrepancy (n := n) t t_zero t_one t_nowhereZero).actual := by
  calc
    commonPunctureTransform
        ((fromDiscrepancy (n := n) t t_zero t_one t_nowhereZero).discrepancy)
        = commonPunctureTransform t := by
            simp [discrepancy_fromDiscrepancy_eq (n := n) t t_zero t_one t_nowhereZero]
    _ = (fromDiscrepancy (n := n) t t_zero t_one t_nowhereZero).actual := by
          simp

end ZeroTopCollisionCodecData

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Q2fpf.MarkerCompatibleOvergroupIntersection

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Singleton marker point stabilizer, packaged in the project's paper-action
language so singleton descent hypotheses can be stated without referring to the
final compiled symmetry group. -/
def markerPointStabilizer (m : BoolSeq n) : Subgroup (Equiv.Perm (Fin n)) :=
  stabPointwise ({m} : Set (BoolSeq n))

@[simp] theorem mem_markerPointStabilizer
    {m : BoolSeq n} {σ : Equiv.Perm (Fin n)} :
    σ ∈ markerPointStabilizer m ↔ m.rightAct σ = m := by
  simp [markerPointStabilizer, stabPointwise]

/-- For a singleton marker, the relation stabilizer is exactly the point
stabilizer of that marker point. -/
theorem relationStabilizer_singleton_eq_markerPointStabilizer
    (m : BoolSeq n) :
    relationStabilizer ({m} : Set (BoolSeq n)) = markerPointStabilizer m := by
  ext σ
  constructor
  · intro hσ
    rw [mem_markerPointStabilizer]
    simpa using (hσ m).1 (by simp)
  · intro hσ x
    constructor
    · intro hx
      have hm : m.rightAct σ = m := (mem_markerPointStabilizer).1 hσ
      have hxm : x = m := by simpa using hx
      subst x
      simp [hm]
    · intro hxσ
      have hσinv : σ⁻¹ ∈ markerPointStabilizer m :=
        (markerPointStabilizer m).inv_mem hσ
      have hmInv : m.rightAct σ⁻¹ = m := (mem_markerPointStabilizer).1 hσinv
      have hxσ' : x.rightAct σ = m := by simpa using hxσ
      have hback := congrArg (fun y => y.rightAct σ⁻¹) hxσ'
      simpa [hmInv, ← BoolSeq.rightAct_mul] using hback

/-- Thin normal-branch adapter: the protected decoder side is still described by
the existing marker-compatible payload and zero-seal inputs, while the actual
descent marker remains an explicit relation `M` satisfying
`K ⊓ relationStabilizer M = G`. -/
structure NormalOvergroupMarkerDescentData where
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

namespace NormalOvergroupMarkerDescentData

/-- Repackage the normal-branch descent interface into the existing
marker-compatible overgroup-intersection compiler input. -/
def compilerInput (d : NormalOvergroupMarkerDescentData (n := n)) :
    MarkerCompatibleOvergroupIntersectionData (n := n) where
  Z := d.Z
  payload := d.payload
  M := d.M
  G := d.G
  K := d.K
  payload_stabilizer_eq_K := d.payload_stabilizer_eq_K
  exact_intersection := d.exact_intersection
  zero_invariant := d.zero_invariant
  zero_marker_disjoint := d.zero_marker_disjoint
  zero_payload_disjoint := d.zero_payload_disjoint
  marker_payload_disjoint := d.marker_payload_disjoint
  zero_nonendpoint := d.zero_nonendpoint
  marker_nonendpoint := d.marker_nonendpoint
  payload_nonzero := d.payload_nonzero
  payload_nonone := d.payload_nonone
  payload_nonloop := d.payload_nonloop
  payload_noncomplement := d.payload_noncomplement

theorem toFPFRepresentable [NeZero n]
    (d : NormalOvergroupMarkerDescentData (n := n)) :
    FPFRepresentable d.G := by
  exact d.compilerInput.toFPFRepresentable

/-- Singleton-marker constructor whose subgroup exactness premise is stated at
the point-stabilizer level `K ⊓ markerPointStabilizer m = G`. -/
def ofSingletonMarker
    (Z : Set (BoolSeq n))
    (payload : MarkerCompatiblePayload (n := n))
    (m : BoolSeq n)
    (G K : Subgroup (Equiv.Perm (Fin n)))
    (payload_stabilizer_eq_K : payload.literalGraphStabilizer = K)
    (exact_intersection : K ⊓ markerPointStabilizer m = G)
    (zero_invariant : G ≤ relationStabilizer Z)
    (hm_not_mem_Z : m ∉ Z)
    (zero_payload_disjoint : Disjoint Z payload.source)
    (hm_not_mem_source : m ∉ payload.source)
    (zero_nonendpoint : ∀ x ∈ Z, x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one)
    (hm_nonendpoint : m ≠ BoolSeq.zero ∧ m ≠ BoolSeq.one)
    (payload_nonzero : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.zero)
    (payload_nonone : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.one)
    (payload_nonloop : ∀ x ∈ payload.source, payload.value x ≠ x)
    (payload_noncomplement : ∀ x ∈ payload.source, payload.value x ≠ x.complement) :
    NormalOvergroupMarkerDescentData (n := n) where
  Z := Z
  payload := payload
  M := ({m} : Set (BoolSeq n))
  G := G
  K := K
  payload_stabilizer_eq_K := payload_stabilizer_eq_K
  exact_intersection := by
    calc
      K ⊓ relationStabilizer ({m} : Set (BoolSeq n))
          = K ⊓ markerPointStabilizer m := by
              rw [relationStabilizer_singleton_eq_markerPointStabilizer]
      _ = G := exact_intersection
  zero_invariant := zero_invariant
  zero_marker_disjoint := by
    refine Set.disjoint_left.mpr ?_
    intro x hxZ hxM
    have hxm : x = m := by simpa using hxM
    exact hm_not_mem_Z (hxm.symm ▸ hxZ)
  zero_payload_disjoint := zero_payload_disjoint
  marker_payload_disjoint := by
    refine Set.disjoint_left.mpr ?_
    intro x hxM hxS
    have hxm : x = m := by simpa using hxM
    exact hm_not_mem_source (hxm.symm ▸ hxS)
  zero_nonendpoint := zero_nonendpoint
  marker_nonendpoint := by
    intro x hxM
    have hxm : x = m := by simpa using hxM
    simpa [hxm] using hm_nonendpoint
  payload_nonzero := payload_nonzero
  payload_nonone := payload_nonone
  payload_nonloop := payload_nonloop
  payload_noncomplement := payload_noncomplement

theorem singleton_toFPFRepresentable [NeZero n]
    {Z : Set (BoolSeq n)}
    {payload : MarkerCompatiblePayload (n := n)}
    {m : BoolSeq n}
    {G K : Subgroup (Equiv.Perm (Fin n))}
    (payload_stabilizer_eq_K : payload.literalGraphStabilizer = K)
    (exact_intersection : K ⊓ markerPointStabilizer m = G)
    (zero_invariant : G ≤ relationStabilizer Z)
    (hm_not_mem_Z : m ∉ Z)
    (zero_payload_disjoint : Disjoint Z payload.source)
    (hm_not_mem_source : m ∉ payload.source)
    (zero_nonendpoint : ∀ x ∈ Z, x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one)
    (hm_nonendpoint : m ≠ BoolSeq.zero ∧ m ≠ BoolSeq.one)
    (payload_nonzero : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.zero)
    (payload_nonone : ∀ x ∈ payload.source, payload.value x ≠ BoolSeq.one)
    (payload_nonloop : ∀ x ∈ payload.source, payload.value x ≠ x)
    (payload_noncomplement : ∀ x ∈ payload.source, payload.value x ≠ x.complement) :
    FPFRepresentable G := by
  exact
    (ofSingletonMarker Z payload m G K
      payload_stabilizer_eq_K
      exact_intersection
      zero_invariant
      hm_not_mem_Z
      zero_payload_disjoint
      hm_not_mem_source
      zero_nonendpoint
      hm_nonendpoint
      payload_nonzero
      payload_nonone
      payload_nonloop
      payload_noncomplement).toFPFRepresentable

end NormalOvergroupMarkerDescentData

end PermGroupBoolean.Q2fpf

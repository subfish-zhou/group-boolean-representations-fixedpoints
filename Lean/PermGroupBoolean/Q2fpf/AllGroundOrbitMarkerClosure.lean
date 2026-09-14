import PermGroupBoolean.Q2fpf.AllGroundOrbitMarkerPrefixInheritance
import PermGroupBoolean.Q2fpf.InvariantBinaryMarkerClosure
import PermGroupBoolean.Q2fpf.OneGroundOrbitRegularBase

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralLift

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {N : ℕ}

private def markerEmptyRightEquiv (N : ℕ) :
    Fin N ≃ RightSubtype (∅ : Set (Fin N)) where
  toFun := fun i => ⟨i, by simp⟩
  invFun := fun i => i.1
  left_inv := by intro i; rfl
  right_inv := by intro i; cases i; rfl

private theorem markerEmptyRestrictionImage_eq_transportSubgroup
    (G : Subgroup (GroundPerm N)) :
    B G (∅ : Set (Fin N)) (by
      intro g i
      simp) =
      transportSubgroup
        ((markerEmptyRightEquiv N).trans (rightChart (∅ : Set (Fin N)))) G := by
  ext τ
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, g.2, by
      ext i
      simp [rightRestrictionHom, rightSubtypeHom, rightSubtypePerm, markerEmptyRightEquiv]⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, hσ⟩, by
      ext i
      simp [rightRestrictionHom, rightSubtypeHom, rightSubtypePerm, markerEmptyRightEquiv]⟩

private def markerEndpointFPFDatum_B_congr
    (G : Subgroup (GroundPerm N)) {U V : Set (Fin N)}
    (hU : ∀ g : G, ∀ i : Fin N, i ∈ U ↔ g.1 i ∈ U)
    (hV : ∀ g : G, ∀ i : Fin N, i ∈ V ↔ g.1 i ∈ V)
    (hUV : U = V)
    (d : MarkerEndpointFPFDatum (B G U hU)) :
    MarkerEndpointFPFDatum (B G V hV) := by
  subst V
  have hp : hU = hV := Subsingleton.elim _ _
  subst hp
  exact d

/-- 单轨道时，唯一轨道限制上的 marker-endpoint 数据可沿空补集图表传回原群。 -/
noncomputable def oneGroundOrbitMarkerDatum
    (G : Subgroup (GroundPerm N))
    (hOne : (groundOrbitFinPartitionData G).m = 1)
    (hAll : AllGroundOrbitRestrictionsMarker G) :
    MarkerEndpointFPFDatum G := by
  let b : Fin (groundOrbitFinPartitionData G).m := hOne ▸ (0 : Fin 1)
  have hOrbit : canonicalGroundOrbit G b = Set.univ := by
    ext i
    change (groundOrbitFinPartitionData G).blockIndex i = b ↔ True
    constructor
    · intro _
      trivial
    · intro _
      apply Fin.ext
      have hi := ((groundOrbitFinPartitionData G).blockIndex i).isLt
      have hb := b.isLt
      omega
  have hCompl : (canonicalGroundOrbit G b)ᶜ = (∅ : Set (Fin N)) := by
    simp [hOrbit]
  let hEmptyStable : ∀ g : G, ∀ i : Fin N,
      i ∈ (∅ : Set (Fin N)) ↔ g.1 i ∈ (∅ : Set (Fin N)) := by
    intro g i
    simp
  let e : Fin N ≃ Fin (rightCard (∅ : Set (Fin N))) :=
    (markerEmptyRightEquiv N).trans (rightChart (∅ : Set (Fin N)))
  have hRestrOrbit :
      MarkerEndpointFPFDatum
        (B G (canonicalGroundOrbit G b)ᶜ (canonicalGroundOrbit_compl_stable G b)) := by
    simpa [groundOrbitRestrictionImage] using hAll b
  have hRestr : MarkerEndpointFPFDatum
      (B G (∅ : Set (Fin N)) hEmptyStable) := by
    exact markerEndpointFPFDatum_B_congr G
      (canonicalGroundOrbit_compl_stable G b) hEmptyStable hCompl hRestrOrbit
  have hTransport : B G (∅ : Set (Fin N)) hEmptyStable = transportSubgroup e G := by
    simpa [e] using markerEmptyRestrictionImage_eq_transportSubgroup (G := G)
  exact ((hRestr.transportEq hTransport).transport e.symm).transportEq
    (transportSubgroup_symm_eq e G)

/-- 末轨道分裂时，右侧限制上的 marker-endpoint 数据直接取自对应的末轨道限制像。 -/
noncomputable def lastGroundOrbitRightMarkerDatum [NeZero N]
    (G : Subgroup (GroundPerm N))
    (hAll : AllGroundOrbitRestrictionsMarker G) :
    MarkerEndpointFPFDatum
      (B G
        (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1))
        (groundOrbitPrefix_stable G _)) := by
  let b := lastGroundOrbitIndex G
  have hpref :
      groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1) =
        (canonicalGroundOrbit G b)ᶜ := by
    apply compl_injective
    simpa [b] using groundOrbitPrefix_pred_compl_eq_last G
  have hRightOrbit :
      MarkerEndpointFPFDatum
        (B G (canonicalGroundOrbit G b)ᶜ (canonicalGroundOrbit_compl_stable G b)) := by
    simpa [groundOrbitRestrictionImage] using hAll b
  exact markerEndpointFPFDatum_B_congr G
    (canonicalGroundOrbit_compl_stable G b)
    (groundOrbitPrefix_stable G _)
    hpref.symm
    hRightOrbit

/-- 若每个底集轨道上的实际限制像都已携带 marker-endpoint 无不动点数据，
则可沿轨道前缀作强归纳，构造原群的总 marker-endpoint 数据。 -/
noncomputable def allGroundOrbitMarkerEndpointFPFDatum
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsMarker G) :
    MarkerEndpointFPFDatum G :=
  Nat.strongRecOn
    (motive := fun n =>
      (H : Subgroup (GroundPerm n)) →
      NeZero n →
      AllGroundOrbitRestrictionsMarker H →
      MarkerEndpointFPFDatum H)
    N
    (fun n ih H hnz hMarker => by
      letI : NeZero n := hnz
      let m := (groundOrbitFinPartitionData H).m
      by_cases hOne : m = 1
      · exact oneGroundOrbitMarkerDatum H (by simpa [m] using hOne) hMarker
      · have hmPos : 0 < m := by
          simpa [m] using groundOrbitPartition_m_pos H
        have hm : 2 ≤ m := by omega
        let U := groundOrbitPrefix H (m - 1)
        have hU :
            ∀ g : H, ∀ x : Fin n, x ∈ U ↔ g.1 x ∈ U := by
          simpa [U] using groundOrbitPrefix_stable H (m - 1)
        have hLeftLt : leftCard U < n := by
          simpa [U, m] using leftCard_groundOrbitPrefix_pred_lt H
        have hLeftPos : 0 < leftCard U := by
          simpa [U, m] using leftCard_groundOrbitPrefix_pred_pos H hm
        letI : NeZero (leftCard U) := ⟨Nat.ne_of_gt hLeftPos⟩
        have hLeftMarker :
            AllGroundOrbitRestrictionsMarker (A H U hU) := by
          simpa [U, m] using
            leftPredPrefix_allGroundOrbitRestrictionsMarker H hMarker
        have leftDatum : MarkerEndpointFPFDatum (A H U hU) :=
          ih (leftCard U) hLeftLt (A H U hU) inferInstance hLeftMarker
        have rightDatum : MarkerEndpointFPFDatum (B H U hU) := by
          simpa [U, m] using lastGroundOrbitRightMarkerDatum H hMarker
        exact invariantBinaryMarkerActualDatum H U hU leftDatum rightDatum)
    G inferInstance hAll

/-- 由全部底集轨道限制的 marker-endpoint 数据得到的原坐标 Boolean 映射。 -/
noncomputable def allGroundOrbitMarkerMap
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsMarker G) :
    BoolSeq N → BoolSeq N :=
  (allGroundOrbitMarkerEndpointFPFDatum G hAll).map

/-- 上述映射的对称群恰为原群。 -/
theorem allGroundOrbitMarkerMap_symm_eq
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsMarker G) :
    Sym (allGroundOrbitMarkerMap G hAll) = G := by
  simpa [allGroundOrbitMarkerMap] using
    (allGroundOrbitMarkerEndpointFPFDatum G hAll).sym_eq

/-- 上述映射无不动点。 -/
theorem allGroundOrbitMarkerMap_fixedPointFree
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsMarker G) :
    FixedPointFree (allGroundOrbitMarkerMap G hAll) := by
  simpa [allGroundOrbitMarkerMap] using
    (allGroundOrbitMarkerEndpointFPFDatum G hAll).fixedPointFree

/-- 全部底集轨道限制已有 marker-endpoint 数据蕴含原群具有无不动点 Boolean 表示。 -/
theorem allGroundOrbitMarker_fpfRepresentable
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsMarker G) :
    FPFRepresentable G :=
  ⟨allGroundOrbitMarkerMap G hAll,
    allGroundOrbitMarkerMap_symm_eq G hAll,
    allGroundOrbitMarkerMap_fixedPointFree G hAll⟩

/-- 面向 Q2 主流程的兼容端点；前提中的表示性分支在总闭包中不再额外使用。 -/
theorem q2fpf_allGroundOrbitMarkerClosure
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsMarker G) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact allGroundOrbitMarker_fpfRepresentable G hAll

end

end PermGroupBoolean.Q2fpf

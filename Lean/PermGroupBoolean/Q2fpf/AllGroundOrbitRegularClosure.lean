import PermGroupBoolean.Q2fpf.AllGroundOrbitRegularPrefixInheritance
import PermGroupBoolean.Q2fpf.InvariantBinaryRegularClosure
import PermGroupBoolean.Q2fpf.OneGroundOrbitRegularBase

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {N : ℕ}

/-- 若每个底集轨道上的限制作用都正则，则可沿轨道前缀作强归纳，
构造原群的标记端点无不动点数据。 -/
noncomputable def allGroundOrbitRegularMarkerEndpointFPFDatum
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsRegular G) :
    MarkerEndpointFPFDatum G :=
  Nat.strongRecOn
    (motive := fun n =>
      (H : Subgroup (GroundPerm n)) →
      NeZero n →
      AllGroundOrbitRestrictionsRegular H →
      MarkerEndpointFPFDatum H)
    N
    (fun n ih H hnz hRegular => by
      letI : NeZero n := hnz
      let m := (groundOrbitFinPartitionData H).m
      by_cases hOne : m = 1
      · exact oneGroundOrbitMarkerEndpointFPFDatum H (by simpa [m] using hOne) hRegular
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
        have hLeftRegular :
            AllGroundOrbitRestrictionsRegular (A H U hU) := by
          simpa [U, m] using
            leftPredPrefix_allGroundOrbitRestrictionsRegular H hRegular
        have leftDatum : MarkerEndpointFPFDatum (A H U hU) :=
          ih (leftCard U) hLeftLt (A H U hU) inferInstance hLeftRegular
        have hRightRegular :
            IsRegularPermutationSubgroup (B H U hU) := by
          simpa [U, m] using
            lastGroundOrbit_rightRestriction_regular H hRegular
        exact invariantBinaryRegularActualDatumFromMarker
          H U hU leftDatum hRightRegular)
    G inferInstance hAll

/-- 由全部正则底集轨道限制得到的原坐标 Boolean 映射。 -/
noncomputable def allGroundOrbitRegularMap
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsRegular G) :
    BoolSeq N → BoolSeq N :=
  (allGroundOrbitRegularMarkerEndpointFPFDatum G hAll).map

/-- 上述映射的对称群恰为原群。 -/
theorem allGroundOrbitRegularMap_symm_eq
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsRegular G) :
    Sym (allGroundOrbitRegularMap G hAll) = G := by
  simpa [allGroundOrbitRegularMap] using
    (allGroundOrbitRegularMarkerEndpointFPFDatum G hAll).sym_eq

/-- 上述映射无不动点。 -/
theorem allGroundOrbitRegularMap_fixedPointFree
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsRegular G) :
    FixedPointFree (allGroundOrbitRegularMap G hAll) := by
  simpa [allGroundOrbitRegularMap] using
    (allGroundOrbitRegularMarkerEndpointFPFDatum G hAll).fixedPointFree

/-- 全部底集轨道限制正则蕴含原群具有无不动点 Boolean 表示。 -/
theorem allGroundOrbitRegular_fpfRepresentable
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsRegular G) :
    FPFRepresentable G :=
  ⟨allGroundOrbitRegularMap G hAll,
    allGroundOrbitRegularMap_symm_eq G hAll,
    allGroundOrbitRegularMap_fixedPointFree G hAll⟩

/-- 面向 Q2 主流程的兼容端点；数据已由无条件闭包定理构造。 -/
theorem q2fpf_allGroundOrbitRegularClosure
    (G : Subgroup (GroundPerm N))
    [NeZero N]
    (hAll : AllGroundOrbitRestrictionsRegular G) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact allGroundOrbitRegular_fpfRepresentable G hAll

end

end PermGroupBoolean.Q2fpf

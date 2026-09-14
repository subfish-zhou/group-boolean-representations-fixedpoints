import PermGroupBoolean.Q2fpf.ActiveLabelMeet
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

noncomputable section

/-- same-source 子族的索引类型。 -/
abbrev SameSourceIndex
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) :=
  { α // α ∈ S }

/-- 在共同 source 上记录各个 label 值的 tuple。 -/
abbrev DiagonalTuple
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) :=
  SameSourceIndex (G := G) S → BoolSeq n

/-- tuple 上逐坐标的 diagonal 右作用。 -/
def diagonalTupleRightAct
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)}
    (v : DiagonalTuple (G := G) S) (σ : Equiv.Perm (Fin n)) :
    DiagonalTuple (G := G) S :=
  fun i => (v i).rightAct σ

@[simp] theorem diagonalTupleRightAct_apply
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)}
    (v : DiagonalTuple (G := G) S) (σ : Equiv.Perm (Fin n))
    (i : SameSourceIndex (G := G) S) :
    diagonalTupleRightAct v σ i = (v i).rightAct σ := rfl

@[simp] theorem diagonalTupleRightAct_one
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)}
    (v : DiagonalTuple (G := G) S) :
    diagonalTupleRightAct v 1 = v := by
  funext i
  simp [diagonalTupleRightAct]

theorem diagonalTupleRightAct_mul
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)}
    (v : DiagonalTuple (G := G) S)
    (σ τ : Equiv.Perm (Fin n)) :
    diagonalTupleRightAct v (σ * τ) =
      diagonalTupleRightAct (diagonalTupleRightAct v σ) τ := by
  funext i
  simp [diagonalTupleRightAct, BoolSeq.rightAct_mul]

/-- 同一 source 上的 diagonal label map。 -/
def diagonalLabelMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (x : BoolSeq n) :
    DiagonalTuple (G := G) S :=
  fun i => i.1.label x

@[simp] theorem diagonalLabelMap_apply
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)}
    (x : BoolSeq n) (i : SameSourceIndex (G := G) S) :
    diagonalLabelMap (G := G) S x i = i.1.label x := rfl

/-- diagonal label map 的图。共同 source 用代表 `α₀` 固定。 -/
def diagonalLabelGraph
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) :
    Set (BoolSeq n × DiagonalTuple (G := G) S) :=
  { p | p.1 ∈ α₀.source ∧ p.2 = diagonalLabelMap (G := G) S p.1 }

/-- 在 `BoolSeq × tuple` 图上对应的 pairwise preservation。 -/
def preservesDiagonalPairwise
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G))
    (Γ : Set (BoolSeq n × DiagonalTuple (G := G) S))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ p ∈ Γ, (p.1.rightAct σ, diagonalTupleRightAct p.2 σ) ∈ Γ

@[simp] theorem preservesDiagonalPairwise_one
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G))
    (Γ : Set (BoolSeq n × DiagonalTuple (G := G) S)) :
    preservesDiagonalPairwise (G := G) S Γ 1 := by
  intro p hp
  simpa [diagonalTupleRightAct] using hp

theorem preservesDiagonalPairwise_mul
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)}
    {Γ : Set (BoolSeq n × DiagonalTuple (G := G) S)}
    {σ τ : Equiv.Perm (Fin n)}
    (hσ : preservesDiagonalPairwise (G := G) S Γ σ)
    (hτ : preservesDiagonalPairwise (G := G) S Γ τ) :
    preservesDiagonalPairwise (G := G) S Γ (σ * τ) := by
  intro p hp
  have h1 :
      (p.1.rightAct (σ * τ), diagonalTupleRightAct p.2 (σ * τ)) =
        ((p.1.rightAct σ).rightAct τ,
          diagonalTupleRightAct (diagonalTupleRightAct p.2 σ) τ) := by
    simp [diagonalTupleRightAct_mul, BoolSeq.rightAct_mul]
  rw [h1]
  exact hτ _ (hσ _ hp)

/-- `graphStabIn` 在 diagonal tuple 图上的准确对应版本。 -/
def diagonalGraphStabIn
    {G : Subgroup (Equiv.Perm (Fin n))}
    (U : Subgroup (Equiv.Perm (Fin n)))
    (S : Finset (ActiveFPFLabel G))
    (Γ : Set (BoolSeq n × DiagonalTuple (G := G) S)) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ | σ ∈ U ∧
    preservesDiagonalPairwise (G := G) S Γ σ ∧
    preservesDiagonalPairwise (G := G) S Γ σ⁻¹ }
  one_mem' := by
    refine ⟨U.one_mem, ?_, ?_⟩
    · exact preservesDiagonalPairwise_one (G := G) S Γ
    · simp [preservesDiagonalPairwise_one]
  mul_mem' := by
    intro σ τ hσ hτ
    refine ⟨U.mul_mem hσ.1 hτ.1,
      preservesDiagonalPairwise_mul hσ.2.1 hτ.2.1, ?_⟩
    have hinv : (σ * τ)⁻¹ = τ⁻¹ * σ⁻¹ := mul_inv_rev σ τ
    rw [hinv]
    exact preservesDiagonalPairwise_mul hτ.2.2 hσ.2.2
  inv_mem' := by
    intro σ hσ
    refine ⟨U.inv_mem hσ.1, hσ.2.2, ?_⟩
    simpa using hσ.2.1

theorem diagonalGraphStabIn_mem_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (U : Subgroup (Equiv.Perm (Fin n)))
    (S : Finset (ActiveFPFLabel G))
    (Γ : Set (BoolSeq n × DiagonalTuple (G := G) S))
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ diagonalGraphStabIn (G := G) U S Γ ↔
      σ ∈ U ∧
      preservesDiagonalPairwise (G := G) S Γ σ ∧
      preservesDiagonalPairwise (G := G) S Γ σ⁻¹ :=
  Iff.rfl

/-- diagonal graph stabilizer：定义上与 `graphStabIn` 的双向条件完全平行。 -/
def sameSourceDiagonalStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) :
    Subgroup (Equiv.Perm (Fin n)) :=
  diagonalGraphStabIn (G := G) (outsideStab G) S
    (diagonalLabelGraph (G := G) S α₀)

/-- 有限族逐项交写成 `iInf`。 -/
def sameSourceStabIntersection
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  ⨅ i : SameSourceIndex (G := G) S, activeLabelStab i.1

theorem mem_sameSourceStabIntersection_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ sameSourceStabIntersection (G := G) S ↔
      ∀ α ∈ S, σ ∈ activeLabelStab α := by
  constructor
  · intro hσ α hα
    exact (Subgroup.mem_iInf.mp hσ) ⟨α, hα⟩
  · intro hσ
    refine Subgroup.mem_iInf.mpr ?_
    intro i
    exact hσ i.1 i.2

theorem preservesDiagonalPairwise_diagonalLabelGraph_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G)
    (σ : Equiv.Perm (Fin n)) :
    preservesDiagonalPairwise (G := G) S
        (diagonalLabelGraph (G := G) S α₀) σ ↔
      ∀ x ∈ α₀.source,
        x.rightAct σ ∈ α₀.source ∧
        diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ =
          diagonalLabelMap (G := G) S (x.rightAct σ) := by
  constructor
  · intro h x hx
    have hpair := h (x, diagonalLabelMap (G := G) S x) (by
      exact ⟨hx, rfl⟩)
    exact hpair
  · intro h p hp
    rcases p with ⟨x, v⟩
    simp [diagonalLabelGraph] at hp ⊢
    rcases hp with ⟨hx, rfl⟩
    exact h x hx

theorem mem_sameSourceDiagonalStab_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ sameSourceDiagonalStab (G := G) S α₀ ↔
      σ ∈ outsideStab G ∧
      (∀ x ∈ α₀.source,
        x.rightAct σ ∈ α₀.source ∧
        diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ =
          diagonalLabelMap (G := G) S (x.rightAct σ)) ∧
      (∀ x ∈ α₀.source,
        x.rightAct σ⁻¹ ∈ α₀.source ∧
        diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ⁻¹ =
          diagonalLabelMap (G := G) S (x.rightAct σ⁻¹)) := by
  rw [sameSourceDiagonalStab, diagonalGraphStabIn_mem_iff,
    preservesDiagonalPairwise_diagonalLabelGraph_iff,
    preservesDiagonalPairwise_diagonalLabelGraph_iff]

theorem sameSourceStabIntersection_eq_diagonalStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)}
    {α₀ : ActiveFPFLabel G}
    (hα₀ : α₀ ∈ S)
    (hsource : ∀ α ∈ S, α.source = α₀.source) :
    sameSourceStabIntersection (G := G) S =
      sameSourceDiagonalStab (G := G) S α₀ := by
  ext σ
  constructor
  · intro hσ
    have hAll : ∀ α ∈ S, σ ∈ activeLabelStab α :=
      (mem_sameSourceStabIntersection_iff (G := G)).1 hσ
    have hσ₀ : σ ∈ activeLabelStab α₀ := hAll α₀ hα₀
    refine (mem_sameSourceDiagonalStab_iff (G := G) S α₀ σ).2 ?_
    refine ⟨hσ₀.1, ?_, ?_⟩
    · intro x hx
      have hpair₀ := hσ₀.2.1 (x, α₀.label x) (by exact ⟨hx, rfl⟩)
      refine ⟨hpair₀.1, ?_⟩
      funext i
      have hxi : x ∈ i.1.source := by
        simpa [hsource i.1 i.2] using hx
      have hpairi := (hAll i.1 i.2).2.1 (x, i.1.label x) (by
        exact ⟨hxi, rfl⟩)
      simpa [diagonalTupleRightAct, diagonalLabelMap] using hpairi.2
    · intro x hx
      have hpair₀ := hσ₀.2.2 (x, α₀.label x) (by exact ⟨hx, rfl⟩)
      refine ⟨hpair₀.1, ?_⟩
      funext i
      have hxi : x ∈ i.1.source := by
        simpa [hsource i.1 i.2] using hx
      have hpairi := (hAll i.1 i.2).2.2 (x, i.1.label x) (by
        exact ⟨hxi, rfl⟩)
      simpa [diagonalTupleRightAct, diagonalLabelMap] using hpairi.2
  · intro hσ
    have hdiag :=
      (mem_sameSourceDiagonalStab_iff (G := G) S α₀ σ).1 hσ
    refine (mem_sameSourceStabIntersection_iff (G := G)).2 ?_
    intro α hα
    have hαsource : α.source = α₀.source := hsource α hα
    refine ⟨hdiag.1, ?_, ?_⟩
    · intro p hp
      rcases hp with ⟨hpSource, hpLabel⟩
      have hpSource₀ : p.1 ∈ α₀.source := by
        simpa [hαsource] using hpSource
      have hpres := hdiag.2.1 p.1 hpSource₀
      refine ⟨?_, ?_⟩
      · simpa [hαsource] using hpres.1
      · calc
          p.2.rightAct σ = (α.label p.1).rightAct σ := by rw [hpLabel]
          _ = α.label (p.1.rightAct σ) := by
              simpa [diagonalTupleRightAct, diagonalLabelMap] using
                congrFun hpres.2 ⟨α, hα⟩
    · intro p hp
      rcases hp with ⟨hpSource, hpLabel⟩
      have hpSource₀ : p.1 ∈ α₀.source := by
        simpa [hαsource] using hpSource
      have hpres := hdiag.2.2 p.1 hpSource₀
      refine ⟨?_, ?_⟩
      · simpa [hαsource] using hpres.1
      · calc
          p.2.rightAct σ⁻¹ = (α.label p.1).rightAct σ⁻¹ := by rw [hpLabel]
          _ = α.label (p.1.rightAct σ⁻¹) := by
              simpa [diagonalTupleRightAct, diagonalLabelMap] using
                congrFun hpres.2 ⟨α, hα⟩

/-- diagonal image。 -/
def diagonalImage
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) :
    Set (DiagonalTuple (G := G) S) :=
  { v | ∃ x ∈ α₀.source, v = diagonalLabelMap (G := G) S x }

/-- 把 diagonal image 打包成有限型，便于给出容量必要条件。 -/
abbrev DiagonalImageType
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) :=
  { v // v ∈ diagonalImage (G := G) S α₀ }

noncomputable instance diagonalImageTypeFintype
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) :
    Fintype (DiagonalImageType (G := G) S α₀) :=
  by
    classical
    letI : Finite (DiagonalTuple (G := G) S) := inferInstance
    exact Fintype.ofFinite _

/-- 为了从压缩 label 的稳定子反推出 tuple 稳定子，需要对 `outsideStab G` 轨道上的
必要部分要求 injective。 -/
def diagonalOrbitImage
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) :
    Set (DiagonalTuple (G := G) S) :=
  { v | ∃ x ∈ α₀.source, ∃ σ ∈ outsideStab G,
      v = diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ }

/-- `outsideStab G` 轨道闭包后的 diagonal image 打包成有限型。 -/
abbrev DiagonalOrbitImageType
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) :=
  { v // v ∈ diagonalOrbitImage (G := G) S α₀ }

noncomputable instance diagonalOrbitImageTypeFintype
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) :
    Fintype (DiagonalOrbitImageType (G := G) S α₀) :=
  by
    classical
    letI : Finite (DiagonalTuple (G := G) S) := inferInstance
    exact Fintype.ofFinite _

theorem diagonalImage_subset_diagonalOrbitImage
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) :
    diagonalImage (G := G) S α₀ ⊆ diagonalOrbitImage (G := G) S α₀ := by
  intro v hv
  rcases hv with ⟨x, hx, rfl⟩
  refine ⟨x, hx, 1, (outsideStab G).one_mem, ?_⟩
  simp

/-- 压缩编码所需的显式数据与条件。没有任何“直接给出目标等式”的字段。 -/
structure SameSourceEncoding
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (α₀ : ActiveFPFLabel G) where
  encode : DiagonalTuple (G := G) S → BoolSeq n
  injOn_orbitImage :
    Set.InjOn encode (diagonalOrbitImage (G := G) S α₀)
  equivariant :
    ∀ σ ∈ outsideStab G, ∀ x ∈ α₀.source,
      encode (diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ) =
        (encode (diagonalLabelMap (G := G) S x)).rightAct σ
  fpf :
    ∀ x ∈ α₀.source, encode (diagonalLabelMap (G := G) S x) ≠ x
  active :
    ∃ x ∈ α₀.source, encode (diagonalLabelMap (G := G) S x) ∉ fullyFixed G

namespace SameSourceEncoding

theorem injOn_diagonalImage
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (E : SameSourceEncoding (G := G) S α₀) :
    Set.InjOn E.encode (diagonalImage (G := G) S α₀) := by
  intro a ha b hb hab
  exact E.injOn_orbitImage
    ((diagonalImage_subset_diagonalOrbitImage (G := G) S α₀) ha)
    ((diagonalImage_subset_diagonalOrbitImage (G := G) S α₀) hb)
    hab

/-- 用显式编码数据打包得到的新 active label。 -/
def packedLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hsource : ∀ α ∈ S, α.source = α₀.source)
    (E : SameSourceEncoding (G := G) S α₀) :
    ActiveFPFLabel G where
  source := α₀.source
  label := fun x => E.encode (diagonalLabelMap (G := G) S x)
  source_outside := α₀.source_outside
  source_invariant := α₀.source_invariant
  source_transitive := α₀.source_transitive
  equivariant := by
    intro σ hσ x hx
    have hdiag :
        diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ =
          diagonalLabelMap (G := G) S (x.rightAct σ) := by
      funext i
      have hxi : x ∈ i.1.source := by
        simpa [hsource i.1 i.2] using hx
      simpa [diagonalTupleRightAct, diagonalLabelMap] using
        (i.1.equivariant σ hσ x hxi).symm
    calc
      E.encode (diagonalLabelMap (G := G) S (x.rightAct σ))
          = E.encode (diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ) := by
              rw [hdiag]
      _ = (E.encode (diagonalLabelMap (G := G) S x)).rightAct σ := by
            exact E.equivariant σ (le_outsideStab G hσ) x hx
  fpf := E.fpf
  active := E.active

theorem activeLabelStab_packedLabel_eq_diagonalStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hsource : ∀ α ∈ S, α.source = α₀.source)
    (E : SameSourceEncoding (G := G) S α₀) :
    activeLabelStab (E.packedLabel hsource) =
      sameSourceDiagonalStab (G := G) S α₀ := by
  ext σ
  constructor
  · intro hσ
    refine (mem_sameSourceDiagonalStab_iff (G := G) S α₀ σ).2 ?_
    refine ⟨hσ.1, ?_, ?_⟩
    · intro x hx
      have hpair :=
        hσ.2.1 (x, (E.packedLabel hsource).label x) (by
          exact ⟨hx, rfl⟩)
      refine ⟨hpair.1, ?_⟩
      have hPackedEq :
          (E.encode (diagonalLabelMap (G := G) S x)).rightAct σ =
            E.encode (diagonalLabelMap (G := G) S (x.rightAct σ)) := by
        simpa [packedLabel] using hpair.2
      have hEncodeEq :
          E.encode (diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ) =
            E.encode (diagonalLabelMap (G := G) S (x.rightAct σ)) := by
        calc
          E.encode (diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ)
              = (E.encode (diagonalLabelMap (G := G) S x)).rightAct σ := by
                  exact E.equivariant σ hσ.1 x hx
          _ = E.encode (diagonalLabelMap (G := G) S (x.rightAct σ)) := hPackedEq
      have hLeft :
          diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ ∈
            diagonalOrbitImage (G := G) S α₀ := by
        exact ⟨x, hx, σ, hσ.1, rfl⟩
      have hRight :
          diagonalLabelMap (G := G) S (x.rightAct σ) ∈
            diagonalOrbitImage (G := G) S α₀ := by
        refine (diagonalImage_subset_diagonalOrbitImage (G := G) S α₀) ?_
        exact ⟨x.rightAct σ, hpair.1, rfl⟩
      exact E.injOn_orbitImage hLeft hRight hEncodeEq
    · intro x hx
      have hpair :=
        hσ.2.2 (x, (E.packedLabel hsource).label x) (by
          exact ⟨hx, rfl⟩)
      refine ⟨hpair.1, ?_⟩
      have hσinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσ.1
      have hPackedEq :
          (E.encode (diagonalLabelMap (G := G) S x)).rightAct σ⁻¹ =
            E.encode (diagonalLabelMap (G := G) S (x.rightAct σ⁻¹)) := by
        simpa [packedLabel] using hpair.2
      have hEncodeEq :
          E.encode (diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ⁻¹) =
            E.encode (diagonalLabelMap (G := G) S (x.rightAct σ⁻¹)) := by
        calc
          E.encode (diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ⁻¹)
              = (E.encode (diagonalLabelMap (G := G) S x)).rightAct σ⁻¹ := by
                  exact E.equivariant σ⁻¹ hσinvU x hx
          _ = E.encode (diagonalLabelMap (G := G) S (x.rightAct σ⁻¹)) := hPackedEq
      have hLeft :
          diagonalTupleRightAct (diagonalLabelMap (G := G) S x) σ⁻¹ ∈
            diagonalOrbitImage (G := G) S α₀ := by
        exact ⟨x, hx, σ⁻¹, (outsideStab G).inv_mem hσ.1, rfl⟩
      have hRight :
          diagonalLabelMap (G := G) S (x.rightAct σ⁻¹) ∈
            diagonalOrbitImage (G := G) S α₀ := by
        refine (diagonalImage_subset_diagonalOrbitImage (G := G) S α₀) ?_
        exact ⟨x.rightAct σ⁻¹, hpair.1, rfl⟩
      exact E.injOn_orbitImage hLeft hRight hEncodeEq
  · intro hσ
    have hdiag :=
      (mem_sameSourceDiagonalStab_iff (G := G) S α₀ σ).1 hσ
    refine ⟨hdiag.1, ?_, ?_⟩
    · intro p hp
      rcases hp with ⟨hpSource, hpLabel⟩
      have hpres := hdiag.2.1 p.1 hpSource
      have hpLabel' :
          p.2 = E.encode (diagonalLabelMap (G := G) S p.1) := by
        simpa [packedLabel] using hpLabel
      refine ⟨hpres.1, ?_⟩
      calc
        p.2.rightAct σ
            = (E.encode (diagonalLabelMap (G := G) S p.1)).rightAct σ := by
                rw [hpLabel']
        _ = E.encode
              (diagonalTupleRightAct (diagonalLabelMap (G := G) S p.1) σ) := by
              symm
              exact E.equivariant σ hdiag.1 p.1 hpSource
        _ = E.encode (diagonalLabelMap (G := G) S (p.1.rightAct σ)) := by
              rw [hpres.2]
    · intro p hp
      rcases hp with ⟨hpSource, hpLabel⟩
      have hpres := hdiag.2.2 p.1 hpSource
      have hpLabel' :
          p.2 = E.encode (diagonalLabelMap (G := G) S p.1) := by
        simpa [packedLabel] using hpLabel
      have hσinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hdiag.1
      refine ⟨hpres.1, ?_⟩
      calc
        p.2.rightAct σ⁻¹
            = (E.encode (diagonalLabelMap (G := G) S p.1)).rightAct σ⁻¹ := by
                rw [hpLabel']
        _ = E.encode
              (diagonalTupleRightAct (diagonalLabelMap (G := G) S p.1) σ⁻¹) := by
              symm
              exact E.equivariant σ⁻¹ hσinvU p.1 hpSource
        _ = E.encode (diagonalLabelMap (G := G) S (p.1.rightAct σ⁻¹)) := by
              rw [hpres.2]

theorem activeLabelStab_packedLabel_eq_sameSourceStabIntersection
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hα₀ : α₀ ∈ S)
    (hsource : ∀ α ∈ S, α.source = α₀.source)
    (E : SameSourceEncoding (G := G) S α₀) :
    activeLabelStab (E.packedLabel hsource) =
      sameSourceStabIntersection (G := G) S := by
  rw [activeLabelStab_packedLabel_eq_diagonalStab (G := G) hsource E,
    ← sameSourceStabIntersection_eq_diagonalStab (G := G) hα₀ hsource]

theorem mem_activeLabelStab_packedLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hα₀ : α₀ ∈ S)
    (hsource : ∀ α ∈ S, α.source = α₀.source)
    (E : SameSourceEncoding (G := G) S α₀)
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ activeLabelStab (E.packedLabel hsource) ↔
      ∀ α ∈ S, σ ∈ activeLabelStab α := by
  rw [activeLabelStab_packedLabel_eq_sameSourceStabIntersection
      (G := G) hα₀ hsource E,
    mem_sameSourceStabIntersection_iff]

theorem diagonalImage_card_le
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (E : SameSourceEncoding (G := G) S α₀) :
    Fintype.card (DiagonalImageType (G := G) S α₀) ≤
      Fintype.card (BoolSeq n) := by
  classical
  let f : DiagonalImageType (G := G) S α₀ → BoolSeq n :=
    fun v => E.encode v.1
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact E.injOn_diagonalImage a.2 b.2 hab
  exact Fintype.card_le_of_injective f hf

theorem diagonalOrbitImage_card_le
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (E : SameSourceEncoding (G := G) S α₀) :
    Fintype.card (DiagonalOrbitImageType (G := G) S α₀) ≤
      Fintype.card (BoolSeq n) := by
  classical
  let f : DiagonalOrbitImageType (G := G) S α₀ → BoolSeq n :=
    fun v => E.encode v.1
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact E.injOn_orbitImage a.2 b.2 hab
  exact Fintype.card_le_of_injective f hf

theorem not_nonempty_sameSourceEncoding_of_diagonalImage_card_gt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hcard :
      Fintype.card (DiagonalImageType (G := G) S α₀) >
        Fintype.card (BoolSeq n)) :
    ¬ Nonempty (SameSourceEncoding (G := G) S α₀) := by
  intro hE
  rcases hE with ⟨E⟩
  exact Nat.not_le_of_lt hcard (diagonalImage_card_le (G := G) E)

theorem not_nonempty_sameSourceEncoding_of_diagonalOrbitImage_card_gt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hcard :
      Fintype.card (DiagonalOrbitImageType (G := G) S α₀) >
        Fintype.card (BoolSeq n)) :
    ¬ Nonempty (SameSourceEncoding (G := G) S α₀) := by
  intro hE
  rcases hE with ⟨E⟩
  exact Nat.not_le_of_lt hcard (diagonalOrbitImage_card_le (G := G) E)

end SameSourceEncoding

/-- 把原 family 中的 same-source 子族整体替换成一个压缩 label。 -/
def replaceSameSourceFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    (T S : Finset (ActiveFPFLabel G))
    (packed : ActiveFPFLabel G) :
    Finset (ActiveFPFLabel G) :=
  by
    classical
    exact insert packed (T \ S)

theorem mem_all_activeLabelStab_replaceSameSourceFamily_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {T S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hST : S ⊆ T)
    (hα₀ : α₀ ∈ S)
    (hsource : ∀ α ∈ S, α.source = α₀.source)
    (E : SameSourceEncoding (G := G) S α₀)
    {σ : Equiv.Perm (Fin n)} :
    (∀ α ∈ T, σ ∈ activeLabelStab α) ↔
      (∀ β ∈ replaceSameSourceFamily (G := G) T S (E.packedLabel hsource),
        σ ∈ activeLabelStab β) := by
  classical
  constructor
  · intro hAll β hβ
    have hβ' : β ∈ insert (E.packedLabel hsource) (T \ S) := by
      simpa [replaceSameSourceFamily] using hβ
    rcases Finset.mem_insert.mp hβ' with hβPacked | hβRest
    · subst hβPacked
      exact (SameSourceEncoding.mem_activeLabelStab_packedLabel_iff
        (G := G) hα₀ hsource E).2
        (fun α hα => hAll α (hST hα))
    · exact hAll β ((Finset.mem_sdiff.mp hβRest).1)
  · intro hAll α hαT
    by_cases hαS : α ∈ S
    · have hPacked :
        σ ∈ activeLabelStab (E.packedLabel hsource) := by
        have hmem' : E.packedLabel hsource ∈
            insert (E.packedLabel hsource) (T \ S) :=
          Finset.mem_insert_self (E.packedLabel hsource) (T \ S)
        have hmem : E.packedLabel hsource ∈
            replaceSameSourceFamily (G := G) T S (E.packedLabel hsource) := by
          change E.packedLabel hsource ∈ insert (E.packedLabel hsource) (T \ S)
          exact hmem'
        exact hAll (E.packedLabel hsource) hmem
      have hSAll : ∀ β ∈ S, σ ∈ activeLabelStab β :=
        (SameSourceEncoding.mem_activeLabelStab_packedLabel_iff
          (G := G) hα₀ hsource E).1 hPacked
      exact hSAll α hαS
    · have hαNew :
        α ∈ replaceSameSourceFamily (G := G) T S (E.packedLabel hsource) := by
        have hmem' : α ∈ insert (E.packedLabel hsource) (T \ S) := by
          exact Finset.mem_insert.mpr <| Or.inr <|
            Finset.mem_sdiff.mpr ⟨hαT, hαS⟩
        simpa [replaceSameSourceFamily] using hmem'
      exact hAll α hαNew

theorem namedMeetRecovers_replaceSameSourceFamily_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {T S : Finset (ActiveFPFLabel G)} {α₀ : ActiveFPFLabel G}
    (hST : S ⊆ T)
    (hα₀ : α₀ ∈ S)
    (hsource : ∀ α ∈ S, α.source = α₀.source)
    (E : SameSourceEncoding (G := G) S α₀) :
    namedMeetRecovers G T ↔
      namedMeetRecovers G
        (replaceSameSourceFamily (G := G) T S (E.packedLabel hsource)) := by
  constructor
  · intro hRec σ hσU hAll
    apply hRec σ hσU
    exact (mem_all_activeLabelStab_replaceSameSourceFamily_iff
      (G := G) hST hα₀ hsource E).2 hAll
  · intro hRec σ hσU hAll
    apply hRec σ hσU
    exact (mem_all_activeLabelStab_replaceSameSourceFamily_iff
      (G := G) hST hα₀ hsource E).1 hAll

end

end PermGroupBoolean.Q2fpf

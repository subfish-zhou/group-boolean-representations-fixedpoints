import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.CommonPunctureTransform
import PermGroupBoolean.Q2fpf.LowerShadowStorage

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Data for replacing the zero-fibre of `p` by nonzero rows while keeping
retained nonzero rows unchanged and recoverable via an ambient-natural tag. -/
structure ZeroRelocationTagData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n → BoolSeq n) where
  /-- Replacement value assigned to each zero row. -/
  zeroFill : {A : BoolSeq n // p A = BoolSeq.zero} → BoolSeq n
  /-- Replacement rows are nonzero. -/
  fill_ne_zero : ∀ z, zeroFill z ≠ BoolSeq.zero
  /-- `G`-covariance of replacement values along zero rows. -/
  fill_covariant :
    ∀ (σ : Equiv.Perm (Fin n)) (_hσ : σ ∈ G)
      (A : BoolSeq n) (hA : p A = BoolSeq.zero)
      (hAσ : p (A.rightAct σ) = BoolSeq.zero),
      zeroFill ⟨A.rightAct σ, hAσ⟩ = (zeroFill ⟨A, hA⟩).rightAct σ
  /-- Final-visible tag on ordered source-target pairs. -/
  tag : BoolSeq n → BoolSeq n → Prop
  /-- The tag is natural under full ambient action. -/
  tag_natural :
    ∀ (σ : Equiv.Perm (Fin n)) (A B : BoolSeq n),
      tag (A.rightAct σ) (B.rightAct σ) ↔ tag A B
  /-- Every replacement row is tagged. -/
  tag_fill : ∀ z, tag z.1 (zeroFill z)
  /-- Every retained nonzero row is untagged. -/
  tag_retained : ∀ A, p A ≠ BoolSeq.zero → ¬ tag A (p A)

/-- Replace zero rows of `p` according to `d.zeroFill`; keep retained nonzero rows. -/
def zeroRelocated
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ZeroRelocationTagData (n := n) G p) :
    BoolSeq n → BoolSeq n :=
  fun A =>
    if hA : p A = BoolSeq.zero then
      d.zeroFill ⟨A, hA⟩
    else
      p A

/-- Decode punctured rows by reading a tag on the final ordered source-target row. -/
noncomputable def depunctureByTag
    (tag : BoolSeq n → BoolSeq n → Prop)
    (q : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  by
    classical
    intro A
    exact if tag A (q A) then BoolSeq.zero else q A

theorem depunctureByTag_rightAct
    {tag : BoolSeq n → BoolSeq n → Prop}
    (hTagNat :
      ∀ (σ : Equiv.Perm (Fin n)) (A B : BoolSeq n),
        tag (A.rightAct σ) (B.rightAct σ) ↔ tag A B)
    {q : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hq : ∀ A, q (A.rightAct σ) = (q A).rightAct σ) :
    ∀ A,
      depunctureByTag tag q (A.rightAct σ) =
        (depunctureByTag tag q A).rightAct σ := by
  classical
  intro A
  calc
    depunctureByTag tag q (A.rightAct σ)
        = if tag (A.rightAct σ) ((q A).rightAct σ) then BoolSeq.zero else (q A).rightAct σ := by
            simp [depunctureByTag, hq A]
    _ = if tag A (q A) then BoolSeq.zero else (q A).rightAct σ := by
          by_cases hTag : tag A (q A)
          · have hTagAct : tag (A.rightAct σ) ((q A).rightAct σ) :=
              (hTagNat σ A (q A)).2 hTag
            simp [hTag, hTagAct]
          · have hTagAct : ¬ tag (A.rightAct σ) ((q A).rightAct σ) := by
              intro h
              exact hTag ((hTagNat σ A (q A)).1 h)
            simp [hTag, hTagAct]
    _ = (depunctureByTag tag q A).rightAct σ := by
          by_cases hTag : tag A (q A)
          · simp [depunctureByTag, hTag]
          · simp [depunctureByTag, hTag]

theorem mem_Sym_depunctureByTag_of_mem_Sym
    {tag : BoolSeq n → BoolSeq n → Prop}
    (hTagNat :
      ∀ (σ : Equiv.Perm (Fin n)) (A B : BoolSeq n),
        tag (A.rightAct σ) (B.rightAct σ) ↔ tag A B)
    {q : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym q) :
    σ ∈ Sym (depunctureByTag tag q) := by
  intro A
  exact depunctureByTag_rightAct hTagNat (hq := hσ) A

theorem depunctureByTag_zeroRelocated_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ZeroRelocationTagData (n := n) G p) :
    depunctureByTag d.tag (zeroRelocated d) = p := by
  classical
  funext A
  by_cases hA : p A = BoolSeq.zero
  · have hTag : d.tag A (d.zeroFill ⟨A, hA⟩) := d.tag_fill ⟨A, hA⟩
    simpa [depunctureByTag, zeroRelocated, hA, hTag]
  · have hTag : ¬ d.tag A (p A) := d.tag_retained A hA
    simpa [depunctureByTag, zeroRelocated, hA, hTag]

theorem zeroRelocated_ne_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ZeroRelocationTagData (n := n) G p) :
    ∀ A, zeroRelocated d A ≠ BoolSeq.zero := by
  intro A
  by_cases hA : p A = BoolSeq.zero
  · simpa [zeroRelocated, hA] using d.fill_ne_zero ⟨A, hA⟩
  · simpa [zeroRelocated, hA] using hA

theorem zeroRelocated_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (hp : IsGMap G p)
    (d : ZeroRelocationTagData (n := n) G p) :
    IsGMap G (zeroRelocated d) := by
  classical
  intro σ hσ A
  by_cases hA : p A = BoolSeq.zero
  · have hAσ : p (A.rightAct σ) = BoolSeq.zero := by
      simpa [hA] using hp σ hσ A
    have hFill :
        d.zeroFill ⟨A.rightAct σ, hAσ⟩ =
          (d.zeroFill ⟨A, hA⟩).rightAct σ :=
      d.fill_covariant σ hσ A hA hAσ
    simpa [zeroRelocated, hAσ, hA] using hFill
  · have hRaw : p (A.rightAct σ) = (p A).rightAct σ := hp σ hσ A
    have hAσ : p (A.rightAct σ) ≠ BoolSeq.zero := by
      intro hAσ
      have hZeroAct : (p A).rightAct σ = BoolSeq.zero := by
        simpa [hRaw] using hAσ
      exact hA ((PermGroupBoolean.Q2fpf.rightAct_eq_zero_iff (p A) σ).1 hZeroAct)
    simpa [zeroRelocated, hAσ, hA] using hRaw

/-- If a zero source is fixed by `g ∈ G`, then its replacement target is also fixed by `g`. -/
theorem zeroFill_rightAct_eq_of_source_fixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (hp : IsGMap G p)
    (d : ZeroRelocationTagData (n := n) G p)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    (z : {A : BoolSeq n // p A = BoolSeq.zero})
    (hz : z.1.rightAct σ = z.1) :
    (d.zeroFill z).rightAct σ = d.zeroFill z := by
  have hAσ : p (z.1.rightAct σ) = BoolSeq.zero := by
    simpa [z.2] using hp σ hσ z.1
  have hCov :
      d.zeroFill ⟨z.1.rightAct σ, hAσ⟩ =
        (d.zeroFill z).rightAct σ :=
    d.fill_covariant σ hσ z.1 z.2 hAσ
  have hzSub :
      (⟨z.1.rightAct σ, hAσ⟩ : {A : BoolSeq n // p A = BoolSeq.zero}) = z := by
    apply Subtype.ext
    exact hz
  have hEq : d.zeroFill z = (d.zeroFill z).rightAct σ := by
    simpa [hzSub] using hCov
  exact hEq.symm

theorem Sym_zeroRelocated_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ZeroRelocationTagData (n := n) G p)
    (hpSym : Sym p = G) :
    Sym (zeroRelocated d) = G := by
  apply le_antisymm
  · intro σ hσ
    have hσDec :
        σ ∈ Sym (depunctureByTag d.tag (zeroRelocated d)) :=
      mem_Sym_depunctureByTag_of_mem_Sym d.tag_natural hσ
    have hσp : σ ∈ Sym p := by
      simpa [depunctureByTag_zeroRelocated_eq (d := d)] using hσDec
    simpa [hpSym] using hσp
  · have hpG : IsGMap G p := isGMap_of_Sym_eq hpSym
    exact IsGMap.le_Sym (zeroRelocated_isGMap hpG d)

def exactNowhereZeroGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (hp : IsGMap G p)
    (d : ZeroRelocationTagData (n := n) G p) :
    NowhereZeroGMap G where
  toFun := zeroRelocated d
  isGMap := zeroRelocated_isGMap hp d
  nowhereZero := zeroRelocated_ne_zero d

theorem exists_exact_nowhereZeroGMap_of_zeroRelocationTagData
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ZeroRelocationTagData (n := n) G p)
    (hpSym : Sym p = G) :
    ∃ t : NowhereZeroGMap G, Sym t.toFun = G := by
  refine ⟨exactNowhereZeroGMap (isGMap_of_Sym_eq hpSym) d, ?_⟩
  exact Sym_zeroRelocated_eq d hpSym

theorem fpfRepresentable_of_zeroRelocationTagData
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ZeroRelocationTagData (n := n) G p)
    (hpSym : Sym p = G) :
    FPFRepresentable G := by
  exact (fpfRepresentable_iff_exists_exact_nowhereZeroGMap G).2
    (exists_exact_nowhereZeroGMap_of_zeroRelocationTagData d hpSym)

/-! ## Ambient ordered-pair saturation producer -/

/-- Full ambient diagonal action on ordered source-target pairs. -/
def orderedPairRightAct
    (p : BoolSeq n × BoolSeq n)
    (σ : Equiv.Perm (Fin n)) :
    BoolSeq n × BoolSeq n :=
  (p.1.rightAct σ, p.2.rightAct σ)

@[simp] theorem orderedPairRightAct_one
    (p : BoolSeq n × BoolSeq n) :
    orderedPairRightAct p 1 = p := by
  cases p
  simp [orderedPairRightAct]

@[simp] theorem orderedPairRightAct_mul
    (p : BoolSeq n × BoolSeq n)
    (σ τ : Equiv.Perm (Fin n)) :
    orderedPairRightAct (orderedPairRightAct p σ) τ =
      orderedPairRightAct p (σ * τ) := by
  cases p
  simp [orderedPairRightAct, BoolSeq.rightAct_mul]

/-- Full ambient saturation of an ordered-pair graph. -/
def ambientPairSaturation
    (Γ : Set (BoolSeq n × BoolSeq n)) :
    Set (BoolSeq n × BoolSeq n) :=
  {q | ∃ p ∈ Γ, ∃ σ : Equiv.Perm (Fin n), q = orderedPairRightAct p σ}

theorem mem_ambientPairSaturation
    {Γ : Set (BoolSeq n × BoolSeq n)}
    {p : BoolSeq n × BoolSeq n}
    (hp : p ∈ Γ) :
    p ∈ ambientPairSaturation Γ := by
  refine ⟨p, hp, 1, ?_⟩
  simp

theorem ambientPairSaturation_closed_rightAct
    {Γ : Set (BoolSeq n × BoolSeq n)}
    {q : BoolSeq n × BoolSeq n}
    (hq : q ∈ ambientPairSaturation Γ)
    (σ : Equiv.Perm (Fin n)) :
    orderedPairRightAct q σ ∈ ambientPairSaturation Γ := by
  rcases hq with ⟨p, hp, τ, rfl⟩
  refine ⟨p, hp, τ * σ, ?_⟩
  simp [orderedPairRightAct_mul]

theorem mem_ambientPairSaturation_iff_rightAct
    (Γ : Set (BoolSeq n × BoolSeq n))
    (q : BoolSeq n × BoolSeq n)
    (σ : Equiv.Perm (Fin n)) :
    orderedPairRightAct q σ ∈ ambientPairSaturation Γ ↔
      q ∈ ambientPairSaturation Γ := by
  constructor
  · intro h
    have hInv := ambientPairSaturation_closed_rightAct h σ⁻¹
    simpa [orderedPairRightAct_mul] using hInv
  · intro h
    exact ambientPairSaturation_closed_rightAct h σ

/-- Literal graph of zero replacements. -/
def zeroReplacementPairGraph
    (p : BoolSeq n → BoolSeq n)
    (zeroFill : {A : BoolSeq n // p A = BoolSeq.zero} → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {q | ∃ z : {A : BoolSeq n // p A = BoolSeq.zero}, q = (z.1, zeroFill z)}

/-- Literal graph of retained nonzero rows. -/
def retainedNonzeroPairGraph
    (p : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {q | p q.1 ≠ BoolSeq.zero ∧ q.2 = p q.1}

theorem mem_retainedNonzeroPairGraph
    {p : BoolSeq n → BoolSeq n}
    {A : BoolSeq n}
    (hA : p A ≠ BoolSeq.zero) :
    (A, p A) ∈ retainedNonzeroPairGraph p := by
  exact ⟨hA, rfl⟩

theorem mem_ambientPairSaturation_retainedNonzero
    {p : BoolSeq n → BoolSeq n}
    {A : BoolSeq n}
    (hA : p A ≠ BoolSeq.zero) :
    (A, p A) ∈ ambientPairSaturation (retainedNonzeroPairGraph p) := by
  exact mem_ambientPairSaturation (mem_retainedNonzeroPairGraph hA)

/-- Concrete producer data: nonzero zero-replacement, `G`-covariance, and
ambient-saturation disjointness between replacement rows and retained rows. -/
structure AmbientSaturationZeroRelocationData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n → BoolSeq n) where
  zeroFill : {A : BoolSeq n // p A = BoolSeq.zero} → BoolSeq n
  fill_ne_zero : ∀ z, zeroFill z ≠ BoolSeq.zero
  fill_covariant :
    ∀ (σ : Equiv.Perm (Fin n)) (_hσ : σ ∈ G)
      (A : BoolSeq n) (hA : p A = BoolSeq.zero)
      (hAσ : p (A.rightAct σ) = BoolSeq.zero),
      zeroFill ⟨A.rightAct σ, hAσ⟩ = (zeroFill ⟨A, hA⟩).rightAct σ
  saturation_disjoint :
    Disjoint
      (ambientPairSaturation (zeroReplacementPairGraph p zeroFill))
      (ambientPairSaturation (retainedNonzeroPairGraph p))

/-- Tag visible from final ordered pair data: membership in the ambient
saturation of zero-replacement rows. -/
def ambientSaturationTag
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : AmbientSaturationZeroRelocationData (n := n) G p) :
    BoolSeq n → BoolSeq n → Prop :=
  fun A B =>
    (A, B) ∈ ambientPairSaturation (zeroReplacementPairGraph p d.zeroFill)

theorem ambientSaturationTag_natural
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : AmbientSaturationZeroRelocationData (n := n) G p) :
    ∀ (σ : Equiv.Perm (Fin n)) (A B : BoolSeq n),
      ambientSaturationTag d (A.rightAct σ) (B.rightAct σ) ↔
        ambientSaturationTag d A B := by
  intro σ A B
  simpa [ambientSaturationTag, orderedPairRightAct] using
    mem_ambientPairSaturation_iff_rightAct
      (zeroReplacementPairGraph p d.zeroFill) (A, B) σ

theorem ambientSaturationTag_fill
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : AmbientSaturationZeroRelocationData (n := n) G p) :
    ∀ z, ambientSaturationTag d z.1 (d.zeroFill z) := by
  intro z
  exact mem_ambientPairSaturation ⟨z, rfl⟩

theorem ambientSaturationTag_retained
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : AmbientSaturationZeroRelocationData (n := n) G p) :
    ∀ A, p A ≠ BoolSeq.zero → ¬ ambientSaturationTag d A (p A) := by
  intro A hA hTag
  have hTag' :
      (A, p A) ∈ ambientPairSaturation (zeroReplacementPairGraph p d.zeroFill) := hTag
  have hRet : (A, p A) ∈ ambientPairSaturation (retainedNonzeroPairGraph p) :=
    mem_ambientPairSaturation_retainedNonzero hA
  exact d.saturation_disjoint.le_bot ⟨hTag', hRet⟩

/-- Mechanical producer from saturation-disjoint graph data to final tag data. -/
def AmbientSaturationZeroRelocationData.toZeroRelocationTagData
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : AmbientSaturationZeroRelocationData (n := n) G p) :
    ZeroRelocationTagData (n := n) G p where
  zeroFill := d.zeroFill
  fill_ne_zero := d.fill_ne_zero
  fill_covariant := d.fill_covariant
  tag := ambientSaturationTag d
  tag_natural := ambientSaturationTag_natural d
  tag_fill := ambientSaturationTag_fill d
  tag_retained := ambientSaturationTag_retained d

theorem depunctureByTag_zeroRelocated_eq_of_ambientSaturation
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : AmbientSaturationZeroRelocationData (n := n) G p) :
    depunctureByTag
        (ambientSaturationTag d)
        (zeroRelocated (d.toZeroRelocationTagData)) = p := by
  simpa [AmbientSaturationZeroRelocationData.toZeroRelocationTagData] using
    depunctureByTag_zeroRelocated_eq (d := d.toZeroRelocationTagData)

theorem Sym_zeroRelocated_eq_of_ambientSaturation
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : AmbientSaturationZeroRelocationData (n := n) G p)
    (hpSym : Sym p = G) :
    Sym (zeroRelocated d.toZeroRelocationTagData) = G := by
  simpa [AmbientSaturationZeroRelocationData.toZeroRelocationTagData] using
    Sym_zeroRelocated_eq (d := d.toZeroRelocationTagData) hpSym

theorem fpfRepresentable_of_ambientSaturationZeroRelocationData
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : AmbientSaturationZeroRelocationData (n := n) G p)
    (hpSym : Sym p = G) :
    FPFRepresentable G := by
  simpa [AmbientSaturationZeroRelocationData.toZeroRelocationTagData] using
    fpfRepresentable_of_zeroRelocationTagData
      (d := d.toZeroRelocationTagData) hpSym

/-! ## Constant-one sharp rank-separated corollary -/

/-- Replace zero values of `p` by `1^n`, keep nonzero rows. -/
def replaceZeroByOne
    (p : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  fun A => if p A = BoolSeq.zero then BoolSeq.one else p A

/-- Source-rank set occupied by zero rows of `p`. -/
def zeroSourceRankSet
    (p : BoolSeq n → BoolSeq n) :
    Set ℕ :=
  {k | ∃ A : BoolSeq n, p A = BoolSeq.zero ∧ rank A = k}

/-- Source-rank set occupied by genuine `1^n` rows of `p`. -/
def oneSourceRankSet
    (p : BoolSeq n → BoolSeq n) :
    Set ℕ :=
  {k | ∃ A : BoolSeq n, p A = BoolSeq.one ∧ rank A = k}

/-- Sharp rank-separation: zero-source ranks do not collide with genuine-one source ranks. -/
def ZeroOneRankSeparated
    (p : BoolSeq n → BoolSeq n) : Prop :=
  ∀ A B : BoolSeq n,
    p A = BoolSeq.zero →
    p B = BoolSeq.one →
    rank A ≠ rank B

/-- Final-visible tag for constant-one replacement:
`target = 1^n` and source rank belongs to the zero-rank set of `p`. -/
def replaceZeroByOneTag
    (p : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n → Prop :=
  fun A B => B = BoolSeq.one ∧ rank A ∈ zeroSourceRankSet p

theorem replaceZeroByOneTag_natural
    (p : BoolSeq n → BoolSeq n) :
    ∀ (σ : Equiv.Perm (Fin n)) (A B : BoolSeq n),
      replaceZeroByOneTag p (A.rightAct σ) (B.rightAct σ) ↔
        replaceZeroByOneTag p A B := by
  intro σ A B
  constructor
  · rintro ⟨hB, hRank⟩
    refine ⟨(rightAct_eq_one_iff B σ).1 hB, ?_⟩
    rcases hRank with ⟨Z, hZ0, hZRank⟩
    refine ⟨Z, hZ0, ?_⟩
    calc
      rank Z = rank (A.rightAct σ) := hZRank
      _ = rank A := rank_rightAct A σ
  · rintro ⟨hB, hRank⟩
    refine ⟨?_, ?_⟩
    · simpa [hB] using (PermGroupBoolean.Q2fpf.one_rightAct (n := n) σ)
    · rcases hRank with ⟨Z, hZ0, hZRank⟩
      refine ⟨Z, hZ0, ?_⟩
      calc
        rank Z = rank A := hZRank
        _ = rank (A.rightAct σ) := (rank_rightAct A σ).symm

def constantOneZeroRelocationTagData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n → BoolSeq n)
    [NeZero n]
    (hSep : ZeroOneRankSeparated (n := n) p) :
    ZeroRelocationTagData (n := n) G p where
  zeroFill := fun _ => BoolSeq.one
  fill_ne_zero := by
    intro z
    simpa using (PermGroupBoolean.Q2fpf.one_ne_zero (n := n))
  fill_covariant := by
    intro σ _hσ A hA hAσ
    simp
  tag := replaceZeroByOneTag p
  tag_natural := replaceZeroByOneTag_natural p
  tag_fill := by
    intro z
    refine ⟨rfl, ?_⟩
    exact ⟨z.1, z.2, rfl⟩
  tag_retained := by
    intro A hA
    intro hTag
    rcases hTag with ⟨hOne, hRankInZero⟩
    rcases hRankInZero with ⟨Z, hZ0, hZRank⟩
    have hSep' : ZeroOneRankSeparated (n := n) p := hSep
    unfold ZeroOneRankSeparated at hSep'
    exact (hSep' Z A hZ0 hOne) hZRank

theorem zeroRelocated_eq_replaceZeroByOne
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n → BoolSeq n)
    [NeZero n]
    (hSep : ZeroOneRankSeparated (n := n) p) :
    zeroRelocated (constantOneZeroRelocationTagData (n := n) G p hSep) =
      replaceZeroByOne p := by
  funext A
  by_cases hA : p A = BoolSeq.zero
  · simp [zeroRelocated, replaceZeroByOne, hA]
    rfl
  · simp [zeroRelocated, replaceZeroByOne, hA]

theorem replaceZeroByOne_ne_zero
    (p : BoolSeq n → BoolSeq n)
    [NeZero n]
    (hSep : ZeroOneRankSeparated (n := n) p) :
    ∀ A, replaceZeroByOne p A ≠ BoolSeq.zero := by
  have hZero :
      ∀ A, zeroRelocated (constantOneZeroRelocationTagData (n := n) (G := ⊤) p hSep) A ≠ BoolSeq.zero :=
    zeroRelocated_ne_zero (d := constantOneZeroRelocationTagData (n := n) (G := ⊤) p hSep)
  intro A
  simpa [zeroRelocated_eq_replaceZeroByOne (n := n) p hSep] using hZero A

theorem replaceZeroByOne_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n → BoolSeq n)
    [NeZero n]
    (hSep : ZeroOneRankSeparated (n := n) p)
    (hp : IsGMap G p) :
    IsGMap G (replaceZeroByOne p) := by
  have hGmap :
      IsGMap G (zeroRelocated (constantOneZeroRelocationTagData (n := n) G p hSep)) :=
    zeroRelocated_isGMap hp (constantOneZeroRelocationTagData (n := n) G p hSep)
  simpa [zeroRelocated_eq_replaceZeroByOne (n := n) p hSep] using hGmap

theorem Sym_replaceZeroByOne_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n → BoolSeq n)
    [NeZero n]
    (hSep : ZeroOneRankSeparated (n := n) p)
    (hpSym : Sym p = G) :
    Sym (replaceZeroByOne p) = G := by
  have hSym :
      Sym (zeroRelocated (constantOneZeroRelocationTagData (n := n) G p hSep)) = G :=
    Sym_zeroRelocated_eq
      (d := constantOneZeroRelocationTagData (n := n) G p hSep)
      hpSym
  simpa [zeroRelocated_eq_replaceZeroByOne (n := n) p hSep] using hSym

def exactNowhereZeroGMap_replaceZeroByOne
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n → BoolSeq n)
    [NeZero n]
    (hSep : ZeroOneRankSeparated (n := n) p)
    (hp : IsGMap G p) :
    NowhereZeroGMap G where
  toFun := replaceZeroByOne p
  isGMap := replaceZeroByOne_isGMap (G := G) p hSep hp
  nowhereZero := replaceZeroByOne_ne_zero (n := n) p hSep

theorem fpfRepresentable_of_replaceZeroByOne
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n → BoolSeq n)
    [NeZero n]
    (hSep : ZeroOneRankSeparated (n := n) p)
    (hpSym : Sym p = G) :
    FPFRepresentable G := by
  refine (fpfRepresentable_iff_exists_exact_nowhereZeroGMap G).2 ?_
  refine ⟨exactNowhereZeroGMap_replaceZeroByOne (G := G) p hSep (isGMap_of_Sym_eq hpSym), ?_⟩
  exact Sym_replaceZeroByOne_eq (G := G) p hSep hpSym

/-! ## Common puncture route convenience endpoints -/

theorem fpfRepresentable_of_commonPuncture_zeroRelocationTagData
    {G : Subgroup (Equiv.Perm (Fin n))}
    (f : BoolSeq n → BoolSeq n)
    (d : ZeroRelocationTagData (n := n) G (commonPunctureTransform f))
    (hSymf : Sym f = G) :
    FPFRepresentable G := by
  have hpSym : Sym (commonPunctureTransform f) = G := by
    simpa [Sym_commonPunctureTransform] using hSymf
  exact fpfRepresentable_of_zeroRelocationTagData d hpSym

theorem fpfRepresentable_of_commonPuncture_ambientSaturationZeroRelocationData
    {G : Subgroup (Equiv.Perm (Fin n))}
    (f : BoolSeq n → BoolSeq n)
    (d :
      AmbientSaturationZeroRelocationData
        (n := n) G (commonPunctureTransform f))
    (hSymf : Sym f = G) :
    FPFRepresentable G := by
  have hpSym : Sym (commonPunctureTransform f) = G := by
    simpa [Sym_commonPunctureTransform] using hSymf
  exact fpfRepresentable_of_ambientSaturationZeroRelocationData d hpSym

theorem fpfRepresentable_of_commonPuncture_replaceZeroByOne
    {G : Subgroup (Equiv.Perm (Fin n))}
    (f : BoolSeq n → BoolSeq n)
    [NeZero n]
    (hSep :
      ZeroOneRankSeparated (n := n) (commonPunctureTransform f))
    (hSymf : Sym f = G) :
    FPFRepresentable G := by
  have hpSym : Sym (commonPunctureTransform f) = G := by
    simpa [Sym_commonPunctureTransform] using hSymf
  exact fpfRepresentable_of_replaceZeroByOne
    (G := G) (p := commonPunctureTransform f) hSep hpSym

end PermGroupBoolean.Q2fpf

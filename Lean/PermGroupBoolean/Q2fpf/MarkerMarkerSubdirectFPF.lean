import PermGroupBoolean.Q2fpf.BlockDiagonalGoursatProducer
import PermGroupBoolean.Q2fpf.RegularBooleanMarkerGoursatFPF

open PermGroupBoolean
open BoolSeq

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct
open BooleanQ2.ProductDirectFPF

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Marker/marker closure data for an arbitrary literal subgroup inside a
block-diagonal ambient product.  No quotient, regularity, or Goursat rows are
stored: the subgroup itself is recovered from preservation of a two-colored
marker seam. -/
structure MarkerMarkerSubdirectFPFData
    {m n : ℕ}
    (A : Subgroup (Perm m))
    (B : Subgroup (Perm n))
    (S : Subgroup (Perm (m + n))) where
  left : MarkerEndpointFPFDatum A
  right : MarkerEndpointFPFDatum B
  blockDiag_le : S ≤ A.blockDiag B

namespace MarkerMarkerSubdirectFPFData

variable {m n : ℕ}
variable {A : Subgroup (Perm m)}
variable {B : Subgroup (Perm n)}
variable {S : Subgroup (Perm (m + n))}

variable (d : MarkerMarkerSubdirectFPFData A B S)

theorem m_ne_zero (d : MarkerMarkerSubdirectFPFData A B S) : m ≠ 0 := by
  intro hm
  subst m
  apply d.left.fixedPointFree BoolSeq.zero
  exact Subsingleton.elim _ _

theorem n_ne_zero (d : MarkerMarkerSubdirectFPFData A B S) : n ≠ 0 := by
  intro hn
  subst n
  apply d.right.fixedPointFree BoolSeq.zero
  exact Subsingleton.elim _ _

@[simp] theorem blockDiagPerm_inv_local
    (α : Perm m) (τ : Perm n) :
    (blockDiagPerm (m := m) (n := n) α τ)⁻¹ =
      blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ := by
  apply Equiv.ext
  intro k
  refine Fin.addCases
    (motive := fun k =>
      (blockDiagPerm (m := m) (n := n) α τ)⁻¹ k =
        blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ k)
    (fun i => by
      apply (blockDiagPerm (m := m) (n := n) α τ).injective
      calc
        blockDiagPerm (m := m) (n := n) α τ
            ((blockDiagPerm (m := m) (n := n) α τ)⁻¹ (Fin.castAdd n i))
            = Fin.castAdd n i := by simp
        _ = blockDiagPerm (m := m) (n := n) α τ
              (blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ (Fin.castAdd n i)) := by
                rw [blockDiagPerm_apply_castAdd, blockDiagPerm_apply_castAdd]
                simp)
    (fun j => by
      apply (blockDiagPerm (m := m) (n := n) α τ).injective
      calc
        blockDiagPerm (m := m) (n := n) α τ
            ((blockDiagPerm (m := m) (n := n) α τ)⁻¹ (Fin.natAdd m j))
            = Fin.natAdd m j := by simp
        _ = blockDiagPerm (m := m) (n := n) α τ
              (blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ (Fin.natAdd m j)) := by
                rw [blockDiagPerm_apply_natAdd, blockDiagPerm_apply_natAdd]
                simp)
    k

theorem left_isGMap (d : MarkerMarkerSubdirectFPFData A B S) : IsGMap A d.left.map := by
  intro σ hσ x
  have hσsym : σ ∈ Sym d.left.map := by
    simpa [d.left.sym_eq] using hσ
  exact hσsym x

theorem right_isGMap (d : MarkerMarkerSubdirectFPFData A B S) : IsGMap B d.right.map := by
  intro σ hσ x
  have hσsym : σ ∈ Sym d.right.map := by
    simpa [d.right.sym_eq] using hσ
  exact hσsym x

abbrev coordinateSubgroup (d : MarkerMarkerSubdirectFPFData A B S) : Subgroup (A × B) :=
  blockDiagonalCoordinateSubgroup A B S

@[simp] theorem mem_coordinateSubgroup_iff
    (d : MarkerMarkerSubdirectFPFData A B S) (a : A) (b : B) :
    (a, b) ∈ d.coordinateSubgroup ↔
      blockDiagPerm (m := m) (n := n) (a : Perm m) (b : Perm n) ∈ S := by
  rfl

@[simp] theorem coordinateSubgroup_one_mem
    (d : MarkerMarkerSubdirectFPFData A B S) :
    ((1 : A), (1 : B)) ∈ d.coordinateSubgroup := by
  rw [d.mem_coordinateSubgroup_iff]
  simpa using S.one_mem

/-- If the input marker is zero, replace it by one.  This is the only
degenerate case where the free-orbit hypothesis does not already force
nonzero-ness. -/
def leftJoinedMarker (d : MarkerMarkerSubdirectFPFData A B S) : BoolSeq m :=
  if d.left.marker = BoolSeq.zero then BoolSeq.one else d.left.marker

/-- Right-hand version of `leftJoinedMarker`. -/
def rightJoinedMarker (d : MarkerMarkerSubdirectFPFData A B S) : BoolSeq n :=
  if d.right.marker = BoolSeq.zero then BoolSeq.one else d.right.marker

theorem leftJoinedMarker_ne_zero
    (d : MarkerMarkerSubdirectFPFData A B S) :
    d.leftJoinedMarker ≠ BoolSeq.zero := by
  by_cases hzero : d.left.marker = BoolSeq.zero
  · simpa [leftJoinedMarker, hzero] using boolSeq_one_ne_zero d.m_ne_zero
  · simpa [leftJoinedMarker, hzero] using hzero

theorem rightJoinedMarker_ne_zero
    (d : MarkerMarkerSubdirectFPFData A B S) :
    d.rightJoinedMarker ≠ BoolSeq.zero := by
  by_cases hzero : d.right.marker = BoolSeq.zero
  · simpa [rightJoinedMarker, hzero] using boolSeq_one_ne_zero d.n_ne_zero
  · simpa [rightJoinedMarker, hzero] using hzero

theorem leftJoinedMarkerOrbit_injective
    (d : MarkerMarkerSubdirectFPFData A B S) :
    Function.Injective
      (fun a : A => d.leftJoinedMarker.rightAct (a : Perm m)) := by
  intro a₁ a₂ hEq
  by_cases hzero : d.left.marker = BoolSeq.zero
  · have ha₁ :
        a₁ = 1 := by
        apply d.left.markerOrbit_injective
        simp [hzero]
    have ha₂ :
        a₂ = 1 := by
        apply d.left.markerOrbit_injective
        simp [hzero]
    simpa [ha₁, ha₂]
  · apply d.left.markerOrbit_injective
    simpa [leftJoinedMarker, hzero] using hEq

theorem rightJoinedMarkerOrbit_injective
    (d : MarkerMarkerSubdirectFPFData A B S) :
    Function.Injective
      (fun b : B => d.rightJoinedMarker.rightAct (b : Perm n)) := by
  intro b₁ b₂ hEq
  by_cases hzero : d.right.marker = BoolSeq.zero
  · have hb₁ :
        b₁ = 1 := by
        apply d.right.markerOrbit_injective
        simp [hzero]
    have hb₂ :
        b₂ = 1 := by
        apply d.right.markerOrbit_injective
        simp [hzero]
    simpa [hb₁, hb₂]
  · apply d.right.markerOrbit_injective
    simpa [rightJoinedMarker, hzero] using hEq

theorem leftJoinedMarker_rightAct
    (d : MarkerMarkerSubdirectFPFData A B S)
    (a : A) (α : Perm m) (hα : α ∈ A) :
    (d.leftJoinedMarker.rightAct (a : Perm m)).rightAct α =
      d.leftJoinedMarker.rightAct ((a * ⟨α, hα⟩ : A) : Perm m) := by
  simp [BoolSeq.rightAct_mul]

theorem rightJoinedMarker_rightAct
    (d : MarkerMarkerSubdirectFPFData A B S)
    (b : B) (τ : Perm n) (hτ : τ ∈ B) :
    (d.rightJoinedMarker.rightAct (b : Perm n)).rightAct τ =
      d.rightJoinedMarker.rightAct ((b * ⟨τ, hτ⟩ : B) : Perm n) := by
  simp [BoolSeq.rightAct_mul]

theorem leftJoinedMarkerOrbit_ne_zero
    (d : MarkerMarkerSubdirectFPFData A B S) (a : A) :
    d.leftJoinedMarker.rightAct (a : Perm m) ≠ BoolSeq.zero := by
  intro hzero
  apply d.leftJoinedMarker_ne_zero
  exact (rightAct_eq_zero_iff d.leftJoinedMarker (a : Perm m)).1 hzero

theorem rightJoinedMarkerOrbit_ne_zero
    (d : MarkerMarkerSubdirectFPFData A B S) (b : B) :
    d.rightJoinedMarker.rightAct (b : Perm n) ≠ BoolSeq.zero := by
  intro hzero
  apply d.rightJoinedMarker_ne_zero
  exact (rightAct_eq_zero_iff d.rightJoinedMarker (b : Perm n)).1 hzero

def sourceRow (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n)
    (d.leftJoinedMarker.rightAct (p.1 : Perm m))
    (d.rightJoinedMarker.rightAct (p.2 : Perm n))

def memberOutputRow (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n)
    ((d.leftJoinedMarker.rightAct (p.1 : Perm m)).complement)
    (d.rightJoinedMarker.rightAct (p.2 : Perm n))

def nonmemberOutputRow (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n)
    (d.leftJoinedMarker.rightAct (p.1 : Perm m))
    ((d.rightJoinedMarker.rightAct (p.2 : Perm n)).complement)

noncomputable def outputRow (d : MarkerMarkerSubdirectFPFData A B S)
    (p : A × B) : BoolSeq (m + n) := by
  classical
  exact if p ∈ d.coordinateSubgroup then d.memberOutputRow p else d.nonmemberOutputRow p

theorem sourceRow_injective
    (d : MarkerMarkerSubdirectFPFData A B S) : Function.Injective d.sourceRow := by
  intro p₁ p₂ hEq
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  have hleft := congrArg leftPart hEq
  have hright := congrArg rightPart hEq
  have ha : a₁ = a₂ := by
    apply d.leftJoinedMarkerOrbit_injective
    simpa [sourceRow] using hleft
  have hb : b₁ = b₂ := by
    apply d.rightJoinedMarkerOrbit_injective
    simpa [sourceRow] using hright
  exact Prod.ext ha hb

theorem sourceRow_rightAct
    (d : MarkerMarkerSubdirectFPFData A B S)
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B) (p : A × B) :
    (d.sourceRow p).rightAct (blockDiagPerm (m := m) (n := n) α τ) =
      d.sourceRow (p * (⟨α, hα⟩, ⟨τ, hτ⟩)) := by
  rcases p with ⟨a, b⟩
  simp [sourceRow, joinSeq_rightAct_blockDiag, BoolSeq.rightAct_mul]

theorem memberOutputRow_rightAct
    (d : MarkerMarkerSubdirectFPFData A B S)
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B) (p : A × B) :
    (d.memberOutputRow p).rightAct
        (blockDiagPerm (m := m) (n := n) α τ) =
      d.memberOutputRow (p * (⟨α, hα⟩, ⟨τ, hτ⟩)) := by
  rcases p with ⟨a, b⟩
  simp [memberOutputRow, joinSeq_rightAct_blockDiag, BoolSeq.rightAct_mul,
    boolSeq_complement_rightAct]

theorem nonmemberOutputRow_rightAct
    (d : MarkerMarkerSubdirectFPFData A B S)
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B) (p : A × B) :
    (d.nonmemberOutputRow p).rightAct
        (blockDiagPerm (m := m) (n := n) α τ) =
      d.nonmemberOutputRow (p * (⟨α, hα⟩, ⟨τ, hτ⟩)) := by
  rcases p with ⟨a, b⟩
  simp [nonmemberOutputRow, joinSeq_rightAct_blockDiag, BoolSeq.rightAct_mul,
    boolSeq_complement_rightAct]

theorem coordinateSubgroup_mem_mul_iff
    (d : MarkerMarkerSubdirectFPFData A B S)
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B)
    (hσ : blockDiagPerm (m := m) (n := n) α τ ∈ S)
    (p : A × B) :
    p ∈ d.coordinateSubgroup ↔
      p * (⟨α, hα⟩, ⟨τ, hτ⟩) ∈ d.coordinateSubgroup := by
  let g : A × B := (⟨α, hα⟩, ⟨τ, hτ⟩)
  have hg : g ∈ d.coordinateSubgroup := by
    rw [d.mem_coordinateSubgroup_iff]
    simpa [g]
      using hσ
  constructor
  · intro hp
    exact d.coordinateSubgroup.mul_mem hp hg
  · intro hpg
    have hginv : g⁻¹ ∈ d.coordinateSubgroup := d.coordinateSubgroup.inv_mem hg
    have hp' : (p * g) * g⁻¹ ∈ d.coordinateSubgroup :=
      d.coordinateSubgroup.mul_mem hpg hginv
    simpa [g, mul_assoc] using hp'

theorem outputRow_rightAct_of_mem
    (d : MarkerMarkerSubdirectFPFData A B S)
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B)
    (hσ : blockDiagPerm (m := m) (n := n) α τ ∈ S)
    (p : A × B) :
    (d.outputRow p).rightAct (blockDiagPerm (m := m) (n := n) α τ) =
      d.outputRow (p * (⟨α, hα⟩, ⟨τ, hτ⟩)) := by
  classical
  have hpiff := d.coordinateSubgroup_mem_mul_iff α hα τ hτ hσ p
  by_cases hp : p ∈ d.coordinateSubgroup
  · have hpg : p * (⟨α, hα⟩, ⟨τ, hτ⟩) ∈ d.coordinateSubgroup := hpiff.mp hp
    simp [outputRow, hp, hpg, d.memberOutputRow_rightAct α hα τ hτ p]
  · have hpg : p * (⟨α, hα⟩, ⟨τ, hτ⟩) ∉ d.coordinateSubgroup := by
      intro hpg
      exact hp (hpiff.mpr hpg)
    simp [outputRow, hp, hpg, d.nonmemberOutputRow_rightAct α hα τ hτ p]

theorem memberOutputRow_ne_nonmemberOutputRow
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.memberOutputRow p ≠ d.nonmemberOutputRow p := by
  intro hEq
  have hleft := congrArg leftPart hEq
  exact boolSeq_complement_ne_self d.m_ne_zero
    (d.leftJoinedMarker.rightAct (p.1 : Perm m))
    (by simpa [memberOutputRow, nonmemberOutputRow] using hleft)

theorem sourceRow_mixed
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    leftPart (d.sourceRow p) ≠ BoolSeq.zero ∧
      rightPart (d.sourceRow p) ≠ BoolSeq.zero := by
  refine ⟨?_, ?_⟩
  · simpa [sourceRow] using d.leftJoinedMarkerOrbit_ne_zero p.1
  · simpa [sourceRow] using d.rightJoinedMarkerOrbit_ne_zero p.2

theorem sourceRow_ne_leftBlockIndicator
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.sourceRow p ≠ leftBlockIndicator m n := by
  intro hEq
  have hright := congrArg rightPart hEq
  exact d.sourceRow_mixed p |>.2
    (by simpa [sourceRow, leftBlockIndicator] using hright)

theorem memberOutputRow_ne_source
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.memberOutputRow p ≠ d.sourceRow p := by
  intro hEq
  have hleft := congrArg leftPart hEq
  exact boolSeq_complement_ne_self d.m_ne_zero
    (d.leftJoinedMarker.rightAct (p.1 : Perm m))
    (by simpa [memberOutputRow, sourceRow] using hleft)

theorem nonmemberOutputRow_ne_source
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.nonmemberOutputRow p ≠ d.sourceRow p := by
  intro hEq
  have hright := congrArg rightPart hEq
  exact boolSeq_complement_ne_self d.n_ne_zero
    (d.rightJoinedMarker.rightAct (p.2 : Perm n))
    (by simpa [nonmemberOutputRow, sourceRow] using hright)

theorem memberOutputRow_ne_sourceComplement
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.memberOutputRow p ≠ (d.sourceRow p).complement := by
  intro hEq
  have hright := congrArg rightPart hEq
  have hy :
      rightPart (d.sourceRow p) = (rightPart (d.sourceRow p)).complement := by
    calc
      rightPart (d.sourceRow p) = rightPart (d.memberOutputRow p) := by
            simp [sourceRow, memberOutputRow]
      _ = rightPart ((d.sourceRow p).complement) := hright
      _ = (rightPart (d.sourceRow p)).complement := by
            ext j
            rfl
  exact boolSeq_complement_ne_self d.n_ne_zero
    (rightPart (d.sourceRow p)) hy.symm

theorem nonmemberOutputRow_ne_sourceComplement
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.nonmemberOutputRow p ≠ (d.sourceRow p).complement := by
  intro hEq
  have hleft := congrArg leftPart hEq
  have hy :
      leftPart (d.sourceRow p) = (leftPart (d.sourceRow p)).complement := by
    calc
      leftPart (d.sourceRow p) = leftPart (d.nonmemberOutputRow p) := by
            simp [sourceRow, nonmemberOutputRow]
      _ = leftPart ((d.sourceRow p).complement) := hleft
      _ = (leftPart (d.sourceRow p)).complement := by
            ext j
            rfl
  exact boolSeq_complement_ne_self d.m_ne_zero
    (leftPart (d.sourceRow p)) hy.symm

theorem outputRow_ne_source
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.outputRow p ≠ d.sourceRow p := by
  classical
  by_cases hp : p ∈ d.coordinateSubgroup
  · simpa [outputRow, hp] using d.memberOutputRow_ne_source p
  · simpa [outputRow, hp] using d.nonmemberOutputRow_ne_source p

theorem outputRow_ne_sourceComplement
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.outputRow p ≠ (d.sourceRow p).complement := by
  classical
  by_cases hp : p ∈ d.coordinateSubgroup
  · simpa [outputRow, hp] using d.memberOutputRow_ne_sourceComplement p
  · simpa [outputRow, hp] using d.nonmemberOutputRow_ne_sourceComplement p

theorem memberOutputRow_ne_zero
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.memberOutputRow p ≠ BoolSeq.zero := by
  exact joinSeq_ne_zero_of_right_ne_zero (m := m)
    (d.rightJoinedMarkerOrbit_ne_zero p.2)

theorem nonmemberOutputRow_ne_zero
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.nonmemberOutputRow p ≠ BoolSeq.zero := by
  exact joinSeq_ne_zero_of_left_ne_zero (n := n)
    (d.leftJoinedMarkerOrbit_ne_zero p.1)

theorem outputRow_ne_zero
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.outputRow p ≠ BoolSeq.zero := by
  classical
  by_cases hp : p ∈ d.coordinateSubgroup
  · simpa [outputRow, hp] using d.memberOutputRow_ne_zero p
  · simpa [outputRow, hp] using d.nonmemberOutputRow_ne_zero p

def seamSource (d : MarkerMarkerSubdirectFPFData A B S) : Set (BoolSeq (m + n)) :=
  Set.range d.sourceRow

noncomputable def seamIndex (d : MarkerMarkerSubdirectFPFData A B S)
    (x : BoolSeq (m + n)) : A × B := by
  classical
  exact if hx : x ∈ d.seamSource then Classical.choose hx else (1, 1)

noncomputable def seamOutput (d : MarkerMarkerSubdirectFPFData A B S)
    (x : BoolSeq (m + n)) : BoolSeq (m + n) :=
  d.outputRow (d.seamIndex x)

def directedSeam (d : MarkerMarkerSubdirectFPFData A B S) :
    Set (BoolSeq (m + n) × BoolSeq (m + n)) :=
  Set.range (fun p : A × B => (d.sourceRow p, d.outputRow p))

@[simp] theorem seamOutput_sourceRow
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.seamOutput (d.sourceRow p) = d.outputRow p := by
  classical
  have hmem : d.sourceRow p ∈ d.seamSource := ⟨p, rfl⟩
  unfold seamOutput seamIndex
  rw [dif_pos hmem]
  congr 1
  exact d.sourceRow_injective (Classical.choose_spec hmem)

theorem directedSeam_spec
    (d : MarkerMarkerSubdirectFPFData A B S) :
    d.directedSeam =
      { q |
          q.1 ∈ d.seamSource ∧
            q.2 = d.seamOutput q.1 } := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p, rfl⟩, (d.seamOutput_sourceRow p).symm⟩
  · rintro ⟨hq₁, hq₂⟩
    rcases hq₁ with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    apply Prod.ext
    · exact hp
    · calc
        d.outputRow p = d.seamOutput (d.sourceRow p) := by
          symm
          exact d.seamOutput_sourceRow p
        _ = d.seamOutput q.1 := by rw [hp]
        _ = q.2 := hq₂.symm

theorem zero_not_mem_seamSource
    (d : MarkerMarkerSubdirectFPFData A B S) :
    (BoolSeq.zero : BoolSeq (m + n)) ∉ d.seamSource := by
  rintro ⟨p, hp⟩
  exact d.sourceRow_mixed p |>.2
    (by simpa [sourceRow] using congrArg rightPart hp)

theorem leftSubsingleton_of_joinedOrbit_eq_one
    (d : MarkerMarkerSubdirectFPFData A B S)
    {a : A}
    (ha : d.leftJoinedMarker.rightAct (a : Perm m) = BoolSeq.one) :
    Subsingleton A := by
  classical
  by_cases hzero : d.left.marker = BoolSeq.zero
  · refine ⟨?_⟩
    intro g h
    have hg : g = 1 := by
      apply d.left.markerOrbit_injective
      simp [hzero]
    have hh : h = 1 := by
      apply d.left.markerOrbit_injective
      simp [hzero]
    simpa [hg, hh]
  · have hmarker : d.left.marker = BoolSeq.one := by
      exact (rightAct_eq_one_iff d.left.marker (a : Perm m)).1
        (by simpa [leftJoinedMarker, hzero] using ha)
    refine ⟨?_⟩
    intro g h
    have hg : g = 1 := by
      apply d.left.markerOrbit_injective
      simp [hmarker]
    have hh : h = 1 := by
      apply d.left.markerOrbit_injective
      simp [hmarker]
    simpa [hg, hh]

theorem rightSubsingleton_of_joinedOrbit_eq_one
    (d : MarkerMarkerSubdirectFPFData A B S)
    {b : B}
    (hb : d.rightJoinedMarker.rightAct (b : Perm n) = BoolSeq.one) :
    Subsingleton B := by
  classical
  by_cases hzero : d.right.marker = BoolSeq.zero
  · refine ⟨?_⟩
    intro g h
    have hg : g = 1 := by
      apply d.right.markerOrbit_injective
      simp [hzero]
    have hh : h = 1 := by
      apply d.right.markerOrbit_injective
      simp [hzero]
    simpa [hg, hh]
  · have hmarker : d.right.marker = BoolSeq.one := by
      exact (rightAct_eq_one_iff d.right.marker (b : Perm n)).1
        (by simpa [rightJoinedMarker, hzero] using hb)
    refine ⟨?_⟩
    intro g h
    have hg : g = 1 := by
      apply d.right.markerOrbit_injective
      simp [hmarker]
    have hh : h = 1 := by
      apply d.right.markerOrbit_injective
      simp [hmarker]
    simpa [hg, hh]

theorem target_eq_ambient_of_one_mem
    (d : MarkerMarkerSubdirectFPFData A B S)
    (hone : (BoolSeq.one : BoolSeq (m + n)) ∈ d.seamSource) :
    S = A.blockDiag B := by
  rcases hone with ⟨p, hp⟩
  have hleftOne :
      d.leftJoinedMarker.rightAct (p.1 : Perm m) = BoolSeq.one := by
    simpa [sourceRow] using congrArg leftPart hp
  have hrightOne :
      d.rightJoinedMarker.rightAct (p.2 : Perm n) = BoolSeq.one := by
    simpa [sourceRow] using congrArg rightPart hp
  letI : Subsingleton A := d.leftSubsingleton_of_joinedOrbit_eq_one hleftOne
  letI : Subsingleton B := d.rightSubsingleton_of_joinedOrbit_eq_one hrightOne
  apply le_antisymm d.blockDiag_le
  intro σ hσ
  rw [mem_blockDiag_iff] at hσ
  rcases hσ with ⟨α, hα, τ, hτ, rfl⟩
  have hα : (⟨α, hα⟩ : A) = 1 := Subsingleton.elim _ _
  have hτ : (⟨τ, hτ⟩ : B) = 1 := Subsingleton.elim _ _
  have hα' : α = 1 := congrArg Subtype.val hα
  have hτ' : τ = 1 := congrArg Subtype.val hτ
  subst hα'
  subst hτ'
  simpa using S.one_mem

theorem preserves_directedSeam_of_mem
    (d : MarkerMarkerSubdirectFPFData A B S)
    {α : Perm m} (hα : α ∈ A)
    {τ : Perm n} (hτ : τ ∈ B)
    (hσ : blockDiagPerm (m := m) (n := n) α τ ∈ S) :
    preservesPairwise d.directedSeam
      (blockDiagPerm (m := m) (n := n) α τ) := by
  intro q hq
  rcases hq with ⟨p, rfl⟩
  refine ⟨p * (⟨α, hα⟩, ⟨τ, hτ⟩), ?_⟩
  apply Prod.ext
  · simpa using (d.sourceRow_rightAct α hα τ hτ p).symm
  · simpa using (d.outputRow_rightAct_of_mem α hα τ hτ hσ p).symm

theorem mem_of_preserves_directedSeam
    (d : MarkerMarkerSubdirectFPFData A B S)
    {α : Perm m} (hα : α ∈ A)
    {τ : Perm n} (hτ : τ ∈ B)
    (hPres : preservesPairwise d.directedSeam
      (blockDiagPerm (m := m) (n := n) α τ)) :
    blockDiagPerm (m := m) (n := n) α τ ∈ S := by
  have hBase :
      (d.sourceRow ((1 : A), (1 : B)), d.outputRow ((1 : A), (1 : B))) ∈
        d.directedSeam := by
    exact ⟨(1, 1), rfl⟩
  rcases hPres _ hBase with ⟨p, hp⟩
  have hSource :
      (d.sourceRow ((1 : A), (1 : B))).rightAct
          (blockDiagPerm (m := m) (n := n) α τ) =
        d.sourceRow p := by
    exact (congrArg Prod.fst hp).symm
  let g : A × B := (⟨α, hα⟩, ⟨τ, hτ⟩)
  have hpEq : p = g := by
    apply d.sourceRow_injective
    calc
      d.sourceRow p
          = (d.sourceRow ((1 : A), (1 : B))).rightAct
              (blockDiagPerm (m := m) (n := n) α τ) := hSource.symm
      _ = d.sourceRow (((1 : A), (1 : B)) * g) := by
            simpa [g] using d.sourceRow_rightAct α hα τ hτ ((1 : A), (1 : B))
      _ = d.sourceRow g := by simp [g]
  subst hpEq
  have hOutput :
      (d.outputRow ((1 : A), (1 : B))).rightAct
          (blockDiagPerm (m := m) (n := n) α τ) =
        d.outputRow g := by
    simpa [g] using (congrArg Prod.snd hp).symm
  have hOne :
      d.outputRow ((1 : A), (1 : B)) = d.memberOutputRow ((1 : A), (1 : B)) := by
    simp [outputRow, d.coordinateSubgroup_one_mem]
  have hMoved :
      (d.outputRow ((1 : A), (1 : B))).rightAct
          (blockDiagPerm (m := m) (n := n) α τ) =
        d.memberOutputRow g := by
    calc
      (d.outputRow ((1 : A), (1 : B))).rightAct
          (blockDiagPerm (m := m) (n := n) α τ)
          = (d.memberOutputRow ((1 : A), (1 : B))).rightAct
              (blockDiagPerm (m := m) (n := n) α τ) := by rw [hOne]
      _ = d.memberOutputRow g := by
            simpa [g] using
              d.memberOutputRow_rightAct α hα τ hτ ((1 : A), (1 : B))
  have hgmem : g ∈ d.coordinateSubgroup := by
    by_contra hnot
    have :
        d.nonmemberOutputRow g = d.memberOutputRow g := by
      calc
        d.nonmemberOutputRow g = d.outputRow g := by
          simp [outputRow, hnot]
        _ = (d.outputRow ((1 : A), (1 : B))).rightAct
            (blockDiagPerm (m := m) (n := n) α τ) := hOutput.symm
        _ = d.memberOutputRow g := hMoved
    exact d.memberOutputRow_ne_nonmemberOutputRow g this.symm
  rw [d.mem_coordinateSubgroup_iff] at hgmem
  simpa [g] using hgmem

theorem preserves_directedSeam_iff_mem
    (d : MarkerMarkerSubdirectFPFData A B S)
    {α : Perm m} (hα : α ∈ A)
    {τ : Perm n} (hτ : τ ∈ B) :
    preservesPairwise d.directedSeam
      (blockDiagPerm (m := m) (n := n) α τ) ↔
        blockDiagPerm (m := m) (n := n) α τ ∈ S := by
  constructor
  · intro hPres
    exact d.mem_of_preserves_directedSeam hα hτ hPres
  · intro hσ
    exact d.preserves_directedSeam_of_mem hα hτ hσ

noncomputable abbrev seamCompiledMap
    (d : MarkerMarkerSubdirectFPFData A B S) :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  subdirectSeamCompiledCore m n d.left.map d.right.map
    d.seamSource d.seamOutput

theorem seamCompiledMap_sourceRow
    (d : MarkerMarkerSubdirectFPFData A B S) (p : A × B) :
    d.seamCompiledMap (d.sourceRow p) = d.outputRow p := by
  classical
  have hmixed := d.sourceRow_mixed p
  have hseam : d.sourceRow p ∈ d.seamSource := ⟨p, rfl⟩
  simp [seamCompiledMap, subdirectSeamCompiledCore, pureLeftRows, pureRightRows,
    d.sourceRow_ne_leftBlockIndicator p, hmixed.1, hmixed.2, hseam,
    seamOutput_sourceRow]

theorem seamCompiledMap_symm_le_ambient
    (d : MarkerMarkerSubdirectFPFData A B S) :
    Sym d.seamCompiledMap ≤ A.blockDiag B := by
  apply subdirectSeamCompiledCore_symm_le_ambient
    d.m_ne_zero d.n_ne_zero
    d.left.endpointSwap d.right.endpointSwap
    d.left.sym_eq d.right.sym_eq
  intro x hx
  rcases hx with ⟨p, rfl⟩
  simpa [d.seamOutput_sourceRow p] using d.outputRow_ne_zero p

theorem blockSeal_rightAct_iff
    (d : MarkerMarkerSubdirectFPFData A B S)
    (α : Perm m) (τ : Perm n) (x : BoolSeq (m + n)) :
    x = leftBlockIndicator m n ↔
      x.rightAct (blockDiagPerm (m := m) (n := n) α τ) =
        leftBlockIndicator m n := by
  constructor
  · rintro rfl
    exact leftBlockIndicator_rightAct_blockDiag α τ
  · intro hx
    apply SubdirectSeamCodecData.rightAct_injective
      (σ := blockDiagPerm (m := m) (n := n) α τ)
    simpa using hx

theorem pureLeft_rightAct_iff
    (d : MarkerMarkerSubdirectFPFData A B S)
    (α : Perm m) (τ : Perm n) (x : BoolSeq (m + n)) :
    x ∈ pureLeftRows m n ↔
      x.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈
        pureLeftRows m n := by
  constructor
  · rintro ⟨hR0, hx0, hSeal⟩
    refine ⟨by simpa [rightPart_rightAct_blockDiag, hR0], ?_, ?_⟩
    · intro hzero
      exact hx0 ((rightAct_eq_zero_iff x
        (blockDiagPerm (m := m) (n := n) α τ)).1 hzero)
    · intro hSealAct
      exact hSeal ((d.blockSeal_rightAct_iff α τ x).2 hSealAct)
  · rintro ⟨hR0, hx0, hSeal⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (rightAct_eq_zero_iff (rightPart x) τ).1
        (by simpa [rightPart_rightAct_blockDiag] using hR0)
    · intro hzero
      apply hx0
      subst x
      simp
    · intro hSealEq
      apply hSeal
      exact (d.blockSeal_rightAct_iff α τ x).1 hSealEq

theorem pureRight_rightAct_iff
    (d : MarkerMarkerSubdirectFPFData A B S)
    (α : Perm m) (τ : Perm n) (x : BoolSeq (m + n)) :
    x ∈ pureRightRows m n ↔
      x.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈
        pureRightRows m n := by
  constructor
  · rintro ⟨hL0, hx0⟩
    refine ⟨by simpa [leftPart_rightAct_blockDiag, hL0], ?_⟩
    intro hzero
    exact hx0 ((rightAct_eq_zero_iff x
      (blockDiagPerm (m := m) (n := n) α τ)).1 hzero)
  · rintro ⟨hL0, hx0⟩
    refine ⟨?_, ?_⟩
    · exact (rightAct_eq_zero_iff (leftPart x) α).1
        (by simpa [leftPart_rightAct_blockDiag] using hL0)
    · intro hzero
      apply hx0
      subst x
      simp

theorem seamSource_rightAct_iff
    (d : MarkerMarkerSubdirectFPFData A B S)
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B) (x : BoolSeq (m + n)) :
    x ∈ d.seamSource ↔
      x.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈ d.seamSource := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p * (⟨α, hα⟩, ⟨τ, hτ⟩),
      (d.sourceRow_rightAct α hα τ hτ p).symm⟩
  · rintro ⟨p, hp⟩
    refine ⟨p * (⟨α, hα⟩, ⟨τ, hτ⟩)⁻¹, ?_⟩
    have hback := congrArg
      (fun z : BoolSeq (m + n) =>
        z.rightAct
          (blockDiagPerm (m := m) (n := n) α τ)⁻¹) hp
    calc
      d.sourceRow (p * (⟨α, hα⟩, ⟨τ, hτ⟩)⁻¹)
          = (d.sourceRow p).rightAct
              (blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹) := by
                rcases p with ⟨a, b⟩
                symm
                simpa using d.sourceRow_rightAct α⁻¹ (A.inv_mem hα)
                  τ⁻¹ (B.inv_mem hτ) (a, b)
      _ = (d.sourceRow p).rightAct
              (blockDiagPerm (m := m) (n := n) α τ)⁻¹ := by
                rw [blockDiagPerm_inv_local]
      _ = (x.rightAct
              (blockDiagPerm (m := m) (n := n) α τ)).rightAct
              (blockDiagPerm (m := m) (n := n) α τ)⁻¹ := by rw [hp]
      _ = x := by
            have hcancel :
                (x.rightAct (blockDiagPerm (m := m) (n := n) α τ)).rightAct
                    (blockDiagPerm (m := m) (n := n) α τ)⁻¹ = x := by
                  rw [← BoolSeq.rightAct_mul]
                  have hmul :
                      blockDiagPerm (m := m) (n := n) α τ *
                          blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ = 1 := by
                    have hmul' :
                        blockDiagPerm (m := m) (n := n) α τ *
                            blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ =
                          blockDiagPerm (m := m) (n := n) (1 : Perm m) (1 : Perm n) := by
                      apply blockDiagPerm_ext
                      · intro i
                        simp [Equiv.Perm.mul_apply]
                      · intro j
                        simp [Equiv.Perm.mul_apply]
                    simpa using hmul'
                  rw [blockDiagPerm_inv_local, hmul]
                  simp
            exact hcancel

theorem seamCompiledMap_of_pureLeft
    (d : MarkerMarkerSubdirectFPFData A B S)
    {x : BoolSeq (m + n)}
    (hSeal : x ≠ leftBlockIndicator m n)
    (hx : x ∈ pureLeftRows m n) :
    d.seamCompiledMap x =
      joinSeq (d.left.map (leftPart x)) BoolSeq.one := by
  classical
  rcases hx with ⟨hR0, hx0, _⟩
  simp [seamCompiledMap, subdirectSeamCompiledCore, pureLeftRows, pureRightRows,
    hSeal, hR0, hx0]

theorem seamCompiledMap_of_pureRight
    (d : MarkerMarkerSubdirectFPFData A B S)
    {x : BoolSeq (m + n)}
    (hSeal : x ≠ leftBlockIndicator m n)
    (hNotPureLeft : x ∉ pureLeftRows m n)
    (hx : x ∈ pureRightRows m n) :
    d.seamCompiledMap x =
      joinSeq BoolSeq.one (d.right.map (rightPart x)) := by
  classical
  rcases hx with ⟨hL0, hx0⟩
  have hRnon : rightPart x ≠ BoolSeq.zero := by
    intro hR0
    exact hNotPureLeft ⟨hR0, hx0, hSeal⟩
  simp [seamCompiledMap, subdirectSeamCompiledCore, pureLeftRows, pureRightRows,
    hSeal, hNotPureLeft, hRnon, hL0, hx0]

theorem seamCompiledMap_of_seam
    (d : MarkerMarkerSubdirectFPFData A B S)
    {x : BoolSeq (m + n)} (hx : x ∈ d.seamSource) :
    d.seamCompiledMap x = d.seamOutput x := by
  classical
  rcases hx with ⟨p, rfl⟩
  have hmixed := d.sourceRow_mixed p
  have hSeal : d.sourceRow p ≠ leftBlockIndicator m n :=
    d.sourceRow_ne_leftBlockIndicator p
  have hNotPureLeft' :
      ¬ (rightPart (d.sourceRow p) = BoolSeq.zero ∧ d.sourceRow p ≠ BoolSeq.zero) := by
    intro h
    exact hmixed.2 h.1
  have hNotPureRight' :
      ¬ (leftPart (d.sourceRow p) = BoolSeq.zero ∧ d.sourceRow p ≠ BoolSeq.zero) := by
    intro h
    exact hmixed.1 h.1
  have hseam : d.sourceRow p ∈ d.seamSource := ⟨p, rfl⟩
  simp [seamCompiledMap, subdirectSeamCompiledCore, pureLeftRows, pureRightRows,
    hSeal, hNotPureLeft', hNotPureRight', hseam, seamOutput_sourceRow]

theorem seamCompiledMap_of_background
    (d : MarkerMarkerSubdirectFPFData A B S)
    {x : BoolSeq (m + n)}
    (hSeal : x ≠ leftBlockIndicator m n)
    (hNotPureLeft : x ∉ pureLeftRows m n)
    (hNotPureRight : x ∉ pureRightRows m n)
    (hNotSeam : x ∉ d.seamSource) :
    d.seamCompiledMap x = x.complement := by
  classical
  have hNotPureLeft' : ¬ (rightPart x = BoolSeq.zero ∧ x ≠ BoolSeq.zero) := by
    intro h
    exact hNotPureLeft ⟨h.1, h.2, hSeal⟩
  have hNotPureRight' : ¬ (leftPart x = BoolSeq.zero ∧ x ≠ BoolSeq.zero) := by
    exact hNotPureRight
  simp [seamCompiledMap, subdirectSeamCompiledCore, pureLeftRows, pureRightRows,
    hSeal, hNotPureLeft', hNotPureRight', hNotSeam]

theorem seamCompiledMap_le_symm
    (d : MarkerMarkerSubdirectFPFData A B S) :
    S ≤ Sym d.seamCompiledMap := by
  intro σ hσ x
  have hAmbient : σ ∈ A.blockDiag B := d.blockDiag_le hσ
  rw [mem_blockDiag_iff] at hAmbient
  rcases hAmbient with ⟨α, hα, τ, hτ, rfl⟩
  let block := blockDiagPerm (m := m) (n := n) α τ
  by_cases hSeal : x = leftBlockIndicator m n
  · subst x
    have hSealAct :
        (leftBlockIndicator m n).rightAct block =
          leftBlockIndicator m n :=
      leftBlockIndicator_rightAct_blockDiag α τ
    simp [seamCompiledMap, subdirectSeamCompiledCore, block, hSealAct]
  · by_cases hPureLeft : x ∈ pureLeftRows m n
    · have hPureLeftAct : x.rightAct block ∈ pureLeftRows m n :=
        (d.pureLeft_rightAct_iff α τ x).1 hPureLeft
      have hSealAct : x.rightAct block ≠ leftBlockIndicator m n := by
        exact mt (d.blockSeal_rightAct_iff α τ x).2 hSeal
      rw [d.seamCompiledMap_of_pureLeft hSealAct hPureLeftAct,
        d.seamCompiledMap_of_pureLeft hSeal hPureLeft]
      calc
        joinSeq (d.left.map (leftPart (x.rightAct block))) BoolSeq.one
            = joinSeq (d.left.map ((leftPart x).rightAct α)) BoolSeq.one := by
                simp [block, leftPart_rightAct_blockDiag]
        _ = joinSeq ((d.left.map (leftPart x)).rightAct α) BoolSeq.one := by
              simpa using congrArg (fun z => joinSeq z BoolSeq.one)
                (d.left_isGMap α hα (leftPart x))
        _ = (joinSeq (d.left.map (leftPart x)) BoolSeq.one).rightAct block := by
              simp [block, joinSeq_rightAct_blockDiag]
    · by_cases hPureRight : x ∈ pureRightRows m n
      · have hPureRightAct : x.rightAct block ∈ pureRightRows m n :=
          (d.pureRight_rightAct_iff α τ x).1 hPureRight
        have hPureLeftAct : x.rightAct block ∉ pureLeftRows m n :=
          mt (d.pureLeft_rightAct_iff α τ x).2 hPureLeft
        have hSealAct : x.rightAct block ≠ leftBlockIndicator m n :=
          mt (d.blockSeal_rightAct_iff α τ x).2 hSeal
        rw [d.seamCompiledMap_of_pureRight hSealAct hPureLeftAct hPureRightAct,
          d.seamCompiledMap_of_pureRight hSeal hPureLeft hPureRight]
        calc
          joinSeq BoolSeq.one (d.right.map (rightPart (x.rightAct block)))
              = joinSeq BoolSeq.one (d.right.map ((rightPart x).rightAct τ)) := by
                  simp [block, rightPart_rightAct_blockDiag]
          _ = joinSeq BoolSeq.one ((d.right.map (rightPart x)).rightAct τ) := by
                simpa using congrArg (fun z => joinSeq BoolSeq.one z)
                  (d.right_isGMap τ hτ (rightPart x))
          _ = (joinSeq BoolSeq.one (d.right.map (rightPart x))).rightAct block := by
                simp [block, joinSeq_rightAct_blockDiag]
      · by_cases hSeam : x ∈ d.seamSource
        · rcases hSeam with ⟨p, rfl⟩
          rw [d.sourceRow_rightAct α hα τ hτ p,
            d.seamCompiledMap_sourceRow, d.seamCompiledMap_sourceRow]
          simpa [block] using (d.outputRow_rightAct_of_mem α hα τ hτ hσ p).symm
        · have hSealAct : x.rightAct block ≠ leftBlockIndicator m n :=
            mt (d.blockSeal_rightAct_iff α τ x).2 hSeal
          have hPureLeftAct : x.rightAct block ∉ pureLeftRows m n :=
            mt (d.pureLeft_rightAct_iff α τ x).2 hPureLeft
          have hPureRightAct : x.rightAct block ∉ pureRightRows m n :=
            mt (d.pureRight_rightAct_iff α τ x).2 hPureRight
          have hSeamAct : x.rightAct block ∉ d.seamSource :=
            mt (d.seamSource_rightAct_iff α hα τ hτ x).2 hSeam
          rw [d.seamCompiledMap_of_background hSealAct hPureLeftAct hPureRightAct hSeamAct,
            d.seamCompiledMap_of_background hSeal hPureLeft hPureRight hSeam]
          exact (boolSeq_complement_rightAct x block).symm

theorem seamCompiledMap_symm_eq
    (d : MarkerMarkerSubdirectFPFData A B S) :
    Sym d.seamCompiledMap = S := by
  apply le_antisymm
  · intro σ hσ
    have hAmbient : σ ∈ A.blockDiag B := d.seamCompiledMap_symm_le_ambient hσ
    rw [mem_blockDiag_iff] at hAmbient
    rcases hAmbient with ⟨α, hα, τ, hτ, hσeq⟩
    have hAt := hσ (d.sourceRow ((1 : A), (1 : B)))
    let g : A × B := (⟨α, hα⟩, ⟨τ, hτ⟩)
    have hAt' :
        d.seamCompiledMap
            ((d.sourceRow ((1 : A), (1 : B))).rightAct
              (blockDiagPerm (m := m) (n := n) α τ)) =
          (d.outputRow ((1 : A), (1 : B))).rightAct
              (blockDiagPerm (m := m) (n := n) α τ) := by
      calc
        d.seamCompiledMap
            ((d.sourceRow ((1 : A), (1 : B))).rightAct
              (blockDiagPerm (m := m) (n := n) α τ))
            = (d.seamCompiledMap (d.sourceRow ((1 : A), (1 : B)))).rightAct
                (blockDiagPerm (m := m) (n := n) α τ) := by
                    simpa [hσeq] using hAt
        _ = (d.outputRow ((1 : A), (1 : B))).rightAct
              (blockDiagPerm (m := m) (n := n) α τ) := by
                rw [d.seamCompiledMap_sourceRow]
    have hOutput :
        d.outputRow g =
          (d.outputRow ((1 : A), (1 : B))).rightAct
            (blockDiagPerm (m := m) (n := n) α τ) := by
      calc
        d.outputRow g
            = d.seamCompiledMap (d.sourceRow g) := by
                symm
                exact d.seamCompiledMap_sourceRow g
        _ = d.seamCompiledMap
              ((d.sourceRow ((1 : A), (1 : B))).rightAct
                (blockDiagPerm (m := m) (n := n) α τ)) := by
                  rw [d.sourceRow_rightAct α hα τ hτ ((1 : A), (1 : B))]
                  simp [g]
        _ = (d.outputRow ((1 : A), (1 : B))).rightAct
              (blockDiagPerm (m := m) (n := n) α τ) := hAt'
    have hOne :
        d.outputRow ((1 : A), (1 : B)) = d.memberOutputRow ((1 : A), (1 : B)) := by
      simp [outputRow, d.coordinateSubgroup_one_mem]
    have hMoved :
        (d.outputRow ((1 : A), (1 : B))).rightAct
            (blockDiagPerm (m := m) (n := n) α τ) =
          d.memberOutputRow g := by
      calc
        (d.outputRow ((1 : A), (1 : B))).rightAct
            (blockDiagPerm (m := m) (n := n) α τ)
            = (d.memberOutputRow ((1 : A), (1 : B))).rightAct
                (blockDiagPerm (m := m) (n := n) α τ) := by rw [hOne]
        _ = d.memberOutputRow g := by
              simpa [g] using
                d.memberOutputRow_rightAct α hα τ hτ ((1 : A), (1 : B))
    have hgmem : g ∈ d.coordinateSubgroup := by
      by_contra hnot
      have :
          d.nonmemberOutputRow g = d.memberOutputRow g := by
        calc
          d.nonmemberOutputRow g = d.outputRow g := by simp [outputRow, hnot]
          _ = (d.outputRow ((1 : A), (1 : B))).rightAct
                (blockDiagPerm (m := m) (n := n) α τ) := hOutput
          _ = d.memberOutputRow g := hMoved
      exact d.memberOutputRow_ne_nonmemberOutputRow g this.symm
    have hmem :
        blockDiagPerm (m := m) (n := n) α τ ∈ S := by
      rw [d.mem_coordinateSubgroup_iff] at hgmem
      simpa [g] using hgmem
    simpa [hσeq] using hmem
  · exact d.seamCompiledMap_le_symm

theorem seamCompiledMap_fixedPointFree
    (d : MarkerMarkerSubdirectFPFData A B S) :
    FixedPointFree d.seamCompiledMap := by
  intro x hx
  by_cases hSeal : x = leftBlockIndicator m n
  · subst x
    have hMarkerNeZero :
        leftBlockIndicator m n ≠ (BoolSeq.zero : BoolSeq (m + n)) :=
      leftBlockIndicator_ne_zero_of_nonzero_left
        (m := m) (n := n) (x := d.leftJoinedMarker) d.leftJoinedMarker_ne_zero
    have hZeroEq :
        (BoolSeq.zero : BoolSeq (m + n)) = leftBlockIndicator m n := by
      simpa [seamCompiledMap, subdirectSeamCompiledCore] using hx
    exact hMarkerNeZero hZeroEq.symm
  · by_cases hPureLeft : x ∈ pureLeftRows m n
    · have hOut :
          d.seamCompiledMap x =
            joinSeq (d.left.map (leftPart x)) BoolSeq.one :=
        d.seamCompiledMap_of_pureLeft hSeal hPureLeft
      have hright := congrArg rightPart hx
      have hOneEq : (BoolSeq.one : BoolSeq n) = rightPart x := by
        simpa [hOut] using hright
      exact boolSeq_one_ne_zero d.n_ne_zero (hOneEq.trans hPureLeft.1)
    · by_cases hPureRight : x ∈ pureRightRows m n
      · have hOut :
            d.seamCompiledMap x =
              joinSeq BoolSeq.one (d.right.map (rightPart x)) :=
          d.seamCompiledMap_of_pureRight hSeal hPureLeft hPureRight
        have hleft := congrArg leftPart hx
        have hOneEq : (BoolSeq.one : BoolSeq m) = leftPart x := by
          simpa [hOut] using hleft
        exact boolSeq_one_ne_zero d.m_ne_zero (hOneEq.trans hPureRight.1)
      · by_cases hSeam : x ∈ d.seamSource
        · rcases hSeam with ⟨p, rfl⟩
          have hOut := d.seamCompiledMap_sourceRow p
          exact d.outputRow_ne_source p (by simpa [hOut] using hx)
        · have hOut :
            d.seamCompiledMap x = x.complement :=
          d.seamCompiledMap_of_background hSeal hPureLeft hPureRight hSeam
          have hmn : m + n ≠ 0 := by
            intro hmn
            exact d.m_ne_zero (Nat.eq_zero_of_add_eq_zero_right hmn)
          exact boolSeq_complement_ne_self hmn x (by simpa [hOut] using hx)

theorem seamCompiledMap_endpointSwap
    (d : MarkerMarkerSubdirectFPFData A B S)
    (hone : (BoolSeq.one : BoolSeq (m + n)) ∉ d.seamSource) :
    EndpointSwap d.seamCompiledMap := by
  constructor
  · have hSeal : (BoolSeq.zero : BoolSeq (m + n)) ≠ leftBlockIndicator m n := by
      intro h
      have hleft := congrArg leftPart h
      exact boolSeq_one_ne_zero d.m_ne_zero
        (by simpa [leftBlockIndicator] using hleft.symm)
    have hNotPureLeft : (BoolSeq.zero : BoolSeq (m + n)) ∉ pureLeftRows m n := by
      intro h
      exact h.2.1 rfl
    have hNotPureRight : (BoolSeq.zero : BoolSeq (m + n)) ∉ pureRightRows m n := by
      intro h
      exact h.2 rfl
    simp [seamCompiledMap, subdirectSeamCompiledCore, hSeal, hNotPureLeft,
      hNotPureRight, d.zero_not_mem_seamSource]
  · have hSeal : (BoolSeq.one : BoolSeq (m + n)) ≠ leftBlockIndicator m n := by
      intro h
      have hright := congrArg rightPart h
      exact boolSeq_one_ne_zero d.n_ne_zero
        (by simpa [leftBlockIndicator] using hright)
    have hNotPureLeft : (BoolSeq.one : BoolSeq (m + n)) ∉ pureLeftRows m n := by
      intro h
      exact boolSeq_one_ne_zero d.n_ne_zero h.1
    have hNotPureRight : (BoolSeq.one : BoolSeq (m + n)) ∉ pureRightRows m n := by
      intro h
      exact boolSeq_one_ne_zero d.m_ne_zero h.1
    simp [seamCompiledMap, subdirectSeamCompiledCore, hSeal, hNotPureLeft,
      hNotPureRight, hone]

abbrev directProductMap
    (d : MarkerMarkerSubdirectFPFData A B S) :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  productDirectFPFEndpointSwap d.left.map d.right.map

theorem directProductMap_endpointSwap
    (d : MarkerMarkerSubdirectFPFData A B S) :
    EndpointSwap d.directProductMap := by
  haveI : NeZero m := ⟨d.m_ne_zero⟩
  haveI : NeZero n := ⟨d.n_ne_zero⟩
  simpa [directProductMap] using
    endpointSwap_productDirectFPFEndpointSwap
      (fG := d.left.map) (fH := d.right.map)

theorem directProductMap_symm_eq
    (d : MarkerMarkerSubdirectFPFData A B S) :
    Sym d.directProductMap = A.blockDiag B := by
  haveI : NeZero m := ⟨d.m_ne_zero⟩
  haveI : NeZero n := ⟨d.n_ne_zero⟩
  simpa [directProductMap, d.left.sym_eq, d.right.sym_eq] using
    Sym_productDirectFPFEndpointSwap_eq_blockDiag
      d.left.endpointSwap d.right.endpointSwap

theorem directProductMap_fixedPointFree
    (d : MarkerMarkerSubdirectFPFData A B S) :
    FixedPointFree d.directProductMap := by
  haveI : NeZero m := ⟨d.m_ne_zero⟩
  haveI : NeZero n := ⟨d.n_ne_zero⟩
  simpa [directProductMap] using
    fixedPointFree_productDirectFPFEndpointSwap
      d.left.fixedPointFree d.right.fixedPointFree

noncomputable def compiledMap
    (d : MarkerMarkerSubdirectFPFData A B S) :
    BoolSeq (m + n) → BoolSeq (m + n) := by
  classical
  by_cases hone : (BoolSeq.one : BoolSeq (m + n)) ∈ d.seamSource
  · exact d.directProductMap
  · exact d.seamCompiledMap

theorem compiledMap_endpointSwap
    (d : MarkerMarkerSubdirectFPFData A B S) :
    EndpointSwap d.compiledMap := by
  classical
  unfold compiledMap
  by_cases hone : (BoolSeq.one : BoolSeq (m + n)) ∈ d.seamSource
  · simp [hone, d.directProductMap_endpointSwap]
  · simp [hone, d.seamCompiledMap_endpointSwap hone]

theorem compiledMap_symm_eq
    (d : MarkerMarkerSubdirectFPFData A B S) :
    Sym d.compiledMap = S := by
  classical
  unfold compiledMap
  by_cases hone : (BoolSeq.one : BoolSeq (m + n)) ∈ d.seamSource
  · simp [hone, d.target_eq_ambient_of_one_mem hone, d.directProductMap_symm_eq]
  · simp [hone, d.seamCompiledMap_symm_eq]

theorem compiledMap_fixedPointFree
    (d : MarkerMarkerSubdirectFPFData A B S) :
    FixedPointFree d.compiledMap := by
  classical
  unfold compiledMap
  by_cases hone : (BoolSeq.one : BoolSeq (m + n)) ∈ d.seamSource
  · simp [hone, d.directProductMap_fixedPointFree]
  · simp [hone, d.seamCompiledMap_fixedPointFree]

noncomputable def targetEndpointSwapFPFDatum
    (d : MarkerMarkerSubdirectFPFData A B S) :
    EndpointSwapFPFDatum S where
  map := d.compiledMap
  endpointSwap := d.compiledMap_endpointSwap
  fixedPointFree := d.compiledMap_fixedPointFree
  sym_eq := d.compiledMap_symm_eq

def combinedMarker (d : MarkerMarkerSubdirectFPFData A B S) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n) d.leftJoinedMarker d.rightJoinedMarker

@[simp] theorem combinedMarker_eq_sourceRow_one
    (d : MarkerMarkerSubdirectFPFData A B S) :
    d.combinedMarker = d.sourceRow ((1 : A), (1 : B)) := by
  simp [combinedMarker, sourceRow]

@[simp] theorem combinedMarker_rightAct_blockDiag
    (d : MarkerMarkerSubdirectFPFData A B S)
    (a : A) (b : B) :
    d.combinedMarker.rightAct
        (blockDiagPerm (m := m) (n := n) (a : Perm m) (b : Perm n)) =
      d.sourceRow (a, b) := by
  simp [combinedMarker, sourceRow, joinSeq_rightAct_blockDiag]

theorem combinedMarkerOrbit_injective
    (d : MarkerMarkerSubdirectFPFData A B S) :
    Function.Injective
      (fun g : S => d.combinedMarker.rightAct (g : Perm (m + n))) := by
  intro g₁ g₂ hEq
  have hg₁ : (g₁ : Perm (m + n)) ∈ A.blockDiag B := d.blockDiag_le g₁.property
  have hg₂ : (g₂ : Perm (m + n)) ∈ A.blockDiag B := d.blockDiag_le g₂.property
  rw [mem_blockDiag_iff] at hg₁ hg₂
  rcases hg₁ with ⟨α₁, hα₁, τ₁, hτ₁, hσeq₁⟩
  rcases hg₂ with ⟨α₂, hα₂, τ₂, hτ₂, hσeq₂⟩
  let p₁ : A × B := (⟨α₁, hα₁⟩, ⟨τ₁, hτ₁⟩)
  let p₂ : A × B := (⟨α₂, hα₂⟩, ⟨τ₂, hτ₂⟩)
  have hSource :
      d.sourceRow p₁ = d.sourceRow p₂ := by
    simpa [combinedMarker, sourceRow, hσeq₁, hσeq₂, joinSeq_rightAct_blockDiag]
      using hEq
  have hpair : p₁ = p₂ := d.sourceRow_injective hSource
  have hα : α₁ = α₂ := congrArg (fun p : A × B => (p.1 : Perm m)) hpair
  have hτ : τ₁ = τ₂ := congrArg (fun p : A × B => (p.2 : Perm n)) hpair
  apply Subtype.ext
  calc
    (g₁ : Perm (m + n)) = blockDiagPerm (m := m) (n := n) α₁ τ₁ := hσeq₁
    _ = blockDiagPerm (m := m) (n := n) α₂ τ₂ := by simp [hα, hτ]
    _ = (g₂ : Perm (m + n)) := hσeq₂.symm

noncomputable def markerEndpointFPFDatum
    (d : MarkerMarkerSubdirectFPFData A B S) :
    MarkerEndpointFPFDatum S where
  toEndpointSwapFPFDatum := d.targetEndpointSwapFPFDatum
  marker := d.combinedMarker
  markerOrbit_injective := d.combinedMarkerOrbit_injective

theorem target_fpfRepresentable
    (d : MarkerMarkerSubdirectFPFData A B S) :
    FPFRepresentable S := by
  exact ⟨d.compiledMap, d.compiledMap_symm_eq, d.compiledMap_fixedPointFree⟩

end MarkerMarkerSubdirectFPFData

end PermGroupBoolean.Q2fpf

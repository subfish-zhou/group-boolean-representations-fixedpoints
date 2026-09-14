import PermGroupBoolean.Q2fpf.ProductDirectFPF
import PermGroupBoolean.Q2fpf.NormalOrbitPairTotalFPF
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.ProductDirectFPF
open NormalOrbitPairTotalFPFData
open StructuralProduct

abbrev FinPerm (n : ℕ) := Equiv.Perm (Fin n)

/-- Coordinatewise inclusion for Boolean rows.  We use this as the abstract
prefix order recorded by the zero-fibre seal. -/
def RowPrefix {n : ℕ} (x y : BoolSeq n) : Prop :=
  ∀ i, x i = true → y i = true

structure ZeroFibrePrefixChainSeal (core : IteratedProductDirectFPFDatum) where
  depth : ℕ
  row : Fin (depth + 1) → BoolSeq core.arity
  row_mem_zeroFibre : ∀ i, row i ∈ zeroFibre core.map
  row_nonzero : ∀ i, row i ≠ BoolSeq.zero
  ordered : ∀ i j, i.1 ≤ j.1 → RowPrefix (row i) (row j)
  strict_step : ∀ i : Fin depth,
    ∃ p : Fin core.arity,
      row ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self depth)⟩ p = false ∧
        row ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ p = true

namespace ZeroFibrePrefixChainSeal

variable {core : IteratedProductDirectFPFDatum}

theorem row_ne_zero (s : ZeroFibrePrefixChainSeal core) (i : Fin (s.depth + 1)) :
    s.row i ≠ BoolSeq.zero :=
  s.row_nonzero i

theorem mem_zeroFibre (s : ZeroFibrePrefixChainSeal core) (i : Fin (s.depth + 1)) :
    s.row i ∈ zeroFibre core.map :=
  s.row_mem_zeroFibre i

theorem ordered_step (s : ZeroFibrePrefixChainSeal core) (i : Fin s.depth) :
    RowPrefix
      (s.row ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self s.depth)⟩)
      (s.row ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) :=
  s.ordered
    ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self s.depth)⟩
    ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    (Nat.le_succ i.1)

theorem step_rows_ne (s : ZeroFibrePrefixChainSeal core) (i : Fin s.depth) :
    s.row ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self s.depth)⟩ ≠
      s.row ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
  rcases s.strict_step i with ⟨p, hp0, hp1⟩
  intro hEq
  have hAt := congrFun hEq p
  rw [hp0] at hAt
  rw [hp1] at hAt
  cases hAt

end ZeroFibrePrefixChainSeal

/-- Functional core payload: this is the exact local map contract that the
existing iterated product compiler consumes. -/
structure FunctionalCorePayload {a : ℕ}
    (G : Subgroup (FinPerm a)) where
  map : BoolSeq a → BoolSeq a
  endpointSwap : EndpointSwap map
  fixedPointFree : FixedPointFree map
  sym_eq : Sym map = G

noncomputable def FunctionalCorePayload.toIteratedProductDirectFPFDatum
    {a : ℕ} {G : Subgroup (FinPerm a)}
    (d : FunctionalCorePayload G) :
    IteratedProductDirectFPFDatum :=
  { arity := a
    map := d.map
    endpointSwap := d.endpointSwap
    fixedPointFree := d.fixedPointFree
    symGroup := G
    sym_eq := d.sym_eq }

theorem FunctionalCorePayload.toIteratedProductDirectFPFDatum_exact
    {a : ℕ} {G : Subgroup (FinPerm a)}
    (d : FunctionalCorePayload G) :
    Sym d.toIteratedProductDirectFPFDatum.map = G :=
  d.toIteratedProductDirectFPFDatum.sym_eq

@[simp] theorem IteratedProductDirectFPFDatum.prod_arity
    (A B : IteratedProductDirectFPFDatum) :
    (A.prod B).arity = A.arity + B.arity := rfl

@[simp] theorem IteratedProductDirectFPFDatum.prod_symGroup
    (A B : IteratedProductDirectFPFDatum) :
    (A.prod B).symGroup = A.symGroup.blockDiag B.symGroup := rfl

/-- Marker-block payload.  The `datum` field is the actual local direct-product
compiler contract.  The remaining fields are semantic certificates used by the
marker/palette API before composition. -/
structure MarkerBlockPayload (paletteCapacity : ℕ) where
  datum : IteratedProductDirectFPFDatum
  markerRow : BoolSeq datum.arity
  paletteCode : Fin paletteCapacity
  marker_nonzero : markerRow ≠ BoolSeq.zero
  marker_nonone : markerRow ≠ BoolSeq.one

namespace MarkerBlockPayload

theorem marker_mem_nonendpoint
    {paletteCapacity : ℕ} (b : MarkerBlockPayload paletteCapacity) :
    b.markerRow ≠ BoolSeq.zero ∧ b.markerRow ≠ BoolSeq.one :=
  ⟨b.marker_nonzero, b.marker_nonone⟩

end MarkerBlockPayload

def markerBlockArity {paletteCapacity : ℕ} :
    List (MarkerBlockPayload paletteCapacity) → ℕ
  | [] => 0
  | b :: bs => b.datum.arity + markerBlockArity bs

@[simp] theorem markerBlockArity_nil {paletteCapacity : ℕ} :
    markerBlockArity (paletteCapacity := paletteCapacity) [] = 0 := rfl

@[simp] theorem markerBlockArity_cons
    {paletteCapacity : ℕ}
    (b : MarkerBlockPayload paletteCapacity)
    (bs : List (MarkerBlockPayload paletteCapacity)) :
    markerBlockArity (b :: bs) = b.datum.arity + markerBlockArity bs := rfl

def markerBlockGroup {paletteCapacity n : ℕ}
    (coreGroup : Subgroup (FinPerm n)) :
    (blocks : List (MarkerBlockPayload paletteCapacity)) →
      Subgroup (FinPerm (n + markerBlockArity blocks))
  | [] => by
      simpa [markerBlockArity] using coreGroup
  | b :: bs =>
      let harr : (n + b.datum.arity) + markerBlockArity bs =
          n + markerBlockArity (b :: bs) := by
        simp [markerBlockArity, Nat.add_assoc]
      cast (congrArg (fun t => Subgroup (FinPerm t)) harr)
        (markerBlockGroup
          (paletteCapacity := paletteCapacity)
          (n := n + b.datum.arity)
          (coreGroup := coreGroup.blockDiag b.datum.symGroup)
          bs)

def markerBlockTopGroup {paletteCapacity n : ℕ}
    (coreGroup : Subgroup (FinPerm n)) :
    (blocks : List (MarkerBlockPayload paletteCapacity)) →
      Subgroup (FinPerm (n + markerBlockArity blocks))
  | [] => by
      simpa [markerBlockArity] using coreGroup
  | b :: bs =>
      let harr : (n + b.datum.arity) + markerBlockArity bs =
          n + markerBlockArity (b :: bs) := by
        simp [markerBlockArity, Nat.add_assoc]
      cast (congrArg (fun t => Subgroup (FinPerm t)) harr)
        (markerBlockTopGroup
          (paletteCapacity := paletteCapacity)
          (n := n + b.datum.arity)
          (coreGroup := coreGroup.blockDiag (⊤ : Subgroup (FinPerm b.datum.arity)))
          bs)

def markerRegionRow {paletteCapacity : ℕ} :
    (blocks : List (MarkerBlockPayload paletteCapacity)) →
      Fin blocks.length → BoolSeq (markerBlockArity blocks)
  | [], i => Fin.elim0 i
  | b :: bs, ⟨0, _⟩ => joinSeq b.markerRow BoolSeq.zero
  | b :: bs, ⟨k + 1, hk⟩ =>
      joinSeq BoolSeq.zero
        (markerRegionRow bs ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

def markerRegionReadout {paletteCapacity : ℕ} :
    {blocks : List (MarkerBlockPayload paletteCapacity)} →
      (i : Fin blocks.length) →
      BoolSeq (markerBlockArity blocks) →
      BoolSeq ((blocks.get i).datum.arity)
  | [], i, _ => Fin.elim0 i
  | b :: bs, ⟨0, _⟩, x => leftPart x
  | b :: bs, ⟨k + 1, hk⟩, x => by
      simpa using
        markerRegionReadout
          (blocks := bs)
          ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          (rightPart x)

theorem markerRegionReadout_markerRegionRow
    {paletteCapacity : ℕ} :
    {blocks : List (MarkerBlockPayload paletteCapacity)} →
      (i : Fin blocks.length) →
      markerRegionReadout i (markerRegionRow blocks i) = (blocks.get i).markerRow
  | [], i => Fin.elim0 i
  | b :: bs, ⟨0, _⟩ => by
      simp [markerRegionReadout, markerRegionRow]
  | b :: bs, ⟨k + 1, hk⟩ => by
      simpa [markerRegionReadout, markerRegionRow] using
        markerRegionReadout_markerRegionRow
          (blocks := bs)
          ⟨k, Nat.lt_of_succ_lt_succ hk⟩

structure PaletteLayoutCertificate {paletteCapacity : ℕ}
    (blocks : List (MarkerBlockPayload paletteCapacity)) where
  decode : Fin paletteCapacity → Option (Fin blocks.length)
  decode_hit : ∀ i, decode (blocks.get i).paletteCode = some i
  noSplicing : ∀ i j, i ≠ j →
    markerRegionReadout (blocks := blocks) j (markerRegionRow blocks i) = BoolSeq.zero

namespace PaletteLayoutCertificate

variable {paletteCapacity : ℕ}
variable {blocks : List (MarkerBlockPayload paletteCapacity)}

theorem decode_paletteCode
    (cert : PaletteLayoutCertificate blocks) (i : Fin blocks.length) :
    cert.decode (blocks.get i).paletteCode = some i :=
  cert.decode_hit i

theorem paletteCode_injective
    (cert : PaletteLayoutCertificate blocks)
    {i j : Fin blocks.length}
    (hCode : (blocks.get i).paletteCode = (blocks.get j).paletteCode) :
    i = j := by
  have hSome : some i = some j := by
    calc
      some i = cert.decode (blocks.get i).paletteCode := (cert.decode_hit i).symm
      _ = cert.decode (blocks.get j).paletteCode := by rw [hCode]
      _ = some j := cert.decode_hit j
  exact Option.some.inj hSome

theorem markerRegionRow_ne
    (cert : PaletteLayoutCertificate blocks)
    {i j : Fin blocks.length}
    (hij : i ≠ j) :
    markerRegionRow blocks i ≠ markerRegionRow blocks j := by
  intro hEq
  have hRead :
      markerRegionReadout (blocks := blocks) j (markerRegionRow blocks i) =
        markerRegionReadout (blocks := blocks) j (markerRegionRow blocks j) := by
    simpa [hEq]
  rw [cert.noSplicing i j hij, markerRegionReadout_markerRegionRow] at hRead
  exact (blocks.get j).marker_nonzero hRead.symm

end PaletteLayoutCertificate

theorem iteratedProductDirectFPFList_arity_of_markerBlocks
    {paletteCapacity : ℕ}
    (head : IteratedProductDirectFPFDatum)
    (tail : List (MarkerBlockPayload paletteCapacity)) :
    (iteratedProductDirectFPFList head (tail.map MarkerBlockPayload.datum)).arity =
      head.arity + markerBlockArity tail := by
  induction tail generalizing head with
  | nil =>
      simp [markerBlockArity]
  | cons b bs ih =>
      calc
        (iteratedProductDirectFPFList head ((b :: bs).map MarkerBlockPayload.datum)).arity
            = (iteratedProductDirectFPFList (head.prod b.datum)
                (bs.map MarkerBlockPayload.datum)).arity := rfl
        _ = (head.prod b.datum).arity + markerBlockArity bs := ih (head := head.prod b.datum)
        _ = head.arity + markerBlockArity (b :: bs) := by
              simp [markerBlockArity, Nat.add_assoc]

theorem iteratedProductDirectFPFList_symGroup_of_markerBlocks
    {paletteCapacity : ℕ}
    (head : IteratedProductDirectFPFDatum)
    (tail : List (MarkerBlockPayload paletteCapacity)) :
    (iteratedProductDirectFPFList head (tail.map MarkerBlockPayload.datum)).symGroup =
      cast
        (congrArg
          (fun t => Subgroup (FinPerm t))
          (iteratedProductDirectFPFList_arity_of_markerBlocks head tail).symm)
        (markerBlockGroup head.symGroup tail) := by
  induction tail generalizing head with
  | nil =>
      simp [markerBlockGroup, markerBlockArity]
  | cons b bs ih =>
      simpa [iteratedProductDirectFPFList, markerBlockGroup, markerBlockArity, Nat.add_assoc] using
        ih (head := head.prod b.datum)

theorem markerBlockGroup_eq_topGroup_of_forall_mem
    {paletteCapacity n : ℕ}
    (coreGroup : Subgroup (FinPerm n))
    (blocks : List (MarkerBlockPayload paletteCapacity))
    (hTop : ∀ b ∈ blocks, b.datum.symGroup = ⊤) :
    markerBlockGroup coreGroup blocks = markerBlockTopGroup coreGroup blocks := by
  induction blocks generalizing n coreGroup with
  | nil =>
      simp [markerBlockGroup, markerBlockTopGroup, markerBlockArity]
  | cons b bs ih =>
      have hb : b.datum.symGroup = ⊤ := hTop b (by simp)
      have hbs : ∀ b' ∈ bs, b'.datum.symGroup = ⊤ := by
        intro b' hb'
        exact hTop b' (by simp [hb'])
      have hRec :=
        ih
          (n := n + b.datum.arity)
          (coreGroup := coreGroup.blockDiag (⊤ : Subgroup (FinPerm b.datum.arity)))
          hbs
      simpa [markerBlockGroup, markerBlockTopGroup, markerBlockArity, hb, Nat.add_assoc] using hRec

structure MarkerBlockFPFCompilerData (paletteCapacity : ℕ) where
  core : IteratedProductDirectFPFDatum
  zeroFibreSeal : ZeroFibrePrefixChainSeal core
  blocks : List (MarkerBlockPayload paletteCapacity)
  paletteLayout : PaletteLayoutCertificate blocks

namespace MarkerBlockFPFCompilerData

variable {paletteCapacity : ℕ}

def totalArity (d : MarkerBlockFPFCompilerData paletteCapacity) : ℕ :=
  d.core.arity + markerBlockArity d.blocks

noncomputable def compiledDatum
    (d : MarkerBlockFPFCompilerData paletteCapacity) :
    IteratedProductDirectFPFDatum :=
  iteratedProductDirectFPFList d.core (d.blocks.map MarkerBlockPayload.datum)

noncomputable abbrev compiledGroup (d : MarkerBlockFPFCompilerData paletteCapacity) :
    Subgroup (FinPerm d.compiledDatum.arity) :=
  d.compiledDatum.symGroup

noncomputable abbrev compiledMap
    (d : MarkerBlockFPFCompilerData paletteCapacity) :
    BoolSeq d.compiledDatum.arity → BoolSeq d.compiledDatum.arity :=
  d.compiledDatum.map

theorem compiledArity_eq
    (d : MarkerBlockFPFCompilerData paletteCapacity) :
    d.compiledDatum.arity = d.totalArity := by
  simpa [compiledDatum, totalArity] using
    iteratedProductDirectFPFList_arity_of_markerBlocks d.core d.blocks

theorem compiledGroup_eq_markerBlockGroup
    (d : MarkerBlockFPFCompilerData paletteCapacity) :
    d.compiledGroup =
      cast
        (congrArg (fun t => Subgroup (FinPerm t)) d.compiledArity_eq.symm)
        (markerBlockGroup d.core.symGroup d.blocks) := by
  simpa [compiledGroup, compiledDatum] using
    iteratedProductDirectFPFList_symGroup_of_markerBlocks d.core d.blocks

def globalMarkerRow
    (d : MarkerBlockFPFCompilerData paletteCapacity)
    (i : Fin d.blocks.length) :
    BoolSeq d.totalArity :=
  joinSeq BoolSeq.zero (markerRegionRow d.blocks i)

def globalBlockReadout
    (d : MarkerBlockFPFCompilerData paletteCapacity)
    (i : Fin d.blocks.length) :
    BoolSeq d.totalArity → BoolSeq ((d.blocks.get i).datum.arity) :=
  fun x => markerRegionReadout (blocks := d.blocks) i (rightPart x)

theorem globalBlockReadout_globalMarkerRow
    (d : MarkerBlockFPFCompilerData paletteCapacity)
    (i : Fin d.blocks.length) :
    d.globalBlockReadout i (d.globalMarkerRow i) = (d.blocks.get i).markerRow := by
  simp [globalBlockReadout, globalMarkerRow, markerRegionReadout_markerRegionRow]

theorem globalBlockReadout_of_ne
    (d : MarkerBlockFPFCompilerData paletteCapacity)
    {i j : Fin d.blocks.length}
    (hij : i ≠ j) :
    d.globalBlockReadout j (d.globalMarkerRow i) = BoolSeq.zero := by
  simpa [globalBlockReadout, globalMarkerRow] using
    d.paletteLayout.noSplicing i j hij

theorem globalMarkerRow_ne
    (d : MarkerBlockFPFCompilerData paletteCapacity)
    {i j : Fin d.blocks.length}
    (hij : i ≠ j) :
    d.globalMarkerRow i ≠ d.globalMarkerRow j := by
  intro hEq
  have hRead :
      d.globalBlockReadout j (d.globalMarkerRow i) =
        d.globalBlockReadout j (d.globalMarkerRow j) := by
    simpa [hEq]
  rw [d.globalBlockReadout_of_ne hij, d.globalBlockReadout_globalMarkerRow] at hRead
  exact (d.blocks.get j).marker_nonzero hRead.symm

theorem paletteCode_injective
    (d : MarkerBlockFPFCompilerData paletteCapacity)
    {i j : Fin d.blocks.length}
    (hCode : (d.blocks.get i).paletteCode = (d.blocks.get j).paletteCode) :
    i = j :=
  d.paletteLayout.paletteCode_injective hCode

theorem compiled_endpointSwap
    (d : MarkerBlockFPFCompilerData paletteCapacity) :
    EndpointSwap d.compiledMap := by
  exact d.compiledDatum.endpointSwap

theorem compiled_fixedPointFree
    (d : MarkerBlockFPFCompilerData paletteCapacity) :
    FixedPointFree d.compiledMap := by
  exact d.compiledDatum.fixedPointFree

theorem compiled_sym_eq
    (d : MarkerBlockFPFCompilerData paletteCapacity) :
    Sym d.compiledMap =
      cast
        (congrArg (fun t => Subgroup (FinPerm t)) d.compiledArity_eq.symm)
        (markerBlockGroup d.core.symGroup d.blocks) := by
  calc
    Sym d.compiledMap = d.compiledGroup := d.compiledDatum.sym_eq
    _ = cast
          (congrArg (fun t => Subgroup (FinPerm t)) d.compiledArity_eq.symm)
          (markerBlockGroup d.core.symGroup d.blocks) :=
        d.compiledGroup_eq_markerBlockGroup

theorem compiled_sym_eq_topMarkers
    (d : MarkerBlockFPFCompilerData paletteCapacity)
    (hTop : ∀ b ∈ d.blocks, b.datum.symGroup = ⊤) :
    Sym d.compiledMap =
      cast
        (congrArg (fun t => Subgroup (FinPerm t)) d.compiledArity_eq.symm)
        (markerBlockTopGroup d.core.symGroup d.blocks) := by
  rw [d.compiled_sym_eq]
  simp [markerBlockGroup_eq_topGroup_of_forall_mem d.core.symGroup d.blocks hTop]

theorem toFPFRepresentable
    (d : MarkerBlockFPFCompilerData paletteCapacity) :
    FPFRepresentable d.compiledGroup := by
  exact ⟨d.compiledMap, d.compiledDatum.sym_eq, d.compiled_fixedPointFree⟩

end MarkerBlockFPFCompilerData

end PermGroupBoolean.Q2fpf

import PermGroupBoolean.Core
import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Basic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.CloneStorageCovariance

variable {n : ℕ}
variable {X Y Z ι : Type*}

/-- Explicit right action by ambient permutations on `Fin n`. -/
abbrev AmbientRightAction (n : ℕ) (α : Type*) :=
  α → Equiv.Perm (Fin n) → α

/-- Covariance of `label` on `source` for one fixed ambient permutation `σ`,
stated with explicit right-action functions on source and target types. -/
def CovariantOn
    (actX : AmbientRightAction n X)
    (actY : AmbientRightAction n Y)
    (source : Set X)
    (label : X → Y)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x, x ∈ source → label (actX x σ) = actY (label x) σ

/-- Naturality of a transport map `π : Y → X` on `source` for one fixed ambient
permutation `σ`, stated with explicit right-action functions. -/
def NaturalOn
    (actY : AmbientRightAction n Y)
    (actX : AmbientRightAction n X)
    (source : Set Y)
    (π : Y → X)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ y, y ∈ source → π (actY y σ) = actX (π y) σ

/-- Restrict covariance to a smaller source. -/
theorem CovariantOn.mono
    {actX : AmbientRightAction n X}
    {actY : AmbientRightAction n Y}
    {source source' : Set X}
    {label : X → Y}
    {σ : Equiv.Perm (Fin n)}
    (hCov : CovariantOn actX actY source label σ)
    (hSubset : source' ⊆ source) :
    CovariantOn actX actY source' label σ := by
  intro x hx
  exact hCov x (hSubset hx)

/-- Image descent for clone/copy storage covariance:
if `π` is natural on `sourceY`, `π` maps `sourceY` into `sourceX`, and
`a ∘ π` is covariant on `sourceY`, then `a` is covariant on `π '' sourceY`. -/
theorem covariantOn_image_of_comp
    {actY : AmbientRightAction n Y}
    {actX : AmbientRightAction n X}
    {actZ : AmbientRightAction n Z}
    {sourceY : Set Y}
    {sourceX : Set X}
    {π : Y → X}
    {a : X → Z}
    {σ : Equiv.Perm (Fin n)}
    (hNat : NaturalOn actY actX sourceY π σ)
    (hMaps : Set.MapsTo π sourceY sourceX)
    (hCovComp : CovariantOn actY actZ sourceY (fun y => a (π y)) σ) :
    CovariantOn actX actZ (π '' sourceY) a σ := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  have _ : π y ∈ sourceX := hMaps hy
  have hNatY : π (actY y σ) = actX (π y) σ := hNat y hy
  have hCovY : a (π (actY y σ)) = actZ (a (π y)) σ := hCovComp y hy
  simpa [hNatY] using hCovY

/-- Source-surjective descent for clone/copy storage covariance:
if `π` is natural on `sourceY`, maps `sourceY` into `sourceX`, is surjective
onto `sourceX`, and `a ∘ π` is covariant on `sourceY`, then `a` is covariant
on all of `sourceX`. -/
theorem covariantOn_of_sourceSurjOn
    {actY : AmbientRightAction n Y}
    {actX : AmbientRightAction n X}
    {actZ : AmbientRightAction n Z}
    {sourceY : Set Y}
    {sourceX : Set X}
    {π : Y → X}
    {a : X → Z}
    {σ : Equiv.Perm (Fin n)}
    (hNat : NaturalOn actY actX sourceY π σ)
    (hMaps : Set.MapsTo π sourceY sourceX)
    (hSurj : Set.SurjOn π sourceY sourceX)
    (hCovComp : CovariantOn actY actZ sourceY (fun y => a (π y)) σ) :
    CovariantOn actX actZ sourceX a σ := by
  have hImage : CovariantOn actX actZ (π '' sourceY) a σ :=
    covariantOn_image_of_comp hNat hMaps hCovComp
  have hImageSubset : π '' sourceY ⊆ sourceX := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hMaps hy
  have hEqImage : π '' sourceY = sourceX :=
    Set.Subset.antisymm hImageSubset hSurj
  intro x hx
  have hxImage : x ∈ π '' sourceY := by
    simpa [hEqImage] using hx
  exact hImage x hxImage

/-- Finite intersection of indexed source sets over a `Finset` bank. -/
def finiteSourceInter (bank : Finset ι) (source : ι → Set X) : Set X :=
  {x | ∀ i, i ∈ bank → x ∈ source i}

@[simp] theorem mem_finiteSourceInter
    {bank : Finset ι} {source : ι → Set X} {x : X} :
    x ∈ finiteSourceInter bank source ↔ ∀ i, i ∈ bank → x ∈ source i := Iff.rfl

/-- Finite-bank adapter to intersection sources:
given a nonempty finite bank of clone maps with per-item naturality,
source mapping, source surjectivity, and covariance of copied labels, obtain
covariance of `a` on the finite intersection of target sources. -/
theorem covariantOn_finiteSourceInter_of_forall_sourceSurjOn
    {actY : AmbientRightAction n Y}
    {actX : AmbientRightAction n X}
    {actZ : AmbientRightAction n Z}
    {bank : Finset ι}
    {sourceY : ι → Set Y}
    {sourceX : ι → Set X}
    {π : ι → Y → X}
    {a : X → Z}
    {σ : Equiv.Perm (Fin n)}
    (hBank : bank.Nonempty)
    (hNat : ∀ i, i ∈ bank → NaturalOn actY actX (sourceY i) (π i) σ)
    (hMaps : ∀ i, i ∈ bank → Set.MapsTo (π i) (sourceY i) (sourceX i))
    (hSurj : ∀ i, i ∈ bank → Set.SurjOn (π i) (sourceY i) (sourceX i))
    (hCovComp : ∀ i, i ∈ bank →
      CovariantOn actY actZ (sourceY i) (fun y => a (π i y)) σ) :
    CovariantOn actX actZ (finiteSourceInter bank sourceX) a σ := by
  rcases hBank with ⟨i0, hi0⟩
  have hCov0 : CovariantOn actX actZ (sourceX i0) a σ :=
    covariantOn_of_sourceSurjOn (hNat i0 hi0) (hMaps i0 hi0) (hSurj i0 hi0) (hCovComp i0 hi0)
  refine hCov0.mono ?_
  intro x hx
  exact hx i0 hi0

/-- `BoolSeq.rightAct` packaged as an explicit ambient right-action function. -/
abbrev boolSeqRightAction (n : ℕ) : AmbientRightAction n (BoolSeq n) :=
  BoolSeq.rightAct

/-- BoolSeq-specialized covariance predicate for one ambient permutation. -/
abbrev BoolSeqCovariantOn {n : ℕ}
    (source : Set (BoolSeq n))
    (label : BoolSeq n → BoolSeq n)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  CovariantOn (actX := boolSeqRightAction n) (actY := boolSeqRightAction n) source label σ

/-- BoolSeq-specialized naturality predicate for one ambient permutation. -/
abbrev BoolSeqNaturalOn {n : ℕ}
    (source : Set (BoolSeq n))
    (π : BoolSeq n → BoolSeq n)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  NaturalOn (actY := boolSeqRightAction n) (actX := boolSeqRightAction n) source π σ

/-- BoolSeq specialization of finite source intersections. -/
abbrev boolSeqFiniteSourceInter {n : ℕ} {ι : Type*}
    (bank : Finset ι) (source : ι → Set (BoolSeq n)) : Set (BoolSeq n) :=
  finiteSourceInter bank source

/-- BoolSeq/rightAct image descent adapter. -/
theorem boolSeq_covariantOn_image_of_comp
    {n : ℕ}
    {sourceY sourceX : Set (BoolSeq n)}
    {π a : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hNat : BoolSeqNaturalOn sourceY π σ)
    (hMaps : Set.MapsTo π sourceY sourceX)
    (hCovComp : BoolSeqCovariantOn sourceY (fun y => a (π y)) σ) :
    BoolSeqCovariantOn (π '' sourceY) a σ := by
  simpa [BoolSeqNaturalOn, BoolSeqCovariantOn, boolSeqRightAction] using
    (covariantOn_image_of_comp
      (n := n)
      (actY := boolSeqRightAction n)
      (actX := boolSeqRightAction n)
      (actZ := boolSeqRightAction n)
      (sourceY := sourceY)
      (sourceX := sourceX)
      (π := π)
      (a := a)
      (σ := σ)
      hNat hMaps hCovComp)

/-- BoolSeq/rightAct source-surjective descent adapter. -/
theorem boolSeq_covariantOn_of_sourceSurjOn
    {n : ℕ}
    {sourceY sourceX : Set (BoolSeq n)}
    {π a : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hNat : BoolSeqNaturalOn sourceY π σ)
    (hMaps : Set.MapsTo π sourceY sourceX)
    (hSurj : Set.SurjOn π sourceY sourceX)
    (hCovComp : BoolSeqCovariantOn sourceY (fun y => a (π y)) σ) :
    BoolSeqCovariantOn sourceX a σ := by
  simpa [BoolSeqNaturalOn, BoolSeqCovariantOn, boolSeqRightAction] using
    (covariantOn_of_sourceSurjOn
      (n := n)
      (actY := boolSeqRightAction n)
      (actX := boolSeqRightAction n)
      (actZ := boolSeqRightAction n)
      (sourceY := sourceY)
      (sourceX := sourceX)
      (π := π)
      (a := a)
      (σ := σ)
      hNat hMaps hSurj hCovComp)

/-- BoolSeq/rightAct finite-intersection adapter. -/
theorem boolSeq_covariantOn_finiteSourceInter_of_forall_sourceSurjOn
    {n : ℕ}
    {ι : Type*}
    {bank : Finset ι}
    {sourceY sourceX : ι → Set (BoolSeq n)}
    {π : ι → BoolSeq n → BoolSeq n}
    {a : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hBank : bank.Nonempty)
    (hNat : ∀ i, i ∈ bank → BoolSeqNaturalOn (sourceY i) (π i) σ)
    (hMaps : ∀ i, i ∈ bank → Set.MapsTo (π i) (sourceY i) (sourceX i))
    (hSurj : ∀ i, i ∈ bank → Set.SurjOn (π i) (sourceY i) (sourceX i))
    (hCovComp : ∀ i, i ∈ bank →
      BoolSeqCovariantOn (sourceY i) (fun y => a (π i y)) σ) :
    BoolSeqCovariantOn (boolSeqFiniteSourceInter bank sourceX) a σ := by
  simpa [BoolSeqNaturalOn, BoolSeqCovariantOn, boolSeqFiniteSourceInter, boolSeqRightAction] using
    (covariantOn_finiteSourceInter_of_forall_sourceSurjOn
      (n := n)
      (actY := boolSeqRightAction n)
      (actX := boolSeqRightAction n)
      (actZ := boolSeqRightAction n)
      (bank := bank)
      (sourceY := sourceY)
      (sourceX := sourceX)
      (π := π)
      (a := a)
      (σ := σ)
      hBank hNat hMaps hSurj hCovComp)

end PermGroupBoolean.Q2fpf.CloneStorageCovariance

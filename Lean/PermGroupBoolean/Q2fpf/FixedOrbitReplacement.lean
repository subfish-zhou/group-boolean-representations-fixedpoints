import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import Mathlib.Data.Fintype.Pi

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- A target map is *ground-natural* when it commutes with every ground
permutation. -/
def GroundNaturalTarget (t : BoolSeq n → BoolSeq n) : Prop :=
  ∀ x : BoolSeq n, ∀ σ : Equiv.Perm (Fin n),
    t (x.rightAct σ) = (t x).rightAct σ

theorem isGMap_of_groundNaturalTarget
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hNat : GroundNaturalTarget t) :
    IsGMap G t := by
  intro σ hσ x
  exact hNat x σ

theorem groundNaturalTarget_zero :
    GroundNaturalTarget (fun _ : BoolSeq n => (BoolSeq.zero : BoolSeq n)) := by
  intro x σ
  simp

theorem groundNaturalTarget_one :
    GroundNaturalTarget (fun _ : BoolSeq n => (BoolSeq.one : BoolSeq n)) := by
  intro x σ
  simp

theorem groundNaturalTarget_complement :
    GroundNaturalTarget (fun x : BoolSeq n => x.complement) := by
  intro x σ
  exact complement_rightAct x σ

/-- Unified fixed-orbit replacement:
replace values on `O` using target map `t`, keep the original map outside `O`. -/
noncomputable def replaceFixedOrbitWithTarget
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (t : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ O then t x else f x

/-- Replace the fixed orbit `O` by `0^n` and keep the original map outside `O`. -/
noncomputable def replaceFixedOrbitZero
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n :=
  replaceFixedOrbitWithTarget f O (fun _ => BoolSeq.zero)

/-- Replace the fixed orbit `O` by `1^n` and keep the original map outside `O`. -/
noncomputable def replaceFixedOrbitOne
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n :=
  replaceFixedOrbitWithTarget f O (fun _ => BoolSeq.one)

/-- Backward-compatible complement replacement wrapper. -/
noncomputable def replaceFixedOrbit
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n :=
  replaceFixedOrbitWithTarget f O BoolSeq.complement

/-- Unified outside-source collision locus for replacement target `t`. -/
def originalCollisionLocus
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (t : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∉ O ∧ f x = t x}

/-- Outside-source collision locus for complement replacement. -/
def originalComplementCollisionLocus
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n)) : Set (BoolSeq n) :=
  originalCollisionLocus f O BoolSeq.complement

@[simp] theorem mem_originalCollisionLocus
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {t : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ originalCollisionLocus f O t ↔ x ∉ O ∧ f x = t x := Iff.rfl

@[simp] theorem mem_originalComplementCollisionLocus
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n} :
    x ∈ originalComplementCollisionLocus f O ↔ x ∉ O ∧ f x = x.complement := Iff.rfl

@[simp] theorem replaceFixedOrbitWithTarget_of_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {t : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ O) :
    replaceFixedOrbitWithTarget f O t x = t x := by
  classical
  simp [replaceFixedOrbitWithTarget, hx]

@[simp] theorem replaceFixedOrbitWithTarget_of_not_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {t : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∉ O) :
    replaceFixedOrbitWithTarget f O t x = f x := by
  classical
  simp [replaceFixedOrbitWithTarget, hx]

@[simp] theorem replaceFixedOrbitZero_of_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ O) :
    replaceFixedOrbitZero f O x = BoolSeq.zero := by
  simp [replaceFixedOrbitZero, replaceFixedOrbitWithTarget_of_mem, hx]

@[simp] theorem replaceFixedOrbitZero_of_not_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∉ O) :
    replaceFixedOrbitZero f O x = f x := by
  simp [replaceFixedOrbitZero, replaceFixedOrbitWithTarget_of_not_mem, hx]

@[simp] theorem replaceFixedOrbitOne_of_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ O) :
    replaceFixedOrbitOne f O x = BoolSeq.one := by
  simp [replaceFixedOrbitOne, replaceFixedOrbitWithTarget_of_mem, hx]

@[simp] theorem replaceFixedOrbitOne_of_not_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∉ O) :
    replaceFixedOrbitOne f O x = f x := by
  simp [replaceFixedOrbitOne, replaceFixedOrbitWithTarget_of_not_mem, hx]

@[simp] theorem replaceFixedOrbit_of_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ O) :
    replaceFixedOrbit f O x = x.complement := by
  simpa [replaceFixedOrbit] using
    (replaceFixedOrbitWithTarget_of_mem
      (f := f) (O := O) (t := BoolSeq.complement) hx)

@[simp] theorem replaceFixedOrbit_of_not_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∉ O) :
    replaceFixedOrbit f O x = f x := by
  simpa [replaceFixedOrbit] using
    (replaceFixedOrbitWithTarget_of_not_mem
      (f := f) (O := O) (t := BoolSeq.complement) hx)

theorem mem_of_rightAct_mem_of_invariant
    {G : Subgroup (Equiv.Perm (Fin n))} {O : Set (BoolSeq n)}
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) {x : BoolSeq n}
    (hxσ : x.rightAct σ ∈ O) :
    x ∈ O := by
  have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
  have hback : (x.rightAct σ).rightAct σ⁻¹ ∈ O :=
    hOinv (x.rightAct σ) hxσ σ⁻¹ hσinv
  simpa [← BoolSeq.rightAct_mul] using hback

theorem mem_iff_rightAct_mem_of_invariant
    {G : Subgroup (Equiv.Perm (Fin n))} {O : Set (BoolSeq n)}
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (x : BoolSeq n) :
    x ∈ O ↔ x.rightAct σ ∈ O := by
  constructor
  · intro hx
    exact hOinv x hx σ hσ
  · intro hxσ
    exact mem_of_rightAct_mem_of_invariant hOinv hσ hxσ

/-- Unified replacement is `G`-equivariant when source and target are both
`G`-equivariant and `O` is `G`-invariant. -/
theorem replaceFixedOrbitWithTarget_G_equivariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hTarget : IsGMap G t)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O) :
    IsGMap G (replaceFixedOrbitWithTarget f O t) := by
  intro σ hσ x
  by_cases hx : x ∈ O
  · have hxσ : x.rightAct σ ∈ O := hOinv x hx σ hσ
    rw [replaceFixedOrbitWithTarget_of_mem hxσ, replaceFixedOrbitWithTarget_of_mem hx]
    exact hTarget σ hσ x
  · have hxσ : x.rightAct σ ∉ O := by
      intro hxσ
      exact hx (mem_of_rightAct_mem_of_invariant hOinv hσ hxσ)
    rw [replaceFixedOrbitWithTarget_of_not_mem hxσ, replaceFixedOrbitWithTarget_of_not_mem hx]
    exact hGmap σ hσ x

theorem replaceFixedOrbitWithTarget_G_equivariant_of_groundNatural
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hNat : GroundNaturalTarget t) :
    IsGMap G (replaceFixedOrbitWithTarget f O t) := by
  exact replaceFixedOrbitWithTarget_G_equivariant hGmap
    (isGMap_of_groundNaturalTarget hNat) hOinv

/-- Complement replacement remains `G`-equivariant as soon as the original map
is and `O` is `G`-invariant. -/
theorem replaceFixedOrbit_G_equivariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O) :
    IsGMap G (replaceFixedOrbit f O) := by
  simpa [replaceFixedOrbit] using
    (replaceFixedOrbitWithTarget_G_equivariant_of_groundNatural
      (f := f) (O := O) (t := BoolSeq.complement)
      hGmap hOinv groundNaturalTarget_complement)

theorem replaceFixedOrbitZero_G_equivariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O) :
    IsGMap G (replaceFixedOrbitZero f O) := by
  simpa [replaceFixedOrbitZero] using
    (replaceFixedOrbitWithTarget_G_equivariant_of_groundNatural
      (f := f) (O := O) (t := fun _ => (BoolSeq.zero : BoolSeq n))
      hGmap hOinv groundNaturalTarget_zero)

theorem replaceFixedOrbitOne_G_equivariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hGmap : IsGMap G f)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O) :
    IsGMap G (replaceFixedOrbitOne f O) := by
  simpa [replaceFixedOrbitOne] using
    (replaceFixedOrbitWithTarget_G_equivariant_of_groundNatural
      (f := f) (O := O) (t := fun _ => (BoolSeq.one : BoolSeq n))
      hGmap hOinv groundNaturalTarget_one)

/-- On the replaced orbit there are no fixed points when the target value is
different from the source point. -/
theorem replaceFixedOrbitWithTarget_ne_self_of_mem
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hTargetNe : ∀ x ∈ O, t x ≠ x)
    {x : BoolSeq n} (hx : x ∈ O) :
    replaceFixedOrbitWithTarget f O t x ≠ x := by
  rw [replaceFixedOrbitWithTarget_of_mem hx]
  exact hTargetNe x hx

/-- Outside the replaced orbit the unified replacement agrees with the original
source map. -/
theorem replaceFixedOrbitWithTarget_eq_original_of_not_mem
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∉ O) :
    replaceFixedOrbitWithTarget f O t x = f x :=
  replaceFixedOrbitWithTarget_of_not_mem hx

/-- If the target avoids fixed points on `O` and the source map avoids fixed
points outside `O`, then the unified replacement is fixed-point-free. -/
theorem replaceFixedOrbitWithTarget_fixedPointFree
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hTargetNe : ∀ x ∈ O, t x ≠ x)
    (hOutside : ∀ x, x ∉ O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbitWithTarget f O t) := by
  intro x
  by_cases hx : x ∈ O
  · exact replaceFixedOrbitWithTarget_ne_self_of_mem hTargetNe hx
  · rw [replaceFixedOrbitWithTarget_eq_original_of_not_mem hx]
    exact hOutside x hx

theorem replaceFixedOrbitZero_ne_self_of_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ O) (hx0 : x ≠ BoolSeq.zero) :
    replaceFixedOrbitZero f O x ≠ x := by
  rw [replaceFixedOrbitZero_of_mem hx]
  exact fun h => hx0 h.symm

theorem replaceFixedOrbitOne_ne_self_of_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ O) (hx1 : x ≠ BoolSeq.one) :
    replaceFixedOrbitOne f O x ≠ x := by
  rw [replaceFixedOrbitOne_of_mem hx]
  exact fun h => hx1 h.symm

theorem replaceFixedOrbitZero_fixedPointFree
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hOnonzero : ∀ x ∈ O, x ≠ BoolSeq.zero)
    (hOutside : ∀ x, x ∉ O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbitZero f O) := by
  refine replaceFixedOrbitWithTarget_fixedPointFree
    (f := f) (O := O) (t := fun _ => (BoolSeq.zero : BoolSeq n)) ?_ hOutside
  intro x hx
  exact fun hEq => hOnonzero x hx hEq.symm

theorem replaceFixedOrbitOne_fixedPointFree
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hOnone : ∀ x ∈ O, x ≠ BoolSeq.one)
    (hOutside : ∀ x, x ∉ O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbitOne f O) := by
  refine replaceFixedOrbitWithTarget_fixedPointFree
    (f := f) (O := O) (t := fun _ => (BoolSeq.one : BoolSeq n)) ?_ hOutside
  intro x hx
  exact fun hEq => hOnone x hx hEq.symm

/-- On the complement-replaced orbit there are no fixed points, provided `n ≥ 1`. -/
theorem replaceFixedOrbit_ne_self_of_mem [NeZero n]
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ O) :
    replaceFixedOrbit f O x ≠ x := by
  refine replaceFixedOrbitWithTarget_ne_self_of_mem
    (f := f) (O := O) (t := BoolSeq.complement) ?_ hx
  intro y hy
  exact complement_ne_self y

/-- Outside the replaced orbit the new map agrees pointwise with the original. -/
theorem replaceFixedOrbit_eq_original_of_not_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∉ O) :
    replaceFixedOrbit f O x = f x :=
  replaceFixedOrbit_of_not_mem hx

/-- If the original map has no fixed points outside `O`, then complement
replacement is globally fixed-point-free. -/
theorem replaceFixedOrbit_fixedPointFree [NeZero n]
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hOutside : ∀ x, x ∉ O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbit f O) := by
  refine replaceFixedOrbitWithTarget_fixedPointFree
    (f := f) (O := O) (t := BoolSeq.complement) ?_ hOutside
  intro x hx
  exact complement_ne_self x

/-- Every `G`-invariant source set is stabilized setwise by `G` in the existing
`relationStabilizer` API. -/
theorem le_relationStabilizer_of_invariant
    {G : Subgroup (Equiv.Perm (Fin n))} {O : Set (BoolSeq n)}
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O) :
    G ≤ relationStabilizer O := by
  intro σ hσ x
  exact mem_iff_rightAct_mem_of_invariant hOinv hσ x

/-- On the finite Boolean carrier, forward preservation of `O` by a permutation
already implies full setwise stabilization. The reverse direction is recovered
from finiteness plus injectivity of `rightAct σ`. -/
theorem mem_relationStabilizer_of_forward_invariant_finite
    {O : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hForward : ∀ x ∈ O, x.rightAct σ ∈ O) :
    σ ∈ relationStabilizer O := by
  classical
  have hs : O.Finite := Set.finite_univ.subset (by intro x hx; simp)
  let s : Finset (BoolSeq n) := hs.toFinset
  let g : BoolSeq n → BoolSeq n := fun x => x.rightAct σ
  have hgInj : Function.Injective g := by
    intro x y hxy
    have hback := congrArg (fun z => z.rightAct σ⁻¹) hxy
    simpa [g, ← BoolSeq.rightAct_mul] using hback
  have hImageSubset : s.image g ⊆ s := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hs.mem_toFinset.mpr (hForward x (hs.mem_toFinset.mp hx))
  have hImageEq : s = s.image g := by
    exact Finset.eq_of_superset_of_card_ge hImageSubset
      (le_of_eq (Finset.card_image_of_injective s hgInj).symm)
  intro x
  constructor
  · intro hx
    exact hForward x hx
  · intro hxσ
    have hxσFinset : x.rightAct σ ∈ s := hs.mem_toFinset.mpr hxσ
    have hxσImage : x.rightAct σ ∈ s.image g := by
      rw [← hImageEq]
      exact hxσFinset
    rcases Finset.mem_image.mp hxσImage with ⟨y, hy, hyEq⟩
    have hyx : y = x := hgInj (by simpa [g] using hyEq)
    exact hs.mem_toFinset.mp (by simpa [s, hyx] using hy)

/-- Ground permutations preserve rank `|λ(x)|`. -/
theorem lambda_card_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).lambda.card = x.lambda.card := by
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

/-- A replacement symmetry that sends `o ∈ O` outside `O` forces the original
value at the migrated source to equal the transported target value. -/
theorem original_value_eq_migrated_target_of_mem_Sym_replaceFixedOrbitWithTarget
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbitWithTarget f O t))
    {o : BoolSeq n} (ho : o ∈ O) (hmove : o.rightAct σ ∉ O) :
    f (o.rightAct σ) = (t o).rightAct σ := by
  have hEq := hσ o
  rw [replaceFixedOrbitWithTarget_of_not_mem hmove, replaceFixedOrbitWithTarget_of_mem ho] at hEq
  exact hEq

/-- Target naturality converts migrated replacement values into collision
membership in the unified outside-source collision locus. -/
theorem mem_originalCollisionLocus_of_mem_Sym_replaceFixedOrbitWithTarget
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hNat : GroundNaturalTarget t)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbitWithTarget f O t))
    {o : BoolSeq n} (ho : o ∈ O) (hmove : o.rightAct σ ∉ O) :
    o.rightAct σ ∈ originalCollisionLocus f O t := by
  refine ⟨hmove, ?_⟩
  calc
    f (o.rightAct σ) = (t o).rightAct σ :=
      original_value_eq_migrated_target_of_mem_Sym_replaceFixedOrbitWithTarget hσ ho hmove
    _ = t (o.rightAct σ) := (hNat o σ).symm

/-- If a unified replacement symmetry fails to preserve `O` forward, then some
moved orbit point lands in the corresponding collision locus. -/
theorem exists_collision_of_mem_Sym_replaceFixedOrbitWithTarget_of_not_preserves_source
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hNat : GroundNaturalTarget t)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbitWithTarget f O t))
    (hNotPres : ¬ ∀ x ∈ O, x.rightAct σ ∈ O) :
    ∃ o : BoolSeq n, o ∈ O ∧ o.rightAct σ ∈ originalCollisionLocus f O t := by
  push_neg at hNotPres
  rcases hNotPres with ⟨o, ho, hmove⟩
  exact ⟨o, ho,
    mem_originalCollisionLocus_of_mem_Sym_replaceFixedOrbitWithTarget hNat hσ ho hmove⟩

/-- A replacement symmetry that sends `o ∈ O` outside `O` forces the original
value at the migrated source to equal the transported complement value. -/
theorem original_value_eq_migrated_complement_of_mem_Sym_replaceFixedOrbit
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbit f O))
    {o : BoolSeq n} (ho : o ∈ O) (hmove : o.rightAct σ ∉ O) :
    f (o.rightAct σ) = (o.complement).rightAct σ := by
  simpa [replaceFixedOrbit] using
    (original_value_eq_migrated_target_of_mem_Sym_replaceFixedOrbitWithTarget
      (f := f) (O := O) (t := BoolSeq.complement) hσ ho hmove)

/-- Hence any such migrated source lands in the explicit original-complement
collision locus. -/
theorem mem_originalComplementCollisionLocus_of_mem_Sym_replaceFixedOrbit
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbit f O))
    {o : BoolSeq n} (ho : o ∈ O) (hmove : o.rightAct σ ∉ O) :
    o.rightAct σ ∈ originalComplementCollisionLocus f O := by
  simpa [replaceFixedOrbit, originalComplementCollisionLocus] using
    (mem_originalCollisionLocus_of_mem_Sym_replaceFixedOrbitWithTarget
      (f := f) (O := O) (t := BoolSeq.complement)
      groundNaturalTarget_complement hσ ho hmove)

/-- A reusable migration form: if a replacement symmetry fails to preserve `O`
forward, then some moved orbit point lands in the collision locus. -/
theorem exists_collision_of_mem_Sym_replaceFixedOrbit_of_not_preserves_source
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbit f O))
    (hNotPres : ¬ ∀ x ∈ O, x.rightAct σ ∈ O) :
    ∃ o : BoolSeq n, o ∈ O ∧
      o.rightAct σ ∈ originalComplementCollisionLocus f O := by
  simpa [replaceFixedOrbit, originalComplementCollisionLocus] using
    (exists_collision_of_mem_Sym_replaceFixedOrbitWithTarget_of_not_preserves_source
      (f := f) (O := O) (t := BoolSeq.complement)
      groundNaturalTarget_complement hσ hNotPres)

/-- If a unified replacement symmetry setwise stabilizes `O` and `f` is the
identity on `O`, then that permutation was already an original symmetry. -/
theorem mem_Sym_of_mem_Sym_replaceFixedOrbitWithTarget_of_mem_relationStabilizer
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hIdOnO : ∀ x ∈ O, f x = x)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbitWithTarget f O t))
    (hσO : σ ∈ relationStabilizer O) :
    σ ∈ Sym f := by
  intro x
  by_cases hx : x ∈ O
  · have hxσ : x.rightAct σ ∈ O := (hσO x).1 hx
    rw [hIdOnO (x.rightAct σ) hxσ, hIdOnO x hx]
  · have hxσ : x.rightAct σ ∉ O := by
      intro hxσ
      exact hx ((hσO x).2 hxσ)
    have hEq := hσ x
    rw [replaceFixedOrbitWithTarget_of_not_mem hxσ, replaceFixedOrbitWithTarget_of_not_mem hx] at hEq
    exact hEq

/-- If a replacement symmetry setwise stabilizes `O` and `f` is the identity on
`O`, then that permutation was already an original symmetry. -/
theorem mem_Sym_of_mem_Sym_replaceFixedOrbit_of_mem_relationStabilizer
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hIdOnO : ∀ x ∈ O, f x = x)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbit f O))
    (hσO : σ ∈ relationStabilizer O) :
    σ ∈ Sym f := by
  simpa [replaceFixedOrbit] using
    (mem_Sym_of_mem_Sym_replaceFixedOrbitWithTarget_of_mem_relationStabilizer
      (f := f) (O := O) (t := BoolSeq.complement) hIdOnO hσ hσO)

/-- Therefore a genuinely new unified replacement symmetry cannot setwise
stabilize the replaced orbit. -/
theorem not_mem_relationStabilizer_of_mem_Sym_replaceFixedOrbitWithTarget_of_not_mem_Sym
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hIdOnO : ∀ x ∈ O, f x = x)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbitWithTarget f O t))
    (hNotOrig : σ ∉ Sym f) :
    σ ∉ relationStabilizer O := by
  intro hσO
  exact hNotOrig
    (mem_Sym_of_mem_Sym_replaceFixedOrbitWithTarget_of_mem_relationStabilizer
      hIdOnO hσ hσO)

/-- Therefore a genuinely new replacement symmetry cannot setwise stabilize the
replaced orbit. -/
theorem not_mem_relationStabilizer_of_mem_Sym_replaceFixedOrbit_of_not_mem_Sym
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hIdOnO : ∀ x ∈ O, f x = x)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbit f O))
    (hNotOrig : σ ∉ Sym f) :
    σ ∉ relationStabilizer O := by
  simpa [replaceFixedOrbit] using
    (not_mem_relationStabilizer_of_mem_Sym_replaceFixedOrbitWithTarget_of_not_mem_Sym
      (f := f) (O := O) (t := BoolSeq.complement) hIdOnO hσ hNotOrig)

/-- A genuinely new symmetry of the unified replacement must move some point of
`O` outside `O`, and that moved source lands in the corresponding collision
locus. -/
theorem exists_collision_of_mem_Sym_replaceFixedOrbitWithTarget_of_not_mem_Sym
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hNat : GroundNaturalTarget t)
    (hIdOnO : ∀ x ∈ O, f x = x)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbitWithTarget f O t))
    (hNotOrig : σ ∉ Sym f) :
    ∃ o : BoolSeq n, o ∈ O ∧
      o.rightAct σ ∈ originalCollisionLocus f O t := by
  have hNotStab : σ ∉ relationStabilizer O :=
    not_mem_relationStabilizer_of_mem_Sym_replaceFixedOrbitWithTarget_of_not_mem_Sym
      hIdOnO hσ hNotOrig
  have hNotForward : ¬ ∀ x ∈ O, x.rightAct σ ∈ O := by
    intro hForward
    exact hNotStab (mem_relationStabilizer_of_forward_invariant_finite hForward)
  exact exists_collision_of_mem_Sym_replaceFixedOrbitWithTarget_of_not_preserves_source
    hNat hσ hNotForward

/-- A genuinely new symmetry of the replacement cannot merely fail the original
symmetry test abstractly: the same `σ` must move some point of `O` outside `O`,
and that moved source lands in the explicit collision locus. -/
theorem exists_collision_of_mem_Sym_replaceFixedOrbit_of_not_mem_Sym
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hIdOnO : ∀ x ∈ O, f x = x)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (replaceFixedOrbit f O))
    (hNotOrig : σ ∉ Sym f) :
    ∃ o : BoolSeq n, o ∈ O ∧
      o.rightAct σ ∈ originalComplementCollisionLocus f O := by
  simpa [replaceFixedOrbit, originalComplementCollisionLocus] using
    (exists_collision_of_mem_Sym_replaceFixedOrbitWithTarget_of_not_mem_Sym
      (f := f) (O := O) (t := BoolSeq.complement)
      groundNaturalTarget_complement hIdOnO hσ hNotOrig)

/-- Rank-isolated collision avoidance forces exact symmetry recovery for the
unified fixed-orbit replacement. -/
theorem Sym_replaceFixedOrbitWithTarget_eq_of_rank_isolated_collision
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f t : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hNat : GroundNaturalTarget t)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hIdOnO : ∀ x ∈ O, f x = x)
    (hSymf : Sym f = G)
    (hRankIso :
      ∀ y ∈ originalCollisionLocus f O t, ∀ o ∈ O,
        y.lambda.card ≠ o.lambda.card) :
    Sym (replaceFixedOrbitWithTarget f O t) = G := by
  apply le_antisymm
  · intro σ hσRep
    by_cases hOrig : σ ∈ Sym f
    · simpa [hSymf] using hOrig
    · rcases exists_collision_of_mem_Sym_replaceFixedOrbitWithTarget_of_not_mem_Sym
        (f := f) (O := O) (t := t) hNat hIdOnO hσRep hOrig with
          ⟨o, ho, hColl⟩
      exact False.elim
        ((hRankIso (o.rightAct σ) hColl o ho) (lambda_card_rightAct o σ))
  · have hGmapf : IsGMap G f := by
      intro σ hσ x
      have hσf : σ ∈ Sym f := by simpa [hSymf] using hσ
      exact hσf x
    exact IsGMap.le_Sym
      (replaceFixedOrbitWithTarget_G_equivariant_of_groundNatural
        (f := f) (O := O) (t := t) hGmapf hOinv hNat)

/-- Complement wrapper of rank-isolated safe exchange. -/
theorem Sym_replaceFixedOrbit_eq_of_rank_isolated_collision
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hIdOnO : ∀ x ∈ O, f x = x)
    (hSymf : Sym f = G)
    (hRankIso :
      ∀ y ∈ originalComplementCollisionLocus f O, ∀ o ∈ O,
        y.lambda.card ≠ o.lambda.card) :
    Sym (replaceFixedOrbit f O) = G := by
  simpa [replaceFixedOrbit, originalComplementCollisionLocus] using
    (Sym_replaceFixedOrbitWithTarget_eq_of_rank_isolated_collision
      (f := f) (O := O) (t := BoolSeq.complement)
      groundNaturalTarget_complement hOinv hIdOnO hSymf hRankIso)

/-- If an ambient subgroup `K` acts by replacement symmetries and the only
ambient permutations that remain original symmetries are those in `G`, then the
ambient setwise stabilizer of `O` is exactly `G`. -/
theorem inf_relationStabilizer_eq_G_of_original_symmetry_control
    {G K : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hIdOnO : ∀ x ∈ O, f x = x)
    (hGK : G ≤ K)
    (hKsym : K ≤ Sym (replaceFixedOrbit f O))
    (hOrigLe : K ⊓ Sym f ≤ G) :
    K ⊓ relationStabilizer O = G := by
  apply le_antisymm
  · intro σ hσ
    have hσK : σ ∈ K := hσ.1
    have hσO : σ ∈ relationStabilizer O := hσ.2
    have hσRep : σ ∈ Sym (replaceFixedOrbit f O) := hKsym hσK
    have hσOrig : σ ∈ Sym f :=
      mem_Sym_of_mem_Sym_replaceFixedOrbit_of_mem_relationStabilizer hIdOnO hσRep hσO
    exact hOrigLe ⟨hσK, hσOrig⟩
  · intro σ hσG
    refine ⟨hGK hσG, ?_⟩
    exact le_relationStabilizer_of_invariant hOinv hσG

/-- Collision avoidance forces every ambient replacement symmetry to preserve
`O` setwise. -/
theorem le_relationStabilizer_of_collision_avoidance
    {K : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hKsym : K ≤ Sym (replaceFixedOrbit f O))
    (hAvoid :
      ∀ σ ∈ K, ∀ o ∈ O, o.rightAct σ ∉ originalComplementCollisionLocus f O) :
    K ≤ relationStabilizer O := by
  intro σ hσK x
  constructor
  · intro hx
    by_contra hxσ
    have hσRep : σ ∈ Sym (replaceFixedOrbit f O) := hKsym hσK
    exact hAvoid σ hσK x hx
      (mem_originalComplementCollisionLocus_of_mem_Sym_replaceFixedOrbit hσRep hx hxσ)
  · intro hxσ
    by_contra hx
    have hσinvK : σ⁻¹ ∈ K := K.inv_mem hσK
    have hσinvRep : σ⁻¹ ∈ Sym (replaceFixedOrbit f O) := hKsym hσinvK
    have hmove : (x.rightAct σ).rightAct σ⁻¹ ∉ O := by
      simpa [← BoolSeq.rightAct_mul] using hx
    exact hAvoid σ⁻¹ hσinvK (x.rightAct σ) hxσ
      (mem_originalComplementCollisionLocus_of_mem_Sym_replaceFixedOrbit
        hσinvRep hxσ hmove)

/-- Under the same original-symmetry control, global collision avoidance rules
out all genuinely new ambient replacement symmetries, so the whole ambient
replacement symmetry group collapses to `G`. -/
theorem eq_G_of_collision_avoidance
    {G K : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hIdOnO : ∀ x ∈ O, f x = x)
    (hGK : G ≤ K)
    (hKsym : K ≤ Sym (replaceFixedOrbit f O))
    (hOrigLe : K ⊓ Sym f ≤ G)
    (hAvoid :
      ∀ σ ∈ K, ∀ o ∈ O, o.rightAct σ ∉ originalComplementCollisionLocus f O) :
    K = G := by
  apply le_antisymm
  · intro σ hσK
    have hKstab : K ≤ relationStabilizer O :=
      le_relationStabilizer_of_collision_avoidance hKsym hAvoid
    have hσInf : σ ∈ K ⊓ relationStabilizer O := ⟨hσK, hKstab hσK⟩
    rw [inf_relationStabilizer_eq_G_of_original_symmetry_control
      hOinv hIdOnO hGK hKsym hOrigLe] at hσInf
    exact hσInf
  · exact hGK

/-- The union of a finite family of fixed-orbit replacement source sets. -/
def fixedOrbitBatchSource {k : ℕ}
    (O : Fin k → Set (BoolSeq n)) : Set (BoolSeq n) :=
  {x | ∃ i : Fin k, x ∈ O i}

/-- A finite family of replacement source sets is channel-disjoint when no
point belongs to two different channels. -/
def FixedOrbitBatchPairwiseDisjoint {k : ℕ}
    (O : Fin k → Set (BoolSeq n)) : Prop :=
  ∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (O i) (O j)

/-- The channel-specific outside-source collision locus for a finite batch
replacement family. -/
def fixedOrbitBatchOriginalCollisionLocus {k : ℕ}
    (f : BoolSeq n → BoolSeq n)
    (O : Fin k → Set (BoolSeq n))
    (t : Fin k → BoolSeq n → BoolSeq n) (i : Fin k) :
    Set (BoolSeq n) :=
  {x | x ∉ fixedOrbitBatchSource O ∧ f x = t i x}

/-- Literal rank isolation between a channel and its own original collision
locus. This is the batch analogue of the single-source rank hypothesis. -/
def FixedOrbitBatchCollisionRankIsolated {k : ℕ}
    (f : BoolSeq n → BoolSeq n)
    (O : Fin k → Set (BoolSeq n))
    (t : Fin k → BoolSeq n → BoolSeq n) : Prop :=
  ∀ i : Fin k, ∀ y ∈ fixedOrbitBatchOriginalCollisionLocus f O t i,
    ∀ o ∈ O i, y.lambda.card ≠ o.lambda.card

/-- Literal rank separation between different source channels, preventing one
channel from being transported into another. -/
def FixedOrbitBatchSourceRankSeparated {k : ℕ}
    (O : Fin k → Set (BoolSeq n)) : Prop :=
  ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ y ∈ O j, ∀ o ∈ O i,
    y.lambda.card ≠ o.lambda.card

@[simp] theorem mem_fixedOrbitBatchSource {k : ℕ}
    {O : Fin k → Set (BoolSeq n)} {x : BoolSeq n} :
    x ∈ fixedOrbitBatchSource O ↔ ∃ i : Fin k, x ∈ O i := Iff.rfl

@[simp] theorem mem_fixedOrbitBatchOriginalCollisionLocus {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    {i : Fin k} {x : BoolSeq n} :
    x ∈ fixedOrbitBatchOriginalCollisionLocus f O t i ↔
      x ∉ fixedOrbitBatchSource O ∧ f x = t i x := Iff.rfl

theorem fixedOrbitBatch_index_eq_of_mem {k : ℕ}
    {O : Fin k → Set (BoolSeq n)}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    {i j : Fin k} {x : BoolSeq n}
    (hxi : x ∈ O i) (hxj : x ∈ O j) :
    i = j := by
  by_contra hij
  exact (Set.disjoint_left.mp (hDisj hij) hxi hxj)

/-- The uniquely selected replacement channel at a source point. -/
noncomputable def fixedOrbitBatchChannel {k : ℕ}
    (O : Fin k → Set (BoolSeq n)) {x : BoolSeq n}
    (hx : x ∈ fixedOrbitBatchSource O) : Fin k :=
  Classical.choose hx

@[simp] theorem fixedOrbitBatchChannel_mem {k : ℕ}
    {O : Fin k → Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ fixedOrbitBatchSource O) :
    x ∈ O (fixedOrbitBatchChannel O hx) :=
  Classical.choose_spec hx

theorem fixedOrbitBatchChannel_eq {k : ℕ}
    {O : Fin k → Set (BoolSeq n)}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    {x : BoolSeq n} (hx : x ∈ fixedOrbitBatchSource O) {i : Fin k}
    (hxi : x ∈ O i) :
    fixedOrbitBatchChannel O hx = i := by
  exact fixedOrbitBatch_index_eq_of_mem hDisj
    (fixedOrbitBatchChannel_mem (O := O) hx) hxi

/-- Finite-channel fixed-orbit replacement: on each source channel `O i`, use
the corresponding target `t i`; outside the batched source union, keep `f`. -/
noncomputable def replaceFixedOrbitsWithTargets {k : ℕ}
    (f : BoolSeq n → BoolSeq n)
    (O : Fin k → Set (BoolSeq n))
    (t : Fin k → BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x =>
    if hx : x ∈ fixedOrbitBatchSource O then
      t (fixedOrbitBatchChannel O hx) x
    else
      f x

@[simp] theorem replaceFixedOrbitsWithTargets_of_mem {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    {i : Fin k} {x : BoolSeq n}
    (hx : x ∈ O i) :
    replaceFixedOrbitsWithTargets f O t x = t i x := by
  classical
  have hBatch : x ∈ fixedOrbitBatchSource O := ⟨i, hx⟩
  have hChannel : fixedOrbitBatchChannel O hBatch = i :=
    fixedOrbitBatchChannel_eq hDisj hBatch hx
  simp [replaceFixedOrbitsWithTargets, hBatch, hChannel]

@[simp] theorem replaceFixedOrbitsWithTargets_of_not_mem {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    {x : BoolSeq n}
    (hx : x ∉ fixedOrbitBatchSource O) :
    replaceFixedOrbitsWithTargets f O t x = f x := by
  classical
  simp [replaceFixedOrbitsWithTargets, hx]

/-- Outside the batched source family, the finite replacement agrees with the
original map. -/
theorem replaceFixedOrbitsWithTargets_eq_original_of_not_mem {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    {x : BoolSeq n}
    (hx : x ∉ fixedOrbitBatchSource O) :
    replaceFixedOrbitsWithTargets f O t x = f x :=
  replaceFixedOrbitsWithTargets_of_not_mem hx

/-- Finite-channel replacement is `G`-equivariant when the original map, every
channel target, and every source channel are `G`-equivariant/invariant. -/
theorem replaceFixedOrbitsWithTargets_G_equivariant {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hGmap : IsGMap G f)
    (hTarget : ∀ i : Fin k, IsGMap G (t i))
    (hOinv : ∀ i : Fin k, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i) :
    IsGMap G (replaceFixedOrbitsWithTargets f O t) := by
  intro σ hσ x
  by_cases hx : x ∈ fixedOrbitBatchSource O
  · rcases hx with ⟨i, hxi⟩
    have hxσ : x.rightAct σ ∈ O i := hOinv i x hxi σ hσ
    rw [replaceFixedOrbitsWithTargets_of_mem hDisj hxσ,
      replaceFixedOrbitsWithTargets_of_mem hDisj hxi]
    exact hTarget i σ hσ x
  · have hxσ : x.rightAct σ ∉ fixedOrbitBatchSource O := by
      intro hxσ
      rcases hxσ with ⟨i, hxiσ⟩
      have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
      have hback : (x.rightAct σ).rightAct σ⁻¹ ∈ O i :=
        hOinv i (x.rightAct σ) hxiσ σ⁻¹ hσinv
      exact hx ⟨i, by simpa [← BoolSeq.rightAct_mul] using hback⟩
    rw [replaceFixedOrbitsWithTargets_of_not_mem hxσ,
      replaceFixedOrbitsWithTargets_of_not_mem hx]
    exact hGmap σ hσ x

theorem replaceFixedOrbitsWithTargets_G_equivariant_of_groundNatural {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hGmap : IsGMap G f)
    (hOinv : ∀ i : Fin k, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i)
    (hNat : ∀ i : Fin k, GroundNaturalTarget (t i)) :
    IsGMap G (replaceFixedOrbitsWithTargets f O t) := by
  exact replaceFixedOrbitsWithTargets_G_equivariant hDisj hGmap
    (fun i => isGMap_of_groundNaturalTarget (hNat i)) hOinv

/-- If each channel target avoids fixed points on its own source and the
original map is fixed-point-free outside the batched source union, then the
entire finite replacement is fixed-point-free. -/
theorem replaceFixedOrbitsWithTargets_fixedPointFree {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hTargetNe : ∀ i : Fin k, ∀ x ∈ O i, t i x ≠ x)
    (hOutside : ∀ x, x ∉ fixedOrbitBatchSource O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbitsWithTargets f O t) := by
  intro x
  by_cases hx : x ∈ fixedOrbitBatchSource O
  · let i : Fin k := fixedOrbitBatchChannel O hx
    have hxi : x ∈ O i := fixedOrbitBatchChannel_mem (O := O) hx
    rw [replaceFixedOrbitsWithTargets_of_mem hDisj hxi]
    exact hTargetNe i x hxi
  · rw [replaceFixedOrbitsWithTargets_of_not_mem hx]
    exact hOutside x hx

/-- The finite-channel replacement stabilizer obtained by setwise preserving
every source channel individually. -/
def fixedOrbitBatchRelationStabilizer {k : ℕ}
    (O : Fin k → Set (BoolSeq n)) : Subgroup (Equiv.Perm (Fin n)) :=
  ⨅ i : Fin k, relationStabilizer (O i)

@[simp] theorem mem_fixedOrbitBatchRelationStabilizer {k : ℕ}
    {O : Fin k → Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ fixedOrbitBatchRelationStabilizer O ↔
      ∀ i : Fin k, σ ∈ relationStabilizer (O i) := by
  simp [fixedOrbitBatchRelationStabilizer]

theorem mem_fixedOrbitBatchRelationStabilizer_of_forward_invariant_finite {k : ℕ}
    {O : Fin k → Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hForward : ∀ i : Fin k, ∀ x ∈ O i, x.rightAct σ ∈ O i) :
    σ ∈ fixedOrbitBatchRelationStabilizer O := by
  simp [fixedOrbitBatchRelationStabilizer]
  intro i
  exact mem_relationStabilizer_of_forward_invariant_finite (hForward i)

/-- If a batch replacement symmetry preserves each source channel setwise and
`f` is the identity on every source channel, then the permutation was already
an original symmetry. -/
theorem mem_Sym_of_mem_Sym_replaceFixedOrbitsWithTargets_of_mem_batchRelationStabilizer
    {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    (hIdOnO : ∀ i : Fin k, ∀ x ∈ O i, f x = x)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceFixedOrbitsWithTargets f O t))
    (hσO : σ ∈ fixedOrbitBatchRelationStabilizer O) :
    σ ∈ Sym f := by
  intro x
  by_cases hx : x ∈ fixedOrbitBatchSource O
  · rcases hx with ⟨i, hxi⟩
    have hσOi : σ ∈ relationStabilizer (O i) :=
      (mem_fixedOrbitBatchRelationStabilizer.mp hσO) i
    have hxσ : x.rightAct σ ∈ O i := (hσOi x).1 hxi
    rw [hIdOnO i (x.rightAct σ) hxσ, hIdOnO i x hxi]
  · have hxσ : x.rightAct σ ∉ fixedOrbitBatchSource O := by
      intro hxσ
      rcases hxσ with ⟨i, hxiσ⟩
      have hσOi : σ ∈ relationStabilizer (O i) :=
        (mem_fixedOrbitBatchRelationStabilizer.mp hσO) i
      exact hx ⟨i, (hσOi x).2 hxiσ⟩
    have hEq := hσ x
    rw [replaceFixedOrbitsWithTargets_of_not_mem hxσ,
      replaceFixedOrbitsWithTargets_of_not_mem hx] at hEq
    exact hEq

theorem not_mem_fixedOrbitBatchRelationStabilizer_of_mem_Sym_replaceFixedOrbitsWithTargets_of_not_mem_Sym
    {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    (hIdOnO : ∀ i : Fin k, ∀ x ∈ O i, f x = x)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceFixedOrbitsWithTargets f O t))
    (hNotOrig : σ ∉ Sym f) :
    σ ∉ fixedOrbitBatchRelationStabilizer O := by
  intro hσO
  exact hNotOrig
    (mem_Sym_of_mem_Sym_replaceFixedOrbitsWithTargets_of_mem_batchRelationStabilizer
      hIdOnO hσ hσO)

/-- If a batched replacement symmetry moves a source point outside the whole
source family, then the moved point lands in the explicit original collision
locus for that channel. -/
theorem mem_fixedOrbitBatchOriginalCollisionLocus_of_mem_Sym_replaceFixedOrbitsWithTargets
    {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    {i : Fin k} (hNat : GroundNaturalTarget (t i))
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceFixedOrbitsWithTargets f O t))
    {o : BoolSeq n} (ho : o ∈ O i)
    (hmove : o.rightAct σ ∉ fixedOrbitBatchSource O) :
    o.rightAct σ ∈ fixedOrbitBatchOriginalCollisionLocus f O t i := by
  refine ⟨hmove, ?_⟩
  have hEq := hσ o
  rw [replaceFixedOrbitsWithTargets_of_not_mem hmove,
    replaceFixedOrbitsWithTargets_of_mem hDisj ho] at hEq
  calc
    f (o.rightAct σ) = (t i o).rightAct σ := hEq
    _ = t i (o.rightAct σ) := (hNat o σ).symm

/-- A genuinely new symmetry of the finite batched replacement must either move
some source point outside the full source family into the corresponding
collision locus, or transport it into a different source channel. -/
theorem exists_collision_or_channel_migration_of_mem_Sym_replaceFixedOrbitsWithTargets_of_not_mem_Sym
    {k : ℕ}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hNat : ∀ i : Fin k, GroundNaturalTarget (t i))
    (hIdOnO : ∀ i : Fin k, ∀ x ∈ O i, f x = x)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceFixedOrbitsWithTargets f O t))
    (hNotOrig : σ ∉ Sym f) :
    ∃ i : Fin k, ∃ o : BoolSeq n, o ∈ O i ∧
      (o.rightAct σ ∈ fixedOrbitBatchOriginalCollisionLocus f O t i ∨
        ∃ j : Fin k, j ≠ i ∧ o.rightAct σ ∈ O j) := by
  have hNotStab : σ ∉ fixedOrbitBatchRelationStabilizer O :=
    not_mem_fixedOrbitBatchRelationStabilizer_of_mem_Sym_replaceFixedOrbitsWithTargets_of_not_mem_Sym
      hIdOnO hσ hNotOrig
  have hNotForward : ¬ ∀ i : Fin k, ∀ x ∈ O i, x.rightAct σ ∈ O i := by
    intro hForward
    exact hNotStab
      (mem_fixedOrbitBatchRelationStabilizer_of_forward_invariant_finite hForward)
  push_neg at hNotForward
  rcases hNotForward with ⟨i, o, ho, hmove⟩
  by_cases hOutside : o.rightAct σ ∈ fixedOrbitBatchSource O
  · rcases hOutside with ⟨j, hj⟩
    have hij : j ≠ i := by
      intro hji
      exact hmove (by simpa [hji] using hj)
    exact ⟨i, o, ho, Or.inr ⟨j, hij, hj⟩⟩
  · exact ⟨i, o, ho, Or.inl
      (mem_fixedOrbitBatchOriginalCollisionLocus_of_mem_Sym_replaceFixedOrbitsWithTargets
        hDisj (hNat i) hσ ho hOutside)⟩

/-- Rank-isolated collision loci together with literal source-rank separation
force exact symmetry recovery for finite batched fixed-orbit replacement. -/
theorem Sym_replaceFixedOrbitsWithTargets_eq_of_rank_isolated_collision_and_source_separation
    {k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin k → Set (BoolSeq n)}
    {t : Fin k → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hNat : ∀ i : Fin k, GroundNaturalTarget (t i))
    (hOinv : ∀ i : Fin k, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i)
    (hIdOnO : ∀ i : Fin k, ∀ x ∈ O i, f x = x)
    (hSymf : Sym f = G)
    (hCollIso : FixedOrbitBatchCollisionRankIsolated f O t)
    (hSourceSep : FixedOrbitBatchSourceRankSeparated O) :
    Sym (replaceFixedOrbitsWithTargets f O t) = G := by
  apply le_antisymm
  · intro σ hσRep
    by_cases hOrig : σ ∈ Sym f
    · simpa [hSymf] using hOrig
    · rcases
        exists_collision_or_channel_migration_of_mem_Sym_replaceFixedOrbitsWithTargets_of_not_mem_Sym
          hDisj hNat hIdOnO hσRep hOrig with
          ⟨i, o, ho, hCase⟩
      cases hCase with
      | inl hColl =>
          exact False.elim
            ((hCollIso i (o.rightAct σ) hColl o ho) (lambda_card_rightAct o σ))
      | inr hMig =>
          rcases hMig with ⟨j, hij, hj⟩
          have hji : i ≠ j := by
            intro hij'
            exact hij hij'.symm
          exact False.elim
            ((hSourceSep (i := i) (j := j) hji (o.rightAct σ) hj o ho)
              (lambda_card_rightAct o σ))
  · have hGmapf : IsGMap G f := by
      intro σ hσ x
      have hσf : σ ∈ Sym f := by simpa [hSymf] using hσ
      exact hσf x
    exact IsGMap.le_Sym
      (replaceFixedOrbitsWithTargets_G_equivariant_of_groundNatural
        hDisj hGmapf hOinv hNat)

/-- Thin three-channel wrapper around the general finite batch replacement API. -/
noncomputable abbrev replaceFixedOrbitThreeChannels
    (f : BoolSeq n → BoolSeq n)
    (O : Fin 3 → Set (BoolSeq n))
    (t : Fin 3 → BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  replaceFixedOrbitsWithTargets (n := n) (k := 3) f O t

theorem replaceFixedOrbitThreeChannels_G_equivariant_of_groundNatural
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin 3 → Set (BoolSeq n)}
    {t : Fin 3 → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hGmap : IsGMap G f)
    (hOinv : ∀ i : Fin 3, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i)
    (hNat : ∀ i : Fin 3, GroundNaturalTarget (t i)) :
    IsGMap G (replaceFixedOrbitThreeChannels f O t) := by
  simpa [replaceFixedOrbitThreeChannels] using
    (replaceFixedOrbitsWithTargets_G_equivariant_of_groundNatural
      (n := n) (k := 3) (G := G) (f := f) (O := O) (t := t)
      hDisj hGmap hOinv hNat)

theorem replaceFixedOrbitThreeChannels_fixedPointFree
    {f : BoolSeq n → BoolSeq n}
    {O : Fin 3 → Set (BoolSeq n)}
    {t : Fin 3 → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hTargetNe : ∀ i : Fin 3, ∀ x ∈ O i, t i x ≠ x)
    (hOutside : ∀ x, x ∉ fixedOrbitBatchSource O → f x ≠ x) :
    FixedPointFree (replaceFixedOrbitThreeChannels f O t) := by
  simpa [replaceFixedOrbitThreeChannels] using
    (replaceFixedOrbitsWithTargets_fixedPointFree
      (n := n) (k := 3) (f := f) (O := O) (t := t)
      hDisj hTargetNe hOutside)

theorem Sym_replaceFixedOrbitThreeChannels_eq_of_rank_isolated_collision_and_source_separation
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    {O : Fin 3 → Set (BoolSeq n)}
    {t : Fin 3 → BoolSeq n → BoolSeq n}
    (hDisj : FixedOrbitBatchPairwiseDisjoint O)
    (hNat : ∀ i : Fin 3, GroundNaturalTarget (t i))
    (hOinv : ∀ i : Fin 3, ∀ x ∈ O i, ∀ σ ∈ G, x.rightAct σ ∈ O i)
    (hIdOnO : ∀ i : Fin 3, ∀ x ∈ O i, f x = x)
    (hSymf : Sym f = G)
    (hCollIso : FixedOrbitBatchCollisionRankIsolated f O t)
    (hSourceSep : FixedOrbitBatchSourceRankSeparated O) :
    Sym (replaceFixedOrbitThreeChannels f O t) = G := by
  simpa [replaceFixedOrbitThreeChannels] using
    (Sym_replaceFixedOrbitsWithTargets_eq_of_rank_isolated_collision_and_source_separation
      (n := n) (k := 3) (G := G) (f := f) (O := O) (t := t)
      hDisj hNat hOinv hIdOnO hSymf hCollIso hSourceSep)

/-- The complement partner of a source set `O`, viewed as the complement
preimage/image of `O`. -/
def complementPartnerSource
    (O : Set (BoolSeq n)) : Set (BoolSeq n) :=
  {x | x.complement ∈ O}

/-- The combined source occupied by a complement-paired orbit pair. -/
def complementPairSource
    (O : Set (BoolSeq n)) : Set (BoolSeq n) :=
  O ∪ complementPartnerSource O

@[simp] theorem mem_complementPartnerSource
    {O : Set (BoolSeq n)} {x : BoolSeq n} :
    x ∈ complementPartnerSource O ↔ x.complement ∈ O := Iff.rfl

@[simp] theorem complement_mem_complementPartnerSource
    {O : Set (BoolSeq n)} {x : BoolSeq n} :
    x.complement ∈ complementPartnerSource O ↔ x ∈ O := by
  simp [complementPartnerSource]

@[simp] theorem complementPartnerSource_complementPartnerSource
    (O : Set (BoolSeq n)) :
    complementPartnerSource (complementPartnerSource O) = O := by
  ext x
  simp [complementPartnerSource]

@[simp] theorem mem_complementPairSource
    {O : Set (BoolSeq n)} {x : BoolSeq n} :
    x ∈ complementPairSource O ↔ x ∈ O ∨ x ∈ complementPartnerSource O := Iff.rfl

theorem complementPartnerSource_invariant
    {G : Subgroup (Equiv.Perm (Fin n))} {O : Set (BoolSeq n)}
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O) :
    ∀ x ∈ complementPartnerSource O, ∀ σ ∈ G,
      x.rightAct σ ∈ complementPartnerSource O := by
  intro x hx σ hσ
  change (x.rightAct σ).complement ∈ O
  rw [complement_rightAct]
  exact hOinv x.complement hx σ hσ

theorem complementPairSource_invariant
    {G : Subgroup (Equiv.Perm (Fin n))} {O : Set (BoolSeq n)}
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O) :
    ∀ x ∈ complementPairSource O, ∀ σ ∈ G,
      x.rightAct σ ∈ complementPairSource O := by
  intro x hx σ hσ
  rcases hx with hx | hx
  · exact Or.inl (hOinv x hx σ hσ)
  · exact Or.inr (complementPartnerSource_invariant hOinv x hx σ hσ)

/-- The two-channel source family indexed by `Fin 2`: `0 ↦ O`, `1 ↦ Oᶜ`. -/
def complementPairSourceFamily
    (O : Set (BoolSeq n)) : Fin 2 → Set (BoolSeq n)
  | 0 => O
  | 1 => complementPartnerSource O

/-- The two-channel target family indexed by `Fin 2`. -/
def complementPairTargetFamily
    (tLeft tRight : BoolSeq n → BoolSeq n) :
    Fin 2 → BoolSeq n → BoolSeq n
  | 0 => tLeft
  | 1 => tRight

@[simp] theorem fixedOrbitBatchSource_complementPairSourceFamily
    (O : Set (BoolSeq n)) :
    fixedOrbitBatchSource (complementPairSourceFamily O) =
      complementPairSource O := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · intro hx
    rcases hx with hx | hx
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩

theorem complementPairSourceFamily_pairwiseDisjoint
    {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O)) :
    FixedOrbitBatchPairwiseDisjoint (complementPairSourceFamily O) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · contradiction
  · simpa [complementPairSourceFamily] using hDisj
  · simpa [complementPairSourceFamily] using hDisj.symm
  · contradiction

/-- Pair replacement: use `tLeft` on `O`, `tRight` on the complement partner,
and keep `f` outside the paired source. -/
noncomputable def replaceComplementPairWithTargets
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (tLeft tRight : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  replaceFixedOrbitsWithTargets f (complementPairSourceFamily O)
    (complementPairTargetFamily tLeft tRight)

/-- Pair-specific subgroup-relative naturality packet for the two replacement
labels/targets.  It records only the two `G`-equivariance assumptions needed by
the complement-paired replacement API. -/
structure ComplementPairSubgroupNaturalTargets
    (G : Subgroup (Equiv.Perm (Fin n)))
    (tLeft tRight : BoolSeq n → BoolSeq n) : Prop where
  left : IsGMap G tLeft
  right : IsGMap G tRight

theorem complementPairSubgroupNaturalTargets_of_groundNatural
    {G : Subgroup (Equiv.Perm (Fin n))}
    {tLeft tRight : BoolSeq n → BoolSeq n}
    (hLeft : GroundNaturalTarget tLeft)
    (hRight : GroundNaturalTarget tRight) :
    ComplementPairSubgroupNaturalTargets G tLeft tRight where
  left := isGMap_of_groundNaturalTarget hLeft
  right := isGMap_of_groundNaturalTarget hRight

@[simp] theorem replaceComplementPairWithTargets_of_mem_left
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {tLeft tRight : BoolSeq n → BoolSeq n}
    (hDisj : Disjoint O (complementPartnerSource O))
    {x : BoolSeq n} (hx : x ∈ O) :
    replaceComplementPairWithTargets f O tLeft tRight x = tLeft x := by
  simpa [replaceComplementPairWithTargets] using
    (replaceFixedOrbitsWithTargets_of_mem
      (n := n) (k := 2) (f := f)
      (O := complementPairSourceFamily O)
      (t := complementPairTargetFamily tLeft tRight)
      (complementPairSourceFamily_pairwiseDisjoint hDisj)
      (i := 0) hx)

@[simp] theorem replaceComplementPairWithTargets_of_mem_right
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {tLeft tRight : BoolSeq n → BoolSeq n}
    (hDisj : Disjoint O (complementPartnerSource O))
    {x : BoolSeq n} (hx : x ∈ complementPartnerSource O) :
    replaceComplementPairWithTargets f O tLeft tRight x = tRight x := by
  simpa [replaceComplementPairWithTargets] using
    (replaceFixedOrbitsWithTargets_of_mem
      (n := n) (k := 2) (f := f)
      (O := complementPairSourceFamily O)
      (t := complementPairTargetFamily tLeft tRight)
      (complementPairSourceFamily_pairwiseDisjoint hDisj)
      (i := 1) hx)

@[simp] theorem replaceComplementPairWithTargets_of_not_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {tLeft tRight : BoolSeq n → BoolSeq n}
    {x : BoolSeq n} (hx : x ∉ complementPairSource O) :
    replaceComplementPairWithTargets f O tLeft tRight x = f x := by
  have hx' : x ∉ fixedOrbitBatchSource (complementPairSourceFamily O) := by
    simpa [fixedOrbitBatchSource_complementPairSourceFamily] using hx
  simpa [replaceComplementPairWithTargets] using
    (replaceFixedOrbitsWithTargets_of_not_mem
      (n := n) (k := 2) (f := f)
      (O := complementPairSourceFamily O)
      (t := complementPairTargetFamily tLeft tRight) hx')

theorem replaceComplementPairWithTargets_eq_original_of_not_mem
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {tLeft tRight : BoolSeq n → BoolSeq n}
    {x : BoolSeq n} (hx : x ∉ complementPairSource O) :
    replaceComplementPairWithTargets f O tLeft tRight x = f x :=
  replaceComplementPairWithTargets_of_not_mem hx

theorem replaceComplementPairWithTargets_G_equivariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hGmap : IsGMap G f)
    (hLeft : IsGMap G tLeft)
    (hRight : IsGMap G tRight)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O) :
    IsGMap G (replaceComplementPairWithTargets f O tLeft tRight) := by
  have hTarget :
      ∀ i : Fin 2,
        IsGMap G ((complementPairTargetFamily tLeft tRight) i) := by
    intro i
    fin_cases i
    · simpa [complementPairTargetFamily] using hLeft
    · simpa [complementPairTargetFamily] using hRight
  have hOinv' :
      ∀ i : Fin 2, ∀ x ∈ complementPairSourceFamily O i,
        ∀ σ ∈ G, x.rightAct σ ∈ complementPairSourceFamily O i := by
    intro i
    fin_cases i
    · exact hOinv
    · exact complementPartnerSource_invariant hOinv
  simpa [replaceComplementPairWithTargets] using
    (replaceFixedOrbitsWithTargets_G_equivariant
      (n := n) (k := 2) (G := G) (f := f)
      (O := complementPairSourceFamily O)
      (t := complementPairTargetFamily tLeft tRight)
      (complementPairSourceFamily_pairwiseDisjoint hDisj)
      hGmap hTarget hOinv')

theorem replaceComplementPairWithTargets_G_equivariant_of_targetPacket
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hGmap : IsGMap G f)
    (hTargets : ComplementPairSubgroupNaturalTargets G tLeft tRight)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O) :
    IsGMap G (replaceComplementPairWithTargets f O tLeft tRight) := by
  exact replaceComplementPairWithTargets_G_equivariant
    hDisj hGmap hTargets.left hTargets.right hOinv

theorem replaceComplementPairWithTargets_fixedPointFree
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hLeftNe : ∀ x ∈ O, tLeft x ≠ x)
    (hRightNe : ∀ x ∈ complementPartnerSource O, tRight x ≠ x)
    (hOutside : ∀ x, x ∉ complementPairSource O → f x ≠ x) :
    FixedPointFree (replaceComplementPairWithTargets f O tLeft tRight) := by
  have hTargetNe :
      ∀ i : Fin 2, ∀ x ∈ complementPairSourceFamily O i,
        (complementPairTargetFamily tLeft tRight i) x ≠ x := by
    intro i x hx
    fin_cases i
    · simpa [complementPairTargetFamily] using hLeftNe x hx
    · simpa [complementPairTargetFamily] using hRightNe x hx
  have hOutside' :
      ∀ x, x ∉ fixedOrbitBatchSource (complementPairSourceFamily O) → f x ≠ x := by
    intro x hx
    exact hOutside x (by simpa [fixedOrbitBatchSource_complementPairSourceFamily] using hx)
  simpa [replaceComplementPairWithTargets] using
    (replaceFixedOrbitsWithTargets_fixedPointFree
      (n := n) (k := 2) (f := f)
      (O := complementPairSourceFamily O)
      (t := complementPairTargetFamily tLeft tRight)
      (complementPairSourceFamily_pairwiseDisjoint hDisj)
      hTargetNe hOutside')

/-- Outside-pair collision with the left replacement target. -/
def complementPairOriginalCollisionLocusLeft
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (tLeft : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  originalCollisionLocus f (complementPairSource O) tLeft

/-- Outside-pair collision with the right replacement target. -/
def complementPairOriginalCollisionLocusRight
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (tRight : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  originalCollisionLocus f (complementPairSource O) tRight

/-- Literal cross-channel collision locus for migrations from `O` into its
complement partner. -/
def complementPairCrossCollisionLocusLeftToRight
    (O : Set (BoolSeq n))
    (tLeft tRight : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {y | y ∈ complementPartnerSource O ∧ tRight y = tLeft y}

/-- Literal cross-channel collision locus for migrations from the complement
partner back into `O`. -/
def complementPairCrossCollisionLocusRightToLeft
    (O : Set (BoolSeq n))
    (tLeft tRight : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {y | y ∈ O ∧ tLeft y = tRight y}

@[simp] theorem mem_complementPairOriginalCollisionLocusLeft
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {tLeft : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ complementPairOriginalCollisionLocusLeft f O tLeft ↔
      x ∉ complementPairSource O ∧ f x = tLeft x := Iff.rfl

@[simp] theorem mem_complementPairOriginalCollisionLocusRight
    {f : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    {tRight : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ complementPairOriginalCollisionLocusRight f O tRight ↔
      x ∉ complementPairSource O ∧ f x = tRight x := Iff.rfl

@[simp] theorem mem_complementPairCrossCollisionLocusLeftToRight
    {O : Set (BoolSeq n)} {tLeft tRight : BoolSeq n → BoolSeq n}
    {x : BoolSeq n} :
    x ∈ complementPairCrossCollisionLocusLeftToRight O tLeft tRight ↔
      x ∈ complementPartnerSource O ∧ tRight x = tLeft x := Iff.rfl

@[simp] theorem mem_complementPairCrossCollisionLocusRightToLeft
    {O : Set (BoolSeq n)} {tLeft tRight : BoolSeq n → BoolSeq n}
    {x : BoolSeq n} :
    x ∈ complementPairCrossCollisionLocusRightToLeft O tLeft tRight ↔
      x ∈ O ∧ tLeft x = tRight x := Iff.rfl

/-- A literal outside-collision witness for a source point of `O`. -/
def complementPairOutsideWitnessLeft
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (tLeft : BoolSeq n → BoolSeq n) (_tRight : BoolSeq n → BoolSeq n)
    (σ : Equiv.Perm (Fin n)) (o : BoolSeq n) : Prop :=
  o ∈ O ∧ o.rightAct σ ∉ complementPairSource O ∧
    f (o.rightAct σ) = (tLeft o).rightAct σ

/-- A literal outside-collision witness for a source point of the complement
partner. -/
def complementPairOutsideWitnessRight
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (_tLeft : BoolSeq n → BoolSeq n) (tRight : BoolSeq n → BoolSeq n)
    (σ : Equiv.Perm (Fin n)) (o : BoolSeq n) : Prop :=
  o ∈ complementPartnerSource O ∧ o.rightAct σ ∉ complementPairSource O ∧
    f (o.rightAct σ) = (tRight o).rightAct σ

/-- A literal cross-channel witness from `O` into its complement partner. -/
def complementPairCrossWitnessLeftToRight
    (O : Set (BoolSeq n))
    (tLeft tRight : BoolSeq n → BoolSeq n)
    (σ : Equiv.Perm (Fin n)) (o : BoolSeq n) : Prop :=
  o ∈ O ∧ o.rightAct σ ∈ complementPartnerSource O ∧
    tRight (o.rightAct σ) = (tLeft o).rightAct σ

/-- A literal cross-channel witness from the complement partner back into `O`. -/
def complementPairCrossWitnessRightToLeft
    (O : Set (BoolSeq n))
    (tLeft tRight : BoolSeq n → BoolSeq n)
    (σ : Equiv.Perm (Fin n)) (o : BoolSeq n) : Prop :=
  o ∈ complementPartnerSource O ∧ o.rightAct σ ∈ O ∧
    tLeft (o.rightAct σ) = (tRight o).rightAct σ

theorem original_value_eq_transport_left_of_mem_Sym_replaceComplementPair
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    {o : BoolSeq n} (ho : o ∈ O)
    (hmove : o.rightAct σ ∉ complementPairSource O) :
    f (o.rightAct σ) = (tLeft o).rightAct σ := by
  have hEq := hσ o
  rw [replaceComplementPairWithTargets_eq_original_of_not_mem hmove,
    replaceComplementPairWithTargets_of_mem_left hDisj ho] at hEq
  exact hEq

theorem original_value_eq_transport_right_of_mem_Sym_replaceComplementPair
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    {o : BoolSeq n} (ho : o ∈ complementPartnerSource O)
    (hmove : o.rightAct σ ∉ complementPairSource O) :
    f (o.rightAct σ) = (tRight o).rightAct σ := by
  have hEq := hσ o
  rw [replaceComplementPairWithTargets_eq_original_of_not_mem hmove,
    replaceComplementPairWithTargets_of_mem_right hDisj ho] at hEq
  exact hEq

theorem target_eq_transport_left_to_right_of_mem_Sym_replaceComplementPair
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    {o : BoolSeq n} (ho : o ∈ O)
    (hmove : o.rightAct σ ∈ complementPartnerSource O) :
    tRight (o.rightAct σ) = (tLeft o).rightAct σ := by
  have hEq := hσ o
  rw [replaceComplementPairWithTargets_of_mem_right hDisj hmove,
    replaceComplementPairWithTargets_of_mem_left hDisj ho] at hEq
  exact hEq

theorem target_eq_transport_right_to_left_of_mem_Sym_replaceComplementPair
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    {o : BoolSeq n} (ho : o ∈ complementPartnerSource O)
    (hmove : o.rightAct σ ∈ O) :
    tLeft (o.rightAct σ) = (tRight o).rightAct σ := by
  have hEq := hσ o
  rw [replaceComplementPairWithTargets_of_mem_left hDisj hmove,
    replaceComplementPairWithTargets_of_mem_right hDisj ho] at hEq
  exact hEq

theorem exists_collision_or_cross_witness_of_mem_Sym_replaceComplementPair_of_not_mem_Sym
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hIdOnPair : ∀ x ∈ complementPairSource O, f x = x)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    (hNotOrig : σ ∉ Sym f) :
    (∃ o : BoolSeq n, complementPairOutsideWitnessLeft f O tLeft tRight σ o) ∨
      (∃ o : BoolSeq n, complementPairOutsideWitnessRight f O tLeft tRight σ o) ∨
      (∃ o : BoolSeq n, complementPairCrossWitnessLeftToRight O tLeft tRight σ o) ∨
      ∃ o : BoolSeq n, complementPairCrossWitnessRightToLeft O tLeft tRight σ o := by
  have hIdBatch :
      ∀ i : Fin 2, ∀ x ∈ complementPairSourceFamily O i, f x = x := by
    intro i x hx
    fin_cases i
    · exact hIdOnPair x (Or.inl hx)
    · exact hIdOnPair x (Or.inr hx)
  have hσBatch :
      σ ∈ Sym
        (replaceFixedOrbitsWithTargets f (complementPairSourceFamily O)
          (complementPairTargetFamily tLeft tRight)) := by
    simpa [replaceComplementPairWithTargets] using hσ
  have hNotStab :
      σ ∉ fixedOrbitBatchRelationStabilizer (complementPairSourceFamily O) := by
    exact
      not_mem_fixedOrbitBatchRelationStabilizer_of_mem_Sym_replaceFixedOrbitsWithTargets_of_not_mem_Sym
        (f := f) (O := complementPairSourceFamily O)
        (t := complementPairTargetFamily tLeft tRight)
        hIdBatch hσBatch hNotOrig
  have hNotForward :
      ¬ ∀ i : Fin 2, ∀ x ∈ complementPairSourceFamily O i,
          x.rightAct σ ∈ complementPairSourceFamily O i := by
    intro hForward
    exact hNotStab
      (mem_fixedOrbitBatchRelationStabilizer_of_forward_invariant_finite hForward)
  push_neg at hNotForward
  rcases hNotForward with ⟨i, o, ho, hmove⟩
  fin_cases i
  · by_cases hCross : o.rightAct σ ∈ complementPartnerSource O
    · exact Or.inr <| Or.inr <| Or.inl <|
        ⟨o, ho, hCross,
          target_eq_transport_left_to_right_of_mem_Sym_replaceComplementPair
            hDisj hσ ho hCross⟩
    · have hOutside : o.rightAct σ ∉ complementPairSource O := by
        intro hxPair
        exact hxPair.elim hmove hCross
      exact Or.inl
        ⟨o, ho, hOutside,
          original_value_eq_transport_left_of_mem_Sym_replaceComplementPair
            hDisj hσ ho hOutside⟩
  · by_cases hCross : o.rightAct σ ∈ O
    · exact Or.inr <| Or.inr <| Or.inr <|
        ⟨o, ho, hCross,
          target_eq_transport_right_to_left_of_mem_Sym_replaceComplementPair
            hDisj hσ ho hCross⟩
    · have hOutside : o.rightAct σ ∉ complementPairSource O := by
        intro hxPair
        exact hxPair.elim hCross hmove
      exact Or.inr <| Or.inl <|
        ⟨o, ho, hOutside,
          original_value_eq_transport_right_of_mem_Sym_replaceComplementPair
            hDisj hσ ho hOutside⟩

theorem mem_complementPairOriginalCollisionLocusLeft_of_mem_Sym_replaceComplementPair
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hNatLeft : GroundNaturalTarget tLeft)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    {o : BoolSeq n} (ho : o ∈ O)
    (hmove : o.rightAct σ ∉ complementPairSource O) :
    o.rightAct σ ∈ complementPairOriginalCollisionLocusLeft f O tLeft := by
  refine ⟨hmove, ?_⟩
  calc
    f (o.rightAct σ) = (tLeft o).rightAct σ :=
      original_value_eq_transport_left_of_mem_Sym_replaceComplementPair
        hDisj hσ ho hmove
    _ = tLeft (o.rightAct σ) := (hNatLeft o σ).symm

theorem mem_complementPairOriginalCollisionLocusRight_of_mem_Sym_replaceComplementPair
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hNatRight : GroundNaturalTarget tRight)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    {o : BoolSeq n} (ho : o ∈ complementPartnerSource O)
    (hmove : o.rightAct σ ∉ complementPairSource O) :
    o.rightAct σ ∈ complementPairOriginalCollisionLocusRight f O tRight := by
  refine ⟨hmove, ?_⟩
  calc
    f (o.rightAct σ) = (tRight o).rightAct σ :=
      original_value_eq_transport_right_of_mem_Sym_replaceComplementPair
        hDisj hσ ho hmove
    _ = tRight (o.rightAct σ) := (hNatRight o σ).symm

theorem mem_complementPairCrossCollisionLocusLeftToRight_of_mem_Sym_replaceComplementPair
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hNatLeft : GroundNaturalTarget tLeft)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    {o : BoolSeq n} (ho : o ∈ O)
    (hmove : o.rightAct σ ∈ complementPartnerSource O) :
    o.rightAct σ ∈ complementPairCrossCollisionLocusLeftToRight O tLeft tRight := by
  refine ⟨hmove, ?_⟩
  calc
    tRight (o.rightAct σ) = (tLeft o).rightAct σ :=
      target_eq_transport_left_to_right_of_mem_Sym_replaceComplementPair
        hDisj hσ ho hmove
    _ = tLeft (o.rightAct σ) := (hNatLeft o σ).symm

theorem mem_complementPairCrossCollisionLocusRightToLeft_of_mem_Sym_replaceComplementPair
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hNatRight : GroundNaturalTarget tRight)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    {o : BoolSeq n} (ho : o ∈ complementPartnerSource O)
    (hmove : o.rightAct σ ∈ O) :
    o.rightAct σ ∈ complementPairCrossCollisionLocusRightToLeft O tLeft tRight := by
  refine ⟨hmove, ?_⟩
  calc
    tLeft (o.rightAct σ) = (tRight o).rightAct σ :=
      target_eq_transport_right_to_left_of_mem_Sym_replaceComplementPair
        hDisj hσ ho hmove
    _ = tRight (o.rightAct σ) := (hNatRight o σ).symm

theorem exists_literal_collision_or_cross_locus_of_mem_Sym_replaceComplementPair_of_not_mem_G
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hNatLeft : GroundNaturalTarget tLeft)
    (hNatRight : GroundNaturalTarget tRight)
    (hIdOnPair : ∀ x ∈ complementPairSource O, f x = x)
    (hSymf : Sym f = G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    (hNotG : σ ∉ G) :
    (∃ o : BoolSeq n, o ∈ O ∧
        o.rightAct σ ∈ complementPairOriginalCollisionLocusLeft f O tLeft) ∨
      (∃ o : BoolSeq n, o ∈ complementPartnerSource O ∧
        o.rightAct σ ∈ complementPairOriginalCollisionLocusRight f O tRight) ∨
      (∃ o : BoolSeq n, o ∈ O ∧
        o.rightAct σ ∈ complementPairCrossCollisionLocusLeftToRight O tLeft tRight) ∨
      ∃ o : BoolSeq n, o ∈ complementPartnerSource O ∧
        o.rightAct σ ∈ complementPairCrossCollisionLocusRightToLeft O tLeft tRight := by
  have hNotOrig : σ ∉ Sym f := by
    simpa [hSymf] using hNotG
  rcases
      exists_collision_or_cross_witness_of_mem_Sym_replaceComplementPair_of_not_mem_Sym
        hDisj hIdOnPair hσ hNotOrig with
    hLeft | hRest
  · rcases hLeft with ⟨o, ho, hmove, _⟩
    exact Or.inl
      ⟨o, ho,
        mem_complementPairOriginalCollisionLocusLeft_of_mem_Sym_replaceComplementPair
          hDisj hNatLeft hσ ho hmove⟩
  · rcases hRest with hRight | hCross
    · rcases hRight with ⟨o, ho, hmove, _⟩
      exact Or.inr <| Or.inl
        ⟨o, ho,
          mem_complementPairOriginalCollisionLocusRight_of_mem_Sym_replaceComplementPair
            hDisj hNatRight hσ ho hmove⟩
    · rcases hCross with hCross | hCross
      · rcases hCross with ⟨o, ho, hmove, _⟩
        exact Or.inr <| Or.inr <| Or.inl
          ⟨o, ho,
            mem_complementPairCrossCollisionLocusLeftToRight_of_mem_Sym_replaceComplementPair
              hDisj hNatLeft hσ ho hmove⟩
      · rcases hCross with ⟨o, ho, hmove, _⟩
        exact Or.inr <| Or.inr <| Or.inr
          ⟨o, ho,
            mem_complementPairCrossCollisionLocusRightToLeft_of_mem_Sym_replaceComplementPair
              hDisj hNatRight hσ ho hmove⟩

/-- Pair-specific rank-isolated outside-collision hypotheses. -/
def ComplementPairCollisionRankIsolated
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (tLeft tRight : BoolSeq n → BoolSeq n) : Prop :=
  (∀ y ∈ complementPairOriginalCollisionLocusLeft f O tLeft,
      ∀ o ∈ O, y.lambda.card ≠ o.lambda.card) ∧
    ∀ y ∈ complementPairOriginalCollisionLocusRight f O tRight,
      ∀ o ∈ complementPartnerSource O, y.lambda.card ≠ o.lambda.card

/-- Pair-specific source-rank separation between `O` and its complement
partner. -/
def ComplementPairSourceRankSeparated
    (O : Set (BoolSeq n)) : Prop :=
  ∀ y ∈ complementPartnerSource O, ∀ o ∈ O,
    y.lambda.card ≠ o.lambda.card

theorem Sym_replaceComplementPairWithTargets_eq_of_rank_isolated_collision_and_source_separation
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hNatLeft : GroundNaturalTarget tLeft)
    (hNatRight : GroundNaturalTarget tRight)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hIdOnPair : ∀ x ∈ complementPairSource O, f x = x)
    (hSymf : Sym f = G)
    (hCollIso : ComplementPairCollisionRankIsolated f O tLeft tRight)
    (hSourceSep : ComplementPairSourceRankSeparated O) :
    Sym (replaceComplementPairWithTargets f O tLeft tRight) = G := by
  have hNat :
      ∀ i : Fin 2,
        GroundNaturalTarget ((complementPairTargetFamily tLeft tRight) i) := by
    intro i
    fin_cases i
    · simpa [complementPairTargetFamily] using hNatLeft
    · simpa [complementPairTargetFamily] using hNatRight
  have hOinv' :
      ∀ i : Fin 2, ∀ x ∈ complementPairSourceFamily O i,
        ∀ σ ∈ G, x.rightAct σ ∈ complementPairSourceFamily O i := by
    intro i
    fin_cases i
    · exact hOinv
    · exact complementPartnerSource_invariant hOinv
  have hIdOnO :
      ∀ i : Fin 2, ∀ x ∈ complementPairSourceFamily O i, f x = x := by
    intro i x hx
    fin_cases i
    · exact hIdOnPair x (Or.inl hx)
    · exact hIdOnPair x (Or.inr hx)
  have hCollIso' :
      FixedOrbitBatchCollisionRankIsolated f
        (complementPairSourceFamily O)
        (complementPairTargetFamily tLeft tRight) := by
    intro i y hy o ho
    fin_cases i
    · exact hCollIso.1 y
        (by
          simpa [complementPairOriginalCollisionLocusLeft,
            fixedOrbitBatchSource_complementPairSourceFamily] using hy)
        o ho
    · exact hCollIso.2 y
        (by
          simpa [complementPairOriginalCollisionLocusRight,
            fixedOrbitBatchSource_complementPairSourceFamily] using hy)
        o ho
  have hSourceSep' :
      FixedOrbitBatchSourceRankSeparated (complementPairSourceFamily O) := by
    intro i j hij y hy o ho
    fin_cases i <;> fin_cases j
    · contradiction
    · exact hSourceSep y hy o ho
    · intro hEq
      exact hSourceSep o ho y hy hEq.symm
    · contradiction
  simpa [replaceComplementPairWithTargets] using
    (Sym_replaceFixedOrbitsWithTargets_eq_of_rank_isolated_collision_and_source_separation
      (n := n) (k := 2) (G := G) (f := f)
      (O := complementPairSourceFamily O)
      (t := complementPairTargetFamily tLeft tRight)
      (complementPairSourceFamily_pairwiseDisjoint hDisj)
      hNat hOinv' hIdOnO hSymf hCollIso' hSourceSep')

/-- The joint labeled graph carried by the complement-paired replacement
channels. -/
def complementPairLiteralGraph
    (O : Set (BoolSeq n))
    (tLeft tRight : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | (p.1 ∈ O ∧ p.2 = tLeft p.1) ∨
      (p.1 ∈ complementPartnerSource O ∧ p.2 = tRight p.1)}

/-- The exact graph stabilizer attached to the paired replacement graph. -/
def complementPairGraphStabilizer
    (O : Set (BoolSeq n))
    (tLeft tRight : BoolSeq n → BoolSeq n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  graphStabIn ⊤ (complementPairLiteralGraph O tLeft tRight)

/-- Recovery condition: every symmetry of the pair replacement preserves the
joint labeled graph. -/
def ComplementPairGraphRecoverable
    (f : BoolSeq n → BoolSeq n) (O : Set (BoolSeq n))
    (tLeft tRight : BoolSeq n → BoolSeq n) : Prop :=
  Sym (replaceComplementPairWithTargets f O tLeft tRight) ≤
    complementPairGraphStabilizer O tLeft tRight

theorem mem_relationStabilizer_complementPairSource_of_mem_complementPairGraphStabilizer
    {O : Set (BoolSeq n)} {tLeft tRight : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ complementPairGraphStabilizer O tLeft tRight) :
    σ ∈ relationStabilizer (complementPairSource O) := by
  let Γ := complementPairLiteralGraph O tLeft tRight
  have hForward : preservesPairwise Γ σ :=
    (graphStabIn_mem_iff ⊤ Γ σ).1 hσ |>.2.1
  have hBackward : preservesPairwise Γ σ⁻¹ :=
    (graphStabIn_mem_iff ⊤ Γ σ).1 hσ |>.2.2
  intro x
  constructor
  · intro hx
    rcases hx with hx | hx
    · have hEdge : (x, tLeft x) ∈ Γ := Or.inl ⟨hx, rfl⟩
      have hImage : (x.rightAct σ, (tLeft x).rightAct σ) ∈ Γ :=
        hForward (x, tLeft x) hEdge
      exact hImage.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    · have hEdge : (x, tRight x) ∈ Γ := Or.inr ⟨hx, rfl⟩
      have hImage : (x.rightAct σ, (tRight x).rightAct σ) ∈ Γ :=
        hForward (x, tRight x) hEdge
      exact hImage.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  · intro hxσ
    rcases hxσ with hxσ | hxσ
    · have hEdge : (x.rightAct σ, tLeft (x.rightAct σ)) ∈ Γ := Or.inl ⟨hxσ, rfl⟩
      have hPre :
          ((x.rightAct σ).rightAct σ⁻¹,
            (tLeft (x.rightAct σ)).rightAct σ⁻¹) ∈ Γ :=
        hBackward (x.rightAct σ, tLeft (x.rightAct σ)) hEdge
      have hxPre : ((x.rightAct σ).rightAct σ⁻¹) ∈ complementPairSource O :=
        hPre.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      simpa [← BoolSeq.rightAct_mul] using hxPre
    · have hEdge : (x.rightAct σ, tRight (x.rightAct σ)) ∈ Γ := Or.inr ⟨hxσ, rfl⟩
      have hPre :
          ((x.rightAct σ).rightAct σ⁻¹,
            (tRight (x.rightAct σ)).rightAct σ⁻¹) ∈ Γ :=
        hBackward (x.rightAct σ, tRight (x.rightAct σ)) hEdge
      have hxPre : ((x.rightAct σ).rightAct σ⁻¹) ∈ complementPairSource O :=
        hPre.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      simpa [← BoolSeq.rightAct_mul] using hxPre

theorem mem_Sym_of_mem_Sym_replaceComplementPair_of_mem_relationStabilizer
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hIdOnPair : ∀ x ∈ complementPairSource O, f x = x)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    (hσPair : σ ∈ relationStabilizer (complementPairSource O)) :
    σ ∈ Sym f := by
  intro x
  by_cases hx : x ∈ complementPairSource O
  · have hxσ : x.rightAct σ ∈ complementPairSource O := (hσPair x).1 hx
    rw [hIdOnPair (x.rightAct σ) hxσ, hIdOnPair x hx]
  · have hxσ : x.rightAct σ ∉ complementPairSource O := by
      intro hxσ
      exact hx ((hσPair x).2 hxσ)
    have hEq := hσ x
    rw [replaceComplementPairWithTargets_eq_original_of_not_mem hxσ,
      replaceComplementPairWithTargets_eq_original_of_not_mem hx] at hEq
    exact hEq

theorem mem_Sym_of_mem_Sym_replaceComplementPair_of_mem_complementPairGraphStabilizer
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hIdOnPair : ∀ x ∈ complementPairSource O, f x = x)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (replaceComplementPairWithTargets f O tLeft tRight))
    (hσGraph : σ ∈ complementPairGraphStabilizer O tLeft tRight) :
    σ ∈ Sym f := by
  exact
    mem_Sym_of_mem_Sym_replaceComplementPair_of_mem_relationStabilizer
      hIdOnPair hσ
      (mem_relationStabilizer_complementPairSource_of_mem_complementPairGraphStabilizer
        hσGraph)

/-- Honest graph-recovery exactness theorem for complement-paired replacement:
any replacement symmetry first recovers the literal pair graph, hence the pair
source stabilizer, hence an original symmetry; `Sym f = G` then removes all
extra symmetries. -/
theorem Sym_replaceComplementPairWithTargets_eq_of_graph_recovery_and_original_exact
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f tLeft tRight : BoolSeq n → BoolSeq n} {O : Set (BoolSeq n)}
    (hDisj : Disjoint O (complementPartnerSource O))
    (hLeft : IsGMap G tLeft)
    (hRight : IsGMap G tRight)
    (hOinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hIdOnPair : ∀ x ∈ complementPairSource O, f x = x)
    (hSymf : Sym f = G)
    (hRecover : ComplementPairGraphRecoverable f O tLeft tRight) :
    Sym (replaceComplementPairWithTargets f O tLeft tRight) = G := by
  apply le_antisymm
  · intro σ hσ
    have hσGraph : σ ∈ complementPairGraphStabilizer O tLeft tRight := hRecover hσ
    have hσf : σ ∈ Sym f :=
      mem_Sym_of_mem_Sym_replaceComplementPair_of_mem_complementPairGraphStabilizer
        hIdOnPair hσ hσGraph
    simpa [hSymf] using hσf
  · have hGmapf : IsGMap G f := by
      intro σ hσ x
      have hσf : σ ∈ Sym f := by simpa [hSymf] using hσ
      exact hσf x
    exact IsGMap.le_Sym
      (replaceComplementPairWithTargets_G_equivariant
        hDisj hGmapf hLeft hRight hOinv)

end PermGroupBoolean.Q2fpf

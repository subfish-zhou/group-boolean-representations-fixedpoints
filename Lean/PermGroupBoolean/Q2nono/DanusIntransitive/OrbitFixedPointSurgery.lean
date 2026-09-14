/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import PermGroupBoolean.Q2.TailFSurgeryAssemble

/-!
# Fixed-point insertion on one moved orbit

This is the semantic bridge needed by the corrected Danus intransitive argument.
Starting from an exact fixed-point-free representative, we insert fixed points
*only* on the `G`-orbit of a moved Boolean row.  The resulting fixed-point set
is proved to be exactly that orbit.  Exact symmetry is obtained from the
ordinary, auditable `BreaksOutside` condition rather than postulated as an
axiom.
-/

open PermGroupBoolean

namespace BooleanQ2
namespace DanusIntransitive

open BoolSeq

variable {n : Nat}

open Classical in
/-- Insert fixed points on precisely the right `G`-orbit of `seed`. -/
noncomputable def insertFixedOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (seed : BoolSeq n)
    (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => if x ∈ RightOrbit G seed then x else f x

@[simp] theorem insertFixedOrbit_of_mem
    {G : Subgroup (Equiv.Perm (Fin n))} {seed x : BoolSeq n}
    {f : BoolSeq n → BoolSeq n} (hx : x ∈ RightOrbit G seed) :
    insertFixedOrbit G seed f x = x := by
  simp [insertFixedOrbit, hx]

@[simp] theorem insertFixedOrbit_of_not_mem
    {G : Subgroup (Equiv.Perm (Fin n))} {seed x : BoolSeq n}
    {f : BoolSeq n → BoolSeq n} (hx : x ∉ RightOrbit G seed) :
    insertFixedOrbit G seed f x = f x := by
  simp [insertFixedOrbit, hx]

/-- A right orbit is invariant under further right action by an element of `G`. -/
theorem rightOrbit_rightAct_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (seed x : BoolSeq n) (τ : G) :
    x.rightAct (τ : Equiv.Perm (Fin n)) ∈ RightOrbit G seed ↔
      x ∈ RightOrbit G seed := by
  constructor
  · intro hx
    obtain ⟨σ, hσ⟩ := hx
    refine ⟨σ * τ⁻¹, ?_⟩
    have hτinv : ((τ⁻¹ : G) : Equiv.Perm (Fin n)) =
        ((τ : G) : Equiv.Perm (Fin n))⁻¹ := rfl
    have h := congrArg (fun y => y.rightAct ((τ⁻¹ : G) : Equiv.Perm (Fin n))) hσ
    change (x.rightAct (τ : Equiv.Perm (Fin n))).rightAct
        ((τ⁻¹ : G) : Equiv.Perm (Fin n)) =
      (seed.rightAct (σ : Equiv.Perm (Fin n))).rightAct
        ((τ⁻¹ : G) : Equiv.Perm (Fin n)) at h
    rw [← rightAct_mul, hτinv, mul_inv_cancel, rightAct_one_perm] at h
    calc
      x = (seed.rightAct (σ : Equiv.Perm (Fin n))).rightAct
          ((τ⁻¹ : G) : Equiv.Perm (Fin n)) := h
      _ = seed.rightAct (((σ * τ⁻¹ : G) : Equiv.Perm (Fin n))) := by
          rw [← rightAct_mul]
          rfl
  · rintro ⟨σ, rfl⟩
    refine ⟨σ * τ, ?_⟩
    change (seed.rightAct (σ : Equiv.Perm (Fin n))).rightAct
        (τ : Equiv.Perm (Fin n)) =
      seed.rightAct ((σ : Equiv.Perm (Fin n)) * (τ : Equiv.Perm (Fin n)))
    rw [rightAct_mul]

/-- Orbit insertion preserves `G`-equivariance. -/
theorem insertFixedOrbit_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))} {seed : BoolSeq n}
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f) :
    IsGMap G (insertFixedOrbit G seed f) := by
  intro τ hτ x
  let τG : G := ⟨τ, hτ⟩
  have horbit := rightOrbit_rightAct_iff G seed x τG
  by_cases hx : x ∈ RightOrbit G seed
  · have hxτ : x.rightAct τ ∈ RightOrbit G seed := horbit.mpr hx
    rw [insertFixedOrbit_of_mem hxτ, insertFixedOrbit_of_mem hx]
  · have hxτ : x.rightAct τ ∉ RightOrbit G seed := by
      exact fun h => hx (horbit.mp h)
    rw [insertFixedOrbit_of_not_mem hxτ, insertFixedOrbit_of_not_mem hx]
    exact hf τ hτ x

/-- If the old representative is fixed-point-free, the new fixed points are
exactly the chosen formal orbit (not merely contained in it). -/
theorem insertFixedOrbit_fixed_iff
    {G : Subgroup (Equiv.Perm (Fin n))} {seed x : BoolSeq n}
    {f : BoolSeq n → BoolSeq n} (hfpf : FixedPointFree f) :
    insertFixedOrbit G seed f x = x ↔ x ∈ RightOrbit G seed := by
  constructor
  · intro hx
    by_contra hnot
    rw [insertFixedOrbit_of_not_mem hnot] at hx
    exact hfpf x hx
  · exact insertFixedOrbit_of_mem

/-- Every point on the inserted orbit is moved when the seed is moved by one
member of `G`; the conjugated group element moving an arbitrary orbit point is
constructed explicitly. -/
theorem rightOrbit_point_is_moved
    {G : Subgroup (Equiv.Perm (Fin n))} {seed x : BoolSeq n}
    (hx : x ∈ RightOrbit G seed)
    {κ : Equiv.Perm (Fin n)} (hκG : κ ∈ G) (hκmove : seed.rightAct κ ≠ seed) :
    ∃ τ : Equiv.Perm (Fin n), τ ∈ G ∧ τ ≠ 1 ∧ x.rightAct τ ≠ x := by
  obtain ⟨ρ, rfl⟩ := hx
  let κG : G := ⟨κ, hκG⟩
  let τG : G := ρ⁻¹ * κG * ρ
  refine ⟨(τG : Equiv.Perm (Fin n)), τG.property, ?_, ?_⟩
  · intro hτ
    have hcongr := congrArg (fun p : Equiv.Perm (Fin n) =>
      (ρ : Equiv.Perm (Fin n)) * p * (ρ : Equiv.Perm (Fin n))⁻¹) hτ
    change (ρ : Equiv.Perm (Fin n)) *
        ((ρ : Equiv.Perm (Fin n))⁻¹ * κ * (ρ : Equiv.Perm (Fin n))) *
        (ρ : Equiv.Perm (Fin n))⁻¹ = _ at hcongr
    simp [mul_assoc] at hcongr
    exact hκmove (by rw [hcongr, rightAct_one_perm])
  · intro hfix
    have h := congrArg (fun y => y.rightAct ((ρ⁻¹ : G) : Equiv.Perm (Fin n))) hfix
    change ((seed.rightAct (ρ : Equiv.Perm (Fin n))).rightAct
      ((τG : G) : Equiv.Perm (Fin n))).rightAct
      ((ρ⁻¹ : G) : Equiv.Perm (Fin n)) = _ at h
    simp only [← rightAct_mul] at h
    change seed.rightAct
        ((ρ : Equiv.Perm (Fin n)) *
          ((ρ : Equiv.Perm (Fin n))⁻¹ * κ * (ρ : Equiv.Perm (Fin n))) *
          (ρ : Equiv.Perm (Fin n))⁻¹) =
      seed.rightAct ((ρ : Equiv.Perm (Fin n)) * (ρ : Equiv.Perm (Fin n))⁻¹) at h
    simp [mul_assoc] at h
    exact hκmove h

/-- The complete semantic endpoint: a fixed-point-free exact representative,
a moved seed, and preservation of outside breaking after orbit insertion produce
an actual Lean `NoNoRepresentable` witness. -/
theorem noNoRepresentable_of_orbit_insertion
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) (hfpf : FixedPointFree f)
    {seed : BoolSeq n} {κ : Equiv.Perm (Fin n)}
    (hκG : κ ∈ G) (hκmove : seed.rightAct κ ≠ seed)
    (hbreak : BreaksOutside G (insertFixedOrbit G seed f)) :
    NoNoRepresentable G := by
  let q := insertFixedOrbit G seed f
  have hfG : IsGMap G f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hqG : IsGMap G q := insertFixedOrbit_isGMap hfG
  have hqSym : Sym q = G := BreaksOutside.Sym_eq_of_isGMap hqG hbreak
  refine ⟨q, hqSym, ?_⟩
  refine ⟨⟨seed, insertFixedOrbit_of_mem (self_mem_rightOrbit G seed)⟩, ?_⟩
  intro x hxfix
  have hxorbit : x ∈ RightOrbit G seed :=
    (insertFixedOrbit_fixed_iff hfpf).mp hxfix
  obtain ⟨τ, hτG, hτne, hτmove⟩ :=
    rightOrbit_point_is_moved hxorbit hκG hκmove
  refine ⟨τ, ?_, hτne, hτmove⟩
  rw [hqSym]
  exact hτG

end DanusIntransitive
end BooleanQ2

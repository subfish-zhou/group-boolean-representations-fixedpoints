import FPF.Certificates
import Mathlib.GroupTheory.OrderOfElement

/-!
# Coordinate descriptions of the ten exceptional actions

The external classification can be stated using ordinary generators
over the fields of orders 5, 8 and 9. The theorem `listed_iff_exceptional`
identifies these descriptions with the finite certificate inputs, up to
a bijection of the ground set. In particular the classification statement
does not have to refer to word encodings or the certificate checker.
-/

open Equiv

namespace FPF
universe u

namespace Actions

/-- The labels are 0 to n - 1. Compare the coordinate functions on these
labels only. Values outside this interval play no role in the action. -/
def InCoordinates {X : Type u} (H : Subgroup (Perm X)) (n : ℕ) (fs : List (ℕ → ℕ)) : Prop :=
  ∃ e : X ≃ Fin n, H = Subgroup.closure
    {g : Perm X | ∃ f ∈ fs, ∀ x, (e (g x)).val = f (e x).val}

/-- Arithmetic data for the generators in one coordinate system. -/
structure Chart where
  q : ℕ
  p : ℕ
  primitive : ℕ
  addOne : ℕ → ℕ
  mul : ℕ → ℕ → ℕ

def f5 : Chart where
  q := 5
  p := 5
  primitive := 2
  addOne x := (x + 1) % 5
  mul x y := x * y % 5

/-- Binary coefficients of a + bu + cu² with u³ = u + 1. -/
def f8 : Chart where
  q := 8
  p := 2
  primitive := 2
  addOne x := x ^^^ 1
  mul x y :=
    let a := x % 2
    let b := x / 2 % 2
    let c := x / 4
    let d := y % 2
    let e := y / 2 % 2
    let f := y / 4
    let t := b*f + c*e
    let s := c*f
    (a*d + t) % 2 + 2 * ((a*e + b*d + t + s) % 2) +
      4 * ((a*f + b*e + c*d + s) % 2)

/-- Ternary coefficients of a + bu with u² = -1. -/
def f9 : Chart where
  q := 9
  p := 3
  primitive := 4
  addOne x := (x+1) % 3 + 3 * (x / 3)
  mul x y :=
    let a := x % 3
    let b := x / 3
    let c := y % 3
    let d := y / 3
    (a*c + 2*b*d) % 3 + 3 * ((a*d + b*c) % 3)

namespace Chart

def power (F : Chart) (r x : ℕ) : ℕ := Nat.rec 1 (fun _ y => F.mul x y) r

def affine (F : Chart) : List (ℕ → ℕ) := [F.addOne, F.mul F.primitive]

def semiaffine (F : Chart) : List (ℕ → ℕ) := F.affine ++ [F.power F.p]

/-- The point at infinity has label q. -/
def lift (F : Chart) (g : ℕ → ℕ) (x : ℕ) : ℕ := if x = F.q then F.q else g x

def inversion (F : Chart) (x : ℕ) : ℕ :=
  if x = 0 then F.q else if x = F.q then 0 else F.power (F.q - 2) x

def projective (F : Chart) : List (ℕ → ℕ) := F.affine.map F.lift ++ [F.inversion]

def semiprojective (F : Chart) : List (ℕ → ℕ) :=
  F.projective ++ [F.lift (F.power F.p)]

end Chart

/-- Translation by (1,0), the quarter-turn (a,b) ↦ (-b,a), and
the shear (a,b) ↦ (a+b,b) on the affine plane over the field of order 3. -/
def specialAffine : List (ℕ → ℕ) :=
  [f9.addOne, fun x => (2 * (x / 3)) % 3 + 3 * (x % 3),
    fun x => (x % 3 + x / 3) % 3 + 3 * (x / 3)]

/-- The four set-transitive exceptions followed by the six other
orbit-equivalent actions, in the order of the two published lists. -/
def Listed {X : Type u} (H : Subgroup (Perm X)) : Prop :=
  InCoordinates H 5 f5.affine ∨ InCoordinates H 6 f5.projective ∨
  InCoordinates H 9 f8.projective ∨ InCoordinates H 9 f8.semiprojective ∨
  InCoordinates H 5 [f5.addOne] ∨ InCoordinates H 8 f8.affine ∨
  InCoordinates H 8 f8.semiaffine ∨ InCoordinates H 9 f9.affine ∨
  InCoordinates H 9 specialAffine ∨ InCoordinates H 10 f9.projective

open Cert

private def restrict (n : ℕ) (f : ℕ → ℕ) (i : Fin n) : ℕ := f i.val

/-- Equality of the generator functions after restriction suffices for
equality of the corresponding actions on any ground set. -/
private theorem coordinates_iff {X : Type u} {H : Subgroup (Perm X)} {n : ℕ}
    {fs : List (ℕ → ℕ)} {gs : List ℕ}
    (check : fs.map (restrict n) = gs.map (fun p => restrict n (digit p))) :
    InCoordinates H n fs ↔ Model H n gs := by
  unfold InCoordinates Model Generates
  refine exists_congr fun e => ?_
  let _ := Fintype.ofEquiv _ e.symm
  have same : {g : Perm X | ∃ f ∈ fs, ∀ x, (e (g x)).val = f (e x).val} =
      {g : Perm X | ∃ p ∈ gs, Enc e g p} := by
    ext g
    let row (i : Fin n) := (e (g (e.symm i))).val
    constructor
    · rintro ⟨f,hf,h⟩
      have hm : row ∈ fs.map (restrict n) :=
        List.mem_map.mpr ⟨f,hf,funext fun i => by simp [restrict,row,h]⟩
      rw [check] at hm
      obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
      exact ⟨p,hp,fun x => by simpa [row,restrict] using congrFun he (e x)⟩
    · rintro ⟨p,hp,h⟩
      have hm : row ∈ gs.map (fun p => restrict n (digit p)) := by
        refine List.mem_map.mpr ⟨p,hp,funext fun i => ?_⟩
        simpa [row,restrict] using h (e.symm i)
      rw [← check] at hm
      obtain ⟨f,hf,he⟩ := List.mem_map.mp hm
      exact ⟨f,hf,fun x => by simpa [row,restrict] using (congrFun he (e x)).symm⟩
  rw [same, ← Subgroup.closure_toSubmonoid_of_finite]
  exact ⟨fun h => congrArg Subgroup.toSubmonoid h, fun h => Subgroup.ext fun x =>
    show x ∈ H.toSubmonoid ↔ _ from SetLike.ext_iff.mp h x⟩

end Actions

open Actions Cert

/-- The field-coordinate list and the list used by the kernel-checked
certificates specify exactly the same permutation groups. -/
theorem listed_iff_exceptional {X : Type u} {H : Subgroup (Perm X)} :
    Listed H ↔ Exceptional H := by
  unfold Listed Exceptional
  rw [Actions.coordinates_iff (fs := f5.affine) (gs := aff5) (n := 5) (by decide +kernel),
    Actions.coordinates_iff (fs := f5.projective) (gs := proj5) (n := 6) (by decide +kernel),
    Actions.coordinates_iff (fs := f8.projective) (gs := proj8) (n := 9) (by decide +kernel),
    Actions.coordinates_iff (fs := f8.semiprojective) (gs := psemi8) (n := 9) (by decide +kernel),
    Actions.coordinates_iff (fs := [f5.addOne]) (gs := cyclic5) (n := 5) (by decide +kernel),
    Actions.coordinates_iff (fs := f8.affine) (gs := aff8) (n := 8) (by decide +kernel),
    Actions.coordinates_iff (fs := f8.semiaffine) (gs := semi8) (n := 8) (by decide +kernel),
    Actions.coordinates_iff (fs := f9.affine) (gs := aff9) (n := 9) (by decide +kernel),
    Actions.coordinates_iff (fs := specialAffine) (gs := spec3) (n := 9) (by decide +kernel),
    Actions.coordinates_iff (fs := f9.projective) (gs := proj9) (n := 10) (by decide +kernel)]
  exact iff_of_eq (by ac_rfl)

end FPF

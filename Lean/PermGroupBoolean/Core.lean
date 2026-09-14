import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Finset.Image

/-!
# Core: Boolean sequences, `G`-maps, symmetry groups, and representability

This file develops the foundational layer used throughout the library.

## Namespace

All top-level definitions live under `namespace PermGroupBoolean` (added
2026-07-02 to resolve `Sym` name collision with `Mathlib.Data.Sym.Basic`
that occurs when the `Q2nono.Q2B2` subtree is transitively imported alongside
this Core file — see `PermGroupBoolean.lean` aggregator).

Downstream files should `open PermGroupBoolean` after importing this module
to keep the unqualified `Sym / IsGMap / Representable / BoolSeq / rightAct`
identifiers accessible.

## Contents

* **Module A — BoolSeq + action.** `BoolSeq n = Fin n → Bool`, the right action
  `x.rightAct σ = fun i => x (σ i)`, and basic boolean operations.
* **Module B — `G`-map / `Sym`.** `IsGMap G f`, `Sym f`, and the predicate
  `Representable G := ∃ f, Sym f = G` (paper Definitions 1–2).
* **Module C / A.5 — invariance preorder.** The stabilizer preorder `x ≤_G y`
  and support helpers (`lambda`).
* **Module D — right orbits.** `RightOrbit`, `SameOrbitPartition`, the orbit
  closure `OrbitClosure G`.
* **Module E — `IsGMap.le_apply`.** A `G`-map preserves the stabilizer preorder.
* **Module F — `G`-map orbit lemmas.** Easy half of paper Lemma 1.
* **Module H — uniqueness over a representative selector.** Paper Lemma 1 / 2
  packaging.
* **Module I — subgroup-level Lemma 2 wrapper.**
* **Module J — `BreaksOutside`.** The exact criterion
  `Sym f = G ↔ IsGMap G f ∧ BreaksOutside G f`, which replaces the false
  "OrbitClosure G = G" criterion refuted in `C3Calibration`.
* **Module K — quotient packaging.** `RightOrbitQuot` and `quotientRep`.
* **Module L–N — representative-level / quotient / target-witness breaking.**
  Different equivalent reformulations of the breaking condition convenient
  for downstream files.
-/

namespace PermGroupBoolean


/-! ## MODULE A — BoolSeq + Action (paper right / Lean left bridge) -/

abbrev BoolSeq (n : Nat) := Fin n → Bool

namespace BoolSeq

variable {n : Nat}

/-- All-ones sequence `1^n`. -/
def one : BoolSeq n := fun _ => true
/-- All-zeros sequence `0^n`. -/
def zero : BoolSeq n := fun _ => false
/-- Bitwise complement `x̄`. -/
def complement (x : BoolSeq n) : BoolSeq n := fun i => !(x i)
/-- λ(x) = {i : x_i = 1}. -/
def lambda (x : BoolSeq n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => x i = true)

@[simp] theorem mem_lambda (x : BoolSeq n) (i : Fin n) :
    i ∈ x.lambda ↔ x i = true := by simp [lambda]

@[simp] theorem complement_complement (x : BoolSeq n) :
    x.complement.complement = x := by funext i; simp [complement]

@[simp] theorem lambda_complement (x : BoolSeq n) :
    x.complement.lambda = x.lambdaᶜ := by
  ext i; simp [complement, lambda]

@[simp] theorem lambda_zero : (zero : BoolSeq n).lambda = ∅ := by
  ext i; simp [lambda, zero]

@[simp] theorem lambda_one : (one : BoolSeq n).lambda = Finset.univ := by
  ext i; simp [lambda, one]

@[simp] theorem complement_one : (one : BoolSeq n).complement = zero := by
  funext i; simp [complement, one, zero]

@[simp] theorem complement_zero : (zero : BoolSeq n).complement = one := by
  funext i; simp [complement, one, zero]

/-- Paper right action `(x^σ)_i = x_{σ(i)}`. -/
def rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) : BoolSeq n :=
  fun i => x (σ i)

@[simp] theorem rightAct_apply (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    x.rightAct σ i = x (σ i) := rfl

@[simp] theorem rightAct_one_perm (x : BoolSeq n) : x.rightAct 1 = x := by
  funext i; rfl

theorem rightAct_mul (x : BoolSeq n) (σ τ : Equiv.Perm (Fin n)) :
    x.rightAct (σ * τ) = (x.rightAct σ).rightAct τ := by funext i; rfl

/-- λ(x^σ) = σ⁻¹(λ(x)) — the paper identity in Finset form. -/
theorem lambda_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).lambda = (x.lambda).map σ.symm.toEmbedding := by
  ext i; simp [lambda, rightAct]

/-- Lean-facing left `MulAction` via `σ • x := x ∘ σ⁻¹`. -/
instance : MulAction (Equiv.Perm (Fin n)) (BoolSeq n) where
  smul σ x := fun i => x (σ.symm i)
  one_smul x := by funext i; rfl
  mul_smul σ τ x := by funext i; rfl

@[simp] theorem smul_apply (σ : Equiv.Perm (Fin n)) (x : BoolSeq n) (i : Fin n) :
    (σ • x) i = x (σ.symm i) := rfl

theorem rightAct_eq_inv_smul (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = σ⁻¹ • x := by funext i; rfl

theorem smul_eq_rightAct_inv (σ : Equiv.Perm (Fin n)) (x : BoolSeq n) :
    σ • x = x.rightAct σ⁻¹ := by funext i; rfl

/-- The two stabilizer conditions agree (paper right `x^σ=x` ↔ Lean left `σ•x=x`). -/
theorem rightAct_eq_iff_smul_eq (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = x ↔ σ • x = x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · funext i
    have h' := congrFun h (σ.symm i)
    rw [rightAct_apply, Equiv.apply_symm_apply] at h'
    exact h'.symm
  · funext i
    have h' := congrFun h (σ i)
    rw [smul_apply, Equiv.symm_apply_apply] at h'
    exact h'.symm

/-- Bridge: σ stabilizes x in `MulAction.stabilizer` iff x^σ = x in paper sense. -/
theorem mem_stabilizer_iff_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) x ↔ x.rightAct σ = x := by
  rw [MulAction.mem_stabilizer_iff, ← rightAct_eq_iff_smul_eq]

theorem mem_stabilizer_subgroup_iff_rightAct
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) (σ : G) :
    σ ∈ MulAction.stabilizer G x ↔ x.rightAct (σ : Equiv.Perm (Fin n)) = x := by
  rw [MulAction.mem_stabilizer_iff]
  exact (rightAct_eq_iff_smul_eq x (σ : Equiv.Perm (Fin n))).symm

end BoolSeq

/-! ## MODULE B — G-map, Sym(f), Representable -/

/-- A function `f : B^n → B^n` is a `G`-map if `f (x^σ) = (f x)^σ` for all `σ ∈ G`, `x`.

We state this with the paper right action; it lifts to/from `MulAction` via the bridge
above when needed. -/
def IsGMap {n} (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) : Prop :=
  ∀ σ ∈ G, ∀ x : BoolSeq n, f (x.rightAct σ) = (f x).rightAct σ

namespace IsGMap

variable {n : Nat}

theorem id_isGMap (G : Subgroup (Equiv.Perm (Fin n))) :
    IsGMap G (id : BoolSeq n → BoolSeq n) := by intro σ _ x; rfl

theorem const_isGMap (G : Subgroup (Equiv.Perm (Fin n))) (c : BoolSeq n)
    (hc : ∀ σ ∈ G, c.rightAct σ = c) :
    IsGMap G (fun _ => c) := by
  intro σ hσ x
  show c = c.rightAct σ
  exact (hc σ hσ).symm

end IsGMap

/-- Symmetry group of `f`: all `σ ∈ S_n` for which `f` is `⟨σ⟩`-equivariant. -/
def Sym {n} (f : BoolSeq n → BoolSeq n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ | ∀ x, f (x.rightAct σ) = (f x).rightAct σ }
  one_mem' := by intro x; simp
  mul_mem' := by
    intro σ τ hσ hτ x
    -- f (x^(στ)) = f ((x^σ)^τ) = (f (x^σ))^τ = ((f x)^σ)^τ = (f x)^(στ)
    rw [BoolSeq.rightAct_mul]
    rw [hτ (x.rightAct σ)]
    rw [hσ x]
    rw [← BoolSeq.rightAct_mul]
  inv_mem' := by
    intro σ hσ x
    -- want: f (x^(σ⁻¹)) = (f x)^(σ⁻¹).
    -- from hσ: ∀ x, f (x^σ) = (f x)^σ. Apply at x^(σ⁻¹):
    -- f ((x^(σ⁻¹))^σ) = (f (x^(σ⁻¹)))^σ
    -- LHS = f x; RHS^σ⁻¹ = f (x^(σ⁻¹)).
    have := hσ (x.rightAct σ⁻¹)
    rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm] at this
    -- this : f x = (f (x.rightAct σ⁻¹)).rightAct σ
    -- apply rightAct σ⁻¹ on both sides:
    have h2 := congrArg (fun y => y.rightAct σ⁻¹) this
    simp only [← BoolSeq.rightAct_mul] at h2
    rw [mul_inv_cancel, BoolSeq.rightAct_one_perm] at h2
    exact h2.symm

theorem IsGMap.le_Sym {n} {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f) : G ≤ Sym f := by
  intro σ hσ x; exact hf σ hσ x

theorem isGMap_Sym {n} (f : BoolSeq n → BoolSeq n) : IsGMap (Sym f) f := by
  intro σ hσ x; exact hσ x

/-- `G` is representable iff it is exactly the symmetry group of some transition function. -/
def Representable {n} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ f : BoolSeq n → BoolSeq n, Sym f = G

/-! ## MODULE C — Invariance preorder -/

namespace BoolSeq

variable {n : Nat}

/-- Paper invariance preorder: `x ≤_G y` iff `Stab_G(x) ≤ Stab_G(y)`. -/
def le (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) : Prop :=
  MulAction.stabilizer G x ≤ MulAction.stabilizer G y

theorem le_refl (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    le G x x := _root_.le_refl _

theorem le_trans {G : Subgroup (Equiv.Perm (Fin n))} {x y z : BoolSeq n}
    (h₁ : le G x y) (h₂ : le G y z) : le G x z := _root_.le_trans h₁ h₂

/-- Equivalent paper-flavoured form using `rightAct`. -/
theorem le_iff_rightAct (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    le G x y ↔ ∀ σ : G, x.rightAct σ = x → y.rightAct σ = y := by
  unfold le
  constructor
  · intro h σ hx
    have hσx : σ ∈ MulAction.stabilizer G x :=
      (mem_stabilizer_subgroup_iff_rightAct G x σ).mpr hx
    have hσy : σ ∈ MulAction.stabilizer G y := h hσx
    exact (mem_stabilizer_subgroup_iff_rightAct G y σ).mp hσy
  · intro h σ hσx
    have hx : x.rightAct (σ : Equiv.Perm (Fin n)) = x :=
      (mem_stabilizer_subgroup_iff_rightAct G x σ).mp hσx
    have hy := h σ hx
    exact (mem_stabilizer_subgroup_iff_rightAct G y σ).mpr hy

end BoolSeq

/-! ## MODULE A.5 — support / lambda helpers -/

namespace BoolSeq

variable {n : Nat}

/-- λ-extensionality: equal supports ⇒ equal sequences. -/
theorem ext_lambda {x y : BoolSeq n} (h : x.lambda = y.lambda) : x = y := by
  funext i
  have hi : i ∈ x.lambda ↔ i ∈ y.lambda := by rw [h]
  rcases hx : x i with _ | _ <;> rcases hy : y i with _ | _
  · rfl
  · -- x i = false, y i = true. y i = true ⇒ i ∈ y.lambda ⇒ i ∈ x.lambda ⇒ x i = true.
    have : x i = true := (mem_lambda x i).mp (hi.mpr ((mem_lambda y i).mpr hy))
    rw [hx] at this; exact this
  · -- symmetric: x i = true, y i = false. goal: true = false; this: false = true after rw.
    have : y i = true := (mem_lambda y i).mp (hi.mp ((mem_lambda x i).mpr hx))
    rw [hy] at this; exact this.symm
  · rfl

/-- σ stabilizes x ⟺ σ⁻¹ maps λ(x) to λ(x) (as a Finset). -/
theorem rightAct_eq_iff_lambda_eq (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = x ↔ (x.lambda).map σ.symm.toEmbedding = x.lambda := by
  rw [← lambda_rightAct]
  exact ⟨fun h => by rw [h], fun h => ext_lambda h⟩

theorem mem_stabilizer_iff_lambda (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) x ↔
      (x.lambda).map σ.symm.toEmbedding = x.lambda := by
  rw [mem_stabilizer_iff_rightAct, rightAct_eq_iff_lambda_eq]

end BoolSeq

/-! ## MODULE D — Right orbit, SameOrbitPartition, OrbitClosure (Q1 spine) -/

namespace BoolSeq

variable {n : Nat}

/-- Paper-right orbit of `x` under `G ≤ S_n`. -/
def RightOrbit (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) : Set (BoolSeq n) :=
  { y | ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)) }

@[simp] theorem mem_rightOrbit_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    y ∈ RightOrbit G x ↔ ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)) := Iff.rfl

theorem self_mem_rightOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    x ∈ RightOrbit G x := by
  refine ⟨⟨1, G.one_mem⟩, ?_⟩
  show x = x.rightAct (1 : Equiv.Perm (Fin n))
  simp

theorem rightOrbit_mono {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (x : BoolSeq n) :
    RightOrbit G x ⊆ RightOrbit H x := by
  rintro y ⟨⟨σ, hσG⟩, rfl⟩
  exact ⟨⟨σ, hGH hσG⟩, rfl⟩

/-- Two subgroups induce the same orbit partition on `B^n`. -/
def SameOrbitPartition (G H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ x : BoolSeq n, RightOrbit G x = RightOrbit H x

/-- Orbit closure of `G`: the maximal subgroup of `S_n` preserving every `G`-orbit setwise.

 Defined as `{σ | ∀ x, ∃ γ ∈ G, x^σ = x^γ}` — `σ` is "orbit-equivalent" to some
 element of `G` on every `x`. -/
def OrbitClosure (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ | ∀ x : BoolSeq n,
    ∃ γ : G, x.rightAct σ = x.rightAct (γ : Equiv.Perm (Fin n)) }
  one_mem' := by
    intro x
    refine ⟨⟨1, G.one_mem⟩, ?_⟩
    show x.rightAct 1 = x.rightAct (1 : Equiv.Perm (Fin n))
    rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    -- hσ x : ∃ a : G, x^σ = x^a
    -- hτ (x^σ) : ∃ b : G, (x^σ)^τ = (x^σ)^b
    obtain ⟨a, ha⟩ := hσ x
    obtain ⟨b, hb⟩ := hτ (x.rightAct σ)
    refine ⟨a * b, ?_⟩
    -- goal: x.rightAct (σ * τ) = x.rightAct ((a * b : G) : Equiv.Perm (Fin n))
    -- RHS coerce: ((a * b : G) : Perm) = (a : Perm) * (b : Perm)
    have habcoe : ((a * b : G) : Equiv.Perm (Fin n))
                  = (a : Equiv.Perm (Fin n)) * (b : Equiv.Perm (Fin n)) := rfl
    calc x.rightAct (σ * τ)
        = (x.rightAct σ).rightAct τ := rightAct_mul x σ τ
      _ = (x.rightAct σ).rightAct (b : Equiv.Perm (Fin n)) := hb
      _ = (x.rightAct (a : Equiv.Perm (Fin n))).rightAct (b : Equiv.Perm (Fin n)) := by
            rw [ha]
      _ = x.rightAct ((a : Equiv.Perm (Fin n)) * (b : Equiv.Perm (Fin n))) := by
            rw [← rightAct_mul]
      _ = x.rightAct ((a * b : G) : Equiv.Perm (Fin n)) := by rw [habcoe]
  inv_mem' := by
    intro σ hσ x
    -- Apply hσ at y = x^σ⁻¹.
    -- Get a : G with (x^σ⁻¹)^σ = (x^σ⁻¹)^a.
    -- LHS = x. So x = (x^σ⁻¹)^a, i.e. x^a⁻¹ = x^σ⁻¹ (after acting by a⁻¹).
    obtain ⟨a, ha⟩ := hσ (x.rightAct σ⁻¹)
    refine ⟨a⁻¹, ?_⟩
    -- ha : (x.rightAct σ⁻¹).rightAct σ = (x.rightAct σ⁻¹).rightAct (a : ...)
    -- LHS = x.rightAct (σ⁻¹ * σ) = x.rightAct 1 = x.
    have hLHS : (x.rightAct σ⁻¹).rightAct σ = x := by
      rw [← rightAct_mul, inv_mul_cancel, rightAct_one_perm]
    rw [hLHS] at ha
    -- now ha : x = (x.rightAct σ⁻¹).rightAct (a : Equiv.Perm (Fin n))
    -- right-act both sides by a⁻¹:
    have h2 : x.rightAct (a⁻¹ : G) = ((x.rightAct σ⁻¹).rightAct
              (a : Equiv.Perm (Fin n))).rightAct ((a⁻¹ : G) : Equiv.Perm (Fin n)) := by
      have := congrArg (fun y => y.rightAct ((a⁻¹ : G) : Equiv.Perm (Fin n))) ha
      exact this
    -- Simplify RHS: rightAct a * rightAct a⁻¹ = rightAct (a * a⁻¹) = rightAct 1 = identity.
    -- Use coercion: ((a⁻¹ : G) : Perm) = (a : Perm)⁻¹.
    have hainv : ((a⁻¹ : G) : Equiv.Perm (Fin n))
                 = ((a : G) : Equiv.Perm (Fin n))⁻¹ := rfl
    rw [hainv] at h2
    rw [← rightAct_mul, mul_inv_cancel, rightAct_one_perm] at h2
    -- h2 : x.rightAct (a⁻¹ : G) = x.rightAct σ⁻¹ (after the simplification on RHS)
    exact h2.symm

theorem le_orbitClosure (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≤ OrbitClosure G := by
  intro σ hσG x
  exact ⟨⟨σ, hσG⟩, rfl⟩

theorem orbitClosure_same_orbits (G : Subgroup (Equiv.Perm (Fin n))) :
    SameOrbitPartition G (OrbitClosure G) := by
  intro x
  apply Set.eq_of_subset_of_subset
  · exact rightOrbit_mono (le_orbitClosure G) x
  · rintro y ⟨⟨σ, hσcl⟩, rfl⟩
    -- hσcl : σ ∈ OrbitClosure G, so ∃ γ : G, x^σ = x^γ.
    obtain ⟨γ, hγ⟩ := hσcl x
    exact ⟨γ, hγ⟩

theorem orbitClosure_maximal {G H : Subgroup (Equiv.Perm (Fin n))}
    (h : SameOrbitPartition G H) :
    H ≤ OrbitClosure G := by
  intro σ hσH x
  -- x^σ ∈ RightOrbit H x; by h, RightOrbit H x = RightOrbit G x; so ∃ γ : G, x^σ = x^γ.
  have hxσ_in_H : x.rightAct σ ∈ RightOrbit H x := ⟨⟨σ, hσH⟩, rfl⟩
  rw [← h x] at hxσ_in_H
  exact hxσ_in_H

end BoolSeq

/-! ## MODULE E — IsGMap.le_apply (G-map preserves stabilizer preorder) -/

namespace IsGMap

variable {n : Nat}

/-- A G-map weakly increases the stabilizer preorder: `x ≤_G f x`. -/
theorem le_apply {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) (x : BoolSeq n) : BoolSeq.le G x (f x) := by
  rw [BoolSeq.le_iff_rightAct]
  intro σ hx
  -- hf σ σ.property x : f (x.rightAct σ) = (f x).rightAct σ
  have hfx := hf (σ : Equiv.Perm (Fin n)) σ.property x
  -- hx : x.rightAct (σ : Perm) = x. Substitute into hfx.
  rw [hx] at hfx
  -- hfx : f x = (f x).rightAct σ
  exact hfx.symm

end IsGMap

namespace BoolSeq

variable {n : Nat}

theorem rightOrbit_refl (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    x ∈ RightOrbit G x := self_mem_rightOrbit G x

theorem rightOrbit_symm {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hy : y ∈ RightOrbit G x) : x ∈ RightOrbit G y := by
  rcases hy with ⟨σ, rfl⟩
  refine ⟨σ⁻¹, ?_⟩
  have hcoe : ((σ⁻¹ : G) : Equiv.Perm (Fin n)) = ((σ : G) : Equiv.Perm (Fin n))⁻¹ := rfl
  rw [hcoe, ← rightAct_mul]
  simp

theorem rightOrbit_trans {G : Subgroup (Equiv.Perm (Fin n))} {x y z : BoolSeq n}
    (hy : y ∈ RightOrbit G x) (hz : z ∈ RightOrbit G y) :
    z ∈ RightOrbit G x := by
  rcases hy with ⟨σ, rfl⟩
  rcases hz with ⟨τ, rfl⟩
  refine ⟨σ * τ, ?_⟩
  have hcoe : ((σ * τ : G) : Equiv.Perm (Fin n)) =
      (σ : Equiv.Perm (Fin n)) * (τ : Equiv.Perm (Fin n)) := rfl
  rw [hcoe, rightAct_mul]

def rightOrbitSetoid (G : Subgroup (Equiv.Perm (Fin n))) : Setoid (BoolSeq n) where
  r x y := y ∈ RightOrbit G x
  iseqv := ⟨rightOrbit_refl G, (fun h => rightOrbit_symm h), (fun h1 h2 => rightOrbit_trans h1 h2)⟩

/-- If `Stab_G(x) ≤ Stab_G(y)`, then the equivariant transport `x^σ ↦ y^σ`
 is well-defined on the right orbit of `x`. -/
theorem rightAct_eq_rightAct_of_le {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hle : le G x y) {σ τ : G}
    (h : x.rightAct (σ : Equiv.Perm (Fin n)) = x.rightAct (τ : Equiv.Perm (Fin n))) :
    y.rightAct (σ : Equiv.Perm (Fin n)) = y.rightAct (τ : Equiv.Perm (Fin n)) := by
  rw [le_iff_rightAct] at hle
  have hτinv : ((τ⁻¹ : G) : Equiv.Perm (Fin n)) = ((τ : G) : Equiv.Perm (Fin n))⁻¹ := rfl
  have h1 := congrArg (fun z => z.rightAct ((τ⁻¹ : G) : Equiv.Perm (Fin n))) h
  change (x.rightAct (σ : Equiv.Perm (Fin n))).rightAct ((τ⁻¹ : G) : Equiv.Perm (Fin n)) =
      (x.rightAct (τ : Equiv.Perm (Fin n))).rightAct ((τ⁻¹ : G) : Equiv.Perm (Fin n)) at h1
  rw [hτinv, ← rightAct_mul, ← rightAct_mul] at h1
  have hcoe : ((σ * τ⁻¹ : G) : Equiv.Perm (Fin n)) =
      (σ : Equiv.Perm (Fin n)) * (τ : Equiv.Perm (Fin n))⁻¹ := rfl
  rw [← hcoe] at h1
  have hR : x.rightAct ((τ : Equiv.Perm (Fin n)) * (τ : Equiv.Perm (Fin n))⁻¹) = x := by
    rw [mul_inv_cancel, rightAct_one_perm]
  rw [hR] at h1
  have hy_stab := hle (σ * τ⁻¹) h1
  have h2 := congrArg (fun z => z.rightAct (τ : Equiv.Perm (Fin n))) hy_stab
  change (y.rightAct ((σ * τ⁻¹ : G) : Equiv.Perm (Fin n))).rightAct (τ : Equiv.Perm (Fin n)) =
      y.rightAct (τ : Equiv.Perm (Fin n)) at h2
  rw [← rightAct_mul] at h2
  have hmul : (((σ * τ⁻¹ : G) : Equiv.Perm (Fin n)) * (τ : Equiv.Perm (Fin n))) =
      (σ : Equiv.Perm (Fin n)) := by
    rw [hcoe]
    simp [mul_assoc]
  rw [hmul] at h2
  exact h2

end BoolSeq

/-! ## MODULE F — IsGMap orbit lemmas (Lem 1 easy half, per paper §3.2 -/

namespace IsGMap

variable {n : Nat}

/-- A `G`-map sends the right orbit of `x` into the right orbit of `f x`. -/
theorem maps_rightOrbit {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) {x y : BoolSeq n} (hy : y ∈ BoolSeq.RightOrbit G x) :
    f y ∈ BoolSeq.RightOrbit G (f x) := by
  rcases hy with ⟨σ, rfl⟩
  refine ⟨σ, ?_⟩
  exact hf (σ : Equiv.Perm (Fin n)) σ.property x

/-- Two `G`-maps that agree on `x` agree on the entire right orbit of `x` (paper Lem 1, easy half). -/
theorem eq_on_rightOrbit {G : Subgroup (Equiv.Perm (Fin n))}
    {f g : BoolSeq n → BoolSeq n} (hf : IsGMap G f) (hg : IsGMap G g)
    {x : BoolSeq n} (hx : f x = g x) :
    ∀ ⦃y : BoolSeq n⦄, y ∈ BoolSeq.RightOrbit G x → f y = g y := by
  intro y hy
  rcases hy with ⟨σ, rfl⟩
  rw [hf (σ : Equiv.Perm (Fin n)) σ.property x]
  rw [hg (σ : Equiv.Perm (Fin n)) σ.property x]
  rw [hx]

end IsGMap

namespace BoolSeq

variable {n : Nat}

noncomputable def extendFromOrbitReps
    {G : Subgroup (Equiv.Perm (Fin n))}
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ RightOrbit G (rep z))
    (_hle : ∀ z : BoolSeq n, le G (rep z) (target (rep z))) :
    BoolSeq n → BoolSeq n := fun z =>
  let σ := Classical.choose (hmem z)
  (target (rep z)).rightAct (σ : Equiv.Perm (Fin n))

theorem extendFromOrbitReps_eq_of_repr
    {G : Subgroup (Equiv.Perm (Fin n))}
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ RightOrbit G (rep z))
    (hle : ∀ z : BoolSeq n, le G (rep z) (target (rep z)))
    (z : BoolSeq n) (σ : G)
    (hz : z = (rep z).rightAct (σ : Equiv.Perm (Fin n))) :
    extendFromOrbitReps rep target hmem hle z =
      (target (rep z)).rightAct (σ : Equiv.Perm (Fin n)) := by
  unfold extendFromOrbitReps
  set ρ := Classical.choose (hmem z) with hρ_def
  have hρspec : z = (rep z).rightAct (ρ : Equiv.Perm (Fin n)) := Classical.choose_spec (hmem z)
  have heq : (rep z).rightAct (ρ : Equiv.Perm (Fin n)) =
      (rep z).rightAct (σ : Equiv.Perm (Fin n)) := hρspec.symm.trans hz
  exact rightAct_eq_rightAct_of_le (hle z) heq

theorem extendFromOrbitReps_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ RightOrbit G (rep z))
    (hle : ∀ z : BoolSeq n, le G (rep z) (target (rep z)))
    (hrep : ∀ (z : BoolSeq n) (σ : G), rep (z.rightAct (σ : Equiv.Perm (Fin n))) = rep z) :
    IsGMap G (extendFromOrbitReps rep target hmem hle) := by
  intro τ hτ z
  let τG : G := ⟨τ, hτ⟩
  let ρ : G := Classical.choose (hmem z)
  have hρ : z = (rep z).rightAct (ρ : Equiv.Perm (Fin n)) := Classical.choose_spec (hmem z)
  have hzτ : z.rightAct τ = (rep (z.rightAct τ)).rightAct ((ρ * τG : G) : Equiv.Perm (Fin n)) := by
    have h0 : z.rightAct τ = ((rep z).rightAct (ρ : Equiv.Perm (Fin n))).rightAct τ :=
      congrArg (fun w => w.rightAct τ) hρ
    calc z.rightAct τ
        = ((rep z).rightAct (ρ : Equiv.Perm (Fin n))).rightAct τ := h0
      _ = (rep z).rightAct ((ρ : Equiv.Perm (Fin n)) * τ) := by rw [← rightAct_mul]
      _ = (rep z).rightAct ((ρ * τG : G) : Equiv.Perm (Fin n)) := by rfl
      _ = (rep (z.rightAct τ)).rightAct ((ρ * τG : G) : Equiv.Perm (Fin n)) := by
          rw [hrep z τG]
  have hlhs := extendFromOrbitReps_eq_of_repr rep target hmem hle (z.rightAct τ) (ρ * τG) hzτ
  have hrhs := extendFromOrbitReps_eq_of_repr rep target hmem hle z ρ hρ
  rw [hlhs, hrhs]
  rw [hrep z τG]
  have hcoe : (((ρ * τG : G)) : Equiv.Perm (Fin n)) =
      (ρ : Equiv.Perm (Fin n)) * τ := rfl
  rw [hcoe, rightAct_mul]

end BoolSeq

/-! ## MODULE H — Uniqueness over representative selector paper §4.C) -/

namespace IsGMap

variable {n : Nat}

/-- Two `G`-maps that agree on every orbit representative agree everywhere.
 Paper Lem 1 (full uniqueness form): G-map by orbit representative image. -/
theorem eq_of_eq_on_reps
    {G : Subgroup (Equiv.Perm (Fin n))}
    {rep : BoolSeq n → BoolSeq n}
    (hmem : ∀ z, z ∈ BoolSeq.RightOrbit G (rep z))
    {f g : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) (hg : IsGMap G g)
    (hrep_eq : ∀ z, f (rep z) = g (rep z)) :
    f = g := by
  funext z
  -- z ∈ RightOrbit G (rep z), so f and g agree on z (by eq_on_rightOrbit at rep z).
  exact IsGMap.eq_on_rightOrbit hf hg (hrep_eq z) (hmem z)

end IsGMap

/-! ## MODULE I — Subgroup-level Lem 2 wrapper paper §4.B) -/

namespace IsGMap

variable {n : Nat}

/-- Subgroup-level wrapper for `IsGMap.le_apply`: a G-map sends `Stab_G(x)` into `Stab_G(f x)`. -/
theorem stabilizer_le_image {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) (x : BoolSeq n) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G (f x) := hf.le_apply x

end IsGMap

/-! ## ITER05 PROBE — representative spec and exists-unique theorem -/

namespace BoolSeq

variable {n : Nat}

theorem rep_idem_of_mem_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {rep : BoolSeq n → BoolSeq n}
    (hmem : ∀ z : BoolSeq n, z ∈ RightOrbit G (rep z))
    (hrep : ∀ (z : BoolSeq n) (σ : G), rep (z.rightAct (σ : Equiv.Perm (Fin n))) = rep z)
    (z : BoolSeq n) :
    rep (rep z) = rep z := by
  obtain ⟨σ, hσ⟩ := hmem z
  have h := hrep (rep z) σ
  rw [← hσ] at h
  exact h.symm

theorem extendFromOrbitReps_at_rep
    {G : Subgroup (Equiv.Perm (Fin n))}
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ RightOrbit G (rep z))
    (hle : ∀ z : BoolSeq n, le G (rep z) (target (rep z)))
    (hrep : ∀ (z : BoolSeq n) (σ : G), rep (z.rightAct (σ : Equiv.Perm (Fin n))) = rep z)
    (z : BoolSeq n) :
    extendFromOrbitReps rep target hmem hle (rep z) = target (rep z) := by
  have hidem : rep (rep z) = rep z := rep_idem_of_mem_invariant hmem hrep z
  have hrepr : rep z = (rep (rep z)).rightAct (1 : Equiv.Perm (Fin n)) := by
    rw [hidem, rightAct_one_perm]
  have h := extendFromOrbitReps_eq_of_repr rep target hmem hle (rep z) ⟨1, G.one_mem⟩ hrepr
  rw [h] -- maybe no goals? h is target(rep(rep z))^1
  rw [hidem, rightAct_one_perm]

end BoolSeq

/-! ## MODULE J — BreaksOutside criterion (): replaces false OrbitClosure criterion -/

/-- `f` "breaks" every permutation outside `G`: for each `σ ∉ G`, some `x` witnesses
 `f (x.rightAct σ) ≠ (f x).rightAct σ`. Together with `IsGMap G f` this characterizes
 `Sym f = G` exactly. -/
def BreaksOutside {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), σ ∉ G →
    ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ

namespace BreaksOutside

variable {n : Nat}

/-- Forward: if `f` is a G-map AND breaks every outside permutation, then `Sym f = G`. -/
theorem Sym_eq_of_isGMap {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) (hbreak : BreaksOutside G f) :
    Sym f = G := by
  apply le_antisymm
  · intro σ hσ
    by_contra hnot
    obtain ⟨x, hx⟩ := hbreak σ hnot
    exact hx (hσ x)
  · exact IsGMap.le_Sym hf

/-- Reverse: if `Sym f = G`, then `f` breaks every permutation outside `G`. -/
theorem of_Sym_eq {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (h : Sym f = G) : BreaksOutside G f := by
  classical
  intro σ hσnot
  by_contra hno
  apply hσnot
  rw [← h]
  intro x
  by_contra hx
  exact hno ⟨x, hx⟩

end BreaksOutside

/-- Exact characterization: `Sym f = G ↔ (IsGMap G f ∧ BreaksOutside G f)`. -/
theorem Sym_eq_iff_isGMap_and_breaksOutside {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n} :
    Sym f = G ↔ IsGMap G f ∧ BreaksOutside G f := by
  refine ⟨fun h => ?_, fun h => BreaksOutside.Sym_eq_of_isGMap h.1 h.2⟩
  refine ⟨?_, BreaksOutside.of_Sym_eq h⟩
  rw [← h]; exact isGMap_Sym f

/-- The corrected representability criterion via representative-target assignment + breaking.

 Replaces the false `OrbitClosure G = G` criterion. -/
theorem representable_of_rep_targets_breaksOutside {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ BoolSeq.RightOrbit G (rep z))
    (hle : ∀ z : BoolSeq n, BoolSeq.le G (rep z) (target (rep z)))
    (hrep : ∀ (z : BoolSeq n) (σ : G),
        rep (z.rightAct (σ : Equiv.Perm (Fin n))) = rep z)
    (hbreak : BreaksOutside G
        (BoolSeq.extendFromOrbitReps rep target hmem hle)) :
    Representable G :=
  ⟨BoolSeq.extendFromOrbitReps rep target hmem hle,
   BreaksOutside.Sym_eq_of_isGMap
     (BoolSeq.extendFromOrbitReps_isGMap rep target hmem hle hrep)
     hbreak⟩

-- =============================================================
-- MODULE K — Quotient packaging paper §4: canonical orbit
-- representative via `Quotient.out`, plus paper-looking target
-- assignment over `RightOrbitQuot G`.
-- =============================================================

namespace BoolSeq

variable {n : Nat}

/-- Quotient by the right-orbit setoid: equivalence classes are right `G`-orbits. -/
abbrev RightOrbitQuot (G : Subgroup (Equiv.Perm (Fin n))) :=
  Quotient (rightOrbitSetoid G)

/-- Canonical right-orbit representative: pick the `Quotient.out` of the class. -/
noncomputable def quotientRep
    (G : Subgroup (Equiv.Perm (Fin n))) (z : BoolSeq n) : BoolSeq n :=
  Quotient.out (Quotient.mk (rightOrbitSetoid G) z)

/-- Every `z` lies in the right `G`-orbit of its canonical representative.

 Direct from `Quotient.mk_out`: in our setoid, `r x y := y ∈ RightOrbit G x`,
 and `Quotient.mk_out z : r (Quotient.out ⟦z⟧) z`. -/
theorem quotientRep_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (z : BoolSeq n) :
    z ∈ RightOrbit G (quotientRep G z) :=
  Quotient.mk_out (s := rightOrbitSetoid G) z

/-- The canonical representative is `G`-invariant on the cube. -/
theorem quotientRep_invariant
    (G : Subgroup (Equiv.Perm (Fin n))) (z : BoolSeq n) (σ : G) :
    quotientRep G (z.rightAct (σ : Equiv.Perm (Fin n))) = quotientRep G z := by
  -- It suffices to show `⟦z.rightAct σ⟧ = ⟦z⟧` since `quotientRep = Quotient.out ∘ Quotient.mk`.
  have hsound : Quotient.mk (rightOrbitSetoid G) (z.rightAct (σ : Equiv.Perm (Fin n))) =
      Quotient.mk (rightOrbitSetoid G) z := by
    apply Quotient.sound
    -- Goal under setoid def: `z ∈ RightOrbit G (z.rightAct σ)`.
    -- Use orbit symmetry on the trivial fact `z.rightAct σ ∈ RightOrbit G z`.
    exact rightOrbit_symm (⟨σ, rfl⟩ : z.rightAct (σ : Equiv.Perm (Fin n)) ∈ RightOrbit G z)
  unfold quotientRep
  exact congrArg Quotient.out hsound

/-- Lift a quotient-indexed target assignment to a `BoolSeq`-indexed one by composing with `⟦·⟧`. -/
noncomputable def quotientTargetToRepTarget
    {G : Subgroup (Equiv.Perm (Fin n))}
    (φ : RightOrbitQuot G → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun z => φ (Quotient.mk (rightOrbitSetoid G) z)

/-- At the canonical representative, the lifted target equals `φ ⟦z⟧`.

 Uses `Quotient.out_eq : ⟦Quotient.out q⟧ = q`. -/
theorem quotientTargetToRepTarget_at_rep
    {G : Subgroup (Equiv.Perm (Fin n))}
    (φ : RightOrbitQuot G → BoolSeq n) (z : BoolSeq n) :
    quotientTargetToRepTarget φ (quotientRep G z) =
      φ (Quotient.mk (rightOrbitSetoid G) z) := by
  unfold quotientTargetToRepTarget quotientRep
  exact congrArg φ (Quotient.out_eq (Quotient.mk (rightOrbitSetoid G) z))

end BoolSeq

/-- **Paper-looking representability criterion via quotient targets.**

 Given a target assignment `φ : RightOrbitQuot G → BoolSeq n` whose value
 weakly increases the stabilizer preorder over each class's `Quotient.out`,
 together with the breaking condition on the extended function, the group `G`
 is representable. This is the quotient packaging of
 `representable_of_rep_targets_breaksOutside`. -/
theorem representable_of_quotient_targets_breaksOutside {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (φ : BoolSeq.RightOrbitQuot G → BoolSeq n)
    (hle : ∀ q : BoolSeq.RightOrbitQuot G,
        BoolSeq.le G (Quotient.out q) (φ q))
    (hbreak : BreaksOutside G
        (BoolSeq.extendFromOrbitReps
          (BoolSeq.quotientRep G)
          (BoolSeq.quotientTargetToRepTarget φ)
          (BoolSeq.quotientRep_mem G)
          (by
            intro z
            -- Goal: le G (quotientRep G z) (quotientTargetToRepTarget φ (quotientRep G z))
            -- RHS rewrites to φ ⟦z⟧ via quotientTargetToRepTarget_at_rep.
            -- LHS is by definition Quotient.out ⟦z⟧.
            rw [BoolSeq.quotientTargetToRepTarget_at_rep]
            exact hle (Quotient.mk (BoolSeq.rightOrbitSetoid G) z)))) :
    Representable G :=
  representable_of_rep_targets_breaksOutside
    (BoolSeq.quotientRep G)
    (BoolSeq.quotientTargetToRepTarget φ)
    (BoolSeq.quotientRep_mem G)
    (by
      intro z
      rw [BoolSeq.quotientTargetToRepTarget_at_rep]
      exact hle (Quotient.mk (BoolSeq.rightOrbitSetoid G) z))
    (BoolSeq.quotientRep_invariant G)
    hbreak

-- =============================================================
-- MODULE L — Representative-level breaking paper §4
--
-- Compresses the global `∀ x, …` `BreaksOutside` condition onto
-- orbit representatives `rep z` only. Useful when `f` is built by
-- `extendFromOrbitReps`: outside σ failures can be checked one
-- representative at a time.
-- =============================================================

/-- Breaking condition checked only at orbit representatives.

 For every outside σ, some representative `rep z` witnesses
 `extendFromOrbitReps … ((rep z).rightAct σ) ≠ (target (rep z)).rightAct σ`. -/
def BreaksOutsideOnReps {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ BoolSeq.RightOrbit G (rep z))
    (hle : ∀ z : BoolSeq n, BoolSeq.le G (rep z) (target (rep z))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), σ ∉ G →
    ∃ z : BoolSeq n,
      BoolSeq.extendFromOrbitReps rep target hmem hle ((rep z).rightAct σ) ≠
        (target (rep z)).rightAct σ

namespace BreaksOutside

/-- Representative-level breaking ⇒ global `BreaksOutside`.

 If `f := extendFromOrbitReps rep target hmem hle` breaks every outside σ
 at some representative `rep z`, then it breaks every outside σ at the
 actual witness `x := rep z`. -/
theorem of_rep_breaksOutsideOnReps {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {rep : BoolSeq n → BoolSeq n}
    {target : BoolSeq n → BoolSeq n}
    {hmem : ∀ z : BoolSeq n, z ∈ BoolSeq.RightOrbit G (rep z)}
    {hle : ∀ z : BoolSeq n, BoolSeq.le G (rep z) (target (rep z))}
    (hrep : ∀ (z : BoolSeq n) (σ : G),
        rep (z.rightAct (σ : Equiv.Perm (Fin n))) = rep z)
    (hbreak : BreaksOutsideOnReps G rep target hmem hle) :
    BreaksOutside G (BoolSeq.extendFromOrbitReps rep target hmem hle) := by
  intro σ hσnot
  obtain ⟨z, hz⟩ := hbreak σ hσnot
  refine ⟨rep z, ?_⟩
  intro h
  apply hz
  -- `h : f ((rep z)^σ) = (f (rep z))^σ`
  -- Replace `f (rep z)` by `target (rep z)` via `extendFromOrbitReps_at_rep`.
  have hrepval :
      BoolSeq.extendFromOrbitReps rep target hmem hle (rep z) = target (rep z) :=
    BoolSeq.extendFromOrbitReps_at_rep rep target hmem hle hrep z
  rw [hrepval] at h
  exact h

end BreaksOutside

/-- Representability via representative-level breaking.

 Same signature as `representable_of_rep_targets_breaksOutside` but with
 `BreaksOutsideOnReps` in place of the global `BreaksOutside`. -/
theorem representable_of_rep_targets_breaksOutsideOnReps {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ BoolSeq.RightOrbit G (rep z))
    (hle : ∀ z : BoolSeq n, BoolSeq.le G (rep z) (target (rep z)))
    (hrep : ∀ (z : BoolSeq n) (σ : G),
        rep (z.rightAct (σ : Equiv.Perm (Fin n))) = rep z)
    (hbreak : BreaksOutsideOnReps G rep target hmem hle) :
    Representable G :=
  representable_of_rep_targets_breaksOutside rep target hmem hle hrep
    (BreaksOutside.of_rep_breaksOutsideOnReps hrep hbreak)

/-- Representative-level breaking specialised to the canonical quotient rep
 and quotient target assignment. The required `hle` is the same shape
 as in `representable_of_quotient_targets_breaksOutside`. -/
abbrev BreaksOutsideOnQuotientReps {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (φ : BoolSeq.RightOrbitQuot G → BoolSeq n)
    (hle : ∀ q : BoolSeq.RightOrbitQuot G,
        BoolSeq.le G (Quotient.out q) (φ q)) : Prop :=
  BreaksOutsideOnReps G
    (BoolSeq.quotientRep G)
    (BoolSeq.quotientTargetToRepTarget φ)
    (BoolSeq.quotientRep_mem G)
    (by
      intro z
      rw [BoolSeq.quotientTargetToRepTarget_at_rep]
      exact hle (Quotient.mk (BoolSeq.rightOrbitSetoid G) z))

/-- **Paper-looking representability criterion via quotient targets and
 representative-level breaking.** Strengthens
 `representable_of_quotient_targets_breaksOutside` by only requiring
 the breaking witnesses at canonical representatives `quotientRep G z`. -/
theorem representable_of_quotient_targets_breaksOutsideOnReps {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (φ : BoolSeq.RightOrbitQuot G → BoolSeq n)
    (hle : ∀ q : BoolSeq.RightOrbitQuot G,
        BoolSeq.le G (Quotient.out q) (φ q))
    (hbreak : BreaksOutsideOnQuotientReps G φ hle) :
    Representable G :=
  representable_of_rep_targets_breaksOutsideOnReps
    (BoolSeq.quotientRep G)
    (BoolSeq.quotientTargetToRepTarget φ)
    (BoolSeq.quotientRep_mem G)
    (by
      intro z
      rw [BoolSeq.quotientTargetToRepTarget_at_rep]
      exact hle (Quotient.mk (BoolSeq.rightOrbitSetoid G) z))
    (BoolSeq.quotientRep_invariant G)
    hbreak

-- =============================================================
-- MODULE M — Paper-facing alias + target-witness breaking ()
--
-- (1) `BreaksOutsideOnRepsF` is the paper-mirror variant
-- (`f` vs `f`). Under `hrep` it is equivalent to the canonical
-- target-form `BreaksOutsideOnReps`, but the two surfaces remain
-- separate definitions to avoid silent rename confusion.
--
-- (2) `BreaksOutsideOnRepsTargetWitness` removes
-- `extendFromOrbitReps` from the breaking test entirely: per
-- outside σ, give a representative `rep z` and a `G`-transport
-- `ρ` of `(rep z)^σ` to its canonical representative, then
-- compare two target values directly.
-- =============================================================

/-- Paper-facing representative-level breaking: the global breaking equation
 checked only at representative witnesses. Equivalent to
 `BreaksOutsideOnReps` for `extendFromOrbitReps` under `hrep`. -/
def BreaksOutsideOnRepsF {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ BoolSeq.RightOrbit G (rep z))
    (hle : ∀ z : BoolSeq n, BoolSeq.le G (rep z) (target (rep z))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), σ ∉ G →
    ∃ z : BoolSeq n,
      BoolSeq.extendFromOrbitReps rep target hmem hle ((rep z).rightAct σ) ≠
        (BoolSeq.extendFromOrbitReps rep target hmem hle (rep z)).rightAct σ

/-- The two representative-level surfaces are equivalent under `hrep`. -/
theorem breaksOutsideOnReps_iff_f_form {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {rep : BoolSeq n → BoolSeq n}
    {target : BoolSeq n → BoolSeq n}
    {hmem : ∀ z : BoolSeq n, z ∈ BoolSeq.RightOrbit G (rep z)}
    {hle : ∀ z : BoolSeq n, BoolSeq.le G (rep z) (target (rep z))}
    (hrep : ∀ (z : BoolSeq n) (τ : G),
        rep (z.rightAct (τ : Equiv.Perm (Fin n))) = rep z) :
    BreaksOutsideOnReps G rep target hmem hle ↔
      BreaksOutsideOnRepsF G rep target hmem hle := by
  have hrepval : ∀ z : BoolSeq n,
      BoolSeq.extendFromOrbitReps rep target hmem hle (rep z) = target (rep z) :=
    fun z => BoolSeq.extendFromOrbitReps_at_rep rep target hmem hle hrep z
  constructor
  · -- target-form ⟹ f-form: rewrite `f (rep z) = target (rep z)` in the negated f-form goal.
    intro h σ hσ
    obtain ⟨z, hz⟩ := h σ hσ
    refine ⟨z, ?_⟩
    intro hf
    apply hz
    rw [hrepval z] at hf
    exact hf
  · -- f-form ⟹ target-form: same rewrite, other direction.
    intro h σ hσ
    obtain ⟨z, hz⟩ := h σ hσ
    refine ⟨z, ?_⟩
    intro ht
    apply hz
    rw [hrepval z]
    exact ht

/-- Representability via the paper-facing `f`-form predicate. -/
theorem representable_of_rep_targets_breaksOutsideOnRepsF {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ BoolSeq.RightOrbit G (rep z))
    (hle : ∀ z : BoolSeq n, BoolSeq.le G (rep z) (target (rep z)))
    (hrep : ∀ (z : BoolSeq n) (τ : G),
        rep (z.rightAct (τ : Equiv.Perm (Fin n))) = rep z)
    (hbreak : BreaksOutsideOnRepsF G rep target hmem hle) :
    Representable G :=
  representable_of_rep_targets_breaksOutsideOnReps rep target hmem hle hrep
    ((breaksOutsideOnReps_iff_f_form hrep).mpr hbreak)

/-- Explicit transported-target representative breaking.

 Removes `f := extendFromOrbitReps …` from the breaking test: for each outside
 `σ`, the user supplies a representative `rep z`, a `G`-transport `ρ` of
 `(rep z).rightAct σ` to its canonical representative, and a *target-only*
 mismatch. This is the closest the global criterion comes to a finite
 certificate before quotient-level packaging. -/
def BreaksOutsideOnRepsTargetWitness {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), σ ∉ G →
    ∃ z : BoolSeq n, ∃ ρ : G,
      (rep z).rightAct σ =
        (rep ((rep z).rightAct σ)).rightAct (ρ : Equiv.Perm (Fin n)) ∧
      (target (rep ((rep z).rightAct σ))).rightAct (ρ : Equiv.Perm (Fin n)) ≠
        (target (rep z)).rightAct σ

namespace BreaksOutsideOnReps

/-- Target-witness breaking ⇒ representative-level breaking.

 Uses `extendFromOrbitReps_eq_of_repr` at `z' := (rep z).rightAct σ` with the
 supplied transport `ρ` to rewrite `f ((rep z)^σ)` to `target (rep ((rep z)^σ))^ρ`,
 then propagates the target-only mismatch. -/
theorem of_targetWitness {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    {rep : BoolSeq n → BoolSeq n}
    {target : BoolSeq n → BoolSeq n}
    {hmem : ∀ z : BoolSeq n, z ∈ BoolSeq.RightOrbit G (rep z)}
    {hle : ∀ z : BoolSeq n, BoolSeq.le G (rep z) (target (rep z))}
    (h : BreaksOutsideOnRepsTargetWitness G rep target) :
    BreaksOutsideOnReps G rep target hmem hle := by
  intro σ hσ
  obtain ⟨z, ρ, hρ, hneq⟩ := h σ hσ
  refine ⟨z, ?_⟩
  intro hf
  apply hneq
  -- `f ((rep z)^σ) = (target (rep ((rep z)^σ)))^ρ` via `extendFromOrbitReps_eq_of_repr`.
  have hval :
      BoolSeq.extendFromOrbitReps rep target hmem hle ((rep z).rightAct σ) =
        (target (rep ((rep z).rightAct σ))).rightAct (ρ : Equiv.Perm (Fin n)) :=
    BoolSeq.extendFromOrbitReps_eq_of_repr
      rep target hmem hle ((rep z).rightAct σ) ρ hρ
  rw [hval] at hf
  exact hf

end BreaksOutsideOnReps

/-- Representability via target-only transported-witness breaking.

 The most checkable surface so far: per outside σ, provide a representative
 `rep z`, a transport `ρ`, and verify a target-vs-target inequality. -/
theorem representable_of_rep_targets_targetWitnessBreaking {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (rep : BoolSeq n → BoolSeq n)
    (target : BoolSeq n → BoolSeq n)
    (hmem : ∀ z : BoolSeq n, z ∈ BoolSeq.RightOrbit G (rep z))
    (hle : ∀ z : BoolSeq n, BoolSeq.le G (rep z) (target (rep z)))
    (hrep : ∀ (z : BoolSeq n) (τ : G),
        rep (z.rightAct (τ : Equiv.Perm (Fin n))) = rep z)
    (hbreak : BreaksOutsideOnRepsTargetWitness G rep target) :
    Representable G :=
  representable_of_rep_targets_breaksOutsideOnReps rep target hmem hle hrep
    (BreaksOutsideOnReps.of_targetWitness hbreak)

-- =============================================================
-- MODULE N — Quotient target-witness wrapper ()
--
-- Final paper-looking packaging layer: combines the quotient-rep
-- target assignment surface () with the target-only
-- transported-witness breaking surface paper §3. Removes both
-- `f` and the choice of representative selector from the user-facing
-- certificate body.
-- =============================================================

/-- Quotient-specialized target-witness breaking: same witness surface as
 `BreaksOutsideOnRepsTargetWitness`, instantiated with canonical quotient
 representatives and a quotient-indexed target assignment `φ`. -/
abbrev BreaksOutsideOnQuotientTargetWitness {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (φ : BoolSeq.RightOrbitQuot G → BoolSeq n) : Prop :=
  BreaksOutsideOnRepsTargetWitness G
    (BoolSeq.quotientRep G)
    (BoolSeq.quotientTargetToRepTarget φ)

/-- **Top-level paper-looking criterion.** Quotient-indexed target assignment
 `φ` with stabilizer monotonicity on canonical class representatives, plus a
 target-only transported-witness mismatch for every outside permutation,
 implies representability. -/
theorem representable_of_quotient_targets_targetWitnessBreaking {n : Nat}
    {G : Subgroup (Equiv.Perm (Fin n))}
    (φ : BoolSeq.RightOrbitQuot G → BoolSeq n)
    (hle : ∀ q : BoolSeq.RightOrbitQuot G,
        BoolSeq.le G (Quotient.out q) (φ q))
    (hbreak : BreaksOutsideOnQuotientTargetWitness G φ) :
    Representable G :=
  representable_of_rep_targets_targetWitnessBreaking
    (BoolSeq.quotientRep G)
    (BoolSeq.quotientTargetToRepTarget φ)
    (BoolSeq.quotientRep_mem G)
    (by
      intro z
      rw [BoolSeq.quotientTargetToRepTarget_at_rep]
      exact hle (Quotient.mk (BoolSeq.rightOrbitSetoid G) z))
    (BoolSeq.quotientRep_invariant G)
    hbreak

end PermGroupBoolean

/-
# Q2fpf/Consumer.lean — Consumer bridges (Layer 1 complete after 2026-07-02 W2)

Author: 八千代 (Yachiyo)
Date: 2026-07-02
Trigger: Noi 2026-07-02 audit (`2026-07-02-noi-reply-yachiyo-q2fpf-layer1.md`)
recommended immediate Bridge 1 discharge; 5-helper skeleton supplied.
This file implements them and closes Bridge 1.

## Two Consumer bridges

```text
Representable G
  → KActExact G                       [Bridge 1: `kActExact_of_representable`]  ← this file
  → RecoverableActiveBaseSelection G  [FPFActiveQCert + QCertRecoverabilityHypothesis]
  → FPFRepresentable G                [Bridge 2: `fpfRepresentable_of_recoverableActiveBaseSelection`]
```

## Bridge 1 discharge (Noi §3 case-analysis A/B/C)

The proof follows Noi's §3 case-analysis exactly:

Given `σ ∈ outsideStab G` that preserves every active FPF `G`-label, exhibit
`σ ∈ Sym f₀` for the exact representative `f₀` with `Sym f₀ = G`.

Split every `y : BoolSeq n` into `y ∈ F_G` vs `y ∈ C`. On the outside part
(`y ∈ C`), further case-split `f₀ y`:

- **Case A** — `f₀ x ∈ F_G`: by G-equivariance + transitivity, `f₀(O) = {p}`
  constant into `F_G`. Complement label on `O` gives σ preserves `O` setwise
  (Helper 2); σ ∈ U fixes p; so `f₀` is preserved on `O`.

- **Case B** — `f₀ x = x`: Helper 3 (fixed-point-in-transitive-orbit ⇒
  identity-on-orbit) gives `f₀|O = id`. Complement label forces σ preserves
  `O` setwise; identity graph auto-preserved.

- **Case C** — `f₀ x ∉ F_G` and `f₀ x ≠ x`: `f₀|O` extends to an
  `ActiveFPFLabel` (FPF by Helper 3 contrapositive; active by hypothesis).
  Preservation follows directly from `hAllPreserve` on this label.

On the reservoir (`y ∈ F_G`), σ ∈ U fixes `y` pointwise, and `f₀ y ∈ F_G`
(Helper 5 — exact rep maps `F_G → F_G` because `G ≤ Sym f₀`).

## Bridge 2 (Layer 1)

`RecoverableActiveBaseSelection G := FPFRepresentable G` at Layer 1, so
Bridge 2 is `id`.
-/

import PermGroupBoolean.Q2fpf.Definitions
import PermGroupBoolean.Q2fpf.QCert
import PermGroupBoolean.Q2fpf.TailSpec
import PermGroupBoolean.Q2fpf.Bridge2
import PermGroupBoolean.Q2fpf.TailSpecDischarge

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-! ### Section H — 5 helper lemmas (Noi handoff §3.5 skeleton) -/

/-- **Helper 5** (`representable_function_maps_F_to_F`): if `f` is a `G`-map
(in particular an exact representative), then it maps `fullyFixed G` into
itself. -/
theorem gmap_maps_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) {y : BoolSeq n} (hy : y ∈ fullyFixed G) :
    f y ∈ fullyFixed G := by
  intro σ hσG
  -- (f y).rightAct σ = f (y.rightAct σ) = f y  (since y ∈ F_G ⇒ y.rightAct σ = y)
  have hys : y.rightAct σ = y := hy σ hσG
  have hstep : f (y.rightAct σ) = (f y).rightAct σ := hf σ hσG y
  rw [hys] at hstep
  exact hstep.symm

/-- Auxiliary: an exact representative of `G` (i.e. `Sym f = G`) is in particular
a `G`-map (via `G ≤ Sym f`). -/
theorem isGMap_of_Sym_eq {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} (hSym : Sym f = G) : IsGMap G f := by
  intro σ hσG x
  have : σ ∈ Sym f := by rw [hSym]; exact hσG
  exact this x

/-- **Helper 3** (`equivariant_transitive_fixedPoint_implies_identity`):
if `α : BoolSeq n → BoolSeq n` is `G`-equivariant on a transitive `G`-set
`O` and fixes one point of `O`, then it fixes every point of `O`. -/
theorem gequivariant_transitive_orbit_fixed_all
    {G : Subgroup (Equiv.Perm (Fin n))} {α : BoolSeq n → BoolSeq n}
    {O : Set (BoolSeq n)}
    (hEquiv : ∀ σ ∈ G, ∀ x ∈ O, α (x.rightAct σ) = (α x).rightAct σ)
    (hInv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hTrans : ∀ x ∈ O, ∀ y ∈ O, ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)))
    {x : BoolSeq n} (hxO : x ∈ O) (hFix : α x = x)
    {y : BoolSeq n} (hyO : y ∈ O) :
    α y = y := by
  obtain ⟨σ, hσeq⟩ := hTrans x hxO y hyO
  -- y = x.rightAct σ.
  -- α y = α (x.rightAct σ) = (α x).rightAct σ = x.rightAct σ = y.
  calc α y
      = α (x.rightAct (σ : Equiv.Perm (Fin n))) := by rw [hσeq]
    _ = (α x).rightAct (σ : Equiv.Perm (Fin n)) := hEquiv σ σ.property x hxO
    _ = x.rightAct (σ : Equiv.Perm (Fin n)) := by rw [hFix]
    _ = y := hσeq.symm

/-- **Helper 4** (`equivariant_transitive_hits_fullyFixed_implies_constant`):
if `α : BoolSeq n → BoolSeq n` is `G`-equivariant on a transitive `G`-set
`O` and sends one point `x ∈ O` into `F_G`, then `α` is constantly `α x` on `O`. -/
theorem gequivariant_transitive_orbit_hits_fullyFixed_constant
    {G : Subgroup (Equiv.Perm (Fin n))} {α : BoolSeq n → BoolSeq n}
    {O : Set (BoolSeq n)}
    (hEquiv : ∀ σ ∈ G, ∀ x ∈ O, α (x.rightAct σ) = (α x).rightAct σ)
    (hTrans : ∀ x ∈ O, ∀ y ∈ O, ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)))
    {x : BoolSeq n} (hxO : x ∈ O) (hFixed : α x ∈ fullyFixed G)
    {y : BoolSeq n} (hyO : y ∈ O) :
    α y = α x := by
  obtain ⟨σ, hσeq⟩ := hTrans x hxO y hyO
  -- α y = α (x.rightAct σ) = (α x).rightAct σ = α x  (since α x ∈ F_G).
  calc α y
      = α (x.rightAct (σ : Equiv.Perm (Fin n))) := by rw [hσeq]
    _ = (α x).rightAct (σ : Equiv.Perm (Fin n)) := hEquiv σ σ.property x hxO
    _ = α x := hFixed (σ : Equiv.Perm (Fin n)) σ.property

/-- Every Boolean sequence differs from its bitwise complement (needs `n ≥ 1`
which is captured by `NeZero n`). -/
theorem consumer_complement_ne_self [NeZero n] (x : BoolSeq n) :
    x.complement ≠ x := by
  intro h
  have i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hi := congrFun h i
  -- BoolSeq.complement x i = !(x i) ≠ x i
  simp [BoolSeq.complement] at hi

/-- `(x.rightAct σ).complement = x.complement.rightAct σ` — complement
commutes with the paper right action pointwise. -/
theorem consumer_complement_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).complement = x.complement.rightAct σ := by
  funext i; simp [BoolSeq.complement, BoolSeq.rightAct]

/-- If `x ∉ fullyFixed G`, then `x.complement ∉ fullyFixed G` as well: any `g`
that moves `x` also moves `x.complement`. -/
theorem complement_not_fullyFixed_of_not_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n}
    (hx : x ∉ fullyFixed G) :
    x.complement ∉ fullyFixed G := by
  intro hcx
  apply hx
  intro σ hσG
  have hcxs : x.complement.rightAct σ = x.complement := hcx σ hσG
  -- (x^σ).complement = (x.complement)^σ = x.complement.
  -- So x^σ = (x.complement)^σ.complement.complement = x.complement.complement = x.
  have hswap := consumer_complement_rightAct x σ
  -- (x.rightAct σ).complement = x.complement.rightAct σ = x.complement.
  rw [hcxs] at hswap
  -- hswap : (x.rightAct σ).complement = x.complement.
  -- Apply complement to both sides: (x.rightAct σ) = x.
  have h := congrArg BoolSeq.complement hswap
  simp [BoolSeq.complement_complement] at h
  exact h

/-- **Helper 1** (`complementLabel_active_fpf_on_outside_orbit`):
the complement map `x ↦ x.complement` on an outside transitive `G`-orbit `O`
gives an `ActiveFPFLabel G` with source `O`. -/
noncomputable def complementLabel [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))} (O : Set (BoolSeq n))
    (hOut : O ⊆ (fullyFixed G)ᶜ)
    (hInv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hTrans : ∀ x ∈ O, ∀ y ∈ O, ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)))
    (hNonempty : O.Nonempty) : ActiveFPFLabel G where
  source := O
  label := BoolSeq.complement
  source_outside := hOut
  source_invariant := hInv
  source_transitive := hTrans
  equivariant := by
    intro σ _ x _
    exact (consumer_complement_rightAct x σ).symm
  fpf := by
    intro x _
    exact consumer_complement_ne_self x
  active := by
    obtain ⟨x, hxO⟩ := hNonempty
    refine ⟨x, hxO, ?_⟩
    have hxC : x ∈ (fullyFixed G)ᶜ := hOut hxO
    exact complement_not_fullyFixed_of_not_fullyFixed hxC

/-- **Helper 2** (`preserves_complementLabel_source`): `preservesLabel` of a
`complementLabel` is exactly the setwise-preservation of `O`. -/
theorem source_preserved_of_preservesLabel_complement [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))} {O : Set (BoolSeq n)}
    (hOut : O ⊆ (fullyFixed G)ᶜ)
    (hInv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hTrans : ∀ x ∈ O, ∀ y ∈ O, ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)))
    (hNonempty : O.Nonempty)
    {σ : Equiv.Perm (Fin n)}
    (hPres : preservesLabel (complementLabel O hOut hInv hTrans hNonempty) σ) :
    ∀ x ∈ O, x.rightAct σ ∈ O :=
  hPres.1

/-! ### Section L — `f₀|O` as an `ActiveFPFLabel` (Case C construction)

If `f₀` is `G`-equivariant and `x ∈ O` (transitive outside orbit) satisfies
`f₀ x ∉ F_G` **and** `f₀ x ≠ x`, then `f₀|O` extends to an `ActiveFPFLabel`.
-/

/-- **Helper (Case C)**: construct `ActiveFPFLabel` from `f₀|O` when the orbit
representative `x` satisfies both non-fixed-point and non-fully-fixed image. -/
noncomputable def f0AsLabel_on_orbit
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f) (O : Set (BoolSeq n))
    (hOut : O ⊆ (fullyFixed G)ᶜ)
    (hInv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (hTrans : ∀ x ∈ O, ∀ y ∈ O, ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)))
    {x : BoolSeq n} (hxO : x ∈ O)
    (hNoFix : f x ≠ x) (hOutside : f x ∉ fullyFixed G) :
    ActiveFPFLabel G where
  source := O
  label := f
  source_outside := hOut
  source_invariant := hInv
  source_transitive := hTrans
  equivariant := by
    intro σ hσG y _
    exact hGmap σ hσG y
  fpf := by
    -- FPF via Helper 3 contrapositive: if some z ∈ O had f z = z, then f x = x too.
    intro y hyO hFy
    apply hNoFix
    -- Reduce hEquiv to the O-restricted signature Helper 3 expects.
    have hEquivRestrict :
        ∀ σ ∈ G, ∀ z ∈ O, f (z.rightAct σ) = (f z).rightAct σ := by
      intro σ hσG z _; exact hGmap σ hσG z
    -- Apply Helper 3 with roles y ↔ x: fixed at y, deduce fixed at x.
    exact
      gequivariant_transitive_orbit_fixed_all
        hEquivRestrict hInv hTrans hyO hFy hxO
  active := ⟨x, hxO, hOutside⟩

/-! ### Section B1 — Bridge 1 main proof -/

/-- **Consumer bridge 1 (STATUS: `[✓ CLOSED]` — Layer 1 complete after 2026-07-02 W2).**

`Representable G → KActExact G`. Follows Noi §3 case-analysis A/B/C: for each
`σ ∈ outsideStab G` preserving every active FPF `G`-equivariant label, show
`σ ∈ Sym f₀` for the exact representative `f₀`, hence `σ ∈ G` by `Sym f₀ = G`.

The proof case-splits `y : BoolSeq n` on `y ∈ F_G` vs `y ∈ C`, then on the
outside part further case-splits `f₀ y ∈ F_G ? f₀ y = y ? both fail`. Case C
uses `f0AsLabel_on_orbit` to promote `f₀|O` to an `ActiveFPFLabel`. Cases A/B
use `complementLabel` to force `σ` to preserve the outside orbit setwise. -/
theorem kActExact_of_representable [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRep : Representable G) :
    KActExact G := by
  obtain ⟨f₀, hSym⟩ := hRep
  have hGmap : IsGMap G f₀ := isGMap_of_Sym_eq hSym
  intro σ hσU hAllPres
  -- Show σ ∈ Sym f₀; then Sym f₀ = G gives σ ∈ G.
  suffices h : σ ∈ Sym f₀ by rw [hSym] at h; exact h
  intro y
  -- goal: f₀ (y.rightAct σ) = (f₀ y).rightAct σ
  by_cases hyF : y ∈ fullyFixed G
  · -- Reservoir case: σ ∈ U fixes y pointwise; f₀ y ∈ F_G (Helper 5) so σ fixes f₀ y.
    have hyσ : y.rightAct σ = y := hσU y hyF
    have hf0yF : f₀ y ∈ fullyFixed G := gmap_maps_fullyFixed hGmap hyF
    have hf0yσ : (f₀ y).rightAct σ = f₀ y := hσU (f₀ y) hf0yF
    rw [hyσ, hf0yσ]
  · -- Outside case: y ∈ C. Set O := G · y (the right orbit of y under G).
    set O : Set (BoolSeq n) := BoolSeq.RightOrbit G y with hO_def
    have hyO : y ∈ O := BoolSeq.self_mem_rightOrbit G y
    -- hOut: O ⊆ (fullyFixed G)ᶜ. If z = y^γ ∈ F_G, then y ∈ F_G by right-conjugating.
    have hOut : O ⊆ (fullyFixed G)ᶜ := by
      rintro z ⟨γ, rfl⟩ hzF
      apply hyF
      intro τ hτG
      -- Use ρ := γ * τ * γ⁻¹  (conjugate); (y^γ)^(γ⁻¹ τ γ) = y^γ ⇒ y^τ = y.
      -- But it's simpler: z ∈ F_G means ∀ ρ ∈ G, z^ρ = z. Apply at ρ = γ⁻¹ τ γ ∈ G.
      have hρG : (γ : Equiv.Perm (Fin n))⁻¹ * τ * (γ : Equiv.Perm (Fin n)) ∈ G :=
        G.mul_mem (G.mul_mem (G.inv_mem γ.property) hτG) γ.property
      have hzρ : (y.rightAct (γ : Equiv.Perm (Fin n))).rightAct
                   ((γ : Equiv.Perm (Fin n))⁻¹ * τ * (γ : Equiv.Perm (Fin n)))
                 = y.rightAct (γ : Equiv.Perm (Fin n)) :=
        hzF _ hρG
      -- Combine: (y^γ)^(γ⁻¹ τ γ) = y^(γ * γ⁻¹ * τ * γ) = y^(τ * γ).
      have hlift : y.rightAct ((γ : Equiv.Perm (Fin n)) *
                    ((γ : Equiv.Perm (Fin n))⁻¹ * τ * (γ : Equiv.Perm (Fin n))))
                    = y.rightAct (γ : Equiv.Perm (Fin n)) := by
        rw [BoolSeq.rightAct_mul]; exact hzρ
      have hgrp : (γ : Equiv.Perm (Fin n)) *
                  ((γ : Equiv.Perm (Fin n))⁻¹ * τ * (γ : Equiv.Perm (Fin n)))
                  = τ * (γ : Equiv.Perm (Fin n)) := by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hgrp] at hlift
      -- hlift : y^(τ * γ) = y^γ. Apply γ⁻¹ to both sides.
      have hApp := congrArg (fun w => w.rightAct (γ : Equiv.Perm (Fin n))⁻¹) hlift
      simp only [← BoolSeq.rightAct_mul] at hApp
      have hL : τ * (γ : Equiv.Perm (Fin n)) * (γ : Equiv.Perm (Fin n))⁻¹ = τ := by
        rw [mul_assoc, mul_inv_cancel, mul_one]
      have hR : (γ : Equiv.Perm (Fin n)) * (γ : Equiv.Perm (Fin n))⁻¹ = 1 :=
        mul_inv_cancel _
      rw [hL, hR, BoolSeq.rightAct_one_perm] at hApp
      exact hApp
    -- hInv: setwise-invariance under G.
    have hInv : ∀ z ∈ O, ∀ τ ∈ G, z.rightAct τ ∈ O := by
      rintro z ⟨γ, rfl⟩ τ hτG
      refine ⟨γ * ⟨τ, hτG⟩, ?_⟩
      have hcoe : ((γ * ⟨τ, hτG⟩ : G) : Equiv.Perm (Fin n)) =
                  (γ : Equiv.Perm (Fin n)) * τ := rfl
      rw [hcoe, BoolSeq.rightAct_mul]
    -- hTrans: transitivity within O.
    have hTrans : ∀ z ∈ O, ∀ w ∈ O,
        ∃ ρ : G, w = z.rightAct (ρ : Equiv.Perm (Fin n)) := by
      rintro z ⟨γ, rfl⟩ w ⟨δ, rfl⟩
      refine ⟨γ⁻¹ * δ, ?_⟩
      -- goal: y^δ = (y^γ)^((γ⁻¹ * δ : G) : Perm)
      have hcoe : ((γ⁻¹ * δ : G) : Equiv.Perm (Fin n)) =
                  (γ : Equiv.Perm (Fin n))⁻¹ * (δ : Equiv.Perm (Fin n)) := rfl
      rw [hcoe]
      -- RHS = y.rightAct (γ * (γ⁻¹ * δ)) = y.rightAct δ (after group cancel).
      rw [← BoolSeq.rightAct_mul]
      have hgrp : (γ : Equiv.Perm (Fin n)) *
                  ((γ : Equiv.Perm (Fin n))⁻¹ * (δ : Equiv.Perm (Fin n)))
                  = (δ : Equiv.Perm (Fin n)) := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      rw [hgrp]
    -- Now σ preserves complement label on O ⇒ σ preserves O setwise.
    have hONonempty : O.Nonempty := ⟨y, hyO⟩
    have hCLpres : preservesLabel (complementLabel O hOut hInv hTrans hONonempty) σ :=
      hAllPres _
    have hσO : ∀ z ∈ O, z.rightAct σ ∈ O :=
      source_preserved_of_preservesLabel_complement hOut hInv hTrans hONonempty hCLpres
    have hyσO : y.rightAct σ ∈ O := hσO y hyO
    -- Case-split on f₀ y.
    by_cases hFy : f₀ y ∈ fullyFixed G
    · -- Case A: f₀ y ∈ F_G. Then f₀|O ≡ f₀ y (constant), and σ ∈ U fixes f₀ y.
      have hf0yσ : (f₀ y).rightAct σ = f₀ y := hσU (f₀ y) hFy
      have hConst : f₀ (y.rightAct σ) = f₀ y := by
        have hEquivRestrict :
            ∀ τ ∈ G, ∀ z ∈ O, f₀ (z.rightAct τ) = (f₀ z).rightAct τ := by
          intro τ hτG z _; exact hGmap τ hτG z
        exact gequivariant_transitive_orbit_hits_fullyFixed_constant
          hEquivRestrict hTrans hyO hFy hyσO
      rw [hConst, hf0yσ]
    · -- f₀ y ∉ F_G. Sub-case on f₀ y = y or not.
      by_cases hFix : f₀ y = y
      · -- Case B: f₀ y = y. Then f₀|O = id. σ preserves O ⇒ f₀ (y^σ) = y^σ = (f₀ y)^σ.
        have hIdOnO : ∀ z ∈ O, f₀ z = z := by
          intro z hzO
          have hEquivRestrict :
              ∀ τ ∈ G, ∀ w ∈ O, f₀ (w.rightAct τ) = (f₀ w).rightAct τ := by
            intro τ hτG w _; exact hGmap τ hτG w
          exact
            gequivariant_transitive_orbit_fixed_all
              hEquivRestrict hInv hTrans hyO hFix hzO
        have hFyσ : f₀ (y.rightAct σ) = y.rightAct σ := hIdOnO _ hyσO
        rw [hFyσ, hFix]
      · -- Case C: f₀ y ≠ y and f₀ y ∉ F_G. Promote f₀|O to an ActiveFPFLabel.
        set αf := f0AsLabel_on_orbit hGmap O hOut hInv hTrans hyO hFix hFy with hαf
        have hαfPres : preservesLabel αf σ := hAllPres αf
        -- The label-equation component gives us exactly what we need.
        have hEq : αf.label (y.rightAct σ) = (αf.label y).rightAct σ :=
          hαfPres.2 y hyO
        -- Unfold αf.label = f₀.
        exact hEq

/-! ### Section B2 — Bridge 2 (Layer 3 W6b: theorem via TailSpec + Bridge2)

At Layer 1 (W1) `RecoverableActiveBaseSelection G := FPFRepresentable G`
was a definitional identity, making Bridge 2 trivial `id`. At Layer 2 (W3)
the definition became a `∃`-form Prop (labels unused, W3 semantic gap).
At Layer 2 W4 the definition became the current real semantics (labels
determine residualGraph via `residualGraphOf`).

At Layer 3 W6b, Bridge 2 became a **theorem**
`recoverable_to_fpfRepresentable`, derived from:

- `TailSpec G` — the tail-side interface
- `recoverable_to_fpfRepresentable_from_tailSpec` theorem (Bridge2.lean)
  — the residual-side construction via `finalPiecewise` + Sym / FPF proofs

W22a discharged the `TailSpec G` existence obligation in
`TailSpecDischarge.lean`, and round39c removed the deprecated fallback axiom
from `TailSpec.lean`. -/

/-- **Consumer bridge 2 (STATUS: Layer 3 W22a theorem via TailSpecDischarge).**

Derives `FPFRepresentable G` from `RecoverableActiveBaseSelection G` by
combining the proved `tailSpec_of_group G` wrapper (TailSpecDischarge.lean) with
the piecewise construction `recoverable_to_fpfRepresentable_from_tailSpec`
(Bridge2.lean).

Was an opaque axiom in W3-W5-W6a; W6b promoted it to a theorem using
`TailSpec G`. W22a discharged the tail construction; round39c removed the
now-unused axiom declaration. -/
theorem fpfRepresentable_of_recoverableActiveBaseSelection
    {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (h : RecoverableActiveBaseSelection G) :
    FPFRepresentable G := by
  classical
  exact recoverable_to_fpfRepresentable_from_tailSpec
    (tailSpec_of_group G) h

end PermGroupBoolean.Q2fpf

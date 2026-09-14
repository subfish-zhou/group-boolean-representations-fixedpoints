/-
# Q2B2.CertificatesExt — External-axiom-backed wrapper theorems (zero-parameter forms)

**Refactor 2026-07-03 (subfish "抽出 Externals/ 文件夹" 指令):**

This file lives **downstream** of `PermGroupBoolean.Externals` and
provides *zero-parameter* wrapper theorems for the DMH/Babai/GK/Mathieu/
Whitney externals. The corresponding `Q2B2.Certificates` theorems still
take an explicit hypothesis parameter (backward-compat); the theorems
here instead consume `Externals.*_axiom` directly, so callers no
longer need to plumb any hypothesis through.

## Naming convention

Each theorem here retains the same statement as its
`Q2B2.Certificates` counterpart, but is renamed with a `'` suffix (or
qualified via this new namespace) to avoid overriding the old symbol.

## Axiom cone

Every theorem here has axiom cone
`[propext, Classical.choice, Quot.sound] ∪ { Externals.<one axiom> }`.

The corresponding `#print axioms` output for `q2fpf_theorem` /
`q2nono_conditional` (after the caller migration) will list the
`Externals` axioms explicitly.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates
import PermGroupBoolean.Externals

namespace PermGroupBoolean.Q2nono.Q2B2.Cert

open PermGroupBoolean.Externals

universe u

/-! ### External #1 — DMH/Seress primitive trichotomy -/

/-- **DMH/Seress primitive distinguishing trichotomy (zero-parameter form)** —
Devillers–Morgan–Harper (2019, Thm 1) + Seress (1997, Thm 2).

Backed by `Externals.DMH.DMH_primitive_trichotomy_axiom`. -/
theorem DMH_primitive_trichotomy'
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    MulAction.IsPreprimitive Q Ω₀ →
      Q = ⊤ ∨
      Q = alternatingGroup Ω₀ ∨
      InDMHFiniteExceptionList Q ∨
      HasRegularSet Q :=
  DMH.DMH_primitive_trichotomy_axiom Q

/-- **DMH exception-list B2 routing (zero-parameter form)** —
Sage/nauty side table encoded as
`Externals.DMH.DMH_exception_list_B2_routing_axiom`. -/
theorem DMH_exception_list_B2_routed'
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    InDMHFiniteExceptionList Q → DMHExceptionB2Routed Q := by
  intro hQ
  exact DMH.DMH_exception_list_B2_routing_axiom (Ω₀ := Ω₀) Q
    (DMH_exception_list_B2_external (Ω₀ := Ω₀) Q hQ)

/-! ### External #2 — Babai DRR -/

/-- **Babai's directed regular representation theorem (zero-parameter form)** —
Babai (1980, Period. Math. Hungar. 11, Thm 2.1).

Backed by `Externals.Babai.Babai_DRR_axiom`. -/
theorem Babai_DRR'
    (R : Type u) [Fintype R] [Group R] [DecidableEq R] :
    BabaiDRRConclusion R :=
  Babai.Babai_DRR_axiom R

/-! ### External #3 — Grech–Kisielewicz / Dalla Volta–Siemons -/

/-- **GK/DVS primitive Boolean-relation dichotomy (zero-parameter form)** —
Grech–Kisielewicz (2019, arXiv:1907.06549v3, Thm 6.1)
+ Dalla Volta–Siemons (2012).

Backed by `Externals.GK.GK_primitive_bool_relation_dichotomy_axiom`. -/
theorem GK_primitive_bool_relation_dichotomy'
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    MulAction.IsPreprimitive Q Ω₀ →
      GKPrimitiveBoolRelationDichotomyConclusion Q :=
  GK.GK_primitive_bool_relation_dichotomy_axiom Q

/-- **GK exception-list B2 routing (zero-parameter form)** —
Sage/nauty side table encoded as
`Externals.GK.GK_exception_list_B2_routing_axiom`. -/
theorem GK_exception_B2_routed'
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    InGKBooleanRelationExceptionList Q → GKExceptionB2Routed Q := by
  intro hQ
  exact GK.GK_exception_list_B2_routing_axiom (Ω₀ := Ω₀) Q
    (GK_exception_B2_external (Ω₀ := Ω₀) Q hQ)

/-! ### External #4 — Mathieu smaller-tail routing -/

/-- **Mathieu smaller-tail B2 routing (zero-parameter form)** —
Sage/nauty side table encoded as
`Externals.Mathieu.Mathieu_tail_B2_routing_axiom`. -/
theorem Mathieu_tail_B2_certificates' :
    MathieuTailB2Routed 11 MathieuM11 ∧
    MathieuTailB2Routed 12 MathieuM12 ∧
    MathieuTailB2Routed 22 MathieuM22 := by
  rcases Mathieu_tail_B2_external with ⟨h11, h12, h22⟩
  exact ⟨Mathieu.Mathieu_tail_B2_routing_axiom 11 MathieuM11 h11,
    Mathieu.Mathieu_tail_B2_routing_axiom 12 MathieuM12 h12,
    Mathieu.Mathieu_tail_B2_routing_axiom 22 MathieuM22 h22⟩

/-! ### External #5 — Whitney line-graph -/

/-- **Whitney line-graph reconstruction theorem (zero-parameter form)** —
Whitney (1932, Amer. J. Math. 54, 150–168).

Backed by `Externals.Whitney.Whitney_line_graph_axiom`. -/
theorem Whitney_line_graph' : WhitneyLineGraphReconstructionStatement :=
  Whitney.Whitney_line_graph_axiom

/-! ### Bulk hypothesis-recovery helpers

For callers that still consume the pre-refactor hypothesis shapes, we
package the corresponding hypothesis (`DMHPrimitiveTrichotomyHypothesis`,
`BabaiDRRHypothesis`, etc.) as a zero-parameter theorem backed by the
external axiom. This lets a caller like

```
theorem q2fpf_theorem (hQCert : ...) := ...
```

be rewritten as

```
theorem q2fpf_theorem := ...  -- inlines Cert.qcertHypothesis_from_ext
```

without touching the internal proof term. -/

/-- The DMH primitive-trichotomy hypothesis, discharged from the external axiom. -/
theorem dmhHypothesis_from_ext : DMHPrimitiveTrichotomyHypothesis.{u} :=
  fun Q hprim => DMH.DMH_primitive_trichotomy_axiom Q hprim

/-- The DMH exception-list B2 routing hypothesis, discharged from the external axiom. -/
theorem dmhRoutingHypothesis_from_ext : DMHExceptionB2RoutingHypothesis.{u} :=
  fun Q hpub => DMH.DMH_exception_list_B2_routing_axiom Q hpub

/-- The Babai-DRR hypothesis, discharged from the external axiom. -/
theorem babaiHypothesis_from_ext : BabaiDRRHypothesis.{u} :=
  fun R => Babai.Babai_DRR_axiom R

/-- The GK/DVS primitive-dichotomy hypothesis, discharged from the external axiom. -/
theorem gkHypothesis_from_ext : GKPrimitiveBoolRelationDichotomyHypothesis.{u} :=
  fun Q hprim => GK.GK_primitive_bool_relation_dichotomy_axiom Q hprim

/-- The GK exception-list B2 routing hypothesis, discharged from the external axiom. -/
theorem gkRoutingHypothesis_from_ext : GKExceptionB2RoutingHypothesis.{u} :=
  fun Q hpub => GK.GK_exception_list_B2_routing_axiom Q hpub

/-- The Mathieu-tail B2 routing hypothesis, discharged from the external axiom. -/
theorem mathieuRoutingHypothesis_from_ext : MathieuTailB2RoutingHypothesis :=
  fun n G hpub => Mathieu.Mathieu_tail_B2_routing_axiom n G hpub

/-- The Whitney line-graph reconstruction hypothesis, discharged from the external axiom. -/
theorem whitneyHypothesis_from_ext : WhitneyLineGraphHypothesis :=
  Whitney.Whitney_line_graph_axiom

end PermGroupBoolean.Q2nono.Q2B2.Cert

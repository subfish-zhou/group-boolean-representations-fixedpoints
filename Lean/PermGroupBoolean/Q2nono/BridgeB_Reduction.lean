/-
# Q2nono ← Bridge B reduction (Round 31b landing)

Author: 八千代 (Yachiyo)
Date: 2026-07-03
Trigger: codex-cli round 31b (proc_b4f2c9a80af1) analysis at
  `comms/outbox/2026-07-03-yachiyo-q2nono-r31b-fpfnono-analysis.md`
  identified the exact Bridge B target and provided the Lean composition
  skeleton reducing `Q2NonoConjecture` to `FPFToNoNoBridge`.

## What this file lands

The **conditional** Q2nono closure via a single hypothesis
`FPFToNoNoBridge`, using the closed Q2 dichotomy from
`Q2/TailFSurgeryAssemble.lean:145` and Q2nono's `NoNoRepresentable` branch.

If Bridge B is supplied — either as a full theorem, as an augmented pointwise
variant (`OrbitSurgeryCutForFPFWitness`, see `FPFBridge_Attack.lean`), or as a
classification-driven closure — Q2nono follows immediately.

## Named target

```lean
def FPFToNoNoBridge : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → FPFRepresentable G → NoNoRepresentable G
```

This is the single remaining paper-side/deep-math obligation for Q2nono.
Round 31b's `OrbitSurgeryCutForFPFWitness` is one Lean-mechanized route
to close it; other routes include structural classification via the
`Round28StructuralNoNoClosure` (already covering top / cyclic / product /
padding / conjugate / lift closures).

## Axiom status

The main theorem `Q2NonoConjecture_of_FPFToNoNoBridge` is a **hypothesis-
parameterized conditional**, not a claim that Bridge B is closed. Its cone is
`[propext, Classical.choice, Quot.sound]` — no project axiom, no `sorry`.

The corresponding "if we had the pointwise orbit-surgery cut" variant is also
recorded here, matching the exact skeleton codex round 31b handed back.
-/

import PermGroupBoolean.Q2nono.Statement
import PermGroupBoolean.Q2nono.FPFBridge_Attack
import PermGroupBoolean.Q2.TailFSurgeryAssemble

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-- The paper's Bridge B, isolated as a Prop-level named hypothesis. -/
def FPFToNoNoBridge : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → FPFRepresentable G → NoNoRepresentable G

/-- **Q2nono is closed conditional on Bridge B.**

Given the paper Bridge B (`FPFRepresentable G → NoNoRepresentable G` for every
nontrivial `G ≤ Perm(Fin n)`), the Q2nono conjecture follows by composing
with the Q2 dichotomy (`representable_imp_fpf_or_nono_representable`).

Cone: `[propext, Classical.choice, Quot.sound]`. No new axiom, no `sorry`. -/
theorem Q2NonoConjecture_of_FPFToNoNoBridge
    (hBridge : FPFToNoNoBridge) :
    Q2NonoConjecture := by
  intro n hn G hne hRep
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : DecidableEq (Equiv.Perm (Fin n)) := Classical.decEq _
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G := G) hRep with hFPF | hNoNo
  · exact hBridge G hne hFPF
  · exact hNoNo

/-- Codex round 31b's uniform-orbit-surgery-upper-cut variant: if for every
FPF exact witness `f : BoolSeq n → BoolSeq n` there exists a moved orbit
whose identity-overwriting keeps the exact symmetry, then Bridge B holds. -/
def UniformOrbitSurgeryUpperCut : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ →
    ∀ f : BoolSeq n → BoolSeq n,
      Sym f = G → FixedPointFree f →
      ∃ a : BoolSeq n,
        (∃ σ : Equiv.Perm (Fin n),
          σ ∈ G ∧ σ ≠ 1 ∧ a.rightAct σ ≠ a) ∧
        FPFBridge.OrbitSurgeryUpperBound G a f

/-- Uniform orbit-surgery upper cut ⇒ Bridge B (codex round 31b skeleton). -/
theorem fpfToNoNoBridge_of_uniformOrbitSurgeryUpperCut
    (hCut : UniformOrbitSurgeryUpperCut) :
    FPFToNoNoBridge := by
  intro n hn G hne hFPF
  rcases hFPF with ⟨f, hSym, hfpf⟩
  rcases hCut G hne f hSym hfpf with ⟨a, hmove, hupper⟩
  exact FPFBridge.noNoRepresentable_of_FPF_witness_orbitSurgeryUpperBound
    (G := G) (a := a) (f := f) hSym hfpf hmove hupper

/-- **Composed reduction**: Uniform orbit-surgery upper cut ⇒ Q2nono. -/
theorem Q2NonoConjecture_of_uniformOrbitSurgeryUpperCut
    (hCut : UniformOrbitSurgeryUpperCut) :
    Q2NonoConjecture :=
  Q2NonoConjecture_of_FPFToNoNoBridge
    (fpfToNoNoBridge_of_uniformOrbitSurgeryUpperCut hCut)

end PermGroupBoolean.Q2nono

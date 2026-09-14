import PermGroupBoolean.Q2nono.DegenerateHCasePacket_Attempt

/-!
# Unconditional Q2 dichotomy reduction for degenerate semantics

This file records the honest high-leverage reduction available from the closed
Q2 dichotomy:

* the `NoNoRepresentable` branch immediately gives `DegenerateSemanticsFor`;
* the remaining obstruction is exactly a bridge
  `FPFRepresentable G → DegenerateSemanticsFor G`;
* such a bridge would close the representable-to-degenerate-semantics theorem,
  and therefore the Q2nono front matter.

It deliberately does not prove
`Representable G → InLibraryClosure_via_Q2Dichotomy G`: the existing closure
predicate's right branch contains `¬ FPFRepresentable G`, while the closed Q2
dichotomy gives `NoNoRepresentable G` in its second branch, and `FPF` and
`NoNo` are compatible in the current API.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-- Local Q2nono-facing name for the closed Q2 dichotomy. -/
theorem q2_dichotomy {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRep : Representable G) :
    FPFRepresentable G ∨ NoNoRepresentable G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  exact BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
    (G := G) hRep

/-- Concrete calibration: `FPFRepresentable` and `NoNoRepresentable` are not
exclusive in the current exact-symmetry API. -/
theorem fpfRepresentable_and_noNoRepresentable_C3 :
    FPFRepresentable
        (C3Calibration.C3 : Subgroup (Equiv.Perm (Fin 3))) ∧
      NoNoRepresentable
        (C3Calibration.C3 : Subgroup (Equiv.Perm (Fin 3))) :=
  ⟨BooleanQ2.FPFRepresentable_C3, BooleanQ2.NoNoRepresentable_C3⟩

/-- A degenerate-H semantic packet for one group can be consumed back into a
group-level no-no representative by instantiating the trivial degenerate-H
Q2B2 context. -/
theorem noNoRepresentable_of_degenerateSemanticsFor {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hDSF : DegenerateSemanticsFor G) :
    NoNoRepresentable G := by
  obtain ⟨S, hMove⟩ :=
    hDSF
      degenerateHTrivialBoolAction
      degenerateHTrivialLocalData
      degenerateHTrivialLabel
      rfl
      degenerateHTrivialLabel_admissible
      degenerateHTrivialLabel_cutsToG
  exact noNoRepresentable_of_markerConfig G
    (reserveMarkerConfigOfSemantics S)
    (reserveMarkerHypotheses_of_semantics S hMove)

/-- The no-no branch of Q2 immediately closes the degenerate-H semantic target. -/
theorem degenerateSemanticsFor_of_q2_noNo_branch {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hNoNo : NoNoRepresentable G) :
    DegenerateSemanticsFor G :=
  degenerateSemanticsFor_of_noNoRepresentable hNoNo

/-- Unconditional partial reduction: every representable group either already
has degenerate-H semantics, or lies in the fpf branch. -/
theorem Representable_implies_DegenerateSemanticsFor_or_FPFRepresentable
    {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hRep : Representable G) :
    DegenerateSemanticsFor G ∨ FPFRepresentable G := by
  rcases q2_dichotomy (G := G) hRep with hFPF | hNoNo
  · exact Or.inr hFPF
  · exact Or.inl (degenerateSemanticsFor_of_q2_noNo_branch hNoNo)

/-- Pointwise bridge form: for a fixed representable group, the only remaining
case after Q2 dichotomy is `FPFRepresentable G`. -/
theorem degenerateSemanticsFor_of_representable_of_FPFRepresentable_bridge
    {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hFPF_to_DSF : FPFRepresentable G → DegenerateSemanticsFor G)
    (hRep : Representable G) :
    DegenerateSemanticsFor G := by
  rcases q2_dichotomy (G := G) hRep with hFPF | hNoNo
  · exact hFPF_to_DSF hFPF
  · exact degenerateSemanticsFor_of_q2_noNo_branch hNoNo

/-- Front-matter form retaining the nontriviality hypothesis used by Q2nono.
The proof does not need nontriviality; it is kept for call-site compatibility. -/
theorem degenerateSemanticsFor_of_nontrivial_representable_of_FPFRepresentable_bridge
    {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (_hnontriv : G ≠ ⊥)
    (hRep : Representable G)
    (hFPF_to_DSF : FPFRepresentable G → DegenerateSemanticsFor G) :
    DegenerateSemanticsFor G :=
  degenerateSemanticsFor_of_representable_of_FPFRepresentable_bridge
    (G := G) hFPF_to_DSF hRep

/-- Global conditional theorem isolating the exact missing bridge: if every
fpf-representable group has degenerate-H semantics, then every representable
group has degenerate-H semantics. -/
theorem Representable_implies_DegenerateSemanticsFor_of_FPFRepresentable_bridge
    (hFPF_to_DSF :
      ∀ {n : ℕ} [NeZero n]
        (G : Subgroup (Equiv.Perm (Fin n))),
        FPFRepresentable G → DegenerateSemanticsFor G) :
    ∀ {n : ℕ} [NeZero n]
      (G : Subgroup (Equiv.Perm (Fin n))),
      Representable G → DegenerateSemanticsFor G := by
  intro n _ G hRep
  exact degenerateSemanticsFor_of_representable_of_FPFRepresentable_bridge
    (G := G) (hFPF_to_DSF G) hRep

/-- Any proposed `FPFRepresentable → DegenerateSemanticsFor` bridge would also
collapse the fpf branch to a no-no representative. -/
theorem noNoRepresentable_of_FPFRepresentable_DegenerateSemanticsFor_bridge
    {n : ℕ} [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hFPF_to_DSF : FPFRepresentable G → DegenerateSemanticsFor G)
    (hFPF : FPFRepresentable G) :
    NoNoRepresentable G :=
  noNoRepresentable_of_degenerateSemanticsFor (hFPF_to_DSF hFPF)

/-- Conditional Q2nono closure obtained from the isolated fpf-to-degenerate
semantics bridge. -/
theorem q2NonoConjecture_of_FPFRepresentable_DegenerateSemanticsFor_bridge
    (hFPF_to_DSF :
      ∀ {n : ℕ} [NeZero n]
        (G : Subgroup (Equiv.Perm (Fin n))),
        FPFRepresentable G → DegenerateSemanticsFor G) :
    Q2NonoConjecture := by
  intro n _ G _hnontriv hRep
  exact noNoRepresentable_of_degenerateSemanticsFor
    ((Representable_implies_DegenerateSemanticsFor_of_FPFRepresentable_bridge
      hFPF_to_DSF) G hRep)

end PermGroupBoolean.Q2nono

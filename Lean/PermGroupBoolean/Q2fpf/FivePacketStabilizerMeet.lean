import PermGroupBoolean.Q2fpf.ExactWitnessFiveEdgePacketDecomposition

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

namespace ExactWitness

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- Consumer theorem: this module only repackages the existing
`ExactWitnessFiveEdgePacketDecomposition` reconstruction exactness
(`w.symm_exact` and `w.fivePacketNamedMeet_eq_G`) into a direct equality. -/
theorem symm_eq_fivePacketNamedMeet
    (w : ExactWitness (n := n) G) :
    Sym w.f = w.fivePacketNamedMeet := by
  calc
    Sym w.f = G := w.symm_exact
    _ = w.fivePacketNamedMeet := (w.fivePacketNamedMeet_eq_G).symm

/-- Honest five-way membership form of `fivePacketNamedMeet`: four source-packet
stabilizers plus the good literal-graph stabilizer in the same ambient. -/
theorem mem_fivePacketNamedMeet_iff_fiveWay
    (w : ExactWitness (n := n) G) {σ : Equiv.Perm (Fin n)} :
    σ ∈ w.fivePacketNamedMeet ↔
      σ ∈ w.targetZeroStabilizerIn ∧
      σ ∈ w.targetOneStabilizerIn ∧
      σ ∈ w.loopStabilizerIn ∧
      σ ∈ w.complementStabilizerIn ∧
      σ ∈ w.goodStabilizerIn := by
  constructor
  · intro hσ
    have hAll : ∀ k : FiveEdgePacketName, σ ∈ w.namedComponentStabilizerIn k :=
      (w.mem_fivePacketNamedMeet_iff).1 hσ
    simpa [namedComponentStabilizerIn] using
      (FiveEdgePacketName.forall_iff
        (P := fun k => σ ∈ w.namedComponentStabilizerIn k)).1 hAll
  · intro hσ
    have hAll : ∀ k : FiveEdgePacketName, σ ∈ w.namedComponentStabilizerIn k := by
      exact
        (FiveEdgePacketName.forall_iff
          (P := fun k => σ ∈ w.namedComponentStabilizerIn k)).2 <|
          by simpa [namedComponentStabilizerIn] using hσ
    exact (w.mem_fivePacketNamedMeet_iff).2 hAll

/-- Honest expansion of `fivePacketNamedMeet` as the intersection of the four
named source packet stabilizers and `goodStabilizerIn`. -/
theorem fivePacketNamedMeet_eq_fiveWayInf
    (w : ExactWitness (n := n) G) :
    w.fivePacketNamedMeet =
      w.targetZeroStabilizerIn ⊓
      w.targetOneStabilizerIn ⊓
      w.loopStabilizerIn ⊓
      w.complementStabilizerIn ⊓
      w.goodStabilizerIn := by
  ext σ
  simpa [Subgroup.mem_inf, and_assoc] using
    (w.mem_fivePacketNamedMeet_iff_fiveWay (σ := σ))

/-- Same honest five-way expansion, spelling the good term as the literal-graph
stabilizer in `outsideStab G`. -/
theorem fivePacketNamedMeet_eq_fiveWayInf_with_goodLiteralGraph
    (w : ExactWitness (n := n) G) :
    w.fivePacketNamedMeet =
      w.targetZeroStabilizerIn ⊓
      w.targetOneStabilizerIn ⊓
      w.loopStabilizerIn ⊓
      w.complementStabilizerIn ⊓
      graphStabIn (outsideStab G) w.goodPayload.literalGraph := by
  simpa [goodStabilizerIn] using w.fivePacketNamedMeet_eq_fiveWayInf

/-- Consumer endpoint in fully expanded five-way meet form. -/
theorem symm_eq_fiveWayInf
    (w : ExactWitness (n := n) G) :
    Sym w.f =
      w.targetZeroStabilizerIn ⊓
      w.targetOneStabilizerIn ⊓
      w.loopStabilizerIn ⊓
      w.complementStabilizerIn ⊓
      w.goodStabilizerIn := by
  rw [w.symm_eq_fivePacketNamedMeet, w.fivePacketNamedMeet_eq_fiveWayInf]

/-- Fully explicit endpoint: the fifth factor is the good packet's literal-graph
stabilizer inside `outsideStab G`. -/
theorem symm_eq_fiveWayInf_with_goodLiteralGraph
    (w : ExactWitness (n := n) G) :
    Sym w.f =
      w.targetZeroStabilizerIn ⊓
      w.targetOneStabilizerIn ⊓
      w.loopStabilizerIn ⊓
      w.complementStabilizerIn ⊓
      graphStabIn (outsideStab G) w.goodPayload.literalGraph := by
  rw [w.symm_eq_fivePacketNamedMeet,
    w.fivePacketNamedMeet_eq_fiveWayInf_with_goodLiteralGraph]

end ExactWitness

end PermGroupBoolean.Q2fpf

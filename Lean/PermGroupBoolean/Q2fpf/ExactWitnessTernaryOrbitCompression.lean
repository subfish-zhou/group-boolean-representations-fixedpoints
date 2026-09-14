import PermGroupBoolean.Q2fpf.ResidualOrbitPacketPeelSequence
import PermGroupBoolean.Q2fpf.ZeroOneComplementThreeColorRelation
import PermGroupBoolean.Q2fpf.EndClRepresentability

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- A rankwise coloring of the concrete source-orbit quotient.  Color `2` is
the implicit complement color; only colors `0` and `1` produce named loci. -/
structure RankwiseTernarySourceOrbitColoring
    (G : Subgroup (Equiv.Perm (Fin n))) where
  color : SourceOrbitQuotient (n := n) G → Fin 3

namespace RankwiseTernarySourceOrbitColoring

variable {G : Subgroup (Equiv.Perm (Fin n))}

def locus (c : RankwiseTernarySourceOrbitColoring (n := n) G)
    (k : Fin 3) (r : ℕ) : Set (BoolSeq n) :=
  {x | rank x = r ∧ c.color ⟦x⟧ = k}

def zeroLocus (c : RankwiseTernarySourceOrbitColoring (n := n) G) :
    ℕ → Set (BoolSeq n) :=
  locus c 0

def oneLocus (c : RankwiseTernarySourceOrbitColoring (n := n) G) :
    ℕ → Set (BoolSeq n) :=
  locus c 1

theorem locus_mem_iff
    (c : RankwiseTernarySourceOrbitColoring (n := n) G)
    (k : Fin 3) (r : ℕ) (x : BoolSeq n) :
    x ∈ c.locus k r ↔ rank x = r ∧ c.color ⟦x⟧ = k :=
  Iff.rfl

theorem locus_sameGOrbit
    (c : RankwiseTernarySourceOrbitColoring (n := n) G)
    (k : Fin 3) (r : ℕ) {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) :
    x ∈ c.locus k r ↔ y ∈ c.locus k r := by
  rw [c.locus_mem_iff, c.locus_mem_iff]
  have hq : (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
      ⟦y⟧ := Quotient.sound hxy
  rw [hq]
  rcases hxy with ⟨g, rfl⟩
  simp only [rank_rightAct]

theorem locus_laneSupported
    (c : RankwiseTernarySourceOrbitColoring (n := n) G) (k : Fin 3) :
    rankwiseZeroOneComplementThreeColorRelationLaneSupported
      (c.locus k) := by
  intro r x hx
  exact (c.locus_mem_iff k r x).1 hx |>.1

theorem locus_disjoint
    (c : RankwiseTernarySourceOrbitColoring (n := n) G) (r : ℕ) :
    Disjoint (c.zeroLocus r) (c.oneLocus r) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  have h0 : c.color ⟦x⟧ = 0 := hx0.2
  have h1 : c.color ⟦x⟧ = 1 := hx1.2
  have h01 : (0 : Fin 3) = 1 := h0.symm.trans h1
  nomatch h01

theorem zeroOneComplementThreeColorRelationAdmissible_of_endpoints
    (c : RankwiseTernarySourceOrbitColoring (n := n) G)
    (h0 : c.color ⟦BoolSeq.zero⟧ = 2)
    (h1 : c.color ⟦BoolSeq.one⟧ = 2)
    (r : ℕ) :
    zeroOneComplementThreeColorRelationAdmissible
      (c.zeroLocus r) (c.oneLocus r) := by
  refine ⟨c.locus_disjoint r, ?_, ?_, ?_, ?_⟩
  · intro h
    have hc : c.color ⟦BoolSeq.zero⟧ = 0 := h.2
    have h20 : (2 : Fin 3) = 0 := h0.symm.trans hc
    nomatch h20
  · intro h
    have hc : c.color ⟦BoolSeq.one⟧ = 0 := h.2
    have h20 : (2 : Fin 3) = 0 := h1.symm.trans hc
    nomatch h20
  · intro h
    have hc : c.color ⟦BoolSeq.zero⟧ = 1 := h.2
    have h21 : (2 : Fin 3) = 1 := h0.symm.trans hc
    nomatch h21
  · intro h
    have hc : c.color ⟦BoolSeq.one⟧ = 1 := h.2
    have h21 : (2 : Fin 3) = 1 := h1.symm.trans hc
    nomatch h21

def stabilizer (c : RankwiseTernarySourceOrbitColoring (n := n) G) :
    Subgroup (Equiv.Perm (Fin n)) :=
  rankwiseZeroOneComplementThreeColorRelationStabilizer
    c.zeroLocus c.oneLocus

end RankwiseTernarySourceOrbitColoring

/-- The sole extra certificate required after an exact witness: endpoint
quotients are color 2 (complement color) and the typed coloring's stabilizer is
exactly `G`. -/
structure AdmissibleExactTernaryOrbitCompression
    (G : Subgroup (Equiv.Perm (Fin n))) where
  coloring : RankwiseTernarySourceOrbitColoring (n := n) G
  zero_color : coloring.color ⟦BoolSeq.zero⟧ = 2
  one_color : coloring.color ⟦BoolSeq.one⟧ = 2
  exact_stabilizer : coloring.stabilizer = G

namespace AdmissibleExactTernaryOrbitCompression

variable {G : Subgroup (Equiv.Perm (Fin n))}

theorem admissible
    (c : AdmissibleExactTernaryOrbitCompression (n := n) G) (r : ℕ) :
    zeroOneComplementThreeColorRelationAdmissible
      (c.coloring.zeroLocus r) (c.coloring.oneLocus r) :=
  c.coloring.zeroOneComplementThreeColorRelationAdmissible_of_endpoints
    c.zero_color c.one_color r

def relationData (c : AdmissibleExactTernaryOrbitCompression (n := n) G) :
    RankwiseZeroOneComplementThreeColorRelationData n where
  R0 := c.coloring.zeroLocus
  R1 := c.coloring.oneLocus
  admissible := c.admissible
  laneSupported0 := c.coloring.locus_laneSupported 0
  laneSupported1 := c.coloring.locus_laneSupported 1

theorem stabilizer_eq_relationData
    (c : AdmissibleExactTernaryOrbitCompression (n := n) G) :
    rankwiseZeroOneComplementThreeColorRelationStabilizer
        (c.relationData.R0) (c.relationData.R1) = G :=
  c.exact_stabilizer

theorem toFPFRepresentable
    (c : AdmissibleExactTernaryOrbitCompression (n := n) G) [NeZero n] :
    FPFRepresentable G := by
  exact c.relationData.toFPFRepresentable c.stabilizer_eq_relationData

end AdmissibleExactTernaryOrbitCompression

/-- A finite unique-name coloring produced by the peel sequence.  Its codomain
is `Fin stageCount`, deliberately not `Fin 3`: this is naming, not ternary
compression. -/
structure ExactWitnessUniqueNameSourceOrbitColoring
    (G : Subgroup (Equiv.Perm (Fin n)))
    (w : ExactWitness (n := n) G) where
  sequence : ResidualOrbitPacketPeelSequence (n := n) w ⊤
  color : SourceOrbitQuotient (n := n) G → Fin sequence.stageCount
  color_spec : ∀ x : BoolSeq n, color ⟦x⟧ = sequence.packetIndex x

namespace ExactWitnessUniqueNameSourceOrbitColoring

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {w : ExactWitness (n := n) G}

noncomputable def ofExactWitness
    (w : ExactWitness (n := n) G) :
    ExactWitnessUniqueNameSourceOrbitColoring G w := by
  classical
  let s := w.produceResidualOrbitPacketPeelSequence ⊤ le_top
  let c : SourceOrbitQuotient (n := n) G → Fin s.stageCount :=
    Quotient.lift s.packetIndex (by
      intro x y hxy
      exact (s.packetIndex_eq_iff_sameGOrbit x y).2 hxy)
  exact ⟨s, c, fun x => rfl⟩

theorem unique_name
    (d : ExactWitnessUniqueNameSourceOrbitColoring (n := n) G w)
    (x : BoolSeq n) :
    d.color ⟦x⟧ = d.sequence.packetIndex x :=
  d.color_spec x

theorem names_equal_iff_sameGOrbit
    (d : ExactWitnessUniqueNameSourceOrbitColoring (n := n) G w)
    (x y : BoolSeq n) :
    d.color ⟦x⟧ = d.color ⟦y⟧ ↔ SameGOrbit G x y := by
  rw [d.unique_name, d.unique_name, d.sequence.packetIndex_eq_iff_sameGOrbit]

theorem sameOrbit_of_same_name
    (d : ExactWitnessUniqueNameSourceOrbitColoring (n := n) G w)
    {i : Fin d.sequence.stageCount} {x y : BoolSeq n}
    (hx : d.color ⟦x⟧ = i) (hy : d.color ⟦y⟧ = i) :
    SameGOrbit G x y :=
  (d.names_equal_iff_sameGOrbit x y).1 (hx.trans hy.symm)

def namedSource
    (d : ExactWitnessUniqueNameSourceOrbitColoring (n := n) G w)
    (i : Fin d.sequence.stageCount) : Set (BoolSeq n) :=
  {x | d.color ⟦x⟧ = i}

theorem namedSource_eq_packetSource
    (d : ExactWitnessUniqueNameSourceOrbitColoring (n := n) G w)
    (i : Fin d.sequence.stageCount) :
    d.namedSource i = d.sequence.packetSource i := by
  ext x
  simp [namedSource, ResidualOrbitPacketPeelSequence.packetSource, d.unique_name]

theorem namedSource_disjoint_of_ne
    (d : ExactWitnessUniqueNameSourceOrbitColoring (n := n) G w)
    {i j : Fin d.sequence.stageCount} (hij : i ≠ j) :
    Disjoint (d.namedSource i) (d.namedSource j) := by
  rw [d.namedSource_eq_packetSource, d.namedSource_eq_packetSource]
  exact d.sequence.packetSource_disjoint_of_ne hij

def namedStabilizerMeet
    (d : ExactWitnessUniqueNameSourceOrbitColoring (n := n) G w) :
    Subgroup (Equiv.Perm (Fin n)) :=
  ⊤ ⊓ ⨅ i : Fin d.sequence.stageCount,
    d.sequence.namedPacketStabilizer i

theorem namedStabilizerMeet_eq_G
    (d : ExactWitnessUniqueNameSourceOrbitColoring (n := n) G w) :
    d.namedStabilizerMeet = G :=
  d.sequence.initialAmbient_inf_iInf_namedPacketStabilizers_eq_G

end ExactWitnessUniqueNameSourceOrbitColoring

theorem ExactWitness.representable
    (w : ExactWitness (n := n) G) : Representable G :=
  ⟨w.f, w.symm_exact⟩

theorem ExactWitness.endCl_eq
    (w : ExactWitness (n := n) G) : EndCl G = G :=
  EndCl_eq_of_representable w.representable

/-- The exact-witness consequences and the ternary gap are exposed together,
without identifying the finite naming stage with the three colors. -/
structure ExactWitnessConsequences
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G) where
  witness : ExactWitness (n := n) G
  unique_names : ExactWitnessUniqueNameSourceOrbitColoring G witness
  named_meet_exact : unique_names.namedStabilizerMeet = G
  representable : Representable G
  endCl_exact : EndCl G = G

noncomputable def ExactWitness.consequences
    (w : ExactWitness (n := n) G) : ExactWitnessConsequences w :=
  ⟨w, ExactWitnessUniqueNameSourceOrbitColoring.ofExactWitness w,
    (ExactWitnessUniqueNameSourceOrbitColoring.ofExactWitness w).namedStabilizerMeet_eq_G,
    w.representable, w.endCl_eq⟩

/-- The exact witness pays the endomorphism-closure side, while the typed
ternary compression pays exactly the remaining fixed-point-free side. -/
theorem ExactWitness.endClExact_and_fpfRepresentable_of_ternaryCompression
    [NeZero n] (w : ExactWitness (n := n) G)
    (c : AdmissibleExactTernaryOrbitCompression (n := n) G) :
    EndCl G = G ∧ FPFRepresentable G :=
  ⟨w.endCl_eq, c.toFPFRepresentable⟩

/-- After an exact witness, the sole additional input needed by this reduction
is the typed admissible exact ternary orbit compression certificate. -/
theorem ExactWitness.fpfRepresentable_of_ternaryCompression
    [NeZero n] (w : ExactWitness (n := n) G)
    (c : AdmissibleExactTernaryOrbitCompression (n := n) G) :
    FPFRepresentable G :=
  (w.endClExact_and_fpfRepresentable_of_ternaryCompression c).2

end PermGroupBoolean.Q2fpf

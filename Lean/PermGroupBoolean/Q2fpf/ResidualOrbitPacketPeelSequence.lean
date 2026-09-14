import Mathlib.Data.Fintype.EquivFin
import PermGroupBoolean.Q2fpf.ResidualOrbitPacketPeel

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Setoid on Boolean sources induced by concrete `G`-orbit equivalence. -/
def sourceOrbitSetoid (G : Subgroup (Equiv.Perm (Fin n))) : Setoid (BoolSeq n) where
  r := SameGOrbit G
  iseqv := ⟨sameGOrbit_refl G, @sameGOrbit_symm _ G, @sameGOrbit_trans _ G⟩

/-- Quotient of Boolean sources by concrete `G`-orbits. -/
abbrev SourceOrbitQuotient (G : Subgroup (Equiv.Perm (Fin n))) :=
  Quotient (sourceOrbitSetoid G)

noncomputable instance sourceOrbitQuotientFintype
    (G : Subgroup (Equiv.Perm (Fin n))) : Fintype (SourceOrbitQuotient (n := n) G) := by
  classical
  exact Fintype.ofFinite _

/-- Canonical finite numbering of the Boolean-source orbit quotient. -/
noncomputable def sourceOrbitQuotientEquivFin
    (G : Subgroup (Equiv.Perm (Fin n))) :
    SourceOrbitQuotient (n := n) G ≃ Fin (Fintype.card (SourceOrbitQuotient (n := n) G)) :=
  Fintype.equivFin (SourceOrbitQuotient (n := n) G)

/-- Finite, complete, decoder-free residual orbit-packet peel sequence. The
stages are indexed by a finite numbering of the concrete Boolean-source
`G`-orbits. -/
structure ResidualOrbitPacketPeelSequence
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G)
    (Δ : Subgroup (Equiv.Perm (Fin n))) where
  hG_le_Δ : G ≤ Δ
  stageCount : ℕ
  packetIndex : BoolSeq n → Fin stageCount
  packetRoot : Fin stageCount → BoolSeq n
  packetIndex_eq_iff_sameGOrbit :
    ∀ x y : BoolSeq n, packetIndex x = packetIndex y ↔ SameGOrbit G x y
  packetRoot_index : ∀ i : Fin stageCount, packetIndex (packetRoot i) = i

namespace ResidualOrbitPacketPeelSequence

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {w : ExactWitness (n := n) G}
variable {Δ : Subgroup (Equiv.Perm (Fin n))}

/-- The source domain peeled at one stage. -/
def packetSource
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (i : Fin s.stageCount) :
    Set (BoolSeq n) :=
  {x | s.packetIndex x = i}

/-- The literal orbit packet graph peeled at one stage. -/
def packetGraph
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (i : Fin s.stageCount) :
    Set (BoolSeq n × BoolSeq n) :=
  orbitPacketGraph G w.f (s.packetRoot i)

/-- The named stabilizer attached to one packet graph. -/
def namedPacketStabilizer
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (i : Fin s.stageCount) :
    Subgroup (Equiv.Perm (Fin n)) :=
  graphStabIn ⊤ (s.packetGraph i)

/-- The full functional graph of the witness map. -/
def fullFunctionalGraph
    (w : ExactWitness (n := n) G) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.2 = w.f p.1}

/-- The residual source domain after the first `k` packets are peeled. -/
def residualSourceAt
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (k : ℕ) :
    Set (BoolSeq n) :=
  {x | k ≤ (s.packetIndex x).1}

/-- The residual functional graph after the first `k` packets are peeled. -/
def residualGraphAt
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (k : ℕ) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∈ s.residualSourceAt k ∧ p.2 = w.f p.1}

/-- Ambient stabilizer chain obtained by iteratively cutting with the current
packet stabilizer; after the last packet the chain stays constant. -/
noncomputable def ambientAt
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    ℕ → Subgroup (Equiv.Perm (Fin n))
  | 0 => Δ
  | k + 1 =>
      if hk : k < s.stageCount then
        graphStabIn (s.ambientAt k) (s.packetGraph ⟨k, hk⟩)
      else
        s.ambientAt k

/-- Lexicographic finite-descent measure controlling termination. -/
noncomputable def stageMeasure
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (k : ℕ) :
    ℕ × ℕ :=
  ((s.ambientAt k : Set (Equiv.Perm (Fin n))).ncard, (s.residualSourceAt k).ncard)

theorem packetSource_eq_sourceOrbit
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (i : Fin s.stageCount) :
    s.packetSource i = sourceOrbit G (s.packetRoot i) := by
  ext x
  constructor
  · intro hx
    rw [mem_sourceOrbit_iff_sameGOrbit]
    have hEq : s.packetIndex (s.packetRoot i) = s.packetIndex x :=
      (s.packetRoot_index i).trans hx.symm
    exact (s.packetIndex_eq_iff_sameGOrbit (s.packetRoot i) x).1 hEq
  · intro hx
    have hOrbit : SameGOrbit G (s.packetRoot i) x :=
      (mem_sourceOrbit_iff_sameGOrbit G (s.packetRoot i) x).1 hx
    have hEq : s.packetIndex (s.packetRoot i) = s.packetIndex x :=
      (s.packetIndex_eq_iff_sameGOrbit (s.packetRoot i) x).2 hOrbit
    exact hEq.symm.trans (s.packetRoot_index i)

theorem packetGraph_eq_edgeOrbitPacketGraph
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (i : Fin s.stageCount) :
    s.packetGraph i = edgeOrbitPacketGraph G w.f (s.packetRoot i) :=
  orbitPacketGraph_eq_edgeOrbitPacketGraph w (s.packetRoot i)

theorem packetRoot_edge_mem_packet
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (i : Fin s.stageCount) :
    (s.packetRoot i, w.f (s.packetRoot i)) ∈ s.packetGraph i :=
  mem_orbitPacketGraph_root G w.f (s.packetRoot i)

theorem packetSource_disjoint_of_ne
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {i j : Fin s.stageCount}
    (hij : i ≠ j) :
    Disjoint (s.packetSource i) (s.packetSource j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hij (hxi.symm.trans hxj)

theorem source_mem_existsUnique_packet
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (x : BoolSeq n) :
    ∃! i : Fin s.stageCount, x ∈ s.packetSource i := by
  refine ⟨s.packetIndex x, rfl, ?_⟩
  intro i hi
  exact hi.symm

theorem packetGraph_mem_iff
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (i : Fin s.stageCount) (p : BoolSeq n × BoolSeq n) :
    p ∈ s.packetGraph i ↔ p.1 ∈ s.packetSource i ∧ p.2 = w.f p.1 := by
  constructor
  · intro hp
    exact ⟨by simpa [packetGraph, s.packetSource_eq_sourceOrbit i] using hp.1, hp.2⟩
  · rintro ⟨hpSource, hpVal⟩
    exact ⟨by simpa [packetGraph, s.packetSource_eq_sourceOrbit i] using hpSource, hpVal⟩

theorem fullFunctionalGraph_mem_iff_existsUnique_packet
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (p : BoolSeq n × BoolSeq n) :
    p ∈ fullFunctionalGraph w ↔ ∃! i : Fin s.stageCount, p ∈ s.packetGraph i := by
  constructor
  · intro hp
    refine ⟨s.packetIndex p.1, ?_, ?_⟩
    · exact (s.packetGraph_mem_iff (s.packetIndex p.1) p).2 ⟨rfl, hp⟩
    · intro i hi
      exact ((s.packetGraph_mem_iff i p).1 hi).1.symm
  · rintro ⟨i, hi, _⟩
    exact ((s.packetGraph_mem_iff i p).1 hi).2

theorem fullFunctionalGraph_eq_iUnion_packetGraph
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    fullFunctionalGraph w = ⋃ i : Fin s.stageCount, s.packetGraph i := by
  ext p
  constructor
  · intro hp
    rcases (s.fullFunctionalGraph_mem_iff_existsUnique_packet p).1 hp with ⟨i, hi, _⟩
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  · intro hp
    rcases Set.mem_iUnion.1 hp with ⟨i, hi⟩
    exact ((s.packetGraph_mem_iff i p).1 hi).2

theorem fullFunctionalGraph_mem_iff_exists_packet
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (p : BoolSeq n × BoolSeq n) :
    p ∈ fullFunctionalGraph w ↔ ∃ i : Fin s.stageCount, p ∈ s.packetGraph i := by
  rw [s.fullFunctionalGraph_eq_iUnion_packetGraph]
  exact Set.mem_iUnion

theorem residualGraphAt_zero_eq_fullFunctionalGraph
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    s.residualGraphAt 0 = fullFunctionalGraph w := by
  ext p
  simp [residualGraphAt, residualSourceAt, fullFunctionalGraph]

theorem packetSource_subset_residualSourceAt
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    s.packetSource ⟨k, hk⟩ ⊆ s.residualSourceAt k := by
  intro x hx
  change k ≤ (s.packetIndex x).1
  have hEq : (s.packetIndex x).1 = k := by
    simpa using congrArg Fin.val hx
  simp [hEq]

theorem packetGraph_subset_residualGraphAt
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    s.packetGraph ⟨k, hk⟩ ⊆ s.residualGraphAt k := by
  intro p hp
  have hMem := (s.packetGraph_mem_iff ⟨k, hk⟩ p).1 hp
  exact ⟨s.packetSource_subset_residualSourceAt hk hMem.1, hMem.2⟩

theorem packetRoot_mem_residualSourceAt
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    s.packetRoot ⟨k, hk⟩ ∈ s.residualSourceAt k := by
  change k ≤ (s.packetIndex (s.packetRoot ⟨k, hk⟩)).1
  have hEq : (s.packetIndex (s.packetRoot ⟨k, hk⟩)).1 = k := by
    simpa using congrArg Fin.val (s.packetRoot_index ⟨k, hk⟩)
  simp [hEq]

theorem packetRoot_not_mem_residualSourceAt_succ
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    s.packetRoot ⟨k, hk⟩ ∉ s.residualSourceAt (k + 1) := by
  intro hMem
  change k + 1 ≤ (s.packetIndex (s.packetRoot ⟨k, hk⟩)).1 at hMem
  have hEq : (s.packetIndex (s.packetRoot ⟨k, hk⟩)).1 = k := by
    simpa using congrArg Fin.val (s.packetRoot_index ⟨k, hk⟩)
  exact Nat.not_succ_le_self k (by simpa [hEq] using hMem)

theorem residualSourceAt_succ
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    s.residualSourceAt (k + 1) = s.residualSourceAt k \ s.packetSource ⟨k, hk⟩ := by
  ext x
  constructor
  · intro hx
    change k + 1 ≤ (s.packetIndex x).1 at hx
    refine ⟨Nat.le_trans (Nat.le_succ k) hx, ?_⟩
    intro hPacket
    have hEq : (s.packetIndex x).1 = k := by
      simpa using congrArg Fin.val hPacket
    have : k + 1 ≤ k := by simpa [hEq] using hx
    exact Nat.not_succ_le_self k this
  · rintro ⟨hxRes, hxNotPacket⟩
    change k + 1 ≤ (s.packetIndex x).1
    have hNe : (s.packetIndex x).1 ≠ k := by
      intro hEq
      apply hxNotPacket
      exact Fin.ext (by simpa using hEq)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hxRes hNe.symm)

theorem residualGraphAt_succ
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    s.residualGraphAt (k + 1) = s.residualGraphAt k \ s.packetGraph ⟨k, hk⟩ := by
  ext p
  constructor
  · intro hp
    have hpResNext : k + 1 ≤ (s.packetIndex p.1).1 := by
      exact hp.1
    refine ⟨⟨Nat.le_trans (Nat.le_succ k) hpResNext, hp.2⟩, ?_⟩
    intro hpPacket
    have hEq : (s.packetIndex p.1).1 = k := by
      simpa using congrArg Fin.val (((s.packetGraph_mem_iff ⟨k, hk⟩ p).1 hpPacket).1)
    have : k + 1 ≤ k := by simpa [hEq] using hpResNext
    exact Nat.not_succ_le_self k this
  · rintro ⟨hpRes, hpNotPacket⟩
    refine ⟨?_, hpRes.2⟩
    have hNe : (s.packetIndex p.1).1 ≠ k := by
      intro hEq
      apply hpNotPacket
      exact (s.packetGraph_mem_iff ⟨k, hk⟩ p).2
        ⟨by exact Fin.ext (by simpa using hEq), hpRes.2⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hpRes.1 hNe.symm)

theorem residualSourceAt_ncard_lt
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    (s.residualSourceAt (k + 1)).ncard < (s.residualSourceAt k).ncard := by
  have hSubset : s.residualSourceAt (k + 1) ⊂ s.residualSourceAt k := by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Nat.le_trans (Nat.le_succ k) hx
    · intro hRev
      have hIn : s.packetRoot ⟨k, hk⟩ ∈ s.residualSourceAt (k + 1) :=
        hRev (s.packetRoot_mem_residualSourceAt hk)
      exact s.packetRoot_not_mem_residualSourceAt_succ hk hIn
  exact Set.ncard_lt_ncard hSubset

@[simp] theorem finalResidualSource_eq_empty
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    s.residualSourceAt s.stageCount = ∅ := by
  ext x
  simp [residualSourceAt, Nat.not_le_of_lt (s.packetIndex x).2]

theorem finalResidualGraph_eq_empty
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    s.residualGraphAt s.stageCount = ∅ := by
  ext p
  simp [residualGraphAt, s.finalResidualSource_eq_empty]

@[simp] theorem ambientAt_zero
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    s.ambientAt 0 = Δ := rfl

theorem ambientAt_succ
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    s.ambientAt (k + 1) = graphStabIn (s.ambientAt k) (s.packetGraph ⟨k, hk⟩) := by
  simp [ambientAt, hk]

theorem ambientAt_succ_of_stageCount_le
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : s.stageCount ≤ k) :
    s.ambientAt (k + 1) = s.ambientAt k := by
  simp [ambientAt, not_lt.mpr hk]

theorem ambientAt_succ_le
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    s.ambientAt (k + 1) ≤ s.ambientAt k := by
  rw [s.ambientAt_succ hk]
  exact graphStabIn_le_ambient (s.ambientAt k) (s.packetGraph ⟨k, hk⟩)

theorem mem_namedPacketStabilizer_iff
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (i : Fin s.stageCount) (σ : Equiv.Perm (Fin n)) :
    σ ∈ s.namedPacketStabilizer i ↔
      preservesPairwise (s.packetGraph i) σ ∧
        preservesPairwise (s.packetGraph i) σ⁻¹ := by
  rw [namedPacketStabilizer, graphStabIn_mem_iff]
  simp

theorem mem_namedPacketStabilizer_of_mem_G
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (i : Fin s.stageCount)
    {σ : Equiv.Perm (Fin n)}
    (hσG : σ ∈ G) :
    σ ∈ s.namedPacketStabilizer i := by
  have hσSym : σ ∈ Sym w.f := by
    simpa [w.symm_exact] using hσG
  have hσSymInv : σ⁻¹ ∈ Sym w.f := (Sym w.f).inv_mem hσSym
  rw [s.mem_namedPacketStabilizer_iff]
  constructor
  · intro p hp
    refine ⟨sourceOrbit_rightAct_mem (G := G) (x := s.packetRoot i) (y := p.1) hp.1 hσG, ?_⟩
    calc
      p.2.rightAct σ = (w.f p.1).rightAct σ := by simp [hp.2]
      _ = w.f (p.1.rightAct σ) := (hσSym p.1).symm
  · intro p hp
    have hσinvG : σ⁻¹ ∈ G := G.inv_mem hσG
    refine ⟨sourceOrbit_rightAct_mem (G := G) (x := s.packetRoot i) (y := p.1) hp.1 hσinvG, ?_⟩
    calc
      p.2.rightAct σ⁻¹ = (w.f p.1).rightAct σ⁻¹ := by simp [hp.2]
      _ = w.f (p.1.rightAct σ⁻¹) := (hσSymInv p.1).symm

theorem mem_ambientAt_iff
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    (k : ℕ) (hk : k ≤ s.stageCount) (σ : Equiv.Perm (Fin n)) :
    σ ∈ s.ambientAt k ↔
      σ ∈ Δ ∧
        ∀ i : Fin s.stageCount, i.1 < k → σ ∈ s.namedPacketStabilizer i := by
  revert hk σ
  induction k with
  | zero =>
      intro hk σ
      simp [ambientAt]
  | succ k ih =>
      intro hk σ
      have hk' : k < s.stageCount := Nat.lt_of_succ_le hk
      rw [s.ambientAt_succ hk', graphStabIn_mem_iff]
      constructor
      · rintro ⟨hAmbient, hPres, hPresInv⟩
        have hIH := (ih (Nat.le_of_succ_le hk) σ).1 hAmbient
        refine ⟨hIH.1, ?_⟩
        intro i hi
        by_cases hik : i.1 < k
        · exact hIH.2 i hik
        · have hiEq : i.1 = k := le_antisymm (Nat.le_of_lt_succ hi) (not_lt.mp hik)
          rw [s.mem_namedPacketStabilizer_iff]
          have : i = ⟨k, hk'⟩ := Fin.ext hiEq
          subst this
          exact ⟨hPres, hPresInv⟩
      · rintro ⟨hΔ, hAll⟩
        have hAmbient :
            σ ∈ s.ambientAt k := by
          exact (ih (Nat.le_of_succ_le hk) σ).2
            ⟨hΔ, fun i hi => hAll i (Nat.lt_trans hi (Nat.lt_succ_self k))⟩
        have hNamed : σ ∈ s.namedPacketStabilizer ⟨k, hk'⟩ :=
          hAll ⟨k, hk'⟩ (Nat.lt_succ_self k)
        rw [s.mem_namedPacketStabilizer_iff] at hNamed
        exact ⟨hAmbient, hNamed.1, hNamed.2⟩

theorem ambientAt_stageCount_eq_initialAmbient_inf_iInf_namedPacketStabilizers
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    s.ambientAt s.stageCount = Δ ⊓ ⨅ i : Fin s.stageCount, s.namedPacketStabilizer i := by
  ext σ
  constructor
  · intro hσ
    have hMem := (s.mem_ambientAt_iff s.stageCount le_rfl σ).1 hσ
    refine ⟨hMem.1, ?_⟩
    exact Subgroup.mem_iInf.2 (fun i => hMem.2 i i.2)
  · intro hσ
    have hAll : ∀ i : Fin s.stageCount, σ ∈ s.namedPacketStabilizer i :=
      Subgroup.mem_iInf.1 hσ.2
    exact (s.mem_ambientAt_iff s.stageCount le_rfl σ).2 ⟨hσ.1, fun i _ => hAll i⟩

theorem initialAmbient_inf_iInf_namedPacketStabilizers_eq_G
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    Δ ⊓ ⨅ i : Fin s.stageCount, s.namedPacketStabilizer i = G := by
  ext σ
  constructor
  · intro hσ
    have hAll : ∀ i : Fin s.stageCount, σ ∈ s.namedPacketStabilizer i :=
      Subgroup.mem_iInf.1 hσ.2
    have hSym : σ ∈ Sym w.f := by
      intro x
      let i := s.packetIndex x
      have hForward :
          preservesPairwise (s.packetGraph i) σ :=
        (s.mem_namedPacketStabilizer_iff i σ).1 (hAll i) |>.1
      have hPacket : (x, w.f x) ∈ s.packetGraph i :=
        (s.packetGraph_mem_iff i (x, w.f x)).2 ⟨rfl, rfl⟩
      exact (hForward (x, w.f x) hPacket).2.symm
    simpa [w.symm_exact] using hSym
  · intro hσG
    refine ⟨s.hG_le_Δ hσG, Subgroup.mem_iInf.2 ?_⟩
    intro i
    exact s.mem_namedPacketStabilizer_of_mem_G i hσG

@[simp] theorem finalAmbient_eq_G
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    s.ambientAt s.stageCount = G := by
  rw [s.ambientAt_stageCount_eq_initialAmbient_inf_iInf_namedPacketStabilizers,
    s.initialAmbient_inf_iInf_namedPacketStabilizers_eq_G]

theorem finalTerminalState
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ) :
    s.ambientAt s.stageCount = G ∨ s.residualSourceAt s.stageCount = ∅ :=
  Or.inl s.finalAmbient_eq_G

theorem ambientAt_succ_lt_of_breakAtStage
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ s.ambientAt k)
    (hBreak :
      w.f ((s.packetRoot ⟨k, hk⟩).rightAct σ) ≠
        (w.f (s.packetRoot ⟨k, hk⟩)).rightAct σ) :
    s.ambientAt (k + 1) < s.ambientAt k := by
  rw [s.ambientAt_succ hk]
  exact packetCut_lt_ambient_of_breakAt_root w (s.ambientAt k) (s.packetRoot ⟨k, hk⟩) hσ hBreak

theorem stageMeasure_strictDecrease
    (s : ResidualOrbitPacketPeelSequence (n := n) w Δ)
    {k : ℕ} (hk : k < s.stageCount) :
    Prod.Lex (· < ·) (· < ·) (s.stageMeasure (k + 1)) (s.stageMeasure k) := by
  rcases packetCut_lt_or_eq w (s.ambientAt k) (s.packetRoot ⟨k, hk⟩) with hLt | hEq
  · have hAmbientLt : s.ambientAt (k + 1) < s.ambientAt k := by
      rw [s.ambientAt_succ hk]
      simpa [ResidualOrbitPacketPeelSequence.packetGraph] using hLt
    simpa [stageMeasure] using
      (Prod.Lex.left (s.residualSourceAt (k + 1)).ncard (s.residualSourceAt k).ncard
        (subgroup_set_ncard_lt_of_lt (n := n) hAmbientLt))
  · have hAmbientEq : s.ambientAt (k + 1) = s.ambientAt k := by
      rw [s.ambientAt_succ hk]
      simpa [ResidualOrbitPacketPeelSequence.packetGraph] using hEq
    simpa [stageMeasure, hAmbientEq] using
      (Prod.Lex.right ((s.ambientAt k : Set (Equiv.Perm (Fin n))).ncard)
        (s.residualSourceAt_ncard_lt hk))

end ResidualOrbitPacketPeelSequence

namespace ExactWitness

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- Producer for the complete residual orbit-packet peel sequence, obtained by
enumerating the finite quotient of Boolean sources by concrete `G`-orbits. -/
noncomputable def produceResidualOrbitPacketPeelSequence
    (w : ExactWitness (n := n) G)
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (hG_le_Δ : G ≤ Δ) :
    ResidualOrbitPacketPeelSequence (n := n) w Δ := by
  classical
  let e := sourceOrbitQuotientEquivFin (n := n) G
  refine
    { hG_le_Δ := hG_le_Δ
      stageCount := Fintype.card (SourceOrbitQuotient (n := n) G)
      packetIndex := fun x => e ⟦x⟧
      packetRoot := fun i => Quotient.out (e.symm i)
      packetIndex_eq_iff_sameGOrbit := ?_
      packetRoot_index := ?_ }
  · intro x y
    constructor
    · intro hEq
      exact Quotient.exact (e.injective hEq)
    · intro hOrbit
      exact congrArg e (Quotient.sound hOrbit)
  · intro i
    rw [Quotient.out_eq, e.apply_symm_apply]

end ExactWitness

end PermGroupBoolean.Q2fpf

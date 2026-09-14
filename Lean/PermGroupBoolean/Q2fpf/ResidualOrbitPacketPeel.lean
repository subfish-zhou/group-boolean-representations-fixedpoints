import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.SourceOrbitIntertwining

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Minimal exact-map witness used by the residual orbit-packet peel producer. -/
structure ExactWitness
    (G : Subgroup (Equiv.Perm (Fin n))) where
  f : BoolSeq n → BoolSeq n
  symm_exact : Sym f = G

namespace ExactWitness

variable {G : Subgroup (Equiv.Perm (Fin n))}

theorem isGMap (w : ExactWitness (n := n) G) :
    IsGMap G w.f := by
  simpa [w.symm_exact] using (isGMap_Sym w.f : IsGMap (Sym w.f) w.f)

end ExactWitness

/-- Literal graph packet over one concrete `G`-orbit source domain. -/
def orbitPacketGraph
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n)
    (root : BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∈ sourceOrbit G root ∧ p.2 = f p.1}

/-- Orbit packet as the literal `G`-orbit of one real graph edge `(root, f root)`. -/
def edgeOrbitPacketGraph
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n)
    (root : BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | ∃ g : G, p = (root.rightAct (g : Equiv.Perm (Fin n)), (f root).rightAct (g : Equiv.Perm (Fin n)))}

/-- Residual source domain obtained by removing the packet source orbit. -/
def residualOrbitSource
    (G : Subgroup (Equiv.Perm (Fin n)))
    (root : BoolSeq n) :
    Set (BoolSeq n) :=
  (sourceOrbit G root)ᶜ

/-- Literal residual functional graph on the residual source domain. -/
def residualOrbitGraph
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n)
    (root : BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∈ residualOrbitSource G root ∧ p.2 = f p.1}

theorem graphStabIn_le_ambient
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (Γ : Set (BoolSeq n × BoolSeq n)) :
    graphStabIn Δ Γ ≤ Δ := by
  intro σ hσ
  exact (graphStabIn_mem_iff Δ Γ σ).1 hσ |>.1

theorem mem_orbitPacketGraph_root
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n)
    (root : BoolSeq n) :
    (root, f root) ∈ orbitPacketGraph G f root := by
  exact ⟨self_mem_sourceOrbit G root, rfl⟩

theorem not_mem_sourceOrbit_rightAct_of_mem_group
    {G : Subgroup (Equiv.Perm (Fin n))}
    {root y : BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ G)
    (hy : y ∉ sourceOrbit G root) :
    y.rightAct σ ∉ sourceOrbit G root := by
  intro hyσ
  have hBack :
      (y.rightAct σ).rightAct σ⁻¹ ∈ sourceOrbit G root :=
    sourceOrbit_rightAct_mem
      (G := G) (x := root) (y := y.rightAct σ) hyσ (G.inv_mem hσ)
  have hy' : y ∈ sourceOrbit G root := by
    simpa [← BoolSeq.rightAct_mul] using hBack
  exact hy hy'

theorem orbitPacketGraph_eq_edgeOrbitPacketGraph
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G)
    (root : BoolSeq n) :
    orbitPacketGraph G w.f root = edgeOrbitPacketGraph G w.f root := by
  ext p
  constructor
  · rintro ⟨hpSource, hpVal⟩
    rcases hpSource with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    apply Prod.ext
    · exact hg
    · calc
        p.2 = w.f p.1 := hpVal
        _ = w.f (root.rightAct (g : Equiv.Perm (Fin n))) := by simpa [hg]
        _ = (w.f root).rightAct (g : Equiv.Perm (Fin n)) := w.isGMap _ g.property root
  · rintro ⟨g, rfl⟩
    refine ⟨⟨g, rfl⟩, ?_⟩
    exact (w.isGMap _ g.property root).symm

theorem sector_mem_iff_packetCut_and_residualCut
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G)
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (root : BoolSeq n)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ Δ ⊓ Sym w.f ↔
      σ ∈ graphStabIn Δ (orbitPacketGraph G w.f root) ∧
        σ ∈ graphStabIn Δ (residualOrbitGraph G w.f root) := by
  constructor
  · rintro ⟨hσΔ, hσSym⟩
    have hσG : σ ∈ G := by simpa [w.symm_exact] using hσSym
    have hσSymInv : σ⁻¹ ∈ Sym w.f := (Sym w.f).inv_mem hσSym
    have hPacketForward :
        preservesPairwise (orbitPacketGraph G w.f root) σ := by
      intro p hp
      refine ⟨sourceOrbit_rightAct_mem (G := G) (x := root) (y := p.1) hp.1 hσG, ?_⟩
      calc
        p.2.rightAct σ = (w.f p.1).rightAct σ := by simpa [hp.2]
        _ = w.f (p.1.rightAct σ) := (hσSym p.1).symm
    have hPacketBackward :
        preservesPairwise (orbitPacketGraph G w.f root) σ⁻¹ := by
      intro p hp
      have hσinvG : σ⁻¹ ∈ G := G.inv_mem hσG
      refine ⟨sourceOrbit_rightAct_mem (G := G) (x := root) (y := p.1) hp.1 hσinvG, ?_⟩
      calc
        p.2.rightAct σ⁻¹ = (w.f p.1).rightAct σ⁻¹ := by simpa [hp.2]
        _ = w.f (p.1.rightAct σ⁻¹) := (hσSymInv p.1).symm
    have hResidualForward :
        preservesPairwise (residualOrbitGraph G w.f root) σ := by
      intro p hp
      have hNotSource :
          p.1.rightAct σ ∉ sourceOrbit G root :=
        not_mem_sourceOrbit_rightAct_of_mem_group (G := G) (root := root)
          (y := p.1) hσG hp.1
      refine ⟨hNotSource, ?_⟩
      calc
        p.2.rightAct σ = (w.f p.1).rightAct σ := by simpa [hp.2]
        _ = w.f (p.1.rightAct σ) := (hσSym p.1).symm
    have hResidualBackward :
        preservesPairwise (residualOrbitGraph G w.f root) σ⁻¹ := by
      intro p hp
      have hσinvG : σ⁻¹ ∈ G := G.inv_mem hσG
      have hNotSource :
          p.1.rightAct σ⁻¹ ∉ sourceOrbit G root :=
        not_mem_sourceOrbit_rightAct_of_mem_group (G := G) (root := root)
          (y := p.1) hσinvG hp.1
      refine ⟨hNotSource, ?_⟩
      calc
        p.2.rightAct σ⁻¹ = (w.f p.1).rightAct σ⁻¹ := by simpa [hp.2]
        _ = w.f (p.1.rightAct σ⁻¹) := (hσSymInv p.1).symm
    exact
      ⟨⟨hσΔ, hPacketForward, hPacketBackward⟩,
        ⟨hσΔ, hResidualForward, hResidualBackward⟩⟩
  · rintro ⟨hPacketCut, hResidualCut⟩
    have hσΔ : σ ∈ Δ :=
      (graphStabIn_mem_iff Δ (orbitPacketGraph G w.f root) σ).1 hPacketCut |>.1
    have hPacketForward :
        preservesPairwise (orbitPacketGraph G w.f root) σ :=
      (graphStabIn_mem_iff Δ (orbitPacketGraph G w.f root) σ).1 hPacketCut |>.2.1
    have hResidualForward :
        preservesPairwise (residualOrbitGraph G w.f root) σ :=
      (graphStabIn_mem_iff Δ (residualOrbitGraph G w.f root) σ).1 hResidualCut |>.2.1
    have hσSym : σ ∈ Sym w.f := by
      intro x
      by_cases hxSource : x ∈ sourceOrbit G root
      · have hImg :
            (x.rightAct σ, (w.f x).rightAct σ) ∈ orbitPacketGraph G w.f root :=
          hPacketForward (x, w.f x) ⟨hxSource, rfl⟩
        exact hImg.2.symm
      · have hImg :
            (x.rightAct σ, (w.f x).rightAct σ) ∈ residualOrbitGraph G w.f root :=
          hResidualForward (x, w.f x) ⟨hxSource, rfl⟩
        exact hImg.2.symm
    exact ⟨hσΔ, hσSym⟩

theorem sector_eq_packetCut_inf_residualCut
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G)
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (root : BoolSeq n) :
    Δ ⊓ Sym w.f =
      graphStabIn Δ (orbitPacketGraph G w.f root) ⊓
        graphStabIn Δ (residualOrbitGraph G w.f root) := by
  ext σ
  exact sector_mem_iff_packetCut_and_residualCut w Δ root σ

theorem not_mem_packetCut_of_breakAt_root
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G)
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (root : BoolSeq n)
    {σ : Equiv.Perm (Fin n)}
    (hBreak : w.f (root.rightAct σ) ≠ (w.f root).rightAct σ) :
    σ ∉ graphStabIn Δ (orbitPacketGraph G w.f root) := by
  intro hσCut
  have hForward :
      preservesPairwise (orbitPacketGraph G w.f root) σ :=
    (graphStabIn_mem_iff Δ (orbitPacketGraph G w.f root) σ).1 hσCut |>.2.1
  have hRoot : (root, w.f root) ∈ orbitPacketGraph G w.f root :=
    mem_orbitPacketGraph_root G w.f root
  have hImg : (root.rightAct σ, (w.f root).rightAct σ) ∈ orbitPacketGraph G w.f root :=
    hForward (root, w.f root) hRoot
  exact hBreak hImg.2.symm

theorem packetCut_lt_ambient_of_breakAt_root
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G)
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (root : BoolSeq n)
    {σ : Equiv.Perm (Fin n)}
    (hσΔ : σ ∈ Δ)
    (hBreak : w.f (root.rightAct σ) ≠ (w.f root).rightAct σ) :
    graphStabIn Δ (orbitPacketGraph G w.f root) < Δ := by
  let C : Subgroup (Equiv.Perm (Fin n)) := graphStabIn Δ (orbitPacketGraph G w.f root)
  have hNotMem :
      σ ∉ C := by
    simpa [C] using
    not_mem_packetCut_of_breakAt_root w Δ root hBreak
  refine lt_of_le_of_ne (show C ≤ Δ by simpa [C] using graphStabIn_le_ambient Δ (orbitPacketGraph G w.f root)) ?_
  intro hEq
  have hσC : σ ∈ C := by
    simpa [C, hEq] using hσΔ
  exact hNotMem hσC

theorem packetCut_lt_or_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G)
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (root : BoolSeq n) :
    graphStabIn Δ (orbitPacketGraph G w.f root) < Δ ∨
      graphStabIn Δ (orbitPacketGraph G w.f root) = Δ := by
  by_cases hEq : graphStabIn Δ (orbitPacketGraph G w.f root) = Δ
  · exact Or.inr hEq
  · exact Or.inl
      (lt_of_le_of_ne (graphStabIn_le_ambient Δ (orbitPacketGraph G w.f root)) hEq)

theorem residualOrbitSource_ncard_lt_univ
    (G : Subgroup (Equiv.Perm (Fin n)))
    (root : BoolSeq n) :
    (residualOrbitSource G root).ncard < (Set.univ : Set (BoolSeq n)).ncard := by
  have hSubset : residualOrbitSource G root ⊂ (Set.univ : Set (BoolSeq n)) := by
    refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
    intro hUnivSub
    have hRootMem : root ∈ residualOrbitSource G root := hUnivSub (by simp)
    exact hRootMem (self_mem_sourceOrbit G root)
  exact Set.ncard_lt_ncard hSubset

theorem subgroup_set_ncard_lt_of_lt
    {H K : Subgroup (Equiv.Perm (Fin n))}
    (hHK : H < K) :
    (H : Set (Equiv.Perm (Fin n))).ncard <
      (K : Set (Equiv.Perm (Fin n))).ncard := by
  have hSubset : (H : Set (Equiv.Perm (Fin n))) ⊂ (K : Set (Equiv.Perm (Fin n))) := by
    refine ⟨fun σ hσ => hHK.1 hσ, ?_⟩
    intro hKleH
    exact hHK.2 hKleH
  exact Set.ncard_lt_ncard hSubset

/-- Decoder-free residual orbit-packet peel data produced from an exact witness
and an ambient subgroup. -/
structure ResidualOrbitPacketPeelData
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G)
    (Δ : Subgroup (Equiv.Perm (Fin n))) where
  root : BoolSeq n
  packet_is_literal_edgeOrbit :
    orbitPacketGraph G w.f root = edgeOrbitPacketGraph G w.f root
  sector_mem_iff :
    ∀ σ : Equiv.Perm (Fin n),
      σ ∈ Δ ⊓ Sym w.f ↔
        σ ∈ graphStabIn Δ (orbitPacketGraph G w.f root) ∧
          σ ∈ graphStabIn Δ (residualOrbitGraph G w.f root)
  progress :
    graphStabIn Δ (orbitPacketGraph G w.f root) < Δ ∨
      (graphStabIn Δ (orbitPacketGraph G w.f root) = Δ ∧
        (residualOrbitSource G root).ncard < (Set.univ : Set (BoolSeq n)).ncard)

namespace ResidualOrbitPacketPeelData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {w : ExactWitness (n := n) G}
variable {Δ : Subgroup (Equiv.Perm (Fin n))}

theorem root_edge_mem_packet
    (d : ResidualOrbitPacketPeelData (n := n) w Δ) :
    (d.root, w.f d.root) ∈ orbitPacketGraph G w.f d.root :=
  mem_orbitPacketGraph_root G w.f d.root

theorem sector_eq
    (d : ResidualOrbitPacketPeelData (n := n) w Δ) :
    Δ ⊓ Sym w.f =
      graphStabIn Δ (orbitPacketGraph G w.f d.root) ⊓
        graphStabIn Δ (residualOrbitGraph G w.f d.root) := by
  ext σ
  exact d.sector_mem_iff σ

theorem lex_measure_decrease
    (d : ResidualOrbitPacketPeelData (n := n) w Δ) :
    Prod.Lex (· < ·) (· < ·)
      ((graphStabIn Δ (orbitPacketGraph G w.f d.root) : Set (Equiv.Perm (Fin n))).ncard,
        (residualOrbitSource G d.root).ncard)
      ((Δ : Set (Equiv.Perm (Fin n))).ncard,
        (Set.univ : Set (BoolSeq n)).ncard) := by
  rcases d.progress with hStrict | hNoContribution
  · exact Prod.Lex.left _ _
      (subgroup_set_ncard_lt_of_lt (n := n) hStrict)
  · rcases hNoContribution with ⟨hEq, hResLt⟩
    have hCardEq :
        (graphStabIn Δ (orbitPacketGraph G w.f d.root) : Set (Equiv.Perm (Fin n))).ncard =
          (Δ : Set (Equiv.Perm (Fin n))).ncard := by
      simpa [hEq]
    exact hCardEq ▸ Prod.Lex.right _ hResLt

end ResidualOrbitPacketPeelData

namespace ExactWitness

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- Producer that picks a literal `G`-orbit graph packet automatically and
returns the ambient cut/residual decomposition and strict-progress witness. -/
noncomputable def produceResidualOrbitPacketPeel
    (w : ExactWitness (n := n) G)
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (hG_le_Δ : G ≤ Δ) :
    ResidualOrbitPacketPeelData (n := n) w Δ := by
  classical
  by_cases hEq : Δ = G
  · refine
      { root := BoolSeq.zero
        packet_is_literal_edgeOrbit :=
          orbitPacketGraph_eq_edgeOrbitPacketGraph w BoolSeq.zero
        sector_mem_iff := sector_mem_iff_packetCut_and_residualCut w Δ BoolSeq.zero
        progress := ?_ }
    rcases packetCut_lt_or_eq w Δ BoolSeq.zero with hStrict | hNoContribution
    · exact Or.inl hStrict
    · exact Or.inr ⟨hNoContribution, residualOrbitSource_ncard_lt_univ G BoolSeq.zero⟩
  · have hlt : G < Δ := by
      apply lt_of_le_of_ne hG_le_Δ
      intro hGEq
      exact hEq hGEq.symm
    have hExistsOutside : ∃ σ : Equiv.Perm (Fin n), σ ∈ Δ ∧ σ ∉ G :=
      SetLike.exists_of_lt hlt
    let σ : Equiv.Perm (Fin n) := Classical.choose hExistsOutside
    have hσΔ : σ ∈ Δ := (Classical.choose_spec hExistsOutside).1
    have hσNotG : σ ∉ G := (Classical.choose_spec hExistsOutside).2
    have hBreaks : BreaksOutside G w.f := BreaksOutside.of_Sym_eq w.symm_exact
    have hExistsBreak :
        ∃ x : BoolSeq n, w.f (x.rightAct σ) ≠ (w.f x).rightAct σ :=
      hBreaks σ hσNotG
    let x : BoolSeq n := Classical.choose hExistsBreak
    have hxBreak : w.f (x.rightAct σ) ≠ (w.f x).rightAct σ :=
      Classical.choose_spec hExistsBreak
    refine
      { root := x
        packet_is_literal_edgeOrbit :=
          orbitPacketGraph_eq_edgeOrbitPacketGraph w x
        sector_mem_iff := sector_mem_iff_packetCut_and_residualCut w Δ x
        progress := ?_ }
    exact Or.inl (packetCut_lt_ambient_of_breakAt_root w Δ x hσΔ hxBreak)

end ExactWitness

end PermGroupBoolean.Q2fpf

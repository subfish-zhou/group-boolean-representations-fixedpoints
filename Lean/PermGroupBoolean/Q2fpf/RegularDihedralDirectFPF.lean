import PermGroupBoolean.Q2fpf.DirectedCayleyLiteralCompiler
import Mathlib.Data.List.Basic
import Mathlib.GroupTheory.Perm.Fin

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Positive-word generators for the regular dihedral neighbor walk:
`r` is the oriented arc and `s` is the involutive flip. -/
inductive DihedralWordStep
  | r
  | s
  deriving DecidableEq, Repr

/-- Apply one dihedral neighbor step to a vertex. -/
def dihedralStepTarget
    (r s : Equiv.Perm (Fin n)) :
    DihedralWordStep → Fin n → Fin n
  | .r, i => r i
  | .s, i => s i

/-- Follow a positive word in the two neighbor generators. -/
def dihedralWordTarget
    (r s : Equiv.Perm (Fin n)) (i : Fin n) :
    List DihedralWordStep → Fin n
  | [] => i
  | step :: steps => dihedralWordTarget r s (dihedralStepTarget r s step i) steps

@[simp] theorem dihedralStepTarget_r
    (r s : Equiv.Perm (Fin n)) (i : Fin n) :
    dihedralStepTarget r s .r i = r i := rfl

@[simp] theorem dihedralStepTarget_s
    (r s : Equiv.Perm (Fin n)) (i : Fin n) :
    dihedralStepTarget r s .s i = s i := rfl

@[simp] theorem dihedralWordTarget_nil
    (r s : Equiv.Perm (Fin n)) (i : Fin n) :
    dihedralWordTarget r s i [] = i := rfl

@[simp] theorem dihedralWordTarget_cons
    (r s : Equiv.Perm (Fin n)) (i : Fin n)
    (step : DihedralWordStep) (steps : List DihedralWordStep) :
    dihedralWordTarget r s i (step :: steps) =
      dihedralWordTarget r s (dihedralStepTarget r s step i) steps := rfl

/-- Boolean row of the two-point set `{a, b}`. The right-action image is
`{σ⁻¹ a, σ⁻¹ b}`, matching `BoolSeq.rightAct`. -/
def dihedralPairRow (a b : Fin n) : BoolSeq n :=
  fun j => decide (j = a ∨ j = b)

@[simp] theorem dihedralPairRow_apply
    (a b j : Fin n) :
    dihedralPairRow a b j = decide (j = a ∨ j = b) := rfl

@[simp] theorem dihedralPairRow_lambda
    (a b : Fin n) :
    (dihedralPairRow a b).lambda = {a, b} := by
  ext j
  simp [dihedralPairRow, BoolSeq.lambda]

theorem dihedralPairRow_rightAct
    (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    (dihedralPairRow a b).rightAct σ =
      dihedralPairRow (σ⁻¹ a) (σ⁻¹ b) := by
  funext j
  simp [dihedralPairRow, BoolSeq.rightAct_apply,
    Equiv.apply_eq_iff_eq_symm_apply]

theorem dihedralPairRow_true_left
    (a b : Fin n) :
    dihedralPairRow a b a = true := by
  simp [dihedralPairRow]

theorem dihedralPairRow_true_right
    (a b : Fin n) :
    dihedralPairRow a b b = true := by
  simp [dihedralPairRow]

theorem dihedralPairRow_true_iff
    (a b j : Fin n) :
    dihedralPairRow a b j = true ↔ j = a ∨ j = b := by
  simp [dihedralPairRow]

/-- Honest regular-dihedral input data on the actual carrier `Fin n`.

`G` is the target symmetry subgroup acting regularly on vertices via the chosen
root. The neighbor generators `r,s` are the caller-supplied ground
permutations describing the outgoing singleton neighborhood `{r i, s i}`.
They preserve the graph because every element of `G` commutes with both `r`
and `s`, i.e. `G` acts by the left regular action while `r,s` act on the
right. -/
structure RegularDihedralCayleyData
    (G : Subgroup (Equiv.Perm (Fin n))) where
  root : Fin n
  r : Equiv.Perm (Fin n)
  s : Equiv.Perm (Fin n)
  commute_r : ∀ σ ∈ G, Commute σ r
  commute_s : ∀ σ ∈ G, Commute σ s
  reach :
    ∀ i : Fin n, ∃ w : List DihedralWordStep, dihedralWordTarget r s root w = i
  root_regular :
    ∀ i : Fin n, ∃! σ : G, (σ : Equiv.Perm (Fin n)) root = i
  s_involutive : s * s = 1
  s_no_fixed : ∀ i : Fin n, s i ≠ i
  r_step_not_return : ∀ i : Fin n, r (r i) ≠ i
  sr_step_not_return : ∀ i : Fin n, s (r i) ≠ i

namespace RegularDihedralCayleyData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable (d : RegularDihedralCayleyData (n := n) G)

/-- The actual two-point singleton neighborhood used by the literal compiler. -/
def neighbor (i : Fin n) : BoolSeq n :=
  dihedralPairRow (d.r i) (d.s i)

@[simp] theorem neighbor_apply
    (i j : Fin n) :
    d.neighbor i j = decide (j = d.r i ∨ j = d.s i) := rfl

@[simp] theorem neighbor_lambda
    (i : Fin n) :
    (d.neighbor i).lambda = {d.r i, d.s i} := by
  simp [neighbor]

theorem s_apply_apply
    (i : Fin n) :
    d.s (d.s i) = i := by
  have h := congrArg (fun p : Equiv.Perm (Fin n) => p i) d.s_involutive
  simp [Equiv.Perm.mul_apply] at h
  exact h

theorem r_no_fixed
    (i : Fin n) :
    d.r i ≠ i := by
  intro h
  exact d.r_step_not_return i (by simp [h])

theorem r_apply_ne_s_apply
    (i : Fin n) :
    d.r i ≠ d.s i := by
  intro h
  apply d.sr_step_not_return i
  calc
    d.s (d.r i) = d.s (d.s i) := by simpa [h]
    _ = i := d.s_apply_apply i

theorem neighbor_lambda_card
    (i : Fin n) :
    (d.neighbor i).lambda.card = 2 := by
  rw [d.neighbor_lambda, Finset.card_pair]
  exact d.r_apply_ne_s_apply i

theorem rootMover_existsUnique
    (i : Fin n) :
    ∃! σ : G, (σ : Equiv.Perm (Fin n)) d.root = i :=
  d.root_regular i

/-- The unique element of `G` carrying the chosen root to `i`. -/
noncomputable def rootMover (i : Fin n) : G :=
  Classical.choose (ExistsUnique.exists (d.rootMover_existsUnique i))

theorem rootMover_apply_root
    (i : Fin n) :
    ((d.rootMover i : G) : Equiv.Perm (Fin n)) d.root = i :=
  Classical.choose_spec (ExistsUnique.exists (d.rootMover_existsUnique i))

theorem rootMover_unique
    (i : Fin n) (σ : G)
    (hσ : (σ : Equiv.Perm (Fin n)) d.root = i) :
    σ = d.rootMover i := by
  rcases d.rootMover_existsUnique i with ⟨τ, hτ, huniq⟩
  have hrootMover : (((d.rootMover i : G) : Equiv.Perm (Fin n)) d.root = i) :=
    d.rootMover_apply_root i
  exact (huniq σ hσ).trans (huniq (d.rootMover i) hrootMover).symm

private theorem inv_apply_of_commute
    {σ τ : Equiv.Perm (Fin n)} (h : Commute σ τ) (i : Fin n) :
    σ⁻¹ (τ i) = τ (σ⁻¹ i) := by
  have hEq : σ⁻¹ * τ = τ * σ⁻¹ := h.inv_left.eq
  exact congrArg (fun p : Equiv.Perm (Fin n) => p i) hEq

theorem neighbor_equivariant
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (i : Fin n) :
    d.neighbor (σ⁻¹ i) = (d.neighbor i).rightAct σ := by
  calc
    d.neighbor (σ⁻¹ i)
        = dihedralPairRow (σ⁻¹ (d.r i)) (σ⁻¹ (d.s i)) := by
            rw [neighbor]
            congr 1
            · exact (inv_apply_of_commute (d.commute_r σ hσ) i).symm
            · exact (inv_apply_of_commute (d.commute_s σ hσ) i).symm
    _ = (d.neighbor i).rightAct σ := by
          symm
          simpa [neighbor] using dihedralPairRow_rightAct (d.r i) (d.s i) σ

theorem neighbor_ne_zero
    (i : Fin n) :
    d.neighbor i ≠ BoolSeq.zero := by
  intro h
  have hval := congrFun h (d.r i)
  simp [neighbor, dihedralPairRow, BoolSeq.zero] at hval

theorem neighbor_ne_one
    (i : Fin n) :
    d.neighbor i ≠ BoolSeq.one := by
  intro h
  have hval := congrFun h i
  have hmem : i = d.r i ∨ i = d.s i := by
    simpa [neighbor, dihedralPairRow, BoolSeq.one] using hval.symm
  rcases hmem with hr | hs
  · exact d.r_no_fixed i hr.symm
  · exact d.s_no_fixed i hs.symm

theorem neighbor_ne_singleton
    (i : Fin n) :
    d.neighbor i ≠ groundSingletonRow i := by
  intro h
  have hval := congrFun h (d.r i)
  have hr : d.r i ≠ i := d.r_no_fixed i
  simp [neighbor, dihedralPairRow, groundSingletonRow, hr] at hval

/-- Arc relation on `Fin n` induced by the singleton-neighborhood graph. -/
def IsArc (i j : Fin n) : Prop :=
  d.neighbor i j = true

/-- The intrinsic bidirectional outgoing arcs. -/
def IsBidirectionalArc (i j : Fin n) : Prop :=
  d.IsArc i j ∧ d.IsArc j i

theorem isArc_iff
    (i j : Fin n) :
    d.IsArc i j ↔ j = d.r i ∨ j = d.s i := by
  simp [IsArc, neighbor, dihedralPairRow]

theorem isBidirectionalArc_iff
    (i j : Fin n) :
    d.IsBidirectionalArc i j ↔ j = d.s i := by
  constructor
  · intro hBid
    rcases (d.isArc_iff i j).1 hBid.1 with hj | hj
    · subst hj
      rcases (d.isArc_iff (d.r i) i).1 hBid.2 with hrr | hsr
      · exact False.elim (d.r_step_not_return i hrr.symm)
      · exact False.elim (d.sr_step_not_return i hsr.symm)
    · exact hj
  · intro hj
    subst hj
    refine ⟨?_, ?_⟩
    · exact (d.isArc_iff i (d.s i)).2 (Or.inr rfl)
    · exact (d.isArc_iff (d.s i) i).2 (Or.inr (d.s_apply_apply i).symm)

theorem preservesPairwise_of_mem
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    preservesPairwise
      (directedSingletonNeighborhoodGraphOf d.neighbor) σ := by
  intro p hp
  rcases hp with ⟨i, hp1, hp2⟩
  refine ⟨σ⁻¹ i, ?_, ?_⟩
  · rw [hp1, groundSingletonRow_rightAct]
  · rw [hp2, d.neighbor_equivariant hσ]

theorem subgroup_le_graphStab_top :
    G ≤ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
      (directedSingletonNeighborhoodGraphOf d.neighbor) := by
  intro σ hσ
  refine ⟨by simp, d.preservesPairwise_of_mem hσ, ?_⟩
  exact d.preservesPairwise_of_mem ((G).inv_mem hσ)

private theorem neighbor_rightAct_eq_of_preserves
    {σ : Equiv.Perm (Fin n)}
    (hσPres : preservesPairwise
      (directedSingletonNeighborhoodGraphOf d.neighbor) σ)
    (i : Fin n) :
    (d.neighbor i).rightAct σ = d.neighbor (σ⁻¹ i) := by
  have hEdge :
      (groundSingletonRow i, d.neighbor i) ∈
        directedSingletonNeighborhoodGraphOf d.neighbor := by
    exact ⟨i, rfl, rfl⟩
  rcases hσPres _ hEdge with ⟨u, hu1, hu2⟩
  have hu : u = σ⁻¹ i := by
    apply groundSingletonRow_injective
    simpa [groundSingletonRow_rightAct] using hu1.symm
  simpa [hu] using hu2

theorem isArc_inv_image_of_preserves
    {σ : Equiv.Perm (Fin n)}
    (hσPres : preservesPairwise
      (directedSingletonNeighborhoodGraphOf d.neighbor) σ)
    {i j : Fin n} (hArc : d.IsArc i j) :
    d.IsArc (σ⁻¹ i) (σ⁻¹ j) := by
  have hEq := d.neighbor_rightAct_eq_of_preserves hσPres i
  have hval := congrFun hEq (σ⁻¹ j)
  have hval' :
      d.neighbor i j = d.neighbor (σ⁻¹ i) (σ⁻¹ j) := by
    simpa [BoolSeq.rightAct_apply] using hval
  rw [IsArc] at hArc ⊢
  exact hval'.symm.trans hArc

theorem isBidirectionalArc_inv_image_of_preserves
    {σ : Equiv.Perm (Fin n)}
    (hσPres : preservesPairwise
      (directedSingletonNeighborhoodGraphOf d.neighbor) σ)
    {i j : Fin n} (hBid : d.IsBidirectionalArc i j) :
    d.IsBidirectionalArc (σ⁻¹ i) (σ⁻¹ j) := by
  exact ⟨d.isArc_inv_image_of_preserves hσPres hBid.1,
    d.isArc_inv_image_of_preserves hσPres hBid.2⟩

theorem inv_fix_s_of_mem_graphStab
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
      (directedSingletonNeighborhoodGraphOf d.neighbor))
    {i : Fin n} (hfix : σ⁻¹ i = i) :
    σ⁻¹ (d.s i) = d.s i := by
  have hBid :
      d.IsBidirectionalArc (σ⁻¹ i) (σ⁻¹ (d.s i)) := by
    exact d.isBidirectionalArc_inv_image_of_preserves hσ.2.1
      ((d.isBidirectionalArc_iff i (d.s i)).2 rfl)
  have hBid' :
      d.IsBidirectionalArc i (σ⁻¹ (d.s i)) := by
    simpa [hfix] using hBid
  exact (d.isBidirectionalArc_iff i (σ⁻¹ (d.s i))).1 hBid'

theorem inv_fix_r_of_mem_graphStab
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
      (directedSingletonNeighborhoodGraphOf d.neighbor))
    {i : Fin n} (hfix : σ⁻¹ i = i) :
    σ⁻¹ (d.r i) = d.r i := by
  have hsfix : σ⁻¹ (d.s i) = d.s i :=
    d.inv_fix_s_of_mem_graphStab hσ hfix
  have hArc :
      d.IsArc (σ⁻¹ i) (σ⁻¹ (d.r i)) := by
    exact d.isArc_inv_image_of_preserves hσ.2.1
      ((d.isArc_iff i (d.r i)).2 (Or.inl rfl))
  have hArc' : d.IsArc i (σ⁻¹ (d.r i)) := by
    simpa [hfix] using hArc
  rcases (d.isArc_iff i (σ⁻¹ (d.r i))).1 hArc' with hr | hs
  · exact hr
  · exfalso
    exact d.r_apply_ne_s_apply i (((σ⁻¹).injective (hs.trans hsfix.symm)))

theorem inv_fix_wordTarget_of_mem_graphStab
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
      (directedSingletonNeighborhoodGraphOf d.neighbor)) :
    ∀ {i : Fin n}, σ⁻¹ i = i → ∀ w : List DihedralWordStep,
      σ⁻¹ (dihedralWordTarget d.r d.s i w) = dihedralWordTarget d.r d.s i w := by
  intro i hfix w
  induction w generalizing i with
  | nil =>
      simpa using hfix
  | cons step steps ih =>
      cases step with
      | r =>
          have hfix' : σ⁻¹ (d.r i) = d.r i :=
            d.inv_fix_r_of_mem_graphStab hσ hfix
          simpa using ih hfix'
      | s =>
          have hfix' : σ⁻¹ (d.s i) = d.s i :=
            d.inv_fix_s_of_mem_graphStab hσ hfix
          simpa using ih hfix'

theorem eq_one_of_mem_graphStab_fixing_root
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
      (directedSingletonNeighborhoodGraphOf d.neighbor))
    (hroot : σ d.root = d.root) :
    σ = 1 := by
  have hrootInv : σ⁻¹ d.root = d.root := by
    have h := congrArg (fun x => σ⁻¹ x) hroot
    simpa using h.symm
  have hInv : σ⁻¹ = 1 := by
    rw [Equiv.Perm.ext_iff]
    intro i
    rcases d.reach i with ⟨w, hw⟩
    simpa [hw] using d.inv_fix_wordTarget_of_mem_graphStab hσ hrootInv w
  simpa using congrArg Inv.inv hInv

theorem graphStab_top_eq :
    graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
      (directedSingletonNeighborhoodGraphOf d.neighbor) = G := by
  apply le_antisymm
  · intro σ hσ
    let g : G := d.rootMover (σ d.root)
    have hgroot : ((g : G) : Equiv.Perm (Fin n)) d.root = σ d.root :=
      d.rootMover_apply_root (σ d.root)
    have hgStab :
        ((g : G) : Equiv.Perm (Fin n)) ∈
          graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
            (directedSingletonNeighborhoodGraphOf d.neighbor) :=
      d.subgroup_le_graphStab_top g.property
    have hdelta :
        ((g : G) : Equiv.Perm (Fin n))⁻¹ * σ ∈
          graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
            (directedSingletonNeighborhoodGraphOf d.neighbor) :=
      (graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
        (directedSingletonNeighborhoodGraphOf d.neighbor)).mul_mem
        ((graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n)))
          (directedSingletonNeighborhoodGraphOf d.neighbor)).inv_mem hgStab)
        hσ
    have hdeltaRoot :
        (((g : G) : Equiv.Perm (Fin n))⁻¹ * σ) d.root = d.root := by
      have h := congrArg (fun x => (((g : G) : Equiv.Perm (Fin n))⁻¹ x) ) hgroot
      simpa [Equiv.Perm.mul_apply] using h.symm
    have hdeltaEq :
        ((g : G) : Equiv.Perm (Fin n))⁻¹ * σ = 1 :=
      d.eq_one_of_mem_graphStab_fixing_root hdelta hdeltaRoot
    have hσeq : σ = ((g : G) : Equiv.Perm (Fin n)) := by
      calc
        σ = 1 * σ := by simp
        _ = ((((g : G) : Equiv.Perm (Fin n)) *
              ((g : G) : Equiv.Perm (Fin n))⁻¹) * σ) := by simp
        _ = ((g : G) : Equiv.Perm (Fin n)) *
              (((g : G) : Equiv.Perm (Fin n))⁻¹ * σ) := by
                rw [mul_assoc]
        _ = (g : Equiv.Perm (Fin n)) * 1 := by rw [hdeltaEq]
        _ = (g : Equiv.Perm (Fin n)) := by simp
    rw [hσeq]
    exact g.property
  · exact d.subgroup_le_graphStab_top

/-- Compiler input extracted from the transparent dihedral data. -/
noncomputable def directedLiteralData :
    DirectedCayleyLiteralData (n := n) G where
  neighbor := d.neighbor
  neighbor_equivariant := by
    intro σ hσ i
    exact d.neighbor_equivariant hσ i
  neighbor_ne_singleton := d.neighbor_ne_singleton
  neighbor_ne_zero := d.neighbor_ne_zero
  neighbor_ne_one := d.neighbor_ne_one
  graphStab_top_eq := d.graphStab_top_eq

/-- Actual total Boolean map compiled from the regular-dihedral neighbor data. -/
noncomputable def directedLiteralMap : BoolSeq n → BoolSeq n :=
  d.directedLiteralData.directedCayleyLiteralMap

@[simp] theorem directedLiteralMap_apply_singleton
    (i : Fin n) :
    d.directedLiteralMap (groundSingletonRow i) = d.neighbor i := by
  simpa [directedLiteralMap, directedLiteralData] using
    d.directedLiteralData.directedCayleyLiteralMap_apply_singleton i

theorem directedLiteralMap_of_not_singleton
    {x : BoolSeq n} (hx : ∀ i : Fin n, x ≠ groundSingletonRow i) :
    d.directedLiteralMap x = x.complement := by
  simpa [directedLiteralMap] using
    d.directedLiteralData.directedCayleyLiteralMap_of_not_singleton hx

theorem directedLiteralMap_symmetry_exact :
    Sym d.directedLiteralMap = G := by
  simpa [directedLiteralMap] using
    d.directedLiteralData.directedCayleyLiteralMap_symmetry_exact

theorem directedLiteralMap_fixedPointFree [NeZero n] :
    FixedPointFree d.directedLiteralMap := by
  simpa [directedLiteralMap] using
    d.directedLiteralData.directedCayleyLiteralMap_fixedPointFree

theorem toFPFRepresentable [NeZero n]
    (d : RegularDihedralCayleyData (n := n) G) :
    FPFRepresentable G := by
  let c : DirectedCayleyLiteralData (n := n) G :=
    RegularDihedralCayleyData.directedLiteralData d
  exact DirectedCayleyLiteralData.toFPFRepresentable c

end RegularDihedralCayleyData

end PermGroupBoolean.Q2fpf

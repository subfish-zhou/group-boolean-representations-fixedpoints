import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- The actual directed literal graph carried by one edge packet. -/
def multiSeamLiteralGraph
    {n : Nat} {E : Type*}
    (source : E → Set (BoolSeq n))
    (label : E → BoolSeq n → BoolSeq n)
    (e : E) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∈ source e ∧ p.2 = label e p.1}

/-- Honest finite input data for the proper-subdirect multi-seam compiler.

Each ledger subgroup is recovered from the actual literal graph of its edge
inside the common ambient subgroup. Exact recovery of the target is supplied
only as the full meet of those ledger subgroups. -/
structure ProperSubdirectMultiSeamData
    (E : Type*) [Fintype E] [DecidableEq E]
    (n : Nat)
    (G P : Subgroup (Equiv.Perm (Fin n))) where
  target_le_ambient : G ≤ P
  source : E → Set (BoolSeq n)
  source_pairwise_disjoint :
    ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (source e₁) (source e₂)
  source_ambient_invariant :
    ∀ e x, x ∈ source e →
      ∀ σ, σ ∈ P → x.rightAct σ ∈ source e
  label : E → BoolSeq n → BoolSeq n
  label_fixedPointFree :
    ∀ e x, x ∈ source e → label e x ≠ x
  label_equivariant :
    ∀ e σ, σ ∈ G →
      ∀ x, x ∈ source e →
        label e (x.rightAct σ) = (label e x).rightAct σ
  K : E → Subgroup (Equiv.Perm (Fin n))
  edgeGraphStabilizer_eq :
    ∀ e, graphStabIn P (multiSeamLiteralGraph source label e) = K e
  ledger_meet_eq :
    (⨅ e, K e) = G

namespace ProperSubdirectMultiSeamData

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n : Nat}
variable {G P : Subgroup (Equiv.Perm (Fin n))}

def edgeGraph (d : ProperSubdirectMultiSeamData E n G P) (e : E) :
    Set (BoolSeq n × BoolSeq n) :=
  multiSeamLiteralGraph d.source d.label e

@[simp] theorem mem_edgeGraph
    (d : ProperSubdirectMultiSeamData E n G P)
    {e : E} {x y : BoolSeq n} :
    (x, y) ∈ d.edgeGraph e ↔ x ∈ d.source e ∧ y = d.label e x :=
  Iff.rfl

/-- The union of all source packets. -/
def packetUnion (d : ProperSubdirectMultiSeamData E n G P) : Set (BoolSeq n) :=
  {x | ∃ e, x ∈ d.source e}

@[simp] theorem mem_packetUnion
    (d : ProperSubdirectMultiSeamData E n G P)
    {x : BoolSeq n} :
    x ∈ d.packetUnion ↔ ∃ e, x ∈ d.source e :=
  Iff.rfl

/-- Select the unique edge whose packet contains `x`; use Boolean complement
when `x` lies outside every packet. -/
noncomputable def compiledMap
    (d : ProperSubdirectMultiSeamData E n G P) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact if h : ∃ e, x ∈ d.source e then d.label (Classical.choose h) x
    else x.complement

private theorem chosen_edge_eq
    (d : ProperSubdirectMultiSeamData E n G P)
    {x : BoolSeq n}
    (hAny : ∃ e, x ∈ d.source e)
    (e : E)
    (hx : x ∈ d.source e) :
    Classical.choose hAny = e := by
  by_contra hne
  have hDisjoint :=
    Set.disjoint_left.mp
      (d.source_pairwise_disjoint (Classical.choose hAny) e hne)
  exact hDisjoint (Classical.choose_spec hAny) hx

@[simp] theorem compiledMap_on_source
    (d : ProperSubdirectMultiSeamData E n G P)
    {e : E} {x : BoolSeq n}
    (hx : x ∈ d.source e) :
    d.compiledMap x = d.label e x := by
  classical
  let hAny : ∃ e, x ∈ d.source e := ⟨e, hx⟩
  rw [compiledMap, dif_pos hAny]
  rw [d.chosen_edge_eq hAny e hx]

@[simp] theorem compiledMap_off_all_sources
    (d : ProperSubdirectMultiSeamData E n G P)
    {x : BoolSeq n}
    (hx : ∀ e, x ∉ d.source e) :
    d.compiledMap x = x.complement := by
  classical
  rw [compiledMap, dif_neg]
  exact fun ⟨e, hxe⟩ => hx e hxe

theorem source_mem_iff_rightAct_of_mem_ambient
    (d : ProperSubdirectMultiSeamData E n G P)
    (e : E) (x : BoolSeq n)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ P) :
    x ∈ d.source e ↔ x.rightAct σ ∈ d.source e := by
  constructor
  · intro hx
    exact d.source_ambient_invariant e x hx σ hσ
  · intro hx
    have hBack :=
      d.source_ambient_invariant e (x.rightAct σ) hx σ⁻¹ (P.inv_mem hσ)
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_packetUnion_iff_compiledMap_ne_complement
    (d : ProperSubdirectMultiSeamData E n G P)
    (hNoncomp : ∀ e x, x ∈ d.source e → d.label e x ≠ x.complement)
    {x : BoolSeq n} :
    x ∈ d.packetUnion ↔ d.compiledMap x ≠ x.complement := by
  constructor
  · rintro ⟨e, hx⟩
    rw [d.compiledMap_on_source hx]
    exact hNoncomp e x hx
  · intro hCompiled
    by_contra hx
    have hxOff : ∀ e, x ∉ d.source e := by
      intro e hxe
      exact hx ⟨e, hxe⟩
    rw [d.compiledMap_off_all_sources hxOff] at hCompiled
    exact hCompiled rfl

theorem compiledMap_fixedPointFree
    [NeZero n]
    (d : ProperSubdirectMultiSeamData E n G P) :
    FixedPointFree d.compiledMap := by
  intro x
  by_cases hAny : ∃ e, x ∈ d.source e
  · obtain ⟨e, hx⟩ := hAny
    rw [d.compiledMap_on_source hx]
    exact d.label_fixedPointFree e x hx
  · have hx : ∀ e, x ∉ d.source e := by
      intro e hxe
      exact hAny ⟨e, hxe⟩
    rw [d.compiledMap_off_all_sources hx]
    exact complement_ne_self x

theorem compiledMap_isGMap
    (d : ProperSubdirectMultiSeamData E n G P) :
    IsGMap G d.compiledMap := by
  intro σ hσG x
  have hσP : σ ∈ P := d.target_le_ambient hσG
  by_cases hAny : ∃ e, x ∈ d.source e
  · obtain ⟨e, hx⟩ := hAny
    have hxMoved : x.rightAct σ ∈ d.source e :=
      (d.source_mem_iff_rightAct_of_mem_ambient e x hσP).1 hx
    rw [d.compiledMap_on_source hxMoved, d.compiledMap_on_source hx]
    exact d.label_equivariant e σ hσG x hx
  · have hx : ∀ e, x ∉ d.source e := by
      intro e hxe
      exact hAny ⟨e, hxe⟩
    have hxMoved : ∀ e, x.rightAct σ ∉ d.source e := by
      intro e hxe
      exact hx e ((d.source_mem_iff_rightAct_of_mem_ambient e x hσP).2 hxe)
    rw [d.compiledMap_off_all_sources hxMoved, d.compiledMap_off_all_sources hx]
    exact complement_rightAct x σ

theorem packetUnion_rightAct_mem_of_mem_Sym
    (d : ProperSubdirectMultiSeamData E n G P)
    (hNoncomp : ∀ e x, x ∈ d.source e → d.label e x ≠ x.complement)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap)
    {x : BoolSeq n}
    (hx : x ∈ d.packetUnion) :
    x.rightAct σ ∈ d.packetUnion := by
  rw [d.mem_packetUnion_iff_compiledMap_ne_complement hNoncomp]
  intro hEq
  have hxNe : d.compiledMap x ≠ x.complement :=
    (d.mem_packetUnion_iff_compiledMap_ne_complement hNoncomp).1 hx
  apply hxNe
  have hAct :
      (d.compiledMap x).rightAct σ = x.complement.rightAct σ := by
    calc
      (d.compiledMap x).rightAct σ = d.compiledMap (x.rightAct σ) := by
        simpa using (hσ x).symm
      _ = (x.rightAct σ).complement := hEq
      _ = x.complement.rightAct σ := complement_rightAct x σ
  have hBack := congrArg (fun y => y.rightAct σ⁻¹) hAct
  simpa [← BoolSeq.rightAct_mul] using hBack

theorem packetUnion_mem_iff_rightAct_of_mem_Sym
    (d : ProperSubdirectMultiSeamData E n G P)
    (hNoncomp : ∀ e x, x ∈ d.source e → d.label e x ≠ x.complement)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap)
    (x : BoolSeq n) :
    x ∈ d.packetUnion ↔ x.rightAct σ ∈ d.packetUnion := by
  constructor
  · exact d.packetUnion_rightAct_mem_of_mem_Sym hNoncomp hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym d.compiledMap := (Sym d.compiledMap).inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ d.packetUnion :=
      d.packetUnion_rightAct_mem_of_mem_Sym hNoncomp hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem symm_le_relationStabilizer_packetUnion
    (d : ProperSubdirectMultiSeamData E n G P)
    (hNoncomp : ∀ e x, x ∈ d.source e → d.label e x ≠ x.complement) :
    Sym d.compiledMap ≤ relationStabilizer d.packetUnion := by
  intro σ hσ x
  exact d.packetUnion_mem_iff_rightAct_of_mem_Sym hNoncomp hσ x

theorem preserves_edgeGraph_of_mem_Sym_of_mem_ambient
    (d : ProperSubdirectMultiSeamData E n G P)
    {σ : Equiv.Perm (Fin n)}
    (hσSym : σ ∈ Sym d.compiledMap)
    (hσP : σ ∈ P)
    (e : E) :
    preservesPairwise (d.edgeGraph e) σ := by
  rintro ⟨x, y⟩ hxy
  change x ∈ d.source e ∧ y = d.label e x at hxy
  rcases hxy with ⟨hx, rfl⟩
  have hxMoved : x.rightAct σ ∈ d.source e :=
    (d.source_mem_iff_rightAct_of_mem_ambient e x hσP).1 hx
  refine ⟨hxMoved, ?_⟩
  have hEquivariance := hσSym x
  rw [d.compiledMap_on_source hxMoved, d.compiledMap_on_source hx] at hEquivariance
  exact hEquivariance.symm

/-- Core nonabelian recovery theorem: intersecting the compiled symmetry group
with the ambient subgroup is exactly the target subgroup. -/
theorem compiledMap_symm_inf_ambient_eq
    (d : ProperSubdirectMultiSeamData E n G P) :
    Sym d.compiledMap ⊓ P = G := by
  apply le_antisymm
  · intro σ hσ
    have hAll : σ ∈ ⨅ e, d.K e := by
      rw [Subgroup.mem_iInf]
      intro e
      rw [← d.edgeGraphStabilizer_eq e]
      refine ⟨hσ.2, ?_, ?_⟩
      · exact d.preserves_edgeGraph_of_mem_Sym_of_mem_ambient hσ.1 hσ.2 e
      · exact d.preserves_edgeGraph_of_mem_Sym_of_mem_ambient
          ((Sym d.compiledMap).inv_mem hσ.1) (P.inv_mem hσ.2) e
    rw [d.ledger_meet_eq] at hAll
    exact hAll
  · intro σ hσG
    exact ⟨d.compiledMap_isGMap.le_Sym hσG, d.target_le_ambient hσG⟩

/-- An explicit ambient seal upgrades the intrinsic intersection theorem to
full symmetry exactness. -/
theorem compiledMap_symm_eq_of_le_ambient
    (d : ProperSubdirectMultiSeamData E n G P)
    (hSeal : Sym d.compiledMap ≤ P) :
    Sym d.compiledMap = G := by
  apply le_antisymm
  · intro σ hσ
    have hσInter : σ ∈ Sym d.compiledMap ⊓ P := ⟨hσ, hSeal hσ⟩
    rw [d.compiledMap_symm_inf_ambient_eq] at hσInter
    exact hσInter
  · exact d.compiledMap_isGMap.le_Sym

/-- The same explicit ambient seal yields a fixed-point-free representation. -/
theorem compiledMap_fpfRepresentable_of_le_ambient
    [NeZero n]
    (d : ProperSubdirectMultiSeamData E n G P)
    (hSeal : Sym d.compiledMap ≤ P) :
    BooleanQ2.FPFRepresentable G := by
  exact ⟨d.compiledMap, d.compiledMap_symm_eq_of_le_ambient hSeal,
    d.compiledMap_fixedPointFree⟩

theorem compiledMap_symm_le_ambient_of_packetUnion_relationStabilizer_le
    (d : ProperSubdirectMultiSeamData E n G P)
    (hNoncomp : ∀ e x, x ∈ d.source e → d.label e x ≠ x.complement)
    (hAmbient : relationStabilizer d.packetUnion ≤ P) :
    Sym d.compiledMap ≤ P := by
  intro σ hσ
  exact hAmbient (d.symm_le_relationStabilizer_packetUnion hNoncomp hσ)

theorem compiledMap_symm_eq_of_packetUnion_relationStabilizer_le
    (d : ProperSubdirectMultiSeamData E n G P)
    (hNoncomp : ∀ e x, x ∈ d.source e → d.label e x ≠ x.complement)
    (hAmbient : relationStabilizer d.packetUnion ≤ P) :
    Sym d.compiledMap = G := by
  exact d.compiledMap_symm_eq_of_le_ambient
    (d.compiledMap_symm_le_ambient_of_packetUnion_relationStabilizer_le
      hNoncomp hAmbient)

theorem compiledMap_fpfRepresentable_of_packetUnion_relationStabilizer_le
    [NeZero n]
    (d : ProperSubdirectMultiSeamData E n G P)
    (hNoncomp : ∀ e x, x ∈ d.source e → d.label e x ≠ x.complement)
    (hAmbient : relationStabilizer d.packetUnion ≤ P) :
    BooleanQ2.FPFRepresentable G := by
  exact d.compiledMap_fpfRepresentable_of_le_ambient
    (d.compiledMap_symm_le_ambient_of_packetUnion_relationStabilizer_le
      hNoncomp hAmbient)

end ProperSubdirectMultiSeamData

end

end PermGroupBoolean.Q2fpf

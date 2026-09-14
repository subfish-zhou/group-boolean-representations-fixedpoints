import PermGroupBoolean.Q2fpf.FixedOrbitReplacement

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

def unsafePacketUnion {E : Type*} {n : Nat} (source : E → Set (BoolSeq n)) :
    Set (BoolSeq n) :=
  {x | ∃ e, x ∈ source e}

def unsafePacketColourClass {E : Type*} {n : Nat}
    (source : E → Set (BoolSeq n)) (recolour : E → Fin 3) (c : Fin 3) :
    Set (BoolSeq n) :=
  {x | ∃ e, recolour e = c ∧ x ∈ source e}

def unsafePacketThreeColorMap {E : Type*} {n : Nat}
    [Fintype E] [DecidableEq E]
    (source : E → Set (BoolSeq n))
    (recolour : E → Fin 3)
    (row : Fin 3 → BoolSeq n → BoolSeq n)
    (goodSeam : Set (BoolSeq n))
    (goodLabel : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact if h : ∃ e, x ∈ source e then
      row (recolour (Classical.choose h)) x
    else if x ∈ goodSeam then goodLabel x
    else x.complement

structure UnsafePacketThreeColorCompilerData
    (E : Type*) [Fintype E] [DecidableEq E]
    (n : Nat) (G : Subgroup (Equiv.Perm (Fin n))) where
  unsafeRegion : Set (BoolSeq n)
  source : E → Set (BoolSeq n)
  source_pairwise_disjoint :
    ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (source e₁) (source e₂)
  source_G_invariant :
    ∀ e x, x ∈ source e → ∀ σ, σ ∈ G → x.rightAct σ ∈ source e
  source_coverage :
    unsafePacketUnion source = unsafeRegion
  recolour : E → Fin 3
  row : Fin 3 → BoolSeq n → BoolSeq n
  row_ground_natural : ∀ c, GroundNaturalTarget (row c)
  row_fixedPointFree :
    ∀ e x, x ∈ source e → row (recolour e) x ≠ x
  goodSeam : Set (BoolSeq n)
  goodLabel : BoolSeq n → BoolSeq n
  goodSeam_disjoint_unsafe :
    Disjoint goodSeam unsafeRegion
  goodSeam_G_invariant :
    ∀ x, x ∈ goodSeam → ∀ σ, σ ∈ G → x.rightAct σ ∈ goodSeam
  goodLabel_G_equivariant :
    ∀ σ, σ ∈ G → ∀ x, x ∈ goodSeam →
      goodLabel (x.rightAct σ) = (goodLabel x).rightAct σ
  goodLabel_fixedPointFree :
    ∀ x, x ∈ goodSeam → goodLabel x ≠ x
  final_visible_decoder :
    ∀ σ, σ ∈ Sym (unsafePacketThreeColorMap source recolour row goodSeam goodLabel) →
      σ ∈
        ((⨅ c : Fin 3,
            relationStabilizer (unsafePacketColourClass source recolour c)) ⊓
          relationStabilizer goodSeam)
  final_visible_stabilizer_eq :
    (⨅ c : Fin 3,
        relationStabilizer (unsafePacketColourClass source recolour c)) ⊓
      relationStabilizer goodSeam = G

namespace UnsafePacketThreeColorCompilerData

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n : Nat} {G : Subgroup (Equiv.Perm (Fin n))}
variable (d : UnsafePacketThreeColorCompilerData E n G)

def compiledMap : BoolSeq n → BoolSeq n :=
  unsafePacketThreeColorMap d.source d.recolour d.row d.goodSeam d.goodLabel

def colourClass (c : Fin 3) : Set (BoolSeq n) :=
  unsafePacketColourClass d.source d.recolour c

def finalVisibleStabilizer : Subgroup (Equiv.Perm (Fin n)) :=
  (⨅ c : Fin 3, relationStabilizer (d.colourClass c)) ⊓
    relationStabilizer d.goodSeam

@[simp] theorem mem_unsafePacketUnion {x : BoolSeq n} :
    x ∈ unsafePacketUnion d.source ↔ ∃ e, x ∈ d.source e := Iff.rfl

theorem source_mem_unsafeRegion {e : E} {x : BoolSeq n}
    (hx : x ∈ d.source e) : x ∈ d.unsafeRegion := by
  rw [← d.source_coverage]
  exact ⟨e, hx⟩

theorem source_not_mem_goodSeam {e : E} {x : BoolSeq n}
    (hx : x ∈ d.source e) : x ∉ d.goodSeam := by
  intro hGood
  exact Set.disjoint_left.mp d.goodSeam_disjoint_unsafe hGood
    (d.source_mem_unsafeRegion hx)

private theorem chosen_source_eq {x : BoolSeq n} (hAny : ∃ e, x ∈ d.source e)
    (e : E) (hx : x ∈ d.source e) :
    Classical.choose hAny = e := by
  by_contra hne
  exact Set.disjoint_left.mp
    (d.source_pairwise_disjoint (Classical.choose hAny) e hne)
    (Classical.choose_spec hAny) hx

@[simp] theorem compiledMap_on_source {e : E} {x : BoolSeq n}
    (hx : x ∈ d.source e) :
    d.compiledMap x = d.row (d.recolour e) x := by
  classical
  let hAny : ∃ e, x ∈ d.source e := ⟨e, hx⟩
  rw [compiledMap, unsafePacketThreeColorMap, dif_pos hAny]
  rw [d.chosen_source_eq hAny e hx]

@[simp] theorem compiledMap_on_goodSeam {x : BoolSeq n}
    (hxSource : ∀ e, x ∉ d.source e) (hx : x ∈ d.goodSeam) :
    d.compiledMap x = d.goodLabel x := by
  classical
  rw [compiledMap, unsafePacketThreeColorMap, dif_neg]
  · simp [hx]
  · exact fun h => hxSource (Classical.choose h) (Classical.choose_spec h)

@[simp] theorem compiledMap_on_complement_background {x : BoolSeq n}
    (hxSource : ∀ e, x ∉ d.source e) (hxGood : x ∉ d.goodSeam) :
    d.compiledMap x = x.complement := by
  classical
  rw [compiledMap, unsafePacketThreeColorMap, dif_neg]
  · simp [hxGood]
  · exact fun h => hxSource (Classical.choose h) (Classical.choose_spec h)

theorem source_mem_iff_rightAct_of_mem_G {e : E} {x : BoolSeq n}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    x ∈ d.source e ↔ x.rightAct σ ∈ d.source e := by
  constructor
  · intro hx
    exact d.source_G_invariant e x hx σ hσ
  · intro hx
    have hBack := d.source_G_invariant e (x.rightAct σ) hx σ⁻¹ (G.inv_mem hσ)
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem goodSeam_mem_iff_rightAct_of_mem_G {x : BoolSeq n}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    x ∈ d.goodSeam ↔ x.rightAct σ ∈ d.goodSeam := by
  constructor
  · intro hx
    exact d.goodSeam_G_invariant x hx σ hσ
  · intro hx
    have hBack := d.goodSeam_G_invariant (x.rightAct σ) hx σ⁻¹ (G.inv_mem hσ)
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem compiledMap_fixedPointFree [NeZero n] :
    FixedPointFree d.compiledMap := by
  intro x
  by_cases hAny : ∃ e, x ∈ d.source e
  · obtain ⟨e, hx⟩ := hAny
    rw [d.compiledMap_on_source hx]
    exact d.row_fixedPointFree e x hx
  · have hNo : ∀ e, x ∉ d.source e := fun e hxe => hAny ⟨e, hxe⟩
    by_cases hGood : x ∈ d.goodSeam
    · rw [d.compiledMap_on_goodSeam hNo hGood]
      exact d.goodLabel_fixedPointFree x hGood
    · rw [d.compiledMap_on_complement_background hNo hGood]
      exact complement_ne_self x

theorem compiledMap_isGMap : IsGMap G d.compiledMap := by
  intro σ hσ x
  by_cases hAny : ∃ e, x ∈ d.source e
  · obtain ⟨e, hx⟩ := hAny
    have hxσ : x.rightAct σ ∈ d.source e :=
      (d.source_mem_iff_rightAct_of_mem_G hσ).1 hx
    rw [d.compiledMap_on_source hxσ, d.compiledMap_on_source hx]
    exact d.row_ground_natural (d.recolour e) x σ
  · have hNo : ∀ e, x ∉ d.source e := fun e hxe => hAny ⟨e, hxe⟩
    by_cases hGood : x ∈ d.goodSeam
    · have hGoodσ : x.rightAct σ ∈ d.goodSeam :=
        (d.goodSeam_mem_iff_rightAct_of_mem_G hσ).1 hGood
      rw [d.compiledMap_on_goodSeam hNo hGood,
        d.compiledMap_on_goodSeam (fun e hxe =>
          hNo e ((d.source_mem_iff_rightAct_of_mem_G hσ).2 hxe)) hGoodσ]
      exact d.goodLabel_G_equivariant σ hσ x hGood
    · have hGoodσ : x.rightAct σ ∉ d.goodSeam := by
        intro h
        exact hGood ((d.goodSeam_mem_iff_rightAct_of_mem_G hσ).2 h)
      rw [d.compiledMap_on_complement_background hNo hGood,
        d.compiledMap_on_complement_background (fun e hxe =>
          hNo e ((d.source_mem_iff_rightAct_of_mem_G hσ).2 hxe)) hGoodσ]
      exact complement_rightAct x σ

theorem compiledMap_symm_eq :
    Sym d.compiledMap = G := by
  apply le_antisymm
  · intro σ hσ
    have hDecoder := d.final_visible_decoder σ hσ
    rw [← d.final_visible_stabilizer_eq]
    exact hDecoder
  · exact d.compiledMap_isGMap.le_Sym

theorem toFPFRepresentable (d : UnsafePacketThreeColorCompilerData E n G)
    [NeZero n] :
    FPFRepresentable G := by
  exact ⟨compiledMap d, compiledMap_symm_eq d, compiledMap_fixedPointFree d⟩

end UnsafePacketThreeColorCompilerData

end
end PermGroupBoolean.Q2fpf

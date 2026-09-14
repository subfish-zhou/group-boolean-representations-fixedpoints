import PermGroupBoolean.Q2fpf.EndpointNormalization
import Mathlib.Order.Atoms

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

namespace CoatomDirectFPF
variable {n : ℕ}

noncomputable def patch (f : BoolSeq n → BoolSeq n) (b : Bool)
    (A : BoolSeq n) : BoolSeq n :=
  if f A = A then (fun _ => b) else f A

private theorem act_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun A : BoolSeq n => A.rightAct σ) := by
  intro A B h
  funext i
  simpa [BoolSeq.rightAct] using congrFun h (σ.symm i)

theorem sym_le_patch (f : BoolSeq n → BoolSeq n) (b : Bool) :
    Sym f ≤ Sym (patch f b) := by
  intro σ hσ A
  have he : f (A.rightAct σ) = A.rightAct σ ↔ f A = A := by
    rw [hσ A]
    exact (act_injective σ).eq_iff
  by_cases hA : f A = A
  · simp only [patch, if_pos hA, if_pos (he.mpr hA)]
    rfl
  · simp only [patch, if_neg hA, if_neg (mt he.mp hA)]
    exact hσ A

theorem patch_fpf (f : BoolSeq n → BoolSeq n) (b : Bool)
    (hb : f (fun _ => b) ≠ (fun _ => b)) : FixedPointFree (patch f b) := by
  intro A h
  by_cases hA : f A = A
  · have he : (fun _ : Fin n => b) = A := by simpa [patch, hA] using h
    subst A
    exact hb hA
  · simp [patch, hA] at h

/-- Two literal loop-free replacements retain the complete original symmetry
    information jointly; this is an intersection statement, not a single-map
    compiler for arbitrary subgroups. -/
theorem sym_patch_inf [NeZero n] (f : BoolSeq n → BoolSeq n) :
    Sym (patch f false) ⊓ Sym (patch f true) = Sym f := by
  apply le_antisymm _ (le_inf (sym_le_patch f false) (sym_le_patch f true))
  intro σ hσ A
  have hd (X : BoolSeq n) :
      patch f false X = patch f true X ↔ f X ≠ X := by
    by_cases hX : f X = X
    · simp only [patch, ne_eq, hX, not_true_eq_false, iff_false]
      exact boolSeq_zero_ne_one
    · simp [patch, hX]
  have he : patch f false (A.rightAct σ) = patch f true (A.rightAct σ) ↔
      patch f false A = patch f true A := by
    rw [hσ.1 A, hσ.2 A]
    exact (act_injective σ).eq_iff
  rw [hd, hd] at he
  by_cases hA : f A = A
  · have hA' : f (A.rightAct σ) = A.rightAct σ := by
      by_contra h
      exact (he.mp h) hA
    rw [hA', hA]
  · have hA' := he.mpr hA
    simpa only [patch, if_neg hA, if_neg hA'] using hσ.1 A

theorem exists_two_fpf_meet [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))} (hRep : Representable G) :
    ∃ h₀ h₁ : BoolSeq n → BoolSeq n,
      FixedPointFree h₀ ∧ FixedPointFree h₁ ∧ Sym h₀ ⊓ Sym h₁ = G := by
  obtain ⟨f, hf⟩ := hRep
  let g := endpointSwapNormalize f
  have hg : Sym g = G := Sym_endpointSwapNormalize_unrestricted.trans hf
  have hend := endpointSwapNormalize_no_fixed_endpoints f
  exact ⟨patch g false, patch g true,
    patch_fpf g false hend.1, patch_fpf g true hend.2,
    (sym_patch_inf g).trans hg⟩

/-- A genuine structural class: any representable maximal proper permutation
    subgroup admits an actual FPF map on the same Boolean carrier. No primitive
    classifier, regularity, recoverability, or caller-supplied endpoint. -/
theorem fpfRepresentable_of_isCoatom [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : IsCoatom G) (hRep : Representable G) : FPFRepresentable G := by
  obtain ⟨h₀, h₁, hf₀, hf₁, hmeet⟩ := exists_two_fpf_meet hRep
  have hle : G ≤ Sym h₀ := hmeet ▸ inf_le_left
  rcases hG.le_iff.mp hle with htop | heq
  · have heq : Sym h₁ = G := by simpa only [htop, top_inf_eq] using hmeet
    exact ⟨h₁, heq, hf₁⟩
  · exact ⟨h₀, heq, hf₀⟩

def endpointEnvelope (f : BoolSeq n → BoolSeq n) : Subgroup (Equiv.Perm (Fin n)) :=
  MulAction.stabilizer (Equiv.Perm (Fin n)) (f BoolSeq.zero) ⊓
    MulAction.stabilizer (Equiv.Perm (Fin n)) (f BoolSeq.one)

theorem patch_le_endpointEnvelope (f : BoolSeq n → BoolSeq n) (b : Bool)
    (h0 : f BoolSeq.zero ≠ BoolSeq.zero) (h1 : f BoolSeq.one ≠ BoolSeq.one) :
    Sym (patch f b) ≤ endpointEnvelope f := by
  intro σ hσ
  constructor
  · apply (BoolSeq.mem_stabilizer_iff_rightAct _ _).mpr
    have h := (hσ BoolSeq.zero).symm
    simpa only [BoolSeq.rightAct_zero, patch, if_neg h0] using h
  · apply (BoolSeq.mem_stabilizer_iff_rightAct _ _).mpr
    have h := (hσ BoolSeq.one).symm
    simpa only [BoolSeq.rightAct_one, patch, if_neg h1] using h

/-- Only the actual endpoint envelope must be a weak cover, not all of S_n.
    The envelope is read from the retained endpoint outputs of the normalized map. -/
theorem fpfRepresentable_of_endpoint_weakCover [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hcover : Sym f ⩿ endpointEnvelope (endpointSwapNormalize f)) :
    FPFRepresentable (Sym f) := by
  let g := endpointSwapNormalize f
  have hg : Sym g = Sym f := Sym_endpointSwapNormalize_unrestricted
  have hend := endpointSwapNormalize_no_fixed_endpoints f
  have h0 := patch_le_endpointEnvelope g false hend.1 hend.2
  have h1 := patch_le_endpointEnvelope g true hend.1 hend.2
  have hmeet : Sym (patch g false) ⊓ Sym (patch g true) = Sym f :=
    (sym_patch_inf g).trans hg
  have hlo : Sym f ≤ Sym (patch g false) := hmeet ▸ inf_le_left
  rcases hcover.eq_or_eq hlo h0 with heq | heq
  · exact ⟨patch g false, heq, patch_fpf g false hend.1⟩
  · have hlast : Sym (patch g true) = Sym f := by
      rw [heq, inf_eq_right.mpr h1] at hmeet
      exact hmeet
    exact ⟨patch g true, hlast, patch_fpf g true hend.2⟩

#print axioms fpfRepresentable_of_endpoint_weakCover
#print axioms exists_two_fpf_meet
#print axioms fpfRepresentable_of_isCoatom
#check fpfRepresentable_of_isCoatom
end CoatomDirectFPF

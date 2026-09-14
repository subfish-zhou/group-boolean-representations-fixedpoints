import PermGroupBoolean.Q2fpf.CollisionQuotientSuccessor

/-!
# Conditional exceptional-orbit relation/cycle hybrid

This module is a consumer interface for a physical hybrid compiler.  It does
not construct the R1127 overlay unconditionally: the producer supplies one
final map, its FPF and `G`-map proofs, intrinsic natural signatures, and
rowwise decoding/separation premises.  In particular, no exactness statement
is stored in the data record.
-/

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

def exceptionalIdentityRelation
    (f : BoolSeq n → BoolSeq n) (E : Set (BoolSeq n)) : Set (BoolSeq n) :=
  {x | x ∈ E ∧ f x = x}

def exceptionalUnion {ι : Type*} (E : ι → Set (BoolSeq n)) : Set (BoolSeq n) :=
  {x | ∃ ρ, x ∈ E ρ}

def exceptionalRest {ι : Type*} (E : ι → Set (BoolSeq n)) : Set (BoolSeq n) :=
  (exceptionalUnion E)ᶜ

structure ExceptionalOrbitHybridData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) (ι : Type*) where
  exceptional : ι → Set (BoolSeq n)
  exceptional_collision :
    ∀ ρ x, x ∈ exceptional ρ → f x = x ∨ f x = x.complement
  exceptional_complement_ne :
    ∀ ρ x, x ∈ exceptional ρ → x.complement ≠ x
  finalMap : BoolSeq n → BoolSeq n
  final_fixedPointFree : FixedPointFree finalMap
  final_isGMap : IsGMap G finalMap
  carrierSignature : ι → BoolSeq n → BoolSeq n → Prop
  identitySignature : ι → BoolSeq n → BoolSeq n → Prop
  carrierSignature_natural :
    ∀ ρ σ x y,
      carrierSignature ρ x y ↔
        carrierSignature ρ (x.rightAct σ) (y.rightAct σ)
  identitySignature_natural :
    ∀ ρ σ x y,
      identitySignature ρ x y ↔
        identitySignature ρ (x.rightAct σ) (y.rightAct σ)
  carrier_decode :
    ∀ ρ x, carrierSignature ρ x (finalMap x) ↔ x ∈ exceptional ρ
  identity_decode :
    ∀ ρ x, identitySignature ρ x (finalMap x) ↔
      x ∈ exceptionalIdentityRelation f (exceptional ρ)
  restSignature : BoolSeq n → BoolSeq n → BoolSeq n → Prop
  restSignature_natural :
    ∀ σ x y z,
      restSignature x y z ↔
        restSignature (x.rightAct σ) (y.rightAct σ) (z.rightAct σ)
  rest_encode :
    ∀ x, x ∈ exceptionalRest exceptional →
      restSignature x (finalMap x) (f x)
  rest_unique :
    ∀ x y z z', restSignature x y z → restSignature x y z' → z = z'

namespace ExceptionalOrbitHybridData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n} {ι : Type*}
variable (d : ExceptionalOrbitHybridData (n := n) G f ι)

theorem exceptional_mem_iff
    (ρ : ι) (x : BoolSeq n) :
    x ∈ d.exceptional ρ ↔
      d.carrierSignature ρ x (d.finalMap x) := by
  exact (d.carrier_decode ρ x).symm

theorem identity_mem_iff
    (ρ : ι) (x : BoolSeq n) :
    x ∈ exceptionalIdentityRelation f (d.exceptional ρ) ↔
      d.identitySignature ρ x (d.finalMap x) := by
  exact (d.identity_decode ρ x).symm

private theorem sym_preserves_signature
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap)
    (ρ : ι) (x : BoolSeq n)
    (hs : d.carrierSignature ρ x (d.finalMap x)) :
    d.carrierSignature ρ (x.rightAct σ)
      (d.finalMap (x.rightAct σ)) := by
  have h := (d.carrierSignature_natural ρ σ x (d.finalMap x)).mp hs
  simpa [hσ x] using h

private theorem sym_preserves_identity
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap)
    (ρ : ι) (x : BoolSeq n)
    (hs : d.identitySignature ρ x (d.finalMap x)) :
    d.identitySignature ρ (x.rightAct σ)
      (d.finalMap (x.rightAct σ)) := by
  have h := (d.identitySignature_natural ρ σ x (d.finalMap x)).mp hs
  simpa [hσ x] using h

theorem sym_preserves_exceptional
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap)
    (ρ : ι) (x : BoolSeq n) :
    x ∈ d.exceptional ρ ↔ x.rightAct σ ∈ d.exceptional ρ := by
  constructor
  · intro hx
    apply (d.exceptional_mem_iff ρ _).2
    apply d.sym_preserves_signature hσ ρ x
    exact (d.exceptional_mem_iff ρ x).1 hx
  · intro hx
    have hi := (Sym d.finalMap).inv_mem hσ
    apply (d.exceptional_mem_iff ρ x).2
    have hs := (d.exceptional_mem_iff ρ (x.rightAct σ)).1 hx
    have ht := (d.carrierSignature_natural ρ σ⁻¹
      (x.rightAct σ) (d.finalMap (x.rightAct σ))).mp hs
    rw [hσ x] at ht
    simpa only [← BoolSeq.rightAct_mul, mul_inv_cancel,
      BoolSeq.rightAct_one_perm] using ht

theorem sym_preserves_identityRelation
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap)
    (ρ : ι) (x : BoolSeq n) :
    x ∈ exceptionalIdentityRelation f (d.exceptional ρ) ↔
      x.rightAct σ ∈ exceptionalIdentityRelation f (d.exceptional ρ) := by
  constructor
  · intro hx
    apply (d.identity_mem_iff ρ _).2
    apply d.sym_preserves_identity hσ ρ x
    exact (d.identity_mem_iff ρ x).1 hx
  · intro hx
    have hi := (Sym d.finalMap).inv_mem hσ
    apply (d.identity_mem_iff ρ x).2
    have hs := (d.identity_mem_iff ρ (x.rightAct σ)).1 hx
    have ht := (d.identitySignature_natural ρ σ⁻¹
      (x.rightAct σ) (d.finalMap (x.rightAct σ))).mp hs
    rw [hσ x] at ht
    simpa only [← BoolSeq.rightAct_mul, mul_inv_cancel,
      BoolSeq.rightAct_one_perm] using ht

theorem sym_preserves_rest
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym d.finalMap)
    (x : BoolSeq n) (hx : x ∈ exceptionalRest d.exceptional) :
    x.rightAct σ ∈ exceptionalRest d.exceptional := by
  intro hE
  obtain ⟨ρ, hρ⟩ := hE
  exact hx (⟨ρ, (sym_preserves_exceptional d hσ ρ x).mpr hρ⟩)

theorem sym_le
    (hσ : σ ∈ Sym d.finalMap) : σ ∈ Sym f := by
  intro x
  by_cases hx : x ∈ exceptionalUnion d.exceptional
  · obtain ⟨ρ, hxρ⟩ := hx
    have hρ := d.sym_preserves_exceptional hσ ρ x
    have hId := d.sym_preserves_identityRelation hσ ρ x
    rcases d.exceptional_collision ρ x hxρ with hfix | hcomp
    · have hId' : x.rightAct σ ∈
          exceptionalIdentityRelation f (d.exceptional ρ) :=
        hId.mp ⟨hxρ, hfix⟩
      calc
        f (x.rightAct σ) = x.rightAct σ := hId'.2
        _ = (f x).rightAct σ := by rw [hfix]
    · have hNotId : x ∉ exceptionalIdentityRelation f (d.exceptional ρ) := by
        intro h
        apply d.exceptional_complement_ne ρ x hxρ
        exact (h.2.symm.trans hcomp).symm
      have hNotId' := fun hi =>
        hNotId (hId.mpr hi)
      have hE' := hρ.mp hxρ
      have hFixOrComp := d.exceptional_collision ρ _ hE'
      rcases hFixOrComp with hfix' | hcomp'
      · exact False.elim (hNotId' ⟨hE', hfix'⟩)
      · calc
          f (x.rightAct σ) = (x.rightAct σ).complement := hcomp'
          _ = (f x).rightAct σ := by rw [hcomp, complement_rightAct]
  · have hxRest : x ∈ exceptionalRest d.exceptional := hx
    have htag := d.rest_encode x hxRest
    have htag' : d.restSignature (x.rightAct σ)
        (d.finalMap (x.rightAct σ)) ((f x).rightAct σ) := by
      have h := (d.restSignature_natural σ x (d.finalMap x) (f x)).mp htag
      simpa [hσ x] using h
    have hyRest := d.sym_preserves_rest hσ x hxRest
    have hrec := d.rest_unique (x.rightAct σ)
      (d.finalMap (x.rightAct σ)) ((f x).rightAct σ) (f (x.rightAct σ))
      htag' (d.rest_encode (x.rightAct σ) hyRest)
    exact hrec.symm

theorem sym_le_final :
    Sym d.finalMap ≤ Sym f := by
  intro σ hσ
  exact d.sym_le hσ

theorem exact_symmetry (hSymf : Sym f = G) :
    Sym d.finalMap = G := by
  refine le_antisymm (d.sym_le_final.trans_eq hSymf) ?_
  exact IsGMap.le_Sym d.final_isGMap

end ExceptionalOrbitHybridData

end
end PermGroupBoolean.Q2fpf

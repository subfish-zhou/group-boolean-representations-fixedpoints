import PermGroupBoolean.Q2fpf.LiteralConjugacyTransport
import PermGroupBoolean.Q2fpf.RegularBooleanMarkerGoursatFPF
import PermGroupBoolean.Q2nono.StructuralLift_Cayley

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.ProductDirectFPF

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[simp] theorem pushBoolSeq_one {n : Nat} (e : Equiv.Perm (Fin n)) :
    pushBoolSeq e (BoolSeq.one : BoolSeq n) = BoolSeq.one := by
  funext i
  rfl

@[simp] theorem reindex_zero {n m : ℕ} (e : Fin n ≃ Fin m) :
    BooleanQ2.StructuralLift.reindex e (BoolSeq.zero : BoolSeq n) = BoolSeq.zero := by
  funext j
  rfl

@[simp] theorem reindex_one {n m : ℕ} (e : Fin n ≃ Fin m) :
    BooleanQ2.StructuralLift.reindex e (BoolSeq.one : BoolSeq n) = BoolSeq.one := by
  funext j
  rfl

theorem EndpointSwap.transportFunction {n m : ℕ} (e : Fin n ≃ Fin m)
    {f : BoolSeq n → BoolSeq n} (hf : EndpointSwap f) :
    EndpointSwap (BooleanQ2.StructuralLift.transportFunction e f) := by
  constructor
  · simpa [BooleanQ2.StructuralLift.transportFunction] using
      congrArg (BooleanQ2.StructuralLift.reindex e) hf.1
  · simpa [BooleanQ2.StructuralLift.transportFunction] using
      congrArg (BooleanQ2.StructuralLift.reindex e) hf.2

theorem FixedPointFree.transportFunction {n m : ℕ} (e : Fin n ≃ Fin m)
    {f : BoolSeq n → BoolSeq n} (hf : FixedPointFree f) :
    FixedPointFree (BooleanQ2.StructuralLift.transportFunction e f) :=
  BooleanQ2.FixedPointFree_relabelFunction e hf

namespace MarkerEndpointFPFDatum

variable {a b : ℕ}
variable {G H : Subgroup (Equiv.Perm (Fin a))}

/-- Transport a datum across subgroup equality without changing the underlying
map or marker. -/
def transportEq (h : G = H) (d : MarkerEndpointFPFDatum G) :
    MarkerEndpointFPFDatum H := by
  subst h
  exact d

/-- Symmetric form of `transportEq` for callers holding `H = G`. -/
def transportEq' (h : H = G) (d : MarkerEndpointFPFDatum G) :
    MarkerEndpointFPFDatum H :=
  d.transportEq h.symm

/-- Relabel a same-carrier datum along a coordinate permutation, reusing the
literal conjugacy transport surface. -/
def relabel (e : Equiv.Perm (Fin a)) (d : MarkerEndpointFPFDatum G) :
    MarkerEndpointFPFDatum (relabelSubgroup e G) where
  toEndpointSwapFPFDatum :=
    { map := relabelFunction e d.map
      endpointSwap := by
        constructor
        · simpa [relabelFunction] using congrArg (pushBoolSeq e) d.endpointSwap.1
        · simpa [relabelFunction] using congrArg (pushBoolSeq e) d.endpointSwap.2
      fixedPointFree := FixedPointFree.relabel e d.fixedPointFree
      sym_eq := by
        simpa [relabelSubgroup] using
          (by
            rw [Sym_relabelFunction_eq_map_permCongrHom, d.sym_eq] :
              Sym (relabelFunction e d.map) =
                G.map (Equiv.permCongrHom e)) }
  marker := pushBoolSeq e d.marker
  markerOrbit_injective := by
    intro g₁ g₂ hEq
    rcases g₁ with ⟨τ₁, hτ₁⟩
    rcases g₂ with ⟨τ₂, hτ₂⟩
    let σ₁ : Equiv.Perm (Fin a) := e.permCongr.symm τ₁
    let σ₂ : Equiv.Perm (Fin a) := e.permCongr.symm τ₂
    have hτ₁_eq : τ₁ = e.permCongr σ₁ := by
      dsimp [σ₁]
      exact (Equiv.apply_symm_apply e.permCongr τ₁).symm
    have hτ₂_eq : τ₂ = e.permCongr σ₂ := by
      dsimp [σ₂]
      exact (Equiv.apply_symm_apply e.permCongr τ₂).symm
    have hσ₁ : σ₁ ∈ G := by
      rw [hτ₁_eq] at hτ₁
      exact (mem_relabelSubgroup_iff e G σ₁).1 hτ₁
    have hσ₂ : σ₂ ∈ G := by
      rw [hτ₂_eq] at hτ₂
      exact (mem_relabelSubgroup_iff e G σ₂).1 hτ₂
    have hBase : d.marker.rightAct σ₁ = d.marker.rightAct σ₂ := by
      have hEqVal :
          (pushBoolSeq e d.marker).rightAct τ₁ =
            (pushBoolSeq e d.marker).rightAct τ₂ := by
        simpa using hEq
      have hEq' := congrArg (pullBoolSeq e) hEqVal
      rw [hτ₁_eq, hτ₂_eq] at hEq'
      simpa [σ₁, σ₂] using hEq'
    have hσ :
        (⟨σ₁, hσ₁⟩ : G) = ⟨σ₂, hσ₂⟩ :=
      d.markerOrbit_injective hBase
    have hVal : τ₁ = τ₂ := by
      rw [hτ₁_eq, hτ₂_eq]
      exact congrArg (fun g : G => e.permCongr (g : Perm a)) hσ
    exact Subtype.ext hVal

variable {G : Subgroup (Equiv.Perm (Fin a))}

/-- Transport a datum across an arbitrary coordinate equivalence, keeping the
actual transported map and marker induced by `e`. -/
def transport (e : Fin a ≃ Fin b) (d : MarkerEndpointFPFDatum G) :
    MarkerEndpointFPFDatum (BooleanQ2.StructuralLift.transportSubgroup e G) where
  toEndpointSwapFPFDatum :=
    { map := BooleanQ2.StructuralLift.transportFunction e d.map
      endpointSwap := EndpointSwap.transportFunction e d.endpointSwap
      fixedPointFree := FixedPointFree.transportFunction e d.fixedPointFree
      sym_eq := by
        rw [BooleanQ2.StructuralLift.Sym_transportFunction_eq, d.sym_eq] }
  marker := BooleanQ2.StructuralLift.reindex e d.marker
  markerOrbit_injective := by
    intro g₁ g₂ hEq
    rcases g₁ with ⟨τ₁, hτ₁⟩
    rcases g₂ with ⟨τ₂, hτ₂⟩
    let σ₁ : Equiv.Perm (Fin a) := (e.permCongrHom).symm τ₁
    let σ₂ : Equiv.Perm (Fin a) := (e.permCongrHom).symm τ₂
    have hτ₁_eq : τ₁ = e.permCongr σ₁ := by
      dsimp [σ₁]
      exact ((e.permCongrHom).apply_symm_apply τ₁).symm
    have hτ₂_eq : τ₂ = e.permCongr σ₂ := by
      dsimp [σ₂]
      exact ((e.permCongrHom).apply_symm_apply τ₂).symm
    have hσ₁ : σ₁ ∈ G := by
      simpa [σ₁] using
        (BooleanQ2.StructuralLift.mem_transportSubgroup_iff e G τ₁).1 hτ₁
    have hσ₂ : σ₂ ∈ G := by
      simpa [σ₂] using
        (BooleanQ2.StructuralLift.mem_transportSubgroup_iff e G τ₂).1 hτ₂
    have hBase : d.marker.rightAct σ₁ = d.marker.rightAct σ₂ := by
      have hEqVal :
          (BooleanQ2.StructuralLift.reindex e d.marker).rightAct τ₁ =
            (BooleanQ2.StructuralLift.reindex e d.marker).rightAct τ₂ := by
        simpa using hEq
      have hEq' := congrArg (BooleanQ2.StructuralLift.reindex e.symm) hEqVal
      rw [hτ₁_eq, hτ₂_eq] at hEq'
      simpa only [BooleanQ2.StructuralLift.reindex_symm_rightAct_permCongr,
        BooleanQ2.StructuralLift.reindex_symm_reindex] using hEq'
    have hσ :
        (⟨σ₁, hσ₁⟩ : G) = ⟨σ₂, hσ₂⟩ :=
      d.markerOrbit_injective hBase
    have hVal : τ₁ = τ₂ := by
      rw [hτ₁_eq, hτ₂_eq]
      exact congrArg (fun g : G => e.permCongr (g : Perm a)) hσ
    exact Subtype.ext hVal

end MarkerEndpointFPFDatum

end PermGroupBoolean.Q2fpf

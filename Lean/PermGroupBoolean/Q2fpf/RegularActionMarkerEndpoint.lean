import PermGroupBoolean.Q2.Q2
import PermGroupBoolean.Q2.TailFSurgery
import PermGroupBoolean.Q2fpf.ArbitraryRegularActionFPF
import PermGroupBoolean.Q2fpf.RegularBooleanMarkerGoursatFPF
import PermGroupBoolean.Q2fpf.VertexTransitiveGraphRecovery

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.ProductDirectFPF
open BooleanQ2.TailFSurgery

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {n : ℕ}

local instance markerEndpointSubgroupFintype
    (G : Subgroup (Equiv.Perm (Fin n))) : Fintype G :=
  Fintype.ofFinite G

local instance markerEndpointSubgroupDecidableEq
    (G : Subgroup (Equiv.Perm (Fin n))) : DecidableEq G :=
  Classical.decEq G

section

variable {G : Subgroup (Equiv.Perm (Fin n))}

private theorem regularActionMarker_zero_in_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.zero : BoolSeq n) ∈ fullyFixed G := by
  intro σ _hσ
  funext i
  simp [BoolSeq.zero, BoolSeq.rightAct]

private theorem regularActionMarker_one_in_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.one : BoolSeq n) ∈ fullyFixed G := by
  intro σ _hσ
  funext i
  simp [BoolSeq.one, BoolSeq.rightAct]

private theorem regularPermutationSubgroup_transitive
    (hreg : IsRegularPermutationSubgroup G) :
    ∀ v w : Fin n, ∃ g : G, (g : Equiv.Perm (Fin n)) v = w := by
  intro v w
  rcases IsRegularPermutationSubgroup.root_regular (G := G) hreg v with
    ⟨gv, hgv, _⟩
  rcases IsRegularPermutationSubgroup.root_regular (G := G) hreg w with
    ⟨gw, hgw, _⟩
  refine ⟨gw * gv⁻¹, ?_⟩
  change (((gw * gv⁻¹ : G) : Equiv.Perm (Fin n)) v = w)
  have hgv_inv :
      ((gv : Equiv.Perm (Fin n))⁻¹) v =
        IsRegularPermutationSubgroup.root (G := G) hreg := by
    have h :=
      congrArg
        (fun t : Fin n => ((gv : Equiv.Perm (Fin n))⁻¹) t)
        hgv
    simpa using h.symm
  calc
    (((gw * gv⁻¹ : G) : Equiv.Perm (Fin n)) v)
        = ((gw : Equiv.Perm (Fin n))
            (((gv : Equiv.Perm (Fin n))⁻¹) v)) := by
            rfl
    _ = (gw : Equiv.Perm (Fin n))
          (IsRegularPermutationSubgroup.root (G := G) hreg) := by
            rw [hgv_inv]
    _ = w := hgw

private theorem boolSeq_complement_endpointSwap :
    EndpointSwap (BoolSeq.complement : BoolSeq n → BoolSeq n) := by
  constructor <;> funext i <;> simp [BoolSeq.complement, BoolSeq.zero, BoolSeq.one]

private theorem boolSeq_complement_symmetry_exact :
    Sym (BoolSeq.complement : BoolSeq n → BoolSeq n) =
      (⊤ : Subgroup (Equiv.Perm (Fin n))) := by
  ext σ
  change
    (∀ x : BoolSeq n,
      BoolSeq.complement (x.rightAct σ) =
        (BoolSeq.complement x).rightAct σ) ↔ True
  constructor
  · intro _h
    trivial
  · intro _h x
    rfl

private theorem boolSeq_complement_fixedPointFree [NeZero n] :
    FixedPointFree (BoolSeq.complement : BoolSeq n → BoolSeq n) := by
  intro x hx
  exact complement_ne_self x hx

private theorem regularPermutationSubgroup_degree_eq_one_of_eq_bot
    (hbot : G = ⊥) (hreg : IsRegularPermutationSubgroup G) :
    n = 1 := by
  have hcard : Fintype.card G = n :=
    IsRegularPermutationSubgroup.card_eq (G := G) hreg
  rw [hbot] at hcard
  simpa using hcard.symm

private theorem subgroup_eq_top_fin_one
    (G : Subgroup (Equiv.Perm (Fin 1))) :
    G = ⊤ := by
  ext σ
  constructor
  · intro _hσ
    simp
  · intro _hσ
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst hσ
    exact G.one_mem

private theorem regularPermutationSubgroup_eq_top_of_eq_bot
    (hbot : G = ⊥) (hreg : IsRegularPermutationSubgroup G) :
    G = ⊤ := by
  have hn : n = 1 :=
    regularPermutationSubgroup_degree_eq_one_of_eq_bot
      (G := G) hbot hreg
  cases hn
  exact subgroup_eq_top_fin_one G

/-- The public `arbitraryRegularMap` swaps the two constant endpoints. -/
theorem arbitraryRegularMap_endpointSwap
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hreg : IsRegularPermutationSubgroup G) :
    EndpointSwap (arbitraryRegularMap G hG hreg) := by
  let f := arbitraryRegularMap G hG hreg
  have hsym : Sym f = G := by
    simpa [f] using arbitraryRegularMap_symmetry_exact G hG hreg
  have hmap : IsGMap G f := by
    rw [← hsym]
    exact isGMap_Sym f
  have htrans :
      ∀ v w : Fin n, ∃ g : G, (g : Equiv.Perm (Fin n)) v = w :=
    regularPermutationSubgroup_transitive (G := G) hreg
  have hzeroFixed : f BoolSeq.zero ∈ fullyFixed G :=
    isGMap_image_fullyFixed_subset_fullyFixed hmap
      (regularActionMarker_zero_in_fullyFixed G)
  have honeFixed : f BoolSeq.one ∈ fullyFixed G :=
    isGMap_image_fullyFixed_subset_fullyFixed hmap
      (regularActionMarker_one_in_fullyFixed G)
  have hzeroImage :
      f BoolSeq.zero = BoolSeq.zero ∨ f BoolSeq.zero = BoolSeq.one :=
    (mem_fullyFixed_iff_eq_zero_or_eq_one_of_transitive
      (G := G) htrans (x := f BoolSeq.zero)).1 hzeroFixed
  have honeImage :
      f BoolSeq.one = BoolSeq.zero ∨ f BoolSeq.one = BoolSeq.one :=
    (mem_fullyFixed_iff_eq_zero_or_eq_one_of_transitive
      (G := G) htrans (x := f BoolSeq.one)).1 honeFixed
  have hfpf : FixedPointFree f := by
    simpa [f] using arbitraryRegularMap_fixedPointFree G hG hreg
  constructor
  · rcases hzeroImage with hzero | hone
    · exact False.elim (hfpf BoolSeq.zero hzero)
    · exact hone
  · rcases honeImage with hzero | hone
    · exact hzero
    · exact False.elim (hfpf BoolSeq.one hone)

/-- Singleton marker at the regular action root. -/
def regularRootSingleton
    (hreg : IsRegularPermutationSubgroup G) : BoolSeq n :=
  groundSingletonRow (IsRegularPermutationSubgroup.root (G := G) hreg)

/-- The root singleton has a free right orbit under the regular subgroup. -/
theorem regularRootSingleton_rightAct_injective
    (hreg : IsRegularPermutationSubgroup G) :
    Function.Injective
      (fun g : G =>
        (regularRootSingleton (G := G) hreg).rightAct
          (g : Equiv.Perm (Fin n))) := by
  intro g₁ g₂ hEq
  have hPoint :
      (((g₁ : Equiv.Perm (Fin n))⁻¹)
        (IsRegularPermutationSubgroup.root (G := G) hreg)) =
      (((g₂ : Equiv.Perm (Fin n))⁻¹)
        (IsRegularPermutationSubgroup.root (G := G) hreg)) := by
    apply groundSingletonRow_injective
    simpa [regularRootSingleton, groundSingletonRow_rightAct] using hEq
  have hOrbit :
      IsRegularPermutationSubgroup.orbitPoint (G := G) hreg (g₁⁻¹) =
      IsRegularPermutationSubgroup.orbitPoint (G := G) hreg (g₂⁻¹) := by
    simpa [IsRegularPermutationSubgroup.orbitPoint] using hPoint
  have hInvEq : g₁⁻¹ = g₂⁻¹ :=
    (IsRegularPermutationSubgroup.orbitPoint_injective (G := G) hreg) hOrbit
  simpa using congrArg Inv.inv hInvEq

end

/-- Iterable marker endpoint datum exported from an arbitrary nontrivial
regular permutation subgroup. -/
noncomputable def regularActionMarkerEndpointFPFDatumOfNeBot
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hreg : IsRegularPermutationSubgroup G) :
    MarkerEndpointFPFDatum G where
  toEndpointSwapFPFDatum :=
    { map := arbitraryRegularMap G hG hreg
      endpointSwap := arbitraryRegularMap_endpointSwap G hG hreg
      fixedPointFree := arbitraryRegularMap_fixedPointFree G hG hreg
      sym_eq := arbitraryRegularMap_symmetry_exact G hG hreg }
  marker := regularRootSingleton (G := G) hreg
  markerOrbit_injective := regularRootSingleton_rightAct_injective (G := G) hreg

/-- Canonical iterable marker endpoint datum exported from an arbitrary regular
permutation subgroup.  The nontrivial branch reuses the existing arbitrary
regular-action witness; the trivial degree-one branch uses Boolean complement. -/
noncomputable def regularActionMarkerEndpointFPFDatumCanonical
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hreg : IsRegularPermutationSubgroup G) :
    MarkerEndpointFPFDatum G := by
  classical
  by_cases hbot : G = ⊥
  · have hn : n = 1 :=
      regularPermutationSubgroup_degree_eq_one_of_eq_bot
        (G := G) hbot hreg
    have htop : G = ⊤ :=
      regularPermutationSubgroup_eq_top_of_eq_bot (G := G) hbot hreg
    cases hn
    letI : NeZero 1 := ⟨by decide⟩
    refine
      { toEndpointSwapFPFDatum := ?_
        marker := regularRootSingleton (G := G) hreg
        markerOrbit_injective :=
          regularRootSingleton_rightAct_injective (G := G) hreg }
    refine
      { map := (BoolSeq.complement : BoolSeq 1 → BoolSeq 1)
        endpointSwap := boolSeq_complement_endpointSwap
        fixedPointFree := boolSeq_complement_fixedPointFree
        sym_eq := ?_ }
    calc
      Sym (BoolSeq.complement : BoolSeq 1 → BoolSeq 1) = ⊤ :=
        boolSeq_complement_symmetry_exact
      _ = G := htop.symm
  · exact regularActionMarkerEndpointFPFDatumOfNeBot G hbot hreg

/-- Backwards-compatible adapter retaining the historical explicit `G ≠ ⊥`
argument. -/
abbrev regularActionMarkerEndpointFPFDatum
    (G : Subgroup (Equiv.Perm (Fin n)))
    (_hG : G ≠ ⊥) (hreg : IsRegularPermutationSubgroup G) :
    MarkerEndpointFPFDatum G :=
  regularActionMarkerEndpointFPFDatumOfNeBot G _hG hreg

end

end PermGroupBoolean.Q2fpf

/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import PermGroupBoolean.Q2nono.DanusIntransitive.FormalProfiles

/-!
# Finite point-orbit profiles and recovery

This file supplies the project-owned finite combinatorics behind
`FormalProfileRecovery`.  Profile labels are values in the finite type
`Fin n → Fin (n+1)`; they are never quotiented by equality of channels.

The only paper-specific inputs left in `ProfileRecoveryData` are the two
mathematical statements: the complete family of profile channels recovers `G`,
and one label is redundant (the output of the Helfgott/Babai chain bound).
The Young-subgroup restriction, deletion of the redundant label, recovery from
the selected labels, and the greedy strict-descent step are proved here.
-/

open PermGroupBoolean

namespace BooleanQ2
namespace DanusIntransitive

open BoolSeq

variable {n : Nat}

/-- Two coordinates lie in the same point orbit of `G`. -/
def SamePointOrbit (G : Subgroup (Equiv.Perm (Fin n))) (i j : Fin n) : Prop :=
  ∃ σ : G, (σ : Equiv.Perm (Fin n)) i = j

namespace SamePointOrbit

variable (G : Subgroup (Equiv.Perm (Fin n)))

@[refl] theorem refl (i : Fin n) : SamePointOrbit G i i := ⟨1, rfl⟩

@[symm] theorem symm {i j : Fin n} (h : SamePointOrbit G i j) :
    SamePointOrbit G j i := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  simp

@[trans] theorem trans {i j k : Fin n}
    (hij : SamePointOrbit G i j) (hjk : SamePointOrbit G j k) :
    SamePointOrbit G i k := by
  obtain ⟨σ, rfl⟩ := hij
  obtain ⟨τ, hτ⟩ := hjk
  refine ⟨τ * σ, ?_⟩
  simpa using hτ

end SamePointOrbit

/-- The point-orbit Young subgroup: permutations which preserve every
`G`-orbit on coordinates setwise. -/
def pointOrbitYoung (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {τ | ∀ i, SamePointOrbit G i (τ i)}
  one_mem' := SamePointOrbit.refl G
  mul_mem' := by
    intro σ τ hσ hτ i
    exact SamePointOrbit.trans G (hτ i) (hσ (τ i))
  inv_mem' := by
    intro σ hσ i
    apply SamePointOrbit.symm G
    simpa using hσ (σ⁻¹ i)

/-- Every element of `G` preserves its own point orbits. -/
theorem subgroup_le_pointOrbitYoung (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≤ pointOrbitYoung G := by
  intro σ hσ i
  exact ⟨⟨σ, hσ⟩, rfl⟩

/-- A finite, formal point-orbit intersection profile.  Repeated coordinates
in the same orbit deliberately repeat the same count; this avoids making any
choice of orbit representatives while retaining a genuinely finite label. -/
abbrev PointOrbitProfile (n : Nat) := Fin n → Fin (n + 1)

/-- The profile of a Boolean row records, at every coordinate, the number of
true entries in that coordinate's `G`-orbit. -/
noncomputable def pointOrbitIntersectionProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) : PointOrbitProfile n :=
  fun i => by
    classical
    exact
    ⟨(Finset.univ.filter (fun j => SamePointOrbit G i j ∧ x j = true)).card,
      Nat.lt_succ_of_le (by
        calc
          (Finset.univ.filter (fun j => SamePointOrbit G i j ∧ x j = true)).card
              ≤ Finset.univ.card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n)⟩

/-- The profile label space is finite; in particular profile selection is an
ordinary `Finset` computation and never a quotient by channel equality. -/
theorem pointOrbitProfile_finite : Finite (PointOrbitProfile n) := by
  infer_instance

/-- Common stabilizer predicate for a finite set of labelled channels, with the
point-orbit Young subgroup imposed at stage zero. -/
def InCommonStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) {Profile : Type}
    (channel : Profile → (BoolSeq n → BoolSeq n))
    (s : Finset Profile) (τ : Equiv.Perm (Fin n)) : Prop :=
  τ ∈ pointOrbitYoung G ∧ ∀ c ∈ s, τ ∈ Sym (channel c)

/-- One honest greedy step.  If the current common stabilizer still contains
an element outside `G`, complete-family recovery exhibits a *new formal label*
whose insertion gives strict descent. -/
theorem exists_label_strictly_decreasing_common_stabilizer
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Profile : Type} [Fintype Profile] [DecidableEq Profile]
    (channel : Profile → (BoolSeq n → BoolSeq n))
    (recoverAll : ∀ τ : Equiv.Perm (Fin n),
      τ ∈ pointOrbitYoung G → (∀ c, τ ∈ Sym (channel c)) → τ ∈ G)
    (s : Finset Profile)
    (τ : Equiv.Perm (Fin n))
    (hτs : InCommonStabilizer G channel s τ) (hτG : τ ∉ G) :
    ∃ c ∉ s,
      (∀ ρ, InCommonStabilizer G channel (insert c s) ρ →
        InCommonStabilizer G channel s ρ) ∧
      ¬ InCommonStabilizer G channel (insert c s) τ := by
  have hnotall : ¬ ∀ c, τ ∈ Sym (channel c) := by
    intro hall
    exact hτG (recoverAll τ hτs.1 hall)
  push_neg at hnotall
  obtain ⟨c, hc⟩ := hnotall
  have hcs : c ∉ s := by
    intro hmem
    exact hc (hτs.2 c hmem)
  refine ⟨c, hcs, ?_, ?_⟩
  · intro ρ hρ
    exact ⟨hρ.1, fun d hd => hρ.2 d (Finset.mem_insert_of_mem hd)⟩
  · intro h
    exact hc (h.2 c (Finset.mem_insert_self c s))

/-- The elementary counting step used after a chain bound: if fewer formal
labels were selected than exist, an omitted label really exists.  This counts
labels, not distinct channel functions. -/
theorem exists_omitted_profile_of_card_lt
    {Profile : Type} [Fintype Profile] [DecidableEq Profile]
    (selected : Finset Profile) (hcount : selected.card < Fintype.card Profile) :
    ∃ omitted, omitted ∉ selected := by
  have hne : selected ≠ Finset.univ :=
    (Finset.card_lt_iff_ne_univ selected).mp hcount
  by_contra h
  push_neg at h
  apply hne
  exact Finset.eq_univ_of_forall h

/-- Concrete data after the single external chain-bound application.  The
omitted label is certified redundant *inside the Young subgroup*. -/
structure ProfileRecoveryData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (Profile : Type) [Fintype Profile] [DecidableEq Profile] where
  channel : Profile → (BoolSeq n → BoolSeq n)
  omitted : Profile
  recoverAll : ∀ τ : Equiv.Perm (Fin n),
    τ ∈ pointOrbitYoung G → (∀ c, τ ∈ Sym (channel c)) → τ ∈ G
  youngOfSelected : ∀ τ : Equiv.Perm (Fin n),
    (∀ c ≠ omitted, τ ∈ Sym (channel c)) → τ ∈ pointOrbitYoung G
  omittedRedundant : ∀ τ : Equiv.Perm (Fin n),
    τ ∈ pointOrbitYoung G →
    (∀ c ≠ omitted, τ ∈ Sym (channel c)) →
    τ ∈ Sym (channel omitted)
  /-- Cumulative anchors first recover the point-orbit partition and then every
  selected channel.  This is now the exact residual paper-side anchor theorem. -/
  anchors : ∀ (f : BoolSeq n → BoolSeq n),
    Sym f = G → FixedPointFree f →
    ∃ seed : BoolSeq n, ∃ κ : Equiv.Perm (Fin n),
      κ ∈ G ∧ seed.rightAct κ ≠ seed ∧
      ∀ τ : Equiv.Perm (Fin n),
        τ ∈ Sym (insertFixedOrbit G seed f) →
        τ ∈ pointOrbitYoung G ∧
        ∀ c ≠ omitted, τ ∈ Sym (channel c)

/-- Delete the chain-bound's redundant formal label.  Recovery from the
remaining labels is a theorem, not a field of the final certificate. -/
noncomputable def ProfileRecoveryData.toFormalProfileRecovery
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Profile : Type} [Fintype Profile] [DecidableEq Profile]
    (D : ProfileRecoveryData G Profile) : FormalProfileRecovery G Profile where
  channel := D.channel
  selected := Finset.univ.erase D.omitted
  omitted := D.omitted
  omitted_not_selected := by simp
  recover := by
    intro τ hselected
    have hrest : ∀ c ≠ D.omitted, τ ∈ Sym (D.channel c) := by
      intro c hc
      exact hselected c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
    have hyoung : τ ∈ pointOrbitYoung G := D.youngOfSelected τ hrest
    have homitted : τ ∈ Sym (D.channel D.omitted) :=
      D.omittedRedundant τ hyoung hrest
    apply D.recoverAll τ hyoung
    intro c
    by_cases hc : c = D.omitted
    · simpa [hc] using homitted
    · exact hrest c hc
  anchors := by
    intro f hSym hfpf
    obtain ⟨seed, κ, hκG, hmove, ha⟩ := D.anchors f hSym hfpf
    refine ⟨seed, κ, hκG, hmove, ?_⟩
    intro τ hτ c hc
    exact (ha τ hτ).2 c (Finset.mem_erase.mp hc).1

/-- Corrected intransitive endpoint with an actual finite point-orbit profile
certificate.  Unlike the round-one theorem, this does not assume a
`FormalProfileRecovery`; it constructs that record from the finite channel
family, the chain-bound redundancy result, and cumulative anchors. -/
theorem intransitive_noNoRepresentable_of_pointOrbitProfileData
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hNontrivial : G ≠ ⊥)
    (hIntransitive : ActionIntransitive G)
    (hRepresentable : Representable G)
    (D : ProfileRecoveryData G (PointOrbitProfile n)) :
    NoNoRepresentable G := by
  exact intransitive_booleanRepresentable_noNoRepresentable
    (Profile := PointOrbitProfile n) hNontrivial hIntransitive hRepresentable
    (fun _ _ => D.toFormalProfileRecovery)

end DanusIntransitive
end BooleanQ2

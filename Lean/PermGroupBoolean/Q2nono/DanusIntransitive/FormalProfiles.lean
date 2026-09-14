/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import PermGroupBoolean.Q2nono.DanusIntransitive.OrbitFixedPointSurgery

/-!
# Formal-profile recovery interface for the Danus intransitive branch

Profile indices are an explicit finite type.  In particular, `selected` is a
finset of *labels*, never a finset of channel functions: extensionally equal
channels do not identify labels or change the profile count.

The remaining paper-side obligation is stated without an axiom.  It says that
cumulative anchors force every symmetry of the orbit-inserted map to preserve
each selected formal channel.  Together with channel recovery this supplies
`BreaksOutside`, after which `OrbitFixedPointSurgery` proves the genuine Lean
`NoNoType` endpoint.
-/

open PermGroupBoolean

namespace BooleanQ2
namespace DanusIntransitive

open BoolSeq

variable {n : Nat}

/-- The natural action of `G` on coordinates is intransitive. -/
def ActionIntransitive (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ¬ MulAction.IsPretransitive G (Fin n)

/-- Honest structural interface left by the corrected formal-profile argument.
The omitted profile and selected profiles are labels in `Profile`; no quotient
by equality of their associated channel functions occurs. -/
structure FormalProfileRecovery
    (G : Subgroup (Equiv.Perm (Fin n)))
    (Profile : Type) [Fintype Profile] [DecidableEq Profile] where
  channel : Profile → (BoolSeq n → BoolSeq n)
  selected : Finset Profile
  omitted : Profile
  omitted_not_selected : omitted ∉ selected
  /-- Preserving every selected labelled channel recovers membership in `G`. -/
  recover : ∀ τ : Equiv.Perm (Fin n),
    (∀ c ∈ selected, τ ∈ Sym (channel c)) → τ ∈ G
  /-- Cumulative anchors make symmetries of the spliced map preserve each
  selected channel.  The witness seed is required to be genuinely moved. -/
  anchors : ∀ (f : BoolSeq n → BoolSeq n),
    Sym f = G → FixedPointFree f →
    ∃ seed : BoolSeq n, ∃ κ : Equiv.Perm (Fin n),
      κ ∈ G ∧ seed.rightAct κ ≠ seed ∧
      ∀ τ : Equiv.Perm (Fin n),
        τ ∈ Sym (insertFixedOrbit G seed f) →
        ∀ c ∈ selected, τ ∈ Sym (channel c)

/-- Even extensionally equal channels remain two profiles when their formal
labels differ.  Thus channel collisions cannot silently decrease a profile
count. -/
theorem equal_channels_do_not_identify_labels
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Profile : Type} [Fintype Profile] [DecidableEq Profile]
    (R : FormalProfileRecovery G Profile) {c d : Profile}
    (hcd : c ≠ d) (_hchannel : R.channel c = R.channel d) :
    ({c, d} : Finset Profile).card = 2 := by
  simp [hcd]

/-- The formal-profile recovery interface supplies exactly the breaking
condition needed after inserting one fixed orbit. -/
theorem noNoRepresentable_of_fpf_and_formal_profiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Profile : Type} [Fintype Profile] [DecidableEq Profile]
    (R : FormalProfileRecovery G Profile)
    {f : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) (hfpf : FixedPointFree f) :
    NoNoRepresentable G := by
  obtain ⟨seed, κ, hκG, hκmove, hanchors⟩ := R.anchors f hSym hfpf
  apply noNoRepresentable_of_orbit_insertion hSym hfpf hκG hκmove
  intro τ hτnot
  by_contra hnobreak
  push_neg at hnobreak
  have hτq : τ ∈ Sym (insertFixedOrbit G seed f) := hnobreak
  exact hτnot (R.recover τ (hanchors τ hτq))

/-- **Corrected conditional Danus intransitive theorem.**

This has the requested mathematical target (`G ≠ ⊥`, intransitive,
`Representable G` implies the actual Lean `NoNoRepresentable G`).  Its sole
residual hypothesis is the named formal-profile anchor/recovery certificate.
The already-proved Q2 tail-surgery theorem handles the existing-no-no branch;
in the exact-FPF branch the orbit insertion theorem closes `NoNoType`. -/
theorem intransitive_booleanRepresentable_noNoRepresentable
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hNontrivial : G ≠ ⊥)
    (hIntransitive : ActionIntransitive G)
    (hRepresentable : Representable G)
    {Profile : Type} [Fintype Profile] [DecidableEq Profile]
    (profileCertificate : G ≠ ⊥ → ActionIntransitive G →
      FormalProfileRecovery G Profile) :
    NoNoRepresentable G := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have R : FormalProfileRecovery G Profile :=
    profileCertificate hNontrivial hIntransitive
  rcases TailFSurgery.representable_imp_fpf_or_nono_representable hRepresentable with
    hFPF | hNoNo
  · obtain ⟨f, hSym, hfpf⟩ := hFPF
    exact noNoRepresentable_of_fpf_and_formal_profiles R hSym hfpf
  · exact hNoNo

end DanusIntransitive
end BooleanQ2

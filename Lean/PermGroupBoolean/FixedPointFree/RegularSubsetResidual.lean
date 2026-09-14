/-
# Regular-subset replicas and an actual residual-graph closure

A fully fixed Boolean colour translates a regular source to another regular
source.  This file gives the exact collision criterion for those replicas (so
`|F_G|` is not incorrectly advertised as the number of source orbits), and
closes the structural subclass `outsideStab G = G` by a genuine one-component
`residualGraphOf` certificate.
-/

import PermGroupBoolean.FixedPointFree.SingletonFaithfulRegularSupport
import PermGroupBoolean.FixedPointFree.FixedColorXorCapacity
import PermGroupBoolean.FixedPointFree.OrbitCompiler

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry BoolSeq

variable {n : ℕ}

/-! ## Exact fixed-colour source replication -/

/-- XOR cancellation in the source coordinate. -/
theorem xor_right_cancel {x y p : BoolSeq n}
    (h : BoolSeq.xor x p = BoolSeq.xor y p) : x = y := by
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hy : y i <;> cases hp : p i <;>
    simp_all [BoolSeq.xor]

/-- XOR is associative (recorded locally because replicas use two colours). -/
theorem xor_assoc (x p q : BoolSeq n) :
    BoolSeq.xor (BoolSeq.xor x p) q = BoolSeq.xor x (BoolSeq.xor p q) := by
  funext i
  cases hx : x i <;> cases hp : p i <;> cases hq : q i <;>
    simp [BoolSeq.xor, hx, hp, hq]

/-- A source obtained by translating `A` by a fully fixed colour. -/
def regularReplica (A p : BoolSeq n) : BoolSeq n := BoolSeq.xor A p

/-- Every fully-fixed translation of a regular source is again regular. -/
theorem regularReplica_isRegular
    (G : Subgroup (Equiv.Perm (Fin n))) {A p : BoolSeq n}
    (hA : IsRegularSubset G A) (hp : p ∈ fullyFixed G) :
    IsRegularSubset G (regularReplica A p) := by
  intro g hfix
  apply hA g
  apply xor_right_cancel (p := p)
  change BoolSeq.xor (A.rightAct (g : Equiv.Perm (Fin n)))
      (p.rightAct (g : Equiv.Perm (Fin n))) = BoolSeq.xor A p at hfix
  rw [hp (g : Equiv.Perm (Fin n)) g.property] at hfix
  exact hfix

/-- Two fixed-colour replicas name the same source orbit precisely when one
base translate differs from `A` by the XOR difference of their colours.  This
is the quotient that must be taken before counting available sources. -/
theorem regularReplica_sameOrbit_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (A p q : BoolSeq n)
    (hp : p ∈ fullyFixed G) (_hq : q ∈ fullyFixed G) :
    (∃ g : G, (regularReplica A p).rightAct
        (g : Equiv.Perm (Fin n)) = regularReplica A q) ↔
      ∃ g : G, A.rightAct (g : Equiv.Perm (Fin n)) =
        BoolSeq.xor A (BoolSeq.xor p q) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have hg' : BoolSeq.xor (A.rightAct (g : Equiv.Perm (Fin n))) p =
        BoolSeq.xor A q := by
      simpa [regularReplica, hp (g : Equiv.Perm (Fin n)) g.property] using hg
    apply xor_right_cancel (p := p)
    rw [xor_assoc, hg']
    funext i
    cases hA : A i <;> cases hp' : p i <;> cases hq' : q i <;>
      simp [BoolSeq.xor, hA, hp', hq']
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [regularReplica, BoolSeq.xor_rightAct,
      hp (g : Equiv.Perm (Fin n)) g.property, hg, regularReplica, xor_assoc]
    funext i
    cases hA : A i <;> cases hp' : p i <;> cases hq' : q i <;>
      simp [BoolSeq.xor, hA, hp', hq']

/-- Equality of two right orbits is equivalent to a transporter between their
chosen representatives. -/
theorem rightOrbit_eq_iff_exists_transport
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    BoolSeq.RightOrbit G x = BoolSeq.RightOrbit G y ↔
      ∃ g : G, x.rightAct (g : Equiv.Perm (Fin n)) = y := by
  constructor
  · intro h
    have hy : y ∈ BoolSeq.RightOrbit G y := ⟨1, by simp⟩
    rw [← h] at hy
    rcases hy with ⟨g, hg⟩
    exact ⟨g, hg.symm⟩
  · rintro ⟨t, ht⟩
    apply Set.ext
    intro z
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨t⁻¹ * g, ?_⟩
      rw [show (((t⁻¹ * g : G) : Equiv.Perm (Fin n))) =
        (t : Equiv.Perm (Fin n))⁻¹ * (g : Equiv.Perm (Fin n)) by rfl,
        BoolSeq.rightAct_mul]
      have hb := congrArg (fun w => w.rightAct (t : Equiv.Perm (Fin n))⁻¹) ht
      simpa [← BoolSeq.rightAct_mul] using congrArg
        (fun w => w.rightAct (g : Equiv.Perm (Fin n))) hb
    · rintro ⟨g, rfl⟩
      refine ⟨t * g, ?_⟩
      rw [show (((t * g : G) : Equiv.Perm (Fin n))) =
        (t : Equiv.Perm (Fin n)) * (g : Equiv.Perm (Fin n)) by rfl,
        BoolSeq.rightAct_mul, ht]

/-- Orbit-level version of the collision criterion. -/
theorem regularReplica_orbit_eq_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (A p q : BoolSeq n)
    (hp : p ∈ fullyFixed G) (hq : q ∈ fullyFixed G) :
    BoolSeq.RightOrbit G (regularReplica A p) =
        BoolSeq.RightOrbit G (regularReplica A q) ↔
      ∃ g : G, A.rightAct (g : Equiv.Perm (Fin n)) =
        BoolSeq.xor A (BoolSeq.xor p q) :=
  (rightOrbit_eq_iff_exists_transport G _ _).trans
    (regularReplica_sameOrbit_iff G A p q hp hq)

/-- The *actual* finite bank of source orbits produced from `A`; duplicates are
removed by `Finset.image`.  Its cardinality, not `|F_G|`, is the usable replica
count. -/
noncomputable def regularReplicaSourceOrbits
    (G : Subgroup (Equiv.Perm (Fin n))) (A : BoolSeq n) :
    Finset (Set (BoolSeq n)) := by
  classical
  exact Finset.univ.image (fun p : FullyFixedCode G =>
    BoolSeq.RightOrbit G (regularReplica A p.1))

/-- Replica supply can never exceed the number of fully-fixed colours. -/
theorem card_regularReplicaSourceOrbits_le
    (G : Subgroup (Equiv.Perm (Fin n))) (A : BoolSeq n) :
    (regularReplicaSourceOrbits G A).card ≤ Fintype.card (FullyFixedCode G) := by
  classical
  simp only [regularReplicaSourceOrbits]
  exact Finset.card_image_le

/-- No two fixed colours collide after quotienting by the `G`-orbit of `A`. -/
def RegularReplicaCollisionFree
    (G : Subgroup (Equiv.Perm (Fin n))) (A : BoolSeq n) : Prop :=
  ∀ p q : BoolSeq n, p ∈ fullyFixed G → q ∈ fullyFixed G →
    (∃ g : G, A.rightAct (g : Equiv.Perm (Fin n)) =
      BoolSeq.xor A (BoolSeq.xor p q)) → p = q

/-- Under the explicit no-collision criterion the exact usable source count is
`|F_G|`.  Without it, `regularReplicaSourceOrbits.card` is the exact quotient
count and the preceding upper bound is the only general cardinal statement. -/
theorem card_regularReplicaSourceOrbits_eq
    (G : Subgroup (Equiv.Perm (Fin n))) (A : BoolSeq n)
    (hfree : RegularReplicaCollisionFree G A) :
    (regularReplicaSourceOrbits G A).card = Fintype.card (FullyFixedCode G) := by
  classical
  let route := fun p : FullyFixedCode G =>
    BoolSeq.RightOrbit G (regularReplica A p.1)
  have hinj : Function.Injective route := by
    intro p q hpq
    apply Subtype.ext
    exact hfree p.1 q.1 p.2 q.2
      ((regularReplica_orbit_eq_iff G A p.1 q.1 p.2 q.2).mp hpq)
  change (Finset.univ.image route).card = Fintype.card (FullyFixedCode G)
  rw [Finset.card_image_of_injective Finset.univ hinj]
  exact Fintype.card_congr (Equiv.refl _)

/-- Membership in the bank means exactly that the source is the orbit of an
actual fully-fixed XOR replica. -/
theorem mem_regularReplicaSourceOrbits_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (A : BoolSeq n)
    (O : Set (BoolSeq n)) :
    O ∈ regularReplicaSourceOrbits G A ↔
      ∃ p : FullyFixedCode G, O = BoolSeq.RightOrbit G (regularReplica A p.1) := by
  classical
  simp [regularReplicaSourceOrbits, eq_comm]

/-- Complement supplies a second source orbit exactly when no element of `G`
transports `A` to its complement. -/
theorem regularReplica_zero_one_distinct_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (A : BoolSeq n) :
    BoolSeq.RightOrbit G (regularReplica A BoolSeq.zero) ≠
        BoolSeq.RightOrbit G (regularReplica A BoolSeq.one) ↔
      ¬ ∃ g : G, A.rightAct (g : Equiv.Perm (Fin n)) = A.complement := by
  have hz : (BoolSeq.zero : BoolSeq n) ∈ fullyFixed G := by
    intro σ hσ
    rfl
  rw [ne_eq, rightOrbit_eq_iff_exists_transport,
    regularReplica_sameOrbit_iff G A BoolSeq.zero BoolSeq.one
      hz (one_mem_fullyFixed G)]
  simp

/-! ## A genuine exact residual graph for a structural subclass -/

/-- A regular subset is outside `F_G` as soon as `G` is nontrivial. -/
theorem regularSubset_not_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) {A : BoolSeq n}
    (hA : IsRegularSubset G A) (hG : G ≠ ⊥) : A ∉ fullyFixed G := by
  intro hfixed
  apply hG
  apply le_antisymm
  · intro σ hσ
    have hs : (⟨σ, hσ⟩ : G) = 1 := hA ⟨σ, hσ⟩ (hfixed σ hσ)
    simpa using congrArg Subtype.val hs
  · exact bot_le

/-- If the fixed-colour reservoir already cuts the ambient coordinate group
down to `G`, one regular subset compiles to an actual exact residual graph.
The certificate is the real singleton list containing the complement target;
exactness follows by sandwiching its actual `residualGraphOf` stabilizer between
`G` and `outsideStab G = G`, not from an orbital-graph assumption. -/
theorem recoverableActiveBaseSelection_of_regularSubset_outsideStab_eq
    [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) {A : BoolSeq n}
    (hA : IsRegularSubset G A) (hG : G ≠ ⊥)
    (hU : outsideStab G = G) : RecoverableActiveBaseSelection G := by
  classical
  have hAout : A ∉ fullyFixed G := regularSubset_not_fullyFixed G hA hG
  have hcout : A.complement ∉ fullyFixed G := by
    intro hc
    exact hAout ((complement_mem_fullyFixed_iff_local G A).mp hc)
  have hne : A.complement ≠ A := by
    intro h
    let i : Fin n := ⟨0, NeZero.pos n⟩
    have hi := congrFun h i
    cases hAi : A i <;> simp [BoolSeq.complement, hAi] at hi
  let α : ActiveFixedPointFreeLabel G :=
    activeLabelOfRegularSubset G A A.complement hA hAout hcout hne
  refine ⟨[α], by simp, ?_, ?_⟩
  · simp [sourcePairwiseDisjoint]
  · apply le_antisymm
    · intro σ hσ
      rw [← hU]
      exact hσ.1
    · exact le_graphStabIn_residualGraphOf G [α]

/-- Requested representable-facing corollary for the nontrivial
`outsideStab G = G` subclass.  Representability is retained in the interface,
although the residual certificate is stronger and does not need its witness. -/
theorem regularSubset_representable_recoverable_of_outsideStab_eq
    [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) {A : BoolSeq n}
    (hA : IsRegularSubset G A) (_hRep : Representable G)
    (hG : G ≠ ⊥) (hU : outsideStab G = G) :
    RecoverableActiveBaseSelection G :=
  recoverableActiveBaseSelection_of_regularSubset_outsideStab_eq G hA hG hU

end PermGroupBoolean.FixedPointFree

import PermGroupBoolean.Q2fpf.OrientedLegBank

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The root decoded from bank `bank` and Boolean code `code`: it is the
preimage under the explicit map `Q` of the corresponding visible code class. -/
def twoStorageBankRoot
    (Q : BoolSeq n → BoolSeq n)
    (visibleCodeClass : Bool → Bool → Set (BoolSeq n))
    (bank code : Bool) : Set (BoolSeq n) :=
  orderedLegSource (Q := Q) visibleCodeClass bank code

/-- The stabilizer of one genuinely decoded two-storage-bank root. -/
def twoStorageBankRootStabilizer
    (Q : BoolSeq n → BoolSeq n)
    (visibleCodeClass : Bool → Bool → Set (BoolSeq n))
    (bank code : Bool) : Subgroup (Equiv.Perm (Fin n)) :=
  relationStabilizer (twoStorageBankRoot (Q := Q) visibleCodeClass bank code)

/-- The meet of stabilizers of all roots decoded from the two banks and their
two Boolean code classes. -/
def twoStorageBankRootStabilizerMeet
    (Q : BoolSeq n → BoolSeq n)
    (visibleCodeClass : Bool → Bool → Set (BoolSeq n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  ⨅ j : Bool × Bool,
    twoStorageBankRootStabilizer (Q := Q) visibleCodeClass j.1 j.2

/-- Honest endpoint package for two storage banks with Boolean code classes.

The four roots are not supplied independently: each is decoded as a preimage
under `Q`.  The ambient intersection is consequently stated using exactly the
stabilizers of those decoded roots. -/
structure TwoStorageBankEndpoint (n : ℕ) where
  G : Subgroup (Equiv.Perm (Fin n))
  P : Subgroup (Equiv.Perm (Fin n))
  Q : BoolSeq n → BoolSeq n
  visibleCodeClass : Bool → Bool → Set (BoolSeq n)
  isGMap_Q : IsGMap G Q
  Q_zero : Q BoolSeq.zero = BoolSeq.one
  Q_one : Q BoolSeq.one = BoolSeq.zero
  Q_fixedPointFree : FixedPointFree Q
  visibleCodeClass_pairwise_disjoint :
    ∀ bank code bank' code', (bank, code) ≠ (bank', code') →
      Disjoint (visibleCodeClass bank code) (visibleCodeClass bank' code')
  visibleCodeClass_ambient_invariant :
    ∀ bank code, P ≤ relationStabilizer (visibleCodeClass bank code)
  symm_le_ambient : Sym Q ≤ P
  ambient_decoded_root_meet_eq_G :
    P ⊓ twoStorageBankRootStabilizerMeet (Q := Q) visibleCodeClass = G

namespace TwoStorageBankEndpoint

variable (d : TwoStorageBankEndpoint n)

/-- The root in a given bank with a given Boolean code, recovered from `Q`. -/
def decodedRoot (bank code : Bool) : Set (BoolSeq n) :=
  twoStorageBankRoot (Q := d.Q) d.visibleCodeClass bank code

/-- The oriented-leg endpoint obtained by viewing the two banks as the index
type and the two code classes as its Boolean orientation. -/
def toOrientedLegBankEndpoint : OrientedLegBankEndpoint n Bool where
  G := d.G
  P := d.P
  Q := d.Q
  visibleTarget := d.visibleCodeClass
  isGMap_Q := d.isGMap_Q
  Q_zero := d.Q_zero
  Q_one := d.Q_one
  Q_fixedPointFree := d.Q_fixedPointFree
  visibleTarget_pairwise_disjoint := d.visibleCodeClass_pairwise_disjoint
  visibleTarget_ambient_invariant := d.visibleCodeClass_ambient_invariant
  symm_le_ambient := d.symm_le_ambient
  ambient_meet_eq_G := d.ambient_decoded_root_meet_eq_G

theorem decodedRoot_pairwise_disjoint :
    ∀ bank code bank' code', (bank, code) ≠ (bank', code') →
      Disjoint (d.decodedRoot bank code) (d.decodedRoot bank' code') := by
  simpa [decodedRoot, twoStorageBankRoot] using
    (d.toOrientedLegBankEndpoint.sourceLeg_pairwise_disjoint)

theorem symm_le_decodedRoot_stabilizer (bank code : Bool) :
    Sym d.Q ≤ relationStabilizer (d.decodedRoot bank code) := by
  simpa [decodedRoot, twoStorageBankRoot] using
    (d.toOrientedLegBankEndpoint.symm_le_sourceLeg_stabilizer bank code)

theorem subgroup_le_decodedRoot_stabilizer (bank code : Bool) :
    d.G ≤ relationStabilizer (d.decodedRoot bank code) := by
  simpa [decodedRoot, twoStorageBankRoot] using
    (d.toOrientedLegBankEndpoint.subgroup_le_sourceLeg_stabilizer bank code)

theorem symm_le_decodedRootStabilizerMeet :
    Sym d.Q ≤ twoStorageBankRootStabilizerMeet (Q := d.Q) d.visibleCodeClass := by
  simpa [twoStorageBankRootStabilizerMeet, twoStorageBankRootStabilizer,
    twoStorageBankRoot, orderedLegStabilizerMeet, orderedLegStabilizer] using
    d.toOrientedLegBankEndpoint.symm_le_orderedLegStabilizerMeet

theorem G_le_Sym_Q : d.G ≤ Sym d.Q :=
  d.toOrientedLegBankEndpoint.G_le_Sym_Q

theorem Sym_Q_eq_G : Sym d.Q = d.G :=
  d.toOrientedLegBankEndpoint.Sym_Q_eq_G

theorem toFPFRepresentable : FPFRepresentable d.G :=
  d.toOrientedLegBankEndpoint.toFPFRepresentable

end TwoStorageBankEndpoint

end PermGroupBoolean.Q2fpf

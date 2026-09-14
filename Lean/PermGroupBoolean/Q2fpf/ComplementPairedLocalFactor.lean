import PermGroupBoolean.Q2fpf.CommonPunctureOrbitParametrization
import PermGroupBoolean.Q2fpf.MinimalOwnerFailedEquation
import PermGroupBoolean.Q2fpf.SaturatedPinFinalReplayConsumer

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-!
# Complement-paired local factors

This file records only foundational complement symmetries of source-orbit
local factors and covariance-failure equations. It makes no noncover claim.
-/

/-- Complement on Boolean sources descends to source-orbit classes. -/
def sourceOrbitQuotientComplement
    (G : Subgroup (Equiv.Perm (Fin n))) :
    SourceOrbitQuotient (n := n) G → SourceOrbitQuotient (n := n) G :=
  Quotient.map BoolSeq.complement (fun _ _ h => sameGOrbit_complement h)

@[simp] theorem sourceOrbitQuotientComplement_mk
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    sourceOrbitQuotientComplement G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
      (⟦x.complement⟧ : SourceOrbitQuotient (n := n) G) :=
  rfl

@[simp] theorem sourceOrbitQuotientComplement_involutive
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    sourceOrbitQuotientComplement G (sourceOrbitQuotientComplement G q) = q := by
  induction q using Quotient.inductionOn with
  | _ x => simp

/-- Complement is an involutive equivalence of source-orbit classes. -/
def sourceOrbitQuotientComplementEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) :
    SourceOrbitQuotient (n := n) G ≃ SourceOrbitQuotient (n := n) G where
  toFun := sourceOrbitQuotientComplement G
  invFun := sourceOrbitQuotientComplement G
  left_inv := sourceOrbitQuotientComplement_involutive G
  right_inv := sourceOrbitQuotientComplement_involutive G

/-- The chosen representative of the complemented class lies in the orbit of
the complement of the original chosen representative. -/
theorem sameGOrbit_representative_complement
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    SameGOrbit G
      (sourceOrbitRepresentative (n := n) G
        (sourceOrbitQuotientComplement G q))
      (sourceOrbitRepresentative (n := n) G q).complement := by
  exact Quotient.exact (s := sourceOrbitSetoid G) (by
    rw [sourceOrbitRepresentative_mk]
    induction q using Quotient.inductionOn with
    | _ x =>
        exact Quotient.sound <|
          sameGOrbit_complement <|
            sameGOrbit_symm (sameGOrbit_sourceOrbitRepresentative (n := n) G x))

/-- A chosen group element carrying the representative of the complemented
class to the literal complement of the original representative. -/
noncomputable def sourceOrbitComplementTransporter
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) : G :=
  Classical.choose (sameGOrbit_representative_complement (n := n) G q)

theorem sourceOrbitComplementTransporter_spec
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    (sourceOrbitRepresentative (n := n) G
        (sourceOrbitQuotientComplement G q)).rightAct
        (sourceOrbitComplementTransporter (n := n) G q :
          Equiv.Perm (Fin n)) =
      (sourceOrbitRepresentative (n := n) G q).complement :=
  Classical.choose_spec (sameGOrbit_representative_complement (n := n) G q)

private theorem complement_fixed_of_fixed
    {t : BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (ht : t.rightAct σ = t) :
    t.complement.rightAct σ = t.complement := by
  rw [← complement_rightAct, ht]

/-- Local factors over complementary source classes are equivalent. Targets
are transported by the group element relating the independently chosen
representatives; target complement is deliberately not used, since it need
not preserve the nonzero condition. -/
noncomputable def localFactorComplementEquiv
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    LocalFactor (n := n) G q ≃
      LocalFactor (n := n) G (sourceOrbitQuotientComplement G q) := by
  let a := sourceOrbitRepresentative (n := n) G q
  let b := sourceOrbitRepresentative (n := n) G
    (sourceOrbitQuotientComplement G q)
  let g : G := sourceOrbitComplementTransporter (n := n) G q
  have hbg : b.rightAct (g : Equiv.Perm (Fin n)) = a.complement :=
    sourceOrbitComplementTransporter_spec (n := n) G q
  refine
    { toFun := fun t =>
        { target := t.target.rightAct ((g : Equiv.Perm (Fin n))⁻¹)
          nonzero := by
            intro h
            apply t.nonzero
            calc
              t.target =
                  (t.target.rightAct ((g : Equiv.Perm (Fin n))⁻¹)).rightAct
                    (g : Equiv.Perm (Fin n)) := by
                      rw [← BoolSeq.rightAct_mul, inv_mul_cancel,
                        BoolSeq.rightAct_one_perm]
              _ = BoolSeq.zero.rightAct (g : Equiv.Perm (Fin n)) := by rw [h]
              _ = BoolSeq.zero := zero_rightAct _
          fixedByRepresentativeStabilizer := by
            intro σ hσ
            have hback :
                a.complement.rightAct ((g : Equiv.Perm (Fin n))⁻¹) = b := by
              calc
                a.complement.rightAct ((g : Equiv.Perm (Fin n))⁻¹)
                    = (b.rightAct (g : Equiv.Perm (Fin n))).rightAct
                        ((g : Equiv.Perm (Fin n))⁻¹) := by rw [hbg]
                _ = b := by rw [← BoolSeq.rightAct_mul, mul_inv_cancel,
                  BoolSeq.rightAct_one_perm]
            have hacfix : a.complement.rightAct
                ((g : Equiv.Perm (Fin n))⁻¹ * σ * (g : Equiv.Perm (Fin n))) =
                  a.complement := by
              calc
                a.complement.rightAct
                    ((g : Equiv.Perm (Fin n))⁻¹ * σ * (g : Equiv.Perm (Fin n)))
                    = ((a.complement.rightAct
                        ((g : Equiv.Perm (Fin n))⁻¹)).rightAct σ).rightAct
                          (g : Equiv.Perm (Fin n)) := by
                            rw [BoolSeq.rightAct_mul, BoolSeq.rightAct_mul]
                _ = (b.rightAct σ).rightAct (g : Equiv.Perm (Fin n)) := by rw [hback]
                _ = b.rightAct (g : Equiv.Perm (Fin n)) := by rw [hσ.2]
                _ = a.complement := hbg
            have hfix : a.rightAct
                ((g : Equiv.Perm (Fin n))⁻¹ * σ * (g : Equiv.Perm (Fin n))) = a := by
              have := congrArg BoolSeq.complement hacfix
              simpa [complement_rightAct] using this
            have hmem :
                (g : Equiv.Perm (Fin n))⁻¹ * σ * (g : Equiv.Perm (Fin n)) ∈
                  sourceStabilizer G a := by
              refine ⟨G.mul_mem (G.mul_mem (G.inv_mem g.property) hσ.1) g.property, hfix⟩
            have ht := t.fixedByRepresentativeStabilizer _ hmem
            calc
              (t.target.rightAct ((g : Equiv.Perm (Fin n))⁻¹)).rightAct σ
                  = t.target.rightAct
                      ((g : Equiv.Perm (Fin n))⁻¹ * σ) := by
                        rw [BoolSeq.rightAct_mul]
              _ = t.target.rightAct
                    (((g : Equiv.Perm (Fin n))⁻¹ * σ *
                      (g : Equiv.Perm (Fin n))) *
                        (g : Equiv.Perm (Fin n))⁻¹) := by
                          congr 1
                          group
              _ = (t.target.rightAct
                    ((g : Equiv.Perm (Fin n))⁻¹ * σ *
                      (g : Equiv.Perm (Fin n)))).rightAct
                        ((g : Equiv.Perm (Fin n))⁻¹) := by
                          rw [BoolSeq.rightAct_mul]
              _ = t.target.rightAct ((g : Equiv.Perm (Fin n))⁻¹) := by rw [ht] }
      invFun := fun t =>
        { target := t.target.rightAct (g : Equiv.Perm (Fin n))
          nonzero := by
            intro h
            apply t.nonzero
            calc
              t.target =
                  (t.target.rightAct (g : Equiv.Perm (Fin n))).rightAct
                    ((g : Equiv.Perm (Fin n))⁻¹) := by
                      rw [← BoolSeq.rightAct_mul, mul_inv_cancel,
                        BoolSeq.rightAct_one_perm]
              _ = BoolSeq.zero.rightAct ((g : Equiv.Perm (Fin n))⁻¹) := by rw [h]
              _ = BoolSeq.zero := zero_rightAct _
          fixedByRepresentativeStabilizer := by
            intro σ hσ
            have hafix : a.complement.rightAct σ = a.complement :=
              complement_fixed_of_fixed (t := a) hσ.2
            have hfix :
                b.rightAct ((g : Equiv.Perm (Fin n)) * σ *
                  (g : Equiv.Perm (Fin n))⁻¹) = b := by
              have hback :
                  a.complement.rightAct ((g : Equiv.Perm (Fin n))⁻¹) = b := by
                calc
                  a.complement.rightAct ((g : Equiv.Perm (Fin n))⁻¹)
                      = (b.rightAct (g : Equiv.Perm (Fin n))).rightAct
                          ((g : Equiv.Perm (Fin n))⁻¹) := by rw [hbg]
                  _ = b := by rw [← BoolSeq.rightAct_mul, mul_inv_cancel,
                    BoolSeq.rightAct_one_perm]
              calc
                b.rightAct ((g : Equiv.Perm (Fin n)) * σ *
                    (g : Equiv.Perm (Fin n))⁻¹)
                    = ((b.rightAct (g : Equiv.Perm (Fin n))).rightAct σ).rightAct
                        ((g : Equiv.Perm (Fin n))⁻¹) := by
                          rw [BoolSeq.rightAct_mul, BoolSeq.rightAct_mul]
                _ = (a.complement.rightAct σ).rightAct
                      ((g : Equiv.Perm (Fin n))⁻¹) := by rw [hbg]
                _ = a.complement.rightAct ((g : Equiv.Perm (Fin n))⁻¹) := by rw [hafix]
                _ = b := hback
            have hmem :
                (g : Equiv.Perm (Fin n)) * σ * (g : Equiv.Perm (Fin n))⁻¹ ∈
                  sourceStabilizer G b := by
              refine ⟨G.mul_mem (G.mul_mem g.property hσ.1) (G.inv_mem g.property), hfix⟩
            have ht := t.fixedByRepresentativeStabilizer _ hmem
            calc
              (t.target.rightAct (g : Equiv.Perm (Fin n))).rightAct σ
                  = t.target.rightAct ((g : Equiv.Perm (Fin n)) * σ) := by
                      rw [BoolSeq.rightAct_mul]
              _ = t.target.rightAct
                    (((g : Equiv.Perm (Fin n)) * σ *
                      (g : Equiv.Perm (Fin n))⁻¹) *
                        (g : Equiv.Perm (Fin n))) := by
                          congr 1
                          group
              _ = (t.target.rightAct
                    ((g : Equiv.Perm (Fin n)) * σ *
                      (g : Equiv.Perm (Fin n))⁻¹)).rightAct
                        (g : Equiv.Perm (Fin n)) := by
                          rw [BoolSeq.rightAct_mul]
              _ = t.target.rightAct (g : Equiv.Perm (Fin n)) := by rw [ht] }
      left_inv := by
        intro t
        apply LocalFactor.ext
        change (t.target.rightAct ((g : Equiv.Perm (Fin n))⁻¹)).rightAct
          (g : Equiv.Perm (Fin n)) = t.target
        rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
      right_inv := by
        intro t
        apply LocalFactor.ext
        change (t.target.rightAct (g : Equiv.Perm (Fin n))).rightAct
          ((g : Equiv.Perm (Fin n))⁻¹) = t.target
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm] }

/-- Complement-paired source classes have equal local-factor cardinality. -/
theorem localFactor_card_complement
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    Fintype.card (LocalFactor (n := n) G q) =
      Fintype.card
        (LocalFactor (n := n) G (sourceOrbitQuotientComplement G q)) :=
  Fintype.card_congr (localFactorComplementEquiv (n := n) G q)

@[simp] theorem localFactorComplementEquiv_apply_target
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (t : LocalFactor (n := n) G q) :
    (localFactorComplementEquiv (n := n) G q t).target =
      t.target.rightAct
        ((sourceOrbitComplementTransporter (n := n) G q :
          Equiv.Perm (Fin n))⁻¹) :=
  rfl

/-- The chosen source representative itself is a local factor when nonzero. -/
noncomputable def sourceRepresentativeLocalFactor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero) :
    LocalFactor (n := n) G q where
  target := sourceOrbitRepresentative (n := n) G q
  nonzero := h0
  fixedByRepresentativeStabilizer := fun _ hσ => hσ.2

/-- The complemented source representative is a local factor under the exact
non-one hypothesis needed for its target to be nonzero. -/
noncomputable def complementSourceRepresentativeLocalFactor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h1 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.one) :
    LocalFactor (n := n) G q where
  target := (sourceOrbitRepresentative (n := n) G q).complement
  nonzero := complement_ne_zero h1
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    exact complement_fixed_of_fixed
      (t := sourceOrbitRepresentative (n := n) G q) hσ.2

/-- The constant-one target is a local factor whenever the Boolean cube is
nonempty. -/
def complementPairedOneLocalFactor
    [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    LocalFactor (n := n) G q where
  target := BoolSeq.one
  nonzero := one_ne_zero (n := n)
  fixedByRepresentativeStabilizer := fun σ _ => one_rightAct σ

/-- Nonendpoint hypotheses pass from a chosen representative to the chosen
representative of its complemented source class. -/
theorem complemented_representative_nonendpoint
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero)
    (h1 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.one) :
    sourceOrbitRepresentative (n := n) G
          (sourceOrbitQuotientComplement G q) ≠ BoolSeq.zero ∧
      sourceOrbitRepresentative (n := n) G
          (sourceOrbitQuotientComplement G q) ≠ BoolSeq.one := by
  let a := sourceOrbitRepresentative (n := n) G q
  let b := sourceOrbitRepresentative (n := n) G
    (sourceOrbitQuotientComplement G q)
  let g : G := sourceOrbitComplementTransporter (n := n) G q
  have hbg : b.rightAct (g : Equiv.Perm (Fin n)) = a.complement :=
    sourceOrbitComplementTransporter_spec (n := n) G q
  constructor
  · intro hb
    change b = BoolSeq.zero at hb
    have : a.complement = BoolSeq.zero := by
      rw [← hbg, hb, zero_rightAct]
    exact h1 ((complement_eq_zero_iff a).1 this)
  · intro hb
    change b = BoolSeq.one at hb
    have : a.complement = BoolSeq.one := by
      rw [← hbg, hb, one_rightAct]
    exact h0 (by simpa using congrArg BoolSeq.complement this)

/-- The source-representative factor pairs with the complement-source factor
over the complemented orbit. -/
theorem localFactorComplementEquiv_sourceRepresentative
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero)
    (h1 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.one) :
    localFactorComplementEquiv (n := n) G q
        (sourceRepresentativeLocalFactor (n := n) G q h0) =
      complementSourceRepresentativeLocalFactor (n := n) G
        (sourceOrbitQuotientComplement G q)
        (complemented_representative_nonendpoint (n := n) G q h0 h1).2 := by
  apply LocalFactor.ext
  let a := sourceOrbitRepresentative (n := n) G q
  let b := sourceOrbitRepresentative (n := n) G
    (sourceOrbitQuotientComplement G q)
  let g : G := sourceOrbitComplementTransporter (n := n) G q
  have hbg : b.rightAct (g : Equiv.Perm (Fin n)) = a.complement :=
    sourceOrbitComplementTransporter_spec (n := n) G q
  have hbcg : b.complement.rightAct (g : Equiv.Perm (Fin n)) = a := by
    simpa [complement_rightAct] using congrArg BoolSeq.complement hbg
  change a.rightAct ((g : Equiv.Perm (Fin n))⁻¹) = b.complement
  calc
    a.rightAct ((g : Equiv.Perm (Fin n))⁻¹) =
        (b.complement.rightAct (g : Equiv.Perm (Fin n))).rightAct
          ((g : Equiv.Perm (Fin n))⁻¹) := by rw [hbcg]
    _ = b.complement := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]

/-- The complement-source factor pairs with the source-representative factor
over the complemented orbit. -/
theorem localFactorComplementEquiv_complementSourceRepresentative
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero)
    (h1 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.one) :
    localFactorComplementEquiv (n := n) G q
        (complementSourceRepresentativeLocalFactor (n := n) G q h1) =
      sourceRepresentativeLocalFactor (n := n) G
        (sourceOrbitQuotientComplement G q)
        (complemented_representative_nonendpoint (n := n) G q h0 h1).1 := by
  apply LocalFactor.ext
  let a := sourceOrbitRepresentative (n := n) G q
  let b := sourceOrbitRepresentative (n := n) G
    (sourceOrbitQuotientComplement G q)
  let g : G := sourceOrbitComplementTransporter (n := n) G q
  have hbg : b.rightAct (g : Equiv.Perm (Fin n)) = a.complement :=
    sourceOrbitComplementTransporter_spec (n := n) G q
  change a.complement.rightAct ((g : Equiv.Perm (Fin n))⁻¹) = b
  calc
    a.complement.rightAct ((g : Equiv.Perm (Fin n))⁻¹) =
        (b.rightAct (g : Equiv.Perm (Fin n))).rightAct
          ((g : Equiv.Perm (Fin n))⁻¹) := by rw [hbg]
    _ = b := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]

@[simp] theorem localFactorComplementEquiv_one
    [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    localFactorComplementEquiv (n := n) G q
        (complementPairedOneLocalFactor G q) =
      complementPairedOneLocalFactor G (sourceOrbitQuotientComplement G q) := by
  apply LocalFactor.ext
  change BoolSeq.one.rightAct
    ((sourceOrbitComplementTransporter (n := n) G q :
      Equiv.Perm (Fin n))⁻¹) = BoolSeq.one
  exact one_rightAct _

/-- Source/target complement conjugation of a Boolean map. -/
def complementConjugateMap
    (t : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => (t x.complement).complement

@[simp] theorem complementConjugateMap_apply
    (t : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    complementConjugateMap t x = (t x.complement).complement :=
  rfl

@[simp] theorem complementConjugateMap_involutive
    (t : BoolSeq n → BoolSeq n) :
    complementConjugateMap (complementConjugateMap t) = t := by
  funext x
  simp [complementConjugateMap]

/-- Full covariance at a permutation is preserved and reflected by simultaneous
source/target complement. -/
theorem complementConjugateMap_covariant_iff
    (t : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (∀ x, complementConjugateMap t (x.rightAct σ) =
        (complementConjugateMap t x).rightAct σ) ↔
      (∀ x, t (x.rightAct σ) = (t x).rightAct σ) := by
  constructor
  · intro h x
    have hx := congrArg BoolSeq.complement (h x.complement)
    simpa [complementConjugateMap, complement_rightAct] using hx
  · intro h x
    simpa [complementConjugateMap, complement_rightAct] using
      congrArg BoolSeq.complement (h x.complement)

/-- A covariance failure at `x` is exactly the complemented-map failure at
the complemented source. -/
theorem complementConjugateMap_failure_iff
    (t : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n)) (x : BoolSeq n) :
    complementConjugateMap t (x.complement.rightAct σ) ≠
        (complementConjugateMap t x.complement).rightAct σ ↔
      t (x.rightAct σ) ≠ (t x).rightAct σ := by
  simp only [complementConjugateMap, complement_rightAct,
    BoolSeq.complement_complement]
  apply not_congr
  constructor
  · intro h
    simpa using congrArg BoolSeq.complement h
  · exact congrArg BoolSeq.complement

namespace MinimalOwnerFailedEquation

/-- Complement a complete minimal-owner covariance failure. -/
def complemented
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (m : MinimalOwnerFailedEquation G H t) :
    MinimalOwnerFailedEquation G H (complementConjugateMap t) where
  owner := m.owner
  owner_mem := m.owner_mem
  owner_not_mem_exactSymmetry := m.owner_not_mem_exactSymmetry
  row := m.row.complement
  failedEquation :=
    (complementConjugateMap_failure_iff t m.owner m.row).2 m.failedEquation

/-- Reflect a complemented minimal-owner failure back to the original map. -/
def ofComplemented
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (m : MinimalOwnerFailedEquation G H (complementConjugateMap t)) :
    MinimalOwnerFailedEquation G H t where
  owner := m.owner
  owner_mem := m.owner_mem
  owner_not_mem_exactSymmetry := m.owner_not_mem_exactSymmetry
  row := m.row.complement
  failedEquation := by
    have h := (complementConjugateMap_failure_iff
      (complementConjugateMap t) m.owner m.row).2 m.failedEquation
    simpa using h

end MinimalOwnerFailedEquation

theorem complementConjugateMap_isGMap_iff
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) :
    IsGMap G (complementConjugateMap t) ↔ IsGMap G t := by
  constructor <;> intro h σ hσ
  · exact (complementConjugateMap_covariant_iff t σ).1 (h σ hσ)
  · exact (complementConjugateMap_covariant_iff t σ).2 (h σ hσ)

/-- Complement a nowhere-zero `G`-map under the exact additional hypothesis
that its image avoids `one`; without this premise target complement can create
zero. -/
def NowhereZeroGMap.complemented
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : NowhereZeroGMap G)
    (hOne : ∀ x, t x ≠ BoolSeq.one) :
    NowhereZeroGMap G where
  toFun := complementConjugateMap t
  isGMap := (complementConjugateMap_isGMap_iff G t).2 t.isGMap
  nowhereZero := fun x => complement_ne_zero (hOne x.complement)

namespace FinalFailedEquation

/-- Complement a complete final covariance failure. The nowhere-zero map
requires the explicit image-avoids-one hypothesis. -/
def complemented
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G}
    {owner : FullOwnerUnarySelectorOwner (n := n) G}
    (hOne : ∀ x, t x ≠ BoolSeq.one)
    (d : FinalFailedEquation (n := n) G t owner) :
    FinalFailedEquation (n := n) G (t.complemented hOne) owner where
  permutationOwner := d.permutationOwner
  permutationOwner_mem_overgroup := d.permutationOwner_mem_overgroup
  permutationOwner_not_mem_exactGroup := d.permutationOwner_not_mem_exactGroup
  row := d.row.complement
  covariance_failure :=
    (complementConjugateMap_failure_iff t d.permutationOwner d.row).2
      d.covariance_failure

/-- Reflect a final failure for the complemented map back to the original
nowhere-zero map. -/
def ofComplemented
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G}
    {owner : FullOwnerUnarySelectorOwner (n := n) G}
    (hOne : ∀ x, t x ≠ BoolSeq.one)
    (d : FinalFailedEquation (n := n) G (t.complemented hOne) owner) :
    FinalFailedEquation (n := n) G t owner where
  permutationOwner := d.permutationOwner
  permutationOwner_mem_overgroup := d.permutationOwner_mem_overgroup
  permutationOwner_not_mem_exactGroup := d.permutationOwner_not_mem_exactGroup
  row := d.row.complement
  covariance_failure := by
    have h := (complementConjugateMap_failure_iff
      (t.complemented hOne) d.permutationOwner d.row).2 d.covariance_failure
    simpa [NowhereZeroGMap.complemented] using h

end FinalFailedEquation

end PermGroupBoolean.Q2fpf

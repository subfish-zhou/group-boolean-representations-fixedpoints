import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import PermGroupBoolean.Q2fpf.CommonPunctureTransform
import PermGroupBoolean.Q2fpf.ResidualOrbitPacketPeelSequence
import PermGroupBoolean.Q2fpf.SourceStabilizerTargetSupply

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-! ## Source-orbit representatives and local factors -/

/-- Canonical representative of a source `G`-orbit class, chosen by
`Quotient.out`. -/
noncomputable def sourceOrbitRepresentative
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) : BoolSeq n :=
  Quotient.out q

@[simp] theorem sourceOrbitRepresentative_mk
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    (⟦sourceOrbitRepresentative (n := n) G q⟧ : SourceOrbitQuotient (n := n) G) = q :=
  Quotient.out_eq q

theorem sameGOrbit_sourceOrbitRepresentative
    (G : Subgroup (Equiv.Perm (Fin n)))
    (x : BoolSeq n) :
    SameGOrbit G
      (sourceOrbitRepresentative (n := n) G (⟦x⟧ : SourceOrbitQuotient (n := n) G))
      x := by
  exact Quotient.exact (sourceOrbitRepresentative_mk (n := n) G (⟦x⟧ : SourceOrbitQuotient (n := n) G))

theorem mem_sourceOrbit_sourceOrbitRepresentative
    (G : Subgroup (Equiv.Perm (Fin n)))
    (x : BoolSeq n) :
    x ∈ sourceOrbit G
      (sourceOrbitRepresentative (n := n) G (⟦x⟧ : SourceOrbitQuotient (n := n) G)) :=
  (mem_sourceOrbit_iff_sameGOrbit _ _ _).2 (sameGOrbit_sourceOrbitRepresentative (n := n) G x)

@[simp] theorem sourceOrbitRepresentative_rightAct
    {G : Subgroup (Equiv.Perm (Fin n))}
    (x : BoolSeq n) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    sourceOrbitRepresentative (n := n) G
        (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
      sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G) := by
  have hq :
      (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦x⟧ : SourceOrbitQuotient (n := n) G) := by
    exact Quotient.sound (sameGOrbit_symm (sameGOrbit_rightAct_self x hσ))
  exact congrArg Quotient.out hq

/-- The local factor over a source-orbit class `q`: the nonzero Boolean targets
fixed by the stabilizer of the chosen representative.  This is the concrete
`Fix(G_A) \ {0}` fiber for `A = sourceOrbitRepresentative G q`. -/
structure LocalFactor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) where
  target : BoolSeq n
  nonzero : target ≠ BoolSeq.zero
  fixedByRepresentativeStabilizer :
    ∀ σ ∈ sourceStabilizer G (sourceOrbitRepresentative (n := n) G q),
      target.rightAct σ = target

@[ext] theorem LocalFactor.ext
    {G : Subgroup (Equiv.Perm (Fin n))}
    {q : SourceOrbitQuotient (n := n) G}
    {u v : LocalFactor (n := n) G q}
    (h : u.target = v.target) : u = v := by
  cases u
  cases v
  cases h
  simp

noncomputable instance localFactorFintype
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    Fintype (LocalFactor (n := n) G q) := by
  classical
  letI : Finite (LocalFactor (n := n) G q) :=
    Finite.of_injective
      (fun t : LocalFactor (n := n) G q => t.target)
      (fun _ _ h => LocalFactor.ext h)
  exact Fintype.ofFinite _

def LocalFactor.toFixedTargets
    {G : Subgroup (Equiv.Perm (Fin n))}
    {q : SourceOrbitQuotient (n := n) G}
    (t : LocalFactor (n := n) G q) :
    FixedTargets G (sourceOrbitRepresentative (n := n) G q) :=
  ⟨t.target, t.fixedByRepresentativeStabilizer⟩

private noncomputable def representativeLocalFactor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero) :
    LocalFactor (n := n) G q where
  target := sourceOrbitRepresentative (n := n) G q
  nonzero := h0
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    exact hσ.2

private noncomputable def complementRepresentativeLocalFactor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h1 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.one) :
    LocalFactor (n := n) G q where
  target := (sourceOrbitRepresentative (n := n) G q).complement
  nonzero := complement_ne_zero h1
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    rw [← complement_rightAct, hσ.2]

private noncomputable def oneLocalFactorOfRepresentativeNeZero
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero) :
    LocalFactor (n := n) G q where
  target := BoolSeq.one
  nonzero := by
    letI : NeZero n := neZero_of_ne_zero_seq h0
    exact one_ne_zero (n := n)
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    exact one_rightAct σ

/-- A nonendpoint source representative supplies the three distinct local
factors represented by itself, its complement, and the constant-one target. -/
theorem localFactor_card_ge_three_of_nonendpoint
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero)
    (h1 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.one) :
    3 ≤ Fintype.card (LocalFactor (n := n) G q) := by
  classical
  let a := representativeLocalFactor (n := n) G q h0
  let b := complementRepresentativeLocalFactor (n := n) G q h1
  let c := oneLocalFactorOfRepresentativeNeZero (n := n) G q h0
  have hab : a ≠ b := by
    intro h
    exact complement_ne_source h0 (congrArg LocalFactor.target h).symm
  have hac : a ≠ c := by
    intro h
    exact h1 (congrArg LocalFactor.target h)
  have hbc : b ≠ c := by
    intro h
    exact complement_ne_one h0 (congrArg LocalFactor.target h)
  have hcard : ({a, b, c} : Finset (LocalFactor (n := n) G q)).card = 3 := by
    simp [hab, hac, hbc]
  calc
    3 = ({a, b, c} : Finset (LocalFactor (n := n) G q)).card := hcard.symm
    _ ≤ (Finset.univ : Finset (LocalFactor (n := n) G q)).card :=
      Finset.card_le_card (by simp)
    _ = Fintype.card (LocalFactor (n := n) G q) := Finset.card_univ

/-- On a nonendpoint source orbit, a local factor can be chosen away from any
two forbidden factors, whether or not the forbidden factors are distinct. -/
theorem exists_localFactor_ne_two_of_nonendpoint
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero)
    (h1 : sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.one)
    (a b : LocalFactor (n := n) G q) :
    ∃ c : LocalFactor (n := n) G q, c ≠ a ∧ c ≠ b := by
  classical
  by_contra h
  push_neg at h
  have huniv :
      (Finset.univ : Finset (LocalFactor (n := n) G q)) ⊆ {a, b} := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hca : c = a
    · exact Or.inl hca
    · exact Or.inr (h c hca)
  have hcard :
      Fintype.card (LocalFactor (n := n) G q) ≤ 2 := by
    calc
      Fintype.card (LocalFactor (n := n) G q) =
          (Finset.univ : Finset (LocalFactor (n := n) G q)).card :=
        Finset.card_univ.symm
      _ ≤ ({a, b} : Finset (LocalFactor (n := n) G q)).card :=
        Finset.card_le_card huniv
      _ ≤ 2 := by
        calc
          ({a, b} : Finset (LocalFactor (n := n) G q)).card ≤
              ({b} : Finset (LocalFactor (n := n) G q)).card + 1 :=
            Finset.card_insert_le a {b}
          _ = 2 := by simp
  have hthree :=
    localFactor_card_ge_three_of_nonendpoint (n := n) G q h0 h1
  omega

/-! ## Orbitwise transport from local factors to global maps -/

structure OrbitwiseTargetFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    where
  target : SourceOrbitQuotient (n := n) G → BoolSeq n
  nonzero : ∀ q, target q ≠ BoolSeq.zero
  fixedByRepresentativeStabilizer :
    ∀ q, ∀ σ ∈ sourceStabilizer G (sourceOrbitRepresentative (n := n) G q),
      (target q).rightAct σ = target q

@[ext] theorem OrbitwiseTargetFamily.ext
    {G : Subgroup (Equiv.Perm (Fin n))}
    {F₁ F₂ : OrbitwiseTargetFamily (n := n) (G := G)}
    (h : F₁.target = F₂.target) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases h
  simp

noncomputable instance orbitwiseTargetFamilyFintype
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (OrbitwiseTargetFamily (n := n) (G := G)) := by
  classical
  letI : Finite (OrbitwiseTargetFamily (n := n) (G := G)) :=
    Finite.of_injective
      (fun F : OrbitwiseTargetFamily (n := n) (G := G) => F.target)
      (fun _ _ h => OrbitwiseTargetFamily.ext h)
  exact Fintype.ofFinite _

def OrbitwiseTargetFamily.toLocalFactors
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : OrbitwiseTargetFamily (n := n) (G := G)) :
    (q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q :=
  fun q =>
    { target := F.target q
      nonzero := F.nonzero q
      fixedByRepresentativeStabilizer := F.fixedByRepresentativeStabilizer q }

def localFactorsToOrbitwiseTargetFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : (q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q) :
    OrbitwiseTargetFamily (n := n) (G := G) where
  target := fun q => (F q).target
  nonzero := fun q => (F q).nonzero
  fixedByRepresentativeStabilizer := fun q => (F q).fixedByRepresentativeStabilizer

def orbitwiseTargetFamilyEquivLocalFactors
    (G : Subgroup (Equiv.Perm (Fin n))) :
    OrbitwiseTargetFamily (n := n) (G := G) ≃
      ((q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q) where
  toFun := OrbitwiseTargetFamily.toLocalFactors
  invFun := localFactorsToOrbitwiseTargetFamily (n := n)
  left_inv := by
    intro F
    apply OrbitwiseTargetFamily.ext
    funext q
    rfl
  right_inv := by
    intro F
    funext q
    apply LocalFactor.ext
    rfl

noncomputable def orbitwiseTargetFamilyValue
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : OrbitwiseTargetFamily (n := n) (G := G))
    (x : BoolSeq n) : BoolSeq n :=
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  (sourceOrbitLabelOfFixedTarget
    ⟨F.target q, F.fixedByRepresentativeStabilizer q⟩).label x

theorem orbitwiseTargetFamilyValue_eq_label
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : OrbitwiseTargetFamily (n := n) (G := G))
    {x : BoolSeq n} {q : SourceOrbitQuotient (n := n) G}
    (hq : (⟦x⟧ : SourceOrbitQuotient (n := n) G) = q) :
    orbitwiseTargetFamilyValue (n := n) F x =
      (sourceOrbitLabelOfFixedTarget
        ⟨F.target q, F.fixedByRepresentativeStabilizer q⟩).label x := by
  subst q
  simp [orbitwiseTargetFamilyValue]

@[simp] theorem orbitwiseTargetFamilyValue_apply_rep
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : OrbitwiseTargetFamily (n := n) (G := G))
    (q : SourceOrbitQuotient (n := n) G) :
    orbitwiseTargetFamilyValue (n := n) F
      (sourceOrbitRepresentative (n := n) G q) =
      F.target q := by
  have hq :
      (⟦sourceOrbitRepresentative (n := n) G q⟧ : SourceOrbitQuotient (n := n) G) = q :=
    sourceOrbitRepresentative_mk (n := n) G q
  have hTarget :
      F.target (⟦sourceOrbitRepresentative (n := n) G q⟧ : SourceOrbitQuotient (n := n) G) =
        F.target q :=
    congrArg F.target hq
  rw [orbitwiseTargetFamilyValue_eq_label (n := n) F hq]
  simpa [hTarget]
    using sourceOrbitLabelOfFixedTarget_apply_self
      (t := ⟨F.target (⟦sourceOrbitRepresentative (n := n) G q⟧ : SourceOrbitQuotient (n := n) G),
        F.fixedByRepresentativeStabilizer
          (⟦sourceOrbitRepresentative (n := n) G q⟧ : SourceOrbitQuotient (n := n) G)⟩)

theorem orbitwiseTargetFamilyValue_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : OrbitwiseTargetFamily (n := n) (G := G)) :
    IsGMap G (orbitwiseTargetFamilyValue (n := n) F) := by
  intro σ hσ x
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  let σG : G := ⟨σ, hσ⟩
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ, hτ⟩
  have hqσ :
      (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) = q := by
    simpa [q] using
      (Quotient.sound (sameGOrbit_symm (sameGOrbit_rightAct_self x hσ)) :
        (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
          (⟦x⟧ : SourceOrbitQuotient (n := n) G))
  have hLeft :
      orbitwiseTargetFamilyValue (n := n) F (x.rightAct σ) =
        (F.target q).rightAct (((τ * σG : G) : Equiv.Perm (Fin n))) := by
    have hτσ :
        x.rightAct σ =
          (sourceOrbitRepresentative (n := n) G q).rightAct
            (((τ * σG : G) : Equiv.Perm (Fin n))) := by
      calc
        x.rightAct σ
            = ((sourceOrbitRepresentative (n := n) G q).rightAct
                (τ : Equiv.Perm (Fin n))).rightAct σ := by rw [hτ]
        _ = (sourceOrbitRepresentative (n := n) G q).rightAct
              ((τ : Equiv.Perm (Fin n)) * σ) := by
                rw [← BoolSeq.rightAct_mul]
        _ = (sourceOrbitRepresentative (n := n) G q).rightAct
              (((τ * σG : G) : Equiv.Perm (Fin n))) := by
                rfl
    rw [orbitwiseTargetFamilyValue_eq_label (n := n) F hqσ,
      sourceOrbitLabelOfFixedTarget_apply_of_witness
      (t := ⟨F.target q, F.fixedByRepresentativeStabilizer q⟩)
      (σ := τ * σG) hτσ]
  have hRight :
      orbitwiseTargetFamilyValue (n := n) F x =
        (F.target q).rightAct (τ : Equiv.Perm (Fin n)) := by
    rw [orbitwiseTargetFamilyValue, sourceOrbitLabelOfFixedTarget_apply_of_witness
      (t := ⟨F.target q, F.fixedByRepresentativeStabilizer q⟩)
      (σ := τ) hτ.symm]
  calc
    orbitwiseTargetFamilyValue (n := n) F (x.rightAct σ)
        = (F.target q).rightAct (((τ * σG : G) : Equiv.Perm (Fin n))) := hLeft
    _ = ((F.target q).rightAct (τ : Equiv.Perm (Fin n))).rightAct σ := by
          change (F.target q).rightAct ((τ : Equiv.Perm (Fin n)) * σ) =
            ((F.target q).rightAct (τ : Equiv.Perm (Fin n))).rightAct σ
          rw [BoolSeq.rightAct_mul]
    _ = (orbitwiseTargetFamilyValue (n := n) F x).rightAct σ := by
          rw [hRight]

theorem orbitwiseTargetFamilyValue_ne_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : OrbitwiseTargetFamily (n := n) (G := G))
    (x : BoolSeq n) :
    orbitwiseTargetFamilyValue (n := n) F x ≠ BoolSeq.zero := by
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ, hτ⟩
  rw [orbitwiseTargetFamilyValue, sourceOrbitLabelOfFixedTarget_apply_of_witness
      (t := ⟨F.target q, F.fixedByRepresentativeStabilizer q⟩) (σ := τ) hτ.symm]
  intro hZero
  exact F.nonzero q ((rightAct_eq_zero_iff (F.target q) (τ : Equiv.Perm (Fin n))).1 hZero)

noncomputable def orbitwiseTargetFamilyToNowhereZeroGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : OrbitwiseTargetFamily (n := n) (G := G)) :
    NowhereZeroGMap G where
  toFun := orbitwiseTargetFamilyValue (n := n) F
  isGMap := orbitwiseTargetFamilyValue_isGMap (n := n) F
  nowhereZero := orbitwiseTargetFamilyValue_ne_zero (n := n) F

/-! ## Core orbitwise product parametrization -/

noncomputable def NowhereZeroGMap.toOrbitwiseTargetFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : NowhereZeroGMap G) :
    OrbitwiseTargetFamily (n := n) (G := G) where
  target := fun q => t (sourceOrbitRepresentative (n := n) G q)
  nonzero := fun q => t.nowhereZero _
  fixedByRepresentativeStabilizer := by
    intro q σ hσ
    have hEq := t.isGMap σ hσ.1 (sourceOrbitRepresentative (n := n) G q)
    rw [hσ.2] at hEq
    exact hEq.symm

@[simp] theorem NowhereZeroGMap.toOrbitwiseTargetFamily_target
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : NowhereZeroGMap G)
    (q : SourceOrbitQuotient (n := n) G) :
    t.toOrbitwiseTargetFamily.target q = t (sourceOrbitRepresentative (n := n) G q) :=
  rfl

noncomputable def orbitwiseTargetFamilyParametrization
    (G : Subgroup (Equiv.Perm (Fin n))) :
    NowhereZeroGMap G ≃ OrbitwiseTargetFamily (n := n) (G := G) where
  toFun := NowhereZeroGMap.toOrbitwiseTargetFamily
  invFun := orbitwiseTargetFamilyToNowhereZeroGMap (n := n)
  left_inv := by
    intro t
    apply NowhereZeroGMap.ext
    intro x
    let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
    rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ, hτ⟩
    calc
      orbitwiseTargetFamilyValue (n := n) t.toOrbitwiseTargetFamily x
          = (sourceOrbitLabelOfFixedTarget
              ⟨t.toOrbitwiseTargetFamily.target q,
                t.toOrbitwiseTargetFamily.fixedByRepresentativeStabilizer q⟩).label x := by
                  simp [orbitwiseTargetFamilyValue, q]
      _ = (t.toOrbitwiseTargetFamily.target q).rightAct (τ : Equiv.Perm (Fin n)) := by
            rw [sourceOrbitLabelOfFixedTarget_apply_of_witness
              (t := ⟨t.toOrbitwiseTargetFamily.target q,
                t.toOrbitwiseTargetFamily.fixedByRepresentativeStabilizer q⟩) (σ := τ) hτ.symm]
      _ = (t (sourceOrbitRepresentative (n := n) G q)).rightAct (τ : Equiv.Perm (Fin n)) := by
            rfl
      _ = t x := by
            rw [← t.isGMap (τ : Equiv.Perm (Fin n)) τ.property
              (sourceOrbitRepresentative (n := n) G q), hτ]
  right_inv := by
    intro F
    apply OrbitwiseTargetFamily.ext
    funext q
    exact orbitwiseTargetFamilyValue_apply_rep (n := n) F q

noncomputable def commonPunctureOrbitwiseParametrization
    (G : Subgroup (Equiv.Perm (Fin n))) :
    NowhereZeroGMap G ≃
      ((q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q) :=
  (orbitwiseTargetFamilyParametrization (n := n) G).trans
    (orbitwiseTargetFamilyEquivLocalFactors (n := n) G)

/-! ## Existence and finite product cardinality -/

noncomputable instance nowhereZeroGMapFintype
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (NowhereZeroGMap G) := by
  classical
  letI : Finite (NowhereZeroGMap G) :=
    Finite.of_injective
      (fun t : NowhereZeroGMap G => t.toFun)
      (fun _ _ h => NowhereZeroGMap.ext (fun A => congrFun h A))
  exact Fintype.ofFinite _

theorem nonempty_nowhereZeroGMap_iff_forall_nonempty_localFactor
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Nonempty (NowhereZeroGMap G) ↔
      ∀ q : SourceOrbitQuotient (n := n) G, Nonempty (LocalFactor (n := n) G q) := by
  constructor
  · rintro ⟨t⟩ q
    exact ⟨(commonPunctureOrbitwiseParametrization (n := n) G t) q⟩
  · intro h
    classical
    refine ⟨(commonPunctureOrbitwiseParametrization (n := n) G).symm ?_⟩
    intro q
    exact Classical.choice (h q)

theorem card_nowhereZeroGMap
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype.card (NowhereZeroGMap G) =
      ∏ q : SourceOrbitQuotient (n := n) G,
        Fintype.card (LocalFactor (n := n) G q) := by
  classical
  calc
    Fintype.card (NowhereZeroGMap G) =
        Fintype.card ((q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q) := by
          exact Fintype.card_congr (commonPunctureOrbitwiseParametrization (n := n) G)
    _ = ∏ q : SourceOrbitQuotient (n := n) G,
          Fintype.card (LocalFactor (n := n) G q) := by
            exact
              (Fintype.card_pi :
                Fintype.card ((q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q) =
                  ∏ q : SourceOrbitQuotient (n := n) G,
                    Fintype.card (LocalFactor (n := n) G q))

/-! ## Overgroup restrictions and event intersections -/

def restrictNowhereZeroGMap
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) :
    NowhereZeroGMap H ↪ NowhereZeroGMap G where
  toFun := fun t =>
    { toFun := t.toFun
      isGMap := fun σ hσ => t.isGMap σ (hGH hσ)
      nowhereZero := t.nowhereZero }
  inj' := by
    intro t s h
    exact NowhereZeroGMap.ext (fun A => congrArg (fun u : NowhereZeroGMap G => u A) h)

theorem restrictNowhereZeroGMap_injective
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) :
    Function.Injective (restrictNowhereZeroGMap (n := n) hGH) :=
  (restrictNowhereZeroGMap (n := n) hGH).injective

/-- Inside the ambient `NowhereZeroGMap G`, the overgroup event `E_H` is the
subset of maps that are in fact `H`-equivariant. -/
def overgroupEvent
    {G : Subgroup (Equiv.Perm (Fin n))}
    (H : Subgroup (Equiv.Perm (Fin n))) :
    Set (NowhereZeroGMap G) :=
  {t | IsGMap H t.toFun}

@[simp] theorem mem_overgroupEvent_iff
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : NowhereZeroGMap G} :
    t ∈ overgroupEvent (G := G) H ↔ IsGMap H t.toFun :=
  Iff.rfl

theorem range_restrictNowhereZeroGMap
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) :
    Set.range (restrictNowhereZeroGMap (n := n) hGH) =
      overgroupEvent (n := n) (G := G) H := by
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    exact u.isGMap
  · intro ht
    refine ⟨{ toFun := t.toFun, isGMap := ht, nowhereZero := t.nowhereZero }, ?_⟩
    exact NowhereZeroGMap.ext (fun A => rfl)

theorem isGMap_sup_iff
    {H J : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} :
    IsGMap (H ⊔ J) f ↔ IsGMap H f ∧ IsGMap J f := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro σ hσ x
      exact hf σ ((show H ≤ H ⊔ J from le_sup_left) hσ) x
    · intro σ hσ x
      exact hf σ ((show J ≤ H ⊔ J from le_sup_right) hσ) x
  · rintro ⟨hH, hJ⟩
    have hSup : H ⊔ J ≤ Sym f := sup_le (IsGMap.le_Sym hH) (IsGMap.le_Sym hJ)
    intro σ hσ x
    exact hSup hσ x

theorem overgroupEvent_inter_eq_overgroupEvent_sup
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (_hGH : G ≤ H) (_hGJ : G ≤ J) :
    overgroupEvent (n := n) (G := G) H ∩
        overgroupEvent (n := n) (G := G) J =
      overgroupEvent (n := n) (G := G) (H ⊔ J) := by
  ext t
  rw [Set.mem_inter_iff, mem_overgroupEvent_iff, mem_overgroupEvent_iff, mem_overgroupEvent_iff]
  exact (isGMap_sup_iff (f := t.toFun)).symm

end PermGroupBoolean.Q2fpf

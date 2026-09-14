import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.MapClosure
import PermGroupBoolean.Q2fpf.CommonPunctureOrbitParametrization
import PermGroupBoolean.Q2fpf.MergedOvergroupEventNoncover
import PermGroupBoolean.Q2fpf.NonzeroFixedTargetCount

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- An element of an overgroup merges two distinct `G`-source orbit classes. -/
def SourceOrbitMerge
    (G H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ σ ∈ H, ∃ x : BoolSeq n, ¬ SameGOrbit G x (x.rightAct σ)


/-- Under absence of source-orbit merges, a concrete overgroup element sends
each source to another point in the same `G`-orbit. -/
theorem sameGOrbit_rightAct_of_not_sourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hNoMerge : ¬ SourceOrbitMerge G H)
    {σ : Equiv.Perm (Fin n)} (hσH : σ ∈ H)
    (x : BoolSeq n) :
    SameGOrbit G x (x.rightAct σ) := by
  by_contra hx
  exact hNoMerge ⟨σ, hσH, x, hx⟩

/-- A chosen `G`-transporter for an `H` element that does not merge source
orbits: `x^σ = x^τ`. -/
noncomputable def pointSourceOrbitTransporterOfNoMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hNoMerge : ¬ SourceOrbitMerge G H)
    {σ : Equiv.Perm (Fin n)} (hσH : σ ∈ H)
    (x : BoolSeq n) : G :=
  Classical.choose
    (sameGOrbit_rightAct_of_not_sourceOrbitMerge
      (n := n) hNoMerge hσH x)

theorem pointSourceOrbitTransporterOfNoMerge_spec
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hNoMerge : ¬ SourceOrbitMerge G H)
    {σ : Equiv.Perm (Fin n)} (hσH : σ ∈ H)
    (x : BoolSeq n) :
    x.rightAct
        ((pointSourceOrbitTransporterOfNoMerge
          (n := n) hNoMerge hσH x : G) : Equiv.Perm (Fin n)) =
      x.rightAct σ :=
  Classical.choose_spec
    (sameGOrbit_rightAct_of_not_sourceOrbitMerge
      (n := n) hNoMerge hσH x)

/-- The representative-level transporter requested by the orbitwise
parametrization: for the chosen representative `r_q`, `r_q^σ = r_q^τ`. -/
noncomputable def sourceOrbitRepresentativeTransporterOfNoMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hNoMerge : ¬ SourceOrbitMerge G H)
    {σ : Equiv.Perm (Fin n)} (hσH : σ ∈ H)
    (q : SourceOrbitQuotient (n := n) G) : G :=
  pointSourceOrbitTransporterOfNoMerge
    (n := n) hNoMerge hσH
    (sourceOrbitRepresentative (n := n) G q)

theorem sourceOrbitRepresentativeTransporterOfNoMerge_spec
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hNoMerge : ¬ SourceOrbitMerge G H)
    {σ : Equiv.Perm (Fin n)} (hσH : σ ∈ H)
    (q : SourceOrbitQuotient (n := n) G) :
    (sourceOrbitRepresentative (n := n) G q).rightAct
        ((sourceOrbitRepresentativeTransporterOfNoMerge
          (n := n) hNoMerge hσH q : G) : Equiv.Perm (Fin n)) =
      (sourceOrbitRepresentative (n := n) G q).rightAct σ :=
  pointSourceOrbitTransporterOfNoMerge_spec
    (n := n) hNoMerge hσH
    (sourceOrbitRepresentative (n := n) G q)

/-- The local compatibility imposed by an overgroup element on one
representative fibre.  It says the orbit label induced by the local fixed
target is `σ`-equivariant on that `G`-source orbit. -/
def LocalFactorInducedHCompatible
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (q : SourceOrbitQuotient (n := n) G)
    (a : LocalFactor (n := n) G q) : Prop :=
  ∀ x : BoolSeq n,
    SameGOrbit G (sourceOrbitRepresentative (n := n) G q) x →
      (sourceOrbitLabelOfFixedTarget a.toFixedTargets).label (x.rightAct σ) =
        ((sourceOrbitLabelOfFixedTarget a.toFixedTargets).label x).rightAct σ

/-- The compatible sub-fibre inside a local factor. -/
def HCompatibleLocalFactor
    (G H : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :=
  {a : LocalFactor (n := n) G q //
    ∀ σ ∈ H, LocalFactorInducedHCompatible G σ q a}

noncomputable instance hCompatibleLocalFactorFintype
    (G H : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    Fintype (HCompatibleLocalFactor (n := n) G H q) := by
  classical
  unfold HCompatibleLocalFactor
  exact Subtype.fintype _

/-- The compatible sub-fibre includes into the full local factor. -/
def HCompatibleLocalFactor.subtypeEmbedding
    (G H : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    HCompatibleLocalFactor (n := n) G H q ↪ LocalFactor (n := n) G q :=
  Function.Embedding.subtype _

theorem card_HCompatibleLocalFactor_le
    (G H : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    Fintype.card (HCompatibleLocalFactor (n := n) G H q) ≤
      Fintype.card (LocalFactor (n := n) G q) :=
  Fintype.card_le_of_embedding
    (HCompatibleLocalFactor.subtypeEmbedding (n := n) G H q)

theorem card_HCompatibleLocalFactor_lt_of_exists_incompatible
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {q : SourceOrbitQuotient (n := n) G}
    (hBad :
      ∃ a : LocalFactor (n := n) G q,
        ¬ ∀ σ ∈ H, LocalFactorInducedHCompatible G σ q a) :
    Fintype.card (HCompatibleLocalFactor (n := n) G H q) <
      Fintype.card (LocalFactor (n := n) G q) := by
  classical
  obtain ⟨a, ha⟩ := hBad
  unfold HCompatibleLocalFactor
  exact Fintype.card_subtype_lt (p := fun a : LocalFactor (n := n) G q =>
      ∀ σ ∈ H, LocalFactorInducedHCompatible G σ q a) (x := a) ha

/-- A local compatibility shrink witness: one full local factor does not lie
in the `H`-compatible sub-fibre. -/
def LocalCompatibilityShrink
    (G H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ q : SourceOrbitQuotient (n := n) G,
    ∃ a : LocalFactor (n := n) G q,
      ¬ ∀ σ ∈ H, LocalFactorInducedHCompatible G σ q a

/-- `LocalFactor G q` is exactly the nonzero fixed-target fibre over the chosen
representative of `q`. -/
noncomputable def localFactorEquivNonzeroFixedTargets
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    LocalFactor (n := n) G q ≃
      NonzeroFixedTargets G (sourceOrbitRepresentative (n := n) G q) where
  toFun := fun a => ⟨a.toFixedTargets, a.nonzero⟩
  invFun := fun a =>
    { target := a.1.1
      nonzero := a.2
      fixedByRepresentativeStabilizer := a.1.2 }
  left_inv := by
    intro a
    rfl
  right_inv := by
    intro a
    rfl

theorem card_localFactor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    Fintype.card (LocalFactor (n := n) G q) =
      2 ^
          Fintype.card
            (SourceStabilizerGroundOrbitQuotient G
              (sourceOrbitRepresentative (n := n) G q)) - 1 := by
  classical
  calc
    Fintype.card (LocalFactor (n := n) G q) =
        Fintype.card
          (NonzeroFixedTargets G
            (sourceOrbitRepresentative (n := n) G q)) := by
          exact Fintype.card_congr
            (localFactorEquivNonzeroFixedTargets (n := n) G q)
    _ =
        2 ^
            Fintype.card
              (SourceStabilizerGroundOrbitQuotient G
                (sourceOrbitRepresentative (n := n) G q)) - 1 := by
          exact card_nonzeroFixedTargets
            (n := n) G (sourceOrbitRepresentative (n := n) G q)

private theorem ne_zero_of_sameGOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y)
    (hx : x ≠ BoolSeq.zero) :
    y ≠ BoolSeq.zero := by
  rcases hxy with ⟨σ, hσ⟩
  intro hy
  apply hx
  exact (rightAct_eq_zero_iff x (σ : Equiv.Perm (Fin n))).1 (by
    rw [hσ, hy])

private theorem ne_one_of_sameGOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y)
    (hx : x ≠ BoolSeq.one) :
    y ≠ BoolSeq.one := by
  rcases hxy with ⟨σ, hσ⟩
  intro hy
  apply hx
  exact (rightAct_eq_one_iff x (σ : Equiv.Perm (Fin n))).1 (by
    rw [hσ, hy])

private noncomputable def selfLocalFactor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 :
      sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero) :
    LocalFactor (n := n) G q where
  target := sourceOrbitRepresentative (n := n) G q
  nonzero := h0
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    exact hσ.2

private noncomputable def oneLocalFactor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 :
      sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero) :
    LocalFactor (n := n) G q where
  target := BoolSeq.one
  nonzero := by
    letI : NeZero n := neZero_of_ne_zero_seq h0
    exact one_ne_zero (n := n)
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    simp [one_rightAct]

private noncomputable def complementLocalFactor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (_h0 :
      sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero)
    (h1 :
      sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.one) :
    LocalFactor (n := n) G q where
  target := (sourceOrbitRepresentative (n := n) G q).complement
  nonzero := complement_ne_zero h1
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    rw [← complement_rightAct, hσ.2]

theorem three_le_card_localFactor_of_nonendpoint
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G)
    (h0 :
      sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.zero)
    (h1 :
      sourceOrbitRepresentative (n := n) G q ≠ BoolSeq.one) :
    3 ≤ Fintype.card (LocalFactor (n := n) G q) := by
  classical
  let a := selfLocalFactor (n := n) G q h0
  let b := oneLocalFactor (n := n) G q h0
  let c := complementLocalFactor (n := n) G q h0 h1
  have hab : a ≠ b := by
    intro h
    apply h1
    exact congrArg LocalFactor.target h
  have hac : a ≠ c := by
    intro h
    exact complement_ne_source h0 ((congrArg LocalFactor.target h).symm)
  have hbc : b ≠ c := by
    intro h
    exact complement_ne_one h0 ((congrArg LocalFactor.target h).symm)
  have hcard : ({a, b, c} : Finset (LocalFactor (n := n) G q)).card = 3 := by
    simp [a, b, c, hab, hac, hbc]
  have hsubset :
      ({a, b, c} : Finset (LocalFactor (n := n) G q)) ⊆ Finset.univ := by
    simp
  have hle := Finset.card_le_card hsubset
  simpa [hcard] using hle

private noncomputable def restrictedLocalFactorFamily
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (t : NowhereZeroGMap H) :
    (q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q :=
  commonPunctureOrbitwiseParametrization (n := n) G
    (restrictNowhereZeroGMap (n := n) (G := G) (H := H) hGH t)

@[simp] private theorem restrictedLocalFactorFamily_target
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (t : NowhereZeroGMap H)
    (q : SourceOrbitQuotient (n := n) G) :
    (restrictedLocalFactorFamily (n := n) hGH t q).target =
      t (sourceOrbitRepresentative (n := n) G q) :=
  rfl

private theorem restrictedLocalFactorFamily_injective
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) :
    Function.Injective (restrictedLocalFactorFamily (n := n) hGH) := by
  intro t u h
  exact (restrictNowhereZeroGMap (n := n) (G := G) (H := H) hGH).injective <|
    (commonPunctureOrbitwiseParametrization (n := n) G).injective h

/-- Under absence of source-orbit merges, local compatibility is equivalent to
being fixed by the larger source stabilizer on the same representative. -/
noncomputable def hCompatibleLocalFactorEquivNonzeroFixedTargetsOfNoSourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H)
    (hNoMerge : ¬ SourceOrbitMerge G H)
    (q : SourceOrbitQuotient (n := n) G) :
    HCompatibleLocalFactor (n := n) G H q ≃
      NonzeroFixedTargets H (sourceOrbitRepresentative (n := n) G q) where
  toFun := fun a =>
    ⟨⟨a.1.target, by
        intro ρ hρ
        have hCompat :=
          a.2 ρ hρ.1 (sourceOrbitRepresentative (n := n) G q) ⟨1, by simp⟩
        simpa [sourceOrbitLabelOfFixedTarget_apply_self, hρ.2] using hCompat.symm⟩,
      a.1.nonzero⟩
  invFun := fun t =>
    let a : LocalFactor (n := n) G q :=
      { target := t.1.1
        nonzero := t.2
        fixedByRepresentativeStabilizer := by
          intro τ hτ
          exact t.1.2 τ ⟨hGH hτ.1, hτ.2⟩ }
    ⟨a, by
      intro σ hσH x hx
      have hxσ :
          SameGOrbit G (sourceOrbitRepresentative (n := n) G q) (x.rightAct σ) :=
        sameGOrbit_trans hx
          (sameGOrbit_rightAct_of_not_sourceOrbitMerge
            (n := n) hNoMerge hσH x)
      rcases hx with ⟨τ, hτ⟩
      rcases hxσ with ⟨τσ, hτσ⟩
      have hxH :
          x ∈ sourceOrbit H (sourceOrbitRepresentative (n := n) G q) := by
        exact ⟨⟨τ, hGH τ.property⟩, hτ.symm⟩
      have hEqH :=
        (sourceOrbitLabelOfFixedTarget t.1).equivariant σ hσH x hxH
      rw [sourceOrbitLabelOfFixedTarget_apply_of_witness
          (t := a.toFixedTargets) (σ := τσ) hτσ.symm,
        sourceOrbitLabelOfFixedTarget_apply_of_witness
          (t := a.toFixedTargets) (σ := τ) hτ.symm]
      have hEqH' := hEqH
      rw [sourceOrbitLabelOfFixedTarget_apply_of_witness
          (t := t.1) (σ := ⟨τσ, hGH τσ.property⟩) hτσ.symm,
        sourceOrbitLabelOfFixedTarget_apply_of_witness
          (t := t.1) (σ := ⟨τ, hGH τ.property⟩) hτ.symm] at hEqH'
      simpa using hEqH'⟩
  left_inv := by
    intro a
    apply Subtype.ext
    apply LocalFactor.ext
    rfl
  right_inv := by
    intro t
    apply Subtype.ext
    rfl

theorem card_HCompatibleLocalFactor_of_no_sourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H)
    (hNoMerge : ¬ SourceOrbitMerge G H)
    (q : SourceOrbitQuotient (n := n) G) :
    Fintype.card (HCompatibleLocalFactor (n := n) G H q) =
      2 ^
          Fintype.card
            (SourceStabilizerGroundOrbitQuotient H
              (sourceOrbitRepresentative (n := n) G q)) - 1 := by
  classical
  calc
    Fintype.card (HCompatibleLocalFactor (n := n) G H q) =
        Fintype.card
          (NonzeroFixedTargets H
            (sourceOrbitRepresentative (n := n) G q)) := by
          exact Fintype.card_congr
            (hCompatibleLocalFactorEquivNonzeroFixedTargetsOfNoSourceOrbitMerge
              (n := n) hGH hNoMerge q)
    _ =
        2 ^
            Fintype.card
              (SourceStabilizerGroundOrbitQuotient H
                (sourceOrbitRepresentative (n := n) G q)) - 1 := by
          exact card_nonzeroFixedTargets
            (n := n) H (sourceOrbitRepresentative (n := n) G q)

private theorem two_mul_pow_sub_one_le_of_lt
    {a b : ℕ}
    (h : 2 ^ a - 1 < 2 ^ b - 1) :
    2 * (2 ^ a - 1) ≤ 2 ^ b - 1 := by
  have hpow : 2 ^ a < 2 ^ b := by
    omega
  have hab : a < b := by
    by_contra hba
    have hle : b ≤ a := Nat.not_lt.mp hba
    have hpow' : 2 ^ b ≤ 2 ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hle
    exact (not_le_of_gt hpow) hpow'
  have hs : a + 1 ≤ b := Nat.succ_le_of_lt hab
  have hpow' : 2 ^ (a + 1) ≤ 2 ^ b :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hTwoMul :
      2 * (2 ^ a - 1) = 2 ^ (a + 1) - 2 := by
    rw [Nat.pow_succ]
    omega
  rw [hTwoMul]
  omega

private theorem two_mul_card_HCompatibleLocalFactor_le_card_LocalFactor_of_exists_incompatible
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H)
    (hNoMerge : ¬ SourceOrbitMerge G H)
    {q : SourceOrbitQuotient (n := n) G}
    (hBad :
      ∃ a : LocalFactor (n := n) G q,
        ¬ ∀ σ ∈ H, LocalFactorInducedHCompatible G σ q a) :
    2 * Fintype.card (HCompatibleLocalFactor (n := n) G H q) ≤
      Fintype.card (LocalFactor (n := n) G q) := by
  have hlt :=
    card_HCompatibleLocalFactor_lt_of_exists_incompatible
      (n := n) (G := G) (H := H) hBad
  rw [card_HCompatibleLocalFactor_of_no_sourceOrbitMerge
      (n := n) hGH hNoMerge q,
    card_localFactor (n := n) G q] at hlt ⊢
  exact two_mul_pow_sub_one_le_of_lt hlt

private theorem compatibleFamily_product_halfBound_of_localCompatibilityShrink
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H)
    (hNoMerge : ¬ SourceOrbitMerge G H)
    (hShrink : LocalCompatibilityShrink G H) :
    2 * (∏ q : SourceOrbitQuotient (n := n) G,
        Fintype.card (HCompatibleLocalFactor (n := n) G H q)) ≤
      ∏ q : SourceOrbitQuotient (n := n) G,
        Fintype.card (LocalFactor (n := n) G q) := by
  classical
  letI : Fintype (SourceOrbitQuotient (n := n) G) :=
    sourceOrbitQuotientFintype (n := n) G
  letI : DecidableEq (SourceOrbitQuotient (n := n) G) := Classical.decEq _
  rw [← Fintype.card_pi, ← Fintype.card_pi]
  obtain ⟨q0, a0, hbad⟩ := hShrink
  have hLocal :
      2 * Fintype.card (HCompatibleLocalFactor (n := n) G H q0) ≤
        Fintype.card (LocalFactor (n := n) G q0) :=
    two_mul_card_HCompatibleLocalFactor_le_card_LocalFactor_of_exists_incompatible
      (n := n) hGH hNoMerge ⟨a0, hbad⟩
  have hRest :
      Fintype.card
          ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
            HCompatibleLocalFactor (n := n) G H q.1) ≤
        Fintype.card
          ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
            LocalFactor (n := n) G q.1) := by
    exact Fintype.card_le_of_embedding
      { toFun := fun f q => (f q).1
        inj' := by
          intro f g hfg
          funext q
          apply Subtype.ext
          exact congrFun hfg q }
  have hCompatSplit :
      Fintype.card
          ((q : SourceOrbitQuotient (n := n) G) →
            HCompatibleLocalFactor (n := n) G H q) =
        Fintype.card (HCompatibleLocalFactor (n := n) G H q0) *
          Fintype.card
            ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
              HCompatibleLocalFactor (n := n) G H q.1) := by
    calc
      Fintype.card
          ((q : SourceOrbitQuotient (n := n) G) →
            HCompatibleLocalFactor (n := n) G H q)
          =
            Fintype.card
              (HCompatibleLocalFactor (n := n) G H q0 ×
                ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
                  HCompatibleLocalFactor (n := n) G H q.1)) := by
                exact Fintype.card_congr (Equiv.piSplitAt q0 _)
      _ =
          Fintype.card (HCompatibleLocalFactor (n := n) G H q0) *
            Fintype.card
              ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
                HCompatibleLocalFactor (n := n) G H q.1) := by
              exact Fintype.card_prod _ _
  have hFullSplit :
      Fintype.card
          ((q : SourceOrbitQuotient (n := n) G) →
            LocalFactor (n := n) G q) =
        Fintype.card (LocalFactor (n := n) G q0) *
          Fintype.card
            ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
              LocalFactor (n := n) G q.1) := by
    calc
      Fintype.card
          ((q : SourceOrbitQuotient (n := n) G) →
            LocalFactor (n := n) G q)
          =
            Fintype.card
              (LocalFactor (n := n) G q0 ×
                ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
                  LocalFactor (n := n) G q.1)) := by
                exact Fintype.card_congr (Equiv.piSplitAt q0 _)
      _ =
          Fintype.card (LocalFactor (n := n) G q0) *
            Fintype.card
              ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
                LocalFactor (n := n) G q.1) := by
              exact Fintype.card_prod _ _
  calc
    2 *
        Fintype.card
          ((q : SourceOrbitQuotient (n := n) G) →
            HCompatibleLocalFactor (n := n) G H q)
        =
          (2 * Fintype.card (HCompatibleLocalFactor (n := n) G H q0)) *
            Fintype.card
              ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
                HCompatibleLocalFactor (n := n) G H q.1) := by
              rw [hCompatSplit]
              simp [Nat.mul_assoc]
    _ ≤ Fintype.card (LocalFactor (n := n) G q0) *
          Fintype.card
            ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
              HCompatibleLocalFactor (n := n) G H q.1) := by
            exact Nat.mul_le_mul_right _ hLocal
    _ ≤ Fintype.card (LocalFactor (n := n) G q0) *
          Fintype.card
            ((q : {q : SourceOrbitQuotient (n := n) G // q ≠ q0}) →
              LocalFactor (n := n) G q.1) := by
            exact Nat.mul_le_mul_left _ hRest
    _ = Fintype.card
          ((q : SourceOrbitQuotient (n := n) G) →
            LocalFactor (n := n) G q) := by
          rw [hFullSplit]

private noncomputable def localFactorOfGMapAt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f)
    (q : SourceOrbitQuotient (n := n) G)
    (hne : f (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.zero) :
    LocalFactor (n := n) G q where
  target := f (sourceOrbitRepresentative (n := n) G q)
  nonzero := hne
  fixedByRepresentativeStabilizer := by
    intro τ hτ
    have hEq := hf τ hτ.1 (sourceOrbitRepresentative (n := n) G q)
    rw [hτ.2] at hEq
    exact hEq.symm

private theorem gMap_eq_sourceOrbitLabelOfFixedTarget_of_sameOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f)
    {q : SourceOrbitQuotient (n := n) G}
    (hne : f (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.zero)
    {x : BoolSeq n}
    (hx : SameGOrbit G (sourceOrbitRepresentative (n := n) G q) x) :
    f x =
      (sourceOrbitLabelOfFixedTarget
        (LocalFactor.toFixedTargets
          (localFactorOfGMapAt (n := n) hf q hne))).label x := by
  rcases hx with ⟨τ, hτ⟩
  rw [sourceOrbitLabelOfFixedTarget_apply_of_witness
    (t := LocalFactor.toFixedTargets
      (localFactorOfGMapAt (n := n) hf q hne))
    (σ := τ) hτ.symm]
  calc
    f x = f ((sourceOrbitRepresentative (n := n) G q).rightAct
        (τ : Equiv.Perm (Fin n))) := by rw [hτ]
    _ = (f (sourceOrbitRepresentative (n := n) G q)).rightAct
        (τ : Equiv.Perm (Fin n)) := hf τ τ.property _

private theorem gMap_zero_of_rep_zero_of_sameOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n} (hf : IsGMap G f)
    {q : SourceOrbitQuotient (n := n) G}
    (hzero : f (sourceOrbitRepresentative (n := n) G q) = BoolSeq.zero)
    {x : BoolSeq n}
    (hx : SameGOrbit G (sourceOrbitRepresentative (n := n) G q) x) :
    f x = BoolSeq.zero := by
  rcases hx with ⟨τ, hτ⟩
  calc
    f x = f ((sourceOrbitRepresentative (n := n) G q).rightAct
        (τ : Equiv.Perm (Fin n))) := by rw [hτ]
    _ = (f (sourceOrbitRepresentative (n := n) G q)).rightAct
        (τ : Equiv.Perm (Fin n)) := hf τ τ.property _
    _ = BoolSeq.zero := by
      rw [hzero]
      funext i
      simp [BoolSeq.zero, BoolSeq.rightAct]

private theorem restrictedLocalFactorFamily_eq_localFactorOfGMapAt
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (t : NowhereZeroGMap H)
    (q : SourceOrbitQuotient (n := n) G) :
    restrictedLocalFactorFamily (n := n) hGH t q =
      localFactorOfGMapAt
        (n := n)
        (f := t.toFun)
        (fun σ hσ => t.isGMap σ (hGH hσ))
        q
        (t.nowhereZero (sourceOrbitRepresentative (n := n) G q)) := by
  apply LocalFactor.ext
  rfl

private theorem restrictedLocalFactorFamily_apply_eq_label
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) (t : NowhereZeroGMap H)
    {q : SourceOrbitQuotient (n := n) G}
    {x : BoolSeq n}
    (hx : SameGOrbit G (sourceOrbitRepresentative (n := n) G q) x) :
    t x =
      (sourceOrbitLabelOfFixedTarget
        (restrictedLocalFactorFamily (n := n) hGH t q).toFixedTargets).label x := by
  have hLabel :=
    gMap_eq_sourceOrbitLabelOfFixedTarget_of_sameOrbit
      (n := n)
      (f := t.toFun)
      (hf := fun σ hσ => t.isGMap σ (hGH hσ))
      (q := q)
      (hne := t.nowhereZero (sourceOrbitRepresentative (n := n) G q))
      hx
  simpa [restrictedLocalFactorFamily_eq_localFactorOfGMapAt (n := n) hGH t q] using hLabel

private theorem restrictedLocalFactorFamily_isCompatible
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H)
    (hNoMerge : ¬ SourceOrbitMerge G H)
    (t : NowhereZeroGMap H)
    (q : SourceOrbitQuotient (n := n) G) :
    ∀ σ ∈ H,
      LocalFactorInducedHCompatible G σ q
        (restrictedLocalFactorFamily (n := n) hGH t q) := by
  intro σ hσH x hx
  have hxσ :
      SameGOrbit G (sourceOrbitRepresentative (n := n) G q) (x.rightAct σ) :=
    sameGOrbit_trans hx
      (sameGOrbit_rightAct_of_not_sourceOrbitMerge
        (n := n) hNoMerge hσH x)
  rw [← restrictedLocalFactorFamily_apply_eq_label (n := n) hGH t hxσ,
    ← restrictedLocalFactorFamily_apply_eq_label (n := n) hGH t hx]
  exact t.isGMap σ hσH x

/-- Under absence of source-orbit merges, the `H`-event embeds into the
product of the compatible local fibres over the `G`-orbits. -/
noncomputable def nowhereZeroGMapEmbeddingToCompatibleFamilyOfNoSourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H)
    (hNoMerge : ¬ SourceOrbitMerge G H) :
    NowhereZeroGMap H ↪
      ((q : SourceOrbitQuotient (n := n) G) →
        HCompatibleLocalFactor (n := n) G H q) where
  toFun := fun t q =>
    ⟨restrictedLocalFactorFamily (n := n) hGH t q,
      restrictedLocalFactorFamily_isCompatible
        (n := n) hGH hNoMerge t q⟩
  inj' := by
    intro t u h
    apply restrictedLocalFactorFamily_injective (n := n) hGH
    funext q
    exact congrArg Subtype.val (congrFun h q)

/-- If every local factor is compatible with every element of `H`, and `H`
does not merge `G`-source orbits, then every `H` element lies in the
map-closure of `G`. -/
theorem le_mapClosure_of_forall_localFactorInducedHCompatible
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hNoMerge : ¬ SourceOrbitMerge G H)
    (hCompat :
      ∀ q : SourceOrbitQuotient (n := n) G,
        ∀ a : LocalFactor (n := n) G q,
          ∀ σ ∈ H, LocalFactorInducedHCompatible G σ q a) :
    H ≤ mapClosure G := by
  intro σ hσH
  rw [mem_mapClosure_iff]
  intro f hf x
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  have hx : SameGOrbit G (sourceOrbitRepresentative (n := n) G q) x := by
    simpa [q] using sameGOrbit_sourceOrbitRepresentative (n := n) G x
  have hxσ : SameGOrbit G (sourceOrbitRepresentative (n := n) G q) (x.rightAct σ) :=
    sameGOrbit_trans hx
      (sameGOrbit_rightAct_of_not_sourceOrbitMerge (n := n) hNoMerge hσH x)
  by_cases hzero : f (sourceOrbitRepresentative (n := n) G q) = BoolSeq.zero
  · have hxZero := gMap_zero_of_rep_zero_of_sameOrbit
      (n := n) hf hzero hx
    have hxσZero := gMap_zero_of_rep_zero_of_sameOrbit
      (n := n) hf hzero hxσ
    rw [hxσZero, hxZero]
    funext i
    simp [BoolSeq.zero, BoolSeq.rightAct]
  · let a : LocalFactor (n := n) G q :=
      { target := f (sourceOrbitRepresentative (n := n) G q)
        nonzero := hzero
        fixedByRepresentativeStabilizer := by
          intro τ hτ
          have hEq := hf τ hτ.1 (sourceOrbitRepresentative (n := n) G q)
          rw [hτ.2] at hEq
          exact hEq.symm }
    have hxLabel := gMap_eq_sourceOrbitLabelOfFixedTarget_of_sameOrbit
      (n := n) hf hzero hx
    have hxσLabel := gMap_eq_sourceOrbitLabelOfFixedTarget_of_sameOrbit
      (n := n) hf hzero hxσ
    have hLocal := hCompat q a σ hσH x hx
    rw [hxσLabel, hxLabel]
    exact hLocal

/-- Contrapositive form: if `H` is not contained in `mapClosure G` and there
is no source-orbit merge, some local factor fails the induced `H`
compatibility. -/
theorem exists_localCompatibilityShrink_of_not_le_mapClosure
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hNoMerge : ¬ SourceOrbitMerge G H)
    (hNotLe : ¬ H ≤ mapClosure G) :
    LocalCompatibilityShrink G H := by
  by_contra hNoShrink
  apply hNotLe
  apply le_mapClosure_of_forall_localFactorInducedHCompatible
    (n := n) hNoMerge
  intro q a σ hσH
  by_contra hbad
  exact hNoShrink ⟨q, a, by
    intro hall
    exact hbad (hall σ hσH)⟩

theorem localCompatibilityShrink_of_mapClosure_eq_of_proper_of_no_sourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hProper : G < H)
    (hNoMerge : ¬ SourceOrbitMerge G H) :
    LocalCompatibilityShrink G H := by
  apply exists_localCompatibilityShrink_of_not_le_mapClosure (n := n) hNoMerge
  intro hLe
  exact hProper.2 (by
    intro σ hσH
    rw [← hClosure]
    exact hLe hσH)

/-- Product-cardinality conditional: it is enough to inject the `H` event into
the product of compatible local sub-fibres and prove a product loss there. -/
theorem eventHalfBound_of_card_le_compatible_product_of_product_loss
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hProper : G < H)
    (hCardH :
      Fintype.card (NowhereZeroGMap H) ≤
        ∏ q : SourceOrbitQuotient (n := n) G,
          Fintype.card (HCompatibleLocalFactor (n := n) G H q))
    (hProductLoss :
      2 * (∏ q : SourceOrbitQuotient (n := n) G,
          Fintype.card (HCompatibleLocalFactor (n := n) G H q)) ≤
        ∏ q : SourceOrbitQuotient (n := n) G,
          Fintype.card (LocalFactor (n := n) G q)) :
    EventHalfBound G H := by
  refine ⟨hProper, ?_⟩
  rw [card_nowhereZeroGMap (n := n) G]
  exact (Nat.mul_le_mul_left 2 hCardH).trans hProductLoss

theorem eventHalfBound_of_mapClosure_eq_of_proper_of_no_sourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hProper : G < H)
    (hNoMerge : ¬ SourceOrbitMerge G H) :
    EventHalfBound G H := by
  classical
  letI : Fintype (SourceOrbitQuotient (n := n) G) :=
    sourceOrbitQuotientFintype (n := n) G
  have hGH : G ≤ H := hProper.le
  have hShrink :
      LocalCompatibilityShrink G H :=
    localCompatibilityShrink_of_mapClosure_eq_of_proper_of_no_sourceOrbitMerge
      (n := n) hClosure hProper hNoMerge
  have hCardH :
      Fintype.card (NowhereZeroGMap H) ≤
        ∏ q : SourceOrbitQuotient (n := n) G,
          Fintype.card (HCompatibleLocalFactor (n := n) G H q) := by
    calc
      Fintype.card (NowhereZeroGMap H) ≤
          Fintype.card
            ((q : SourceOrbitQuotient (n := n) G) →
              HCompatibleLocalFactor (n := n) G H q) := by
            exact Fintype.card_le_of_embedding
              (nowhereZeroGMapEmbeddingToCompatibleFamilyOfNoSourceOrbitMerge
                (n := n) hGH hNoMerge)
      _ =
          ∏ q : SourceOrbitQuotient (n := n) G,
            Fintype.card (HCompatibleLocalFactor (n := n) G H q) := by
              exact Fintype.card_pi
  have hProductLoss :
      2 * (∏ q : SourceOrbitQuotient (n := n) G,
          Fintype.card (HCompatibleLocalFactor (n := n) G H q)) ≤
        ∏ q : SourceOrbitQuotient (n := n) G,
          Fintype.card (LocalFactor (n := n) G q) := by
    exact compatibleFamily_product_halfBound_of_localCompatibilityShrink
      (n := n) hGH hNoMerge hShrink
  exact eventHalfBound_of_card_le_compatible_product_of_product_loss
    (n := n) hProper hCardH hProductLoss

private theorem exists_sourceOrbitRepresentative_transporters
    {G : Subgroup (Equiv.Perm (Fin n))}
    (σ : Equiv.Perm (Fin n))
    (x : BoolSeq n) :
    ∃ τ₁ τ₂ : G,
      x = (sourceOrbitRepresentative
            (n := n) G (⟦x⟧ : SourceOrbitQuotient (n := n) G)).rightAct
          (τ₁ : Equiv.Perm (Fin n)) ∧
      sourceOrbitRepresentative
          (n := n) G (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
        (x.rightAct σ).rightAct (τ₂ : Equiv.Perm (Fin n)) := by
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ₁, hτ₁⟩
  rcases sameGOrbit_symm
      (sameGOrbit_sourceOrbitRepresentative (n := n) G (x.rightAct σ)) with
    ⟨τ₂, hτ₂⟩
  exact ⟨τ₁, τ₂, hτ₁.symm, hτ₂.symm⟩

private theorem restrictedLocalFactorFamily_target_eq_merge_formula
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H)
    {σ : Equiv.Perm (Fin n)} (hσH : σ ∈ H)
    (x : BoolSeq n) (t : NowhereZeroGMap H)
    {τ₁ τ₂ : G}
    (hτ₁ :
      x =
        (sourceOrbitRepresentative
          (n := n) G (⟦x⟧ : SourceOrbitQuotient (n := n) G)).rightAct
          (τ₁ : Equiv.Perm (Fin n)))
    (hτ₂ :
      sourceOrbitRepresentative
          (n := n) G (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
        (x.rightAct σ).rightAct (τ₂ : Equiv.Perm (Fin n))) :
    (restrictedLocalFactorFamily
        (n := n) hGH t (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G)).target =
      ((((restrictedLocalFactorFamily
          (n := n) hGH t (⟦x⟧ : SourceOrbitQuotient (n := n) G)).target).rightAct
          (τ₁ : Equiv.Perm (Fin n))).rightAct σ).rightAct
        (τ₂ : Equiv.Perm (Fin n)) := by
  have hxVal :
      t x =
        (restrictedLocalFactorFamily
          (n := n) hGH t (⟦x⟧ : SourceOrbitQuotient (n := n) G)).target.rightAct
          (τ₁ : Equiv.Perm (Fin n)) := by
    have hxSame :
        SameGOrbit G
          (sourceOrbitRepresentative
            (n := n) G (⟦x⟧ : SourceOrbitQuotient (n := n) G)) x :=
      ⟨τ₁, hτ₁.symm⟩
    have hxLabel :=
      restrictedLocalFactorFamily_apply_eq_label
        (n := n) hGH t hxSame
    rw [sourceOrbitLabelOfFixedTarget_apply_of_witness
        (t := (restrictedLocalFactorFamily
          (n := n) hGH t (⟦x⟧ : SourceOrbitQuotient (n := n) G)).toFixedTargets)
        (σ := τ₁) hτ₁] at hxLabel
    exact hxLabel
  calc
    (restrictedLocalFactorFamily
        (n := n) hGH t (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G)).target
        =
          t
            (sourceOrbitRepresentative
              (n := n) G (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G)) := by
            rw [restrictedLocalFactorFamily_target]
    _ = t ((x.rightAct σ).rightAct (τ₂ : Equiv.Perm (Fin n))) := by
          rw [hτ₂]
    _ = (t (x.rightAct σ)).rightAct (τ₂ : Equiv.Perm (Fin n)) := by
          exact (restrictNowhereZeroGMap (n := n) (G := G) (H := H) hGH t).isGMap
            τ₂ τ₂.property _
    _ = ((t x).rightAct σ).rightAct (τ₂ : Equiv.Perm (Fin n)) := by
          rw [t.isGMap σ hσH x]
    _ =
        ((((restrictedLocalFactorFamily
          (n := n) hGH t (⟦x⟧ : SourceOrbitQuotient (n := n) G)).target).rightAct
          (τ₁ : Equiv.Perm (Fin n))).rightAct σ).rightAct
          (τ₂ : Equiv.Perm (Fin n)) := by
            rw [hxVal]
    _ =
        ((((restrictedLocalFactorFamily
          (n := n) hGH t (⟦x⟧ : SourceOrbitQuotient (n := n) G)).target).rightAct
          (τ₁ : Equiv.Perm (Fin n))).rightAct σ).rightAct
          (τ₂ : Equiv.Perm (Fin n)) := rfl

/-- When `H` merges two distinct `G`-source orbits, one `G`-orbit local factor
is forced by another; dropping the forced orbit coordinate gives an embedding
of the `H`-event into a smaller product. -/
noncomputable def nowhereZeroGMapEmbeddingToDroppedFamilyOfSourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H)
    {σ : Equiv.Perm (Fin n)} (hσH : σ ∈ H)
    (x : BoolSeq n)
    (hxMerge : ¬ SameGOrbit G x (x.rightAct σ)) :
    NowhereZeroGMap H ↪
      ((q : {q : SourceOrbitQuotient (n := n) G //
          q ≠ (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G)}) →
        LocalFactor (n := n) G q.1) where
  toFun := fun t q => restrictedLocalFactorFamily (n := n) hGH t q.1
  inj' := by
    intro t u h
    let q1 : SourceOrbitQuotient (n := n) G := ⟦x⟧
    let q2 : SourceOrbitQuotient (n := n) G := ⟦x.rightAct σ⟧
    have hq12 : q1 ≠ q2 := by
      intro hq
      apply hxMerge
      exact Quotient.exact hq
    have hq1 :
        restrictedLocalFactorFamily (n := n) hGH t q1 =
          restrictedLocalFactorFamily (n := n) hGH u q1 := by
      exact congrFun h ⟨q1, hq12⟩
    obtain ⟨τ₁, τ₂, hτ₁, hτ₂⟩ :=
      exists_sourceOrbitRepresentative_transporters
        (n := n) (G := G) σ x
    apply restrictedLocalFactorFamily_injective (n := n) hGH
    funext q
    by_cases hq : q = q2
    · subst hq
      apply LocalFactor.ext
      have hq1Target :
          (restrictedLocalFactorFamily (n := n) hGH t q1).target =
            (restrictedLocalFactorFamily (n := n) hGH u q1).target :=
        congrArg LocalFactor.target hq1
      calc
        (restrictedLocalFactorFamily (n := n) hGH t q2).target =
            ((((restrictedLocalFactorFamily
              (n := n) hGH t q1).target).rightAct
              (τ₁ : Equiv.Perm (Fin n))).rightAct σ).rightAct
              (τ₂ : Equiv.Perm (Fin n)) := by
                exact restrictedLocalFactorFamily_target_eq_merge_formula
                  (n := n) hGH hσH x t hτ₁ hτ₂
        _ =
            ((((restrictedLocalFactorFamily
              (n := n) hGH u q1).target).rightAct
              (τ₁ : Equiv.Perm (Fin n))).rightAct σ).rightAct
              (τ₂ : Equiv.Perm (Fin n)) := by
                simpa using congrArg
                  (fun y : BoolSeq n =>
                    (((y.rightAct (τ₁ : Equiv.Perm (Fin n))).rightAct σ).rightAct
                      (τ₂ : Equiv.Perm (Fin n)))) hq1Target
        _ = (restrictedLocalFactorFamily (n := n) hGH u q2).target := by
              symm
              exact restrictedLocalFactorFamily_target_eq_merge_formula
                (n := n) hGH hσH x u hτ₁ hτ₂
    · exact congrFun h ⟨q, hq⟩

theorem eventThirdBound_of_sourceOrbitMerge_of_proper
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hProper : G < H)
    (hMerge : SourceOrbitMerge G H) :
    EventThirdBound G H := by
  classical
  letI : Fintype (SourceOrbitQuotient (n := n) G) :=
    sourceOrbitQuotientFintype (n := n) G
  letI : DecidableEq (SourceOrbitQuotient (n := n) G) := Classical.decEq _
  obtain ⟨σ, hσH, x, hxMerge⟩ := hMerge
  let q2 : SourceOrbitQuotient (n := n) G := ⟦x.rightAct σ⟧
  let dropFam :=
    (q : {q : SourceOrbitQuotient (n := n) G // q ≠ q2}) →
      LocalFactor (n := n) G q.1
  have hCardH :
      Fintype.card (NowhereZeroGMap H) ≤ Fintype.card dropFam := by
    exact Fintype.card_le_of_embedding
      (nowhereZeroGMapEmbeddingToDroppedFamilyOfSourceOrbitMerge
        (n := n) hProper.le hσH x hxMerge)
  have hSplit :
      Fintype.card
          ((q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q) =
        Fintype.card (LocalFactor (n := n) G q2) *
          Fintype.card dropFam := by
    calc
      Fintype.card
          ((q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q) =
            Fintype.card (LocalFactor (n := n) G q2 × dropFam) := by
              exact Fintype.card_congr (Equiv.piSplitAt q2 _)
      _ = Fintype.card (LocalFactor (n := n) G q2) *
            Fintype.card dropFam := by
              exact Fintype.card_prod _ _
  have hxZero : x.rightAct σ ≠ BoolSeq.zero := by
    intro hx0
    apply hxMerge
    have hx : x = BoolSeq.zero :=
      (rightAct_eq_zero_iff x σ).1 hx0
    subst hx
    exact ⟨1, by simp [zero_rightAct]⟩
  have hxOne : x.rightAct σ ≠ BoolSeq.one := by
    intro hx1
    apply hxMerge
    have hx : x = BoolSeq.one :=
      (rightAct_eq_one_iff x σ).1 hx1
    subst hx
    exact ⟨1, by simp [one_rightAct]⟩
  have hRep2Zero :
      sourceOrbitRepresentative (n := n) G q2 ≠ BoolSeq.zero := by
    exact ne_zero_of_sameGOrbit
      (sameGOrbit_symm
        (sameGOrbit_sourceOrbitRepresentative
          (n := n) G (x.rightAct σ)))
      hxZero
  have hRep2One :
      sourceOrbitRepresentative (n := n) G q2 ≠ BoolSeq.one := by
    exact ne_one_of_sameGOrbit
      (sameGOrbit_symm
        (sameGOrbit_sourceOrbitRepresentative
          (n := n) G (x.rightAct σ)))
      hxOne
  have hThree :
      3 ≤ Fintype.card (LocalFactor (n := n) G q2) :=
    three_le_card_localFactor_of_nonendpoint
      (n := n) G q2 hRep2Zero hRep2One
  refine ⟨hProper, ?_⟩
  calc
    3 * Fintype.card (NowhereZeroGMap H) ≤ 3 * Fintype.card dropFam := by
      exact Nat.mul_le_mul_left 3 hCardH
    _ ≤ Fintype.card (LocalFactor (n := n) G q2) * Fintype.card dropFam := by
      exact Nat.mul_le_mul_right _ hThree
    _ = Fintype.card
          ((q : SourceOrbitQuotient (n := n) G) →
            LocalFactor (n := n) G q) := by
          rw [hSplit]
    _ = Fintype.card (NowhereZeroGMap G) := by
          rw [card_nowhereZeroGMap (n := n) G, Fintype.card_pi]

theorem EventThirdBound.toEventHalfBound
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (h : EventThirdBound (n := n) G H) :
    EventHalfBound G H := by
  refine ⟨h.proper, ?_⟩
  have hStep :
      2 * Fintype.card (NowhereZeroGMap H) ≤
        3 * Fintype.card (NowhereZeroGMap H) := by
    omega
  exact hStep.trans h.bound

theorem eventHalfBound_of_mapClosure_eq_of_proper
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hProper : G < H) :
    EventHalfBound G H := by
  by_cases hMerge : SourceOrbitMerge G H
  · exact
      (eventThirdBound_of_sourceOrbitMerge_of_proper
        (n := n) hProper hMerge).toEventHalfBound
  · exact
      eventHalfBound_of_mapClosure_eq_of_proper_of_no_sourceOrbitMerge
        (n := n) hClosure hProper hMerge

/-- Product-cardinality conditional: it is enough to inject the `H` event into
the product of compatible local sub-fibres and prove a product loss there. -/
structure OvergroupPunctureLoss
    (G H : Subgroup (Equiv.Perm (Fin n))) : Prop where
  proper : G < H
  loss : SourceOrbitMerge G H ∨ LocalCompatibilityShrink G H

/-- A proper overgroup of a collapsed map-closure necessarily has either a
source-orbit merge or an orbitwise local map failure. -/
theorem overgroupPunctureLoss_of_mapClosure_eq
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hProper : G < H) :
    OvergroupPunctureLoss G H := by
  refine ⟨hProper, ?_⟩
  have hnot :
      ¬ ∀ σ : Equiv.Perm (Fin n), σ ∈ H → σ ∈ G := by
    intro hall
    apply hProper.2
    intro σ hσ
    exact hall σ hσ
  push_neg at hnot
  obtain ⟨σ, hσH, hσG⟩ := hnot
  have hσClosure : σ ∉ mapClosure G := by
    intro hσ
    apply hσG
    rw [← hClosure]
    exact hσ
  by_cases hMerge : SourceOrbitMerge G H
  · exact Or.inl hMerge
  · right
    apply exists_localCompatibilityShrink_of_not_le_mapClosure
    · exact hMerge
    · intro hLe
      exact hσClosure (hLe hσH)

theorem fpfRepresentable_of_pair_minimalProperOvergroups_mapClosure_eq
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    [NeZero n] :
    BooleanQ2.FPFRepresentable G := by
  have hHmem : H ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    simp
  have hJmem : J ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    simp
  have hHproper : G < H :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).1 hHmem |>.1
  have hJproper : G < J :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := J)).1 hJmem |>.1
  exact fpfRepresentable_of_pair_minimalProperOvergroups_eventHalfBound
    (n := n) (G := G) (H := H) (J := J)
    hEnum
    (eventHalfBound_of_mapClosure_eq_of_proper
      (n := n) hClosure hHproper)
    (eventHalfBound_of_mapClosure_eq_of_proper
      (n := n) hClosure hJproper)
    (by
      refine ⟨{
          toFun := fun _ => BoolSeq.one
          isGMap := IsGMap.const_isGMap (H ⊔ J) BoolSeq.one (by
            intro σ hσ
            simp)
          nowhereZero := by
            intro A
            exact one_ne_zero (n := n) }⟩)

end PermGroupBoolean.Q2fpf

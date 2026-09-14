import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4RankDistribution

/-!
# Pair recognition for actual rank-distribution profiles

The permutations below are built on the actual partition
`Fin n ≃ Σ C : MinimalBlockIndex, C`.  Thus they are genuine permutations of
`Fin n`, not permutations of a replacement action.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n d : Nat}

/-- A permutation carrying one ordered pair of distinct points to another. -/
noncomputable def dGe4OrderedPairPerm {α : Type} [DecidableEq α]
    (a b c e : α) : Equiv.Perm α :=
  (Equiv.swap a c).trans (Equiv.swap ((Equiv.swap a c) b) e)

@[simp] theorem dGe4OrderedPairPerm_apply_left {α : Type} [DecidableEq α]
    (a b c e : α) (hab : a ≠ b) (hce : c ≠ e) :
    dGe4OrderedPairPerm a b c e a = c := by
  have hbc : (Equiv.swap a c) b ≠ c := by
    intro h
    have heq := (Equiv.swap a c).injective
      (h.trans (Equiv.swap_apply_left a c).symm)
    exact hab heq.symm
  rw [dGe4OrderedPairPerm, Equiv.trans_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hbc.symm hce

@[simp] theorem dGe4OrderedPairPerm_apply_right {α : Type} [DecidableEq α]
    (a b c e : α) :
    dGe4OrderedPairPerm a b c e b = e := by
  simp [dGe4OrderedPairPerm]

/-- A canonical equivalence between any two actual blocks. -/
noncomputable def dGe4BlockEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (C D : MinimalBlockIndex G himp) : C.1 ≃ D.1 :=
  (dGe4EndpointEquiv G himp hd C).trans
    (dGe4EndpointEquiv G himp hd D).symm

/-- Adjust an equivalence to carry one prescribed point to another. -/
noncomputable def dGe4EquivMapOne {α β : Type} [DecidableEq β]
    (e : α ≃ β) (a : α) (b : β) : α ≃ β :=
  e.trans (Equiv.swap (e a) b)

@[simp] theorem dGe4EquivMapOne_apply {α β : Type} [DecidableEq β]
    (e : α ≃ β) (a : α) (b : β) : dGe4EquivMapOne e a b a = b := by
  simp [dGe4EquivMapOne]

/-- Adjust an equivalence to carry an ordered distinct pair to another. -/
noncomputable def dGe4EquivMapTwo {α β : Type} [DecidableEq β]
    (e : α ≃ β) (a₁ a₂ : α) (b₁ b₂ : β) : α ≃ β :=
  e.trans (dGe4OrderedPairPerm (e a₁) (e a₂) b₁ b₂)

@[simp] theorem dGe4EquivMapTwo_apply_left {α β : Type} [DecidableEq β]
    (e : α ≃ β) (a₁ a₂ : α) (b₁ b₂ : β)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    dGe4EquivMapTwo e a₁ a₂ b₁ b₂ a₁ = b₁ := by
  simp [dGe4EquivMapTwo, ha, hb]

@[simp] theorem dGe4EquivMapTwo_apply_right {α β : Type} [DecidableEq β]
    (e : α ≃ β) (a₁ a₂ : α) (b₁ b₂ : β) :
    dGe4EquivMapTwo e a₁ a₂ b₁ b₂ a₂ = b₂ := by
  simp [dGe4EquivMapTwo]

/-- Conjugate a block permutation and fibre equivalences back to the original
coordinate set. -/
noncomputable def dGe4SigmaPerm
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (e : Equiv.Perm (MinimalBlockIndex G himp))
    (F : ∀ C : MinimalBlockIndex G himp, C.1 ≃ (e C).1) :
    Equiv.Perm (Fin n) :=
  (finEquivSigmaMinimalBlock G himp).trans
    ((Equiv.sigmaCongr e F).trans (finEquivSigmaMinimalBlock G himp).symm)

@[simp] theorem minimalBlockOf_dGe4SigmaPerm
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (e : Equiv.Perm (MinimalBlockIndex G himp))
    (F : ∀ C : MinimalBlockIndex G himp, C.1 ≃ (e C).1)
    (p : Fin n) :
    minimalBlockOf G himp (dGe4SigmaPerm G himp e F p) =
      e (minimalBlockOf G himp p) := by
  apply minimalBlockOf_eq_of_mem G himp _ (e (minimalBlockOf G himp p))
  let z : Σ C : MinimalBlockIndex G himp, C.1 :=
    (Equiv.sigmaCongr e F) (finEquivSigmaMinimalBlock G himp p)
  change ((finEquivSigmaMinimalBlock G himp).symm z : Fin n) ∈ _
  change z.2.1 ∈ _
  exact z.2.2

/-- Every sigma permutation above belongs to the full actual block-system
stabilizer. -/
theorem dGe4SigmaPerm_mem_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (e : Equiv.Perm (MinimalBlockIndex G himp))
    (F : ∀ C : MinimalBlockIndex G himp, C.1 ≃ (e C).1) :
    dGe4SigmaPerm G himp e F ∈ blockSystemStabilizer G himp := by
  apply mem_blockSystemStabilizer_of_preserves_sameMinimalBlock_dGe4
    G himp hd hd4
  intro p q
  rw [sameMinimalBlock_iff_minimalBlockOf_eq_dGe4,
    sameMinimalBlock_iff_minimalBlockOf_eq_dGe4]
  simp

/-- The actual ground set, numbered by its actual block and a `Fin d` endpoint. -/
noncomputable def dGe4FinSigmaEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) :
    Fin n ≃ (Σ _C : MinimalBlockIndex G himp, Fin d) :=
  (finEquivSigmaMinimalBlock G himp).trans
    (Equiv.sigmaCongrRight fun C => dGe4EndpointEquiv G himp hd C)

@[simp] theorem dGe4FinSigmaEquiv_fst
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (p : Fin n) :
    (dGe4FinSigmaEquiv G himp hd p).1 = minimalBlockOf G himp p := rfl

@[simp] theorem dGe4FinSigmaEquiv_snd
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (p : Fin n) :
    (dGe4FinSigmaEquiv G himp hd p).2 =
      dGe4EndpointEquiv G himp hd (minimalBlockOf G himp p)
        ⟨p, mem_minimalBlockOf G himp p⟩ := rfl

noncomputable def dGe4FinSigmaPerm
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (e : Equiv.Perm (MinimalBlockIndex G himp))
    (f : MinimalBlockIndex G himp → Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin n) :=
  (dGe4FinSigmaEquiv G himp hd).trans
    ((Equiv.sigmaCongr e f).trans (dGe4FinSigmaEquiv G himp hd).symm)

@[simp] theorem minimalBlockOf_dGe4FinSigmaPerm
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (e : Equiv.Perm (MinimalBlockIndex G himp))
    (f : MinimalBlockIndex G himp → Equiv.Perm (Fin d)) (p : Fin n) :
    minimalBlockOf G himp (dGe4FinSigmaPerm G himp hd e f p) =
      e (minimalBlockOf G himp p) := by
  apply minimalBlockOf_eq_of_mem G himp _ (e (minimalBlockOf G himp p))
  let z : Σ _C : MinimalBlockIndex G himp, Fin d :=
    (Equiv.sigmaCongr e f) (dGe4FinSigmaEquiv G himp hd p)
  change ((dGe4FinSigmaEquiv G himp hd).symm z : Fin n) ∈ _
  change ((dGe4EndpointEquiv G himp hd z.1).symm z.2).1 ∈ _
  exact ((dGe4EndpointEquiv G himp hd z.1).symm z.2).2

theorem dGe4FinSigmaPerm_mem_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (e : Equiv.Perm (MinimalBlockIndex G himp))
    (f : MinimalBlockIndex G himp → Equiv.Perm (Fin d)) :
    dGe4FinSigmaPerm G himp hd e f ∈ blockSystemStabilizer G himp := by
  apply mem_blockSystemStabilizer_of_preserves_sameMinimalBlock_dGe4
    G himp hd hd4
  intro p q
  rw [sameMinimalBlock_iff_minimalBlockOf_eq_dGe4,
    sameMinimalBlock_iff_minimalBlockOf_eq_dGe4]
  simp

/-- The full block-system stabilizer is transitive on ordered distinct pairs in
one actual block. -/
theorem blockSystemStabilizer_transitive_same_orderedPairs
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (p q r t : Fin n) (hpq : p ≠ q) (hrt : r ≠ t)
    (hpqs : minimalBlockOf G himp p = minimalBlockOf G himp q)
    (hrts : minimalBlockOf G himp r = minimalBlockOf G himp t) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ blockSystemStabilizer G himp ∧
      σ p = r ∧ σ q = t := by
  classical
  let Cp := minimalBlockOf G himp p
  let Cr := minimalBlockOf G himp r
  let eB : Equiv.Perm (MinimalBlockIndex G himp) := Equiv.swap Cp Cr
  let vp := dGe4EndpointEquiv G himp hd Cp ⟨p, mem_minimalBlockOf G himp p⟩
  let vq := dGe4EndpointEquiv G himp hd (minimalBlockOf G himp q)
    ⟨q, mem_minimalBlockOf G himp q⟩
  let vr := dGe4EndpointEquiv G himp hd Cr ⟨r, mem_minimalBlockOf G himp r⟩
  let vt := dGe4EndpointEquiv G himp hd (minimalBlockOf G himp t)
    ⟨t, mem_minimalBlockOf G himp t⟩
  let f : MinimalBlockIndex G himp → Equiv.Perm (Fin d) := fun C =>
    if C = Cp then dGe4OrderedPairPerm vp vq vr vt else 1
  let σ := dGe4FinSigmaPerm G himp hd eB f
  have hvpq : vp ≠ vq := by
    intro h
    apply hpq
    apply (dGe4FinSigmaEquiv G himp hd).injective
    apply Sigma.ext hpqs
    exact heq_of_eq h
  have hvrt : vr ≠ vt := by
    intro h
    apply hrt
    apply (dGe4FinSigmaEquiv G himp hd).injective
    apply Sigma.ext hrts
    exact heq_of_eq h
  refine ⟨σ, dGe4FinSigmaPerm_mem_blockSystemStabilizer
    G himp hd hd4 eB f, ?_, ?_⟩
  · apply (dGe4FinSigmaEquiv G himp hd).injective
    dsimp [σ, dGe4FinSigmaPerm]
    rw [Equiv.apply_symm_apply]
    apply Sigma.ext
    · change eB Cp = Cr
      simp [eB]
    · apply heq_of_eq
      change f Cp vp = vr
      simp [f, hvpq, hvrt]
  · apply (dGe4FinSigmaEquiv G himp hd).injective
    dsimp [σ, dGe4FinSigmaPerm]
    rw [Equiv.apply_symm_apply]
    apply Sigma.ext
    · change eB (minimalBlockOf G himp q) = minimalBlockOf G himp t
      rw [← hpqs, ← hrts]
      change eB Cp = Cr
      simp [eB]
    · apply heq_of_eq
      change f (minimalBlockOf G himp q) vq = vt
      rw [← hpqs]
      change f Cp vq = vt
      simp [f]

/-- The full block-system stabilizer is transitive on ordered pairs lying in two
different actual blocks. -/
theorem blockSystemStabilizer_transitive_different_orderedPairs
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (p q r t : Fin n)
    (hpqd : minimalBlockOf G himp p ≠ minimalBlockOf G himp q)
    (hrtd : minimalBlockOf G himp r ≠ minimalBlockOf G himp t) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ blockSystemStabilizer G himp ∧
      σ p = r ∧ σ q = t := by
  classical
  let Cp := minimalBlockOf G himp p
  let Cq := minimalBlockOf G himp q
  let Cr := minimalBlockOf G himp r
  let Ct := minimalBlockOf G himp t
  let eB : Equiv.Perm (MinimalBlockIndex G himp) :=
    dGe4OrderedPairPerm Cp Cq Cr Ct
  let vp := dGe4EndpointEquiv G himp hd Cp ⟨p, mem_minimalBlockOf G himp p⟩
  let vq := dGe4EndpointEquiv G himp hd Cq ⟨q, mem_minimalBlockOf G himp q⟩
  let vr := dGe4EndpointEquiv G himp hd Cr ⟨r, mem_minimalBlockOf G himp r⟩
  let vt := dGe4EndpointEquiv G himp hd Ct ⟨t, mem_minimalBlockOf G himp t⟩
  let f : MinimalBlockIndex G himp → Equiv.Perm (Fin d) := fun C =>
    if C = Cp then Equiv.swap vp vr else if C = Cq then Equiv.swap vq vt else 1
  let σ := dGe4FinSigmaPerm G himp hd eB f
  refine ⟨σ, dGe4FinSigmaPerm_mem_blockSystemStabilizer
    G himp hd hd4 eB f, ?_, ?_⟩
  · apply (dGe4FinSigmaEquiv G himp hd).injective
    dsimp [σ, dGe4FinSigmaPerm]
    rw [Equiv.apply_symm_apply]
    apply Sigma.ext
    · change eB Cp = Cr
      exact dGe4OrderedPairPerm_apply_left Cp Cq Cr Ct hpqd hrtd
    · apply heq_of_eq
      change f Cp vp = vr
      simp [f]
  · apply (dGe4FinSigmaEquiv G himp hd).injective
    dsimp [σ, dGe4FinSigmaPerm]
    rw [Equiv.apply_symm_apply]
    apply Sigma.ext
    · change eB Cq = Ct
      exact dGe4OrderedPairPerm_apply_right Cp Cq Cr Ct
    · apply heq_of_eq
      change f Cq vq = vt
      have hqp : Cq ≠ Cp := hpqd.symm
      simp [f, hqp]

/-- Pair incidence of an actual rank-distribution profile is constant on the
ordered distinct same-block class. -/
theorem pairIncidenceCount_rankDistribution_eq_of_same
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (m : Fin (d + 1) → Nat) (p q r t : Fin n)
    (hpq : p ≠ q) (hrt : r ≠ t)
    (hpqs : minimalBlockOf G himp p = minimalBlockOf G himp q)
    (hrts : minimalBlockOf G himp r = minimalBlockOf G himp t) :
    pairIncidenceCount (DGe4RankDistributionProfile G himp d m) p q =
      pairIncidenceCount (DGe4RankDistributionProfile G himp d m) r t := by
  obtain ⟨σ, hσW, hσp, hσq⟩ :=
    blockSystemStabilizer_transitive_same_orderedPairs
      G himp hd hd4 p q r t hpq hrt hpqs hrts
  have hσR : σ ∈ relationStabilizer (DGe4RankDistributionProfile G himp d m) :=
    fun x => mem_DGe4RankDistributionProfile_rightAct_iff G himp σ hσW m x
  simpa [hσp, hσq] using
    (pairIncidenceCount_eq_of_mem_relationStabilizer
      (DGe4RankDistributionProfile G himp d m) σ hσR p q).symm

/-- Pair incidence is constant on the ordered different-block class. -/
theorem pairIncidenceCount_rankDistribution_eq_of_different
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (m : Fin (d + 1) → Nat) (p q r t : Fin n)
    (hpqd : minimalBlockOf G himp p ≠ minimalBlockOf G himp q)
    (hrtd : minimalBlockOf G himp r ≠ minimalBlockOf G himp t) :
    pairIncidenceCount (DGe4RankDistributionProfile G himp d m) p q =
      pairIncidenceCount (DGe4RankDistributionProfile G himp d m) r t := by
  obtain ⟨σ, hσW, hσp, hσq⟩ :=
    blockSystemStabilizer_transitive_different_orderedPairs
      G himp hd hd4 p q r t hpqd hrtd
  have hσR : σ ∈ relationStabilizer (DGe4RankDistributionProfile G himp d m) :=
    fun x => mem_DGe4RankDistributionProfile_rightAct_iff G himp σ hσW m x
  simpa [hσp, hσq] using
    (pairIncidenceCount_eq_of_mem_relationStabilizer
      (DGe4RankDistributionProfile G himp d m) σ hσR p q).symm

/-- Division-free nondegeneracy of the two genuine ordered-pair incidence
classes of an actual rank-distribution profile. -/
def DGe4RankDistributionPairNondegenerate
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (d : Nat) (m : Fin (d + 1) → Nat) : Prop :=
  ∀ p q r t : Fin n, p ≠ q → r ≠ t →
    minimalBlockOf G himp p = minimalBlockOf G himp q →
    minimalBlockOf G himp r ≠ minimalBlockOf G himp t →
    pairIncidenceCount (DGe4RankDistributionProfile G himp d m) p q ≠
      pairIncidenceCount (DGe4RankDistributionProfile G himp d m) r t

/-- Equality with any actual same-block incidence value recognizes the actual
minimal-block relation. -/
theorem pairIncidenceCount_rankDistribution_eq_iff_sameMinimalBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (m : Fin (d + 1) → Nat)
    (hnd : DGe4RankDistributionPairNondegenerate G himp d m)
    (a b p q : Fin n) (hab : a ≠ b)
    (habs : minimalBlockOf G himp a = minimalBlockOf G himp b)
    (hpq : p ≠ q) :
    pairIncidenceCount (DGe4RankDistributionProfile G himp d m) p q =
        pairIncidenceCount (DGe4RankDistributionProfile G himp d m) a b ↔
      sameMinimalBlock G himp p q := by
  rw [sameMinimalBlock_iff_minimalBlockOf_eq_dGe4]
  constructor
  · intro hcount
    by_contra hdiff
    exact (hnd a b p q hab hpq habs hdiff) hcount.symm
  · intro hsame
    exact pairIncidenceCount_rankDistribution_eq_of_same
      G himp hd hd4 m p q a b hpq hab hsame habs

/-- Actual pair recognition forces every automorphism of a nondegenerate actual
rank-distribution profile to preserve the original minimal-block system. -/
theorem relationStabilizer_DGe4RankDistributionProfile_le_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (m : Fin (d + 1) → Nat)
    (hnd : DGe4RankDistributionPairNondegenerate G himp d m) :
    relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤
      blockSystemStabilizer G himp := by
  intro σ hσ
  apply mem_blockSystemStabilizer_of_preserves_sameMinimalBlock_dGe4
    G himp hd hd4 σ
  intro p q
  by_cases hpq : p = q
  · subst q
    simp only [sameMinimalBlock_refl]
  · have hσpq : σ p ≠ σ q := fun h => hpq (σ.injective h)
    rw [sameMinimalBlock_iff_minimalBlockOf_eq_dGe4,
      sameMinimalBlock_iff_minimalBlockOf_eq_dGe4]
    constructor
    · intro hsame
      by_contra hdiff
      exact (hnd (σ p) (σ q) p q hσpq hpq hsame hdiff)
        (pairIncidenceCount_eq_of_mem_relationStabilizer
          (DGe4RankDistributionProfile G himp d m) σ hσ p q)
    · intro hsame
      by_contra hdiff
      exact (hnd p q (σ p) (σ q) hpq hσpq hsame hdiff)
        (pairIncidenceCount_eq_of_mem_relationStabilizer
          (DGe4RankDistributionProfile G himp d m) σ hσ p q).symm

end BooleanQ2.DanusTransitive

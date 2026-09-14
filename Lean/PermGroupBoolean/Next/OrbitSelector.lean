import PermGroupBoolean.Next.LocalSkeleton

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

namespace CoabelianFPF

variable {n : ℕ}

def SameOrbit (K : Subgroup (Perm n)) (A B : BoolSeq n) : Prop :=
  ∃ σ ∈ K, A.rightAct σ = B

theorem SameOrbit.refl (K : Subgroup (Perm n)) (A : BoolSeq n) :
    SameOrbit K A A :=
  ⟨1, K.one_mem, BoolSeq.rightAct_one_perm A⟩

theorem SameOrbit.symm {K : Subgroup (Perm n)} {A B : BoolSeq n}
    (h : SameOrbit K A B) : SameOrbit K B A := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact ⟨σ⁻¹, K.inv_mem hσ, act_cancel A σ⟩

theorem SameOrbit.trans {K : Subgroup (Perm n)} {A B C : BoolSeq n}
    (h : SameOrbit K A B) (h' : SameOrbit K B C) : SameOrbit K A C := by
  obtain ⟨σ, hσ, rfl⟩ := h
  obtain ⟨τ, hτ, rfl⟩ := h'
  exact ⟨σ * τ, K.mul_mem hσ hτ, BoolSeq.rightAct_mul A σ τ⟩

theorem SameOrbit.mono {G H : Subgroup (Perm n)} (hGH : G ≤ H)
    {A B : BoolSeq n} (h : SameOrbit G A B) : SameOrbit H A B := by
  obtain ⟨σ, hσ, h⟩ := h
  exact ⟨σ, hGH hσ, h⟩

def orbitSetoid (K : Subgroup (Perm n)) : Setoid (BoolSeq n) where
  r := SameOrbit K
  iseqv := ⟨SameOrbit.refl K, SameOrbit.symm, SameOrbit.trans⟩

/-- One actual source from every H-orbit, chosen without enumerating states. -/
noncomputable def orbitRep (H : Subgroup (Perm n)) (A : BoolSeq n) : BoolSeq n :=
  (Quotient.mk (orbitSetoid H) A).out

theorem orbitRep_sameOrbit (H : Subgroup (Perm n)) (A : BoolSeq n) :
    SameOrbit H (orbitRep H A) A :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid H) A))

theorem orbitRep_eq {H : Subgroup (Perm n)} {A B : BoolSeq n}
    (h : SameOrbit H A B) : orbitRep H A = orbitRep H B :=
  congrArg Quotient.out (Quotient.sound (s := orbitSetoid H) h)

@[simp] theorem orbitRep_rep (H : Subgroup (Perm n)) (A : BoolSeq n) :
    orbitRep H (orbitRep H A) = orbitRep H A :=
  orbitRep_eq (orbitRep_sameOrbit H A)

theorem orbitRep_act {H : Subgroup (Perm n)} {σ : Perm n} (hσ : σ ∈ H)
    (A : BoolSeq n) : orbitRep H (A.rightAct σ) = orbitRep H A :=
  (orbitRep_eq ⟨σ, hσ, rfl⟩).symm

theorem conjugate_mem_of_commutator_le {G H : Subgroup (Perm n)}
    (hGH : G ≤ H) (hcomm : ⁅H, H⁆ ≤ G) {σ τ : Perm n}
    (hσ : σ ∈ H) (hτ : τ ∈ G) : σ * τ * σ⁻¹ ∈ G := by
  have h := G.mul_mem
    (hcomm (Subgroup.commutator_mem_commutator hσ (hGH hτ))) hτ
  simpa only [commutatorElement_def, mul_assoc, inv_mul_cancel, mul_one] using h

/-- Relative normality is a consequence, not a supplied hypothesis. -/
theorem normal_of_commutator_le {G H : Subgroup (Perm n)}
    (hGH : G ≤ H) (hcomm : ⁅H, H⁆ ≤ G) : (G.subgroupOf H).Normal := by
  constructor
  intro τ hτ σ
  exact conjugate_mem_of_commutator_le hGH hcomm σ.property hτ

theorem subgroupOf_commutator_le {G H : Subgroup (Perm n)}
    (hcomm : ⁅H, H⁆ ≤ G) : _root_.commutator H ≤ G.subgroupOf H := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro σ _ τ _
  exact hcomm (Subgroup.commutator_mem_commutator σ.property τ.property)

/-- This quotient is formed only after proving normality from the hypothesis. -/
theorem quotient_commutative {G H : Subgroup (Perm n)}
    (hGH : G ≤ H) (hcomm : ⁅H, H⁆ ≤ G) :
    letI := normal_of_commutator_le hGH hcomm
    Std.Commutative (fun a b : H ⧸ G.subgroupOf H => a * b) := by
  letI := normal_of_commutator_le hGH hcomm
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
    (subgroupOf_commutator_le hcomm)

/-- Commutativity modulo G propagates a fixed G-orbit across its H-orbit. -/
theorem orbit_fixed_transport {G H : Subgroup (Perm n)}
    (hGH : G ≤ H) (hcomm : ⁅H, H⁆ ≤ G)
    {σ ρ : Perm n} (hσ : σ ∈ H) (hρ : ρ ∈ H) {A : BoolSeq n}
    (hA : SameOrbit G A (A.rightAct σ)) :
    SameOrbit G (A.rightAct ρ) ((A.rightAct ρ).rightAct σ) := by
  obtain ⟨τ, hτ, hEq⟩ := hA
  let k := (ρ⁻¹ * τ * ρ) * ⁅ρ⁻¹, σ⁻¹⁆
  have hk : k ∈ G := G.mul_mem
    (by simpa only [inv_inv] using
      conjugate_mem_of_commutator_le hGH hcomm (H.inv_mem hρ) hτ)
    (hcomm (Subgroup.commutator_mem_commutator (H.inv_mem hρ) (H.inv_mem hσ)))
  refine ⟨k, hk, ?_⟩
  have hmul : ρ * k = τ * σ⁻¹ * ρ * σ := by
    simp [k, commutatorElement_def, mul_assoc]
  rw [← BoolSeq.rightAct_mul, hmul]
  simp only [BoolSeq.rightAct_mul]
  rw [hEq, act_cancel]

noncomputable def sourceSelector (G H : Subgroup (Perm n))
    (P : Set (BoolSeq n)) : Set (BoolSeq n) :=
  {A | A ∈ P ∧ SameOrbit G (orbitRep H A) A}

theorem sourceSelector_subset (G H : Subgroup (Perm n)) (P : Set (BoolSeq n)) :
    sourceSelector G H P ⊆ P := fun _ h => h.1

theorem sourceSelector_invariant {G H : Subgroup (Perm n)} (hGH : G ≤ H)
    {P : Set (BoolSeq n)}
    (hP : ∀ σ ∈ H, ∀ A, A.rightAct σ ∈ P ↔ A ∈ P)
    {σ : Perm n} (hσ : σ ∈ G) (A : BoolSeq n) :
    A.rightAct σ ∈ sourceSelector G H P ↔ A ∈ sourceSelector G H P := by
  change (_ ∈ P ∧ SameOrbit G _ _) ↔ (_ ∈ P ∧ SameOrbit G _ _)
  rw [hP σ (hGH hσ), orbitRep_act (hGH hσ)]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact h.trans (SameOrbit.symm ⟨σ, hσ, rfl⟩)
  · intro h
    exact h.trans ⟨σ, hσ, rfl⟩

/-- Stabilizing the pulled-back transversal fixes every actual G-source orbit. -/
theorem sourceSelector_stabilizer_kernel {G H : Subgroup (Perm n)}
    (hGH : G ≤ H) (hcomm : ⁅H, H⁆ ≤ G)
    {P : Set (BoolSeq n)}
    (hP : ∀ σ ∈ H, ∀ A, A.rightAct σ ∈ P ↔ A ∈ P)
    {σ : Perm n} (hσ : σ ∈ H)
    (hU : ∀ A, A.rightAct σ ∈ sourceSelector G H P ↔
      A ∈ sourceSelector G H P) :
    ∀ A ∈ P, SameOrbit G A (A.rightAct σ) := by
  intro A hA
  obtain ⟨ρ, hρ, hrep⟩ := orbitRep_sameOrbit H A
  have hrP : orbitRep H A ∈ P := (hP ρ hρ _).mp (by rwa [hrep])
  have hrU : orbitRep H A ∈ sourceSelector G H P := by
    refine ⟨hrP, ?_⟩
    rw [orbitRep_rep]
    exact SameOrbit.refl G _
  have hrσ := (hU (orbitRep H A)).mpr hrU
  have hfix : SameOrbit G (orbitRep H A) ((orbitRep H A).rightAct σ) := by
    have hh := hrσ.2
    rw [orbitRep_act hσ, orbitRep_rep] at hh
    exact hh
  have h := orbit_fixed_transport hGH hcomm hσ hρ hfix
  rwa [hrep] at h

end CoabelianFPF

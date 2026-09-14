import PermGroupBoolean.Q2fpf.SourceStabilizerTargetSupply
import PermGroupBoolean.Q2fpf.RankwiseComplementSwitch

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BoolSeq

variable {n : ℕ}

/-- `x` and `y` lie in the same `G`-orbit for the paper right action. -/
def SameGOrbit (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) : Prop :=
  ∃ g : G, x.rightAct (g : Equiv.Perm (Fin n)) = y

theorem sameGOrbit_refl (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    SameGOrbit G x x := by
  exact ⟨⟨1, G.one_mem⟩, by simp⟩

theorem sameGOrbit_symm {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) :
    SameGOrbit G y x := by
  rcases hxy with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  have h :
      (x.rightAct (g : Equiv.Perm (Fin n))).rightAct ((g⁻¹ : G) : Equiv.Perm (Fin n))
        = y.rightAct ((g⁻¹ : G) : Equiv.Perm (Fin n)) :=
    congrArg (fun z : BoolSeq n => z.rightAct ((g⁻¹ : G) : Equiv.Perm (Fin n))) hg
  calc
    y.rightAct ((g⁻¹ : G) : Equiv.Perm (Fin n))
        = (x.rightAct (g : Equiv.Perm (Fin n))).rightAct ((g⁻¹ : G) : Equiv.Perm (Fin n)) := by
            exact h.symm
    _ = x := by
      have hg_inv : ((g⁻¹ : G) : Equiv.Perm (Fin n)) = (g : Equiv.Perm (Fin n))⁻¹ := rfl
      rw [hg_inv, ← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]

theorem sameGOrbit_trans {G : Subgroup (Equiv.Perm (Fin n))} {x y z : BoolSeq n}
    (hxy : SameGOrbit G x y) (hyz : SameGOrbit G y z) :
    SameGOrbit G x z := by
  rcases hxy with ⟨g, hg⟩
  rcases hyz with ⟨h, hh⟩
  refine ⟨g * h, ?_⟩
  change x.rightAct ((g : Equiv.Perm (Fin n)) * (h : Equiv.Perm (Fin n))) = z
  calc
    x.rightAct ((g : Equiv.Perm (Fin n)) * (h : Equiv.Perm (Fin n)))
        = (x.rightAct (g : Equiv.Perm (Fin n))).rightAct (h : Equiv.Perm (Fin n)) := by
            rw [BoolSeq.rightAct_mul]
    _ = y.rightAct (h : Equiv.Perm (Fin n)) := by rw [hg]
    _ = z := hh

theorem sameGOrbit_rightAct_self {G : Subgroup (Equiv.Perm (Fin n))}
    (x : BoolSeq n) {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    SameGOrbit G x (x.rightAct g) := by
  exact ⟨⟨g, hg⟩, rfl⟩

theorem sameGOrbit_rightAct {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    SameGOrbit G x (y.rightAct g) := by
  rcases hxy with ⟨γ, hγ⟩
  refine ⟨⟨(γ : Equiv.Perm (Fin n)) * g, G.mul_mem γ.property hg⟩, ?_⟩
  calc
    x.rightAct ((γ : Equiv.Perm (Fin n)) * g)
        = (x.rightAct (γ : Equiv.Perm (Fin n))).rightAct g := by
            rw [BoolSeq.rightAct_mul]
    _ = y.rightAct g := by rw [hγ]

/-- Membership in the existing `sourceOrbit` API is exactly `SameGOrbit`. -/
@[simp] theorem mem_sourceOrbit_iff_sameGOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    y ∈ sourceOrbit G x ↔ SameGOrbit G x y := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact sameGOrbit_rightAct_self x σ.property
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ.symm⟩

theorem sourceOrbit_rightAct_mem {G : Subgroup (Equiv.Perm (Fin n))} {x y : BoolSeq n}
    (hy : y ∈ sourceOrbit G x) {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    y.rightAct g ∈ sourceOrbit G x := by
  exact (mem_sourceOrbit_iff_sameGOrbit G x (y.rightAct g)).2
    (sameGOrbit_rightAct ((mem_sourceOrbit_iff_sameGOrbit G x y).1 hy) hg)

/-- `σ` intertwines the `G`-orbit partition with itself: right-acting by `σ`
preserves and reflects orbit-equivalence. -/
def OrbitPartitionDescends (G : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y : BoolSeq n,
    SameGOrbit G (x.rightAct σ) (y.rightAct σ) ↔ SameGOrbit G x y

/-- The right-action conjugate subgroup `σ⁻¹ G σ`, encoded so membership is the
honest condition `σ * τ * σ⁻¹ ∈ G`. -/
def rightConjugateSubgroup (G : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { τ | σ * τ * σ⁻¹ ∈ G }
  one_mem' := by
    simp
  mul_mem' := by
    intro τ υ hτ hυ
    simpa [mul_assoc] using G.mul_mem hτ hυ
  inv_mem' := by
    intro τ hτ
    simpa [mul_assoc] using G.inv_mem hτ

@[simp] theorem mem_rightConjugateSubgroup_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (σ τ : Equiv.Perm (Fin n)) :
    τ ∈ rightConjugateSubgroup G σ ↔ σ * τ * σ⁻¹ ∈ G := Iff.rfl

theorem sameGOrbit_rightConjugateSubgroup_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (x y : BoolSeq n) :
    SameGOrbit (rightConjugateSubgroup G σ) x y ↔
      SameGOrbit G (x.rightAct σ⁻¹) (y.rightAct σ⁻¹) := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨⟨σ * (τ : Equiv.Perm (Fin n)) * σ⁻¹, τ.property⟩, ?_⟩
    calc
      (x.rightAct σ⁻¹).rightAct (σ * (τ : Equiv.Perm (Fin n)) * σ⁻¹)
          = x.rightAct (σ⁻¹ * (σ * (τ : Equiv.Perm (Fin n)) * σ⁻¹)) := by
              rw [← BoolSeq.rightAct_mul]
      _ = x.rightAct ((τ : Equiv.Perm (Fin n)) * σ⁻¹) := by
            simp [mul_assoc]
      _ = (x.rightAct (τ : Equiv.Perm (Fin n))).rightAct σ⁻¹ := by
            rw [BoolSeq.rightAct_mul]
      _ = y.rightAct σ⁻¹ := by rw [hτ]
  · rintro ⟨g, hg⟩
    refine ⟨⟨σ⁻¹ * (g : Equiv.Perm (Fin n)) * σ, ?_⟩, ?_⟩
    · change σ * (σ⁻¹ * (g : Equiv.Perm (Fin n)) * σ) * σ⁻¹ ∈ G
      simp [mul_assoc, g.property]
    · have h :
        ((x.rightAct σ⁻¹).rightAct (g : Equiv.Perm (Fin n))).rightAct σ
          = (y.rightAct σ⁻¹).rightAct σ :=
        congrArg (fun z : BoolSeq n => z.rightAct σ) hg
      calc
        x.rightAct (σ⁻¹ * (g : Equiv.Perm (Fin n)) * σ)
            = ((x.rightAct σ⁻¹).rightAct (g : Equiv.Perm (Fin n))).rightAct σ := by
                rw [BoolSeq.rightAct_mul, BoolSeq.rightAct_mul]
        _ = (y.rightAct σ⁻¹).rightAct σ := h
        _ = y := by
          rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]

theorem orbitPartitionDescends_one (G : Subgroup (Equiv.Perm (Fin n))) :
    OrbitPartitionDescends G 1 := by
  intro x y
  simp [BoolSeq.rightAct_one_perm]

theorem OrbitPartitionDescends.mul {G : Subgroup (Equiv.Perm (Fin n))}
    {σ τ : Equiv.Perm (Fin n)}
    (hσ : OrbitPartitionDescends G σ) (hτ : OrbitPartitionDescends G τ) :
    OrbitPartitionDescends G (σ * τ) := by
  intro x y
  have h1 := hτ (x.rightAct σ) (y.rightAct σ)
  have h2 := hσ x y
  simpa [BoolSeq.rightAct_mul] using h1.trans h2

theorem OrbitPartitionDescends.inv {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)} (hσ : OrbitPartitionDescends G σ) :
    OrbitPartitionDescends G σ⁻¹ := by
  intro x y
  have h := hσ (x.rightAct σ⁻¹) (y.rightAct σ⁻¹)
  have hx : (x.rightAct σ⁻¹).rightAct σ = x := by
    rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
  have hy : (y.rightAct σ⁻¹).rightAct σ = y := by
    rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
  constructor
  · intro hxy
    have hxy' :
        SameGOrbit G ((x.rightAct σ⁻¹).rightAct σ) ((y.rightAct σ⁻¹).rightAct σ) :=
      h.mpr hxy
    simpa [hx, hy] using hxy'
  · intro hxy
    have hxy' :
        SameGOrbit G ((x.rightAct σ⁻¹).rightAct σ) ((y.rightAct σ⁻¹).rightAct σ) := by
      simpa [hx, hy] using hxy
    exact h.mp hxy'

theorem orbitPartitionDescends_inv_iff (G : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    OrbitPartitionDescends G σ⁻¹ ↔ OrbitPartitionDescends G σ := by
  constructor
  · intro h
    exact h.inv
  · intro h
    exact h.inv

theorem orbitPartitionDescends_iff_pointwise_sameGOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    OrbitPartitionDescends G σ ↔
      ∀ x y : BoolSeq n,
        SameGOrbit (rightConjugateSubgroup G σ) x y ↔ SameGOrbit G x y := by
  constructor
  · intro h x y
    exact (sameGOrbit_rightConjugateSubgroup_iff G σ x y).trans (h.inv x y)
  · intro h x y
    have hσxy := h (x.rightAct σ) (y.rightAct σ)
    have hconj := sameGOrbit_rightConjugateSubgroup_iff G σ (x.rightAct σ) (y.rightAct σ)
    have hx : (x.rightAct σ).rightAct σ⁻¹ = x := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    have hy : (y.rightAct σ).rightAct σ⁻¹ = y := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    constructor
    · intro hxy
      have hH : SameGOrbit (rightConjugateSubgroup G σ) (x.rightAct σ) (y.rightAct σ) :=
        hσxy.mpr hxy
      have hBase :
          SameGOrbit G ((x.rightAct σ).rightAct σ⁻¹) ((y.rightAct σ).rightAct σ⁻¹) :=
        hconj.mp hH
      simpa [hx, hy] using hBase
    · intro hxy
      have hBase :
          SameGOrbit G ((x.rightAct σ).rightAct σ⁻¹) ((y.rightAct σ).rightAct σ⁻¹) := by
        simpa [hx, hy] using hxy
      have hH : SameGOrbit (rightConjugateSubgroup G σ) (x.rightAct σ) (y.rightAct σ) :=
        hconj.mpr hBase
      exact hσxy.mp hH

theorem orbitPartitionDescends_iff_sourceOrbit_eq
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    OrbitPartitionDescends G σ ↔
      ∀ x : BoolSeq n,
        sourceOrbit (rightConjugateSubgroup G σ) x = sourceOrbit G x := by
  constructor
  · intro h x
    ext y
    rw [mem_sourceOrbit_iff_sameGOrbit, mem_sourceOrbit_iff_sameGOrbit]
    exact (orbitPartitionDescends_iff_pointwise_sameGOrbit G σ).mp h x y
  · intro h
    refine (orbitPartitionDescends_iff_pointwise_sameGOrbit G σ).2 ?_
    intro x y
    have hx := Set.ext_iff.mp (h x) y
    rw [mem_sourceOrbit_iff_sameGOrbit, mem_sourceOrbit_iff_sameGOrbit] at hx
    exact hx

/-- The subgroup of permutations whose right action intertwines the `G`-orbit
partition with itself. -/
def orbitPartitionIntertwiner (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ | OrbitPartitionDescends G σ }
  one_mem' := orbitPartitionDescends_one G
  mul_mem' := by
    intro σ τ hσ hτ
    exact hσ.mul hτ
  inv_mem' := by
    intro σ hσ
    exact hσ.inv

@[simp] theorem mem_orbitPartitionIntertwiner_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    σ ∈ orbitPartitionIntertwiner G ↔ OrbitPartitionDescends G σ := Iff.rfl

theorem rightConjugateSubgroup_eq_of_mem_normalizer
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Subgroup.normalizer G) :
    rightConjugateSubgroup G σ = G := by
  ext τ
  exact (Subgroup.mem_normalizer_iff.mp hσ τ).symm

theorem normalizer_le_orbitPartitionIntertwiner
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup.normalizer G ≤ orbitPartitionIntertwiner G := by
  intro σ hσ
  rw [mem_orbitPartitionIntertwiner_iff, orbitPartitionDescends_iff_sourceOrbit_eq]
  intro x
  rw [rightConjugateSubgroup_eq_of_mem_normalizer hσ]

theorem sameGOrbit_complement {G : Subgroup (Equiv.Perm (Fin n))}
    {x y : BoolSeq n} (hxy : SameGOrbit G x y) :
    SameGOrbit G x.complement y.complement := by
  rcases hxy with ⟨g, hg⟩
  exact ⟨g, by simpa [complement_rightAct] using congrArg BoolSeq.complement hg⟩

@[simp] theorem sameGOrbit_complement_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    SameGOrbit G x.complement y.complement ↔ SameGOrbit G x y := by
  constructor
  · intro h
    simpa using sameGOrbit_complement (G := G) (x := x.complement) (y := y.complement) h
  · intro h
    exact sameGOrbit_complement h

@[simp] theorem mem_sourceOrbit_complement_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (x y : BoolSeq n) :
    y ∈ sourceOrbit G x.complement ↔ y.complement ∈ sourceOrbit G x := by
  rw [mem_sourceOrbit_iff_sameGOrbit, mem_sourceOrbit_iff_sameGOrbit]
  simpa using sameGOrbit_complement_iff G x (y.complement)

theorem sourceOrbit_complement_image
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    sourceOrbit G x.complement = BoolSeq.complement '' sourceOrbit G x := by
  ext y
  constructor
  · intro hy
    refine ⟨y.complement, ?_, by simp⟩
    exact (mem_sourceOrbit_complement_iff G x y).mp hy
  · rintro ⟨z, hz, rfl⟩
    have hz' : z.complement.complement ∈ sourceOrbit G x := by
      simpa using hz
    exact (mem_sourceOrbit_complement_iff G x z.complement).2 hz'

/-- Complement pairs the source orbit of `x` with the source orbit of
`x.complement`. -/
def sourceOrbitComplementEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    sourceOrbit G x ≃ sourceOrbit G x.complement where
  toFun := fun y =>
    ⟨y.1.complement, by
      exact (mem_sourceOrbit_iff_sameGOrbit G x.complement y.1.complement).2
        (sameGOrbit_complement ((mem_sourceOrbit_iff_sameGOrbit G x y.1).1 y.2))⟩
  invFun := fun y =>
    ⟨y.1.complement, by
      have h :=
        sameGOrbit_complement
          ((mem_sourceOrbit_iff_sameGOrbit G x.complement y.1).1 y.2)
      exact (mem_sourceOrbit_iff_sameGOrbit G x y.1.complement).2 <| by
        simpa using h⟩
  left_inv := by
    intro y
    ext
    simp
  right_inv := by
    intro y
    ext
    simp

@[simp] theorem sourceOrbitComplementEquiv_apply_val
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (y : sourceOrbit G x) :
    (sourceOrbitComplementEquiv G x y).1 = y.1.complement := rfl

@[simp] theorem sourceOrbitComplementEquiv_symm_apply_val
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (y : sourceOrbit G x.complement) :
    ((sourceOrbitComplementEquiv G x).symm y).1 = y.1.complement := rfl

end PermGroupBoolean.Q2fpf

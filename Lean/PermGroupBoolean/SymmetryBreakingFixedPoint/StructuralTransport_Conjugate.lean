import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization
import Mathlib.Algebra.Group.Subgroup.Map

open PermGroupBoolean

/-!
# Structural transport for symmetry-breaking fixed-point representatives

This file proves that `SymmetryBreakingFixedPointRepresentable` is invariant under relabeling the
underlying finite coordinate set.  The same theorem specializes to conjugating
subgroups of `Sym(Fin n)`.

The relabeled representative of `f : B^n → B^n` along `e : Fin n ≃ Fin m` is
`x ↦ e_*(f(e^*x))`, where `e^*x i = x (e i)` and `e_*y j = y (e.symm j)`.
For `e = σ.symm`, this is exactly
`fun x => (f (x.rightAct σ⁻¹)).rightAct σ`.
-/

namespace BooleanFixedPointSymmetry

open BoolSeq

/-- Pull a Boolean sequence on `Fin m` back along `e : Fin n ≃ Fin m`. -/
abbrev pullBoolSeq {n m : Nat} (e : Fin n ≃ Fin m) (x : BoolSeq m) : BoolSeq n :=
  fun i => x (e i)

/-- Push a Boolean sequence on `Fin n` forward along `e : Fin n ≃ Fin m`. -/
abbrev pushBoolSeq {n m : Nat} (e : Fin n ≃ Fin m) (x : BoolSeq n) : BoolSeq m :=
  fun j => x (e.symm j)

/-- Relabel a Boolean transition function along an equivalence of coordinates. -/
def relabelFunction {n m : Nat} (e : Fin n ≃ Fin m) (f : BoolSeq n → BoolSeq n) :
    BoolSeq m → BoolSeq m :=
  fun x => pushBoolSeq e (f (pullBoolSeq e x))

/-- Relabel a permutation subgroup along an equivalence of coordinates. -/
abbrev relabelSubgroup {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) : Subgroup (Equiv.Perm (Fin m)) :=
  G.map (Equiv.permCongrHom e : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m))

@[simp] theorem pull_pushBoolSeq {n m : Nat} (e : Fin n ≃ Fin m) (x : BoolSeq n) :
    pullBoolSeq e (pushBoolSeq e x) = x := by
  funext i
  simp [pullBoolSeq, pushBoolSeq]

@[simp] theorem push_pullBoolSeq {n m : Nat} (e : Fin n ≃ Fin m) (x : BoolSeq m) :
    pushBoolSeq e (pullBoolSeq e x) = x := by
  funext j
  simp [pullBoolSeq, pushBoolSeq]

@[simp] theorem pullBoolSeq_rightAct_permCongr {n m : Nat} (e : Fin n ≃ Fin m)
    (x : BoolSeq m) (π : Equiv.Perm (Fin n)) :
    pullBoolSeq e (x.rightAct (e.permCongr π)) = (pullBoolSeq e x).rightAct π := by
  funext i
  simp [pullBoolSeq]

@[simp] theorem pushBoolSeq_rightAct_permCongr {n m : Nat} (e : Fin n ≃ Fin m)
    (x : BoolSeq n) (π : Equiv.Perm (Fin n)) :
    pushBoolSeq e (x.rightAct π) = (pushBoolSeq e x).rightAct (e.permCongr π) := by
  funext j
  simp [pushBoolSeq]

/-- A symmetry of `f` pushes forward to a symmetry of the relabeled function. -/
theorem permCongr_mem_Sym_relabelFunction {n m : Nat} (e : Fin n ≃ Fin m)
    {f : BoolSeq n → BoolSeq n} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ Sym f) :
    e.permCongr π ∈ Sym (relabelFunction e f) := by
  intro x
  simp [relabelFunction, hπ (pullBoolSeq e x)]

/-- A symmetry of the relabeled function pulls back to a symmetry of `f`. -/
theorem mem_Sym_of_permCongr_mem_Sym_relabelFunction {n m : Nat} (e : Fin n ≃ Fin m)
    {f : BoolSeq n → BoolSeq n} {τ : Equiv.Perm (Fin m)}
    (hτ : τ ∈ Sym (relabelFunction e f)) :
    e.permCongr.symm τ ∈ Sym f := by
  intro y
  have h := congrArg (pullBoolSeq e) (hτ (pushBoolSeq e y))
  simpa [relabelFunction] using h

/-- The symmetry group of a relabeled function is the image of the old symmetry
group under permutation congruence. -/
theorem Sym_relabelFunction_eq_map_permCongrHom {n m : Nat} (e : Fin n ≃ Fin m)
    (f : BoolSeq n → BoolSeq n) :
    Sym (relabelFunction e f) = relabelSubgroup e (Sym f) := by
  ext τ
  constructor
  · intro hτ
    refine Subgroup.mem_map.mpr ?_
    refine ⟨e.permCongr.symm τ, mem_Sym_of_permCongr_mem_Sym_relabelFunction e hτ, ?_⟩
    exact Equiv.apply_symm_apply e.permCongr τ
  · intro hτ
    rcases Subgroup.mem_map.mp hτ with ⟨π, hπ, rfl⟩
    exact permCongr_mem_Sym_relabelFunction e hπ

@[simp] theorem relabelSubgroup_symm_relabelSubgroup {n m : Nat}
    (e : Fin n ≃ Fin m) (G : Subgroup (Equiv.Perm (Fin n))) :
    relabelSubgroup e.symm (relabelSubgroup e G) = G := by
  ext π
  constructor
  · rintro ⟨a, ⟨b, hb, rfl⟩, ha⟩
    change e.symm.permCongr (e.permCongr b) = π at ha
    have hab : b = π := by
      ext i
      have hi := congrArg (fun p : Equiv.Perm (Fin n) => p i) ha
      exact congrArg Fin.val (by simpa using hi)
    simpa [hab] using hb
  · intro hπ
    refine ⟨e.permCongr π, ⟨π, hπ, rfl⟩, ?_⟩
    ext i
    simp

/-- Ordinary representability is invariant under relabeling coordinates. -/
theorem Representable_permCongr_iff {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Representable (relabelSubgroup e G) ↔ Representable G := by
  constructor
  · intro h
    have hback : Representable
        (relabelSubgroup e.symm (relabelSubgroup e G)) := by
      rcases h with ⟨f, hSym⟩
      exact ⟨relabelFunction e.symm f, by
        rw [Sym_relabelFunction_eq_map_permCongrHom, hSym]⟩
    simpa using hback
  · rintro ⟨f, hSym⟩
    exact ⟨relabelFunction e f, by
      rw [Sym_relabelFunction_eq_map_permCongrHom, hSym]⟩

/-- Forward corollary of `Representable_permCongr_iff`. -/
theorem Representable_permCongr {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : Representable G) :
    Representable (relabelSubgroup e G) :=
  (Representable_permCongr_iff e G).2 hG

/-- Fixed-point-freeness is preserved by relabeling a transition function. -/
theorem FixedPointFree_relabelFunction {n m : Nat} (e : Fin n ≃ Fin m)
    {f : BoolSeq n → BoolSeq n} (hf : FixedPointFree f) :
    FixedPointFree (relabelFunction e f) := by
  intro x hx
  apply hf (pullBoolSeq e x)
  have h := congrArg (pullBoolSeq e) hx
  simpa [relabelFunction] using h

/-- FixedPointFree representability is invariant under relabeling coordinates. -/
theorem FixedPointFreeRepresentable_permCongr_iff {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    FixedPointFreeRepresentable (relabelSubgroup e G) ↔ FixedPointFreeRepresentable G := by
  constructor
  · intro h
    have hback : FixedPointFreeRepresentable
        (relabelSubgroup e.symm (relabelSubgroup e G)) := by
      rcases h with ⟨f, hSym, hf⟩
      exact ⟨relabelFunction e.symm f, by
        rw [Sym_relabelFunction_eq_map_permCongrHom, hSym],
        FixedPointFree_relabelFunction e.symm hf⟩
    simpa using hback
  · rintro ⟨f, hSym, hf⟩
    exact ⟨relabelFunction e f, by
      rw [Sym_relabelFunction_eq_map_permCongrHom, hSym],
      FixedPointFree_relabelFunction e hf⟩

/-- Forward corollary of `FixedPointFreeRepresentable_permCongr_iff`. -/
theorem FixedPointFreeRepresentable_permCongr {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : FixedPointFreeRepresentable G) :
    FixedPointFreeRepresentable (relabelSubgroup e G) :=
  (FixedPointFreeRepresentable_permCongr_iff e G).2 hG

/-- Symmetry-breaking fixed-point type is preserved by relabeling coordinates. -/
theorem SymmetryBreakingFixedPointType_relabelFunction {n m : Nat} (e : Fin n ≃ Fin m)
    {f : BoolSeq n → BoolSeq n} (hf : SymmetryBreakingFixedPointType f) :
    SymmetryBreakingFixedPointType (relabelFunction e f) := by
  rcases hf with ⟨⟨x, hx⟩, hmove⟩
  constructor
  · refine ⟨pushBoolSeq e x, ?_⟩
    simp [relabelFunction, hx]
  · intro x hx
    have hx_pull : f (pullBoolSeq e x) = pullBoolSeq e x := by
      have h := congrArg (pullBoolSeq e) hx
      simpa [relabelFunction] using h
    rcases hmove (pullBoolSeq e x) hx_pull with ⟨π, hπ, hπ_ne, hπ_move⟩
    refine ⟨e.permCongr π, permCongr_mem_Sym_relabelFunction e hπ, ?_, ?_⟩
    · intro h
      apply hπ_ne
      have hOne : e.permCongr (1 : Equiv.Perm (Fin n)) = (1 : Equiv.Perm (Fin m)) := by
        ext j
        simp [Equiv.permCongr_def]
      have h1 : e.permCongr π = e.permCongr (1 : Equiv.Perm (Fin n)) := h.trans hOne.symm
      exact e.permCongr.injective h1
    · intro hfix
      apply hπ_move
      have h := congrArg (pullBoolSeq e) hfix
      simpa using h

/-- `SymmetryBreakingFixedPointRepresentable` transports along any equivalence of coordinate sets. -/
theorem SymmetryBreakingFixedPointRepresentable_permCongr {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : SymmetryBreakingFixedPointRepresentable G) :
    SymmetryBreakingFixedPointRepresentable (relabelSubgroup e G) := by
  rcases hG with ⟨f, hSym, hf⟩
  refine ⟨relabelFunction e f, ?_, SymmetryBreakingFixedPointType_relabelFunction e hf⟩
  rw [Sym_relabelFunction_eq_map_permCongrHom, hSym]

/-- Symmetry-breaking fixed-point representability is invariant under relabeling coordinates. -/
theorem SymmetryBreakingFixedPointRepresentable_permCongr_iff {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    SymmetryBreakingFixedPointRepresentable (relabelSubgroup e G) ↔ SymmetryBreakingFixedPointRepresentable G := by
  constructor
  · intro h
    have hback := SymmetryBreakingFixedPointRepresentable_permCongr e.symm (relabelSubgroup e G) h
    simpa using hback
  · exact SymmetryBreakingFixedPointRepresentable_permCongr e G

/-- If `H` is the relabeling image of `G`, then symmetry-breaking fixed-point representability of `G`
transports to `H`. -/
theorem SymmetryBreakingFixedPointRepresentable_of_eq_permCongr_map {n m : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (H : Subgroup (Equiv.Perm (Fin m)))
    (e : Fin n ≃ Fin m)
    (hH : H = relabelSubgroup e G)
    (hG : SymmetryBreakingFixedPointRepresentable G) :
    SymmetryBreakingFixedPointRepresentable H := by
  rw [hH]
  exact SymmetryBreakingFixedPointRepresentable_permCongr e G hG

/-- On a single coordinate type, `Equiv.permCongrHom` is the usual inner
automorphism. -/
theorem permCongrHom_eq_conj {n : Nat} (σ : Equiv.Perm (Fin n)) :
    (Equiv.permCongrHom σ : Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n)) =
      MulAut.conj σ := by
  ext π i
  simp [MulAut.conj_apply, Equiv.permCongrHom_coe]

/-- Mapping first by `g ↦ σ⁻¹ * g * σ` and then by its inverse cancels. -/
theorem conjugate_map_conj_cancel {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
      Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))).map
      ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)) = G := by
  ext τ
  constructor
  · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hb
  · intro hτ
    refine ⟨σ⁻¹ * τ * σ, ⟨τ, hτ, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

/-- Ordinary representability is invariant under an inner automorphism. -/
theorem Representable_conjMap_iff {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    Representable
      (G.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) ↔ Representable G := by
  simpa [← permCongrHom_eq_conj] using Representable_permCongr_iff σ G

theorem Representable_conjMap {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hG : Representable G) :
    Representable
      (G.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) :=
  (Representable_conjMap_iff G σ).2 hG

/-- Right-action orientation: the subgroup is mapped by `g ↦ σ⁻¹ * g * σ`. -/
theorem Representable_conjugate_iff {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    Representable
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) ↔ Representable G :=
  Representable_conjMap_iff G σ⁻¹

theorem notRepresentable_conjugate {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hG : ¬ Representable G) :
    ¬ Representable
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) :=
  mt (Representable_conjugate_iff G σ).1 hG

theorem FixedPointFreeRepresentable_conjMap_iff {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    FixedPointFreeRepresentable
      (G.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) ↔ FixedPointFreeRepresentable G := by
  simpa [← permCongrHom_eq_conj] using FixedPointFreeRepresentable_permCongr_iff σ G

theorem FixedPointFreeRepresentable_conjugate_iff {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    FixedPointFreeRepresentable
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) ↔ FixedPointFreeRepresentable G :=
  FixedPointFreeRepresentable_conjMap_iff G σ⁻¹

/-- `SymmetryBreakingFixedPointRepresentable` is invariant under inner conjugation. -/
theorem SymmetryBreakingFixedPointRepresentable_conjMap {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hG : SymmetryBreakingFixedPointRepresentable G) :
    SymmetryBreakingFixedPointRepresentable
      (G.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) := by
  simpa [permCongrHom_eq_conj] using SymmetryBreakingFixedPointRepresentable_permCongr σ G hG

theorem SymmetryBreakingFixedPointRepresentable_conjMap_iff {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    SymmetryBreakingFixedPointRepresentable
      (G.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) ↔ SymmetryBreakingFixedPointRepresentable G := by
  simpa [← permCongrHom_eq_conj] using SymmetryBreakingFixedPointRepresentable_permCongr_iff σ G

/-- Conjugate invariance in the right-action orientation used by `BoolSeq.rightAct`.

The transported witness is definitionally
`fun x => (f (x.rightAct σ⁻¹)).rightAct σ`, so the transported subgroup is the
image under `g ↦ σ⁻¹ * g * σ`. -/
theorem SymmetryBreakingFixedPointRepresentable_conjugate {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hG : SymmetryBreakingFixedPointRepresentable G) :
    SymmetryBreakingFixedPointRepresentable
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) :=
  SymmetryBreakingFixedPointRepresentable_conjMap G σ⁻¹ hG

theorem SymmetryBreakingFixedPointRepresentable_conjugate_iff {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    SymmetryBreakingFixedPointRepresentable
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) ↔ SymmetryBreakingFixedPointRepresentable G :=
  SymmetryBreakingFixedPointRepresentable_conjMap_iff G σ⁻¹

end BooleanFixedPointSymmetry

import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.SourceStabilizerTargetSupply
import PermGroupBoolean.Q2fpf.MarkerCompatibleOvergroupIntersection
import PermGroupBoolean.Q2fpf.LowerShadowStorage
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BoolSeq
open LowerShadowStorage
open scoped Matrix BigOperators

noncomputable section

/-- Base field for L09. -/
abbrev L09F3 := ZMod 3

/-- Vector carrier `F₃²` for L09. -/
abbrev L09V := L09F3 × L09F3

private theorem card_l09V : Fintype.card L09V = 9 := by
  simp [L09V, L09F3]

private theorem l09f3_neg_eq_mul_two (x : L09F3) : -x = x * 2 := by
  have hm1 : (-1 : L09F3) = 2 := by decide
  calc
    -x = (-1 : L09F3) * x := by ring
    _ = 2 * x := by rw [hm1]
    _ = x * 2 := by ring

private theorem l09f3_mul_two_eq_neg (x : L09F3) : x * 2 = -x := by
  simpa [mul_comm] using (l09f3_neg_eq_mul_two x).symm

/-- Fixed relabelling `F₃² ≃ Fin 9` used by the production ground. -/
noncomputable def l09_vEquivFin9 : L09V ≃ Fin 9 :=
  (Fintype.equivFin L09V).trans (finCongr card_l09V)

abbrev l09_point : Fin 9 ≃ L09V := l09_vEquivFin9.symm
abbrev l09_coord : L09V ≃ Fin 9 := l09_vEquivFin9

@[simp] theorem l09_point_coord (v : L09V) : l09_point (l09_coord v) = v := by
  simp [l09_point, l09_coord]

@[simp] theorem l09_coord_point (i : Fin 9) : l09_coord (l09_point i) = i := by
  simp [l09_point, l09_coord]

private theorem l09_rightAct_injective (σ : Equiv.Perm (Fin 9)) :
    Function.Injective (fun x : BoolSeq 9 => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa [BoolSeq.rightAct] using h

/-- Relabel a permutation on `F₃²` to the production carrier `Fin 9`. -/
noncomputable def l09_relabel (σ : Equiv.Perm L09V) : Equiv.Perm (Fin 9) :=
  l09_coord.symm.trans (σ.trans l09_coord)

/-- Pull a production-carrier permutation back to the literal `F₃²` points. -/
noncomputable def l09_unrelabel (σ : Equiv.Perm (Fin 9)) : Equiv.Perm L09V :=
  l09_coord.trans (σ.trans l09_point)

@[simp] theorem l09_point_relabel_apply (σ : Equiv.Perm L09V) (i : Fin 9) :
    l09_point (l09_relabel σ i) = σ (l09_point i) := by
  simp [l09_relabel, l09_point, l09_coord]

@[simp] theorem l09_unrelabel_apply (σ : Equiv.Perm (Fin 9)) (v : L09V) :
    l09_unrelabel σ v = l09_point (σ (l09_coord v)) := by
  simp [l09_unrelabel, l09_point, l09_coord]

@[simp] theorem l09_relabel_unrelabel (σ : Equiv.Perm (Fin 9)) :
    l09_relabel (l09_unrelabel σ) = σ := by
  ext i
  simp [l09_relabel, l09_unrelabel, l09_point, l09_coord]

@[simp] theorem l09_unrelabel_relabel (σ : Equiv.Perm L09V) :
    l09_unrelabel (l09_relabel σ) = σ := by
  ext v <;> simp [l09_unrelabel_apply, l09_point_relabel_apply]

@[simp] theorem l09_unrelabel_inv (σ : Equiv.Perm (Fin 9)) :
    l09_unrelabel σ⁻¹ = (l09_unrelabel σ)⁻¹ := by
  ext v <;> simp [l09_unrelabel, l09_point, l09_coord]

@[simp] theorem l09_relabel_mul (σ τ : Equiv.Perm L09V) :
    l09_relabel (σ * τ) = l09_relabel σ * l09_relabel τ := by
  ext i
  simp [l09_relabel]

/-- Characteristic row of a finite subset of `F₃²`, viewed on `Fin 9`. -/
def l09_rowOfFinset (S : Finset L09V) : BoolSeq 9 :=
  fun i => decide (l09_point i ∈ S)

@[simp] theorem l09_rowOfFinset_apply_coord (S : Finset L09V) (v : L09V) :
    l09_rowOfFinset S (l09_coord v) = decide (v ∈ S) := by
  simp [l09_rowOfFinset]

theorem l09_rowOfFinset_rightAct
    (S : Finset L09V) (σ : Equiv.Perm (Fin 9)) :
    (l09_rowOfFinset S).rightAct σ =
      l09_rowOfFinset (S.image (l09_unrelabel σ⁻¹)) := by
  funext i
  have himage :
      l09_point i ∈ S.image (l09_unrelabel σ⁻¹) ↔ l09_point (σ i) ∈ S := by
    constructor
    · intro h
      rw [Finset.mem_image] at h
      rcases h with ⟨v, hvS, hvEq⟩
      have hvEq' : v = l09_point (σ i) := by
        have := congrArg (l09_unrelabel σ) hvEq
        simpa [l09_unrelabel, l09_point, l09_coord] using this
      simpa [hvEq'] using hvS
    · intro hσi
      exact Finset.mem_image.mpr ⟨l09_point (σ i), hσi, by
        ext <;> simp [l09_unrelabel, l09_point, l09_coord]⟩
  change decide (l09_point (σ i) ∈ S) =
    decide (l09_point i ∈ S.image (l09_unrelabel σ⁻¹))
  by_cases hσi : l09_point (σ i) ∈ S
  · have hi : l09_point i ∈ S.image (l09_unrelabel σ⁻¹) := himage.mpr hσi
    have hleft : decide (l09_point (σ i) ∈ S) = true := decide_eq_true hσi
    have hright : decide (l09_point i ∈ S.image (l09_unrelabel σ⁻¹)) = true := decide_eq_true hi
    exact hleft.trans hright.symm
  · have hi : l09_point i ∉ S.image (l09_unrelabel σ⁻¹) := by
      intro h
      exact hσi (himage.mp h)
    have hleft : decide (l09_point (σ i) ∈ S) = false := decide_eq_false_iff_not.mpr hσi
    have hright : decide (l09_point i ∈ S.image (l09_unrelabel σ⁻¹)) = false := decide_eq_false_iff_not.mpr hi
    exact hleft.trans hright.symm

private theorem l09_rowOfFinset_injective :
    Function.Injective l09_rowOfFinset := by
  intro S T hST
  apply Finset.ext
  intro v
  have hv := congrFun hST (l09_coord v)
  simp [l09_rowOfFinset] at hv ⊢
  exact hv

private theorem l09_eraseBit_rowOfFinset
    (S : Finset L09V) {v : L09V} (hv : v ∈ S) :
    eraseBit (l09_rowOfFinset S) (l09_coord v) =
      l09_rowOfFinset (S.erase v) := by
  funext i
  by_cases hi : l09_point i = v
  · subst hi
    simp [eraseBit, l09_rowOfFinset, hv]
  · have hineq : i ≠ l09_coord v := by
      intro hEq
      apply hi
      simpa [hEq]
    by_cases hS : l09_point i ∈ S
    · have hErase : l09_point i ∈ S.erase v := by
        simp [Finset.mem_erase, hi, hS]
      simp [eraseBit, hineq, l09_rowOfFinset, hS, hErase]
    · have hErase : l09_point i ∉ S.erase v := by
        simp [Finset.mem_erase, hS]
      simp [eraseBit, hineq, l09_rowOfFinset, hS, hErase]

private theorem l09_lowerShadowOf_rowOfFinset_iff
    {S T : Finset L09V} :
    LowerShadowOf (l09_rowOfFinset T) (l09_rowOfFinset S) ↔
      ∃ v ∈ S, T = S.erase v := by
  constructor
  · rintro ⟨i, hi, hEq⟩
    have hvS : l09_point i ∈ S := by
      simpa [l09_rowOfFinset] using hi
    refine ⟨l09_point i, hvS, ?_⟩
    apply l09_rowOfFinset_injective
    calc
      l09_rowOfFinset T = eraseBit (l09_rowOfFinset S) i := hEq
      _ = l09_rowOfFinset (S.erase (l09_point i)) := by
            simpa using l09_eraseBit_rowOfFinset S hvS
  · rintro ⟨v, hvS, rfl⟩
    refine ⟨l09_coord v, ?_, ?_⟩
    · simpa [l09_rowOfFinset] using hvS
    · simpa using (l09_eraseBit_rowOfFinset S hvS).symm

abbrev l09_GL2 := GL (Fin 2) L09F3

/-- Determinant homomorphism on the literal linear part `GL(2,3)`. -/
abbrev l09_linearDetHom : l09_GL2 →* L09F3ˣ := Matrix.GeneralLinearGroup.det

/-- Linear action of `GL(2,3)` on `F₃²` (pair carrier). -/
def l09_linApply (g : l09_GL2) (v : L09V) : L09V :=
  (g 0 0 * v.1 + g 0 1 * v.2,
    g 1 0 * v.1 + g 1 1 * v.2)

@[simp] theorem l09_linApply_zero (g : l09_GL2) :
    l09_linApply g (0, 0) = (0, 0) := by
  simp [l09_linApply]

theorem l09_linApply_add (g : l09_GL2) (v w : L09V) :
    l09_linApply g (v + w) = l09_linApply g v + l09_linApply g w := by
  ext <;> simp [l09_linApply, mul_add, add_assoc, add_left_comm, add_comm]

theorem l09_linApply_neg (g : l09_GL2) (v : L09V) :
    l09_linApply g (-v) = -l09_linApply g v := by
  ext <;> simp [l09_linApply] <;> ring

theorem l09_linApply_sub (g : l09_GL2) (v w : L09V) :
    l09_linApply g (v - w) = l09_linApply g v - l09_linApply g w := by
  rw [sub_eq_add_neg, l09_linApply_add, l09_linApply_neg, sub_eq_add_neg]

theorem l09_linApply_mul (g h : l09_GL2) (v : L09V) :
    l09_linApply (g * h) v = l09_linApply g (l09_linApply h v) := by
  ext <;>
  simp [l09_linApply, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul,
    add_assoc, add_left_comm, add_comm] <;> ring

@[simp] theorem l09_linApply_one (v : L09V) :
    l09_linApply (1 : l09_GL2) v = v := by
  ext <;> simp [l09_linApply]

/-- Affine map `v ↦ g•v + t` as a permutation of `F₃²`. -/
def l09_affinePerm (g : l09_GL2) (t : L09V) : Equiv.Perm L09V where
  toFun v := l09_linApply g v + t
  invFun v := l09_linApply g⁻¹ (v - t)
  left_inv := by
    intro v
    calc
      l09_linApply g⁻¹ (l09_linApply g v + t - t)
          = l09_linApply g⁻¹ (l09_linApply g v) := by simp
      _ = l09_linApply (g⁻¹ * g) v := by
            symm
            exact l09_linApply_mul g⁻¹ g v
      _ = v := by simp [l09_linApply_one]
  right_inv := by
    intro v
    calc
      l09_linApply g (l09_linApply g⁻¹ (v - t)) + t
          = l09_linApply (g * g⁻¹) (v - t) + t := by
              rw [l09_linApply_mul]
      _ = v - t + t := by simp [l09_linApply_one]
      _ = v := by abel_nf

/-- Affine permutation relabelled onto the production `Fin 9` ground. -/
def l09_affinePermFin9 (g : l09_GL2) (t : L09V) : Equiv.Perm (Fin 9) :=
  l09_relabel (l09_affinePerm g t)

@[simp] theorem l09_relabel_inv (σ : Equiv.Perm L09V) :
    l09_relabel σ⁻¹ = (l09_relabel σ)⁻¹ := by
  ext i
  simp [l09_relabel]

@[simp] theorem l09_relabel_one :
    l09_relabel (1 : Equiv.Perm L09V) = 1 := by
  ext i
  simp [l09_relabel]

@[simp] theorem l09_affinePerm_one_zero :
    l09_affinePerm (1 : l09_GL2) (0, 0) = 1 := by
  ext v <;> simp [l09_affinePerm, l09_linApply_one]

theorem l09_affinePerm_mul (g h : l09_GL2) (t s : L09V) :
    l09_affinePerm g t * l09_affinePerm h s =
      l09_affinePerm (g * h) (l09_linApply g s + t) := by
  ext v <;>
    simp [l09_affinePerm, l09_linApply_add, l09_linApply_mul,
      add_assoc, add_left_comm, add_comm] <;> ring_nf

theorem l09_affinePermFin9_mul (g h : l09_GL2) (t s : L09V) :
    l09_affinePermFin9 g t * l09_affinePermFin9 h s =
      l09_affinePermFin9 (g * h) (l09_linApply g s + t) := by
  rw [l09_affinePermFin9, l09_affinePermFin9, l09_affinePermFin9]
  rw [← l09_relabel_mul (l09_affinePerm g t) (l09_affinePerm h s), l09_affinePerm_mul]

theorem l09_affinePerm_inv (g : l09_GL2) (t : L09V) :
    (l09_affinePerm g t)⁻¹ =
      l09_affinePerm g⁻¹ (-l09_linApply g⁻¹ t) := by
  apply inv_eq_of_mul_eq_one_right
  calc
    l09_affinePerm g t * l09_affinePerm g⁻¹ (-l09_linApply g⁻¹ t)
        = l09_affinePerm (g * g⁻¹) (l09_linApply g (-l09_linApply g⁻¹ t) + t) := by
            simpa using l09_affinePerm_mul g g⁻¹ t (-l09_linApply g⁻¹ t)
    _ = l09_affinePerm (1 : l09_GL2) (0, 0) := by
          congr 1
          · simp
          · have hgt : l09_linApply g (l09_linApply g⁻¹ t) = t := by
              simpa [l09_linApply_one] using (l09_linApply_mul g g⁻¹ t).symm
            rw [l09_linApply_neg, hgt]
            ext <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ = 1 := by simp [l09_affinePerm_one_zero]

theorem l09_affinePermFin9_inv (g : l09_GL2) (t : L09V) :
    (l09_affinePermFin9 g t)⁻¹ =
      l09_affinePermFin9 g⁻¹ (-l09_linApply g⁻¹ t) := by
  rw [l09_affinePermFin9, l09_affinePermFin9]
  rw [← l09_relabel_inv (l09_affinePerm g t), l09_affinePerm_inv]

/-- Translation by `t` on `F₃²`. -/
def l09_translation (t : L09V) : Equiv.Perm L09V where
  toFun v := (v.1 + t.1, v.2 + t.2)
  invFun v := (v.1 - t.1, v.2 - t.2)
  left_inv := by
    intro v
    ext <;> simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  right_inv := by
    intro v
    ext <;> simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

/-- Linear generator `S : (x,y) ↦ (-y,x)` (determinant `+1`). -/
def l09_linS : Equiv.Perm L09V where
  toFun v := (-v.2, v.1)
  invFun v := (v.2, -v.1)
  left_inv := by intro v; ext <;> simp
  right_inv := by intro v; ext <;> simp

/-- Linear generator `T : (x,y) ↦ (x+y,y)` (determinant `+1`). -/
def l09_linT : Equiv.Perm L09V where
  toFun v := (v.1 + v.2, v.2)
  invFun v := (v.1 - v.2, v.2)
  left_inv := by
    intro v
    ext <;> simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  right_inv := by
    intro v
    ext <;> simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

/-- Determinant-`-1` reflection `R : (x,y) ↦ (-x,y)`. -/
def l09_linR : Equiv.Perm L09V where
  toFun v := (-v.1, v.2)
  invFun v := (-v.1, v.2)
  left_inv := by intro v; ext <;> simp
  right_inv := by intro v; ext <;> simp

private theorem l09_linR_involutive : Function.Involutive l09_linR := by
  intro v
  ext <;> simp [l09_linR]

/-- Translation generator set on the production `Fin 9` carrier. -/
def l09_translationGenerators : Set (Equiv.Perm (Fin 9)) :=
  {σ | ∃ t : L09V, σ = l09_affinePermFin9 1 t}

/-- Literal L09-ASL(2,3) generator set (`translations + S + T`) on `Fin 9`. -/
def l09_asl23_generators : Set (Equiv.Perm (Fin 9)) :=
  l09_translationGenerators ∪ {l09_relabel l09_linS, l09_relabel l09_linT}

/-- Ambient literal L09-AGL(2,3) generator set (`ASL generators + R`). -/
def l09_agl23_generators : Set (Equiv.Perm (Fin 9)) :=
  l09_asl23_generators ∪ {l09_relabel l09_linR}

/-- Full literal affine subgroup on `Fin 9`: all maps `v ↦ g•v+t`
with `g ∈ GL(2,3)`. This is the production `AGL(2,3)` carrier. -/
def l09_agl23_G : Subgroup (Equiv.Perm (Fin 9)) where
  carrier := {σ | ∃ g : l09_GL2, ∃ t : L09V, σ = l09_affinePermFin9 g t}
  one_mem' := by
    refine ⟨1, (0, 0), ?_⟩
    simp [l09_affinePermFin9, l09_affinePerm_one_zero]
  mul_mem' := by
    intro σ τ hσ hτ
    rcases hσ with ⟨g, t, rfl⟩
    rcases hτ with ⟨h, s, rfl⟩
    exact ⟨g * h, l09_linApply g s + t, l09_affinePermFin9_mul g h t s⟩
  inv_mem' := by
    intro σ hσ
    rcases hσ with ⟨g, t, rfl⟩
    exact ⟨g⁻¹, -l09_linApply g⁻¹ t, l09_affinePermFin9_inv g t⟩

/-- Affine determinant witness predicate on `Fin 9` literals. -/
def l09_affineDetEq (σ : Equiv.Perm (Fin 9)) (u : L09F3ˣ) : Prop :=
  ∃ g : l09_GL2, ∃ t : L09V,
    σ = l09_affinePermFin9 g t ∧ l09_linearDetHom g = u

/-- Determinant-one affine subgroup on the same `Fin 9` ground.
This is the literal `F₃² ⋊ SL(2,3)` interface. -/
def l09_asl23_G : Subgroup (Equiv.Perm (Fin 9)) where
  carrier := {σ | l09_affineDetEq σ 1}
  one_mem' := by
    refine ⟨1, (0, 0), ?_, ?_⟩
    · simp [l09_affinePermFin9, l09_affinePerm_one_zero]
    · simp [l09_linearDetHom]
  mul_mem' := by
    intro σ τ hσ hτ
    rcases hσ with ⟨g, t, rfl, hg⟩
    rcases hτ with ⟨h, s, rfl, hh⟩
    refine ⟨g * h, l09_linApply g s + t, l09_affinePermFin9_mul g h t s, ?_⟩
    simpa [l09_linearDetHom, hg, hh] using (l09_linearDetHom.map_mul g h)
  inv_mem' := by
    intro σ hσ
    rcases hσ with ⟨g, t, rfl, hg⟩
    refine ⟨g⁻¹, -l09_linApply g⁻¹ t, l09_affinePermFin9_inv g t, ?_⟩
    have hginv : l09_linearDetHom g⁻¹ = 1 := by
      have hinv := congrArg Inv.inv hg
      simpa [l09_linearDetHom] using hinv
    exact hginv

/-- Determinant-one affine elements are affine elements. -/
theorem l09_asl23_G_le_agl23_G : l09_asl23_G ≤ l09_agl23_G := by
  intro σ hσ
  rcases hσ with ⟨g, t, hEq, -⟩
  exact ⟨g, t, hEq⟩

/-- `AGL` membership is exactly "has an affine `(g,t)` witness". -/
theorem l09_mem_agl23_iff_affine (σ : Equiv.Perm (Fin 9)) :
    σ ∈ l09_agl23_G ↔ ∃ g : l09_GL2, ∃ t : L09V, σ = l09_affinePermFin9 g t := Iff.rfl

/-- `ASL` membership is definitionally determinant-one affine witness. -/
theorem l09_mem_asl23_iff_affineDetEq_one (σ : Equiv.Perm (Fin 9)) :
    σ ∈ l09_asl23_G ↔ l09_affineDetEq σ 1 := Iff.rfl

/-- `ASL` membership is exactly "affine + determinant one". -/
theorem l09_mem_asl23_iff_affine_det_one (σ : Equiv.Perm (Fin 9)) :
    σ ∈ l09_asl23_G ↔ σ ∈ l09_agl23_G ∧ l09_affineDetEq σ 1 := by
  constructor
  · intro hσ
    exact ⟨l09_asl23_G_le_agl23_G hσ, hσ⟩
  · intro hσ
    exact hσ.2

/-- `det(R) = -1` in `F₃` for the chosen reflection. -/
theorem l09_linR_det_eq_neg_one :
    ((-1 : L09F3) * (1 : L09F3) - (0 : L09F3) * (0 : L09F3)) = (-1 : L09F3) := by
  norm_num

/-- Linear `GL(2,3)` representative of the reflection matrix `diag(-1,1)`. -/
private noncomputable def l09_glR : l09_GL2 :=
  Matrix.GeneralLinearGroup.mk'' !![-1, 0; 0, 1] <|
    isUnit_iff_ne_zero.mpr <| by
      simpa [Matrix.det_fin_two] using (show (-1 : L09F3) ≠ 0 by decide)

private theorem l09_linApply_glR (v : L09V) :
    l09_linApply l09_glR v = (-v.1, v.2) := by
  ext <;> simp [l09_linApply, l09_glR]

private theorem l09_affinePerm_glR_zero_eq_linR :
    l09_affinePerm l09_glR (0, 0) = l09_linR := by
  ext v <;> simp [l09_affinePerm, l09_linApply_glR, l09_linR]

/-- The reflection has affine determinant witness `-1`. -/
theorem l09_reflection_affineDetEq_negOne :
    l09_affineDetEq (l09_relabel l09_linR) (-1) := by
  refine ⟨l09_glR, (0, 0), ?_, ?_⟩
  · simpa [l09_affinePermFin9, l09_affinePerm_glR_zero_eq_linR]
  · ext
    simp [l09_linearDetHom, l09_glR, Matrix.det_fin_two]

/-- The relabelled reflection belongs to ambient AGL by construction. -/
theorem l09_reflection_mem_agl23 :
    l09_relabel l09_linR ∈ l09_agl23_G := by
  rcases l09_reflection_affineDetEq_negOne with ⟨g, t, hEq, -⟩
  exact ⟨g, t, hEq⟩

/-- Blueprint base points on `F₃²`. -/
def l09_v0 : L09V := (0, 0)
def l09_e1 : L09V := (1, 0)
def l09_negE1 : L09V := (-1, 0)
def l09_e2 : L09V := (0, 1)
def l09_q0 : L09V := (1, 1)

/-- `L0 = {0, e1, -e1}`. -/
def l09_L0 : Finset L09V := {l09_v0, l09_e1, l09_negE1}

/-- `A0 = L0 ∪ {e2}`. -/
def l09_A0 : Finset L09V := insert l09_e2 l09_L0

/-- Base source row on the production ground. -/
def l09_A0Row : BoolSeq 9 := l09_rowOfFinset l09_A0

/-- Orientation anchor row `q0 = e1 + e2`. -/
def l09_q0Row : BoolSeq 9 := l09_rowOfFinset ({l09_q0} : Finset L09V)

private theorem l09_linR_preserves_A0_mem (v : L09V) :
    v ∈ l09_A0 ↔ l09_linR v ∈ l09_A0 := by
  have hforward : ∀ w : L09V, w ∈ l09_A0 → l09_linR w ∈ l09_A0 := by
    intro w hw
    simp [l09_A0, l09_L0, l09_v0, l09_e1, l09_negE1, l09_e2, l09_linR] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl <;> simp [l09_linR, l09_v0, l09_e1, l09_negE1, l09_e2]
  constructor
  · intro hv
    exact hforward v hv
  · intro hv
    have hBack : l09_linR (l09_linR v) ∈ l09_A0 := hforward (l09_linR v) hv
    simpa [l09_linR_involutive v] using hBack

private theorem l09_row_rightAct_eq_of_mem_iff
    (S : Finset L09V) (σ : Equiv.Perm L09V)
    (hS : ∀ v : L09V, v ∈ S ↔ σ v ∈ S) :
    (l09_rowOfFinset S).rightAct (l09_relabel σ) = l09_rowOfFinset S := by
  funext i
  by_cases hmem : l09_point i ∈ S
  · have hmem' : σ (l09_point i) ∈ S := (hS (l09_point i)).1 hmem
    simp [l09_rowOfFinset, l09_point_relabel_apply, hmem, hmem']
  · have hmem' : σ (l09_point i) ∉ S := by
      intro hs
      exact hmem ((hS (l09_point i)).2 hs)
    simp [l09_rowOfFinset, l09_point_relabel_apply, hmem, hmem']

/-- The determinant-`-1` reflection preserves the base line-plus-offpoint source `A0`. -/
theorem l09_A0Row_rightAct_reflection :
    l09_A0Row.rightAct (l09_relabel l09_linR) = l09_A0Row := by
  simpa [l09_A0Row] using
    l09_row_rightAct_eq_of_mem_iff l09_A0 l09_linR l09_linR_preserves_A0_mem

private theorem l09_q0_moved_by_linR : l09_linR l09_q0 ≠ l09_q0 := by
  intro h
  have hx : (-((1 : L09F3)) : L09F3) = (1 : L09F3) := by
    simpa [l09_q0, l09_linR] using congrArg Prod.fst h
  have hneq : (2 : L09F3) ≠ (1 : L09F3) := by decide
  have hx2 : ((2 : L09F3) = (1 : L09F3)) := by simpa using hx
  exact hneq hx2

/-- The determinant-`-1` reflection does **not** stabilize the orientation anchor `q0`. -/
theorem l09_q0Row_rightAct_reflection_ne :
    l09_q0Row.rightAct (l09_relabel l09_linR) ≠ l09_q0Row := by
  intro hEq
  have hAt : (l09_q0Row.rightAct (l09_relabel l09_linR)) (l09_coord l09_q0) =
      l09_q0Row (l09_coord l09_q0) := congrFun hEq (l09_coord l09_q0)
  have hLeft : (l09_q0Row.rightAct (l09_relabel l09_linR)) (l09_coord l09_q0) = false := by
    simp [l09_q0Row, l09_rowOfFinset, l09_point_relabel_apply, l09_q0_moved_by_linR]
  have hRight : l09_q0Row (l09_coord l09_q0) = true := by
    simp [l09_q0Row, l09_rowOfFinset]
  rw [hLeft, hRight] at hAt
  exact Bool.false_ne_true hAt

private theorem l09_reflection_mul_self :
    (l09_relabel l09_linR) * (l09_relabel l09_linR) = 1 := by
  ext i
  simp [l09_relabel, l09_linR]

/-- Reflection is in the stabilizer of the singleton relation `{A0Row}`. -/
theorem l09_reflection_mem_relationStabilizer_A0 :
    l09_relabel l09_linR ∈ relationStabilizer ({l09_A0Row} : Set (BoolSeq 9)) := by
  intro A
  constructor
  · intro hA
    rcases Set.mem_singleton_iff.mp hA with rfl
    exact Set.mem_singleton_iff.mpr l09_A0Row_rightAct_reflection
  · intro hA
    have hEq : A.rightAct (l09_relabel l09_linR) = l09_A0Row := by
      exact Set.mem_singleton_iff.mp hA
    have hAct :
        (A.rightAct (l09_relabel l09_linR)).rightAct (l09_relabel l09_linR) =
          l09_A0Row.rightAct (l09_relabel l09_linR) := by
      simpa using congrArg (fun x => x.rightAct (l09_relabel l09_linR)) hEq
    rw [← BoolSeq.rightAct_mul, l09_reflection_mul_self, BoolSeq.rightAct_one_perm,
      l09_A0Row_rightAct_reflection] at hAct
    exact Set.mem_singleton_iff.mpr hAct

/-- Reflection is excluded by the orientation tail `{q0Row}`. -/
theorem l09_reflection_not_mem_relationStabilizer_q0 :
    l09_relabel l09_linR ∉ relationStabilizer ({l09_q0Row} : Set (BoolSeq 9)) := by
  intro h
  have hfix : l09_q0Row.rightAct (l09_relabel l09_linR) = l09_q0Row :=
    (h l09_q0Row).1 (by simp)
  exact l09_q0Row_rightAct_reflection_ne hfix

/-- Alternating form on `F₃²`. -/
def l09_orient (u v : L09V) : L09F3 := u.1 * v.2 - u.2 * v.1

private theorem l09_sq_eq_one_of_ne_zero {a : L09F3} (ha : a ≠ 0) :
    a ^ 2 = 1 := by
  fin_cases a
  · cases (ha rfl)
  · decide
  · decide

/-- A deterministic positively oriented companion vector for any nonzero direction. -/
def l09_orientComp (d : L09V) : L09V :=
  if d.1 = 0 then (-d.2, 0) else (0, d.1)

private theorem l09_orient_orientComp_eq_one {d : L09V} (hd : d ≠ (0, 0)) :
    l09_orient d (l09_orientComp d) = 1 := by
  rcases d with ⟨a, b⟩
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      exact hd (by ext <;> simp [ha, hb])
    have hs : b * b = 1 := by
      simpa [pow_two] using l09_sq_eq_one_of_ne_zero hb
    simp [l09_orientComp, l09_orient, ha, hs]
  · have hs : a * a = 1 := by
      simpa [pow_two] using l09_sq_eq_one_of_ne_zero ha
    simp [l09_orientComp, l09_orient, ha, hs]

private noncomputable def l09_glOfBasis (u v : L09V) (h : l09_orient u v = 1) : l09_GL2 :=
  Matrix.GeneralLinearGroup.mk'' !![u.1, v.1; u.2, v.2] <|
    isUnit_iff_ne_zero.mpr <| by
      have hdet : Matrix.det !![u.1, v.1; u.2, v.2] = 1 := by
        simpa [Matrix.det_fin_two, l09_orient, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
          mul_comm, mul_left_comm, mul_assoc] using h
      rw [hdet]
      exact (show (1 : L09F3) ≠ 0 by decide)

private theorem l09_glOfBasis_det (u v : L09V) (h : l09_orient u v = 1) :
    l09_linearDetHom (l09_glOfBasis u v h) = 1 := by
  ext
  have hdet : Matrix.det !![u.1, v.1; u.2, v.2] = 1 := by
    simpa [Matrix.det_fin_two, l09_orient, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
      mul_comm, mul_left_comm, mul_assoc] using h
  simp [l09_glOfBasis, l09_linearDetHom, hdet]

private theorem l09_linApply_glOfBasis_e1 (u v : L09V) (h : l09_orient u v = 1) :
    l09_linApply (l09_glOfBasis u v h) l09_e1 = u := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  ext <;> simp [l09_linApply, l09_glOfBasis, l09_e1]

private theorem l09_linApply_glOfBasis_e2 (u v : L09V) (h : l09_orient u v = 1) :
    l09_linApply (l09_glOfBasis u v h) l09_e2 = v := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  ext <;> simp [l09_linApply, l09_glOfBasis, l09_e2]

private theorem l09_linApply_glOfBasis_negE1 (u v : L09V) (h : l09_orient u v = 1) :
    l09_linApply (l09_glOfBasis u v h) l09_negE1 = -u := by
  calc
    l09_linApply (l09_glOfBasis u v h) l09_negE1
        = l09_linApply (l09_glOfBasis u v h) (-l09_e1) := by
            simp [l09_negE1, l09_e1]
    _ = -l09_linApply (l09_glOfBasis u v h) l09_e1 := by
          simp [l09_linApply_neg]
    _ = -u := by rw [l09_linApply_glOfBasis_e1 u v h]

private theorem l09_linApply_e1 (g : l09_GL2) :
    l09_linApply g l09_e1 = ((g : Matrix (Fin 2) (Fin 2) L09F3) 0 0,
      (g : Matrix (Fin 2) (Fin 2) L09F3) 1 0) := by
  ext <;> simp [l09_linApply, l09_e1]

private theorem l09_linApply_e2 (g : l09_GL2) :
    l09_linApply g l09_e2 = ((g : Matrix (Fin 2) (Fin 2) L09F3) 0 1,
      (g : Matrix (Fin 2) (Fin 2) L09F3) 1 1) := by
  ext <;> simp [l09_linApply, l09_e2]

private theorem l09_linApply_negE1 (g : l09_GL2) :
    l09_linApply g l09_negE1 = -l09_linApply g l09_e1 := by
  calc
    l09_linApply g l09_negE1 = l09_linApply g (-l09_e1) := by
      simp [l09_negE1, l09_e1]
    _ = -l09_linApply g l09_e1 := by simp [l09_linApply_neg]

private theorem l09_orient_linApply_e1_e2 (g : l09_GL2) :
    l09_orient (l09_linApply g l09_e1) (l09_linApply g l09_e2) =
      ((l09_linearDetHom g : L09F3ˣ) : L09F3) := by
  simp [l09_orient, l09_linApply_e1, l09_linApply_e2, l09_linearDetHom, Matrix.det_fin_two]
  ring

private theorem l09_affinePerm_sub (g : l09_GL2) (t v w : L09V) :
    l09_affinePerm g t v - l09_affinePerm g t w = l09_linApply g (v - w) := by
  calc
    l09_affinePerm g t v - l09_affinePerm g t w
        = (l09_linApply g v + t) - (l09_linApply g w + t) := by rfl
    _ = l09_linApply g v - l09_linApply g w := by
          ext <;> simp [sub_eq_add_neg] <;> abel
    _ = l09_linApply g (v - w) := by
          symm
          exact l09_linApply_sub g v w

private theorem l09_affinePermFin9_eq_implies_det_eq
    {g h : l09_GL2} {t s : L09V}
    (hEq : l09_affinePermFin9 g t = l09_affinePermFin9 h s) :
    l09_linearDetHom g = l09_linearDetHom h := by
  have hV : ∀ v : L09V, l09_affinePerm g t v = l09_affinePerm h s v := by
    intro v
    have hv := congrArg (fun p : Equiv.Perm (Fin 9) => p (l09_coord v)) hEq
    have hv' := congrArg l09_point hv
    simpa [l09_affinePermFin9, l09_point_relabel_apply] using hv'
  have hE1 : l09_linApply g l09_e1 = l09_linApply h l09_e1 := by
    have hsub :
        l09_affinePerm g t l09_e1 - l09_affinePerm g t l09_v0 =
          l09_affinePerm h s l09_e1 - l09_affinePerm h s l09_v0 := by
      calc
        l09_affinePerm g t l09_e1 - l09_affinePerm g t l09_v0
            = l09_affinePerm h s l09_e1 - l09_affinePerm g t l09_v0 := by
                rw [hV l09_e1]
        _ = l09_affinePerm h s l09_e1 - l09_affinePerm h s l09_v0 := by
              rw [hV l09_v0]
    have hsub' := hsub
    rw [l09_affinePerm_sub, l09_affinePerm_sub] at hsub'
    simpa [l09_v0, sub_eq_add_neg] using hsub'
  have hE2 : l09_linApply g l09_e2 = l09_linApply h l09_e2 := by
    have hsub :
        l09_affinePerm g t l09_e2 - l09_affinePerm g t l09_v0 =
          l09_affinePerm h s l09_e2 - l09_affinePerm h s l09_v0 := by
      calc
        l09_affinePerm g t l09_e2 - l09_affinePerm g t l09_v0
            = l09_affinePerm h s l09_e2 - l09_affinePerm g t l09_v0 := by
                rw [hV l09_e2]
        _ = l09_affinePerm h s l09_e2 - l09_affinePerm h s l09_v0 := by
              rw [hV l09_v0]
    have hsub' := hsub
    rw [l09_affinePerm_sub, l09_affinePerm_sub] at hsub'
    simpa [l09_v0, sub_eq_add_neg] using hsub'
  apply Units.ext
  have hOrient :
      l09_orient (l09_linApply g l09_e1) (l09_linApply g l09_e2) =
        l09_orient (l09_linApply h l09_e1) (l09_linApply h l09_e2) := by
    simpa [hE1, hE2]
  simpa [l09_orient_linApply_e1_e2] using hOrient

/-- Affine determinant witness on the same permutation is unique. -/
theorem l09_affineDetEq_unique {σ : Equiv.Perm (Fin 9)} {u v : L09F3ˣ}
    (hu : l09_affineDetEq σ u) (hv : l09_affineDetEq σ v) :
    u = v := by
  rcases hu with ⟨g, t, hσg, hgu⟩
  rcases hv with ⟨h, s, hσh, hhv⟩
  have hEq : l09_affinePermFin9 g t = l09_affinePermFin9 h s := by
    simpa [hσg] using hσh
  have hdet : l09_linearDetHom g = l09_linearDetHom h :=
    l09_affinePermFin9_eq_implies_det_eq hEq
  calc
    u = l09_linearDetHom g := hgu.symm
    _ = l09_linearDetHom h := hdet
    _ = v := hhv

/-- Reflection is not in determinant-one affine subgroup. -/
theorem l09_reflection_not_mem_asl23 :
    l09_relabel l09_linR ∉ l09_asl23_G := by
  intro h
  have hdet := l09_affineDetEq_unique h l09_reflection_affineDetEq_negOne
  exact (by decide : (1 : L09F3ˣ) ≠ (-1 : L09F3ˣ)) hdet

/-- Any affine element with determinant `-1` is excluded from literal `ASL(2,3)`. -/
theorem l09_detMinusOne_not_mem_asl23 {σ : Equiv.Perm (Fin 9)}
    (hdetNeg : l09_affineDetEq σ (-1)) :
    σ ∉ l09_asl23_G := by
  intro hσ
  have hdet := l09_affineDetEq_unique hσ hdetNeg
  exact (by decide : (1 : L09F3ˣ) ≠ (-1 : L09F3ˣ)) hdet

/-- Ambient source family: orbit of `A0Row` under literal `AGL(2,3)` generators. -/
def l09_sourceFamily : Set (BoolSeq 9) :=
  BoolSeq.RightOrbit l09_agl23_G l09_A0Row

/-- Oriented source family: orbit of `A0Row` under literal `ASL(2,3)` generators. -/
def l09_orientedSourceFamily : Set (BoolSeq 9) :=
  BoolSeq.RightOrbit l09_asl23_G l09_A0Row

/-- The oriented source family is contained in the ambient line-plus-offpoint family. -/
theorem l09_orientedSourceFamily_subset_sourceFamily :
    l09_orientedSourceFamily ⊆ l09_sourceFamily := by
  intro x hx
  exact BoolSeq.rightOrbit_mono l09_asl23_G_le_agl23_G l09_A0Row hx

/-- `A0Row` itself belongs to both source families. -/
theorem l09_A0Row_mem_orientedSourceFamily : l09_A0Row ∈ l09_orientedSourceFamily :=
  BoolSeq.self_mem_rightOrbit _ _

theorem l09_A0Row_mem_sourceFamily : l09_A0Row ∈ l09_sourceFamily :=
  BoolSeq.self_mem_rightOrbit _ _

/-- Normalized ambient stabilizer used by the L09 orientation-tail cut. -/
noncomputable def l09_normalizedAmbientStabilizer :
    Subgroup (Equiv.Perm (Fin 9)) :=
  l09_agl23_G ⊓ relationStabilizer ({l09_A0Row} : Set (BoolSeq 9))

/-- Relation-side oriented tail stabilizer (kept as geometric side condition). -/
noncomputable def l09_orientedTailRelationStabilizer :
    Subgroup (Equiv.Perm (Fin 9)) :=
  l09_normalizedAmbientStabilizer ⊓
    relationStabilizer ({l09_q0Row} : Set (BoolSeq 9))

/-- Exact structural orientation tail stabilizer:
normalized ambient affine stabilizer intersected with determinant-one affine subgroup. -/
noncomputable def l09_orientedTailStabilizer :
    Subgroup (Equiv.Perm (Fin 9)) :=
  l09_normalizedAmbientStabilizer ⊓ l09_asl23_G

/-- Exact stabilizer theorem for the structural L09 orientation tail cone. -/
theorem l09_orientedTailStabilizer_exact :
    l09_orientedTailStabilizer =
      l09_normalizedAmbientStabilizer ⊓ l09_asl23_G := rfl

/-- The concrete determinant-`-1` reflection is an ambient/source stabilizer. -/
theorem l09_reflection_mem_normalizedAmbientStabilizer :
    l09_relabel l09_linR ∈ l09_normalizedAmbientStabilizer := by
  exact ⟨l09_reflection_mem_agl23, l09_reflection_mem_relationStabilizer_A0⟩

/-- Any det=`-1` affine element is excluded by the structural orientation tail. -/
theorem l09_detMinusOne_not_mem_orientedTailStabilizer
    {σ : Equiv.Perm (Fin 9)}
    (hdetNeg : l09_affineDetEq σ (-1)) :
    σ ∉ l09_orientedTailStabilizer := by
  intro hσ
  have hdetOne : l09_affineDetEq σ 1 := hσ.2
  have hEq : (1 : L09F3ˣ) = (-1 : L09F3ˣ) := l09_affineDetEq_unique hdetOne hdetNeg
  exact (by decide : (1 : L09F3ˣ) ≠ (-1 : L09F3ˣ)) hEq

/-- The same reflection is excluded after adding the orientation tail. -/
theorem l09_reflection_not_mem_orientedTailStabilizer :
    l09_relabel l09_linR ∉ l09_orientedTailStabilizer := by
  exact l09_detMinusOne_not_mem_orientedTailStabilizer
    l09_reflection_affineDetEq_negOne

/-- Structural exclusion witness: ambient line-plus-offpoint stabilizer contains
determinant-`-1` elements, but the orientation tail removes them. -/
theorem l09_exists_detMinusOne_exclusion :
    ∃ σ : Equiv.Perm (Fin 9),
      σ ∈ l09_normalizedAmbientStabilizer ∧
      σ ∉ l09_orientedTailStabilizer := by
  refine ⟨l09_relabel l09_linR, l09_reflection_mem_normalizedAmbientStabilizer, ?_⟩
  exact l09_reflection_not_mem_orientedTailStabilizer

/-- Rank-one row for a single literal point. -/
def l09_pointRow (v : L09V) : BoolSeq 9 :=
  l09_rowOfFinset ({v} : Finset L09V)

@[simp] theorem l09_rowOfFinset_lambda (S : Finset L09V) :
    (l09_rowOfFinset S).lambda = S.map l09_coord.toEmbedding := by
  ext i
  simp [l09_rowOfFinset]

@[simp] theorem l09_pointRow_apply_coord (v w : L09V) :
    l09_pointRow v (l09_coord w) = decide (w = v) := by
  simp [l09_pointRow, l09_rowOfFinset]

@[simp] theorem l09_rank_pointRow (v : L09V) :
    rank (l09_pointRow v) = 1 := by
  simp [l09_pointRow, rank, l09_rowOfFinset_lambda]

@[simp] theorem l09_q0Row_eq_pointRow :
    l09_q0Row = l09_pointRow l09_q0 := rfl

@[simp] theorem l09_rank_A0Row :
    rank l09_A0Row = 4 := by
  rw [l09_A0Row, rank, l09_rowOfFinset_lambda, Finset.card_map]
  decide

private theorem l09_rank_complement (x : BoolSeq 9) :
    rank x.complement = 9 - rank x := by
  simpa [rank, BoolSeq.lambda_complement] using Finset.card_compl (x.lambda)

private theorem l09_A0_not_zero : l09_A0Row ≠ (BoolSeq.zero : BoolSeq 9) := by
  intro h
  have hMem : l09_A0Row (l09_coord l09_v0) = true := by
    simp [l09_A0Row, l09_rowOfFinset, l09_A0, l09_L0, l09_v0, l09_e1, l09_negE1, l09_e2]
  have hZero : (BoolSeq.zero : BoolSeq 9) (l09_coord l09_v0) = false := by
    simp [BoolSeq.zero]
  rw [h] at hMem
  rw [hZero] at hMem
  cases hMem

private theorem l09_A0_not_one : l09_A0Row ≠ (BoolSeq.one : BoolSeq 9) := by
  intro h
  have hMiss : l09_A0Row (l09_coord l09_q0) = false := by
    simp [l09_A0Row, l09_rowOfFinset, l09_q0, l09_A0, l09_L0,
      l09_v0, l09_e1, l09_negE1, l09_e2]
  rw [h] at hMiss
  simp [BoolSeq.one] at hMiss

private theorem l09_mem_A0_cases {v : L09V} (hv : v ∈ l09_A0) :
    v = l09_v0 ∨ v = l09_e1 ∨ v = l09_negE1 ∨ v = l09_e2 := by
  have h :
      v = l09_e2 ∨ v = l09_v0 ∨ v = l09_e1 ∨ v = l09_negE1 := by
    simpa [l09_A0, l09_L0, l09_v0, l09_e1, l09_negE1, l09_e2] using hv
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr <| Or.inr <| Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr <| Or.inl rfl
  · exact Or.inr <| Or.inr <| Or.inl rfl

private theorem l09_mem_L0_cases {v : L09V} (hv : v ∈ l09_L0) :
    v = l09_v0 ∨ v = l09_e1 ∨ v = l09_negE1 := by
  simpa [l09_L0, l09_v0, l09_e1, l09_negE1] using hv

private theorem l09_mem_L0_iff {v : L09V} :
    v ∈ l09_L0 ↔ v.2 = 0 := by
  constructor
  · intro hv
    rcases v with ⟨x, y⟩
    rcases (by
      simpa [l09_L0, l09_v0, l09_e1, l09_negE1] using hv :
        (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0)) with
      h | h | h
    · exact h.2
    · exact h.2
    · exact h.2
  · intro hv
    rcases v with ⟨x, y⟩
    have hneg : (-1 : L09F3) = 2 := by decide
    have hy : y = 0 := by simpa using hv
    subst y
    fin_cases x <;> simp [l09_L0, l09_v0, l09_e1, l09_negE1, hneg]

private theorem l09_mem_L0_of_mem_A0_of_ne_e2 {v : L09V}
    (hv : v ∈ l09_A0) (hvne : v ≠ l09_e2) :
    v ∈ l09_L0 := by
  rcases l09_mem_A0_cases hv with rfl | rfl | rfl | rfl
  · simp [l09_L0, l09_v0]
  · simp [l09_L0, l09_e1]
  · simp [l09_L0, l09_negE1]
  · exact False.elim (hvne rfl)

private theorem l09_eq_e2_of_mem_A0_of_second_ne_zero {v : L09V}
    (hv : v ∈ l09_A0) (hsec : v.2 ≠ 0) :
    v = l09_e2 := by
  rcases l09_mem_A0_cases hv with rfl | rfl | rfl | rfl
  · exact False.elim (hsec rfl)
  · exact False.elim (hsec rfl)
  · exact False.elim (hsec rfl)
  · rfl

private theorem l09_mem_iff_of_row_rightAct_eq
    (S : Finset L09V) (σ : Equiv.Perm L09V)
    (hσ : (l09_rowOfFinset S).rightAct (l09_relabel σ) = l09_rowOfFinset S)
    (v : L09V) :
    v ∈ S ↔ σ v ∈ S := by
  have hv := congrFun hσ (l09_coord v)
  by_cases hmem : v ∈ S <;> by_cases hmem' : σ v ∈ S <;>
    simp [l09_rowOfFinset, l09_point_relabel_apply, hmem, hmem'] at hv ⊢

private theorem l09_v0_ne_e1 : l09_v0 ≠ l09_e1 := by decide
private theorem l09_v0_ne_negE1 : l09_v0 ≠ l09_negE1 := by decide
private theorem l09_e1_ne_negE1 : l09_e1 ≠ l09_negE1 := by decide
private theorem l09_v0_ne_e2 : l09_v0 ≠ l09_e2 := by decide
private theorem l09_e1_ne_e2 : l09_e1 ≠ l09_e2 := by decide
private theorem l09_negE1_ne_e2 : l09_negE1 ≠ l09_e2 := by decide

private theorem l09_left_ne_zero_of_orient_eq_one {d c : L09V}
    (h : l09_orient d c = 1) : d ≠ (0, 0) := by
  intro hd
  rcases c with ⟨c1, c2⟩
  simp [l09_orient, hd] at h

private theorem l09_image_L0_glOfBasis (p d c : L09V)
    (h : l09_orient d c = 1) :
    l09_L0.image (l09_affinePerm (l09_glOfBasis d c h) p) =
      ({p, p + d, p - d} : Finset L09V) := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨v, hvL0, rfl⟩
    rcases l09_mem_L0_cases hvL0 with rfl | rfl | rfl
    · simp [l09_affinePerm, l09_v0, l09_linApply_zero, add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, l09_linApply_glOfBasis_e1, h, add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, l09_linApply_glOfBasis_negE1, h, sub_eq_add_neg,
        add_comm, add_left_comm, add_assoc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    rintro (rfl | rfl | rfl)
    · exact ⟨l09_v0, by simp [l09_L0, l09_v0], by
        simp [l09_affinePerm, l09_v0, l09_linApply_zero, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_e1, by simp [l09_L0, l09_e1], by
        simp [l09_affinePerm, l09_linApply_glOfBasis_e1, h, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_negE1, by simp [l09_L0, l09_negE1], by
        simp [l09_affinePerm, l09_linApply_glOfBasis_negE1, h, sub_eq_add_neg,
          add_comm, add_left_comm, add_assoc]⟩

private theorem l09_image_A0_glOfBasis (p d c : L09V)
    (h : l09_orient d c = 1) :
    l09_A0.image (l09_affinePerm (l09_glOfBasis d c h) p) =
      insert (p + c) ({p, p + d, p - d} : Finset L09V) := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨v, hvA0, rfl⟩
    rcases l09_mem_A0_cases hvA0 with rfl | rfl | rfl | rfl
    · simp [l09_affinePerm, l09_v0, l09_linApply_zero, add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, l09_linApply_glOfBasis_e1, h, add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, l09_linApply_glOfBasis_negE1, h, sub_eq_add_neg,
        add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, l09_linApply_glOfBasis_e2, h, add_comm, add_left_comm, add_assoc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨l09_e2, by simp [l09_A0, l09_e2], by
        simp [l09_affinePerm, l09_linApply_glOfBasis_e2, h, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_v0, by simp [l09_A0, l09_L0, l09_v0], by
        simp [l09_affinePerm, l09_v0, l09_linApply_zero, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_e1, by simp [l09_A0, l09_L0, l09_e1], by
        simp [l09_affinePerm, l09_linApply_glOfBasis_e1, h, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_negE1, by simp [l09_A0, l09_L0, l09_negE1], by
        simp [l09_affinePerm, l09_linApply_glOfBasis_negE1, h, sub_eq_add_neg,
          add_comm, add_left_comm, add_assoc]⟩

private theorem l09_sourceOrbit_linePlusPoint (p d c : L09V)
    (h : l09_orient d c = 1) :
    l09_rowOfFinset (insert (p + c) ({p, p + d, p - d} : Finset L09V)) ∈
      sourceOrbit l09_asl23_G l09_A0Row := by
  let g := l09_glOfBasis d c h
  let τ := l09_affinePerm g p
  let σ : Equiv.Perm (Fin 9) := (l09_relabel τ)⁻¹
  have hσ : σ ∈ l09_asl23_G := by
    dsimp [σ, τ, g]
    exact l09_asl23_G.inv_mem ⟨l09_glOfBasis d c h, p, rfl,
      l09_glOfBasis_det d c h⟩
  refine ⟨⟨σ, hσ⟩, ?_⟩
  dsimp [σ, τ, g]
  simpa [l09_A0Row, l09_image_A0_glOfBasis, h] using
    (l09_rowOfFinset_rightAct l09_A0 ((l09_relabel (l09_affinePerm (l09_glOfBasis d c h) p))⁻¹)).symm

private theorem l09_image_L0_affine (g : l09_GL2) (t : L09V) :
    l09_L0.image (l09_affinePerm g t) =
      ({t, t + l09_linApply g l09_e1, t - l09_linApply g l09_e1} : Finset L09V) := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨v, hvL0, rfl⟩
    rcases l09_mem_L0_cases hvL0 with rfl | rfl | rfl
    · simp [l09_affinePerm, l09_v0, l09_linApply_zero, add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, l09_linApply_negE1,
        sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    rintro (rfl | rfl | rfl)
    · exact ⟨l09_v0, by simp [l09_L0, l09_v0], by
        simp [l09_affinePerm, l09_v0, l09_linApply_zero, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_e1, by simp [l09_L0, l09_e1], by
        simp [l09_affinePerm, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_negE1, by simp [l09_L0, l09_negE1], by
        simp [l09_affinePerm, l09_linApply_negE1, sub_eq_add_neg,
          add_comm, add_left_comm, add_assoc]⟩

private theorem l09_image_A0_affine (g : l09_GL2) (t : L09V) :
    l09_A0.image (l09_affinePerm g t) =
      insert (t + l09_linApply g l09_e2)
        ({t, t + l09_linApply g l09_e1, t - l09_linApply g l09_e1} : Finset L09V) := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨v, hvA0, rfl⟩
    rcases l09_mem_A0_cases hvA0 with rfl | rfl | rfl | rfl
    · simp [l09_affinePerm, l09_v0, l09_linApply_zero, add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, l09_linApply_negE1, sub_eq_add_neg,
        add_comm, add_left_comm, add_assoc]
    · simp [l09_affinePerm, add_comm, add_left_comm, add_assoc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨l09_e2, by simp [l09_A0, l09_e2], by
        simp [l09_affinePerm, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_v0, by simp [l09_A0, l09_L0, l09_v0], by
        simp [l09_affinePerm, l09_v0, l09_linApply_zero, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_e1, by simp [l09_A0, l09_L0, l09_e1], by
        simp [l09_affinePerm, add_comm, add_left_comm, add_assoc]⟩
    · exact ⟨l09_negE1, by simp [l09_A0, l09_L0, l09_negE1], by
        simp [l09_affinePerm, l09_linApply_negE1, sub_eq_add_neg,
          add_comm, add_left_comm, add_assoc]⟩

private theorem l09_sourceOrbit_rank_four {x : BoolSeq 9}
    (hx : x ∈ sourceOrbit l09_asl23_G l09_A0Row) :
    rank x = 4 := by
  rcases hx with ⟨σ, rfl⟩
  calc
    rank (l09_A0Row.rightAct (σ : Equiv.Perm (Fin 9))) = rank l09_A0Row := by
      simpa using (rank_rightAct l09_A0Row (σ : Equiv.Perm (Fin 9)))
    _ = 4 := l09_rank_A0Row

private theorem l09_exists_linePlusPoint_of_mem_sourceOrbit {x : BoolSeq 9}
    (hx : x ∈ sourceOrbit l09_asl23_G l09_A0Row) :
    ∃ p d c : L09V,
      l09_orient d c = 1 ∧
      x = l09_rowOfFinset (insert (p + c) ({p, p + d, p - d} : Finset L09V)) := by
  rcases hx with ⟨σ, rfl⟩
  rcases σ.2 with ⟨g, t, hσ, hdet⟩
  refine ⟨-l09_linApply g⁻¹ t, l09_linApply g⁻¹ l09_e1, l09_linApply g⁻¹ l09_e2, ?_, ?_⟩
  · have hdetInv : l09_linearDetHom g⁻¹ = 1 := by
      have := congrArg Inv.inv hdet
      simpa [l09_linearDetHom] using this
    simpa [hdetInv] using l09_orient_linApply_e1_e2 g⁻¹
  · have hEqInv : (l09_affinePerm g t)⁻¹ = l09_affinePerm g⁻¹ (-l09_linApply g⁻¹ t) :=
      l09_affinePerm_inv g t
    simpa [l09_A0Row, hσ, l09_affinePermFin9, l09_unrelabel_inv, hEqInv, l09_image_A0_affine,
      add_comm, add_left_comm, add_assoc] using
      (l09_rowOfFinset_rightAct l09_A0 (l09_affinePermFin9 g t))

private theorem l09_sum_zero_triple_in_A0_subset_L0
    {u v w : L09V}
    (hu : u ∈ l09_A0) (hv : v ∈ l09_A0) (hw : w ∈ l09_A0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hsum : u + v + w = l09_v0) :
    u ∈ l09_L0 ∧ v ∈ l09_L0 ∧ w ∈ l09_L0 := by
  have huNe : u ≠ l09_e2 := by
    intro huE2
    subst u
    have hvL0 : v ∈ l09_L0 :=
      l09_mem_L0_of_mem_A0_of_ne_e2 hv (by intro h; exact huv h.symm)
    have hwL0 : w ∈ l09_L0 :=
      l09_mem_L0_of_mem_A0_of_ne_e2 hw (by intro h; exact huw h.symm)
    have hsnd := congrArg Prod.snd hsum
    have : (1 : L09F3) = 0 := by
      simpa [l09_v0, l09_e2, l09_mem_L0_iff.mp hvL0, l09_mem_L0_iff.mp hwL0,
        add_assoc, add_left_comm, add_comm] using hsnd
    exact (by decide : (1 : L09F3) ≠ 0) this
  have hvNe : v ≠ l09_e2 := by
    intro hvE2
    subst v
    have huL0 : u ∈ l09_L0 :=
      l09_mem_L0_of_mem_A0_of_ne_e2 hu (by intro h; exact huv h)
    have hwL0 : w ∈ l09_L0 :=
      l09_mem_L0_of_mem_A0_of_ne_e2 hw (by intro h; exact hvw h.symm)
    have hsnd := congrArg Prod.snd hsum
    have : (1 : L09F3) = 0 := by
      simpa [l09_v0, l09_e2, l09_mem_L0_iff.mp huL0, l09_mem_L0_iff.mp hwL0,
        add_assoc, add_left_comm, add_comm] using hsnd
    exact (by decide : (1 : L09F3) ≠ 0) this
  have hwNe : w ≠ l09_e2 := by
    intro hwE2
    subst w
    have huL0 : u ∈ l09_L0 :=
      l09_mem_L0_of_mem_A0_of_ne_e2 hu (by intro h; exact huw h)
    have hvL0 : v ∈ l09_L0 :=
      l09_mem_L0_of_mem_A0_of_ne_e2 hv (by intro h; exact hvw h)
    have hsnd := congrArg Prod.snd hsum
    have : (1 : L09F3) = 0 := by
      simpa [l09_v0, l09_e2, l09_mem_L0_iff.mp huL0, l09_mem_L0_iff.mp hvL0,
        add_assoc, add_left_comm, add_comm] using hsnd
    exact (by decide : (1 : L09F3) ≠ 0) this
  exact ⟨l09_mem_L0_of_mem_A0_of_ne_e2 hu huNe,
    l09_mem_L0_of_mem_A0_of_ne_e2 hv hvNe,
    l09_mem_L0_of_mem_A0_of_ne_e2 hw hwNe⟩

private theorem l09_A0_stabilizer_in_asl_fixes_q0
    {σ : Equiv.Perm (Fin 9)}
    (hσG : σ ∈ l09_asl23_G)
    (hσA0 : l09_A0Row.rightAct σ = l09_A0Row) :
    l09_q0Row.rightAct σ = l09_q0Row := by
  rcases hσG with ⟨g, t, rfl, hgdet⟩
  have hA0mem : ∀ v : L09V, v ∈ l09_A0 ↔ l09_affinePerm g t v ∈ l09_A0 := by
    intro v
    exact l09_mem_iff_of_row_rightAct_eq l09_A0 (l09_affinePerm g t) hσA0 v
  have h0A : l09_affinePerm g t l09_v0 ∈ l09_A0 := (hA0mem l09_v0).1 (by
    simp [l09_A0, l09_L0, l09_v0])
  have h1A : l09_affinePerm g t l09_e1 ∈ l09_A0 := (hA0mem l09_e1).1 (by
    simp [l09_A0, l09_L0, l09_e1])
  have hneg1A : l09_affinePerm g t l09_negE1 ∈ l09_A0 := (hA0mem l09_negE1).1 (by
    simp [l09_A0, l09_L0, l09_negE1])
  have h01 : l09_affinePerm g t l09_v0 ≠ l09_affinePerm g t l09_e1 := by
    intro hEq
    exact l09_v0_ne_e1 ((l09_affinePerm g t).injective hEq)
  have h0neg1 : l09_affinePerm g t l09_v0 ≠ l09_affinePerm g t l09_negE1 := by
    intro hEq
    exact l09_v0_ne_negE1 ((l09_affinePerm g t).injective hEq)
  have h1neg1 : l09_affinePerm g t l09_e1 ≠ l09_affinePerm g t l09_negE1 := by
    intro hEq
    exact l09_e1_ne_negE1 ((l09_affinePerm g t).injective hEq)
  have hsum :
      l09_affinePerm g t l09_v0 +
        l09_affinePerm g t l09_e1 +
        l09_affinePerm g t l09_negE1 = l09_v0 := by
    have hlinNeg : l09_linApply g l09_negE1 = -l09_linApply g l09_e1 := by
      simpa [l09_negE1, l09_e1] using l09_linApply_neg g l09_e1
    ext
    · calc
        (l09_affinePerm g t l09_v0 +
            l09_affinePerm g t l09_e1 +
            l09_affinePerm g t l09_negE1).1
            = t.1 + (t.1 + t.1) := by
                simp [l09_affinePerm, l09_v0, hlinNeg, l09_linApply_zero,
                  add_assoc, add_left_comm, add_comm]
        _ = t.1 * 3 := by ring
        _ = 0 := by
              have hthree : (3 : L09F3) = 0 := by decide
              simpa [hthree]
    · calc
        (l09_affinePerm g t l09_v0 +
            l09_affinePerm g t l09_e1 +
            l09_affinePerm g t l09_negE1).2
            = t.2 + (t.2 + t.2) := by
                simp [l09_affinePerm, l09_v0, hlinNeg, l09_linApply_zero,
                  add_assoc, add_left_comm, add_comm]
        _ = t.2 * 3 := by ring
        _ = 0 := by
              have hthree : (3 : L09F3) = 0 := by decide
              simpa [hthree]
  have h0L0 : l09_affinePerm g t l09_v0 ∈ l09_L0 := by
    exact (l09_sum_zero_triple_in_A0_subset_L0 h0A h1A hneg1A h01 h0neg1 h1neg1 hsum).1
  have htL0 : t ∈ l09_L0 := by
    have h0eq : l09_affinePerm g t l09_v0 = t := by
      simp [l09_affinePerm, l09_v0, l09_linApply_zero]
    rw [h0eq] at h0L0
    exact h0L0
  have htSecond : t.2 = 0 := l09_mem_L0_iff.mp htL0
  have h1L0 : l09_affinePerm g t l09_e1 ∈ l09_L0 := by
    exact (l09_sum_zero_triple_in_A0_subset_L0 h0A h1A hneg1A h01 h0neg1 h1neg1 hsum).2.1
  have hge1Second : (l09_linApply g l09_e1).2 = 0 := by
    have hsec1 := l09_mem_L0_iff.mp h1L0
    simpa [l09_affinePerm, htSecond] using hsec1
  have hge1Nonzero : l09_linApply g l09_e1 ≠ l09_v0 := by
    intro hZero
    apply h01
    simp [l09_affinePerm, l09_v0, hZero]
  have hσe2A : l09_affinePerm g t l09_e2 ∈ l09_A0 := (hA0mem l09_e2).1 (by
    simp [l09_A0, l09_e2])
  have hdetOneVal :
      ((l09_linearDetHom g : L09F3ˣ) : L09F3) = 1 := by
    simpa [hgdet]
  have horient : l09_orient (l09_linApply g l09_e1) (l09_linApply g l09_e2) = 1 := by
    simpa [hdetOneVal] using l09_orient_linApply_e1_e2 g
  have hge2SecondNonzero : (l09_linApply g l09_e2).2 ≠ 0 := by
    intro hZero
    have hEqZero : (0 : L09F3) = 1 := by
      simpa [l09_orient, hge1Second, hZero] using horient
    exact (by decide : (0 : L09F3) ≠ 1) hEqZero
  have hσe2Eq : l09_affinePerm g t l09_e2 = l09_e2 := by
    apply l09_eq_e2_of_mem_A0_of_second_ne_zero hσe2A
    simpa [l09_affinePerm, htSecond] using hge2SecondNonzero
  have hge2Second : (l09_linApply g l09_e2).2 = 1 := by
    have hsnd := congrArg Prod.snd hσe2Eq
    simpa [l09_affinePerm, l09_e2, htSecond] using hsnd
  have hge1First : (l09_linApply g l09_e1).1 = 1 := by
    simpa [l09_orient, hge1Second, hge2Second] using horient
  have hge1Eq : l09_linApply g l09_e1 = l09_e1 := by
    have hge1First' : ((g : Matrix (Fin 2) (Fin 2) L09F3) 0 0) = 1 := by
      simpa [l09_linApply_e1] using hge1First
    have hge1Second' : ((g : Matrix (Fin 2) (Fin 2) L09F3) 1 0) = 0 := by
      simpa [l09_linApply_e1] using hge1Second
    rw [l09_linApply_e1, l09_e1]
    exact Prod.ext hge1First' hge1Second'
  have hq0Fix : l09_affinePerm g t l09_q0 = l09_q0 := by
    have hσe2Eq' : l09_linApply g l09_e2 + t = l09_e2 := by
      simpa [l09_affinePerm] using hσe2Eq
    calc
      l09_affinePerm g t l09_q0
          = l09_linApply g (l09_e1 + l09_e2) + t := by rfl
      _ = l09_linApply g l09_e1 + (l09_linApply g l09_e2 + t) := by
            rw [l09_linApply_add]
            abel_nf
      _ = l09_e1 + l09_e2 := by rw [hge1Eq, hσe2Eq']
      _ = l09_q0 := by ext <;> simp [l09_q0, l09_e1, l09_e2]
  have hq0mem :
      ∀ v : L09V, v ∈ ({l09_q0} : Finset L09V) ↔
        l09_affinePerm g t v ∈ ({l09_q0} : Finset L09V) := by
    intro v
    constructor
    · intro hv
      simpa [Finset.mem_singleton.mp hv, hq0Fix]
    · intro hv
      have hEq : l09_affinePerm g t v = l09_q0 := by simpa using hv
      exact Finset.mem_singleton.mpr ((l09_affinePerm g t).injective (hEq.trans hq0Fix.symm))
  simpa [l09_q0Row] using
    l09_row_rightAct_eq_of_mem_iff ({l09_q0} : Finset L09V) (l09_affinePerm g t) hq0mem

/-- The orientation anchor `q0Row` is fixed by the determinant-one source stabilizer of `A0Row`. -/
noncomputable def l09_q0FixedTarget :
    FixedTargets l09_asl23_G l09_A0Row :=
  ⟨l09_q0Row, by
    intro σ hσ
    exact l09_A0_stabilizer_in_asl_fixes_q0 hσ.1 hσ.2⟩

private theorem l09_q0Row_ne_A0Row : l09_q0Row ≠ l09_A0Row := by
  intro h
  have hAt := congrFun h (l09_coord l09_q0)
  have hLeft : l09_q0Row (l09_coord l09_q0) = true := by
    simp [l09_q0Row, l09_rowOfFinset]
  have hRight : l09_A0Row (l09_coord l09_q0) = false := by
    simp [l09_A0Row, l09_rowOfFinset, l09_A0, l09_L0,
      l09_q0, l09_v0, l09_e1, l09_negE1, l09_e2]
  rw [hLeft, hRight] at hAt
  cases hAt

/-- The special source-orbit point label induced by the fixed target `q0Row`. -/
noncomputable def l09_orientedPointFPFLabel :
    SourceOrbitFPFLabel l09_asl23_G l09_A0Row :=
  sourceOrbitFPFLabelOfFixedTarget l09_q0FixedTarget l09_q0Row_ne_A0Row

/-- The total L09 oriented direct map: the rank-4 special source orbit goes to the
transported point label, all other inputs go to the Boolean complement lane. -/
noncomputable def l09_orientedDirectMap : BoolSeq 9 → BoolSeq 9 := by
  classical
  intro x
  by_cases hx : x ∈ sourceOrbit l09_asl23_G l09_A0Row
  · exact (l09_orientedPointFPFLabel.toSourceOrbitLabel.label x)
  · exact endpointComplement x

theorem l09_orientedDirectMap_of_mem_sourceOrbit
    {x : BoolSeq 9} (hx : x ∈ sourceOrbit l09_asl23_G l09_A0Row) :
    l09_orientedDirectMap x = l09_orientedPointFPFLabel.toSourceOrbitLabel.label x := by
  classical
  simp [l09_orientedDirectMap, hx]

theorem l09_orientedDirectMap_of_not_mem_sourceOrbit
    {x : BoolSeq 9} (hx : x ∉ sourceOrbit l09_asl23_G l09_A0Row) :
    l09_orientedDirectMap x = endpointComplement x := by
  classical
  simp [l09_orientedDirectMap, hx]

theorem l09_orientedDirectMap_eq_complement_of_not_mem_sourceOrbit
    {x : BoolSeq 9} (hx : x ∉ sourceOrbit l09_asl23_G l09_A0Row) :
    l09_orientedDirectMap x = x.complement := by
  rw [l09_orientedDirectMap_of_not_mem_sourceOrbit hx]
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simp [endpointComplement]
  · simp [endpointComplement, hx0]

theorem l09_orientedDirectMap_ne_complement_of_mem_sourceOrbit
    {x : BoolSeq 9} (hx : x ∈ sourceOrbit l09_asl23_G l09_A0Row) :
    l09_orientedDirectMap x ≠ x.complement := by
  intro hEq
  have hRankMap : rank (l09_orientedDirectMap x) = 1 := by
    rcases hx with ⟨σ, rfl⟩
    have hmem : l09_A0Row.rightAct (σ : Equiv.Perm (Fin 9)) ∈
        sourceOrbit l09_asl23_G l09_A0Row := ⟨σ, rfl⟩
    rw [l09_orientedDirectMap_of_mem_sourceOrbit hmem]
    rw [show l09_orientedPointFPFLabel.toSourceOrbitLabel
        = sourceOrbitLabelOfFixedTarget l09_q0FixedTarget by
          simp [l09_orientedPointFPFLabel]]
    rw [sourceOrbitLabelOfFixedTarget_apply_of_witness (t := l09_q0FixedTarget)
      (σ := σ) rfl]
    calc
      rank ((l09_q0FixedTarget.1).rightAct (σ : Equiv.Perm (Fin 9))) =
          rank l09_q0FixedTarget.1 := by
            simpa using (rank_rightAct l09_q0FixedTarget.1 (σ : Equiv.Perm (Fin 9)))
      _ = 1 := by
            simpa [l09_q0FixedTarget, l09_q0Row_eq_pointRow, rank] using
              (l09_rank_pointRow l09_q0)
  have hRankX : rank x = 4 := by
    rcases hx with ⟨σ, rfl⟩
    calc
      rank (l09_A0Row.rightAct (σ : Equiv.Perm (Fin 9))) = rank l09_A0Row := by
        simpa using (rank_rightAct l09_A0Row (σ : Equiv.Perm (Fin 9)))
      _ = 4 := l09_rank_A0Row
  have hRankComp : rank x.complement = 5 := by
    rw [l09_rank_complement, hRankX]
  rw [hEq] at hRankMap
  omega

theorem l09_orientedDirectMap_eq_complement_iff :
    l09_orientedDirectMap x = x.complement ↔
      x ∉ sourceOrbit l09_asl23_G l09_A0Row := by
  constructor
  · intro hEq hx
    exact l09_orientedDirectMap_ne_complement_of_mem_sourceOrbit hx hEq
  · exact l09_orientedDirectMap_eq_complement_of_not_mem_sourceOrbit

theorem l09_mem_sourceOrbit_iff_map_ne_complement (x : BoolSeq 9) :
    x ∈ sourceOrbit l09_asl23_G l09_A0Row ↔
      l09_orientedDirectMap x ≠ x.complement := by
  constructor
  · exact l09_orientedDirectMap_ne_complement_of_mem_sourceOrbit
  · intro h
    by_contra hx
    exact h (l09_orientedDirectMap_eq_complement_of_not_mem_sourceOrbit hx)

/-- The total L09 oriented direct map is fixed-point-free. -/
theorem l09_orientedDirectMap_fixedPointFree :
    FixedPointFree l09_orientedDirectMap := by
  intro x
  by_cases hx : x ∈ sourceOrbit l09_asl23_G l09_A0Row
  · rw [l09_orientedDirectMap_of_mem_sourceOrbit hx]
    exact l09_orientedPointFPFLabel.fpf x hx
  · rw [l09_orientedDirectMap_of_not_mem_sourceOrbit hx]
    exact endpointComplement_ne_self (n := 9) x

/-- The total L09 oriented direct map is equivariant for the literal `ASL(2,3)` action. -/
theorem l09_orientedDirectMap_isGMap :
    IsGMap l09_asl23_G l09_orientedDirectMap := by
  intro σ hσ x
  by_cases hx : x ∈ sourceOrbit l09_asl23_G l09_A0Row
  · have hxσ : x.rightAct σ ∈ sourceOrbit l09_asl23_G l09_A0Row :=
      sourceOrbit_invariant (G := l09_asl23_G) (x := l09_A0Row) x hx σ hσ
    rw [l09_orientedDirectMap_of_mem_sourceOrbit hxσ,
      l09_orientedDirectMap_of_mem_sourceOrbit hx]
    exact l09_orientedPointFPFLabel.toSourceOrbitLabel.equivariant σ hσ x hx
  · have hxσ : x.rightAct σ ∉ sourceOrbit l09_asl23_G l09_A0Row := by
      intro hOrbit
      have hBack :
          (x.rightAct σ).rightAct σ⁻¹ ∈ sourceOrbit l09_asl23_G l09_A0Row :=
        sourceOrbit_invariant (G := l09_asl23_G) (x := l09_A0Row)
          (x.rightAct σ) hOrbit σ⁻¹ (l09_asl23_G.inv_mem hσ)
      exact hx (by simpa [← BoolSeq.rightAct_mul] using hBack)
    rw [l09_orientedDirectMap_of_not_mem_sourceOrbit hxσ,
      l09_orientedDirectMap_of_not_mem_sourceOrbit hx]
    exact endpointComplement_rightAct x σ

theorem l09_mem_sourceOrbit_iff_rightAct_of_mem_Sym
    {σ : Equiv.Perm (Fin 9)} (hσ : σ ∈ Sym l09_orientedDirectMap)
    (x : BoolSeq 9) :
    x ∈ sourceOrbit l09_asl23_G l09_A0Row ↔
      x.rightAct σ ∈ sourceOrbit l09_asl23_G l09_A0Row := by
  constructor
  · intro hx
    have hneq : l09_orientedDirectMap (x.rightAct σ) ≠ (x.rightAct σ).complement := by
      rw [hσ x]
      intro hEq
      apply l09_mem_sourceOrbit_iff_map_ne_complement x |>.1 hx
      apply l09_rightAct_injective σ
      simpa [complement_rightAct] using hEq
    exact (l09_mem_sourceOrbit_iff_map_ne_complement _).2 hneq
  · intro hxσ
    have hneq : l09_orientedDirectMap x ≠ x.complement := by
      intro hEq
      have hEqσ : l09_orientedDirectMap (x.rightAct σ) = (x.rightAct σ).complement := by
        calc
          l09_orientedDirectMap (x.rightAct σ)
              = (l09_orientedDirectMap x).rightAct σ := hσ x
          _ = x.complement.rightAct σ := by simpa [hEq]
          _ = (x.rightAct σ).complement := (complement_rightAct x σ).symm
      exact (l09_mem_sourceOrbit_iff_map_ne_complement _).1 hxσ hEqσ
    exact (l09_mem_sourceOrbit_iff_map_ne_complement _).2 hneq

/-- The affine line with center `p` and direction `d`. Over `F₃`, every affine
line has the form `{p, p + d, p - d}` with `d ≠ 0`. -/
def l09_affineLine (p d : L09V) : Finset L09V :=
  ({p, p + d, p - d} : Finset L09V)

/-- A line together with one point off that line. -/
def l09_linePlusOffpoint (p d c : L09V) : Finset L09V :=
  insert (p + c) (l09_affineLine p d)

private theorem l09_three_smul_zero (v : L09V) : (3 : L09F3) • v = 0 := by
  have h3 : (3 : L09F3) = 0 := by decide
  simpa [h3]

private theorem l09_three_add_eq_zero (v : L09V) : v + v + v = 0 := by
  rcases v with ⟨x, y⟩
  ext
  · have h3 : (3 : L09F3) = 0 := by decide
    change x + x + x = 0
    calc
      x + x + x = (3 : L09F3) * x := by ring
      _ = 0 := by simp [h3]
  · have h3 : (3 : L09F3) = 0 := by decide
    change y + y + y = 0
    calc
      y + y + y = (3 : L09F3) * y := by ring
      _ = 0 := by simp [h3]

private theorem l09_add_self_eq_neg (v : L09V) : v + v = -v := by
  have hthree : v + v + v = 0 := by
    exact l09_three_add_eq_zero v
  have hEq : (v + v) + v = (-v) + v := by
    simpa [hthree]
  exact add_right_cancel hEq

private theorem l09_neg_ne_self {v : L09V} (hv : v ≠ 0) : -v ≠ v := by
  intro h
  have hzero : v + v = 0 := by
    calc
      v + v = v + -v := by rw [h]
      _ = 0 := by simp
  have hneg : -v = 0 := by simpa [l09_add_self_eq_neg v] using hzero
  exact hv (by simpa using congrArg Neg.neg hneg)

private theorem l09_orient_linApply (g : l09_GL2) (u v : L09V) :
    l09_orient (l09_linApply g u) (l09_linApply g v) =
      ((l09_linearDetHom g : L09F3ˣ) : L09F3) * l09_orient u v := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  simp [l09_orient, l09_linApply, l09_linearDetHom, Matrix.det_fin_two]
  ring

private theorem l09_linApply_injective (g : l09_GL2) :
    Function.Injective (l09_linApply g) := by
  intro u v huv
  have hmul := congrArg (l09_linApply g⁻¹) huv
  calc
    u = l09_linApply g⁻¹ (l09_linApply g u) := by
          simpa [l09_linApply_one] using (l09_linApply_mul g⁻¹ g u)
    _ = l09_linApply g⁻¹ (l09_linApply g v) := hmul
    _ = v := by
          simpa [l09_linApply_one] using (l09_linApply_mul g⁻¹ g v).symm

private theorem l09_linApply_ne_zero (g : l09_GL2) {v : L09V} (hv : v ≠ 0) :
    l09_linApply g v ≠ 0 :=
  fun h => hv (l09_linApply_injective g h)

private theorem l09_orient_nonzero_eq_one_or_negOne {a : L09F3} (ha : a ≠ 0) :
    a = 1 ∨ a = (-1 : L09F3) := by
  fin_cases a
  · exact False.elim (ha rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem l09_affineLine_sum_zero (p d : L09V) :
    p + (p + d) + (p - d) = 0 := by
  have hp : p + p + p = 0 := by
    exact l09_three_add_eq_zero p
  calc
    p + (p + d) + (p - d) = (p + p + p) + (d - d) := by
      abel_nf
    _ = 0 := by
      simp [hp, sub_eq_add_neg]

private theorem l09_orient_eq_zero_iff_eq_zero_or_eq_or_eq_neg
    {d c : L09V} (hd : d ≠ 0) :
    l09_orient d c = 0 ↔ c = 0 ∨ c = d ∨ c = -d := by
  let hdc : l09_orient d (l09_orientComp d) = 1 :=
    l09_orient_orientComp_eq_one hd
  let g := l09_glOfBasis d (l09_orientComp d) hdc
  let c' := l09_linApply g⁻¹ c
  have hgdet : ((l09_linearDetHom g⁻¹ : L09F3ˣ) : L09F3) = 1 := by
    have hdet : l09_linearDetHom g = 1 := l09_glOfBasis_det d (l09_orientComp d) hdc
    simpa [hdet] using congrArg (fun u : L09F3ˣ => ((u⁻¹ : L09F3ˣ) : L09F3)) hdet
  have hcEq : c = l09_linApply g c' := by
    dsimp [c']
    simpa [l09_linApply_one] using (l09_linApply_mul g g⁻¹ c)
  constructor
  · intro hor
    have hgInv_d : l09_linApply g⁻¹ d = l09_e1 := by
      apply (l09_linApply_injective g)
      calc
        l09_linApply g (l09_linApply g⁻¹ d) = d := by
          simpa [l09_linApply_one] using (l09_linApply_mul g g⁻¹ d).symm
        _ = l09_linApply g l09_e1 := by
          simp [g, hdc, l09_linApply_glOfBasis_e1]
    have hc' : l09_orient l09_e1 c' = 0 := by
      have hor' :=
        l09_orient_linApply g⁻¹ d c
      simpa [c', hgInv_d, hor, hgdet] using hor'
    rcases c' with ⟨x, y⟩
    have hcEq' : c = l09_linApply g (x, y) := by
      simpa using hcEq
    have hy : y = 0 := by simpa [l09_orient, l09_e1] using hc'
    subst y
    fin_cases x
    · left
      simpa [g] using hcEq'
    · right
      left
      calc
        c = l09_linApply g (1, 0) := hcEq'
        _ = d := by
          simpa [g, l09_e1] using
            (l09_linApply_glOfBasis_e1 d (l09_orientComp d) hdc)
    · right
      right
      have htwo : (2 : L09F3) = (-1 : L09F3) := by decide
      calc
        c = l09_linApply g (2, 0) := hcEq'
        _ = l09_linApply g l09_negE1 := by
          simp [l09_negE1, l09_e1, htwo]
        _ = -d := by
          simpa [g] using
            (l09_linApply_glOfBasis_negE1 d (l09_orientComp d) hdc)
  · intro hc
    rcases hc with hc | hc | hc
    · rw [hc]
      simp [l09_orient]
    · rw [hc]
      rcases d with ⟨a, b⟩
      have : a * b - b * a = (0 : L09F3) := by ring
      simpa [l09_orient] using this
    · rw [hc]
      rcases d with ⟨a, b⟩
      have : -(a * b) + b * a = (0 : L09F3) := by ring
      simpa [l09_orient] using this

private theorem l09_mem_affineLine_iff_orient_eq_zero
    {p d q : L09V} (hd : d ≠ 0) :
    q ∈ l09_affineLine p d ↔ l09_orient d (q - p) = 0 := by
  constructor
  · intro hq
    rcases (by simpa [l09_affineLine] using hq : q = p ∨ q = p + d ∨ q = p - d) with
      rfl | rfl | rfl
    · simp [l09_orient]
    · have : d.1 * d.2 - d.2 * d.1 = (0 : L09F3) := by ring
      simpa [l09_orient] using this
    · have : (-d.1) * d.2 - (-d.2) * d.1 = (0 : L09F3) := by ring
      simpa [l09_orient] using this
  · intro hor
    have hmem :
        q - p = 0 ∨ q - p = d ∨ q - p = -d :=
      (l09_orient_eq_zero_iff_eq_zero_or_eq_or_eq_neg hd).1 hor
    rcases hmem with h0 | hd' | hd'
    · have hq : q = p := by
        exact sub_eq_zero.mp h0
      simp [l09_affineLine, hq]
    · have hq : q = p + d := by
        have : q = d + p := (sub_eq_iff_eq_add).mp hd'
        simpa [add_comm] using this
      simp [l09_affineLine, hq]
    · have hq : q = p - d := by
        have : q = -d + p := (sub_eq_iff_eq_add).mp hd'
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      simp [l09_affineLine, hq]

private theorem l09_orient_eq_one_imp_left_ne_zero {d c : L09V}
    (h : l09_orient d c = 1) : d ≠ 0 := by
  intro hd
  rw [hd, l09_orient] at h
  simp at h

private theorem l09_affineLine_neg (p d : L09V) :
    l09_affineLine p (-d) = l09_affineLine p d := by
  ext q
  simp [l09_affineLine, add_comm, add_left_comm, add_assoc, sub_eq_add_neg,
    or_left_comm, or_assoc, or_comm]

private theorem l09_affineLine_eq_triple_of_sum_zero
    {u v w : L09V} (hsum : u + v + w = 0) :
    l09_affineLine u (v - u) = ({u, v, w} : Finset L09V) := by
  have hw : u - (v - u) = w := by
    have htwo : (2 : L09F3) = (-1 : L09F3) := by decide
    have hfst : u.1 + v.1 + w.1 = 0 := by
      simpa [Prod.fst_add] using congrArg Prod.fst hsum
    have hsnd : u.2 + v.2 + w.2 = 0 := by
      simpa [Prod.snd_add] using congrArg Prod.snd hsum
    ext
    · have hfst' : w.1 = -(u.1 + v.1) := by
        exact eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hfst)
      calc
        (u - (v - u)).1 = -(u.1 + v.1) := by
          calc
            (u - (v - u)).1 = (2 : L09F3) * u.1 + -v.1 := by
              simp [sub_eq_add_neg]
              ring
            _ = -u.1 + -v.1 := by simp [htwo]
            _ = -(u.1 + v.1) := by abel_nf
        _ = w.1 := hfst'.symm
    · have hsnd' : w.2 = -(u.2 + v.2) := by
        exact eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hsnd)
      calc
        (u - (v - u)).2 = -(u.2 + v.2) := by
          calc
            (u - (v - u)).2 = (2 : L09F3) * u.2 + -v.2 := by
              simp [sub_eq_add_neg]
              ring
            _ = -u.2 + -v.2 := by simp [htwo]
            _ = -(u.2 + v.2) := by abel_nf
        _ = w.2 := hsnd'.symm
  ext q
  simp [l09_affineLine, hw, or_left_comm, or_assoc, or_comm]

private theorem l09_sum_affineLine (p d : L09V) (hd : d ≠ 0) :
    Finset.sum (l09_affineLine p d) (fun x => x) = 0 := by
  have hpd : p ≠ p + d := by
    intro h
    have h' := congrArg (fun z : L09V => z + (-p)) h
    exact hd (by simpa [add_assoc, add_left_comm, add_comm] using h'.symm)
  have hpm : p ≠ p - d := by
    intro h
    have hpmd : p - d = p := h.symm
    have h' := congrArg (fun z : L09V => z + d) hpmd
    exact hd (by simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h')
  have hpdm : p + d ≠ p - d := by
    intro h
    have h' : d = -d := by
      have h' := congrArg (fun z : L09V => z + (-p)) h
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h'
    have hdd : d + d = 0 := by
      have h'' := congrArg (fun z : L09V => z + d) h'
      simpa [add_assoc, add_left_comm, add_comm] using h''
    have hneg : -d = 0 := by simpa [l09_add_self_eq_neg d] using hdd
    exact hd (by simpa using congrArg Neg.neg hneg)
  simpa [l09_affineLine, hpd, hpm, hpdm, add_assoc, add_left_comm, add_comm] using
    l09_affineLine_sum_zero p d

theorem l09_mem_sourceOrbit_iff_linePlusOffpoint (x : BoolSeq 9) :
    x ∈ sourceOrbit l09_asl23_G l09_A0Row ↔
      ∃ p d c : L09V,
        d ≠ 0 ∧ l09_orient d c = 1 ∧
          x = l09_rowOfFinset (l09_linePlusOffpoint p d c) := by
  constructor
  · intro hx
    rcases l09_exists_linePlusPoint_of_mem_sourceOrbit hx with ⟨p, d, c, hdc, rfl⟩
    exact ⟨p, d, c, l09_orient_eq_one_imp_left_ne_zero hdc, hdc, rfl⟩
  · rintro ⟨p, d, c, -, hdc, rfl⟩
    simpa [l09_linePlusOffpoint] using l09_sourceOrbit_linePlusPoint p d c hdc

theorem l09_sourceFamily_subset_orientedSourceFamily :
    l09_sourceFamily ⊆ l09_orientedSourceFamily := by
  intro x hx
  rcases hx with ⟨σ, rfl⟩
  rcases σ.2 with ⟨g, t, hσeq⟩
  rw [hσeq]
  let p : L09V := -l09_linApply g⁻¹ t
  let d₀ : L09V := l09_linApply g⁻¹ l09_e1
  let c : L09V := l09_linApply g⁻¹ l09_e2
  have hd₀ : d₀ ≠ 0 := by
    dsimp [d₀]
    exact l09_linApply_ne_zero g⁻¹ (by decide : l09_e1 ≠ 0)
  have hrow :
      l09_A0Row.rightAct (l09_affinePermFin9 g t) =
        l09_rowOfFinset (l09_linePlusOffpoint p d₀ c) := by
    have hEqInv : (l09_affinePerm g t)⁻¹ = l09_affinePerm g⁻¹ (-l09_linApply g⁻¹ t) :=
      l09_affinePerm_inv g t
    simpa [l09_A0Row, l09_linePlusOffpoint, l09_affineLine, p, d₀, c,
      l09_affinePermFin9, l09_unrelabel_inv, hEqInv, l09_image_A0_affine,
      add_assoc, add_left_comm, add_comm] using
      (l09_rowOfFinset_rightAct l09_A0 (l09_affinePermFin9 g t))
  have hor :
      l09_orient d₀ c = ((l09_linearDetHom g⁻¹ : L09F3ˣ) : L09F3) := by
    simpa [d₀, c] using l09_orient_linApply_e1_e2 g⁻¹
  have hdetCases :
      ((l09_linearDetHom g⁻¹ : L09F3ˣ) : L09F3) = 1 ∨
        ((l09_linearDetHom g⁻¹ : L09F3ˣ) : L09F3) = (-1 : L09F3) := by
    exact l09_orient_nonzero_eq_one_or_negOne (Units.ne_zero _)
  have hxOrbit :
      l09_A0Row.rightAct (l09_affinePermFin9 g t) ∈
        sourceOrbit l09_asl23_G l09_A0Row := by
    rw [l09_mem_sourceOrbit_iff_linePlusOffpoint]
    rcases hdetCases with hdet | hdet
    · refine ⟨p, d₀, c, hd₀, ?_, hrow⟩
      simpa [hor] using hdet
    · refine ⟨p, -d₀, c, by simpa using hd₀, ?_, ?_⟩
      · have : l09_orient (-d₀) c = -l09_orient d₀ c := by
          rcases d₀ with ⟨a, b⟩
          rcases c with ⟨x, y⟩
          simp [l09_orient]
          ring
        rw [this, hor, hdet]
        decide
      · simpa [l09_linePlusOffpoint, l09_affineLine_neg] using hrow
  simpa [l09_orientedSourceFamily, sourceOrbit] using hxOrbit

theorem l09_orientedSourceFamily_eq_sourceFamily :
    l09_orientedSourceFamily = l09_sourceFamily := by
  apply Set.Subset.antisymm
  · exact l09_orientedSourceFamily_subset_sourceFamily
  · exact l09_sourceFamily_subset_orientedSourceFamily

theorem l09_sourceFamily_eq_sourceOrbit :
    l09_sourceFamily = sourceOrbit l09_asl23_G l09_A0Row := by
  ext x
  simpa [l09_orientedSourceFamily, sourceOrbit] using
    (congrArg (fun S => x ∈ S) l09_orientedSourceFamily_eq_sourceFamily).symm

private noncomputable def l09_glOfColumns (u v : L09V)
    (h : l09_orient u v ≠ 0) : l09_GL2 :=
  Matrix.GeneralLinearGroup.mk'' !![u.1, v.1; u.2, v.2] <|
    isUnit_iff_ne_zero.mpr <| by
      simpa [Matrix.det_fin_two, l09_orient, mul_comm] using h

private theorem l09_linApply_glOfColumns_e1 (u v : L09V)
    (h : l09_orient u v ≠ 0) :
    l09_linApply (l09_glOfColumns u v h) l09_e1 = u := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  ext <;> simp [l09_linApply, l09_glOfColumns, l09_e1]

private theorem l09_linApply_glOfColumns_e2 (u v : L09V)
    (h : l09_orient u v ≠ 0) :
    l09_linApply (l09_glOfColumns u v h) l09_e2 = v := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  ext <;> simp [l09_linApply, l09_glOfColumns, l09_e2]

private theorem l09_affineDetEq_mul
    {σ τ : Equiv.Perm (Fin 9)} {u v : L09F3ˣ}
    (hσ : l09_affineDetEq σ u) (hτ : l09_affineDetEq τ v) :
    l09_affineDetEq (σ * τ) (u * v) := by
  rcases hσ with ⟨g, t, rfl, hg⟩
  rcases hτ with ⟨h, s, rfl, hh⟩
  refine ⟨g * h, l09_linApply g s + t, l09_affinePermFin9_mul g h t s, ?_⟩
  simpa [l09_linearDetHom, hg, hh] using (l09_linearDetHom.map_mul g h)

private theorem l09_subTriple_eq_sum (a b c t : L09V) :
    (a - t) + (b - t) + (c - t) = a + b + c := by
  have ht : (-t) + (-t) + (-t) = 0 := by
    simpa [add_assoc] using congrArg Neg.neg (l09_three_add_eq_zero t)
  calc
    (a - t) + (b - t) + (c - t)
        = a + b + c + ((-t) + (-t) + (-t)) := by
            simp [sub_eq_add_neg]
            abel_nf
    _ = a + b + c := by rw [ht, add_zero]

private theorem l09_third_ne_left {u v : L09V} (huv : u ≠ v) :
    -u - v ≠ u := by
  intro h
  have hsum : u + u + v = 0 := by
    calc
      u + u + v = (-u - v) + u + v := by rw [h]
      _ = 0 := by abel_nf
  have htmp : -u + v = 0 := by
    simpa [l09_add_self_eq_neg u, add_assoc, add_left_comm, add_comm] using hsum
  have : v = u := by
    have := eq_neg_of_add_eq_zero_right htmp
    simpa using this
  exact huv this.symm

private theorem l09_third_ne_right {u v : L09V} (huv : u ≠ v) :
    -u - v ≠ v := by
  intro h
  have hsum : u + v + v = 0 := by
    calc
      u + v + v = u + (-u - v) + v := by rw [h]
      _ = 0 := by abel_nf
  have htmp : u + -v = 0 := by
    simpa [l09_add_self_eq_neg v, add_assoc, add_left_comm, add_comm] using hsum
  have : u = v := by
    have := eq_neg_of_add_eq_zero_left htmp
    simpa using this
  exact huv this

/-- Collinearity of distinct triples, encoded as preservation of the
characteristic-3 affine relation `u + v + w = 0`. -/
def l09_preservesAffineLines (τ : Equiv.Perm L09V) : Prop :=
  ∀ u v w : L09V, u ≠ v → u ≠ w → v ≠ w →
    (u + v + w = 0 ↔ τ u + τ v + τ w = 0)

set_option maxHeartbeats 400000 in
private theorem l09_affinePerm_preservesAffineLines
    (g : l09_GL2) (t : L09V) :
    l09_preservesAffineLines (l09_affinePerm g t) := by
  intro u v w _ _ _
  have hsumEq :
      l09_affinePerm g t u + l09_affinePerm g t v + l09_affinePerm g t w =
        l09_linApply g (u + v + w) := by
    have ht : t + t + t = 0 := l09_three_add_eq_zero t
    calc
      l09_affinePerm g t u + l09_affinePerm g t v + l09_affinePerm g t w
          = (l09_linApply g u + l09_linApply g v + l09_linApply g w) + (t + t + t) := by
              simp [l09_affinePerm]
              abel_nf
      _ = l09_linApply g u + l09_linApply g v + l09_linApply g w := by rw [ht, add_zero]
      _ = l09_linApply g (u + v + w) := by
            rw [← l09_linApply_add, ← l09_linApply_add]
  constructor
  · intro hsum
    rw [hsumEq]
    rw [hsum]
    exact l09_linApply_zero g
  · intro hsum
    have hlin : l09_linApply g (u + v + w) = 0 := by
      simpa [hsumEq] using hsum
    exact l09_linApply_injective g hlin

theorem l09_mem_agl23_iff_preservesAffineLines (σ : Equiv.Perm (Fin 9)) :
    σ ∈ l09_agl23_G ↔ l09_preservesAffineLines (l09_unrelabel σ) := by
  constructor
  · rintro ⟨g, t, rfl⟩
    simpa [l09_affinePermFin9, l09_unrelabel_relabel] using
      l09_affinePerm_preservesAffineLines g t
  · intro hσ
    let τ : Equiv.Perm L09V := l09_unrelabel σ
    let t : L09V := τ l09_v0
    let φ : L09V → L09V := fun v => τ v - t
    have hφzero : φ 0 = 0 := by simpa [l09_v0] using (show φ l09_v0 = 0 from by
      simp [φ, t, l09_v0])
    have hφ0 : φ l09_v0 = 0 := by
      simp [φ, t, l09_v0]
    have hφinj : Function.Injective φ := by
      intro u v huv
      apply τ.injective
      have huv' := congrArg (fun z : L09V => z + t) huv
      simpa [φ, add_assoc, add_left_comm, add_comm, sub_eq_add_neg] using huv'
    have hφpres :
        ∀ u v w : L09V, u ≠ v → u ≠ w → v ≠ w →
          (u + v + w = 0 ↔ φ u + φ v + φ w = 0) := by
      intro u v w huv huw hvw
      constructor
      · intro hsum
        have hsumτ := (hσ u v w huv huw hvw).1 hsum
        simpa [φ, l09_subTriple_eq_sum] using hsumτ
      · intro hsumφ
        have hsumτ : τ u + τ v + τ w = 0 := by
          simpa [φ, l09_subTriple_eq_sum] using hsumφ
        exact (hσ u v w huv huw hvw).2 hsumτ
    have hφneg : ∀ {v : L09V}, v ≠ 0 → φ (-v) = -φ v := by
      intro v hv
      have hsumφ := (hφpres l09_v0 v (-v)
        (by simpa [l09_v0] using hv.symm)
        (by
          intro h
          have h'' : v = 0 := by
            have h' := congrArg Neg.neg h
            simpa [l09_v0] using h'.symm
          exact hv h'')
        (by
          intro h
          exact l09_neg_ne_self hv h.symm)).1 (by
        simp [l09_v0])
      have hEq : φ v + φ (-v) = 0 := by
        have hEq0 : φ l09_v0 + (φ v + φ (-v)) = 0 := by
          simpa [add_assoc] using hsumφ
        simpa [hφ0, add_assoc] using hEq0
      exact eq_neg_of_add_eq_zero_right hEq
    have hφline : ∀ u v : L09V, u ≠ v → φ (-u - v) = -φ u - φ v := by
      intro u v huv
      have hu3 : u ≠ -u - v := by
        intro h
        exact l09_third_ne_left huv h.symm
      have hv3 : v ≠ -u - v := by
        intro h
        exact l09_third_ne_right huv h.symm
      have hsumφ :=
        (hφpres u v (-u - v) huv hu3 hv3).1 (by
          abel_nf)
      have hEq : (φ u + φ v) + φ (-u - v) = 0 := by
        simpa [add_assoc] using hsumφ
      have hEq' : φ (-u - v) = -(φ u + φ v) := eq_neg_of_add_eq_zero_right hEq
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hEq'
    have hφadd : ∀ u v : L09V, φ (u + v) = φ u + φ v := by
      intro u v
      by_cases huv : u = v
      · subst huv
        calc
          φ (u + u) = φ (-u) := by rw [l09_add_self_eq_neg]
          _ = -φ u := by
                by_cases hu : u = 0
                · subst hu
                  simpa [hφzero]
                · exact hφneg hu
          _ = φ u + φ u := by
                symm
                exact l09_add_self_eq_neg (φ u)
      · by_cases huv0 : u + v = 0
        · have hvu : v = -u := eq_neg_of_add_eq_zero_right huv0
          rw [huv0, hφzero, hvu]
          by_cases hu : u = 0
          · subst hu
            have hv0 : v = 0 := by simpa using hvu
            subst hv0
            contradiction
          · simp [hφneg hu]
        · have huvNeg : -u ≠ -v := by
            intro h
            apply huv
            simpa using congrArg Neg.neg h
          by_cases hu : u = 0
          · subst hu
            simp [hφzero, l09_v0]
          · by_cases hv : v = 0
            · subst hv
              simp [hφzero, l09_v0]
            · calc
            φ (u + v) = -φ (-u) - φ (-v) := by
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
                hφline (-u) (-v) huvNeg
            _ = φ u + φ v := by
              rw [hφneg hu, hφneg hv]
              abel_nf
    let φAdd : L09V →+ L09V :=
      { toFun := φ
        map_zero' := hφ0
        map_add' := hφadd }
    let φLin := AddMonoidHom.toZModLinearMap 3 φAdd
    let d₁ : L09V := φ l09_e1
    let d₂ : L09V := φ l09_e2
    have hd₁ : d₁ ≠ 0 := by
      dsimp [d₁]
      intro h
      exact (by decide : l09_e1 ≠ 0) (hφinj (by simpa [hφzero] using h))
    have hd₂ : d₂ ≠ 0 := by
      dsimp [d₂]
      intro h
      exact (by decide : l09_e2 ≠ 0) (hφinj (by simpa [hφzero] using h))
    have hd₁₂neq : d₂ ≠ d₁ := by
      intro h
      apply (by decide : l09_e2 ≠ l09_e1)
      exact hφinj (by simpa [d₁, d₂] using h)
    have hdSum : d₁ + d₂ ≠ 0 := by
      intro h
      have hbase : l09_v0 + l09_e1 + l09_e2 ≠ 0 := by decide
      apply hbase
      have himg := (hφpres l09_v0 l09_e1 l09_e2 (by decide) (by decide) (by decide)).2
      have hsumImg0 : 0 + φ l09_e1 + φ l09_e2 = 0 := by
        simpa [d₁, d₂, add_assoc] using h
      have hsumImg : φ l09_v0 + φ l09_e1 + φ l09_e2 = 0 := by
        simpa [hφ0, add_assoc] using hsumImg0
      exact himg hsumImg
    have horient : l09_orient d₁ d₂ ≠ 0 := by
      intro hzero
      rcases (l09_orient_eq_zero_iff_eq_zero_or_eq_or_eq_neg hd₁).1 hzero with h0 | hEq | hNeg
      · exact hd₂ h0
      · exact hd₁₂neq hEq
      · exact hdSum (by simpa [hNeg])
    let g : l09_GL2 := l09_glOfColumns d₁ d₂ horient
    have hφformula : ∀ v : L09V, φ v = l09_linApply g v := by
      intro v
      rcases v with ⟨x, y⟩
      have hv : (x, y) = x • l09_e1 + y • l09_e2 := by
        ext <;> simp [l09_e1, l09_e2]
      calc
        φ (x, y) = φ (x • l09_e1 + y • l09_e2) := by rw [hv]
        _ = φAdd (x • l09_e1 + y • l09_e2) := by rfl
        _ = φAdd (x • l09_e1) + φAdd (y • l09_e2) := by rw [φAdd.map_add]
        _ = x • φAdd l09_e1 + y • φAdd l09_e2 := by
              change φLin (x • l09_e1) + φLin (y • l09_e2) =
                x • φLin l09_e1 + y • φLin l09_e2
              rw [LinearMap.map_smul, LinearMap.map_smul]
        _ = l09_linApply g (x, y) := by
              ext <;>
              simp [g, d₁, d₂, l09_linApply, l09_e1, l09_e2,
                l09_glOfColumns, φAdd, mul_comm, mul_left_comm, mul_assoc] <;>
              ring
    have hτ : τ = l09_affinePerm g t := by
      ext v <;>
        have hv := hφformula v <;>
        dsimp [φ, t] at hv <;>
        first
          | exact (sub_eq_iff_eq_add).mp (congrArg Prod.fst hv)
          | exact (sub_eq_iff_eq_add).mp (congrArg Prod.snd hv)
    refine ⟨g, t, ?_⟩
    simpa [l09_affinePermFin9, τ] using congrArg l09_relabel hτ

private theorem l09_quadruple_mem_sourceOrbit_of_sum_zero
    {u v w q : L09V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hq : q ∉ ({u, v, w} : Finset L09V))
    (hsum : u + v + w = 0) :
    l09_rowOfFinset (insert q ({u, v, w} : Finset L09V)) ∈
      sourceOrbit l09_asl23_G l09_A0Row := by
  let d₀ : L09V := v - u
  have hd₀ : d₀ ≠ 0 := by
    dsimp [d₀]
    exact sub_ne_zero.mpr huv.symm
  have hline : l09_affineLine u d₀ = ({u, v, w} : Finset L09V) := by
    simpa [d₀] using l09_affineLine_eq_triple_of_sum_zero hsum
  have hqLine : q ∉ l09_affineLine u d₀ := by
    simpa [hline] using hq
  have hor0 : l09_orient d₀ (q - u) ≠ 0 := by
    intro hor
    exact hqLine ((l09_mem_affineLine_iff_orient_eq_zero hd₀).2 hor)
  rcases l09_orient_nonzero_eq_one_or_negOne hor0 with hor | hor
  · rw [l09_mem_sourceOrbit_iff_linePlusOffpoint]
    refine ⟨u, d₀, q - u, hd₀, hor, ?_⟩
    apply congrArg l09_rowOfFinset
    rw [l09_linePlusOffpoint, hline]
    ext x
    simp [d₀, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, or_left_comm, or_assoc, or_comm]
  · rw [l09_mem_sourceOrbit_iff_linePlusOffpoint]
    refine ⟨u, -d₀, q - u, by simpa using hd₀, ?_, ?_⟩
    · rcases d₀ with ⟨a, b⟩
      rcases hqu : (q - u) with ⟨x, y⟩
      have : l09_orient (-((a, b) : L09V)) (x, y) = -l09_orient (a, b) (x, y) := by
        simp [l09_orient]
        ring
      rw [this]
      have hor' : l09_orient (a, b) (x, y) = (-1 : L09F3) := by simpa [hqu] using hor
      rw [hor']
      decide
    · apply congrArg l09_rowOfFinset
      rw [l09_linePlusOffpoint, l09_affineLine_neg, hline]
      ext x
      simp [d₀, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, or_left_comm, or_assoc, or_comm]

private theorem l09_sum_insert_triple
    {u v w q : L09V} (huv : u ≠ v) (huw : u ≠ w) (huq : u ≠ q)
    (hvw : v ≠ w) (hvq : v ≠ q) (hwq : w ≠ q) :
    Finset.sum (insert q ({u, v, w} : Finset L09V)) (fun x => x) = u + v + w + q := by
  have hqnot : q ∉ ({u, v, w} : Finset L09V) := by simp [huq.symm, hvq.symm, hwq.symm]
  have hwnot : w ∉ ({u, v} : Finset L09V) := by simp [huw.symm, hvw.symm]
  have hvnot : v ∉ ({u} : Finset L09V) := by simp [huv.symm]
  have htriple : ({u, v, w} : Finset L09V) = insert w ({u, v} : Finset L09V) := by
    ext x
    simp [or_left_comm, or_assoc, or_comm]
  have hpair : ({u, v} : Finset L09V) = insert v ({u} : Finset L09V) := by
    ext x
    simp [or_left_comm, or_assoc, or_comm]
  calc
    Finset.sum (insert q ({u, v, w} : Finset L09V)) (fun x => x)
        = q + Finset.sum ({u, v, w} : Finset L09V) (fun x => x) := by
            rw [Finset.sum_insert hqnot]
    _ = q + Finset.sum (insert w ({u, v} : Finset L09V)) (fun x => x) := by rw [htriple]
    _ = q + (w + Finset.sum ({u, v} : Finset L09V) (fun x => x)) := by
          rw [Finset.sum_insert hwnot]
    _ = q + (w + Finset.sum (insert v ({u} : Finset L09V)) (fun x => x)) := by rw [hpair]
    _ = q + (w + (v + Finset.sum ({u} : Finset L09V) (fun x => x))) := by
          rw [Finset.sum_insert hvnot]
    _ = u + v + w + q := by
          simp [add_assoc, add_left_comm, add_comm]

private theorem l09_sum_erase_insert_triple_u
    {u v w q : L09V} (huv : u ≠ v) (huw : u ≠ w) (huq : u ≠ q)
    (hvw : v ≠ w) (hvq : v ≠ q) (hwq : w ≠ q) :
    Finset.sum ((insert q ({u, v, w} : Finset L09V)).erase u) (fun x => x) = v + w + q := by
  have hEq :
      (insert q ({u, v, w} : Finset L09V)).erase u = ({v, w, q} : Finset L09V) := by
    ext x
    simp [Finset.mem_erase, huv.symm, huw.symm, huq.symm, hvw.symm, hvq.symm, hwq.symm,
      or_left_comm, or_assoc, or_comm]
    constructor
    · rintro ⟨hxu, hx | hx | hx | hx⟩
      · exact False.elim (hxu hx)
      · exact Or.inl hx
      · exact Or.inr <| Or.inl hx
      · exact Or.inr <| Or.inr hx
    · rintro (hx | hx | hx)
      · refine ⟨?_, Or.inr <| Or.inl hx⟩
        intro hxu
        cases hx
        exact False.elim (huv hxu.symm)
      · refine ⟨?_, Or.inr <| Or.inr <| Or.inl hx⟩
        intro hxu
        cases hx
        exact False.elim (huw hxu.symm)
      · refine ⟨?_, Or.inr <| Or.inr <| Or.inr hx⟩
        intro hxu
        cases hx
        exact False.elim (huq hxu.symm)
  rw [hEq]
  simp [hvw, hvq, hwq, add_assoc, add_left_comm, add_comm]

private theorem l09_sum_erase_insert_triple_v
    {u v w q : L09V} (huv : u ≠ v) (huw : u ≠ w) (huq : u ≠ q)
    (hvw : v ≠ w) (hvq : v ≠ q) (hwq : w ≠ q) :
    Finset.sum ((insert q ({u, v, w} : Finset L09V)).erase v) (fun x => x) = u + w + q := by
  have hEq :
      (insert q ({u, v, w} : Finset L09V)).erase v = ({u, w, q} : Finset L09V) := by
    ext x
    simp [Finset.mem_erase, huv, huw.symm, huq.symm, hvw.symm, hvq.symm, hwq.symm,
      or_left_comm, or_assoc, or_comm]
    constructor
    · rintro ⟨hxv, hx | hx | hx | hx⟩
      · exact Or.inl hx
      · exact False.elim (hxv hx)
      · exact Or.inr <| Or.inl hx
      · exact Or.inr <| Or.inr hx
    · rintro (hx | hx | hx)
      · refine ⟨?_, Or.inl hx⟩
        intro hxv
        cases hx
        exact False.elim (huv hxv)
      · refine ⟨?_, Or.inr <| Or.inr <| Or.inl hx⟩
        intro hxv
        cases hx
        exact False.elim (hvw hxv.symm)
      · refine ⟨?_, Or.inr <| Or.inr <| Or.inr hx⟩
        intro hxv
        cases hx
        exact False.elim (hvq hxv.symm)
  rw [hEq]
  simp [huw, huq, hwq, add_assoc, add_left_comm, add_comm]

private theorem l09_sum_erase_insert_triple_w
    {u v w q : L09V} (huv : u ≠ v) (huw : u ≠ w) (huq : u ≠ q)
    (hvw : v ≠ w) (hvq : v ≠ q) (hwq : w ≠ q) :
    Finset.sum ((insert q ({u, v, w} : Finset L09V)).erase w) (fun x => x) = u + v + q := by
  have hEq :
      (insert q ({u, v, w} : Finset L09V)).erase w = ({u, v, q} : Finset L09V) := by
    ext x
    simp [Finset.mem_erase, huv, huw, huq.symm, hvw, hvq.symm, hwq.symm,
      or_left_comm, or_assoc, or_comm]
    constructor
    · rintro ⟨hxw, hx | hx | hx | hx⟩
      · exact Or.inl hx
      · exact Or.inr <| Or.inl hx
      · exact False.elim (hxw hx)
      · exact Or.inr <| Or.inr hx
    · rintro (hx | hx | hx)
      · refine ⟨?_, Or.inl hx⟩
        intro hxw
        cases hx
        exact False.elim (huw hxw)
      · refine ⟨?_, Or.inr <| Or.inl hx⟩
        intro hxw
        cases hx
        exact False.elim (hvw hxw)
      · refine ⟨?_, Or.inr <| Or.inr <| Or.inr hx⟩
        intro hxw
        cases hx
        exact False.elim (hwq hxw.symm)
  rw [hEq]
  simp [huv, huq, hvq, add_assoc, add_left_comm, add_comm]

private theorem l09_sum_erase_insert_triple_q
    {u v w q : L09V} (huv : u ≠ v) (huw : u ≠ w) (huq : u ≠ q)
    (hvw : v ≠ w) (hvq : v ≠ q) (hwq : w ≠ q) :
    Finset.sum ((insert q ({u, v, w} : Finset L09V)).erase q) (fun x => x) = u + v + w := by
  have hEq :
      (insert q ({u, v, w} : Finset L09V)).erase q = ({u, v, w} : Finset L09V) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_erase] at hx
      rcases hx with ⟨hxq, hx⟩
      simpa [Finset.mem_insert, hxq, or_left_comm, or_assoc, or_comm] using hx
    · intro hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_insert_of_mem hx⟩
      intro hxq
      have hx' : x = u ∨ x = v ∨ x = w := by
        simpa [huv, huw, hvw, or_left_comm, or_assoc, or_comm] using hx
      rcases hx' with hx' | hx' | hx'
      · exact huq (hx'.symm.trans hxq)
      · exact hvq (hx'.symm.trans hxq)
      · exact hwq (hx'.symm.trans hxq)
  rw [hEq]
  simp [huv, huw, hvw, add_assoc, add_left_comm, add_comm]

private theorem l09_quadruple_mem_sourceOrbit_iff
    {u v w q : L09V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hq : q ∉ ({u, v, w} : Finset L09V)) :
    l09_rowOfFinset (insert q ({u, v, w} : Finset L09V)) ∈
      sourceOrbit l09_asl23_G l09_A0Row ↔
        u + v + w = 0 ∨ u + v + q = 0 ∨ u + w + q = 0 ∨ v + w + q = 0 := by
  have huq : u ≠ q := by intro h; exact hq (by simpa [h])
  have hvq : v ≠ q := by intro h; exact hq (by simpa [h])
  have hwq : w ≠ q := by intro h; exact hq (by simpa [h])
  constructor
  · intro hx
    rcases (l09_mem_sourceOrbit_iff_linePlusOffpoint _).1 hx with ⟨p, d, c, hd, hdc, hrow⟩
    let S : Finset L09V := insert q ({u, v, w} : Finset L09V)
    have hS : S = l09_linePlusOffpoint p d c := l09_rowOfFinset_injective hrow
    have hoff : p + c ∉ l09_affineLine p d := by
      intro hmem
      have : l09_orient d ((p + c) - p) = 0 :=
        (l09_mem_affineLine_iff_orient_eq_zero hd).1 hmem
      have : l09_orient d c = 0 := by simpa [sub_eq_add_neg] using this
      have : (0 : L09F3) = 1 := by simpa [hdc] using this
      exact (by decide : (0 : L09F3) ≠ 1) this
    have hsumErase : Finset.sum (S.erase (p + c)) (fun x => x) = 0 := by
      rw [hS]
      simpa [l09_linePlusOffpoint, hoff] using l09_sum_affineLine p d hd
    have hoffMem : p + c ∈ S := by
      rw [hS]
      simp [l09_linePlusOffpoint]
    have hcases : p + c = u ∨ p + c = v ∨ p + c = w ∨ p + c = q := by
      have : p + c ∈ insert q ({u, v, w} : Finset L09V) := by simpa [S] using hoffMem
      simpa [S, huq, hvq, hwq, huv, huw, hvw, or_assoc, or_left_comm, or_comm] using this
    rcases hcases with hcu | hcv | hcw | hcq
    · have : Finset.sum (S.erase u) (fun x => x) = 0 := by simpa [S, hcu] using hsumErase
      have hsum' : v + w + q = 0 := by
        simpa [S, l09_sum_erase_insert_triple_u huv huw huq hvw hvq hwq] using this
      exact Or.inr <| Or.inr <| Or.inr hsum'
    · have : Finset.sum (S.erase v) (fun x => x) = 0 := by simpa [S, hcv] using hsumErase
      have hsum' : u + w + q = 0 := by
        simpa [S, l09_sum_erase_insert_triple_v huv huw huq hvw hvq hwq] using this
      exact Or.inr <| Or.inr <| Or.inl hsum'
    · have : Finset.sum (S.erase w) (fun x => x) = 0 := by simpa [S, hcw] using hsumErase
      have hsum' : u + v + q = 0 := by
        simpa [S, l09_sum_erase_insert_triple_w huv huw huq hvw hvq hwq] using this
      exact Or.inr <| Or.inl hsum'
    · have : Finset.sum (S.erase q) (fun x => x) = 0 := by simpa [S, hcq] using hsumErase
      have hsum' : u + v + w = 0 := by
        have this' : Finset.sum ((insert q ({u, v, w} : Finset L09V)).erase q) (fun x => x) = 0 := by
          simpa [S] using this
        have this'' : Finset.sum (({u, v, w} : Finset L09V).erase q) (fun x => x) = 0 := by
          simpa [huq, hvq, hwq] using this'
        rw [Finset.erase_eq_self.mpr hq] at this''
        simpa [huv, huw, hvw, add_assoc, add_left_comm, add_comm] using this''
      exact Or.inl hsum'
  · rintro (hsum | hsum | hsum | hsum)
    · exact l09_quadruple_mem_sourceOrbit_of_sum_zero huv huw hvw hq hsum
    · have hwNot : w ∉ ({u, v, q} : Finset L09V) := by simp [huw.symm, hvw.symm, hwq]
      have hx' := l09_quadruple_mem_sourceOrbit_of_sum_zero huv huq hvq hwNot hsum
      have hEq :
          insert w ({u, v, q} : Finset L09V) = insert q ({u, v, w} : Finset L09V) := by
        ext x
        simp [or_left_comm, or_assoc, or_comm]
      simpa [hEq] using hx'
    · have hvNot : v ∉ ({u, w, q} : Finset L09V) := by simp [huv.symm, hvw, hvq]
      have hx' := l09_quadruple_mem_sourceOrbit_of_sum_zero huw huq hwq hvNot hsum
      have hEq :
          insert v ({u, w, q} : Finset L09V) = insert q ({u, v, w} : Finset L09V) := by
        ext x
        simp [or_left_comm, or_assoc, or_comm]
      simpa [hEq] using hx'
    · have huNot : u ∉ ({v, w, q} : Finset L09V) := by simp [huv, huw, huq]
      have hx' := l09_quadruple_mem_sourceOrbit_of_sum_zero hvw hvq hwq huNot hsum
      have hEq :
          insert u ({v, w, q} : Finset L09V) = insert q ({u, v, w} : Finset L09V) := by
        ext x
        simp [or_left_comm, or_assoc, or_comm]
      simpa [hEq] using hx'

private theorem l09_affineLine_iff_forall_quadruples_mem_sourceOrbit
    {u v w : L09V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    u + v + w = 0 ↔
      ∀ q, q ∉ ({u, v, w} : Finset L09V) →
        l09_rowOfFinset (insert q ({u, v, w} : Finset L09V)) ∈
          sourceOrbit l09_asl23_G l09_A0Row := by
  constructor
  · intro hsum q hq
    exact l09_quadruple_mem_sourceOrbit_of_sum_zero huv huw hvw hq hsum
  · intro hall
    by_contra hsum
    let q : L09V := u + v - w
    have huq : u ≠ q := by
      intro huqEq
      have hEq : q - u = v - w := by
        dsimp [q]
        abel_nf
      have hZero : v - w = 0 := by
        calc
          v - w = q - u := hEq.symm
          _ = 0 := by simpa [huqEq]
      have hvwEq : v = w := sub_eq_zero.mp hZero
      exact hvw hvwEq
    have hvq : v ≠ q := by
      intro hvqEq
      have hEq : q - v = u - w := by
        dsimp [q]
        abel_nf
      have hZero : u - w = 0 := by
        calc
          u - w = q - v := hEq.symm
          _ = 0 := by simpa [hvqEq]
      have huwEq : u = w := sub_eq_zero.mp hZero
      exact huw huwEq
    have hwq : w ≠ q := by
      intro hwqEq
      have hEq : q + w = u + v := by
        dsimp [q]
        abel_nf
      have huvEq : u + v = -w := by
        calc
          u + v = q + w := hEq.symm
          _ = -q := by simpa [hwqEq] using l09_add_self_eq_neg q
          _ = -w := by simpa [hwqEq]
      have hsum0 : u + v + w = 0 := by
        simpa [huvEq, add_assoc]
      exact hsum hsum0
    have hqnot : q ∉ ({u, v, w} : Finset L09V) := by
      simp [huq.symm, hvq.symm, hwq.symm]
    have hx := hall q hqnot
    rcases (l09_quadruple_mem_sourceOrbit_iff huv huw hvw hqnot).1 hx with
      h0 | h1 | h2 | h3
    · exact hsum h0
    · have hsum0 : u + v + w = 0 := by
        have hEq : -(u + v + w) = u + v + q := by
          calc
            -(u + v + w) = -u + (-v + -w) := by abel_nf
            _ = u + (u + (v + (v + -w))) := by
                  rw [← l09_add_self_eq_neg u, ← l09_add_self_eq_neg v]
                  abel_nf
            _ = u + v + q := by
                  dsimp [q]
                  simp [sub_eq_add_neg]
                  abel_nf
        have hneg : -(u + v + w) = 0 := by
          calc
            -(u + v + w) = u + v + q := hEq
            _ = 0 := h1
        simpa using congrArg Neg.neg hneg
      exact hsum hsum0
    · have huv0 : v - u = 0 := by
        have hEq : v - u = u + w + q := by
          calc
            v - u = v + -u := by simp [sub_eq_add_neg]
            _ = u + (u + v) := by
                  rw [← l09_add_self_eq_neg u]
                  abel_nf
            _ = u + w + q := by
                  dsimp [q]
                  simp [sub_eq_add_neg]
                  abel_nf
        calc
          v - u = u + w + q := hEq
          _ = 0 := h2
      exact huv (sub_eq_zero.mp huv0).symm
    · have huv0 : u - v = 0 := by
        have hEq : u - v = v + w + q := by
          calc
            u - v = u + -v := by simp [sub_eq_add_neg]
            _ = v + (v + u) := by
                  rw [← l09_add_self_eq_neg v]
                  abel_nf
            _ = v + w + q := by
                  dsimp [q]
                  simp [sub_eq_add_neg]
                  abel_nf
        calc
          u - v = v + w + q := hEq
          _ = 0 := h3
      exact huv (sub_eq_zero.mp huv0)

private theorem l09_symmetry_maps_affineLines
    {σ : Equiv.Perm (Fin 9)} (hσ : σ ∈ Sym l09_orientedDirectMap) :
    ∀ u v w : L09V, u ≠ v → u ≠ w → v ≠ w →
      u + v + w = 0 →
        l09_unrelabel σ u + l09_unrelabel σ v + l09_unrelabel σ w = 0 := by
  let τ : Equiv.Perm L09V := l09_unrelabel σ
  have hσinv : σ⁻¹ ∈ Sym l09_orientedDirectMap := (Sym l09_orientedDirectMap).inv_mem hσ
  intro u v w huv huw hvw hsum
  have hall :=
    (l09_affineLine_iff_forall_quadruples_mem_sourceOrbit huv huw hvw).1 hsum
  have huvτ : τ u ≠ τ v := τ.injective.ne_iff.mpr huv
  have huwτ : τ u ≠ τ w := τ.injective.ne_iff.mpr huw
  have hvwτ : τ v ≠ τ w := τ.injective.ne_iff.mpr hvw
  refine (l09_affineLine_iff_forall_quadruples_mem_sourceOrbit huvτ huwτ hvwτ).2 ?_
  intro q hq
  let p : L09V := τ⁻¹ q
  have hpnot : p ∉ ({u, v, w} : Finset L09V) := by
    intro hp
    have hp' : p = u ∨ p = v ∨ p = w := by
      simpa [or_left_comm, or_assoc, or_comm] using hp
    have hqmem : q ∈ ({τ u, τ v, τ w} : Finset L09V) := by
      rcases hp' with hp' | hp' | hp'
      · have : q = τ u := by
          subst hp'
          simp [p, τ]
        simpa [this]
      · have : q = τ v := by
          subst hp'
          simp [p, τ]
        simpa [this]
      · have : q = τ w := by
          subst hp'
          simp [p, τ]
        simpa [this]
    exact hq hqmem
  have hx :
      l09_rowOfFinset (insert p ({u, v, w} : Finset L09V)) ∈
        sourceOrbit l09_asl23_G l09_A0Row := hall p hpnot
  have hx' :
      (l09_rowOfFinset (insert p ({u, v, w} : Finset L09V))).rightAct σ⁻¹ ∈
        sourceOrbit l09_asl23_G l09_A0Row :=
    (l09_mem_sourceOrbit_iff_rightAct_of_mem_Sym hσinv _).1 hx
  have hrow :
      (l09_rowOfFinset (insert p ({u, v, w} : Finset L09V))).rightAct σ⁻¹ =
        l09_rowOfFinset (insert q ({τ u, τ v, τ w} : Finset L09V)) := by
    rw [l09_rowOfFinset_rightAct]
    congr 1
    ext x
    simp [p, τ, or_left_comm, or_assoc, or_comm]
  simpa [hrow] using hx'

private theorem l09_symmetry_preservesAffineLines
    {σ : Equiv.Perm (Fin 9)} (hσ : σ ∈ Sym l09_orientedDirectMap) :
    l09_preservesAffineLines (l09_unrelabel σ) := by
  let τ : Equiv.Perm L09V := l09_unrelabel σ
  have hσinv : σ⁻¹ ∈ Sym l09_orientedDirectMap := (Sym l09_orientedDirectMap).inv_mem hσ
  intro u v w huv huw hvw
  constructor
  · exact l09_symmetry_maps_affineLines hσ u v w huv huw hvw
  · intro hτ
    have hback :
        l09_unrelabel σ⁻¹ (τ u) + l09_unrelabel σ⁻¹ (τ v) + l09_unrelabel σ⁻¹ (τ w) = 0 :=
      l09_symmetry_maps_affineLines hσinv (τ u) (τ v) (τ w)
        (τ.injective.ne_iff.mpr huv) (τ.injective.ne_iff.mpr huw) (τ.injective.ne_iff.mpr hvw) hτ
    have hu' : l09_unrelabel σ⁻¹ (τ u) = u := by
      simpa [τ, l09_unrelabel_inv] using τ.symm_apply_apply u
    have hv' : l09_unrelabel σ⁻¹ (τ v) = v := by
      simpa [τ, l09_unrelabel_inv] using τ.symm_apply_apply v
    have hw' : l09_unrelabel σ⁻¹ (τ w) = w := by
      simpa [τ, l09_unrelabel_inv] using τ.symm_apply_apply w
    rw [hu', hv', hw'] at hback
    exact hback

private theorem l09_symmetry_fixing_A0_mem_asl
    {σ : Equiv.Perm (Fin 9)} (hσSym : σ ∈ Sym l09_orientedDirectMap)
    (hσA0 : l09_A0Row.rightAct σ = l09_A0Row) :
    σ ∈ l09_asl23_G := by
  have hσAGL : σ ∈ l09_agl23_G :=
    (l09_mem_agl23_iff_preservesAffineLines σ).2
      (l09_symmetry_preservesAffineLines hσSym)
  have hq0fix : l09_q0Row.rightAct σ = l09_q0Row := by
    have hmap := hσSym l09_A0Row
    have hA0mem : l09_A0Row ∈ sourceOrbit l09_asl23_G l09_A0Row := ⟨1, by simp⟩
    have hbase : l09_orientedDirectMap l09_A0Row = l09_q0Row := by
      rw [l09_orientedDirectMap_of_mem_sourceOrbit hA0mem]
      rw [show l09_orientedPointFPFLabel.toSourceOrbitLabel
          = sourceOrbitLabelOfFixedTarget l09_q0FixedTarget by
            simp [l09_orientedPointFPFLabel]]
      simpa [l09_q0FixedTarget] using
        (sourceOrbitLabelOfFixedTarget_apply_self l09_q0FixedTarget)
    have hfixLabel :
        l09_orientedDirectMap l09_A0Row =
          (l09_orientedDirectMap l09_A0Row).rightAct σ := by
      simpa [hσA0] using hmap
    rw [hbase] at hfixLabel
    simpa [hbase] using hfixLabel.symm
  rcases hσAGL with ⟨g, t, rfl⟩
  have hA0mem : ∀ v : L09V, v ∈ l09_A0 ↔ l09_affinePerm g t v ∈ l09_A0 := by
    intro v
    exact l09_mem_iff_of_row_rightAct_eq l09_A0 (l09_affinePerm g t) hσA0 v
  have hq0mem : ∀ v : L09V, v ∈ ({l09_q0} : Finset L09V) ↔
      l09_affinePerm g t v ∈ ({l09_q0} : Finset L09V) := by
    intro v
    exact l09_mem_iff_of_row_rightAct_eq ({l09_q0} : Finset L09V) (l09_affinePerm g t) (by
      simpa [l09_q0Row_eq_pointRow] using hq0fix) v
  have h0A : l09_affinePerm g t l09_v0 ∈ l09_A0 := (hA0mem l09_v0).1 (by
    simp [l09_A0, l09_L0, l09_v0])
  have h1A : l09_affinePerm g t l09_e1 ∈ l09_A0 := (hA0mem l09_e1).1 (by
    simp [l09_A0, l09_L0, l09_e1])
  have hneg1A : l09_affinePerm g t l09_negE1 ∈ l09_A0 := (hA0mem l09_negE1).1 (by
    simp [l09_A0, l09_L0, l09_negE1])
  have hσe2A : l09_affinePerm g t l09_e2 ∈ l09_A0 := (hA0mem l09_e2).1 (by
    simp [l09_A0, l09_e2])
  have h01 : l09_affinePerm g t l09_v0 ≠ l09_affinePerm g t l09_e1 := by
    intro hEq
    exact l09_v0_ne_e1 ((l09_affinePerm g t).injective hEq)
  have h0neg1 : l09_affinePerm g t l09_v0 ≠ l09_affinePerm g t l09_negE1 := by
    intro hEq
    exact l09_v0_ne_negE1 ((l09_affinePerm g t).injective hEq)
  have h1neg1 : l09_affinePerm g t l09_e1 ≠ l09_affinePerm g t l09_negE1 := by
    intro hEq
    exact l09_e1_ne_negE1 ((l09_affinePerm g t).injective hEq)
  have hsum :
      l09_affinePerm g t l09_v0 +
        l09_affinePerm g t l09_e1 +
        l09_affinePerm g t l09_negE1 = l09_v0 := by
    have hlinNeg : l09_linApply g l09_negE1 = -l09_linApply g l09_e1 := by
      simpa [l09_negE1, l09_e1] using l09_linApply_neg g l09_e1
    ext
    · calc
        (l09_affinePerm g t l09_v0 +
            l09_affinePerm g t l09_e1 +
            l09_affinePerm g t l09_negE1).1
            = t.1 + (t.1 + t.1) := by
                simp [l09_affinePerm, l09_v0, hlinNeg, l09_linApply_zero,
                  add_assoc, add_left_comm, add_comm]
        _ = t.1 * 3 := by ring
        _ = 0 := by
              have hthree : (3 : L09F3) = 0 := by decide
              simpa [hthree]
    · calc
        (l09_affinePerm g t l09_v0 +
            l09_affinePerm g t l09_e1 +
            l09_affinePerm g t l09_negE1).2
            = t.2 + (t.2 + t.2) := by
                simp [l09_affinePerm, l09_v0, hlinNeg, l09_linApply_zero,
                  add_assoc, add_left_comm, add_comm]
        _ = t.2 * 3 := by ring
        _ = 0 := by
              have hthree : (3 : L09F3) = 0 := by decide
              simpa [hthree]
  have h0L0 : l09_affinePerm g t l09_v0 ∈ l09_L0 := by
    exact (l09_sum_zero_triple_in_A0_subset_L0 h0A h1A hneg1A h01 h0neg1 h1neg1 hsum).1
  have h1L0 : l09_affinePerm g t l09_e1 ∈ l09_L0 := by
    exact (l09_sum_zero_triple_in_A0_subset_L0 h0A h1A hneg1A h01 h0neg1 h1neg1 hsum).2.1
  have hneg1L0 : l09_affinePerm g t l09_negE1 ∈ l09_L0 := by
    exact (l09_sum_zero_triple_in_A0_subset_L0 h0A h1A hneg1A h01 h0neg1 h1neg1 hsum).2.2
  have htL0 : t ∈ l09_L0 := by
    have h0eq : l09_affinePerm g t l09_v0 = t := by
      simp [l09_affinePerm, l09_v0, l09_linApply_zero]
    rw [h0eq] at h0L0
    exact h0L0
  have htSecond : t.2 = 0 := l09_mem_L0_iff.mp htL0
  let S0 : Finset L09V :=
    ({l09_affinePerm g t l09_v0, l09_affinePerm g t l09_e1,
      l09_affinePerm g t l09_negE1} : Finset L09V)
  have hS0sub : S0 ⊆ l09_L0 := by
    intro x hx
    rcases (by simpa [S0, or_left_comm, or_assoc, or_comm] using hx :
      x = l09_affinePerm g t l09_v0 ∨
        x = l09_affinePerm g t l09_e1 ∨
        x = l09_affinePerm g t l09_negE1) with h | h | h
    · simpa [h] using h0L0
    · simpa [h] using h1L0
    · simpa [h] using hneg1L0
  have hS0card : S0.card = 3 := by
    simp [S0, h01, h0neg1, h1neg1]
  have hL0card : l09_L0.card = 3 := by decide
  have hS0eq : S0 = l09_L0 := by
    apply Finset.eq_of_subset_of_card_le hS0sub
    rw [hL0card, hS0card]
  have h2neq0 : l09_affinePerm g t l09_e2 ≠ l09_affinePerm g t l09_v0 := by
    intro hEq
    have hpre : l09_e2 = l09_v0 := (l09_affinePerm g t).injective hEq
    exact l09_v0_ne_e2 hpre.symm
  have h2neq1 : l09_affinePerm g t l09_e2 ≠ l09_affinePerm g t l09_e1 := by
    intro hEq
    have hpre : l09_e2 = l09_e1 := (l09_affinePerm g t).injective hEq
    exact l09_e1_ne_e2 hpre.symm
  have h2neqneg1 : l09_affinePerm g t l09_e2 ≠ l09_affinePerm g t l09_negE1 := by
    intro hEq
    have hpre : l09_e2 = l09_negE1 := (l09_affinePerm g t).injective hEq
    exact l09_negE1_ne_e2 hpre.symm
  have hσe2NotL0 : l09_affinePerm g t l09_e2 ∉ l09_L0 := by
    intro hmem
    have hmemS : l09_affinePerm g t l09_e2 ∈ S0 := by simpa [hS0eq] using hmem
    rcases (by simpa [S0, or_left_comm, or_assoc, or_comm] using hmemS :
      l09_affinePerm g t l09_e2 = l09_affinePerm g t l09_v0 ∨
        l09_affinePerm g t l09_e2 = l09_affinePerm g t l09_e1 ∨
        l09_affinePerm g t l09_e2 = l09_affinePerm g t l09_negE1) with h | h | h
    · exact h2neq0 h
    · exact h2neq1 h
    · exact h2neqneg1 h
  have hσe2SecondNonzero : (l09_affinePerm g t l09_e2).2 ≠ 0 := by
    intro hZero
    exact hσe2NotL0 ((l09_mem_L0_iff).2 hZero)
  have hσe2Eq : l09_affinePerm g t l09_e2 = l09_e2 :=
    l09_eq_e2_of_mem_A0_of_second_ne_zero hσe2A hσe2SecondNonzero
  have hq0Eq : l09_affinePerm g t l09_q0 = l09_q0 := by
    have hmem := (hq0mem l09_q0).1 (by simp)
    simpa using hmem
  have hτe2Eq' : l09_linApply g l09_e2 + t = l09_e2 := by
    simpa [l09_affinePerm] using hσe2Eq
  have hge1Eq : l09_linApply g l09_e1 = l09_e1 := by
    have hEq :
        l09_linApply g l09_e1 + (l09_linApply g l09_e2 + t) = l09_e1 + l09_e2 := by
      have hEq' : t + l09_linApply g (l09_e2 + l09_e1) = l09_e1 + l09_e2 := by
        have hEq0 : l09_linApply g (l09_e2 + l09_e1) + t = l09_e1 + l09_e2 := by
          have : l09_affinePerm g t (l09_e2 + l09_e1) = l09_e1 + l09_e2 := by
            simpa [l09_q0, l09_e1, l09_e2, add_assoc, add_left_comm, add_comm]
              using hq0Eq
          simpa [l09_affinePerm] using this
        simpa [add_assoc, add_left_comm, add_comm] using hEq0
      have hEq'' : t + (l09_linApply g l09_e2 + l09_linApply g l09_e1) = l09_e1 + l09_e2 := by
        simpa [l09_linApply_add, add_assoc, add_left_comm, add_comm] using hEq'
      simpa [add_assoc, add_left_comm, add_comm] using hEq''
    rw [hτe2Eq'] at hEq
    exact add_right_cancel hEq
  have hge2Second : (l09_linApply g l09_e2).2 = 1 := by
    have hsnd := congrArg Prod.snd hσe2Eq
    simpa [l09_affinePerm, htSecond, l09_e2] using hsnd
  have hdetVal : ((l09_linearDetHom g : L09F3ˣ) : L09F3) = 1 := by
    have hor : l09_orient (l09_linApply g l09_e1) (l09_linApply g l09_e2) = 1 := by
      rw [hge1Eq]
      simpa [l09_orient, l09_e1, hge2Second]
    calc
      ((l09_linearDetHom g : L09F3ˣ) : L09F3)
          = l09_orient (l09_linApply g l09_e1) (l09_linApply g l09_e2) := by
              simpa using (l09_orient_linApply_e1_e2 g).symm
      _ = 1 := hor
  refine ⟨g, t, rfl, ?_⟩
  ext
  exact hdetVal

private theorem sym_l09_orientedDirectMap_le :
    Sym l09_orientedDirectMap ≤ l09_asl23_G := by
  intro σ hσ
  have hA0orbit : l09_A0Row.rightAct σ ∈ sourceOrbit l09_asl23_G l09_A0Row :=
    (l09_mem_sourceOrbit_iff_rightAct_of_mem_Sym hσ l09_A0Row).1 ⟨1, by simp⟩
  rcases hA0orbit with ⟨γ, hγ⟩
  let γp : Equiv.Perm (Fin 9) := (γ : Equiv.Perm (Fin 9))
  have hγsym : γp ∈ Sym l09_orientedDirectMap :=
    IsGMap.le_Sym l09_orientedDirectMap_isGMap γ.property
  have hδsym : σ * γp⁻¹ ∈ Sym l09_orientedDirectMap :=
    (Sym l09_orientedDirectMap).mul_mem hσ
      ((Sym l09_orientedDirectMap).inv_mem hγsym)
  have hδA0 : l09_A0Row.rightAct (σ * γp⁻¹) = l09_A0Row := by
    calc
      l09_A0Row.rightAct (σ * γp⁻¹)
          = (l09_A0Row.rightAct σ).rightAct γp⁻¹ := by
              rw [BoolSeq.rightAct_mul]
      _ = (l09_A0Row.rightAct γp).rightAct γp⁻¹ := by
            simpa [γp] using congrArg (fun x => x.rightAct γp⁻¹) hγ
      _ = l09_A0Row := by
            rw [← BoolSeq.rightAct_mul]
            simp
  have hδ : σ * γp⁻¹ ∈ l09_asl23_G := l09_symmetry_fixing_A0_mem_asl hδsym hδA0
  have hdecomp : σ = (σ * γp⁻¹) * γp := by
    ext i
    simp
  rw [hdecomp]
  exact l09_asl23_G.mul_mem hδ γ.property

/-- Exact symmetry of the literal oriented direct L09 map. -/
theorem l09_orientedDirectMap_symmetry_exact :
    Sym l09_orientedDirectMap = l09_asl23_G := by
  apply le_antisymm
  · exact sym_l09_orientedDirectMap_le
  · exact IsGMap.le_Sym l09_orientedDirectMap_isGMap

/-- The concrete L09 literal `ASL(2,3)` subgroup is fixed-point-free representable
by the literal oriented direct map. -/
theorem l09_asl23_fpfRepresentable :
    FPFRepresentable l09_asl23_G := by
  exact ⟨l09_orientedDirectMap,
    l09_orientedDirectMap_symmetry_exact,
    l09_orientedDirectMap_fixedPointFree⟩

end

end PermGroupBoolean.Q2fpf

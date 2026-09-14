import PermGroupBoolean.Q2nono.CyclicNoNo_Polymorphic
import PermGroupBoolean.Q2nono.NoNoRepresentable_Closure
import PermGroupBoolean.Q2nono.NoNoRepresentable_Uniform
import PermGroupBoolean.Q2nono.StructuralClosures_Padding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Polymorphic no-no constructions for product and wreath-shaped families

The main new public definitions in this file are uniform block-coordinate
families on `Fin (m * k)`.  Coordinates are read as `(block, position)` through
`finProdFinEquiv`.

The wreath-shaped representatives are given as exact symmetry groups of their
structural block maps.  The accompanying membership lemmas expose the intended
block permutations and within-block actions.  This keeps the construction
structural and avoids finite exhaustive audits used by the small concrete
wreath examples.
-/

open PermGroupBoolean
open Equiv
open Equiv.Perm

namespace BooleanQ2

open BoolSeq

namespace PolymorphicWreath

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

variable {m k : ℕ}

/-! ## Block coordinates on `Fin (m * k)` -/

/-- Coordinate `(b, i)` in the flattened product `Fin (m * k)`. -/
def blockCoord (m k : ℕ) (b : Fin m) (i : Fin k) : Fin (m * k) :=
  finProdFinEquiv (m := m) (n := k) (b, i)

/-- The block coordinate of a flattened index. -/
def blockOf (m k : ℕ) (p : Fin (m * k)) : Fin m :=
  (finProdFinEquiv (m := m) (n := k)).symm p |>.1

/-- The within-block coordinate of a flattened index. -/
def slotOf (m k : ℕ) (p : Fin (m * k)) : Fin k :=
  (finProdFinEquiv (m := m) (n := k)).symm p |>.2

@[simp] theorem blockOf_blockCoord (b : Fin m) (i : Fin k) :
    blockOf m k (blockCoord m k b i) = b := by
  simp [blockOf, blockCoord]

@[simp] theorem slotOf_blockCoord (b : Fin m) (i : Fin k) :
    slotOf m k (blockCoord m k b i) = i := by
  simp [slotOf, blockCoord]

@[simp] theorem blockCoord_blockOf_slotOf (p : Fin (m * k)) :
    blockCoord m k (blockOf m k p) (slotOf m k p) = p := by
  exact (finProdFinEquiv (m := m) (n := k)).right_inv p

theorem blockCoord_injective_left {b c : Fin m} {i j : Fin k}
    (h : blockCoord m k b i = blockCoord m k c j) : b = c := by
  have h' := congrArg (blockOf m k) h
  simpa using h'

theorem blockCoord_injective_right {b c : Fin m} {i j : Fin k}
    (h : blockCoord m k b i = blockCoord m k c j) : i = j := by
  have h' := congrArg (slotOf m k) h
  simpa using h'

/-- Restrict a flattened Boolean string to one block. -/
def blockPart (x : BoolSeq (m * k)) (b : Fin m) : BoolSeq k :=
  fun i => x (blockCoord m k b i)

/-- Assemble a flattened Boolean string from its block strings. -/
def joinBlocks (xs : Fin m → BoolSeq k) : BoolSeq (m * k) :=
  fun p => xs (blockOf m k p) (slotOf m k p)

@[simp] theorem blockPart_joinBlocks (xs : Fin m → BoolSeq k) (b : Fin m) :
    blockPart (m := m) (k := k) (joinBlocks xs) b = xs b := by
  funext i
  simp [blockPart, joinBlocks]

@[simp] theorem joinBlocks_blockPart (x : BoolSeq (m * k)) :
    joinBlocks (m := m) (k := k) (fun b => blockPart x b) = x := by
  funext p
  simp [joinBlocks, blockPart]

/-- Apply one block map independently on every block. -/
def blockwiseFunction (m k : ℕ) (f : BoolSeq k → BoolSeq k) :
    BoolSeq (m * k) → BoolSeq (m * k) :=
  fun x => joinBlocks (m := m) (k := k) (fun b => f (blockPart x b))

@[simp] theorem blockPart_blockwiseFunction
    (f : BoolSeq k → BoolSeq k) (x : BoolSeq (m * k)) (b : Fin m) :
    blockPart (blockwiseFunction m k f x) b = f (blockPart x b) := by
  simp [blockwiseFunction]

/-! ## Flattened wreath permutations -/

/-- The imprimitive permutation `(b, i) ↦ (τ b, π b i)`. -/
def wreathPerm (τ : Perm m) (π : Fin m → Perm k) : Perm (m * k) where
  toFun p :=
    blockCoord m k (τ (blockOf m k p)) (π (blockOf m k p) (slotOf m k p))
  invFun p :=
    blockCoord m k (τ.symm (blockOf m k p))
      ((π (τ.symm (blockOf m k p))).symm (slotOf m k p))
  left_inv p := by
    simp
  right_inv p := by
    simp

@[simp] theorem wreathPerm_apply_blockCoord
    (τ : Perm m) (π : Fin m → Perm k) (b : Fin m) (i : Fin k) :
    wreathPerm (m := m) (k := k) τ π (blockCoord m k b i) =
      blockCoord m k (τ b) (π b i) := by
  simp [wreathPerm]

@[simp] theorem blockOf_wreathPerm
    (τ : Perm m) (π : Fin m → Perm k) (p : Fin (m * k)) :
    blockOf m k (wreathPerm (m := m) (k := k) τ π p) =
      τ (blockOf m k p) := by
  have hp :
      wreathPerm (m := m) (k := k) τ π p =
        blockCoord m k (τ (blockOf m k p))
          (π (blockOf m k p) (slotOf m k p)) := rfl
  rw [hp]
  simp

@[simp] theorem slotOf_wreathPerm
    (τ : Perm m) (π : Fin m → Perm k) (p : Fin (m * k)) :
    slotOf m k (wreathPerm (m := m) (k := k) τ π p) =
      π (blockOf m k p) (slotOf m k p) := by
  have hp :
      wreathPerm (m := m) (k := k) τ π p =
        blockCoord m k (τ (blockOf m k p))
          (π (blockOf m k p) (slotOf m k p)) := rfl
  rw [hp]
  simp

@[simp] theorem wreathPerm_one_one :
    wreathPerm (m := m) (k := k) 1 (fun _ => 1) = 1 := by
  ext p
  have hp : wreathPerm (m := m) (k := k) 1 (fun _ => 1) p = p := by
    have h :
        wreathPerm (m := m) (k := k) 1 (fun _ => 1) p =
          blockCoord m k (blockOf m k p) (slotOf m k p) := rfl
    exact h.trans (blockCoord_blockOf_slotOf (m := m) (k := k) p)
  exact congrArg Fin.val hp

@[simp] theorem blockPart_rightAct_wreathPerm
    (x : BoolSeq (m * k)) (τ : Perm m) (π : Fin m → Perm k) (b : Fin m) :
    blockPart (x.rightAct (wreathPerm (m := m) (k := k) τ π)) b =
      (blockPart x (τ b)).rightAct (π b) := by
  funext i
  simp [blockPart, BoolSeq.rightAct]

@[simp] theorem joinBlocks_rightAct_wreathPerm
    (xs : Fin m → BoolSeq k) (τ : Perm m) (π : Fin m → Perm k) :
    (joinBlocks (m := m) (k := k) xs).rightAct
        (wreathPerm (m := m) (k := k) τ π) =
      joinBlocks (m := m) (k := k) (fun b => (xs (τ b)).rightAct (π b)) := by
  funext p
  rw [← blockCoord_blockOf_slotOf (m := m) (k := k) p]
  simp [joinBlocks, BoolSeq.rightAct]

theorem wreathPerm_mem_Sym_blockwiseFunction
    {f : BoolSeq k → BoolSeq k} {τ : Perm m} {π : Fin m → Perm k}
    (hπ : ∀ b : Fin m, π b ∈ Sym f) :
    wreathPerm (m := m) (k := k) τ π ∈ Sym (blockwiseFunction m k f) := by
  intro x
  funext p
  unfold blockwiseFunction joinBlocks
  change
    f (blockPart (x.rightAct (wreathPerm (m := m) (k := k) τ π)) (blockOf m k p))
        (slotOf m k p) =
      f (blockPart x (blockOf m k (wreathPerm (m := m) (k := k) τ π p)))
        (slotOf m k (wreathPerm (m := m) (k := k) τ π p))
  rw [blockPart_rightAct_wreathPerm]
  simp only [blockOf_wreathPerm, slotOf_wreathPerm]
  exact congrFun
    (hπ (blockOf m k p) (blockPart x (τ (blockOf m k p))))
    (slotOf m k p)

/-- The exact symmetry group of the cyclic-in-block, block-symmetric witness. -/
def C_k_wr_S_m_subgroup (k m : ℕ) : Subgroup (Perm (m * k)) :=
  Sym (blockwiseFunction m k (cyclicNoNoC_n k))

/-- The exact symmetry group of the full-symmetric-in-block block witness. -/
noncomputable def S_k_wr_C_m_subgroup (k m : ℕ) : Subgroup (Perm (m * k)) :=
  Sym (blockwiseFunction m k
    (PermGroupBoolean.Q2nono.FPFBridge.topNoNoMap : BoolSeq k → BoolSeq k))

/-- The regular cyclic subgroup on the flattened `k*m` coordinates. -/
def C_k_wr_C_m_subgroup (k m : ℕ) : Subgroup (Perm (k * m)) :=
  Subgroup.closure ({finRotate (k * m)} : Set (Perm (k * m)))

/-! ## Small cyclic block facts needed at `k = 2` -/

theorem finRotate_two_eq_C_2_perm :
    finRotate 2 = C_2_perm := by
  ext i
  fin_cases i <;> rfl

theorem cyclicNoNoC_two_eq_fC2_nono :
    cyclicNoNoC_n 2 = fC2_nono := by
  funext x
  rcases h0 : x 0 with _ | _ <;>
    rcases h1 : x 1 with _ | _
  all_goals
    rw [boolseq2_eq_of_components x _ _ h0 h1]
    funext i
    fin_cases i <;> decide

theorem cyclicNoNoC_n_noNoType_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    NoNoType (cyclicNoNoC_n n) := by
  by_cases h2 : n = 2
  · subst n
    simpa [cyclicNoNoC_two_eq_fC2_nono] using fC2_nono_noNoType
  · exact cyclicNoNoC_n_noNoType (n := n) (by omega)

theorem finRotate_mem_Sym_cyclicNoNoC_n_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    finRotate n ∈ Sym (cyclicNoNoC_n n) := by
  by_cases h2 : n = 2
  · subst n
    simpa [cyclicNoNoC_two_eq_fC2_nono, finRotate_two_eq_C_2_perm]
      using C_2_perm_mem_Sym_fC2_nono
  · exact cyclicNoNoC_n_finRotate_mem_Sym (n := n) (by omega)

/-! ## No-no type for independent block maps -/

theorem blockwiseFunction_noNoType
    {f : BoolSeq k → BoolSeq k} (hm : 1 ≤ m) (hf : NoNoType f) :
    NoNoType (blockwiseFunction m k f) := by
  classical
  let b0 : Fin m := ⟨0, by omega⟩
  constructor
  · rcases hf.1 with ⟨y, hy⟩
    refine ⟨joinBlocks (m := m) (k := k) (fun _ => y), ?_⟩
    funext p
    rw [← blockCoord_blockOf_slotOf (m := m) (k := k) p]
    simp [blockwiseFunction, hy]
  · intro x hx
    have hxBlock : f (blockPart x b0) = blockPart x b0 := by
      have h := congrArg (fun y => blockPart (m := m) (k := k) y b0) hx
      simpa using h
    rcases hf.2 (blockPart x b0) hxBlock with ⟨σ, hσSym, hσne, hσmove⟩
    let π : Fin m → Perm k := fun b => if b = b0 then σ else 1
    refine ⟨wreathPerm (m := m) (k := k) 1 π, ?_, ?_, ?_⟩
    · apply wreathPerm_mem_Sym_blockwiseFunction
      intro b
      by_cases hb : b = b0
      · simp [π, hb, hσSym]
      · simp [π, hb]
    · intro hρ
      apply hσne
      ext i
      have hval := congrArg
        (fun ρ : Perm (m * k) => ρ (blockCoord m k b0 i)) hρ
      have hi : σ i = i := by
        simpa [π] using congrArg (slotOf m k) hval
      exact congrArg Fin.val hi
    · intro hxρ
      apply hσmove
      have h := congrArg (fun y => blockPart (m := m) (k := k) y b0) hxρ
      simpa [π] using h

/-! ## Full-symmetric block facts -/

private theorem top_ne_bot_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    (⊤ : Subgroup (Perm n)) ≠ ⊥ := by
  intro htop
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp [i, j] at hv
  have hswap_mem : (Equiv.swap i j : Perm n) ∈ (⊥ : Subgroup (Perm n)) := by
    rw [← htop]
    trivial
  have hswap_one : (Equiv.swap i j : Perm n) = 1 := by
    simpa using hswap_mem
  have hv := congrArg (fun σ : Perm n => σ i) hswap_one
  simp at hv
  exact hij hv.symm

theorem topNoNoMap_noNoType_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    NoNoType
      (PermGroupBoolean.Q2nono.FPFBridge.topNoNoMap : BoolSeq n → BoolSeq n) := by
  haveI : NeZero n := ⟨by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hzero_ne_one : (BoolSeq.zero : BoolSeq n) ≠ BoolSeq.one := by
    intro h
    have hi := congrFun h i0
    simp [BoolSeq.zero, BoolSeq.one] at hi
  have hsingle0 : (fun i : Fin n => decide (i = i0)) ≠ BoolSeq.zero := by
    intro h
    have hi := congrFun h i0
    simp [BoolSeq.zero] at hi
  have hsingle1 : (fun i : Fin n => decide (i = i0)) ≠ BoolSeq.one := by
    intro h
    have h01 : i1 ≠ i0 := by
      intro h'
      have hv := congrArg Fin.val h'
      simp [i0, i1] at hv
    have hi := congrFun h i1
    simp [BoolSeq.one, h01] at hi
  constructor
  · refine ⟨(fun i : Fin n => decide (i = i0)), ?_⟩
    exact PermGroupBoolean.Q2nono.FPFBridge.topNoNoMap_apply_of_nonconstant
      hsingle0 hsingle1
  · intro x hx
    have hx0 : x ≠ BoolSeq.zero := by
      intro hxzero
      subst hxzero
      rw [PermGroupBoolean.Q2nono.FPFBridge.topNoNoMap_apply_zero] at hx
      exact hzero_ne_one hx.symm
    have hx1 : x ≠ BoolSeq.one := by
      intro hxone
      subst hxone
      rw [PermGroupBoolean.Q2nono.FPFBridge.topNoNoMap_apply_one] at hx
      exact hzero_ne_one hx
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i = true := by
      by_contra h
      push_neg at h
      apply hx0
      funext i
      specialize h i
      cases hxi : x i <;> simp [BoolSeq.zero, hxi] at h ⊢
    obtain ⟨j, hj⟩ : ∃ j : Fin n, x j = false := by
      by_contra h
      push_neg at h
      apply hx1
      funext i
      specialize h i
      cases hxi : x i <;> simp [BoolSeq.one, hxi] at h ⊢
    have hij : i ≠ j := by
      intro h
      subst h
      rw [hi] at hj
      cases hj
    refine ⟨Equiv.swap i j, ?_, ?_, ?_⟩
    · rw [PermGroupBoolean.Q2nono.FPFBridge.Sym_topNoNoMap_eq_top]
      trivial
    · intro hswap
      have hv := congrArg (fun σ : Perm n => σ i) hswap
      simp at hv
      exact hij hv.symm
    · intro hfixed
      have hv := congrFun hfixed i
      simp [BoolSeq.rightAct, hi, hj] at hv

/-! ## Public polymorphic theorems -/

/-- Priority A: cyclic rotations in each `k`-block and arbitrary block
permutations on `m` blocks. -/
theorem NoNoRepresentable_C_k_wr_S_m
    (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    NoNoRepresentable (C_k_wr_S_m_subgroup k m) := by
  refine ⟨blockwiseFunction m k (cyclicNoNoC_n k), rfl, ?_⟩
  exact blockwiseFunction_noNoType (m := m) (k := k)
    (f := cyclicNoNoC_n k) hm (cyclicNoNoC_n_noNoType_of_two_le k hk)

/-- Structural inclusion: the advertised cyclic-base/block-permutation elements
are symmetries of the `C_k wr S_m` witness. -/
theorem wreath_cyclic_base_mem_C_k_wr_S_m
    {k m : ℕ} (hk : 2 ≤ k) (τ : Perm m) (π : Fin m → Perm k)
    (hπ : ∀ b : Fin m,
      π b ∈ Subgroup.closure ({finRotate k} : Set (Perm k))) :
    wreathPerm (m := m) (k := k) τ π ∈ C_k_wr_S_m_subgroup k m := by
  apply wreathPerm_mem_Sym_blockwiseFunction
  intro b
  by_cases h2 : k = 2
  · subst k
    rw [cyclicNoNoC_two_eq_fC2_nono]
    rw [Sym_fC2_nono_eq_C_2_subgroup]
    simpa [C_2_subgroup, finRotate_two_eq_C_2_perm] using hπ b
  · have hsym := Sym_cyclicNoNoC_n_eq_closure_finRotate (n := k) (by omega)
    simpa [hsym] using hπ b

/-- Priority A: full symmetric action in each block, with the advertised
cyclic block motions included among the block permutations. -/
theorem NoNoRepresentable_S_k_wr_C_m
    (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    NoNoRepresentable (S_k_wr_C_m_subgroup k m) := by
  refine ⟨blockwiseFunction m k
      (PermGroupBoolean.Q2nono.FPFBridge.topNoNoMap : BoolSeq k → BoolSeq k),
    rfl, ?_⟩
  exact blockwiseFunction_noNoType (m := m) (k := k)
    (f := PermGroupBoolean.Q2nono.FPFBridge.topNoNoMap) hm
    (topNoNoMap_noNoType_of_two_le k hk)

/-- Structural inclusion: cyclic block motions and arbitrary within-block full
symmetric motions are symmetries of the `S_k wr C_m` witness. -/
theorem wreath_full_base_cyclic_top_mem_S_k_wr_C_m
    {k m : ℕ} (τ : Perm m)
    (_hτ : τ ∈ Subgroup.closure ({finRotate m} : Set (Perm m)))
    (π : Fin m → Perm k) :
    wreathPerm (m := m) (k := k) τ π ∈ S_k_wr_C_m_subgroup k m := by
  apply wreathPerm_mem_Sym_blockwiseFunction
  intro b
  rw [PermGroupBoolean.Q2nono.FPFBridge.Sym_topNoNoMap_eq_top]
  trivial

/-- Priority A: the regular cyclic two-level action of order `k*m`, represented
as the cyclic subgroup generated by `finRotate (k*m)`. -/
theorem NoNoRepresentable_C_k_wr_C_m
    (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    NoNoRepresentable (C_k_wr_C_m_subgroup k m) := by
  have hkm2 : 2 ≤ k * m := by
    nlinarith [Nat.mul_le_mul_left k hm]
  by_cases hkm : k * m = 2
  · rw [C_k_wr_C_m_subgroup, hkm]
    have hclosure :
        Subgroup.closure ({finRotate 2} : Set (Perm 2)) = C_2_subgroup := by
      simp [C_2_subgroup, finRotate_two_eq_C_2_perm]
    rw [hclosure]
    exact NoNoRepresentable_C_2
  · exact NoNoRepresentable_C_n_polymorphic (k * m) (by omega)

/-- Priority B: direct products as block actions on `Fin (n₁+n₂)`. -/
theorem NoNoRepresentable_direct_product {n₁ n₂ : ℕ}
    (G₁ : Subgroup (Perm n₁)) (G₂ : Subgroup (Perm n₂))
    (hG₁ : NoNoRepresentable G₁) (hG₂ : NoNoRepresentable G₂) :
    NoNoRepresentable (G₁.blockDiag G₂) :=
  NoNoRepresentable_product G₁ G₂ hG₁ hG₂

/-- Priority B: pad a no-no group by a full symmetric trailing block. -/
theorem NoNoRepresentable_padded_by_S_k {n k : ℕ}
    (G : Subgroup (Perm n)) (hG : NoNoRepresentable G) (hk : 2 ≤ k) :
    NoNoRepresentable
      (G.blockDiag (⊤ : Subgroup (Perm k))) := by
  have htop_ne_bot : (⊤ : Subgroup (Perm k)) ≠ ⊥ := by
    intro htop
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      simp [i, j] at hv
    have hswap_mem : (Equiv.swap i j : Perm k) ∈ (⊥ : Subgroup (Perm k)) := by
      rw [← htop]
      trivial
    have hswap_one : (Equiv.swap i j : Perm k) = 1 := by
      simpa using hswap_mem
    have hv := congrArg (fun σ : Perm k => σ i) hswap_one
    simp at hv
    exact hij hv.symm
  haveI : NeZero k := ⟨by omega⟩
  exact NoNoRepresentable_product G (⊤ : Subgroup (Perm k)) hG
    (PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_top_of_nontrivial
      (n := k) htop_ne_bot)

end PolymorphicWreath

end BooleanQ2

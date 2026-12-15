import FPF.Binary
import NONO.Minimum

/-!
# Leaving a whole rank available

A single exact binary coloring gives the exact symmetry group for
*any* replacement rule on *any* one rank. This includes prescribed
families of fixed points, with the two quantifier orders distinguished.
-/

open scoped Pointwise symmDiff
open MulAction BooleanFixedPointSymmetry BooleanFixedPointSymmetry.SetModel PermGroupBoolean

namespace FPF
variable {V : Type*} {G : Subgroup (Equiv.Perm V)} {k : ℕ}

/-- The rank k rows carry no information. Empty outputs at other ranks
are allowed only at the two endpoints. -/
def RankWitness (G : Subgroup (Equiv.Perm V)) (k : ℕ) (u : Set V → Set V) : Prop :=
  Aut u = G ∧ (∀ A : Set V, A.ncard = k → u A = ∅) ∧
    ∀ A : Set V, A.ncard ≠ k → A ≠ ∅ → A ≠ Set.univ → u A ≠ ∅

/-- Write t at rank k, keeping the same outside rule for all t. -/
noncomputable def patch (k : ℕ) (w t : Set V → Set V) (A : Set V) : Set V :=
  if A.ncard = k then t A else w A

def Respects (k : ℕ) (σ : Equiv.Perm V) (t : Set V → Set V) : Prop :=
  ∀ A : Set V, A.ncard = k → t (σ • A) = σ • t A

def FreeRank (G : Subgroup (Equiv.Perm V)) (k : ℕ) : Prop :=
  ∃ w : Set V → Set V, (∀ A : Set V, A.ncard ≠ k → w A ≠ A) ∧
    ∀ t σ, σ ∈ Aut (patch k w t) ↔ σ ∈ G ∧ Respects k σ t

theorem freeRank_of_witness [Nonempty V] {u : Set V → Set V}
    (hu : RankWitness G k u) : FreeRank G k := by
  classical
  obtain ⟨haut, hz, hn⟩ := hu
  let v (A : Set V) := if u A = ∅ then (Set.univ : Set V) else u A
  let w (A : Set V) := A ∆ v A
  have hw (A : Set V) (_ : A.ncard ≠ k) : w A ≠ A := by
    apply symmDiff_eq_left.not.mpr
    dsimp [v]
    split
    · simp
    · assumption
  have he (σ : Equiv.Perm V) (A : Set V) (ha : A.ncard ≠ k) :
      w (σ • A) = σ • w A ↔ u (σ • A) = σ • u A := by
    simp only [w, Set.smul_set_symmDiff, symmDiff_right_inj]
    by_cases h : σ • A = A
    · rw [h]
      by_cases hem : u A = ∅
      · simp [v, hem]
      simp [v, hem]
    have h₀ : A ≠ ∅ := by rintro rfl; exact h Set.smul_set_empty
    have h₁ : A ≠ Set.univ := by rintro rfl; exact h Set.smul_set_univ
    have hm := hn A ha h₀ h₁
    have hm' := hn (σ • A) (by rwa [rank_smul]) (Set.smul_set_eq_empty.not.mpr h₀)
      (Set.smul_set_eq_univ.not.mpr h₁)
    simp [v, hm, hm']
  refine ⟨w, hw, ?_⟩
  intro t σ
  rw [← haut]
  constructor
  · intro h
    constructor
    · intro A
      by_cases ha : A.ncard = k
      · rw [hz A ha, hz _ ((rank_smul σ A).trans ha), Set.smul_set_empty]
      exact (he σ A ha).mp (by simpa [patch, rank_smul, ha] using h A)
    · intro A ha
      simpa [patch, rank_smul, ha] using h A
  · rintro ⟨hσ, ht⟩ A
    by_cases ha : A.ncard = k
    · simpa [patch, rank_smul, ha] using ht A ha
    simpa [patch, rank_smul, ha] using (he σ A ha).mpr (hσ A)

theorem FreeRank.closed (h : FreeRank G k) : Closed G := by
  obtain ⟨w, -, exactness⟩ := h
  apply closed_of_table (u := patch k w (fun _ => ∅))
  ext σ
  simp [exactness, Respects]

/-- Prescribe exactly a union of orbits in the available rank. -/
theorem FreeRank.fixed_family [Nonempty V] (h : FreeRank G k) (F : Set (Set V))
    (hr : ∀ A ∈ F, A.ncard = k) (hi : ∀ σ ∈ G, ∀ A : Set V, σ • A ∈ F ↔ A ∈ F) :
    ∃ f : Set V → Set V, Aut f = G ∧ ∀ A, f A = A ↔ A ∈ F := by
  classical
  obtain ⟨w, hw, exactness⟩ := h
  let t (A : Set V) := if A ∈ F then A else Aᶜ
  refine ⟨patch k w t, ?_, ?_⟩
  · ext σ
    rw [exactness]
    refine ⟨And.left, fun hσ => ⟨hσ, ?_⟩⟩
    intro A _
    simp [t, hi σ hσ A, Set.smul_set_compl]
  · intro A
    by_cases ha : A.ncard = k
    · by_cases hx : A ∈ F <;> simp [patch, t, ha, hx, compl_ne_self]
    exact iff_of_false (by simpa [patch, ha] using hw A ha) (fun hx => ha (hr A hx))

/-- No maximality assumption on the prescribed orbit. -/
theorem FreeRank.fixed_orbit [Nonempty V] (a : Set V) (h : FreeRank G a.ncard) :
    ∃ f : Set V → Set V, Aut f = G ∧ ∀ A, f A = A ↔ A ∈ orbit G a := by
  apply h.fixed_family (orbit G a)
  · rintro _ ⟨g, rfl⟩
    exact rank_smul g a
  · intro σ hσ A
    exact OrbitCycle.orbit_mem_smul_iff a A (⟨σ, hσ⟩ : G)


/-! For an exact binary coloring of pointed subsets the complete rank
witness can be built directly. The two copies of a flag occur in consecutive
ranks, so we can route its bit away from the requested rank. -/

def reserved (k : ℕ) (c : Set V → V → Prop) (A : Set V) : Set V :=
  {x | (A.ncard < k ∧ (x ∈ A ∨ c A x)) ∨
    (k < A.ncard ∧ (x ∉ A ∨ c (A \ {x}) x))}

theorem reserved_exact [Finite V] (k : ℕ) (c : Set V → V → Prop) (σ : Equiv.Perm V) :
    σ ∈ Aut (reserved k c) ↔ KeepsBinary c σ := by
  rw [mem_row_iff]
  have hmem (A : Set V) (x : V) : σ x ∈ σ • A ↔ x ∈ A :=
    Set.smul_mem_smul_set_iff
  have hdel (A : Set V) (x : V) : σ • A \ {σ x} = σ • (A \ {x}) := by
    rw [Set.smul_set_sdiff, Set.smul_set_singleton]
    rfl
  constructor
  · intro h A x hx
    by_cases hlt : A.ncard < k
    · simpa [reserved, rank_smul, hmem, hx, hlt, hlt.not_gt] using h A x
    have hgt : k < (insert x A).ncard := by
      rw [Set.ncard_insert_of_notMem hx]
      omega
    simpa only [reserved, Set.mem_ofPred_eq, rank_smul, hgt, hgt.not_gt, false_and,
      false_or, true_and, hdel, hmem, Set.mem_insert, not_true_eq_false,
      Set.insert_sdiff_self_of_notMem hx] using h (insert x A) x
  · intro h A x
    by_cases hx : x ∈ A
    · have hd : x ∉ A \ {x} := Set.notMem_sdiff_of_mem (Set.mem_singleton x)
      simp [reserved, rank_smul, hmem, hdel, hx, h _ _ hd]
    simp [reserved, rank_smul, hmem, hx, h A x hx]

theorem witness_of_binary [Finite V] (k : ℕ) (c : Set V → V → Prop)
    (hc : ∀ σ, KeepsBinary c σ ↔ σ ∈ G) : RankWitness G k (reserved k c) := by
  refine ⟨?_, ?_, ?_⟩
  · ext σ
    exact (reserved_exact k c σ).trans (hc σ)
  · intro A ha
    ext x
    simp [reserved, ha]
  · intro A hne h₀ h₁
    apply Set.nonempty_iff_ne_empty.mp
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h₀
      exact ⟨x, .inl ⟨h, Or.inl hx⟩⟩
    · obtain ⟨x, -, hx⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr h₁)
      exact ⟨x, .inr ⟨h, Or.inl hx⟩⟩

theorem freeRank_of_binary [Finite V] [Nonempty V] (k : ℕ) (c : Set V → V → Prop)
    (hc : ∀ σ, KeepsBinary c σ ↔ σ ∈ G) : FreeRank G k :=
  freeRank_of_witness (witness_of_binary k c hc)

theorem Binary.freeRank [Finite V] [Nonempty V] (h : Binary G) (k : ℕ) :
    FreeRank G k := by
  obtain ⟨c, hc⟩ := h
  exact freeRank_of_binary k c hc

/-- In particular every full stabilizer of an ordinary family of subsets
admits the extension on every rank, with no classification hypothesis. -/
theorem freeRank_of_family [Finite V] [Nonempty V] (k : ℕ) (R : Set (Set V))
    (hR : ∀ σ : Equiv.Perm V, (∀ S : Set V, σ • S ∈ R ↔ S ∈ R) ↔ σ ∈ G) :
    FreeRank G k :=
  (binary_of_family R hR).freeRank k

variable {n : ℕ} [NeZero n] {H : Subgroup (Equiv.Perm (Fin n))}

/-- For an invariant nonempty family of moved states on the available rank
we obtain an exact NONO table on Boolean strings with the original action. -/
theorem FreeRank.pointwise_nono (h : FreeRank H k) (F : Set (Set (Fin n)))
    (hr : ∀ A ∈ F, A.ncard = k) (hi : ∀ σ ∈ H, ∀ A : Set (Fin n), σ • A ∈ F ↔ A ∈ F)
    (hex : F.Nonempty) (hout : ∀ A ∈ F, A ∉ Full H) :
    ∃ f : BoolSeq n → BoolSeq n, Sym f = H ∧ PointwiseSymmetryBreakingFixedPointType f ∧
      ∀ x, f x = x ↔ stateSetEquiv x ∈ F := by
  obtain ⟨w, hs, hf⟩ := h.fixed_family F hr hi
  have hsym : Sym (toBoolFunction w) = H := (sym_toBoolFunction w).trans hs
  have he (x : BoolSeq n) : toBoolFunction w x = x ↔ stateSetEquiv x ∈ F := by
    rw [← stateSetEquiv.injective.eq_iff (a := toBoolFunction w x) (b := x)]
    simpa only [toBoolFunction, Equiv.apply_symm_apply] using hf (stateSetEquiv x)
  refine ⟨toBoolFunction w, hsym, ?_, he⟩
  apply (PointwiseSymmetryBreakingFixedPointType_iff_fix_disjoint_fullyFixed hsym).mpr
  obtain ⟨a, ha⟩ := hex
  refine ⟨⟨stateSetEquiv.symm a, (he _).mpr ?_⟩, ?_⟩
  · rwa [Equiv.apply_symm_apply]
  · intro x hx hxfull
    exact hout _ ((he x).mp hx) (full_stateSet.mp hxfull)

/-- The fixed family has a simultaneous mover precisely when the one
constructed table has the strong NONO type. -/
theorem FreeRank.nono (h : FreeRank H k) (F : Set (Set (Fin n)))
    (hr : ∀ A ∈ F, A.ncard = k) (hi : ∀ σ ∈ H, ∀ A : Set (Fin n), σ • A ∈ F ↔ A ∈ F)
    (hex : F.Nonempty) (hm : ∃ σ ∈ H, ∀ A ∈ F, σ • A ≠ A) :
    ∃ f : BoolSeq n → BoolSeq n, Sym f = H ∧ SymmetryBreakingFixedPointType f ∧
      ∀ x, f x = x ↔ stateSetEquiv x ∈ F := by
  obtain ⟨f,hs,-,he⟩ := h.pointwise_nono F hr hi hex (by
    obtain ⟨σ,hσ,hmove⟩ := hm
    exact fun A hA hfull => hmove A hA (hfull σ hσ))
  exact ⟨f,hs,(uniform_iff hs he).mpr ⟨hex,hm⟩,he⟩

/-- A prescribed nonsingleton orbit always has a simultaneous mover.
There is no maximality hypothesis. -/
theorem FreeRank.nono_orbit (a : Set (Fin n)) (h : FreeRank H a.ncard) (ha : a ∉ Full H) :
    ∃ f : BoolSeq n → BoolSeq n, Sym f = H ∧ SymmetryBreakingFixedPointType f ∧
      ∀ x, f x = x ↔ stateSetEquiv x ∈ orbit H a := by
  apply h.nono (orbit H a) _ _ ⟨a,mem_orbit_self a⟩ (derange_orbit ha)
  · rintro _ ⟨g,rfl⟩
    exact rank_smul g a
  · intro σ hσ A
    exact OrbitCycle.orbit_mem_smul_iff a A (⟨σ,hσ⟩ : H)

theorem FreeRank.fpf (h : FreeRank H k) : FixedPointFreeRepresentable H := by
  obtain ⟨w, hs, hf⟩ := h.fixed_family ∅ (by simp) (by simp)
  refine ⟨toBoolFunction w, (sym_toBoolFunction w).trans hs, ?_⟩
  intro x hx
  have : w (stateSetEquiv x) = stateSetEquiv x := by
    simpa only [toBoolFunction, Equiv.apply_symm_apply] using congrArg stateSetEquiv hx
  exact (hf _).mp this

end FPF

import PermGroupBoolean.FixedPointFree.CpRegularSupply
import PermGroupBoolean.FixedPointFree.RankSeparatedCompiler

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree
namespace CpRegular

open BooleanFixedPointSymmetry

variable {p k : ℕ} [Fact p.Prime]

noncomputable def coordinateEquiv (p k : ℕ) [NeZero p] :
    Fin (Fintype.card (CpVector p k)) ≃ CpVector p k := (Fintype.equivFin _).symm

noncomputable def source (hk : 1 ≤ k) (i : Fin k) : Finset (CpVector p k) :=
  (Finset.univ : Finset (Fin (sourceSize p i))).map ((Fin.castLEEmb (by
    rw [card_cpVector]
    exact Nat.le_of_lt (sourceSize_lt_pow p k (Fact.out : p.Prime).two_le hk i))).trans
    ((coordinateEquiv p k).toEmbedding))

@[simp] theorem source_card (hk : 1 ≤ k) (i : Fin k) :
    (source (p := p) hk i).card = sourceSize p i := by
  rw [source, Finset.card_map]
  simp

theorem source_not_dvd (hk : 1 ≤ k) (i : Fin k) :
    ¬p ∣ (source (p := p) hk i).card := by
  rw [source_card]
  exact sourceSize_not_dvd p (Fact.out : p.Prime).two_le i

theorem source_aperiodic (hk : 1 ≤ k) (i : Fin k) :
    ∀ v : CpVector p k,
      (∀ x, x ∈ source (p := p) hk i ↔ x + v ∈ source (p := p) hk i) → v = 0 := by
  intro v hinv
  by_contra hv
  exact source_not_dvd hk i (card_dvd_of_translation_invariant _ v hv hinv)

noncomputable def coordinateTranslation (v : CpVector p k) :
    Equiv.Perm (Fin (Fintype.card (CpVector p k))) :=
  (coordinateEquiv p k).trans ((Equiv.addRight v).trans (coordinateEquiv p k).symm)

@[simp] theorem coordinateEquiv_coordinateTranslation (v : CpVector p k)
    (x : Fin (Fintype.card (CpVector p k))) :
    coordinateEquiv p k (coordinateTranslation v x) = coordinateEquiv p k x + v := by
  simp [coordinateTranslation]

@[simp] theorem coordinateTranslation_zero :
    coordinateTranslation (0 : CpVector p k) = 1 := by
  apply Equiv.ext
  intro x
  apply (coordinateEquiv p k).injective
  simp

theorem coordinateTranslation_add (v w : CpVector p k) :
    coordinateTranslation v * coordinateTranslation w = coordinateTranslation (v + w) := by
  apply Equiv.ext
  intro x
  apply (coordinateEquiv p k).injective
  simp [add_assoc, add_comm v w]

@[simp] theorem coordinateTranslation_neg (v : CpVector p k) :
    (coordinateTranslation v)⁻¹ = coordinateTranslation (-v) := by
  apply Equiv.ext
  intro x
  apply (coordinateEquiv p k).injective
  simp [coordinateTranslation]

noncomputable def translationSubgroup (p k : ℕ) [Fact p.Prime] :
    Subgroup (Equiv.Perm (Fin (Fintype.card (CpVector p k)))) where
  carrier := {σ | ∃ v : CpVector p k, σ = coordinateTranslation v}
  one_mem' := ⟨0, coordinateTranslation_zero.symm⟩
  mul_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, coordinateTranslation_add v w⟩
  inv_mem' := by rintro _ ⟨v, rfl⟩; exact ⟨-v, coordinateTranslation_neg v⟩

theorem coordinateTranslation_mem (v : CpVector p k) :
    coordinateTranslation v ∈ translationSubgroup p k := ⟨v, rfl⟩

noncomputable def sourceSeq (A : Finset (CpVector p k)) (v : CpVector p k) :
    BoolSeq (Fintype.card (CpVector p k)) :=
  fun x => decide (coordinateEquiv p k x + v ∈ A)

noncomputable def sourceOrbit (A : Finset (CpVector p k)) :
    Set (BoolSeq (Fintype.card (CpVector p k))) := {x | ∃ v, x = sourceSeq A v}

theorem sourceSeq_mem_sourceOrbit (A : Finset (CpVector p k)) (v : CpVector p k) :
    sourceSeq A v ∈ sourceOrbit A := ⟨v, rfl⟩

@[simp] theorem sourceSeq_rightAct (A : Finset (CpVector p k)) (v w : CpVector p k) :
    (sourceSeq A v).rightAct (coordinateTranslation w) = sourceSeq A (v + w) := by
  funext x
  simp only [BoolSeq.rightAct_apply, sourceSeq, coordinateEquiv_coordinateTranslation]
  rw [add_assoc, add_comm w v, ← add_assoc]

theorem sourceSeq_injective_of_aperiodic (A : Finset (CpVector p k))
    (haper : ∀ v, (∀ x, x ∈ A ↔ x + v ∈ A) → v = 0) :
    Function.Injective (sourceSeq A) := by
  intro v w h
  have hinv : ∀ x, x ∈ A ↔ x + (w - v) ∈ A := by
    intro x
    let z := x - v
    have hz := congrFun h ((coordinateEquiv p k).symm z)
    simpa [sourceSeq, z, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hz
  have hz := haper (w - v) hinv
  exact (sub_eq_zero.mp hz).symm

noncomputable def basis (i : Fin k) : CpVector p k := fun j => if j = i then 1 else 0

@[simp] theorem basis_self (i : Fin k) : basis (p := p) i i = 1 := by simp [basis]

theorem basis_ne_zero (i : Fin k) : basis (p := p) i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [basis] at this

theorem sourceSeq_basis_ne (A : Finset (CpVector p k))
    (haper : ∀ v, (∀ x, x ∈ A ↔ x + v ∈ A) → v = 0)
    (v : CpVector p k) (i : Fin k) :
    sourceSeq A (v + basis i) ≠ sourceSeq A v := by
  intro h
  have hv := sourceSeq_injective_of_aperiodic A haper h
  apply basis_ne_zero (p := p) i
  exact add_left_cancel (show v + basis i = v + 0 by simpa using hv)

theorem sourceSeq_not_fullyFixed [Nonempty (Fin k)]
    (A : Finset (CpVector p k))
    (haper : ∀ v, (∀ x, x ∈ A ↔ x + v ∈ A) → v = 0)
    (v : CpVector p k) : sourceSeq A v ∉ fullyFixed (translationSubgroup p k) := by
  intro hf
  let i : Fin k := Classical.choice (inferInstance : Nonempty (Fin k))
  have h := hf (coordinateTranslation (basis i)) (coordinateTranslation_mem _)
  rw [sourceSeq_rightAct] at h
  exact sourceSeq_basis_ne A haper v i h

noncomputable def basisLabel [Nonempty (Fin k)]
    (A : Finset (CpVector p k))
    (haper : ∀ v, (∀ x, x ∈ A ↔ x + v ∈ A) → v = 0) (i : Fin k) :
    ActiveFixedPointFreeLabel (translationSubgroup p k) where
  source := sourceOrbit A
  label := fun x => x.rightAct (coordinateTranslation (basis i))
  source_outside := by rintro _ ⟨v, rfl⟩; exact sourceSeq_not_fullyFixed A haper v
  source_invariant := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [sourceSeq_rightAct]
    exact sourceSeq_mem_sourceOrbit _ _
  source_transitive := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    refine ⟨⟨coordinateTranslation (w - v), coordinateTranslation_mem _⟩, ?_⟩
    rw [sourceSeq_rightAct]
    congr 1
    abel
  equivariant := by
    rintro _ ⟨w, rfl⟩ x hx
    rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul,
      coordinateTranslation_add, coordinateTranslation_add]
    congr 2
    abel
  fixedPointFree := by
    rintro _ ⟨v, rfl⟩
    rw [sourceSeq_rightAct]
    exact sourceSeq_basis_ne A haper v i
  active := by
    refine ⟨sourceSeq A 0, sourceSeq_mem_sourceOrbit _ _, ?_⟩
    rw [sourceSeq_rightAct]
    exact sourceSeq_not_fullyFixed A haper _

theorem hammingWeight_sourceSeq (A : Finset (CpVector p k)) (v : CpVector p k) :
    hammingWeight (sourceSeq A v) = A.card := by
  unfold hammingWeight sourceSeq
  have hcoord := (coordinateEquiv p k).sum_comp
    (fun x : CpVector p k => if decide (x + v ∈ A) then 1 else 0)
  rw [hcoord]
  have htrans := Equiv.sum_comp (Equiv.addRight v)
    (fun x : CpVector p k => if decide (x ∈ A) then 1 else 0)
  exact htrans.trans (by simp)

noncomputable def regularLabels (hk : 1 ≤ k) :
    List (ActiveFixedPointFreeLabel (translationSubgroup p k)) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact List.ofFn (fun i => basisLabel (source hk i) (source_aperiodic hk i) i)

theorem regularLabels_nonempty (hk : 1 ≤ k) : regularLabels (p := p) hk ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [regularLabels] at this
  omega

theorem sourceOrbit_injective (hk : 1 ≤ k) :
    Function.Injective (fun i : Fin k => sourceOrbit (source (p := p) hk i)) := by
  intro i j hij
  change sourceOrbit (source (p := p) hk i) =
    sourceOrbit (source (p := p) hk j) at hij
  have hm := sourceSeq_mem_sourceOrbit (source (p := p) hk i) 0
  rw [hij] at hm
  obtain ⟨v, hv⟩ := hm
  have hw := congrArg hammingWeight hv
  rw [hammingWeight_sourceSeq, hammingWeight_sourceSeq, source_card, source_card] at hw
  exact sourceSize_injective p (Fact.out : p.Prime).one_le hw

theorem regularLabels_sourceOrbitSeparated (hk : 1 ≤ k) :
    sourceOrbitSeparated (regularLabels (p := p) hk) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro α hα β hβ hne hs
  simp only [regularLabels, List.mem_ofFn] at hα hβ
  obtain ⟨i, rfl⟩ := hα
  obtain ⟨j, rfl⟩ := hβ
  exact hne (congrArg (fun q => basisLabel (source hk q) (source_aperiodic hk q) q)
    (sourceOrbit_injective hk hs))

theorem regularLabels_hammingSourceRankSeparated (hk : 1 ≤ k) :
    HammingSourceRankSeparated (regularLabels (p := p) hk) := by
  intro α hα β hβ x hx y hy hw
  simp only [regularLabels, List.mem_ofFn] at hα hβ
  obtain ⟨i, rfl⟩ := hα
  obtain ⟨j, rfl⟩ := hβ
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  rw [hammingWeight_sourceSeq, hammingWeight_sourceSeq, source_card, source_card] at hw
  have hij : i = j := sourceSize_injective p (Fact.out : p.Prime).one_le hw
  subst j
  rfl

theorem sourceSeq_rightAct_faithful (A : Finset (CpVector p k))
    (haper : ∀ v, (∀ x, x ∈ A ↔ x + v ∈ A) → v = 0)
    (q r : Equiv.Perm (Fin (Fintype.card (CpVector p k))))
    (h : ∀ v, (sourceSeq A v).rightAct q = (sourceSeq A v).rightAct r) : q = r := by
  apply Equiv.ext
  intro x
  apply (coordinateEquiv p k).injective
  apply translates_separate_of_aperiodic A haper
  intro v
  have hv := congrFun (h v) x
  simpa [BoolSeq.rightAct_apply, sourceSeq, addTranslate] using hv

theorem eq_translation_of_commutes_basis (σ : Equiv.Perm (CpVector p k))
    (hσ : ∀ i x, σ (x + basis (p := p) i) = σ x + basis (p := p) i) :
    σ = Equiv.addRight (σ 0) := by
  have hpow : ∀ (i : Fin k) (n : ℕ) (x : CpVector p k),
      σ (x + n • basis (p := p) i) = σ x + n • basis (p := p) i := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [add_nsmul, one_smul, ← add_assoc, hσ, ih]
      abel

  -- Apply basis commutation coordinate by coordinate, with each scalar represented by its value.
  have hfin : ∀ s : Finset (Fin k), ∀ (x y : CpVector p k),
      σ (x + ∑ i ∈ s, (y i).val • basis (p := p) i) =
        σ x + ∑ i ∈ s, (y i).val • basis (p := p) i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro x y
      rw [Finset.sum_insert hi]
      calc
        σ (x + ((y i).val • basis (p := p) i +
            ∑ j ∈ s, (y j).val • basis (p := p) j)) =
            σ ((x + ∑ j ∈ s, (y j).val • basis (p := p) j) +
              (y i).val • basis (p := p) i) := by congr 1 <;> abel
        _ = σ (x + ∑ j ∈ s, (y j).val • basis (p := p) j) +
              (y i).val • basis (p := p) i := hpow i (y i).val _
        _ = (σ x + ∑ j ∈ s, (y j).val • basis (p := p) j) +
              (y i).val • basis (p := p) i := by rw [ih]
        _ = σ x + ((y i).val • basis (p := p) i +
              ∑ j ∈ s, (y j).val • basis (p := p) j) := by abel
  apply Equiv.ext
  intro x
  have hre : (∑ i : Fin k, (x i).val • basis (p := p) i) = x := by
    funext j
    classical
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [basis]
    · intro b hb hbj
      simp [basis, Ne.symm hbj]
    · simp
  have h := hfin Finset.univ 0 x
  rw [zero_add, hre, add_comm] at h
  exact h

theorem coordinate_eq_translation_of_commutes_basis
    (σ : Equiv.Perm (Fin (Fintype.card (CpVector p k))))
    (hσ : ∀ i : Fin k, σ * coordinateTranslation (basis i) =
      coordinateTranslation (basis i) * σ) : σ ∈ translationSubgroup p k := by
  let τ : Equiv.Perm (CpVector p k) :=
    (coordinateEquiv p k).symm.trans (σ.trans (coordinateEquiv p k))
  have hτ : ∀ i x, τ (x + basis i) = τ x + basis i := by
    intro i x
    have h := Equiv.congr_fun (hσ i) ((coordinateEquiv p k).symm x)
    have h' := congrArg (coordinateEquiv p k) h
    simpa [τ, coordinateTranslation] using h'
  have heq := eq_translation_of_commutes_basis τ hτ
  refine ⟨τ 0, ?_⟩
  apply Equiv.ext
  intro x
  apply (coordinateEquiv p k).injective
  have h := Equiv.congr_fun heq (coordinateEquiv p k x)
  simpa [τ, coordinateTranslation] using h

theorem regularLabels_finiteSeparating (hk : 1 ≤ k) :
    FiniteSeparatingActiveLabelFamily (translationSubgroup p k) (regularLabels hk) := by
  intro σ _ hPres
  apply coordinate_eq_translation_of_commutes_basis σ
  intro i
  letI : Nonempty (Fin k) := ⟨i⟩
  let α := basisLabel (source (p := p) hk i) (source_aperiodic hk i) i
  have hα : α ∈ regularLabels (p := p) hk := by
    simp only [regularLabels, List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hp := (hPres α hα).2
  apply sourceSeq_rightAct_faithful (source hk i) (source_aperiodic hk i)
  intro v
  have hv := hp (sourceSeq (source hk i) v) (sourceSeq_mem_sourceOrbit _ _)
  simpa only [α, basisLabel, BoolSeq.rightAct_mul] using hv

theorem regularLabels_orbitSeparatedSelectedExact (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    OrbitSeparatedSelectedExact (translationSubgroup p k) := by
  exact orbitSeparatedSelectedExact_of_hammingSourceRank
    (translationSubgroup p k) (regularLabels hk) (regularLabels_nonempty hk)
    (regularLabels_sourceOrbitSeparated hk) (regularLabels_finiteSeparating hk)
    (regularLabels_hammingSourceRankSeparated hk)

/-- Unconditional all-prime recoverability for the regular translation action of `(C_p)^k`. -/
theorem recoverableActiveBaseSelection_translationSubgroup
    (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    RecoverableActiveBaseSelection (@translationSubgroup p k ⟨hp⟩) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact
    (translationSubgroup p k) (regularLabels_orbitSeparatedSelectedExact p k hk)

end CpRegular
end PermGroupBoolean.FixedPointFree

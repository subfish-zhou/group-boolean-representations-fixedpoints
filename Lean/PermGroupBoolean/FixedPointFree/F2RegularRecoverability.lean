import PermGroupBoolean.FixedPointFree.RankSeparatedCompiler
import PermGroupBoolean.FixedPointFree.RegularMultiOrbitCayleyCompiler
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

/-- The coordinate group of the regular elementary abelian group of rank `k`. -/
abbrev F2Vector (k : ℕ) := Fin k → Bool

namespace F2Vector

variable {k : ℕ}

/-- The explicit two-element equivalence used to enumerate Boolean vectors. -/
def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by
    refine Fin.cases rfl (fun j => ?_) i
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

/-- Canonical finite enumeration of Boolean `k`-tuples.  Its domain is
`Fin (Fintype.card (Fin k → Bool))`; `boolEquivFinTwo` records explicitly that
each coordinate has two values. -/
noncomputable def coordinateEquiv (k : ℕ) :
    Fin (Fintype.card (F2Vector k)) ≃ F2Vector k :=
  (Fintype.equivFin _).symm

/-- Addition in `F₂^k`, written directly on Boolean coordinates. -/
def add (x y : F2Vector k) : F2Vector k := fun i => xor (x i) (y i)

@[simp] theorem add_apply (x y : F2Vector k) (i : Fin k) :
    add x y i = xor (x i) (y i) := rfl

@[simp] theorem zero_add (x : F2Vector k) : add (fun _ => false) x = x := by
  funext i
  simp [add]

@[simp] theorem add_zero (x : F2Vector k) : add x (fun _ => false) = x := by
  funext i
  simp [add]

@[simp] theorem add_self (x : F2Vector k) : add x x = fun _ => false := by
  funext i
  simp [add]

 theorem add_assoc (x y z : F2Vector k) : add (add x y) z = add x (add y z) := by
  funext i
  simp only [add]
  cases x i <;> cases y i <;> cases z i <;> rfl

 theorem add_comm (x y : F2Vector k) : add x y = add y x := by
  funext i
  simp only [add]
  cases x i <;> cases y i <;> rfl

/-- An odd finite subset of `F₂^k` has no nontrivial translation period.  This
is the parity producer used by the regular source-orbit construction: a
nonzero period toggles one coordinate and pairs the two coordinate fibres. -/
theorem eq_zero_of_odd_card_translation_invariant
    (A : Finset (F2Vector k)) (hodd : Odd A.card) (v : F2Vector k)
    (hinv : ∀ x, x ∈ A ↔ add x v ∈ A) :
    v = fun _ => false := by
  by_contra hv
  have hex : ∃ i, v i = true := by
    by_contra h
    push_neg at h
    apply hv
    funext i
    cases hi : v i
    · rfl
    · exact (h i hi).elim
  obtain ⟨i, hi⟩ := hex
  let A0 := A.filter (fun x => x i = false)
  let A1 := A.filter (fun x => x i = true)
  have hcard : A0.card = A1.card := by
    apply Finset.card_bij (fun x _ => add x v)
    · intro x hx
      simp only [A0, Finset.mem_filter] at hx
      simp only [A1, Finset.mem_filter]
      exact ⟨(hinv x).mp hx.1, by simp [add, hx.2, hi]⟩
    · intro x _ y _ hxy
      have := congrArg (fun z => add z v) hxy
      simpa [add_assoc] using this
    · intro y hy
      simp only [A1, Finset.mem_filter] at hy
      refine ⟨add y v, ?_, ?_⟩
      · simp only [A0, Finset.mem_filter]
        refine ⟨(hinv (add y v)).mpr ?_, by simp [add, hy.2, hi]⟩
        simpa [add_assoc] using hy.1
      · simp [add_assoc]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := A) (fun x : F2Vector k => x i = false)
  have hnot : A.filter (fun x => ¬x i = false) = A1 := by
    ext x
    cases x i <;> simp [A1]
  have hA : A0.card + A1.card = A.card := by
    simpa [A0, hnot] using hsplit
  have heven : Even A.card := by
    rw [← hA, hcard]
    exact ⟨A1.card, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- The translate of a finite Boolean-vector set, viewed as a Boolean source. -/
def translateSource (A : Finset (F2Vector k)) (v : F2Vector k) :
    Set (F2Vector k) :=
  {x | add x v ∈ A}

/-- All translates of an odd finite source separate the coordinate points. -/
theorem odd_translates_setFamilySeparates
    (A : Finset (F2Vector k)) (hodd : Odd A.card) :
    SetFamilySeparates (fun v : F2Vector k => translateSource A v) := by
  intro x y hxy
  have hinv : ∀ z, z ∈ A ↔ add z (add x y) ∈ A := by
    intro z
    have h := hxy (add z x)
    change add x (add z x) ∈ A ↔ add y (add z x) ∈ A at h
    have hxz : add x (add z x) = z := by
      rw [add_comm z x, ← add_assoc, add_self, zero_add]
    have hyz : add y (add z x) = add z (add x y) := by
      rw [add_comm y (add z x), add_assoc]
    rwa [hxz, hyz] at h
  have hzero := eq_zero_of_odd_card_translation_invariant A hodd (add x y) hinv
  have := congrArg (fun z => add z y) hzero
  simpa [add_assoc] using this

/-- Odd translates are parametrized freely: equality of two translated sources
forces equality of their translation parameters. -/
theorem translateSource_injective_of_odd
    (A : Finset (F2Vector k)) (hodd : Odd A.card) :
    Function.Injective (translateSource A) := by
  intro v w hvw
  have hinv : ∀ z, z ∈ A ↔ add z (add v w) ∈ A := by
    intro z
    have h := Set.ext_iff.mp hvw (add z v)
    change add (add z v) v ∈ A ↔ add (add z v) w ∈ A at h
    simpa [add_assoc] using h
  have hzero := eq_zero_of_odd_card_translation_invariant A hodd (add v w) hinv
  have := congrArg (fun z => add z w) hzero
  simpa [add_assoc] using this

/-- Translation by `v` on the coordinate group. -/
def translation (v : F2Vector k) : Equiv.Perm (F2Vector k) where
  toFun x := add x v
  invFun x := add x v
  left_inv x := by change add (add x v) v = x; rw [add_assoc, add_self, add_zero]
  right_inv x := by change add (add x v) v = x; rw [add_assoc, add_self, add_zero]

@[simp] theorem translation_apply (v x : F2Vector k) :
    translation v x = add x v := rfl

@[simp] theorem translation_self (v : F2Vector k) : translation v v = fun _ => false := by
  simp [translation]

 theorem translation_injective : Function.Injective (translation : F2Vector k → Equiv.Perm (F2Vector k)) := by
  intro v w h
  have := Equiv.congr_fun h (fun _ => false)
  simpa using this

/-- The `i`-th standard basis translation. -/
def basis (i : Fin k) : F2Vector k := fun j => decide (j = i)

@[simp] theorem basis_apply_self (i : Fin k) : basis i i = true := by
  simp [basis]

 theorem basis_ne_zero (i : Fin k) : basis i ≠ fun _ => false := by
  intro h
  have := congrFun h i
  simp [basis] at this

/-- Shifting an odd source by a standard basis vector changes it.  This is the
fixed-point-free producer for the `i`-th Cayley label. -/
theorem translateSource_basis_ne
    (A : Finset (F2Vector k)) (hodd : Odd A.card)
    (v : F2Vector k) (i : Fin k) :
    translateSource A (add v (basis i)) ≠ translateSource A v := by
  intro h
  have hp := translateSource_injective_of_odd A hodd h
  apply basis_ne_zero i
  calc
    basis i = add (add v (basis i)) v := by
      rw [add_comm v (basis i), add_assoc, add_self, add_zero]
    _ = add v v := congrArg (fun z => add z v) hp
    _ = (fun _ => false) := add_self v

/-- The Boolean characteristic vector of a finite coordinate set. -/
def ofFinset (s : Finset (Fin k)) : F2Vector k := fun i => decide (i ∈ s)

@[simp] theorem ofFinset_empty : ofFinset (∅ : Finset (Fin k)) = fun _ => false := by
  funext i
  simp [ofFinset]

 theorem ofFinset_insert {s : Finset (Fin k)} {i : Fin k} (hi : i ∉ s) :
    ofFinset (insert i s) = add (ofFinset s) (basis i) := by
  funext j
  simp only [ofFinset, add, basis, Finset.mem_insert, Bool.decide_or]
  by_cases hji : j = i
  · subst j
    simp [hi]
  · simp [hji]

 theorem ofFinset_support (x : F2Vector k) :
    ofFinset ((Finset.univ : Finset (Fin k)).filter fun i => x i) = x := by
  funext i
  simp [ofFinset]

/-- Commuting with all basis translations forces a permutation to be a single
regular translation. -/
theorem eq_translation_of_commutes_basis (σ : Equiv.Perm (F2Vector k))
    (hσ : ∀ i x, σ (translation (basis i) x) = translation (basis i) (σ x)) :
    σ = translation (σ (fun _ => false)) := by
  have hs : ∀ s : Finset (Fin k),
      σ (ofFinset s) = add (ofFinset s) (σ (fun _ => false)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [ofFinset_insert hi]
        have h := hσ i (ofFinset s)
        change σ (add (ofFinset s) (basis i)) = add (σ (ofFinset s)) (basis i) at h
        rw [h, ih]
        rw [add_assoc, add_comm (σ (fun _ => false)) (basis i), ← add_assoc]
  apply Equiv.ext
  intro x
  rw [← ofFinset_support x]
  exact hs _

end F2Vector

namespace F2Regular

open F2Vector
open BooleanFixedPointSymmetry

variable {k : ℕ}

@[simp] theorem card_f2Vector (k : ℕ) :
    Fintype.card (F2Vector k) = 2 ^ k := by
  rw [Fintype.card_pi_const, Fintype.card_bool]

theorem two_mul_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.pow_succ]
  | succ k hk ih =>
      have hp : 2 ≤ 2 ^ k := Nat.le_pow (by omega)
      rw [Nat.pow_succ]
      omega

theorem oddSource_size_le (hk : 2 ≤ k) (i : Fin k) :
    2 * i.val + 1 ≤ Fintype.card (F2Vector k) := by
  rw [card_f2Vector]
  have hi : 2 * i.val + 1 ≤ 2 * k := by omega
  exact hi.trans (two_mul_le_two_pow hk)

/-- The prefix of length `2i+1` in the canonical enumeration.  These are the
pairwise rank-distinct odd sources used by the final regular compiler. -/
noncomputable def oddSource (hk : 2 ≤ k) (i : Fin k) : Finset (F2Vector k) :=
  Finset.univ.map ((Fin.castLEEmb (oddSource_size_le hk i)).trans
    (coordinateEquiv k).toEmbedding)

@[simp] theorem oddSource_card (hk : 2 ≤ k) (i : Fin k) :
    (oddSource hk i).card = 2 * i.val + 1 := by
  simp [oddSource]

theorem oddSource_odd (hk : 2 ≤ k) (i : Fin k) : Odd (oddSource hk i).card := by
  rw [oddSource_card]
  exact ⟨i.val, by omega⟩

/-- Translation by a Boolean vector, transported to the canonical finite
coordinate enumeration. -/
noncomputable def coordinateTranslation (v : F2Vector k) :
    Equiv.Perm (Fin (Fintype.card (F2Vector k))) :=
  (coordinateEquiv k).trans ((translation v).trans (coordinateEquiv k).symm)

@[simp] theorem coordinateEquiv_coordinateTranslation
    (v : F2Vector k) (i : Fin (Fintype.card (F2Vector k))) :
    coordinateEquiv k (coordinateTranslation v i) = add (coordinateEquiv k i) v := by
  simp [coordinateTranslation, translation]

@[simp] theorem coordinateTranslation_zero :
    coordinateTranslation (fun _ => false : F2Vector k) = 1 := by
  apply Equiv.ext
  intro i
  apply (coordinateEquiv k).injective
  simp [coordinateTranslation]

theorem coordinateTranslation_mul (v w : F2Vector k) :
    coordinateTranslation v * coordinateTranslation w =
      coordinateTranslation (add v w) := by
  apply Equiv.ext
  intro i
  apply (coordinateEquiv k).injective
  simp [coordinateTranslation, translation, add_assoc, add_comm v w]

@[simp] theorem coordinateTranslation_inv (v : F2Vector k) :
    (coordinateTranslation v)⁻¹ = coordinateTranslation v := by
  apply Equiv.ext
  intro i
  apply (coordinateEquiv k).injective
  simp [coordinateTranslation, translation]

/-- The regular elementary abelian translation subgroup in its canonical
`Fin` coordinate action. -/
noncomputable def translationSubgroup (k : ℕ) :
    Subgroup (Equiv.Perm (Fin (Fintype.card (F2Vector k)))) where
  carrier := {σ | ∃ v : F2Vector k, σ = coordinateTranslation v}
  one_mem' := ⟨fun _ => false, coordinateTranslation_zero.symm⟩
  mul_mem' := by
    rintro σ τ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨add v w, coordinateTranslation_mul v w⟩
  inv_mem' := by
    rintro σ ⟨v, rfl⟩
    exact ⟨v, coordinateTranslation_inv v⟩

theorem coordinateTranslation_mem (v : F2Vector k) :
    coordinateTranslation v ∈ translationSubgroup k := ⟨v, rfl⟩

/-- Characteristic sequence of the translate parametrized by `v`. -/
noncomputable def sourceSeq (A : Finset (F2Vector k)) (v : F2Vector k) :
    BoolSeq (Fintype.card (F2Vector k)) :=
  fun i => decide (add (coordinateEquiv k i) v ∈ A)

theorem sourceSeq_injective (A : Finset (F2Vector k)) (hodd : Odd A.card) :
    Function.Injective (sourceSeq A) := by
  intro v w hvw
  apply translateSource_injective_of_odd A hodd
  ext x
  let i := (coordinateEquiv k).symm x
  have h := congrFun hvw i
  simpa [sourceSeq, translateSource, i] using h

@[simp] theorem sourceSeq_rightAct (A : Finset (F2Vector k))
    (v w : F2Vector k) :
    (sourceSeq A v).rightAct (coordinateTranslation w) =
      sourceSeq A (add v w) := by
  funext i
  simp only [BoolSeq.rightAct_apply, sourceSeq,
    coordinateEquiv_coordinateTranslation]
  rw [add_assoc, add_comm w v, ← add_assoc]

/-- The regular orbit of one translated characteristic sequence. -/
noncomputable def sourceOrbit (A : Finset (F2Vector k)) :
    Set (BoolSeq (Fintype.card (F2Vector k))) :=
  {x | ∃ v : F2Vector k, x = sourceSeq A v}

theorem sourceSeq_mem_sourceOrbit (A : Finset (F2Vector k)) (v : F2Vector k) :
    sourceSeq A v ∈ sourceOrbit A := ⟨v, rfl⟩

theorem sourceSeq_basis_ne (A : Finset (F2Vector k)) (hodd : Odd A.card)
    (v : F2Vector k) (i : Fin k) :
    sourceSeq A (add v (basis i)) ≠ sourceSeq A v := by
  intro h
  have hv := sourceSeq_injective A hodd h
  apply basis_ne_zero i
  calc
    basis i = add v (add v (basis i)) := by
      rw [← F2Vector.add_assoc, add_self, zero_add]
    _ = add v v := congrArg (add v) hv
    _ = (fun _ => false) := add_self v

theorem sourceSeq_not_fullyFixed [Nonempty (Fin k)]
    (A : Finset (F2Vector k)) (hodd : Odd A.card)
    (v : F2Vector k) :
    sourceSeq A v ∉ fullyFixed (translationSubgroup k) := by
  intro hfixed
  have h := hfixed (coordinateTranslation (basis (Classical.choice
    (show Nonempty (Fin k) from inferInstance))))
    (coordinateTranslation_mem _)
  rw [sourceSeq_rightAct] at h
  exact sourceSeq_basis_ne A hodd v _ h

/-- The active label which applies the `i`-th basis translation on every
source point in the regular orbit of an odd set. -/
noncomputable def basisLabel [Nonempty (Fin k)]
    (A : Finset (F2Vector k)) (hodd : Odd A.card) (i : Fin k) :
    ActiveFixedPointFreeLabel (translationSubgroup k) where
  source := sourceOrbit A
  label := fun x => x.rightAct (coordinateTranslation (basis i))
  source_outside := by
    rintro x ⟨v, rfl⟩
    exact sourceSeq_not_fullyFixed A hodd v
  source_invariant := by
    rintro x ⟨v, rfl⟩ σ ⟨w, rfl⟩
    rw [sourceSeq_rightAct]
    exact sourceSeq_mem_sourceOrbit A _
  source_transitive := by
    rintro x ⟨v, rfl⟩ y ⟨w, rfl⟩
    refine ⟨⟨coordinateTranslation (add v w), coordinateTranslation_mem _⟩, ?_⟩
    rw [sourceSeq_rightAct]
    congr 1
    symm
    rw [← F2Vector.add_assoc, add_self, zero_add]
  equivariant := by
    rintro σ ⟨w, rfl⟩ x hx
    rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul,
      coordinateTranslation_mul, coordinateTranslation_mul,
      add_comm (basis i) w]
  fixedPointFree := by
    rintro x ⟨v, rfl⟩
    rw [sourceSeq_rightAct]
    exact sourceSeq_basis_ne A hodd v i
  active := by
    refine ⟨sourceSeq A (fun _ => false), sourceSeq_mem_sourceOrbit A _, ?_⟩
    rw [sourceSeq_rightAct]
    exact sourceSeq_not_fullyFixed A hodd _

 theorem hammingWeight_sourceSeq (A : Finset (F2Vector k)) (v : F2Vector k) :
    hammingWeight (sourceSeq A v) = A.card := by
  unfold hammingWeight sourceSeq
  have hcoord := (coordinateEquiv k).sum_comp
    (fun x : F2Vector k => if decide (add x v ∈ A) then 1 else 0)
  rw [hcoord]
  have htrans := Equiv.sum_comp (translation v)
    (fun x : F2Vector k => if decide (x ∈ A) then 1 else 0)
  simp only [translation_apply] at htrans
  rw [htrans]
  simp

 theorem oddSource_sourceOrbit_injective (hk : 2 ≤ k) :
    Function.Injective (fun i : Fin k => sourceOrbit (oddSource hk i)) := by
  intro i j hij
  change sourceOrbit (oddSource hk i) = sourceOrbit (oddSource hk j) at hij
  have hmem := sourceSeq_mem_sourceOrbit (oddSource hk i) (fun _ => false)
  rw [hij] at hmem
  obtain ⟨v, hv⟩ := hmem
  have hw := congrArg hammingWeight hv
  rw [hammingWeight_sourceSeq, hammingWeight_sourceSeq,
    oddSource_card, oddSource_card] at hw
  apply Fin.ext
  omega

/-- The `k` basis transitions, each placed on an odd source orbit of its own
Hamming rank. -/
noncomputable def regularLabels (hk : 2 ≤ k) :
    List (ActiveFixedPointFreeLabel (translationSubgroup k)) := by
  letI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact List.ofFn (fun i : Fin k =>
    basisLabel (oddSource hk i) (oddSource_odd hk i) i)

 theorem regularLabels_nonempty (hk : 2 ≤ k) : regularLabels hk ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [regularLabels] at this
  omega

 theorem regularLabels_sourceOrbitSeparated (hk : 2 ≤ k) :
    sourceOrbitSeparated (regularLabels hk) := by
  intro α hα β hβ hne hs
  simp only [regularLabels, List.mem_ofFn] at hα hβ
  obtain ⟨i, rfl⟩ := hα
  obtain ⟨j, rfl⟩ := hβ
  apply hne
  have hij : i = j := oddSource_sourceOrbit_injective hk hs
  subst j
  rfl

 theorem regularLabels_hammingSourceRankSeparated (hk : 2 ≤ k) :
    HammingSourceRankSeparated (regularLabels hk) := by
  intro α hα β hβ x hx y hy hweight
  simp only [regularLabels, List.mem_ofFn] at hα hβ
  obtain ⟨i, rfl⟩ := hα
  obtain ⟨j, rfl⟩ := hβ
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  rw [hammingWeight_sourceSeq, hammingWeight_sourceSeq,
    oddSource_card, oddSource_card] at hweight
  have hij : i = j := Fin.ext (by omega)
  subst j
  rfl

 theorem sourceSeq_rightAct_faithful (A : Finset (F2Vector k)) (hodd : Odd A.card)
    (p q : Equiv.Perm (Fin (Fintype.card (F2Vector k))))
    (h : ∀ v, (sourceSeq A v).rightAct p = (sourceSeq A v).rightAct q) :
    p = q := by
  apply Equiv.ext
  intro i
  apply (coordinateEquiv k).injective
  apply odd_translates_setFamilySeparates A hodd
  intro v
  have hv := congrFun (h v) i
  simpa [BoolSeq.rightAct_apply, sourceSeq, translateSource] using hv

 theorem coordinate_eq_translation_of_commutes_basis
    (σ : Equiv.Perm (Fin (Fintype.card (F2Vector k))))
    (hσ : ∀ i : Fin k,
      σ * coordinateTranslation (basis i) = coordinateTranslation (basis i) * σ) :
    σ ∈ translationSubgroup k := by
  let τ : Equiv.Perm (F2Vector k) :=
    (coordinateEquiv k).symm.trans (σ.trans (coordinateEquiv k))
  have hτ : ∀ i x, τ (translation (basis i) x) = translation (basis i) (τ x) := by
    intro i x
    have h := Equiv.congr_fun (hσ i) ((coordinateEquiv k).symm x)
    have h' := congrArg (coordinateEquiv k) h
    simpa [τ, coordinateTranslation, translation] using h'
  have heq := eq_translation_of_commutes_basis τ hτ
  refine ⟨τ (fun _ => false), ?_⟩
  apply Equiv.ext
  intro i
  apply (coordinateEquiv k).injective
  have h := Equiv.congr_fun heq (coordinateEquiv k i)
  simpa [τ, coordinateTranslation] using h

 theorem regularLabels_finiteSeparating (hk : 2 ≤ k) :
    FiniteSeparatingActiveLabelFamily (translationSubgroup k) (regularLabels hk) := by
  intro σ _ hPres
  apply coordinate_eq_translation_of_commutes_basis σ
  intro i
  letI : Nonempty (Fin k) := ⟨i⟩
  let α := basisLabel (oddSource hk i) (oddSource_odd hk i) i
  have hα : α ∈ regularLabels hk := by
    simp only [regularLabels, List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hp := (hPres α hα).2
  apply sourceSeq_rightAct_faithful (oddSource hk i) (oddSource_odd hk i)
  intro v
  have hv := hp (sourceSeq (oddSource hk i) v)
    (sourceSeq_mem_sourceOrbit _ _)
  simpa only [α, basisLabel, BoolSeq.rightAct_mul] using hv

/-- Exactness of the genuine uncoloured selected union.  This is produced by the
rank-profile compiler, not supplied as a hypothesis. -/
theorem regularLabels_orbitSeparatedSelectedExact (k : ℕ) (hk : 2 ≤ k) :
    OrbitSeparatedSelectedExact (translationSubgroup k) := by
  exact orbitSeparatedSelectedExact_of_hammingSourceRank
    (translationSubgroup k) (regularLabels hk)
    (regularLabels_nonempty hk)
    (regularLabels_sourceOrbitSeparated hk)
    (regularLabels_finiteSeparating hk)
    (regularLabels_hammingSourceRankSeparated hk)

/-- Final recoverability headline for the regular action of `(C₂)^k`, `k ≥ 2`.
The selected graph is the genuine uncoloured union compiled by source Hamming
rank; exactness is derived, while the centralizer calculation identifies its
stabilizer with the regular translation subgroup. -/
theorem recoverableActiveBaseSelection_translationSubgroup
    (k : ℕ) (hk : 2 ≤ k) :
    RecoverableActiveBaseSelection (translationSubgroup k) := by
  exact recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact
    (translationSubgroup k) (regularLabels_orbitSeparatedSelectedExact k hk)

end F2Regular

end PermGroupBoolean.FixedPointFree

import FPF.Search
import FPF.BinaryCount

/-!
# Sparse pointed orbits

On each fiber at a fixed marked point, strictly fewer than half the
subsets of the active rank are positive. Thus no relabeling reverses a
whole rank. This supplies the binary count for the seven positive entries.
-/

open scoped Pointwise
open Equiv
namespace FPF.Cert

def marks (words : List ℕ) (i : ℕ) := words.filter fun v => digit v i == 3

def weight (n w : ℕ) := ((List.range n).filter fun i => digit w i == 1).length

def sparse (n w : ℕ) (words : List ℕ) : Bool :=
  (List.range n).all fun i => decide
    (2 * (marks words i).length < (n-1).choose (weight n w))

variable {V : Type*} {G : Subgroup (Perm V)} {n w : ℕ} {e : V ≃ Fin n}
  {gs words : List ℕ}

def positives (e : V ≃ Fin n) (words : List ℕ) (x : V) : Set (Set V) :=
  (fun v => {y | digit v (e y).val = 1}) '' (↑(marks words (e x).val).toFinset : Set ℕ)

theorem positive_card (e : V ≃ Fin n) (words : List ℕ) (x : V) :
    (positives e words x).ncard ≤ (marks words (e x).val).length := by
  unfold positives
  refine le_trans (Set.ncard_image_le (Set.toFinite _)) ?_
  rw [Set.ncard_coe_finset]
  exact List.toFinset_card_le _

private theorem size_word [Finite V] {A : Set V} {x : V}
    (hx : x ∉ A) (h : seedColor G (fun y => digit w (e y).val) A x) :
    A.ncard = weight n w := by
  classical
  obtain ⟨g,_,hg⟩ := h
  let b := (List.range n).filter fun i => digit w i == 1
  let f (y : V) := (e (g y)).val
  have hi : Function.Injective f := Fin.val_injective.comp (e.injective.comp g.injective)
  have he : f '' A = (b.toFinset : Set ℕ) := by
    ext i
    simp only [b,Finset.mem_coe,List.mem_toFinset,List.mem_filter,List.mem_range,beq_iff_eq]
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨(e (g y)).isLt,?_⟩
      have hn : y ≠ x := by rintro rfl; contradiction
      simp [f,← hg,flag,hn,hy]
    rintro ⟨hi',hw⟩
    obtain ⟨y,hy⟩ := (g.trans e).surjective ⟨i,hi'⟩
    have h' : f y = i := congrArg Fin.val hy
    refine ⟨y,?_,h'⟩
    have hf : flag A x y = 1 := (hg y).trans (by change digit w (f y) = 1; rwa [h'])
    by_contra ha
    by_cases hh : y = x <;> simp [flag,hh,ha] at hf
  rw [← Set.ncard_image_of_injective A hi,he,Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  rfl

private theorem recorded (he : Generates e G gs) (hst : stable n gs words)
    (hw : w ∈ words) {A : Set V} {x : V} (hx : x ∉ A)
    (h : seedColor G (fun y => digit w (e y).val) A x) : A ∈ positives e words x := by
  obtain ⟨g,hg,hu⟩ := h
  obtain ⟨v,hv,h'⟩ := he.bound hst hg w hw
  refine ⟨v,?_,?_⟩
  · simp [marks,hv,h',← hu,flag]
  ext y
  by_cases hy : y = x <;> simp [h',← hu,flag,hy,hx]

theorem sparse_count [Finite V] (hm : Model G n gs) {allowed probes : List (List ℕ)}
    (hc : positive n gs w words allowed probes && sparse n w words) :
    ManyBinary G (2 ^ Nat.card V) := by
  classical
  rw [Bool.and_eq_true] at hc
  obtain ⟨hc,sp⟩ := hc
  obtain ⟨e,he,exactly⟩ := positive_seed hm hc
  have hcard : Nat.card V = n := by simpa using Nat.card_congr e
  apply RankBits.no_reversal _ exactly
  simp only [positive,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,hw⟩,hmem⟩,_⟩,hst⟩,_⟩ := hc
  have bound (y : V) : 2*(positives e words y).ncard < (n-1).choose (weight n w) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (positive_card e words y))
      (of_decide_eq_true (List.all_eq_true.mp sp _ (List.mem_range.mpr (e y).isLt)))
  intro σ j hj
  obtain ⟨A,hA,x,hx⟩ := RankBits.exists_flag (V := V) hj
  by_cases h : j = weight n w
  · let S := {D : Set V | D ⊆ ({x} : Set V)ᶜ ∧ D.ncard = j}
    let T := positives e words x ∪ (σ⁻¹ • positives e words (σ x))
    have hs : S.ncard = (n-1).choose (weight n w) := by
      unfold S
      rw [Set.ncard_powerset_ncard (Set.toFinite _),
        Set.ncard_compl,Set.ncard_singleton,hcard,h]
    have ht : T.ncard < S.ncard := by
      refine lt_of_le_of_lt (Set.ncard_union_le _ _) ?_
      have him : (σ⁻¹ • positives e words (σ x)).ncard = (positives e words (σ x)).ncard :=
        Set.ncard_image_of_injective _ (MulAction.injective σ⁻¹)
      rw [him]
      have h₁ := bound x
      have h₂ := bound (σ x)
      omega
    obtain ⟨D,hd,hd'⟩ := Set.not_subset.mp (fun h' => ht.not_ge (Set.ncard_le_ncard h'))
    have ho : x ∉ D := fun hh => hd.1 hh (Set.mem_singleton _)
    refine ⟨D,hd.2,x,ho,iff_of_false (fun h' => hd' (Or.inr ?_))
      (fun h' => hd' (Or.inl (recorded he hst hmem ho h')))⟩
    have hm' := recorded he hst hmem (Set.smul_mem_smul_set_iff.not.mpr ho) h'
    exact ⟨σ • D,hm',inv_smul_smul _ _⟩
  refine ⟨A,hA,x,hx,iff_of_false (fun h' => h ?_) (fun h' => h (hA.symm.trans (size_word hx h')))⟩
  exact hA.symm.trans ((rank_smul σ A).symm.trans
    (size_word (Set.smul_mem_smul_set_iff.not.mpr hx) h'))

end FPF.Cert

import FPF.Seed

/-!
# Positive certificates

Enumerate the stabilizer of a single word, assigning a target of matching
color at every coordinate. At each leaf the permutation is either a known
product of generators or is disqualified by another image of the seed.
-/

open Equiv
namespace FPF.Cert

/-- The high digits have already been assigned; the next one goes at
the low end of the partial permutation code. -/
def scan (n w : ℕ) (accept : ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0, _, p => accept p
  | i+1, used, p =>
    (List.range n).all fun j =>
      if used.contains j || digit w i != digit w j then true
      else scan n w accept i (j::used) (j + 16*p)

variable {V : Type*} {G : Subgroup (Perm V)} {n : ℕ} {e : V ≃ Fin n}
  {gs : List ℕ} {σ : Perm V} {w : ℕ}

theorem digit_cons (p i j : ℕ) (hj : j < 16) :
    digit (j+16*p) (i+1) = digit p i := by
  rw [digit,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hj,zero_add]
  rfl

theorem scan_complete (hn : n ≤ 16) (accept : ℕ → Bool)
    (h : scan n w accept n [] 0)
    (fix : ∀ x, digit w (e (σ x)).val = digit w (e x).val) :
    ∃ p, Enc e σ p ∧ accept p := by
  suffices go : ∀ i ≤ n, ∀ (used : List ℕ) (p : ℕ), scan n w accept i used p →
      (∀ x, (e x).val < i → (e (σ x)).val ∉ used) →
      (∀ x, i ≤ (e x).val → digit p ((e x).val-i) = (e (σ x)).val) →
      ∃ p, Enc e σ p ∧ accept p from
    go n le_rfl [] 0 h (by simp) (fun x hx => ((e x).isLt.not_ge hx).elim)
  intro i
  induction i with
  | zero =>
    intro _ used p hp _ suff
    exact ⟨p,fun x => by simpa using suff x (Nat.zero_le _), hp⟩
  | succ i ih =>
    intro hi used p hp fresh suff
    let a := e.symm ⟨i,hi⟩
    let j := (e (σ a)).val
    have ea : (e a).val = i := by simp [a]
    have hj : j < 16 := (e (σ a)).isLt.trans_le hn
    have hused : used.contains j = false := by
      simpa [j] using fresh a (by omega)
    have hcol : digit w i = digit w j := by
      simpa only [ea] using (fix a).symm
    rw [scan] at hp
    have hh := List.all_eq_true.mp hp j (List.mem_range.mpr (e (σ a)).isLt)
    simp only [hused,hcol,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,ite_false] at hh
    apply ih (Nat.le_of_succ_le hi) (j::used) (j+16*p) hh
    · intro x hx hx'
      rcases List.mem_cons.mp hx' with he | hu
      · have hxa : x = a := σ.injective (e.injective (Fin.ext he))
        rw [hxa,ea] at hx
        exact Nat.lt_irrefl _ hx
      · exact fresh x (by omega) hu
    intro x hx
    rcases hx.eq_or_lt with he | hl
    · have hxa : x = a := e.injective (Fin.ext (he.symm.trans ea.symm))
      rw [hxa,ea,Nat.sub_self]
      simp only [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
      rfl
    rw [show (e x).val-i = ((e x).val-(i+1))+1 by omega,digit_cons _ _ _ hj]
    exact suff _ hl

/-- The two lists of generator words are the allowed stabilizer elements
and the extra probes, respectively. The orbit list may be an overestimate. -/
def positive (n : ℕ) (gs : List ℕ) (w : ℕ) (words : List ℕ)
    (allowed probes : List (List ℕ)) : Bool :=
  decide (n ≤ 16) && gs.all (valid n) && pointed n w &&
  words.contains w && words.all (normalized n) && stable n gs words &&
  scan n w (fun p =>
    allowed.any (fun a => prod n gs a == p) ||
    probes.any (fun a => !words.contains (pull n (pull n w (prod n gs a)) p))) n [] 0

theorem positive_seed (hm : Model G n gs) {words : List ℕ} {allowed probes : List (List ℕ)}
    (hc : positive n gs w words allowed probes) :
    ∃ e : V ≃ Fin n, Generates e G gs ∧
      ∀ σ, KeepsBinary (seedColor G (fun x => digit w (e x).val)) σ ↔ σ ∈ G := by
  obtain ⟨e,he⟩ := hm
  simp only [positive,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨hn,hv⟩,hw⟩,hmem⟩,hnorm⟩,hst⟩,hscan⟩ := hc
  refine ⟨e,he,?_⟩
  apply seed_exact _ (pointed_seed e hw)
  intro σ hfix hact
  obtain ⟨p,hp,ha⟩ := scan_complete hn _ hscan hfix
  rw [Bool.or_eq_true] at ha
  rcases ha with h | h
  · obtain ⟨a,_,hen⟩ := List.any_eq_true.mp h
    obtain ⟨g,hg,eg⟩ := he.product hn hv a
    rw [show σ = g from hp.unique (by rwa [← beq_iff_eq.mp hen])]
    exact hg
  · obtain ⟨a,_,bad⟩ := List.any_eq_true.mp h
    obtain ⟨g,hg,eg⟩ := he.product hn hv a
    obtain ⟨k,hk,h⟩ := hact g hg
    obtain ⟨v,hv',eh⟩ := he.bound hst hk w hmem
    have hu : pull n (pull n w (prod n gs a)) p = v := by
      apply pull_eq_of_right hp (List.all_eq_true.mp hnorm v hv')
      intro x
      rw [digit_pull _ _ (e (σ x)).isLt,eg,h,eh]
    simp [hu,hv'] at bad

end FPF.Cert

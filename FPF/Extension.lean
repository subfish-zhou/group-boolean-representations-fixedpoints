import FPF.Words

/-!
# Non-closure certificates

An outsider s can be checked at a single root r if the intersection of
G with its conjugate acts transitively. We supply pairs a,b in G with
s*a = b*s, one for each desired value of a⁻¹(r). At the root we only
need one element of G for each subset of the other points.
-/

open scoped Pointwise
open Equiv
namespace FPF.Cert

variable {V : Type*} {G : Subgroup (Perm V)} {n d : ℕ} {e : V ≃ Fin n}
  {gs : List ℕ} {σ : Perm V} {s : ℕ}

theorem matches_at_root (r : V)
    (pairs : ∀ x, ∃ a ∈ G, ∃ b ∈ G, a x = r ∧ σ*a = b*σ)
    (root : ∀ A : Set V, ∃ g ∈ G, σ • A = g • A ∧ σ r = g r) :
    Matches G σ := by
  intro A x
  obtain ⟨a,ha,b,hb,hr,he⟩ := pairs x
  obtain ⟨g,hg,hA,hx⟩ := root (a • A)
  refine ⟨b⁻¹*g*a,G.mul_mem (G.mul_mem (G.inv_mem hb) hg) ha,?_,?_⟩
  · rw [mul_smul,mul_smul,← hA,← mul_smul σ a,he,mul_smul,inv_smul_smul]
  · rw [Perm.mul_apply,hr,Perm.mul_apply,← hx,← hr,← Perm.mul_apply σ a,he,
      Perm.mul_apply,Perm.inv_def,symm_apply_apply]

def cube : ℕ → List ℕ
  | 0 => [0]
  | d+1 => (cube d).flatMap fun t => [16*t,1+16*t]

private theorem cube_complete (d : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ∃ t ∈ cube d, ∀ i < d, digit t i = 1 ↔ f i := by
  induction d generalizing f with
  | zero => exact ⟨0,by simp [cube],by simp⟩
  | succ d ih =>
    obtain ⟨t,ht,he⟩ := ih (fun i => f (i+1))
    let b := if f 0 then 1 else 0
    have hb : b < 16 := by unfold b; split <;> decide
    refine ⟨b+16*t,List.mem_flatMap.mpr ⟨t,ht,?_⟩,?_⟩
    · by_cases h : f 0 <;> simp [b,h]
    intro i hi
    cases i with
    | zero =>
      simp only [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
      simp [b]
    | succ i =>
      rw [digit,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hb,zero_add]
      exact he i (Nat.lt_of_succ_lt_succ hi)

def linked (d : ℕ) (gs : List ℕ) (s : ℕ) (pairs : List (List ℕ × List ℕ)) : Bool :=
  (List.range (d+1)).all fun i => pairs.any fun ab =>
    let a := prod (d+1) gs ab.1
    let b := prod (d+1) gs ab.2
    digit a i == d && pull (d+1) s a == pull (d+1) b s

def covered (d : ℕ) (gs : List ℕ) (s : ℕ) (paths : List (List ℕ)) : Bool :=
  (cube d).all fun t => paths.any fun p =>
    let g := prod (d+1) gs p
    digit g d == d && pull d t g == pull d t s

def negative (d : ℕ) (gs : List ℕ) (s w : ℕ) (words : List ℕ)
    (pairs : List (List ℕ × List ℕ)) (paths : List (List ℕ)) : Bool :=
  decide (d+1 ≤ 16) && gs.all (valid (d+1)) &&
  valid (d+1) s && digit s d == d &&
  words.contains w && words.all (normalized (d+1)) && stable (d+1) gs words &&
  !words.contains (pull (d+1) w s) && linked d gs s pairs && covered d gs s paths

section
variable {e : V ≃ Fin (d+1)} (he : Generates e G gs) (hn : d+1 ≤ 16)
  (hv : gs.all (valid (d+1))) (hs : Enc e σ s)

include he hn hv hs

private theorem linked_sound {pairs : List (List ℕ × List ℕ)} (h : linked d gs s pairs) :
    ∀ x, ∃ a ∈ G, ∃ b ∈ G, a x = e.symm (Fin.last d) ∧ σ*a = b*σ := by
  intro x
  obtain ⟨ab,_,h₁⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp h _ (List.mem_range.mpr (e x).isLt))
  simp only [Bool.and_eq_true,beq_iff_eq] at h₁
  obtain ⟨a,ha,ea⟩ := he.product hn hv ab.1
  obtain ⟨b,hb,eb⟩ := he.product hn hv ab.2
  refine ⟨a,ha,b,hb,e.eq_symm_apply.mpr (Fin.ext ((ea x).symm.trans h₁.1)),?_⟩
  exact (hs.mul ea).unique (by rw [h₁.2]; exact eb.mul hs)

omit he hn hv in
private theorem root_fix (hfix : digit s d = d) :
    σ (e.symm (Fin.last d)) = e.symm (Fin.last d) := by
  apply e.injective
  apply Fin.ext
  rw [← hs,apply_symm_apply]
  exact hfix

private theorem covered_sound {paths : List (List ℕ)} (hfix : digit s d = d)
    (h : covered d gs s paths) (A : Set V) :
    ∃ g ∈ G, σ • A = g • A ∧ σ (e.symm (Fin.last d)) = g (e.symm (Fin.last d)) := by
  classical
  let r := e.symm (Fin.last d)
  let B := σ • A
  let f (i : ℕ) := ∃ hi : i < d+1, e.symm ⟨i,hi⟩ ∈ B
  obtain ⟨t,ht,hbit⟩ := cube_complete d f
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ ht)
  simp only [Bool.and_eq_true,beq_iff_eq] at hp
  obtain ⟨g,hg,eg⟩ := he.product hn hv p
  have hσ : σ r = r := root_fix hs hfix
  have hg' : g r = r := root_fix eg hp.1
  have lt (x : V) (hx : x ≠ r) : (e x).val < d := by
    by_contra h'
    have hh := (e x).isLt
    exact hx (e.eq_symm_apply.mpr (Fin.ext (show (e x).val = d by omega)))
  have bit (x : V) (hx : x ≠ r) : digit t (e x).val = 1 ↔ x ∈ B := by
    rw [hbit _ (lt _ hx)]
    simp [f,(lt x hx).le]
  refine ⟨g,hg,?_,hσ.trans hg'.symm⟩
  ext y
  obtain ⟨x,rfl⟩ := g.surjective y
  rw [show g x ∈ g • A ↔ x ∈ A from Set.smul_mem_smul_set_iff]
  have hA : σ x ∈ B ↔ x ∈ A := Set.smul_mem_smul_set_iff
  by_cases hx : x = r
  · rw [hx,hg']
    rw [hx,hσ] at hA
    exact hA
  have h₁ : σ x ≠ r := fun h' => hx (σ.injective (h'.trans hσ.symm))
  have h₂ : g x ≠ r := fun h' => hx (g.injective (h'.trans hg'.symm))
  have eq := congrArg (fun u => digit u (e x).val) hp.2
  simp only [digit_pull _ _ (lt x hx),eg x,hs x] at eq
  exact (bit _ h₂).symm.trans ((iff_of_eq (congrArg (· = 1) eq)).trans
    ((bit _ h₁).trans hA))

end

theorem negative_sound (hm : Model G (d+1) gs) {w : ℕ} {words : List ℕ}
    {pairs : List (List ℕ × List ℕ)} {paths : List (List ℕ)}
    (hc : negative d gs s w words pairs paths) : ¬ Closed G := by
  obtain ⟨e,he⟩ := hm
  simp only [negative,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn,hv⟩,vs⟩,hfix⟩,hw⟩,hnorm⟩,hst⟩,hout⟩,hl⟩,hm⟩ := hc
  obtain ⟨σ,hs⟩ := enc_exists e vs
  have h : Matches G σ := matches_at_root _ (linked_sound he hn hv hs hl)
    (covered_sound he hn hv hs hfix hm)
  intro hG
  obtain ⟨v,hmv,heq⟩ := he.bound hst (hG σ h) w hw
  have he' := pull_eq_of_right hs (List.all_eq_true.mp hnorm v hmv) (fun x => (heq x).symm)
  simp [he',hmv] at hout

end FPF.Cert

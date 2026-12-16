import FPF.Binary

/-!
# Finite permutation and orbit certificates

The i-th hexadecimal digit, counting from the right starting at zero, is
the image of i. The same convention encodes a word (a coloring of the
ground set). Pullback of a word is composition with a permutation.
All numerical tests are related to the given action by an equivalence e.
-/

open Equiv
namespace FPF.Cert

def digit (w i : ℕ) := w / 16 ^ i % 16

theorem digit_lt (w i : ℕ) : digit w i < 16 := Nat.mod_lt _ (by decide)

def tab : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 % 16 + 16 * tab n (fun i => f (i+1))

theorem digit_tab {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) :
    digit (tab n f) i = f i % 16 := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [tab,digit,Nat.add_mul_mod_self_left]
    | succ i =>
      unfold digit
      rw [tab,Nat.pow_succ', ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),zero_add]
      exact ih _ (Nat.lt_of_succ_lt_succ hi)

def pull (n w p : ℕ) := tab n (fun i => digit w (digit p i))

theorem digit_pull {n i : ℕ} (w p : ℕ) (hi : i < n) :
    digit (pull n w p) i = digit w (digit p i) := by
  rw [pull,digit_tab _ hi,Nat.mod_eq_of_lt (digit_lt _ _)]

def valid (n p : ℕ) : Bool :=
  (List.range n).all fun i =>
    decide (digit p i < n) &&
      (List.range n).all fun j => digit p i != digit p j || i == j

def identity (n : ℕ) := tab n id

/-- Products are specified by lists of indices into the generators.
An out-of-range index denotes the identity, so every list is sound. -/
def prod (n : ℕ) (gs : List ℕ) : List ℕ → ℕ
  | [] => identity n
  | i::t => pull n (gs[i]?.getD (identity n)) (prod n gs t)

variable {V : Type*} {G : Subgroup (Perm V)} {n : ℕ} {e : V ≃ Fin n}
  {gs : List ℕ} {σ τ : Perm V} {p q : ℕ}

/-- The numerical code agrees on every point of the original action. -/
def Enc (e : V ≃ Fin n) (σ : Perm V) (p : ℕ) : Prop :=
  ∀ x, digit p (e x).val = (e (σ x)).val

theorem Enc.unique (h : Enc e σ p) (k : Enc e τ p) : σ = τ :=
  Perm.ext fun x => e.injective (Fin.ext ((h x).symm.trans (k x)))

theorem Enc.mul (h : Enc e σ p) (k : Enc e τ q) : Enc e (σ*τ) (pull n p q) := by
  intro x
  rw [digit_pull _ _ (e x).isLt,k x,h,Perm.mul_apply]

theorem enc_one (hn : n ≤ 16) (e : V ≃ Fin n) : Enc e 1 (identity n) := by
  intro x
  rw [identity,digit_tab _ (e x).isLt]
  exact Nat.mod_eq_of_lt ((e x).isLt.trans_le hn)

theorem enc_exists (e : V ≃ Fin n) (hp : valid n p) : ∃ g, Enc e g p := by
  simp only [valid,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at hp
  let f (i : Fin n) : Fin n := ⟨digit p i.val, (hp _ i.isLt).1⟩
  have hi : Function.Injective f := by
    intro i j h
    exact Fin.ext (((hp _ i.isLt).2 _ j.isLt).resolve_left (not_not.mpr (congrArg Fin.val h)))
  let s := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨(e.trans s).trans e.symm,fun x => ?_⟩
  simp [s,f]
  rfl

/-- Generator description of the action. On a finite set, positive words
in the generators already give the generated group. -/
def Generates (e : V ≃ Fin n) (G : Subgroup (Perm V)) (gs : List ℕ) : Prop :=
  G.toSubmonoid = Submonoid.closure {g | ∃ p ∈ gs, Enc e g p}

def Model (G : Subgroup (Perm V)) (n : ℕ) (gs : List ℕ) : Prop :=
  ∃ e : V ≃ Fin n, Generates e G gs

theorem Generates.mem (h : Generates e G gs) (hp : p ∈ gs) (he : Enc e σ p) :
    σ ∈ G := by
  change σ ∈ G.toSubmonoid
  rw [show G.toSubmonoid = _ from h]
  exact Submonoid.subset_closure ⟨p,hp,he⟩

theorem Generates.product (h : Generates e G gs) (hn : n ≤ 16)
    (hv : gs.all (valid n)) (t : List ℕ) : ∃ g ∈ G, Enc e g (prod n gs t) := by
  induction t with
  | nil => exact ⟨1,G.one_mem,enc_one hn e⟩
  | cons i t ih =>
    obtain ⟨g,hg,eg⟩ := ih
    rw [prod]
    cases he : gs[i]? with
    | none => exact ⟨1*g,G.mul_mem G.one_mem hg,(enc_one hn e).mul eg⟩
    | some p =>
      have hm := List.mem_of_getElem? he
      obtain ⟨k,ek⟩ := enc_exists e (List.all_eq_true.mp hv p hm)
      exact ⟨k*g,G.mul_mem (h.mem hm ek) hg,ek.mul eg⟩

/-- An upper bound for a word orbit. Only the generator checks are needed. -/
def stable (n : ℕ) (gs words : List ℕ) : Bool :=
  gs.all fun p => words.all fun w => words.contains (pull n w p)

theorem Generates.bound (h : Generates e G gs) {words : List ℕ}
    (hs : stable n gs words) (hg : σ ∈ G) :
    ∀ u ∈ words, ∃ v ∈ words, ∀ x : V, digit v (e x).val = digit u (e (σ x)).val := by
  change σ ∈ G.toSubmonoid at hg
  rw [show G.toSubmonoid = _ from h] at hg
  induction hg using Submonoid.closure_induction with
  | mem g hmem =>
    obtain ⟨p,hp,he⟩ := hmem
    intro u hu
    have hb := List.all_eq_true.mp (List.all_eq_true.mp hs p hp) u hu
    refine ⟨_,List.contains_iff_mem.mp hb,fun x => ?_⟩
    rw [digit_pull _ _ (e x).isLt, he]
  | one => exact fun u hu => ⟨u,hu,fun _ => rfl⟩
  | mul g k _ _ h₁ h₂ =>
    intro u hu
    obtain ⟨v,hv,ev⟩ := h₁ _ hu
    obtain ⟨w,hw,ew⟩ := h₂ _ hv
    exact ⟨w,hw,fun x => (ew x).trans (ev (k x))⟩

theorem tab_congr {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : tab n f = tab n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [tab,tab,h _ (Nat.zero_lt_succ _),
        ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
          (fun _ hi => h _ (Nat.succ_lt_succ hi))]

def normalized (n w : ℕ) : Bool := tab n (digit w) == w

theorem eq_normalized {u v : ℕ} (hu : normalized n u) (hv : normalized n v)
    (h : ∀ x, digit u (e x).val = digit v (e x).val) : u = v := by
  have h' : ∀ i < n, digit u i = digit v i := by
    intro i hi
    simpa using h (e.symm ⟨i,hi⟩)
  exact (beq_iff_eq.mp hu).symm.trans ((tab_congr h').trans (beq_iff_eq.mp hv))

theorem pull_eq_of_right {u v : ℕ} (hp : Enc e σ p) (hv : normalized n v)
    (h : ∀ x, digit u (e (σ x)).val = digit v (e x).val) : pull n u p = v := by
  have hh : ∀ i < n, digit u (digit p i) = digit v i := by
    intro i hi
    have k := hp (e.symm ⟨i,hi⟩)
    have l := h (e.symm ⟨i,hi⟩)
    simp only [apply_symm_apply] at k l
    rw [k,l]
  exact (tab_congr hh).trans (beq_iff_eq.mp hv)

end FPF.Cert
